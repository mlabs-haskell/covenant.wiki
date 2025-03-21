# Introduction

[TODO: Fill this in]

# Terminology

We abbreviate 'call-by-push-value' to 'CBPV' throughout. We use the term 'ASG',
short for 'abstract syntax graph' to describe Covenant's representation; this is
similar to an AST, but due to Covenant being hash consed, it instead takes the
form of a DAG.

We use `[a]` to denote the type of (builtin Plutus) lists of type `a`, and `{a,
b}` to denote the type of (builtin Plutus) pairs whose first field is of type
`a` and whose second field is of type `b`. We use a prefix `!` to denote a
return, and use parentheses to denote a thunk. We use `forall` to
denote a binding site of a type variable; we will use `a`, `b` and `c`, possibly
with indices, to denote type variables so bound. We use `::` to denote that the
identifier on the left has the type on the right. For examples of use, consider
the following familiar functions:

```
zip :: forall a b . [a] -> [b] -> ![{a, b}]
zipWith :: forall a b c . (a -> b -> !c) -> [a] -> [b] -> ![c]
const :: forall a . a -> !(forall b . b -> !a)
```

Any type has a _body_, and possibly an _introduction section_. For example, the
type `forall a . a -> !(forall b . b -> !a)` has the introduction section
`forall a`, and the body `a -> !(forall b . b -> !a)`. We say that the type
`forall a . a -> !(forall b . b -> !a)` _introduces_ the variable `a`, and that
`a` _occurs_ in its body; `a` is referred to as an _introduced type variable_ in 
this type.

A _concrete_ type has no type variables.

# Computation types versus value types

The essence of CBPV is that terms (and their types) are separated into two
varieties:

* _Computations_, which 'do something'; and
* _Values_, which 'are something'.

Another way of looking at this is that values are 'computed as far as possible'
already, whereas computations potentially 'have more work to do'. To that end,
computations are deliberately limited in what we can do with them: we can apply
them to arguments, turn them into values (by thunking), but not really anything
more.

To describe CBPV, we borrow the examples given [here][betting], with slight
rephrasing. Consider the following representation of a standard STLC-style type
system:

```haskell
data Ty = AnInteger | AFun Ty Ty

data Term = Var Int | 
            I Integer | 
            Fun Int Term |
            App Term Term
```

We note in particular that a system of this type assumes all functions to have
arity 1: that is, any function takes _exactly_ one argument. A system such as
the one above does not distinguish (directly) between a `Term` that represents a
finished computation result, and a `Term` that represents a computation that is
yet to complete. Indeed, the combination of these two phenomena allows us to
treat all functions as if they only took a single argument, by returning `Fun`s
(that is, computations not yet completed). 

However, this creates a problem when evaluating `Term`s, as it is not clear
whether we should evaluate the argument in an `App` before, or after,
substitution. Each of these gives a different result (call-by-value versus
call-by-name), and this becomes a semantic choice which the type system
described above is oblivious to. Worse, these choices are not interchangeable:
while it is possible to simulate call-by-need with call-by-value, the reverse is
not the case. 

As observed by [Levy][cbpv], this distinction is actually to do with whether
`App` accepts values (that is, something 'finished') versus computations (that
is, something 'in progress'). Therefore, by separating these two at the type
level, with explicit 'moves' between the computations and values (and the
corresponding types), we can make the type system aware of this distinction, and
thus, allow us to express both call-by-value and call-by-need semantics, where
they're needed, with types.

To see how this may look, consider the following example:

```haskell
data ValTy = AnInteger | AThunk CompTy

-- Or, secretly, NonEmpty ValTy
data CompTy = AFun ValTy CompTy | AReturn ValTy

data Value = Var Int |
             I Integer | 
             Thunk Comp

data Comp = Fun Int Comp |
            Return Value | 
            App Comp Value
```

We see that at both the type and term level, we have the ability to 'move'
between computation and value:

* To turn a value term into a computation term, we use `Return`; to do the same
  at the type level, we use `AReturn`.
* To turn a computation term into a value term, we use `Thunk`; to do the same
  at the type level, we use `AThunk`.

Since arguments can only be applied to computations, and arguments must be
values, we can now capture both call-by-value and call-by-name semantics, by
choosing to pass non-`Thunk`s and `Thunk`s respectively. The type system can
also ensure that we're not making any mistakes; as anyone who has had to
diagnose space leaks in GHC Haskell can attest to, this can be difficult to do,
and now, we don't have to.

This separation of computations from values also has a
practical outcome, as we can now be more clear about the arity of our functions.
To see why, we observe that `CompTy ~ NonEmpty ValTy`, as witnessed by this pair
of morphisms:

```haskell
toNonEmpty :: CompTy -> NonEmpty ValTy
toNonEmpty = \case
    AReturn t -> t :| []
    AFun t ts -> NonEmpty.cons t . toNonEmpty $ ts

fromNonEmpty :: NonEmpty ValTy -> CompTy
fromNonEmpty (t :| ts) = case ts of 
    [] -> Return t
    (t' : ts') -> AFun t . fromNonEmpty $ t' :| ts'
```

We note that the last element of such a `NonEmpty` always corresponds to the
`AReturn` data constructor, which represents the result of the computation once
all its arguments have been applied. Thus, the number of arguments that any
computation type expects can be determined:

```haskell
arity :: CompTy -> Int
arity t = length (toNonEmpty t) - 1
```

To see how this makes a difference, consider these two definitions of the type
of the `+` function:

```haskell
-- Integer -> !(Integer -> !Integer)
plus1T :: CompTy
plus1T = AFun AnInteger (AReturn (AThunk (AFun AnInteger (AReturn AnInteger)))) 

-- Integer -> Integer -> !Integer
plus2T :: CompTy
plus2T = AFun AnInteger (AFun AnInteger (AReturn AnInteger))
```

In a more standard STLC, these two signatures are effectively the same; in CBPV,
they are different, as `plus1T` has arity 1 and returns a thunk, while `plus2T`
has arity 2, and returns an `Integer`. We can observe this by noting that
`plus1T` is equivalent to `AnInteger :| [AThunk (AFun AnInteger (AReturn
AnInteger))]`, while `plus2T` is equivalent to `AnInteger :| [AnInteger, AnInteger]` 
by the `toNonEmpty` morphism. 

[TODO: more?]

## What we do in Covenant

As Covenant is designed to represent Cardano scripts, we have additional
considerations beyond what CBPV normally has:

* We have access to (and indeed, must use) Plutus primitive operations, some of
  which are polymorphic (in a way). This requires our CBPV to take account of
  both these primitives, but also of polymorphism.
* We have a range of opaque primitive types. Some of these are atomic and can't
  be 'broken down' further (for example, `Integer`s), while others have some
  structure of their own (for example `ByteString`s, which can be indexed into
  to produce `Integer`s). Some 'types with structure' are also polymorphic
  (notably lists and pairs).

Furthermore, the Covenant ASG is hash consed. This means that Covenant's type
system, while broadly a CBPV equivalent of System F, has to maintain additional
restrictions in service of hash consing. 

## Implementations of computation and value types

Throughout this section, we emphasize clarity over an exact copy of the
functionality Covenant itself defines. We do this in service of the goal of this
document to explain the intent of the code, rather than its specifics.

In order to represent type abstractions in the ASG, we first require two 'index
types': one to represent a DeBruijn index, which designates how many scopes away
a given type variable was bound; and a positional index, which designates which
variable from that binding site we mean. For this purpose, we use the following
two types:

```haskell
data DeBruijn = Z | S DeBruijn

-- We will use natural number syntax to represent values of an index
-- The type parameter is a textual constant label to differentiate different
-- types from one another.
data Index (s :: Symbol) = ...
```

Together, these form the type of ASG type variables:

```haskell
data AbstractTy = BoundAt DeBruijn (Index "tyvar")
```

We also define a type, similar to `Index` above, to indicate a 'limit' for
indexing, or as we define it, a count:

```haskell
-- Similarly to Index above, we will use number syntax for these
-- The type parameter here is designed to be used the same way as,
-- and correspond to, that of Index
data Count (s :: Symbol) = ...
```

This now allows us to define a structure to represent computation types:

```haskell
data CompT (a :: Type) = CompT (Count "tyvar") (NonEmpty (ValT a))
```

Let us examine this type more closely. Computation types can act as binders of
type variables; indeed, they are one of only two constructs at the type level in
Covenant which can do this. The first field is a `Count` of how many such
bindings there are. As CBPV computations have known arities, we can represent
any computation type as a non-empty sequence of value types, with the last being
treated as a return; our second field mirrors this concept exactly. `CompT` is
polymorphic for reasons that will become apparent later. For now, it is safe to
assume that, in the ASG, `a` will always be `AbstractTy`.

To make the definition of `CompT` meaningful, we have to define its value
analog:

```haskell
data ValT (a :: Type) = 
    Abstraction a |
    ThunkT (CompT a) |
    BuiltinFlat BuiltinFlatT |
    BuiltinNested (BuiltinNestedT a)

data BuiltinFlat = 
    UnitT |
    BoolT |
    IntegerT |
    StringT |
    ByteStringT |
    DataT |
    ... -- some others go here, but these are not significant to our explanation

data BuiltinNested (a :: Type) = 
    ListT (Count "tyvar") (ValT a) |
    PairT (ValT a) (ValT a)
```

We can see that value types are split into four groups:

* Type variables, represented by the type parameter `a` wrapped in the
  `Abstraction` data constructor;
* Thunks, which wrap a `CompT`;
* 'Flat' value types, which do not have other value types embedded in them; and
* 'Nested' values, which do.

`BuiltinNested` in particular needs a closer look, as its two variants behave
quite differently. `ListT` acts as a binder of type variables, just like
`CompT`, and just like with `CompT`, we use a `Count "tyvar"` to represent how
many type variables get bound here. `PairT` however does not do this. The reason
for this is that `forall a . [a]` is an inhabited value type (with the empty
list as its only inhabitant), but `forall a . {a, Integer}` is uninhabited, at
least in CBPV.

As an example, consider the types used as examples in the Terminology section.
We show their representations using the data types described in this section
below:

```haskell
-- forall a b . [a] -> [b] -> ![{a, b}]
zipT :: CompT AbstractTy
zipT = CompT 2 (
    BuiltinNested (ListT 0 (Abstraction (BoundAt (S Z) 0))) :|
    [BuiltinNested (ListT 0 (Abstraction (BoundAt (S Z) 1))), 
     BuiltinNested (ListT 0 (BuiltinNested (PairT (Abstraction (BoundAt (S Z) 0)) (Abstraction (BoundAt (S Z) 1)))))
    ]
    )

-- forall a b c . (a -> b -> !c) -> [a] -> [b] -> ![c]
zipWithT :: CompT AbstractTy
zipWithT = CompT 3 (
    ThunkT (CompT 0 (Abstraction (BoundAt (S Z) 0) :| 
                     [Abstraction (BoundAt (S Z) 1),
                      Abstraction (BoundAt (S Z) 2)])) :|
    [BuiltinNested (ListT 0 (Abstraction (BoundAt (S Z) 0))),
     BuiltinNested (ListT 0 (Abstraction (BoundAt (S Z) 1))),
     BuiltinNested (ListT 0 (Abstraction (BoundAt (S Z) 2)))]
     )

-- forall a . a -> !(forall b . b -> !a)
constT :: CompT AbstractTy
constT = CompT 1 (
    Abstraction (BoundAt Z 0) :|
    [ThunkT (CompT 1 (Abstraction (BoundAt Z 0) :|
                      [Abstraction (BoundAt (S Z) 0)]))]
    )
```

# Renaming

## Why rename?

As Covenant is explicitly typed, but also has a serial form, we must have the
ability to perform _type checking_. More specifically, given some computation
type, and some collection of value type arguments, we need to answer the
following questions:

* Does this combination of computation and arguments make sense?
* What is the type of the result?

The second question in particular is not straightforward, as Covenant has type
variables. These type variables may be something that the caller can choose, may
be chosen outside the caller's own scope, or may even be something the caller
_cannot_ choose. Given that DeBruijn indices are relative, this can be
surprisingly hard to determine. Consider the type of `const` from our running
example (`forall a . a -> !(forall b . b -> !a)`): here, `a` can be chosen by
the caller of `const`, but `b` cannot be. If we look at the representation of
that type (`constT` from the previous section), we see that not only does the
representation of `a` look different in two different places (`BoundAt Z 0` in
one place, then `BoundAt (S Z) 0` in another), but that the representation of
`a` and `b` look the same (`b` is `BoundAt Z 0`, which is also used for `a` in
one place). 

Additionally, the system we have previously described interacts somewhat
strangely with both hash consing and the ASG more generally. To see the first
problem in action, consider the following two types:

* `forall a . a -> !a`
* `forall a b . a -> !a`

Both of these types are suitable for the identity function (which is in fact the
only possible inhabitant of either of these). However, as Covenant is explicitly
typed, despite these having identical bodies, they would be treated as different
nodes in the ASG; this makes very little sense, and in some sense defeats the
whole point of hash consing in the first place.

The second problem is both more subtle, but potentially more difficult as well.
Consider the type `forall a b . a -> !(b -> !a)`; this is similar to the type of
`const` from before, but now both `a` and `b` can be chosen by the caller of
`const`. This creates a strange situation: given that the caller of `const` only
provides an argument of type `a` (from which we can establish what `a` ought to
be), they do _not_ provide an argument of type `b`: thus, we have no way of
knowing what `b` 'should be'. This question cannot be deferred to the caller of
the result of applying `const` either: according to the signature, they don't
get to choose what `b` is! This would require two undesirable situations:

* A second mechanism for applying 'value-less type arguments' to a computation,
  similar to the `TypeApplications` extension in GHC; and
* A separate instance of applied `const` for every argument type it seeks to
  ignore.

The first of these is a complication that seems both unnecessary and complex.
The second of these once again defeats hash consing, while also producing (or
being able to produce) some strange situations.

## Problem description

The primary goal of renaming is to eliminate the relative nature of DeBruijn
indexing, by choosing a 'point of reference', which all type variables must
refer to. We choose the scope of the type being renamed as this 'point of
reference', which we call the _renaming scope_. This allows us to have (at least
in the context of any given renaming) an absolute reference for all type
variables that occur in the type being renamed. Given this choice, type
variables in a renamed type take on one of three roles:

* _Unifiable_, if they are introduced in the renaming scope;
* _Rigid_, if they are introduced in a scope that encloses the
  renaming scope (that is, they are bound 'above us'); or
* _Wildcard_, if they are introduced in a scope that the renaming scope
  encloses.

For example, consider the type of `const` (`forall a . a -> !(forall b . b ->
!a)`): when renamed, `a` would have the unifiable role, but `b` would have the
wildcard role. To see a rigid role, consider the type of `zipWith` (`forall a b
c . (a -> b -> !c) -> [a] -> [b] -> ![c]`). While relative the type of
`zipWith`, the `a`, `b` and `c` are all unifiable, in the context of calling its
thunk argument (presumably in its body), the type of the thunk would be `(a -> b
-> !c)`, as `a`, `b` and `c` have already been chosen by the caller of
`zipWith`. Thus, in the context of calling the thunk argument to `zipWith`, `a`,
`b` and `c` are rigid.

Another way to look at type variable roles is to consider who gets to decide
what they are:

* Unifiable variables are chosen by the caller in the renaming context.
* Rigid variables are chosen by a caller in a scope that encloses the renaming
  context; thus, they are not actually variables, merely chosen types whose
  names we don't know.
* Wildcard variables are chosen by callers in scopes that we enclose; thus, we
  can't assume that they are anything specific, and don't get to choose this.

Furthermore, we observe that once we know the role of a type variable, we can
identify it in different ways depending on said variable. In all cases, we must
know the positional index; however, what other information we need depends on
the role of the type variable in question:

* For unifiable variables, we need no other information; the scope is always the
  renaming scope.
* For rigid variables, we need to identify the scope where this variable was
  introduced.
* For wildcard variables, we need a unique identifier per introducing scope.

The reason for the unique identifier per introducing scope is somewhat subtle.
Consider renaming the following type:

```
(forall a b . a -> b -> !Integer) -> (forall c . c -> !Integer) -> !Integer
```

In this case, `a`, `b` and `c` all have wildcard roles. We also note that `a`
and `b` share a scope, while `c` has its own, but all the scopes are at the same
'level' (that is, enclosed directly by the renaming scope). This is different to
type variables who have rigid scope, as in that case, the level is always enough
to identify their precise source. This has to do with scoping having a
tree shape: a given scope has exactly one 'parent' scope, but may have multiple
'child' scopes. Thus, to distinguish `a` from `c`, we must give each 'child
scope' a unique identifier.

As any process of renaming would require us to inspect every type variable in
the type being renamed, we can also ensure that the other two problems we
described in the previous section do not occur. We specify these problems more
precisely below.

An introduced type variable is _relevant_ if it occurs in the body of the type
that introduces it; otherwise, it is _irrelevant_. For example, `a` is relevant
in `forall a . a -> !a`, but `a` is irrelevant in `forall a b . b -> !b`. This
term refers to [relevance logic][relevance-logic], as in a sense, we are not
allowed to introduce type variables that we never 'use'.

An introduced type variable in a computation type is _determined_ if it occurs
in an argument position (that is, not only in the return); otherwise, it is
_undetermined_. For example, in `forall a b . a -> !(b -> !a)`, `a` is
determined, but `b` is undetermined. We use these names in reference to the idea
that arguments exercise some control (that is, determine) what variables in
whatever they're being applied to should be, and a lack of such control from any
argument leaves us in doubt.

The problem we seek to solve is as follows: given a type `t` from the ASG which
uses DeBruijn indexes for scoping type variables, construct an equivalent type
`t'` which does not. Furthermore, we must ensure that `t'` also:

* Correctly indicates whether any type variable has a unifiable, rigid or
  wildcard role;
* Contains no irrelevant type variables; and
* If `t` is a computation type, contains no undetermined type variables.

## How we rename

To ensure that we preserve the overall structure of a renamed type, and only
modify how type variables are represented, we make use of the type parameter of
`CompT` (as well as  `ValT` and `BuiltinNestedT` by extension), with a
specialized type:

```haskell
data Renamed = 
    Unifiable (Index "tyvar") |
    Rigid Int (Index "tyvar") |
    Wildcard Word64 (Index "tyvar")
```

We use `Int` to represent a scope identifier for scopes that enclose the
renaming scope, by using negative numbers to indicate the offset from the
renaming scope. For wildcard type variables, we use `Word64` to represent a
unique identifier per scope.

To drive the renaming process, we use the following monad:

```haskell
data RenameState = RenameState Word64 [([Bool], Word64)]

-- We define two labelled optics as well:
-- 
-- * #idSource for the first field
-- * #tracker for the second field
--
-- Their definitions are elided for space

data RenameError = 
    InvalidAbstractionReference Int (Index "tyvar") |
    IrrelevantAbstraction |
    UndeterminedAbstraction

newtype RenameM (a :: Type)
  = RenameM (ExceptT RenameError (State RenameState) a)
```

The `RenameState` in particular needs closer inspection. It consists of two
parts:

* A source of unique identifiers. This is represented by a `Word64` which we
  increment as we consume the identifiers.
* A tracker for scope information. This is a stack, each item of which consists
  of an eagerly-assigned unique scope identifier, as well as a list of the same
  length as the number of type variables introduced by that scope. The `Bool`s
  represent whether the type variable of the corresponding positional index has
  occurred.

The renaming process has several operations that occur several times. We
describe these operations in turn, before showing how they are used in renaming
both computation and value types. Firstly, we need a procedure which allows us
to enter a lower scope when renaming:

```haskell
enterLowerScope :: Count "tyvar" -> RenameState -> RenameState
enterLowerScope abses x =
  let fresh = view #idSource x
      -- `review intCount` converts a Count into an Int
      -- corresponding to the number of items it represents
      absesI = review intCount abses
      entry = (replicate absesI False, fresh)
   in over #tracker ((:) entry) . set #idSource (fresh + 1) $ x
```

Given a `Count "tyvar"` representing the number of type variables bound by the
scope we're entering, we construct a new stack element consisting of a fresh
unique scope identifier, together with a `Bool` to indicate whether each of
these type variables occurs. Initially, all these `Bool`s are `False`, as upon
entering the new scope, we have yet to find any occurrence of anything. This
combination gets pushed to the stack, and the source of fresh identifiers gets
updated. 

It is notable that we assign fresh identifiers to scopes eagerly: that is, we
don't wait to see whether any wildcard variables have been found. While perhaps
somewhat inefficient (each scope entry 'burns' an identifier even if we never
end up using it), this is easier, and the number of available fresh identifiers
is so large that this is unlikely to ever become a problem.

To 'undo' this operation once we are finished with a scope, we use the
following:

```haskell
exitLowerScope :: RenameState -> RenameState
exitLowerScope = over #tracker tail
```

We observe that by doing this, we 'forget' the unique identifier used (or not
used) in that scope, but do _not_ 'reset' the source of fresh identifiers. This
is why we must use `State` instead of `Reader` for renaming. 

Lastly, we need a helper which we call whenever we find an occurrence of a type
variable in a scope:

```haskell
noteOccurred :: DeBruijn -> Index "tyvar" -> RenameState -> RenameState
noteOccurred scope index =
    -- `review intIndex` converts an Index into an Int corresponding to the 
    -- (zero-indexed) position it represents
    set (#tracker % ix (asInt scope) % _1 % ix (review intIndex index)) True
```

We perform two indexed lookups: one based on the scope of the variable (as
designated by its DeBruijn index), the other based on its positional index. To
make the first lookup easier, we use a stack to track scope information: this
way, the `Z` DeBruijn index corresponds to the top stack element, the `S Z`
DeBruijn index to the element below the top stack element, etc. We
unconditionally set the `Bool` tracking the corresponding variable in that scope
to `True`.

To run a `RenameM`, we simply execute its computation with the counter at `0`
and an empty stack:

```haskell
runRenameM :: forall (a :: Type) . RenameM a -> Either RenameError a
runRenameM (RenameM comp) = evalState (runExceptT comp) (RenameState 0 [])
```

We can now describe the renaming process. We will first consider renaming of
value types, as computation types are a minor extension, and use value type
renaming as a subroutine. The key functionality requires is the renaming of
`AbstractTy` to `Renamed`:

```haskell
renameAbstract :: AbstractTy -> RenameM Renamed
renameAbstract (BoundAt scope index) = RenameM $ do
    trueLevel <- gets (\x -> view (#tracker % to length) x - asInt scope)
    -- `!?` indexes in Maybe, returning Nothing on an out-of-bounds index
    scopeInfo <- gets (\x -> view #tracker x !? asInt scope)
    let asIntIx = review intIndex index
    case scopeInfo of 
        Nothing -> pure . Rigid trueLevel $ index
        Just (varTracker, uniqueScopeId) -> case varTracker !? asIntIx of 
            Nothing -> throwError . InvalidAbstractionReference trueLevel $ index
            Just _ -> do
                modify (noteOccurred scope index)
                pure $ if trueLevel == 1
                       then Unifiable index
                       else Wildcard uniqueScopeId index
```

The first stage in the renaming process for `AbstractTy` involves querying the
renamer environment for the offset between the current scope the renamer is in
and the scope being referenced by the DeBruijn index of the `AbstractTy` being
renamed. We call this the 'true level'. We observe that for any type
abstractions bound in the renaming scope, the true level will be 1; lower true
levels correspond to variables bound in a scope that encloses the renaming scope
(thus, rigid type variables), and higher true levels correspond to variables
bound in a scope enclosed by the renaming scope (thus, wildcard type variables).

We also need to access any information that the renaming environment has about
the scope being referred to in the `AbstractTy`. We achieve this by using the
DeBruijn index as an index from the top of the stack: thus, `Z` corresponds to
the top of the stack, `S Z` to the element below the top element, etc. If this
access is in bounds, then the variable must have been bound in a scope that the
renamer has 'seen' up to this point; otherwise, we know that the variable _must_
be rigid, and rename it as such.

If we have information about the scope being referred to available from our
environment, it will consist of two parts:

* A unique identifier for that scope, as produced when we first entered it; and
* A collection of `Bool`s indicating whether any given variable bound in this
  scope has occurred so far.

We then check whether the positional index for the `AbstractTy` designates a
variable bound in that scope: if not, we error out and indicate that we have an
impossible situation. Having verified that the positional index refers to a type
variable actually bound, we then check whether the true level is 1: if it is, we
rename to a unifiable type variable with the given positional index. Otherwise,
we rename to a wildcard, making use of the unique scope identifier previously
assigned. In either case, we note that this variable has occurred by setting the
corresponding `Bool` to `True`.

`renameAbstract` as described above is the core functionality of the renamer:
all other functionality essentially wraps it, while making sure that scope
changes are tracked. We demonstrate this tracking by describing how nested types
are renamed:

```haskell
renameNestedT :: BuiltinNestedT AbstractTy -> RenameM (BuiltinNestedT Renamed)
renameNestedT = \case
    ListT abstractions t -> RenameM $ do
        modify (enterLowerScope abstractions)
        -- coerce is used here to unwrap the RenameM newtype wrapper
        renamed <- coerce . renameValT $ t
        ourAbstractions <- gets (view (#tracker % to head % _1))
        unless (and ourAbstractions) (throwError IrrelevantAbstraction)
        modify exitLowerScope
        pure . ListT abstractions $ renamed
    PairT t1 t2 -> RenameM $ do
        renamed1 <- coerce . renameValT $ t1
        renamed2 <- coerce . renameValT $ t2
        pure . PairT renamed1 $ renamed2
```

We can see the difference between the builtin list and builtin pair types here:
the first of these creates a new scope, while the second does not. Both of
these require a recursive call to `renameValT` (to be defined later) to perform
renaming on the nested type(s), but the difference in scoping must be dealt with
per type.

For lists, we first enter a lower scope, inserting the relevant information into
the renamer state by using the specified count of abstractions being bound. We
then perform the renaming, then verify that every variable we introduce has
occurred. If this is not the case, we signal that we have an irrelevant type
variable; otherwise, we exit the scope, cleaning up the environment, and return
the renamed list type.

For pairs, the procedure is more straightforward, as there is no change of
scope. We recurse down each 'side' of the pair, renaming as we go, then
reconstruct the pair type with the renamed component types.

We can now give the definition of `renameValT`, which mostly just wraps the
functionality of the previously-defined helpers:

```haskell
renameValT :: ValT AbstractTy -> RenameM (ValT Renamed)
renameValT = \case
    BuiltinFlat t -> pure . BuiltinFlat $ t
    ThunkT t -> ThunkT <$> renameCompT t
    BuiltinNested t -> BuiltinNested <$> renameNestedT t
    Abstraction t -> Abstraction <$> renameAbstraction t
```

We note that for every value type we have but one, `renameValT` delegates its
work to a helper. The only exception are flat types, which do not contain type
variables, and thus, do not change under renaming. For nested types and type
variables, we delegate to `renameNestedT` and `renameAbstraction` from before,
while for thunks, we delegate to `renameCompT`, which we are about to define.

To complete the presentation of renaming, we now show the renaming procedure for
computation types:

```haskell
renameCompT :: CompT AbstractTy -> RenameM (CompT Renamed)
renameCompT (CompT abstractions xs) = RenameM $ do
    modify (enterLowerScope abstractions)
    renamedArgs <- traverse (coerce . renameValT) (init xs)
    ourAbstractions <- gets (view (#tracker % to head % _1))
    unless (and ourAbstractions) (throwError UndeterminedAbstraction)
    renamedResult <- coerce . renameValT . last $ xs
    modify exitLowerScope
    pure . CompT abstractions . snoc renamedArgs $ renamedResult
```

`renameCompT` is similar in many ways to the list renaming procedure in
`renameNestedT`: both have a scope boundary we must track, and both perform
their renaming by recursing down to `renameValT`. However, there are two
differences:

* Whereas list types require one renaming, computation types require one
  renaming _per argument type_, plus one more for the return;
* Whereas list types check for irrelevant variables after renaming their nested
  type, computation types check for _undetermined_ variables after renaming
  their _argument_ types.

In other respects, the pattern is familiar: step into a new scope with new
tracking information, rename, check for a condition to be satisfied, step back
out.

[TODO: maybe close out with something more?]

## Applying arguments to computations

A key part of the type checking process is _type application_. More precisely,
when given a (renamed) computation type, and a collection of (renamed) argument
types, we need to establish:

1. Does applying those arguments to this computation even make sense?
2. What is the type of the result?

Both of these are somewhat nontrivial, as Covenant has polymorphism (and thus,
type variables), which behave differently depending on their scopes, as
discussed previously. The renaming process helps identify how type variables
should be treated, but the rest of the process still remains. We describe this
process below.

## Type specificity

[TODO: Talk about the subtype preorder]

[TODO: Describe how certain detected subtypings trigger unification and
rewrites]

[TODO: Explain how we do this]

## Carrying unifiables

Consider the computation type `forall a b c . ({a, b} -> !c) -> !(a -> b ->
!c)`, with an argument of type `forall a . ({a, Integer} -> !String)`. We expect
the result of this application to be `forall a . (a -> Integer -> !String)`,
which, in our representation, would be a `ThunkT (CompT 1 ...)`. However, the
procedure we have previously described would instead produce a `ThunkT (CompT 0
...)`, as the return of the function type did not introduce any type variables.
This is clearly wrong: not only should we note that the result acts as an
introducer, the data type doesn't even make sense.

To solve this problem, we need to consider in what circumstances it can arise.
Since only computation types (and by extension, thunks wrapping them) and lists
can introduce type variables, it means that results whose type is not one of
these two cannot be subject to this problem. Additionally, we note that this
problem _only_ arises with unifiable type variables: rigid and wildcard
variables are never affected by this problem. 

Our solution operates in several stages. Firstly, after identifying that a
result might be vulnerable to this problem, we need to determine how many
unifiables remain in it. We will describe this procedure for a single value type
result below (thus, for the list case), as the thunk case is an extension of
this approach:

```haskell
collectUnifiables :: ValT Renamed -> Set (Index "tyvar")
collectUnifiables = \case 
    Abstraction t -> case t of 
        Unifiable index -> Set.singleton index
        _ -> Set.empty
    BuiltinFlat _ -> Set.empty
    BuiltinNested t -> case t of 
        ListT _ t' -> collectUnifiables t'
        PairT t1 t2 -> collectUnifiables t1 <> collectUnifiables t2
    ThunkT (CompT _ xs) -> foldMap collectUnifiables xs
```

As we concern ourselves only with unifiables, we collect only their `Index`es.
We ignore flat types and non-unifiable type variables (as they contribute
nothing), and in the case of nested types or thunks, we collect all unifiables
of their component types. We need only know the unique `Index`es that remain,
hence our use of a set.

We now describe the full procedure for 'fixing up' list type results:

```haskell
fixUpListT :: ValT Renamed -> BuiltinNestedT Renamed
fixUpListT nestedT = 
    let remainingUnifiables = collectUnifiables nestedT
    let requiredIntroductions = Set.size remainingUnifiables
    -- This is necessary to convert `requiredIntroductions` to a 'Count'
    -- While we know that this can never be negative, as set length is 
    -- an `Int` in Haskell, we are forced to resort to `fromJust`
    asCount = fromJust . preview intCount $ requiredIntroductions
    -- Similar to the above
    indexesToUse = mapMaybe (preview intIndex) [0, 1 .. requiredIntroductions - 1]
    renames = zipWith (\i r -> (i, Abstraction . Unifiable $ r)) (Set.toList remainingUnifiables) indexesToUse
    fixed = foldl' (\acc (i, r) -> substitute i r acc) t renames
  in ListT asCount fixed
```

The process re-uses the `substitute` procedure we defined earlier. We need to do
this, as we may use non-contiguous `Index`es in the result, or not begin at the
zero index; performing substitution allows us to solve this problem. The
procedure first collects all unique unifiables (or rather, their `Index`es),
determines how many type variables the fixed result would have to introduce,
then substitutes the unifiables in the result to ensure a contiguous set of
`Index`es are used, starting from the zero `Index`, that doesn't fall 'out of
bounds'.

We use a similar procedure for thunks. The collection of unifiables is done
across all the argument types and the return, and the substitution is done on a
type-by-type basis in the computation type, but otherwise, the process is the
same.

# More information

Our work is based on a range of ideas, the sources for which we provide below.

* [_Call by Push Value_][cbpv] by Levy (PhD thesis, PDF link). Describes
  (and proves some properties of) CBPV, in a system equivalent to
  the STLC.
* [_I'm betting on Call-By-Push_value_][betting] (blog post). A less
  formal introduction to what CBPV is and does, while also describing some of
  its more practical advantages and outcomes.
* [_Total functional programming_][totality] by Turner (PDF link). Describes
  what it means for a functional program to be total, and the advantages of
  this.
* [_Implementing Explicit and Finding Implicit Sharing in Embedded
  DSLs_][hash-consing] by Kiselyov (blog post). Describes the technique of hash
  consing, specifically its use in DSLs, as well as some extensions. We make use
  of a slightly different approach to the ones developed here, but the ideas
  they are based on are similar.

[cbpv]: https://www.cs.bham.ac.uk/~pbl/papers/thesisqmwphd.pdf
[betting]: https://web.archive.org/web/20240319001021/https://thunderseethe.dev/posts/bet-on-cbpv/
[totality]: https://www.jucs.org/jucs_10_7/total_functional_programming/jucs_10_07_0751_0768_turner.pdf
[hash-consing]: https://okmij.org/ftp/tagless-final/sharing/sharing.pdf
[relevance-logic]: https://en.wikipedia.org/wiki/Relevance_logic
