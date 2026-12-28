# The bounded Lean source calculus

This specification defines the logical language of elaborated Lean declarations.
Its central judgment says that two expressions are definitionally equal **at
a common type**. Typing is the special case in which the expressions coincide.
A declaration is admitted by the rules below independently of any implementation
of a checker, exporter or model.

The calculus is declarative. Definitional equality is transitive, universe
equations hold under every assignment, and a ground derivation has a fixed
universe assignment `ρ` and a finite ceiling `N`.

Three checks are especially important when interpreting a nested declaration.
[**K.52**](#guard-k52) checks the arguments fixed for an earlier family
before any index is supplied. [**U4**](#guard-u4) lets us describe the
shape of a constructor independently of its recursive values.
[**Q1**](#guard-q1) compares the result universes of the families
sharing an eliminator. The [guide to the guards](#guide-to-the-guards)
identifies the source of each special condition and the choices made
in stating it here.

[Judgments](#1-expressions-levels-and-judgments) · [Typing](#2-typing) ·
[Declarations](#3-environments) · [Weak-head computation](#weak-head-computation) ·
[Definitional equality](#4-definitional-equality) ·
[Primitives](#5-quotients-literals-and-arithmetic)

The [comparison with Lean](lean-source-comparison.md) and
[coverage of the interpretation](lean-source-limitations.md) are separate
from these rules.

## 1. Expressions, levels and judgments

```text
ℓ ::= 0 | u | succ ℓ | max ℓ ℓ | imax ℓ ℓ
t ::= x | Sort ℓ | c.{ℓ₁,…,ℓₖ} | f a | λ x : A, t | Π x : A, B
    | let x : A := v in t | proj[S,i] t | numeral(k) | string(bytes)
Γ ::= · | Γ, x : A | Γ, x : A := v
```

Here `u` ranges over scoped universe parameters, `x` over local variables
and `c` over declared constants. All names are resolved. Binders are
considered up to renaming, and substitution `B[a/x]` avoids capture. A
telescope is a sequence of binders in which each type may refer to earlier
binders. A bar denotes an ordered tuple. Application associates to the left.
Write `A → B` for a nondependent product, `Prop` for `Sort 0` and
`Type u` for `Sort (succ u)`. Write `Type` for `Type 0`.

### Ground instantiation and fixed parameters

An assignment `ρ` maps the universe parameters in scope to natural numbers.
Extend it to levels by interpreting zero, successor and maximum in the
natural numbers, with

```text
imax(i,0) = 0                    imax(i,j) = max(i,j)   when j > 0.
```

Write `ℓ ≈ ℓ′` when `σ(ℓ) = σ(ℓ′)` **for every** assignment `σ` in
the common scope, including assignments containing zeros. Define `ℓ ≼ ℓ′`
analogously with `≤`. Thus `imax u v ≈ imax (imax u v) v`. Agreement
at one assignment alone cannot establish a universe equation.

Let `Δ` be the ordered history of global declarations and `E` the
environment it determines. A subscript `ρ` on an expression, context or
environment instantiates levels and resolves declaration instances. It
leaves term variables in place. For example, `(α : Sort u)ρ` is
`α : Sort (ρ(u))`.

```text
E ∣ Γ ⊢_{ρ,N} s ≡ t : A       iff       Eρ ∣ Γρ ⊢ₙ sρ ≡ tρ : Aρ .
```

A ground instance retains the original universe expressions, declaration
identities and argument lists wherever a rule tests their origin or
universal equality. At `c.{ℓ̄}` instantiate the declaration's own formal
parameters with `ℓ̄` and evaluate those arguments in the caller's scope.
Each supplied universe argument must evaluate to a number at most `N`.
The declaration has its own independent validation for its formal parameters.
Different uses of the same constant may select different instances.

### Ground judgment notation

Every premise and conclusion of a ground rule uses the same `(ρ,N)`.
We write `⊢ₙ` on instantiated expressions and usually abbreviate
`E ∣ Γ ⊢_{ρ,N}` to `Γ ⊢`. A displayed `Sort ℓ` permits an arbitrary
level expression. In a ground rule `i = ρ(ℓ)` is its numerical level.

| Judgment | Meaning |
|---|---|
| `Δ ⊩ₙ E` | The admitted history has environment `E`. |
| `E ⊢ₙ Γ ctx` | The local context is well formed over `E`. |
| `Γ ⊢ s ≡ t : A` | The expressions are definitionally equal at type `A`. |
| `Γ ⊢ t : A` | Abbreviation for `Γ ⊢ t ≡ t : A`. |
| `Γ ⊢ A type` | There is a derivation `Γ ⊢ A : Sort i` for some `i ≤ N`. |
| `fieldᵢ(t) ⇒ T` | The remaining constructor telescope for projection from `t` at position `i` is `T`. |

These are the least judgments closed under the rules. Derivations are
finite. Term and field rules require a valid context in an admitted
environment or the explicitly scoped temporary environment of a block.
A term equality supplies the two endpoint typings by symmetry and
transitivity. Scope, order of binders and equality at a common classifier
are part of each premise.

### What the judgment A type means

For a specified classifier `Sort ℓ` the ground witness in `A type` is
`i = ρ(ℓ) ≤ N`. The full derivation must fit the same ceiling. In particular
`Sort (N−1) : Sort N` is available for positive `N`. Taking `Sort N`
itself as the subject of the sort rule requires a larger ceiling. A
classifier need not itself be typable at the same ceiling. At zero the
empty history and context are valid and the sort rule has no instance.

### Polymorphic claims and assignment-dependent ceilings

For a fixed finite claim `J` including its declarations and dependencies,
number its scoped parameters `u₀,u₁,…`. Let `FS` consist of assignments
that are zero beyond some finite position. The polymorphic claim means

```text
∀ρ ∈ FS. ∃B ∈ ℕ. ∀N ≥ B. J holds at (ρ,N).
```

An arbitrary assignment agrees with one in `FS` on all parameters of
this claim. Their values are unbounded. For `Sort u : Sort (succ u)`
one may take `B = ρ(u)+1`. Raising the ceiling leaves the level values
and the source witnesses unchanged. It relaxes only numerical bounds.
All dependencies, intermediate classifiers and local formation premises
count towards the bound.

## 2. Typing

### Contexts, variables, constants and sorts

The empty context is valid over an admitted environment. To extend a valid
`Γ` by a fresh assumption `x : A` require `Γ ⊢ A type`. For a local
definition `x : A := v` also require `Γ ⊢ v : A`. In a longer context
weaken earlier expressions across intervening binders. A local definition
supplies the equation `x ≡ v : A` there.

| Rule | Premises | Conclusion in `Γ` |
|---|---|---|
| Variable | An entry for `x` has weakened type `A`. | `x : A` |
| Sort | `ℓ ≈ ℓ′` and `ρ(ℓ) < N`. | `Sort ℓ ≡ Sort ℓ′ : Sort (succ ℓ)` |
| Constant | `c.{ū} : A` is declared, both level lists have the right arity and scope, their instances fit `N` and `ℓ̄ ≈ ℓ̄′` componentwise. | `c.{ℓ̄} ≡ c.{ℓ̄′} : A[ℓ̄/ū]` |

Universes are noncumulative. An inequality of levels does not convert a
term at one sort to a term at another.

### Products, functions and application

In these rules `i = ρ(ℓ)` and `j = ρ(m)` are at most `N`. Equivalently
the sort annotations in the premises may be read as `Sort ℓ` and
`Sort m`, with `Sort (imax ℓ m)` in the product conclusion. The left
domain fixes the common context for the body comparison.

```text
Γ ⊢ A ≡ A′ : Sort i       Γ,x:A ⊢ B ≡ B′ : Sort j
────────────────────────────────────────────────────────── Product
Γ ⊢ (Π x:A, B) ≡ (Π x:A′, B′) : Sort (imax i j)

Γ ⊢ A ≡ A′ : Sort i       Γ,x:A ⊢ B : Sort j       Γ,x:A ⊢ b ≡ b′ : B
────────────────────────────────────────────────────────────────────── Lambda
Γ ⊢ (λ x:A, b) ≡ (λ x:A′, b′) : Π x:A, B

Γ ⊢ A : Sort i       Γ,x:A ⊢ B : Sort j
Γ ⊢ f ≡ g : Π x:A, B       Γ ⊢ a ≡ a′ : A
────────────────────────────────────────────────────────── Application
Γ ⊢ f a ≡ g a′ : B[a/x]
```

An application uses the result type instantiated at the left argument.
Retain both formation premises even when the function type is exposed
by conversion. More generally, checking an argument list against a
telescope means checking each successive application at its current
product, checking the argument at that domain, then substituting it
in the remaining type. Partial applications use the same rule.

Products into `Prop` remain in `Prop` for any admitted domain. For
example `λ P:Prop, λ p:P, p` has type `Π P:Prop, P → P` at ceiling 1.

### Changing types and checking a let

```text
Γ ⊢ s ≡ t : A       Γ ⊢ A ≡ B : Sort i
─────────────────────────────────────── Conversion
Γ ⊢ s ≡ t : B

Γ ⊢ A : Sort i       Γ ⊢ v : A       Γ,x:A:=v ⊢ b : B
──────────────────────────────────────────────────────── Let
Γ ⊢ (let x : A := v in b) : B[v/x]
```

The body may use the local unfolding. In `P : Prop, h : P`, the expression
`let X : Prop := P in (λ y:X, y) h` has type `P` because `X ≡ P : Prop`
inside the let.

## 3. Environments

An environment is an ordered sequence of declarations. The empty history
admits the empty environment. Each extension checks fresh, distinct names,
scoped universe parameters and closed expressions in the preceding
environment. Earlier names keep their meanings. The new public entries
are either one ordinary declaration, one complete inductive block or an
instance of a primitive scheme in §5. Equations are available only for
the declarations and universe instances that supply them.

| Ordinary declaration | Premises over the preceding environment | Public operation |
|---|---|---|
| Axiom `c : A` | `A type` | Lookup at `A`. |
| Transparent definition `c : A := b` | `A type` and `b : A` | Lookup and unfolding at `A`. |
| Opaque definition `c : A := b` | `A type` and `b : A` | Lookup at `A` with a sealed body. |
| Theorem `c : P := p` | `P : Prop` and `p : P` | Lookup at `P` with a sealed proof. |

Axioms are explicit assumptions. No equality rule follows simply from
declaring a constant of an identity type.

### Families and constructors

One block declares a nonempty ordered list of families, their constructors
and their generated recursors. Its parameters `p̄ : P` form a shared
dependent telescope. Family `a` has its own index telescope `Iₐ(p̄)`.
In the following schema `Π` over an empty telescope is the identity.

```text
Fₐ : Π (p̄ : P) (ī : Iₐ(p̄)), Sort h
C  : Π (p̄ : P) (x̄ : D_C(p̄)), Fₐ p̄ r̄_C(p̄,x̄)
```

1. **Header agreement.** Check the headers over the predecessor `E`,
   including the formation of each binder. The families share universe
   parameters and universally equal result levels. Compare corresponding
   parameter domains by typed definitional equality under the preceding
   parameters. Index telescopes can have different lengths, including zero.
2. **Constructor typing and size.** Temporarily assume the original
   headers at their declared types. Call this environment `E_sig`.
   Check each constructor's parameter prefix against the shared
   one by typed comparison. Check all fields in order, then the saturated
   result at its declared owner with the common universe instance and
   the parameter variables unchanged. Result indices may depend on fields.
   Require the tail after parameters to have type `Sort h`. For a field
   whose type has sort `Sort d`, require `d ≼ h` unless `h ≈ 0`.
   This size check excludes the shared parameters. A family may have
   no constructors.
3. **Expansion.** Apply the nested expansion and positivity rules below.
   Check all expanded headers over `E` by the same header test. Write
   `E_exp` for `E` extended by these headers, including the fresh copies.
   Check the expanded constructors over `E_exp` by the same constructor
   test, including every successive family application. In both `E_sig`
   and `E_exp` each temporary header provides only its type.
4. **Public restoration.** Restore the original family and constructor
   expressions and check the recursor groups in their public vocabulary.
   Admit the original headers, constructors and complete groups together,
   in that order. Internal checks expose no partially declared block to
   another transaction.

The parameter count belongs to the declaration. It determines the split
between fixed arguments and indices, and between constructor parameters
and fields. It cannot be inferred from the final type alone.

The sort of the constructor tail follows from the field bounds. Starting
with the result in `Sort h`, each preceding field gives `imax d h ≈ h`
by the product rule, either because `h ≈ 0` or because `d ≼ h`.

### Nested expansion

Start with the written constructor telescopes after the common parameters.
Identify nested applications **before** reducing field types for positivity.
Use the following closure, starting with just the declared families.

1. **Nested occurrence and scope.** Visit the declared families and
   their constructors in declaration order. Visit applications from
   the outside in, reading arguments from left to right. A nested
   instance is an application `J q̄ j̄` of an earlier inductive family
   whose full parameter list `q̄` contains a family being defined.
   Here `j̄` denotes the remaining arguments. The fixed arguments `q̄`
   may depend on the block parameters. They must be independent of local
   constructor fields and of binders introduced inside a field. The
   varying indices are checked separately.
2. **Instance identity.** Use the earlier declaration, its universe
   arguments and the written fixed arguments in the common parameter
   context to identify the instance. Share structurally identical
   instances after renaming binders.
   Keep the member and the chosen position for each occurrence. Distinct
   specializations can require distinct motives even if their carrier
   types are definitionally equal. Indices select fibers of that instance.
3. **Whole-group specialization.** For a new instance, apply
   [K.52](#guard-k52) to **every member** of the earlier mutual block.
   Specialize all their constructors at the same universe and parameter
   arguments. Give each copy the current block parameters followed by its
   own specialized indices. Check the resulting header by
   [N2](#guard-n2) and [N3](#guard-n3).
   Replace the application by the selected copy at `p̄` and `j̄`.
   Retain the inverse replacement for the family, the corresponding
   constructors and their arguments.
4. **Finite closure.** Process the specialized constructor telescopes
   in turn, including further nesting exposed by substitution. Reuse
   the registered copies on recursive returns. Take the finite closure
   generated by these steps, with no unrelated families, no omitted
   siblings and no fixed depth bound. Add groups in order of
   discovery, preserving the earlier block's member and constructor order.

An earlier type appearing without a recursive occurrence in its parameters
does not by itself create an auxiliary. In `List α → List (Tree α) → Tree α`
only the second field induces a list motive. In `List (List T)` the outer
and inner lists induce separate motives. An occurrence of `T` solely in
an earlier family's index does not license a nested copy.

<a id="guard-k52"></a>

### K.52 — Typing the fixed prefix in the common parameter context

When we replace `J q̄ j̄` by a copy applied to `p̄` and `j̄`, the arguments
`q̄` disappear from that application. We need to know that `J q̄` itself
is well typed, even if some parameter tuple admits no index tuple
or no values for the constructor fields.

Let `Γₚ = (p̄ : P)` be the shared telescope from the first original header.
Use its variables in place of each constructor's parameter binders.
Write the fixed arguments in the original vocabulary, undoing any private
replacements. For each member `J`, instantiate its universe parameters at
the recorded levels `ℓ̄` and write its type as

```text
J.{ℓ̄} : Π (z₁ : A₁) … (zₘ : Aₘ(z₁,…,zₘ₋₁)) (j̄ : I(z̄)), Sort s .
```

Supply the `m` fixed arguments. At position `r` let `σᵣ` substitute
`q₁,…,qᵣ₋₁` for the preceding binders `z₁,…,zᵣ₋₁`. Require the first
judgment below at every position, with the formation and application
premises of §2. The second judgment is the result after `m` applications.

```text
E_sig ∣ Γₚ ⊢ₙ qᵣ : Aᵣ[σᵣ]                    (1 ≤ r ≤ m)
E_sig ∣ Γₚ ⊢ₙ J.{ℓ̄} q̄ : Π (j̄ : I(q̄)), Sort s
```

**Available declarations.** Use only the predecessor and the original
family headers. No new constructor, projection, recursor or computation
rule is available.
Keep the prefix judgment with the specialization. A repeated occurrence
uses the same judgment. Check the actual indices separately where the
occurrence appears. Absence of a free field variable settles scope alone.

**Example.** Let `Slot (A : Type) (a : A) (X : Type) : Nat → Type`
be an earlier family. For `T (n : Nat) : Type` consider a field
`Slot Nat n (T n) k` following a field `k : Nat`. In the context
`n : Nat` the prefix `Slot Nat n (T n)` has type `Nat → Type`.
Substitution of `Nat` for `A` makes the required type of `a` be `Nat`.
Using `false` for `a` passes the scope test and fails K.52. Using
`k` for `a` fails the scope test even though `k` is a legal index.

**Source.** Lean [opens the first header](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1126-L1143),
[records the prefixes](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1064-L1097) and
[checks each prefix](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1303-L1312) with
`res.m_params_lctx`. Its [application check](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/type_checker.cpp#L173-L187)
substitutes each argument into the remaining type.
Lean runs this check in the restored global `new_env`. The choice of
`E_sig` here follows the staging of con-leche's
[block pass](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/BlockTail.lean#L44-L62), which uses family headers and
[typed variables for the families](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/Positivity.lean#L161-L172).
The name **K.52** comes from its [group check](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/Positivity.lean#L786-L803).
The [successive argument checks](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/Positivity.lean#L105-L143) use each
member's own telescope. The two global environments differ. No general
rule for dropping declarations from a derivation is assumed.

### Formation of a specialized header

Suppose K.52 gives the prefix `J q̄` above. Its copy will have header
`Π (p̄ : P) (j̄ : I(q̄)), Sort s`. Apply the two parts of the header
test that matter for this specialization.

<a id="guard-n2"></a>

**N2 — Index independence.** Require `E ⊢ₙ Γₚ, j̄ : I(q̄) ctx`.
Every index domain must form in the predecessor over the common
parameters and preceding indices. K.52 alone forms the remaining
telescope in the larger environment `E_sig`. For example, a family
`AtValue (A : Type) : A → Type` gives a well-typed prefix
`AtValue T` for a new `T : Type`. Its copy would need an index
binder of type `T` before `T` was declared. That fails N2.
By contrast, the index domain of `Slot Nat n (T n)` is `Nat`.

<a id="guard-n3"></a>

**N3 — Result agreement.** Require `s ≈ h` after the recorded level
substitution. Every copy joins the same mutual block, so this is
exactly the header comparison with the first original family.
Its consequence for an outside recursor is [Q1](#guard-q1).

**Source.** Lean [forms each copy](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1086-L1097) and
[checks the headers before extending the environment](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L856-L868).
Con-leche calls the corresponding tests
[N2 and N3](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/Positivity.lean#L591-L633). Its N2 tests for occurrences,
and its N3 uses symbolic level comparison. The rules here state
formation and universal equality in the language of §§1–2.

### Weak-head computation

A constructor field may be written as `choose T`. To decide whether this
field supplies an induction hypothesis we must know how `choose` computes.
The judgment below specifies which computations can expose a recursive
occurrence. It leaves the full [typed equality](#4-definitional-equality)
available for checking types.

```text
E ∣ Γ ⊢ₙ t →wh u : A       one weak-head step
E ∣ Γ ⊢ₙ t →wh* u : A      a finite sequence, possibly empty
```

The one-step judgment is the least relation generated by the principal
steps and contexts below. Each step carries a derivation of
`E ∣ Γ ⊢ₙ t ≡ u : A` using the indicated law, its typing premises and the
appropriate congruences. Align dependent classifiers by typed conversion.
Each prefix of an application must type check. For a sequence keep a
common classifier, using conversion where necessary. In particular

```text
Γ ⊢ t →wh* u : A
──────────────────
Γ ⊢ t ≡ u : A .
```

This implication follows by induction on the sequence using transitivity.
An equality proof alone gives no step. In a temporary environment the new
headers have only their types. The head rules for global operations use
the predecessor.

#### Principal steps

* Contract a β-redex or a let by capture-avoiding substitution. Unfold a
  local definition in its scope or a transparent declaration at the
  given instance. Opaque names have no unfolding step.
* On a fully supplied recursor with an exposed constructor, select the
  owner's [generated row](#constructor-computation). Use the parameters,
  motives and methods from the recursor and the actual fields from the
  constructor. Check the two lists of arguments, including the index
  comparisons. The right side is the generated expression. The typed
  comparison that validates a stored row gives no choice of a different
  right side here.
* Select a legal field of an exposed constructor by the
  [projection rule](#projection-typing-and-conversion). Contract the two
  primitive [quotient equations](#quotients) from left to right when
  the major premise is an exposed quotient constructor.
* Expose `numeral(0)` as `zero`, `numeral(k+1)` as `succ (numeral(k))`,
  and a string literal by the expression in [§5](#literals). A numeral
  and its finite constructor spelling can be read as the same numeral
  for a numerical pattern. There is no reverse packing step.
* Apply a [numerical computation](#natural-number-computation) on two
  numerals or an open equation from left to right when its displayed
  constructor patterns match. For an arithmetic name with a transparent
  body, unfolding is also available. The primitive quotient operations
  have their own declarations. Constructors, recursors and quotient
  primitives have no second, transparent body.
* The following two rules also contract a recursor at its major premise.
  In both cases use the very same row and typing checks as for ι.

**K-like reduction.** The expanded block has one family, its result
level is universally zero, and it has a unique constructor with **no
fields** after the parameters. At the actual parameters the constructor
must have the major's type, including the indices, by typed conversion.
For a major `h` at that type the rule is

```text
R p̄ M m ī h →wh m .
```

Proof irrelevance identifies `h` with the canonical constructor proof.
Application congruence and ι give the displayed equality, with conversion
at the motive. A constructor with fields may qualify for elimination into
data and still have no K-like step.

**Structure contraction.** Suppose the major `z` belongs to a
nonrecursive, unindexed data family with one constructor, at a positive
result level. Require all the projections and the reconstruction judgment
of [structure η](#projection-typing-and-conversion). Replace the fields
of the row, in order, by the projections of `z`. With one motive and
method and fields numbered from zero this reads

```text
R p̄ M m z →wh m z.0 … z.(k−1) .
```

For a group use the selected method with the full shared prefix.
Check each projection at its successively substituted type. There are
no recursive fields in this row. Structure η, congruence and ι justify
the step, including the case of no fields.

#### Where a step may occur

The one-hole contexts are generated by

```text
H ::= □ | H a | proj[S,j] H
    | Rₐ p̄ M̄ m̄ ī H
    | Quot.lift f h H | Quot.ind P g H
    | op (succᵏ H) t | op t (succᵏ H)
```

All suppressed parameters are fixed. The final two forms are for a
designated numerical operation inspecting a numerical argument. Here `k ≥ 0` and
`succ⁰ H = H`. This permits recognition of a numeral down its successor
spine in that operand. In a recursor context the hole
is exactly the major premise. Extra arguments are left in place by
`H a`. Plug a principal contraction into a context only with the typed
congruence and conversion derivation for the entire step. For example,
changing the major may change the written result type.

There is no general argument context `f H`. A head step cannot enter a
binder, a branch awaiting selection or the parameters of a neutral
family application. Symmetry, transitivity, arbitrary proof replacement
and η-expansion are rules of equality. Only the directed contractions
listed here are head computations. No priority between applicable steps
is required.

#### Examples of recursive fields

* Let `Flag : Prop` have a single constructor `yes : Flag`. Take an
  opaque proof `f : Flag` and put `choose P := Flag.rec (λ _ => Prop) P f`.
  K-like reduction exposes `P` without opening `f`. A constructor
  `step : choose T → T` therefore receives an induction hypothesis for
  its argument. If this is the only constructor of `T : Prop`, there
  is still no starting rule from which to derive `T`.
* Let `Pack` be a record with fields `a b : Prop` and let `z : Pack`
  be opaque. The field type `Pack.rec (λ _ => Prop) (λ a b => T) z`
  contracts to `(λ a b => T) z.0 z.1` and then to `T`. The method
  `λ a b => a` instead leaves the projection `z.0`. On a constructor
  `mk A B`, direct ι and contraction through projections both yield
  `A` when that projection is demanded.
* Let `Tag : Prop → Prop` have constructor `mk : Π P:Prop, Tag P`,
  with `P` an index. Let `wrap P : Tag P` be opaque and define `read`
  by the recursor with `read P (mk P) ≡ P`. Proof irrelevance and
  transitivity show `read P (wrap P) ≡ P`. The constructor has a field.
  Thus `read T (wrap T)` gets stuck with `T` still inside the expression.
  It does not exhibit a positive recursive endpoint.

### Strict positivity

Let `S` contain all original and auxiliary families. For each constructor
field type `T` in the expanded block, give a finite typed exposure
`Γ ⊢ T →wh* U : Sort d` by the [head rules](#weak-head-computation).
Apply the following test to the exposed expression, written `T` again
in the display. Stop at an ordinary type as soon as it is free of `S`.
In the product case start a fresh exposure in the extended context.
Use the selected occurrence from expansion when the endpoint is a copy.
The witness is one finite sequence at each step. No assertion about
termination of other paths is required.

```text
positive_S(T)
  T contains no occurrence of S                 ordinary
  T = Π x:B, D   and B contains no S             check positive_S(D) under x:B
  T = Fₐ p̄ ī    with Fₐ in S                   check the saturated endpoint
  otherwise                                     reject
```

An endpoint must use the block's universe arguments, the unchanged
parameter variables and well-typed indices free of occurrences of `S`.
The same index condition holds for a constructor result. Check occurrences
against all members together. Each field ending in a recursive endpoint
has one target, including under any telescope of function arguments.
Reclassify fields after specializing an earlier constructor. For example
the head of a specialized list cons can itself become recursive.

Thus `Nat → T` is positive. Both `T → Nat` and `(T → Nat) → Nat`
fail the domain test. A parameter `G : Type → Type` supplies no inductive
declaration justifying `G T`. If `Contra α` stores `α → Nat`, expanding
`Contra T` exhibits the forbidden domain.

<a id="guard-u4"></a>

### U4 — Compact constructor presentation

Read each expanded constructor in two contexts. The full context contains
the parameters and all preceding fields. The compact context retains
the parameters and the ordinary fields, with their compact types.
Under a recursive function field extend both contexts with its current
inputs. For each ordinary field domain, recursive input domain and
argument of a recursive or result family application, require a
representative `r` in the compact context using only earlier globals.
With `ι` the weakening into the full context, require

```text
E     ∣ Γcompact ⊢ₙ r : Acompact
E_exp ∣ Γfull    ⊢ₙ original ≡ ι(r) : Afull .
```

For domains the classifiers are the same sort. If the family level
`ρ(h)` is positive, the sort level of each ordinary field domain and
each recursive input domain must be at most `ρ(h)`. For arguments,
instantiate the classifiers in order at their respective earlier arguments, using
typed conversion in the full context. Thus ordinary dependent fields
such as `a : A, y : B a` are allowed. A later type depending essentially
on a recursive value fails the check. The recursive value remains
available to the constructor method and its induction hypothesis.

Apply this rule to the expanded endpoint. The fixed arguments of the
earlier family are part of the specialization that created the copy.
For example the endpoint for `List (Tree α)` is the auxiliary applied
to `α`. Requiring `Tree α` itself to be an earlier type would exclude
the very occurrence being expanded.

**Source.** Con-leche calls the [independence test](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/Positivity.lean#L716-L724)
U4 and applies it to [original constructors as well as copies](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/Positivity.lean#L1026-L1055).
It looks for uses of a recursive field in the remaining telescope
after its positivity traversal. Here the witness is a typed comparison
to a representative in a smaller context. The size clause records the
bounds on the domains actually used, corresponding to con-leche's
[field bounds after positivity](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/BlockInstall.lean#L226-L247).
Equivalence of these formulations is not assumed.

<a id="guard-q1"></a>

### Q1 — Outside-component universe agreement

For each auxiliary whose original family belongs to an earlier block,
instantiate that family's result level at the selected universe arguments.
Require its ground value to equal the new block's result level `ρ(h)`.
This concerns the **family** universe. The motive has its own elimination
level. Q1 places no condition on an ordinary field such as `Nonempty Nat`
in a data constructor.

**Source and relation to N3.** Con-leche's
[Q1 check](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/RecCheck.lean#L277-L290) compares the instantiated family's
result level with the block's when checking the recursor's major
premise. It uses a symbolic level comparison. Here Q1 records the
consequence needed at `ρ`. Indeed, if the copy's result level is
`s`, [N3](#guard-n3) gives `s ≈ h`, so `ρ(s) = ρ(h)`.
Every outside component in this calculus comes from such a copy.
Q1 therefore excludes no further blocks once expansion has passed.
Agreement at one assignment alone would not prove N3.

### Elimination into propositions and data

Each group has one motive result level `v`. Every block permits small
elimination (`v = 0`). To permit arbitrary `v`, test the original universe
templates of the expanded declaration before choosing a ground instance.
Either of the following suffices.

* The common family level is positive under every assignment.
* The expanded declaration has exactly one family. It is empty, or it
  has exactly one constructor and **each** field after the parameters
  satisfies at least one of the following tests in the constructor context.
  * Its type is a proposition under every assignment. This is a typing
    judgment, allowing constants, applications and dependent propositions.
  * The field variable itself is a whole argument in the list of result
    indices. A proper subexpression of an index does not qualify.

Otherwise the only permitted motive result is `Prop`. Every instantiated
signature must fit the ceiling. In particular a motive ending in `Sort v`
requires `ρ(v) < N`.

For example a field of type `True` is a proof. The constructor
`mk (n : Nat) : Token n` exposes `n` as an index. Both singleton
predicates permit large elimination. The constructor
`mk (n : Nat) : Hidden (n+1)` fails that field test. The field of
`Nonempty.{u} α` may hold data at some assignments, so specializing
`α` to a proposition cannot grant it a large eliminator.

### Recursors and primitive declarations

A component is an original family or one of the selected copies. In public
expressions write `Xₐ(p̄,ī) = Fₐ kₐ(p̄) ī` for its carrier. For an
original member `kₐ(p̄) = p̄`. For a copy `Fₐ` is the actual earlier
family and `kₐ` supplies its fixed parameters in the common context.
Use the same replacement on its constructors. A peer is the recursor
selecting a particular component of this group.

Generate the following shared telescope, with one motive per component
and one method per component and constructor pair in that order. Preserve
constructor order within each component. Use the declaration's actual
owner and constructor identity to associate a method to a row in both
directions. An empty component has a motive and a peer but no methods.

```text
Mₐ : Π (ī : Iₐ(p̄)) (z : Xₐ(p̄,ī)), Sort v

For a recursive field x : Π (ȳ : B), X_b(p̄,j̄(ȳ))
IH_x : Π (ȳ : B), M_b j̄(ȳ) (x ȳ)

mₐ,C : Π (x̄ : D_C) (ih̄ : IH_C),
          Mₐ r̄_C (C kₐ(p̄) x̄)

Rₐ : Π (p̄ : P) (M̄ : Motives) (m̄ : Methods)
       (ī : Iₐ(p̄)) (z : Xₐ(p̄,ī)), Mₐ ī z
```

Here `D_C` and `r̄_C` have the indicated specialization, including
substitution of the earlier fields. The method receives all its fields
first, then one hypothesis per recursive field in field order. Ordinary
fields contribute no hypothesis. A direct child uses an empty `ȳ`.
The occurrence determines `b` before any conversion of its arguments.

Check the public signatures and every binder in its preceding context
after the constructors, before the group becomes available. Compare a
stored signature with its generated signature by typed definitional
equality, including corresponding binder domains and the whole type.
Generate one computation row per constructor of the selected component
as in §4. For this check give recursive calls the generated peer
signatures as local assumptions without computation rules. Check each
argument in order. A stored row must have the prescribed method, child
selections, arguments and arities. Require the generated body up to
renaming and typed conversion at the generated result type. Merely
giving two bodies the same type cannot justify replacing one with
the other. No other recursive calls or fresh primitive equations are
licensed.

Publish every peer with its group. Additional elimination-level instances
use the same scheme. A peer may occur partially applied in any later
declaration. Only a complete application through the major premise
selects a computation row. Other primitive declarations use the specific
signatures and equations of §5.

## 4. Definitional equality

Definitional equality is the least typed equivalence closed under the
congruences in §2, the projection rules below and the stated computation
equations. In particular, **transitivity is a rule**.

```text
Γ ⊢ s ≡ t : A                       Γ ⊢ r ≡ s : A     Γ ⊢ s ≡ t : A
────────────── Symmetry             ───────────────────────────────── Transitivity
Γ ⊢ t ≡ s : A                       Γ ⊢ r ≡ t : A
```

Reflexivity at `A` is exactly the typing judgment at `A`. All three
terms in transitivity share the same type, context, history, assignment
and ceiling. Use conversion explicitly to align classifiers. A proof
of `Eq A s t` can be eliminated by its recursor. It gives no rule of
equality reflection.

| Rule | Premises | Equation |
|---|---|---|
| β | Both product formation premises, `Γ,x:A ⊢ b : B` and `Γ ⊢ a : A` | `(λ x:A, b) a ≡ b[a/x] : B[a/x]` |
| ζ | The let premises in §2 | `(let x:A := v in b) ≡ b[v/x] : B[v/x]` |
| δ | A transparent declaration instantiated at the specified levels, or a local definition lifted to the use context | `c ≡ b : D` for the instantiated definition `c : D := b` |
| Function η | Both product formation premises, `f : Π x:A, B` and `x` fresh for `f` | `f ≡ (λ x:A, f x) : Π x:A, B` |
| Proof irrelevance | `P : Prop`, `p : P` and `q : P` | `p ≡ q : P` |

Proof irrelevance compares proofs of the same proposition. It gives no
equality between arbitrary propositions. If a recursor major is a proof
and the constructor at the required indices is available, proof irrelevance
and application congruence can replace that proof by the constructor
before computation. This use of equality does not give a general
[weak-head step](#weak-head-computation) on an opaque proof.

### Constructor computation

Write `L` for the motives and methods in the common telescope of §3.
Let `C` be a constructor at component `a`. For each recursive field
`x` with selected target `b`, form the corresponding recursive answer

```text
call_x = λ (ȳ : B), R_b p̄ L j̄(ȳ) (x ȳ).
```

For a direct child this is just `R_b p̄ L j̄ x`. The row body, applied
to the parameters, leading arguments and fields, is

```text
rhsₐ,C p̄ L x̄ = mₐ,C x̄ (call_x for each recursive field x in order).
```

Let `z = C kₐ(p̄) x̄`. Check the two argument lists separately, against
the actual recursor and constructor signatures respectively. Check
`ī` against the constructor's result indices by typed comparisons at
the successively instantiated index types. The major must have the
selected carrier at those indices. Require the complete group and the
exact constructor row in the current environment.

```text
Γ ⊢ Rₐ p̄ L ī z : T      Γ ⊢ rhsₐ,C p̄ L x̄ : T      T = Mₐ ī z
───────────────────────────────────────────────────────────────── ι
Γ ⊢ Rₐ p̄ L ī (C kₐ(p̄) x̄) ≡ rhsₐ,C p̄ L x̄ : T
```

Typed conversion can align actual arguments with their templates.
It cannot change the selected method. The indices and major determine
the result type. They are not extra arguments of the row body.

**Example.** Suppose `Tree α n` and `Forest α n b` are declared together
and a tree constructor takes `n : Nat` and `xs : List (Forest α 0 true)`.
The list is a third component. The three peers share `α`, motives and
methods, followed by two, three and one arguments respectively, counting
each major. For `h : Forest α 0 true` and a list `t` of such forests,
the list peer computes by

```text
R_list α L (List.cons (Forest α 0 true) h t)
  ≡ m_cons h t (R_forest α L 0 true h) (R_list α L t).
```

The List constructor fixes `Forest α 0 true` while the recursors
take `α`. Replacing the fixed `0` by a constructor-local `n` in the
List parameter would violate the scope condition on nested applications.

### Projection typing and conversion

Suppose `t : F p̄ ī`, where `F p̄ ī` is a saturated application of a
family with exactly one constructor `C`. The projection name must identify
`F`. Instantiate the constructor telescope at `p̄` using the declared
parameter count. Write `t.j` for `proj[F,j] t`, with zero-based field indices.

* Start with `field₀(t) ⇒ T` for this instantiated telescope.
* Given `fieldⱼ(t) ⇒ Π x:A, B`, advance to `fieldⱼ₊₁(t) ⇒ B[t.j/x]`
  using the legal projection `t.j : A`. If `x` does not occur in
  `B`, skip that field without projecting it.
* At such a binder infer `t.j : A` when `A type`. If the subject's
  type is a proposition, the selected field type and every field type
  used in a dependent step must themselves be propositions.

Equal subjects give equal legal projections at a common field type,
using typed conversion of the induced field types. On a constructor,
`(C p̄ x̄).j ≡ xⱼ` at that type. Check both endpoints. For a dependent
pair with fields `a : A` and `b : B a`, the second projection has
type `B t.0`. A data witness of an existential proposition cannot be
projected out.

**Structure η.** For a nonrecursive, unindexed family with one constructor,
if every projection is legal and the rebuilt term has the same type,
then `t ≡ C p̄ t.0 … t.(k−1) : F p̄`. For zero fields the projection
list is empty. This η rule has a narrower domain than projection typing.

## 5. Quotients, literals and arithmetic

A primitive rule uses the designated declarations of the stated types,
with all dependencies and argument types checked in the same environment.
Each role has a unique declaration at the indicated instance. Spelling
a name or supplying a term of the same type cannot confer a primitive
equation. All displayed equations require both endpoints at the common
type and are closed under the conversion rules of §2 and §4.

### Quotients

Use the identity family `Eq A a b` with constructor `Eq.refl A a`
at `Eq A a a`. For `α : Sort u`, `r : α → α → Prop` and `β : Sort v`
the quotient declarations have the following signatures, with shared
parameters shown where needed.

```text
Quot r      : Sort u
Quot.mk r   : α → Quot r
Quot.lift   : Π (f : α → β), (∀ x y, r x y → Eq β (f x) (f y)) → Quot r → β
Quot.ind    : Π (P : Quot r → Prop), (∀ x, P (Quot.mk r x)) → ∀ q, P q
```

The constructor equations are

```text
Quot.lift f h (Quot.mk r x) ≡ f x : β
Quot.ind P g (Quot.mk r x)  ≡ g x : P (Quot.mk r x).
```

The first equation requires the proof `h` of respectfulness. The
second compares proofs. A principle asserting that related elements
have equal images in the quotient (`Quot.sound`) is an explicit source
axiom when used. It does not equate the two representatives by conversion.

### Literals

Use the designated `Nat : Type` with constructors `zero` and `succ`,
`Bool : Type` with constructors `false` and `true`, and the list
family with its parameters, `nil` and `cons`. Their usual inductive
declarations and generated eliminators satisfy §3. In particular the
natural constructors have types `Nat` and `Nat → Nat`.

* For each natural `k`, `numeral(k) : Nat`. The equations are
  `zero ≡ numeral(0)` and `succ (numeral(k)) ≡ numeral(k+1)` at `Nat`.
* A string literal has type `String`. Decode its well-formed UTF-8 bytes
  to Unicode scalar values, excluding surrogate code points and values
  above U+10FFFF. The literal equals `String.ofList chars` at `String`,
  where `chars` is their ordered list built with `Char.ofNat` and the
  list constructors. The designated types `Char` and `String` are in
  `Type`, with `Char.ofNat : Nat → Char` and
  `String.ofList : List Char → String`.

### Natural-number computation

The designated binary operations take two natural numbers. On numerals
they reduce at `Nat` to the numeral for their mathematical result, or
at `Bool` to the designated truth value for the comparisons.

| Operations | Value at `m,n` |
|---|---|
| `add`, `sub`, `mul`, `pow` | Sum, subtraction truncated at zero, product and power, with `0⁰ = 1`. |
| `div`, `mod`, `gcd` | Euclidean quotient and remainder, and greatest common divisor. At divisor zero the quotient is zero and the remainder is `m`. The gcd of two zeros is zero. |
| `land`, `lor`, `xor` | Bitwise conjunction, disjunction and exclusive disjunction on binary digits with leading zeros. |
| `shiftLeft`, `shiftRight` | Multiplication and floor division by `2ⁿ` respectively. |
| `beq`, `ble` | Boolean tests for `m = n` and `m ≤ n` respectively. |

The following open equations also hold for `x,y : Nat`. Write `s`
for successor. The operations in a right-hand side refer to the same
designated declarations. Ordinary transparent definitions remain subject
to δ reduction.

| Operation | Equations |
|---|---|
| Addition | `x + 0 ≡ x` and `x + s y ≡ s (x + y)` |
| Multiplication | `x * 0 ≡ 0` and `x * s y ≡ x * y + x` |
| Power | `x ^ 0 ≡ 1` and `x ^ s y ≡ (x ^ y) * x` |
| Subtraction | `x − 0 ≡ x` |
| Boolean equality | `beq 0 (s y) ≡ false`, `beq (s x) 0 ≡ false` and `beq (s x) (s y) ≡ beq x y` |
| Boolean order | `ble 0 y ≡ true`, `ble (s x) 0 ≡ false` and `ble (s x) (s y) ≡ ble x y` |

## Guide to the guards

The names below locate the conditions in §§3–5. The references point
to Lean 4.36.0 and con-leche at the commits in the links. K.52, N2,
N3, U4 and Q1 are con-leche's labels. The other names describe the
checks in this specification. This guide adds no admission premises.

### Admitting a block

| Condition | Origin and scope |
|---|---|
| [Header agreement](#families-and-constructors) | Lean [checks all headers before installing them](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L856-L868). It [compares corresponding parameter domains and result levels](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L242-L292). Index telescopes may differ. |
| [Constructor typing and size](#families-and-constructors) | Lean [checks the expanded constructors](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L444-L485). Con-leche [checks the written constructors at the family headers](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/BlockInstall.lean#L175-L208), including [field sizes and the result application](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/SumInstall.lean#L77-L108). Here the two presentations are checked at their respective headers. |
| [Nested occurrence and scope](#nested-expansion) | Lean [inspects the fixed arguments](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1006-L1043). At least one contains a current family. None may use an enclosing binder beyond the shared parameters. An occurrence solely in an index cannot trigger copying. |
| [Instance identity and finite closure](#nested-expansion) | Lean [compares written prefixes and copies all siblings](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1054-L1119), then [visits the added constructors](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1136-L1167). Finite completion witnesses this traversal. There is no numerical limit on nesting depth. |
| [K.52 · Fixed-prefix typing](#guard-k52) | Lean [checks each removed application](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1303-L1312) in the common local context. Con-leche [checks every member at the same arguments](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/Positivity.lean#L792-L807). The rule above specifies which globals are available. |
| [N2 · Index independence](#guard-n2) and [N3 · Result agreement](#guard-n3) | Lean [forms the specialized header](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1086-L1097) and subjects it to header agreement. Con-leche's [N2 and N3](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/Positivity.lean#L591-L633) check the specialized index telescope and result universe. N2 concerns the types of the index binders. |
| [Strict positivity and endpoint uniformity](#strict-positivity) | Lean [examines the reduced field](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L414-L441) and [checks the family application](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L369-L389). At recursive endpoints and results, the indices themselves must be free of the expanded families. |
| [U4 · Compact presentation](#guard-u4) | Con-leche [checks later uses of recursive fields](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/Positivity.lean#L716-L724). The rule here asks for typed representatives and their size bounds. |
| [Q1 · Outside-component universe agreement](#guard-q1) | Con-leche [checks the outside major](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/RecCheck.lean#L280-L288). Here N3 supplies the ground equality. |
| [Subsingleton elimination](#elimination-into-propositions-and-data) | Lean [tests the entire expanded block](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L509-L566) and checks each field of a sole constructor for proof status or recovery as a whole index. |
| [Public restoration and complete groups](#recursors-and-primitive-declarations) | Lean [restores the public operations](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1245-L1302) and [rechecks their expressions](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1313-L1338) within one declaration. Con-leche [installs the checked block](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/BlockTail.lean#L147-L163) as a unit. |
| [Generated signatures and rows](#constructor-computation) | Lean [generates the rows](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L736-L781) and [checks preservation of their result types](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L810-L854). Con-leche [compares generated signatures and checks rules with the peers' equations unavailable](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/GenRec.lean#L383-L440). The typed comparisons in §3 retain the selected method and recursive calls. |

### Using an admitted operation

| Condition | Origin and scope |
|---|---|
| [Directed head exposure](#weak-head-computation) | Lean's [head computation](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/type_checker.cpp#L464-L547) and [recursor reduction](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.h#L75-L119) motivate the allowed positions. Here an exposure is a finite typed path. Arbitrary conversion cannot choose recursive fields. |
| [K-like reduction](#principal-steps) | Lean [marks a fieldless singleton predicate](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L582-L605) and [checks the constructor at the major's type](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.h#L29-L48). K.52 is a separate check on nested applications. |
| [Structure contraction and η](#projection-typing-and-conversion) | Lean [recognizes a structure](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L28-L33) using [recursiveness of the block](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L295-L318). It uses projections for [η comparison](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/type_checker.cpp#L852-L868) and [contraction on a data major](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.h#L61-L72). |
| [Projection from a proof](#projection-typing-and-conversion) | Lean [checks the owner, arity, intervening dependencies and selected field](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/type_checker.cpp#L247-L292). The proof restriction also applies when a projection is needed to type a later field. |
| [Quotient elimination](#quotients) | Lean fixes [the signatures](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/quot.cpp#L47-L104) and [the constructor reductions](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/quot.h#L39-L70). The signature of `lift` requires respectfulness. The motive of `ind` is proposition-valued. |
| [Literal and operation identity](#5-quotients-literals-and-arithmetic) | Lean uses [specific literal operations](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1347-L1392) and [designated numerical heads](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/type_checker.cpp#L668-L699). The open equations in §5 follow the Prelude definitions of [addition, multiplication, power and comparison](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Prelude.lean#L1896-L2023) and [subtraction](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Prelude.lean#L2256-L2264). |

### Choices of the calculus

The finite ceiling, equality of levels at all assignments, typed
formation and conversion witnesses, and transitivity are choices of
this calculus. The rules specify mathematical computation independently
of search order and resource limits. The designation of the primitive
operations and the use of well-formed UTF-8 specify the inputs of §5.
The [comparison](lean-source-comparison.md) distinguishes these choices
from the behavior of either checker.
