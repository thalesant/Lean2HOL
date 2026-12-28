# Audit of the Lean source calculus

December 24, 2026 · [Specification](lean-source-calculus.md) ·
[Guide to the guards](lean-source-calculus.md#guide-to-the-guards) ·
[Scope of the interpretation](lean-source-limitations.md) ·
[Executed reference tests](evidence/lean-source-calculus-20261218/README.md)

**Verdict.** The specification describes an idealized, bounded, typed
calculus for elaborated Lean terms. It states general mutual induction,
nesting and subsingleton elimination independently of the implementation.
It deliberately closes typed equality under transitivity, evaluates level
identities extensionally and retains `(ρ,N)`. It requires K.52 for the
fixed arguments of a nested family and U4 for constructor presentations.
The expanded header check N3 implies the ground requirement Q1. These
choices preclude reading it as an exact account of which comparisons a
particular Lean executable accepts.

The [interpretation](../../docs/Lean-interpretation.pdf) starts with these
rules. Its explicit source axioms require realizations and local
assignments must satisfy their contexts.

## 1. Audit against the Lean kernel

The baseline is **Lean 4.36.0**, commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The review compared the
declarative rules with the pinned kernel sources and exercised 17 Lean
files. Six passed and eleven failed at their intended checks.
[Inputs, output and diagnostics](evidence/lean-source-calculus-20261218/README.md)
are retained. The review distinguishes reference acceptance, local
source admission and a constructed interpretation.

### Judgment and conversion

| Topic | Finding |
|---|---|
| [Levels and typing](lean-source-calculus.md#1-expressions-levels-and-judgments) | Symbolic `Sort ℓ` is legal. Ground premises abbreviate its level by `i = ρ(ℓ)`. The ceiling applies to all derivations, including intermediate sorts. The kernel checks symbolic levels without this bound. [Kernel type formation](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/type_checker.cpp#L62-L123) |
| [Dependent products and lets](lean-source-calculus.md#2-typing) | Product sorts use `imax`, application substitutes the argument into the codomain, and a let supplies its value during body checking. The declarative rules retain the domain and codomain formation judgments. This avoids assuming a global inversion theorem. [Expression checking](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/type_checker.cpp#L125-L230) |
| [Definitional equality](lean-source-calculus.md#4-definitional-equality) | The rules give typed congruence, β, ζ, δ, function and structure η, ι and proof irrelevance. A transitive chain has to share the middle term, context and classifier. Lean's operational comparison has no general transitivity guarantee. A proof of a source equality gives no reflection rule. [Comparison](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/type_checker.cpp#L837-L902) |
| Level equality | All-assignment evaluation can identify more levels than the [kernel normalization test](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/level.cpp#L478-L481). Conversely a coincidental match at one assignment cannot identify declaration templates or every occurrence of a dependency. |
| [History](lean-source-calculus.md#3-environments) | The family and its complete group of recursors are published together. Compare the [exported declaration boundary](https://lean-lang.org/doc/reference/latest/External-Kernels/#inductive-declaration). Translation of dependency selection from an export requires a separate proof. |

### Inductive declarations

The previous text allowed different index telescopes in the headers but
silently lost them in the recursor and auxiliary computation rules. It
also described general positivity while enforcing one List layer.
The revised rules in sections 3 and 4 follow one declaration from the original
headers to its public equations.

| Check | Finding and consequence |
|---|---|
| Parameters and indices | [Headers](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L242-L293) share parameters and a result universe. [Constructor checks](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L444-L485) compare parameter types by conversion, check field sizes and require a saturated result at the right member. The target keeps the parameter cut, each member's own indices and the original universe expressions. |
| Nesting | The [nested pass](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1006-L1167) uses the written fixed arguments in a common binder context, copies the whole earlier mutual group and processes newly specialized constructors. It rejects a fixed argument mentioning a constructor-local field. Varying an index of the container is a different operation. There is no chosen depth bound. |
| Strict positivity | After expansion, [check all members together](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L369-L441). Reject a recursive occurrence in a function domain even under two arrows, and reject an occurrence in an index. The reference tests also expose negativity through a container. A finite set of names alone does not prove that discovery terminates under specialization. |
| Identity and restoration | The [structural lookup](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1064-L1097) precedes typed comparison. In the [two-motive example](one-list-two-motives.md) merging convertible List instances changes the answer on identical inputs. Restore the [original families and constructors](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L904-L963) and keep the selected peer at each occurrence. |
| Generation and computation | The [shared methods](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L620-L706) take fields first and recursive answers in field order. Each [peer and equation](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L725-L809) uses its own indices. The constructor's fixed arguments can differ from the recursor's common parameters. The [combined example](evidence/lean-source-calculus-20261218/Ideal.lean) exercises all six equations of three peers. |
| Subsingleton elimination | The [kernel rule](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L509-L566) inspects the unspecialized declaration. If it can be Prop-valued, large elimination requires one family and either no constructors or a single constructor with every field proof-valued or itself a whole index. `True` and `P x` are valid proof types. [Hidden](evidence/lean-source-calculus-20261218/HiddenIndex.lean) distinguishes `n` from `n+1`. The more restrictive [K-like reduction test](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L582-L605) is a separate operation. |
| [K.52](lean-source-calculus.md#guard-k52), [U4](lean-source-calculus.md#guard-u4) and [Q1](lean-source-calculus.md#guard-q1) | These concern three different objects. K.52 types a family prefix, U4 controls dependencies between fields, and Q1 compares family universes. The following analysis distinguishes their origins. |

### Which assumptions are available when a prefix is checked?

In a field `J q̄ j̄`, expansion removes the earlier family's fixed
arguments `q̄`. Checking the resulting constructor does not by itself
type those arguments. The [K.52 rule](lean-source-calculus.md#guard-k52)
specifies both the local context and the global environment of a
separate judgment. These are independent questions.

* **Local context.** Lean [opens the first header](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1126-L1143),
  [renames and registers the prefix for each member](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1064-L1097)
  and [associates each private name with that prefix](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L875-L888).
  In [`environment::add_inductive`](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1303-L1312) it calls
  `tc.check` at `res.m_params_lctx`. This is [checking mode](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/type_checker.cpp#L364-L367).
  At each [application](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/type_checker.cpp#L173-L187) the checker compares
  the argument type with the current domain and substitutes the argument.
  Neither constructor fields nor the remaining indices are in scope.
* **Global environment.** Lean performs that call after restoring public
  declarations in `new_env`. The calculus uses `E_sig`, with only the
  original headers added to the predecessor. This allows us to interpret
  a prefix at arbitrary interpretations of those headers, before justifying
  any new constructor or recursor. Con-leche provides the precedent for
  that order. Its [block pass](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/BlockTail.lean#L44-L62) uses the
  [environment of the type formers](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/BlockInstall.lean#L175-L187).
  The [K.52 call](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/Positivity.lean#L786-L807) checks the group
  [member by member](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/Positivity.lean#L105-L143), representing families
  by variables. Its [choice of context](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/Positivity.lean#L810-L838)
  can also retain enclosing family variables for a nested specialization.
  Our judgment uses the restored public expressions directly.

The common local context agrees with Lean's check. Derivability over
`E_sig` is explicit in our rule. A derivation using only declarations
and laws already available there can be replayed there by induction on
the derivation. Free variables in the final expression alone cannot
justify this argument. In particular transitivity can use an intermediate
term absent from both endpoints. We have no general theorem that every
successful check in Lean's restored environment yields such a derivation.

The [kernel experiment](evidence/fixed-prefix-20261224/README.md) keeps a
local index legal and varies just one fixed argument. It separates a
dependent type mismatch from an out-of-scope argument. The other
seventeen [reference cases](evidence/lean-source-calculus-20261218/README.md)
also reproduced their expected verdicts.

### Distinctions that matter for guard coverage

* **Written occurrences and exposed endpoints.** Lean additionally
  [scans all written occurrences](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L112-L152)
  [before expansion](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L1223-L1240). Even an occurrence
  erased by reduction must be applied to the block's own universe
  parameters and term parameters. Con-leche has a corresponding
  [uniformity scan](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/Positivity.lean#L1005-L1024).
  The source calculus tests uniformity at constructor results and
  exposed recursive endpoints. It omits the scan of all subexpressions.
  For example, in a constructor of
  `T (A : Type)`, the domain `(λ _ : Type, Nat) (T Nat)` can expose
  `Nat` here. Lean's scan sees `T Nat` before that step. See the
  [paired kernel inputs](evidence/fixed-prefix-20261224/Occurrences.lean).
* **Two index checks.** [N2](lean-source-calculus.md#guard-n2)
  concerns the formation of a copy's index telescope over the predecessor
  and parameters. [Endpoint validity](lean-source-calculus.md#strict-positivity)
  concerns the actual index terms in an expanded constructor. A local
  field can occur in the latter. Neither check requires an index to
  exist at every parameter tuple.
* **Two universe checks.** Con-leche names
  [N3](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/Positivity.lean#L591-L633) at the specialized header and
  [Q1](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/RecCheck.lean#L280-L288) at an outside recursor major.
  Both use a symbolic comparison. Here only N3 requires universal
  agreement. Because every auxiliary comes from the checked expansion,
  its Q1 equation follows by evaluating N3 at `ρ`.
* **U4 and size.** Con-leche's [U4](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/Positivity.lean#L716-L724) looks
  for dependencies after a particular traversal. The calculus asks for
  typed comparisons in the expanded environment and bounds each compact
  domain used for a label or a recursive input. Those explicit witnesses
  are our formulation. Neither success nor failure of Lean's local
  variable test decides whether they exist.

### Weak-head computation and positivity

The [weak-head judgment](lean-source-calculus.md#weak-head-computation)
records a finite computation that exposes a field for the positivity
test. Every step justifies a typed equality. Transitivity and proof
irrelevance can establish further equalities without exposing a
recursive occurrence.

The [recursor reduction code](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.h#L75-L119)
accounts for both the K-like case and the use of a structure's
projections. The [test for a K-like recursor](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L582-L605)
requires the constructor to have no fields. An indexed proposition can
therefore admit elimination into data while a recursor on an opaque
proof still fails to expose a field. The declarative rules permit a
choice among directed computations. They specify no kernel search order
or general transitivity procedure.

The [additional tests of December 23](evidence/weak-head-20261223/README.md)
compare a fieldless proposition, an opaque record and an indexed
proposition with a field. They also exercise dependent input types
and one shared specialization of an earlier nested mutual group. Four
files pass. In the fifth the individual comparisons pass and the
positivity check rejects the recursive declaration.

### Other differences exposed by the review

* **Projection and structure η have different scopes.** The kernel
  [projection check](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/type_checker.cpp#L247-L292) can accept an
  indexed family with a single constructor. [Structure η](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L28-L33)
  uses an unindexed, nonrecursive family. Lean determines
  [recursiveness](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L295-L318) from the binder domains
  of the expanded constructors before head reduction, and gives
  [every member the same flag](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/inductive.cpp#L348-L363).
  The absence of an induction hypothesis in one method does not
  establish eligibility for structure η. The [positive](evidence/lean-source-calculus-20261218/Projection.lean)
  and [negative](evidence/lean-source-calculus-20261218/ProofProjection.lean)
  tests use actual kernel projection expressions.
* **Quotients.** The [declarations](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/quot.cpp#L47-L104) and
  [computation](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/quot.h#L39-L70) include both `lift` and `ind`.
  The second constructor equation also follows by proof irrelevance
  once both proofs are typed at the same proposition. Neither equation
  assumes judgmental equality of related representatives.
* **Natural numbers.** The [kernel](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/type_checker.cpp#L668-L699)
  computes `gcd`, `land`, `lor` and `xor` among the fourteen operations.
  See §8 of the paper for the difference between a primitive operation
  and a transparent definition with a computation rule. Resource
  caps on arithmetic evaluation belong to the checker. Literal expansion
  is specified via the designated constructors and functions, independently
  of runtime representation.
* **Scope of the review.** These checks cover declarative rules and
  selected examples. They do not prove inclusion in either direction,
  complete exporter coverage, normalization, type uniqueness, termination
  of general expansion or soundness by themselves.

### Ground instances and universal equations

The [polymorphic statement](lean-source-calculus.md#polymorphic-claims-and-assignment-dependent-ceilings)
quantifies over assignments first. A ceiling can then be chosen for the
entire derivation. There is no assumption of a common ceiling for
unbounded assignments.

A concrete universe difference is
`imax u v = imax (imax u v) v`: both sides are zero when v=0 and
`max u v` otherwise. A coincidental equality at one assignment is
weaker still. For instance `u` and `v` may agree when both are zero
even though they name two independent parameters.

## 2. Comparison with con-leche

The comparison uses the [guard audit](evidence/fixed-prefix-20261224/README.md)
at `4d3983423b57b7aa127118e1677517e5b40b959e`. The Lean test runs
above do not execute con-leche.

* **Declarative transitivity versus checker relations.** Its pinned `DefEq`
  models the comparison's control flow and has no unrestricted transitivity
  constructor. Its reduction relation does have transitivity; those are
  different relations. Our typed equality explicitly has transitivity.
  [Pinned relations](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Rules/Rel.lean#L16-L28).
* **Universe procedure.** Con-leche uses normalization and a fueled recursive
  ordering comparison, including parameter case splits; exhausted fuel is
  distinguished from a verdict. The bounded calculus uses equality under
  every valuation. The two criteria have distinct definitions.
[Pinned level algorithm](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Level.lean#L8-L26).
* **Foundations.** The one-carrier construction in §2 assumes an increasing
  sequence of large predicates. Con-leche assumes a chain of Grothendieck
  universes. The interpretation allows explicit source axioms when their
  values are supplied and proved to belong to their declared types.
  [Pinned foundation and axiom policy](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/README.md#design-of-the-checker-implementation).
* **Inductive coverage.** The target retains the compact-presentation
  and outside-universe conditions, expressed with typed representatives
  and ground family universes. It also uses component-specific index
  telescopes and the general proof-or-whole-index criterion.
  [U4](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/Positivity.lean#L716-L723),
  [Q1](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/RecCheck.lean#L280-L288).
  [Subsingleton field check](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/SumInstall.lean#L42-L66).
* **Order of checking.** The target follows the kernel's recognition
  of written nested instances before weak-head positivity checks.
  The reference walk can find further containers after reduction.
  [Reference's stated difference](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Kernel/Inductives/Positivity.lean#L175-L242).
* **Endpoints.** The [con-leche theorem](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/MainTheorem.lean)
  concerns its checker model. The paper starts from a derivation in the
  written calculus. A proof connecting a particular importer to those
  derivations would have to account for its own admission decisions.

Both interpretations use extensional semantics and proof irrelevance.
The paper's extra tags distinguish some codes with identical carriers.
They do not give general syntactic inversion of dependent products.

## 3. Comparison with the Lean Language Reference

The [type system chapter](https://lean-lang.org/doc/reference/latest/The-Type-System/)
describes a reflexive and symmetric comparison that need not be transitive.
The target chooses a typed equivalence relation. The [universe chapter](https://lean-lang.org/doc/reference/latest/The-Type-System/Universes/)
describes symbolic universe parameters. The fixed ground assignment and
finite ceiling are part of our presentation.

The [inductive types chapter](https://lean-lang.org/doc/reference/latest/The-Type-System/Inductive-Types/)
allows mutual and nested declarations and explains proof-valued and
index-recoverable fields. Those principles govern the target.
Elaboration policies such as automatic promotion
of indices, generated auxiliary definitions and the default check on
potentially Prop-valued declarations are distinct from admission of
already elaborated terms. The tests preserve the original index in
the recovery examples by disabling automatic promotion there.

The manual links follow the current documentation. Version-specific
implementation claims above refer to the pinned sources. The specification
does not cover deriving handlers, tactics, module loading, unsafe runtime
behavior or compilation.
