# Adversarial review of the one-carrier interpretation

25 December 2026 · [Paper](../../docs/Lean-interpretation.pdf) · [Source](lean-source-calculus.md) · [Kernel check](hol-light/README.md)

**Decision.** The one-carrier construction passes as a mathematical design with the axiom in §2.1.1 and the quantifiers in Theorem 9.5. The tests below rule out tempting stronger formulations. I found no need for a further restriction on the source. The axiom is a substantive increase in the assumptions of standard HOL Light. The review does not establish its consistency or constitute a full kernel check of the interpretation.

## 1. Can one coding work simultaneously?

**Attempt to force a collision.** Code the empty set at level one and again at level two. Two independent injections need agree nowhere. Using the least eligible stage makes both calls literally the same call. At a fixed stage the injection separates distinct predicates. At distinct first stages the disjoint ranges separate them. Cardinality is used twice, first for the family of small subsets of a *predicate*, then for the complement of the preceding stage. Proving the first bound only for a whole HOL type would leave a gap.

**Attempt to force a cycle.** An injection of subsets into a type might name a singleton by its own element. Only the least closed stage counts as valid. If a property holds at a code once it holds of all its members, the part of the stage satisfying that property is closed. Global injectivity is what lets this argument handle a membership witness from any later stage. Extensionality is asserted only of valid codes. Arbitrary values of the total coding outside its supported inputs confer no membership.

**Attempt to pack too much.** A countable list of successively larger universe objects cannot be collected in a valid set. Any proposed level bound would put one universe inside itself. The rule in §2.1.4 requires both a strict cardinal bound and containment in a single stage. A subset of an already small set inherits both. For a HOL image the range condition is essential. This is the most important constraint on reusing familiar set-theoretic notation.

**Attempt to use a missing top level.** The class of codes of level N is a subset of the valid stage at N, so it packs at N+1. For zero it is a finite pair. There is no attempt to put the top class in itself. Building the sort table in increasing order also avoids a circular definition of decoding.

## 2. Does every construction respect the bound?

| Part of the proof | What must have a code | Why the bound is available |
|---|---|---|
| §§2–3, types and binders | The graph on the legal domain and the set of sections when a product is represented by data | Domain and fibers lie at the positive maximum. Bound the union of the fibers first, then use the powerset of a product. Proof-valued results collapse. The unique empty function needs no evaluation of its body. |
| §4, substitution and conversion | An expression's value at a fitting assignment | Use a fixed total evaluator with restricted graphs. Being able to type a term in two ways introduces no second meaning. A projection receives only its subject. Preceding fields used in its type come from that subject in order. |
| §5, recursion | No code for the total rule collection, premise assignments, answer relation or leastness test | HOL predicates on the fixed types of §9.5 suffice. Equality of answers is required at the same indexed conclusion. Methods respect restriction to the selected positions. |
| §6, construction | Positive fibers, actual field graphs, sequences of labels, and nodes | At fixed parameters, compact shapes and their child positions give a small alphabet of paths. Finite paths give a small set of descriptions even with infinite branching. The image bound is used for one fiber. Finite views precede their sequence, which uses the coded natural numbers. Indices and the table across all parameters remain external. |
| §7, restoration | The original family's values and the fields of its nodes | Access to a field or a function output follows a finite chain of membership steps on valid codes. A missing input adds no recursive obligation. Predicates use a simultaneous leastness argument across shared positions. The finite observations used for comparison form HOL predicates. No code of all observations is needed. |
| §8, quotient and arithmetic | Classes of representatives, tagged values and the closed function graphs | Each class is a subset of the given domain. Collect the classes by an image and retain the original relation in a positive quotient's tag. Arithmetic uses iteration, the established data carriers and the designated equations. |
| §§9–10, histories and compilation | Each published value at its own instance | Tables, axioms, the predicate of realization and the entire history fold are ordinary HOL data or functions. No stage has to contain all possible interpretations. |

The source-specific arguments remain essential. The fixed-prefix judgment K.52 is available even when a later index telescope is empty. U4 supplies the compact presentations. Q1 concerns family result levels. The [comparison](lean-source-comparison.md) explains their origins. The proof never infers definitional equality from semantic coincidence and never merges induction hypotheses merely because two specializations have the same values. Positive type codes can differ on empty carriers. The full disjointness of all decoded carriers would contradict the function examples in §3.

## 3. Is the uniform theorem a single HOL proposition?

**Arity and dependent types.** A collection of theorems indexed by ML-generated product types would be insufficient. Use tagged numerical syntax, a fixed list of values for every application and a predicate for legality. The value of a binder body is a function of an extended assignment. The position of a recursive premise contains its actual finite tuple of arguments, even if the set of such tuples is infinite.

**No truth predicate for HOL.** Source primitives, checks and laws have fixed syntax with explicit substitutions. Quantification over their arguments is ordinary HOL quantification. One must never allow arbitrary HOL formulas as new rule kinds and ask the evaluator to assign them truth. The induction assertion for a prior predicate group is a theorem of the state, not a component asking the state to interpret itself.

**No circular realization premise.** Give the fold raw values at axiom keys. Test each against the interpretation of its type in the preceding state. If an axiom demands an inhabitant of falsehood the test fails. The assertion requires no prior witness that the inductive blocks or their laws are realizable. The history, its retained expansion data and the axiom table precede the choice of the term judgment in the theorem.

**No hidden computation oracle.** A least relation is an intersection of closed predicates. A unique answer is selected by choice. A directed weak-head check has a finite witness. All-assignment side conditions may keep a universal quantifier. This is a soundness proof. Executing a decision procedure for those predicates is a different problem.

**Coherence across ceilings.** Supported sets, their members, the decoder and the binder operations are fixed before a ceiling is supplied. Prefix extension preserves previous public meanings. Equality of arbitrary independently supplied histories, admission choices or axiom tables would be stronger. Theorem 9.5 needs none of those equalities.

## 4. Evidence and remaining work

The [stock script](hol-light/coherence.ml) proves a conditional theorem joining the cardinal construction, cross-level injection, well-foundedness and packing with the same witness. The [transcript](hol-light/results.txt) prints all thirteen theorems. The script does not assume a model of the source.

I reproduced the [product and label tests](evidence/interpretation-review-20261224/README.md), [arithmetic and specialization checks](evidence/interpretation-audit-20261223/README.md), [empty-input and conversion tests](evidence/unannotated-20261223/README.md), and [weak-head examples](evidence/weak-head-20261223/README.md) against their retained outputs. On Lean 4.36.0 I also reproduced all [17 reference cases](evidence/lean-source-calculus-20261218/README.md) with six acceptances and eleven expected rejections. Both [prefix experiments](evidence/fixed-prefix-20261224/README.md) produced the intended positive declarations and rejection diagnostics. These finite tests cannot establish the universal claims.

The next kernel theorem should consume the coding witness and derive stage inversion, monotonicity, universe membership and bounded images. Then use its one set of operations throughout the sort table, evaluator and signature extension. The main engineering risks are the cost of repeated expansion of definitions under binders, substitution in large rule witnesses, and the simultaneous leastness argument of §7. Keep the set API abstract after the closure lemmas and the signature interface abstract after relative soundness. The uniform theorem must consume the actual construction, including restoration and all public laws. No mathematical obstruction specific to HOL Light emerged in the review. The size of the remaining formal proof is a genuine project risk.
