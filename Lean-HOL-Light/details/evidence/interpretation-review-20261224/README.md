# Adversarial review of the interpretation, 24 December 2026

[Paper](../../../../docs/Lean-interpretation.pdf) · [Source](../../lean-source-calculus.md) · [Reference comparison](../../lean-source-comparison.md)

## Assessment

The target is an interpretation of the bounded written calculus for each fitting assignment and ceiling. The proof is mathematical. No HOL kernel replay of the paper is claimed. Two readings of source admission matter to the claim of generality.

1. **Fixed parameters.** The current [K.52 rule](../../lean-source-calculus.md#guard-k52) states the typing judgment used in §7.3.2. Scope alone would not suffice. See the [prefix experiments](../fixed-prefix-20261224/README.md).
2. **Designation of arithmetic.** An operation introduced by its primitive scheme can be given the mathematical function directly. If it unfolds as well, the very same value must satisfy the unfolding equation. Section 8 proves this for the reference definitions. It would be false for an arbitrary transparent body given the primitive role merely on the basis of its type. A constant-zero implementation of addition and the law for adding zero would identify the two distinct natural nodes at 1 and 0. The source denies designation by type alone. For a library with different designated bodies this is a real compatibility obligation.

The source conditions on ceiling, U4, Q1, finite expansion, positivity and elimination remain in force. The changes introduce no bound on nesting, parameter count, arity, number of indices or branching. They do not require all fields of a singly constructed proposition to be proofs. Arbitrary extra axioms require witnesses. An axiom asserting the empty proposition cannot be realized.

## Attempts to break the proof

| Part | Objection | What resolves it or remains limited |
|---|---|---|
| 1 | Equal numbers at one assignment could merge unequal templates. | Evaluation is a homomorphism. It commutes with substitution but preserves the earlier occurrence and elimination decisions separately. |
| 2 | Arbitrary decoded sets could contain unrelated values, and a sort could have to contain itself. | The positive classes start with tagged data, the previous sort and the true code. Least closure uses fixed decoding on candidates. Every generated product has the specified section carrier. |
| 3 | Distinct carriers might always be disjoint except at the two truth codes and proof point. | Proposition 3.3 gives closed counterexamples at two sorts and two function types. Proposition 3.2 characterizes common function values and separates the five kinds of inhabitants. This obstruction uses the extensional binder convention. |
| 4 | A projection checked at one term need not justify an open law at every subject. | The signature retains the actual checking premises in its rule scheme. Soundness applies the universal semantic implication to those premises. The selection function still has one operand. No assumption of unique typing is used. |
| 5 | Two rules with the same conclusion could compute different answers. | The compatibility condition compares answers at all matching premise positions. Existence uses HOL choice and uniqueness uses induction on the first computation with the second arbitrary. Section 6 proves compatibility for the source methods. |
| 6 | Packing the entire index set could exclude families indexed over a higher universe. Inserting the element type into a list node could create a membership cycle. | The path bound is per fiber. A sequence of finite views is constructed before the carriers. A stage reads only earlier stages at recursive endpoints. No test of finite branching or uniform depth is used. |
| 7, data | The old family and its new copy might compute different tags, especially when a field changes from ordinary to recursive. | Section 7.4.1 proves agreement at every depth before comparing the carriers. Descent through a function field only follows a complete legal tuple. No child is demanded through an empty suffix. |
| 7, predicates | Proof irrelevance destroys the information needed to select an earlier induction hypothesis. | Lemmas 7.B and 7.C use finite records for directed computations. Their use is confined to complete legal paths. They never assert invariance under arbitrary conversion. Theorem 7.6 retains all conjuncts at shared specializations. This comparison and the scope of fixed arguments merit particular scrutiny in a formalization. |
| 8 | Kernel arithmetic could justify itself, or quotient closure could identify the original relations. | The arithmetic calculation withholds each new shortcut when reading the logical body. Quotient values at positive levels keep the relation before closure. At level zero they respect propositional collapse. |
| 9 | The construction might merely assume earlier realization at future instances. | The strengthened induction retains universal constructor laws, the data observation formula and simultaneous induction for predicates. The three standard axiom witnesses are supplied at their declaration sites. |
| 10 | Truth of a model might have been substituted for a HOL derivation. | The proof transformation is for each fixed finite history and supplied derivation. It uses the coding lemmas and the realized signature. Section 9.5 also gives a uniform formulation. The conclusion with no local hypotheses needs HOL proofs of any extra axiom memberships. Transport to native vocabulary has a separate premise. |

No claim is made that the chosen node tags maximize all possible distinctions. A phantom parameter can distinguish two type codes while their unique nullary node remains common. That limitation belongs to this encoding. The empty-domain obstruction to a partition in §3 is independent of the node labels.

## Reproduction

Run in this directory with assertions enabled.

~~~sh
lean +leanprover/lean4:v4.36.0 Examples.lean
python check.py
~~~

[Lean examples](Examples.lean) and [transcript](Examples.log) check the typings in the obstruction, the high-index family, iterated nesting and the explicit proof of zero plus a number without axioms. Lean checks the source examples. The semantic counterexample is proved in the manuscript.

[Finite checks](check.py) and [results](finite.log) examine pairs of product carriers, sequences of list and tree labels, a private-label mutation, unused parameters and dependent input domains. They test small instances of the arguments. They do not establish the universal claims. The [earlier audit](../interpretation-audit-20261223/README.md) retains the logical arithmetic definitions and the proof-field example.
