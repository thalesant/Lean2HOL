# Scope of the interpretation

[Specification](lean-source-calculus.md) · [Comparison](lean-source-comparison.md) · [Review](review.md)

The mathematical target is the bounded source calculus. A finite input includes its admitted declarations, expansion data and rule witnesses. Level expressions are evaluated at the given assignment. A ceiling must cover the whole derivation, including intermediate sorts. The theorem quantifies over ceilings and assignments in one target logic.

* The target uses a single simple type with a sequence of large predicates. It adds the size axiom in §2.1.1. The generic [kernel proofs](hol-light/README.md) leave the size condition as a premise.
* The statement includes general mutual blocks, nested specializations and subsingleton elimination under the written source rules. The [guard catalogue](lean-source-calculus.md#guide-to-the-guards) gives the remaining admission conditions. A proof of the interpretation does not establish that every executable kernel decision has a corresponding source derivation.
* An axiom must have a value of its interpreted type at the prefix that introduces it. A local assignment must fit its context. No claim about syntactic inversion in impossible contexts follows from this semantics.
* Propositions collapse to truth and falsity and all proofs to one point. Sort codes are injective. Distinguishing two semantic type codes is different from disjointness of their sets of values. §3 describes the exact separation result.
* The paper proves general assertions mathematically. The bundled HOL Light script checks the coding construction through the common packing theorem. Checking the remaining proofs, verifying an importer, and transporting compiled conclusions to native vocabulary are distinct tasks.
