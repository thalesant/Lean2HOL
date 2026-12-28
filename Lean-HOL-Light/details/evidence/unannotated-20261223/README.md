# Conversion, empty domains and shared predicates

These examples accompany [the manuscript](../../../../docs/Lean-interpretation.pdf). They test the ideas used in §§1, 3, 6–8. They do not formalize Theorem 7.6 or the interpretation theorem.

## Lean examples

* [Conversion.lean](Conversion.lean) gives the fixed-point equation under an assumption of `Loop`, and the two conversions through `Fin`. The printed theorem has type `Loop → False`. Ordinary induction proves the same result. The definition `Growth.grow` takes a type-level fixed point. Inlining its nonrecursive local definitions gives the closed term on page 2. The infinite β-sequence is a mathematical argument. The tests only check typing and print the term, without running it. A further example assumes accessibility for the everywhere-true relation on natural numbers. The two arguments via `Acc` also conclude only a negation. The proof-irrelevance step is the one in [Carneiro's discussion](https://github.com/digama0/lean-type-theory/blob/master/typesys.tex). These examples do not decide the nonhalting direction of that argument.
* [Fields.lean](Fields.lean) exercises a recursive function with one vacant branch and one legal input. The equation uses the hypothesis at that input. The second example projects a dependent field in a family with an unused parameter two universes higher.
* [Vacant.lean](Vacant.lean) shares a specialization through an earlier nested group, a direct occurrence and a higher-order argument. One sibling has no legal index. The proof of `T B ↔ B` uses the generated recursor with seven motives, including the one for this sibling.

The [transcript](checks.log) records successful checks and the axiom reports with Lean 4.36.0 and 4.37.0-rc1. The [source comparison](../../lean-source-comparison.md) fixes 4.36.0 as the reference. The conversion examples depend on large elimination for recursive propositions. [Lean change 13851](https://github.com/leanprover/lean4/pull/13851) restricts this operation in the newer kernel. The source contract here retains its specified rule.

To reproduce the reference checks run the following commands in this directory. Replace the version by `v4.37.0-rc1` for the second run.

```sh
lean +leanprover/lean4:v4.36.0 Conversion.lean
lean +leanprover/lean4:v4.36.0 Fields.lean
lean +leanprover/lean4:v4.36.0 Vacant.lean
python check.py
```

## Finite calculations

The [calculation](check.py) checks 114 domain and family choices, 266 sections, and both inverse laws. Mixed families stress the set operations even where no common source classifier is intended. It also tests the branches of the recursive field and two distinct products with empty carriers.

In the predicate example there are seven motives and six Boolean coordinates, because the empty-index member has no coordinate. Holding the original fixed leaves five copy coordinates. For the two possible original values the test enumerates all 64 candidates, checks the public specialization against every closed tuple, checks the original least solutions and detects a deliberately misdirected occurrence. See also the [six-motive example](../weak-head-20261223/README.md).
