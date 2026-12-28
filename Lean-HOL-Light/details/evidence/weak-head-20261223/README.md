# Weak-head computation and nested induction

These examples accompany [the source judgment](../../lean-source-calculus.md#weak-head-computation) and [§7 of the manuscript](../../../../docs/Lean-interpretation.pdf). The tests distinguish exposing a recursive field from merely proving a conversion. The general argument is a mathematical proof in the manuscript.

## Reference tests

Run each file separately with Lean 4.36.0. The [transcript](checks.log) includes the full toolchain identifier, exit codes, recursor types and the expected diagnostic.

| File | Observation |
|---|---|
| [HeadSteps.lean](HeadSteps.lean) | The recursors for `LoopK` and `LoopEta` both give the method an induction hypothesis. One field is exposed by K-like reduction on an opaque proof, the other by structure contraction on an opaque record. Selecting the first projection also works on a constructed record. |
| [Indexed.lean](Indexed.lean) | Keeping the whole proposition as an index permits large elimination. Two comparisons by `rfl` give the successive equalities in the example of `Tag`. The constructor still has a field. |
| [Blocked.lean](Blocked.lean) | The same comparisons pass. Lean rejects the final declaration at `LoopTag.step`. A proof that the type is convertible to the recursive proposition does not supply the missing head computation. |
| [Dependent.lean](Dependent.lean) | The second projection has type `z.A`. The recursive field under two dependent inputs in `Branch` supplies a pointwise hypothesis in `Outer.rec`. An empty first domain permits a node without any child witnesses. |
| [Shared.lean](Shared.lean) | Example 7.7 uses one specialization in three places. The printed `T.rec` has six motives. The proof of `T B ↔ B` uses all six. The declaration `U : Prop` names the arbitrary proposition of the example. No proof of `U` is assumed. |

```sh
lean +leanprover/lean4:v4.36.0 HeadSteps.lean
lean +leanprover/lean4:v4.36.0 Indexed.lean
lean +leanprover/lean4:v4.36.0 Dependent.lean
lean +leanprover/lean4:v4.36.0 Shared.lean
lean +leanprover/lean4:v4.36.0 Blocked.lean
```

Expect exit status 0 for the first four and 1 for the last. The last file must fail for the stated reason.

## Finite calculation

Run `python check.py` with assertions enabled. The [calculation](check.py) interprets the two earlier mutual groups separately and compares their public values with the simultaneous least solution of the five copy equations. It checks all 128 combinations of the two fixed truth values and five candidate coordinates, then checks the original least solution. Routing Wrap to A instead of E changes the answer when the supplied proposition is false and the original coordinate is true.

The finite calculation checks the example. The proof for arbitrary index sets, legal dependent inputs and earlier mutual groups is Theorem 7.6. Neither the reference tests nor the finite calculation is a machine verification of that theorem.
