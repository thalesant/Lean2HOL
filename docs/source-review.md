# Which assumptions reach the interpretation?

**Historical review.** The outstanding work in the diagnostic tables below was identified during development. The [current scope guide](interpretation-scope.md) describes the final conventions for primitives and reconstruction.

The [working manuscript](Lean-interpretation.pdf) and [its TeX source](Lean-interpretation.tex) incorporate this review. The baseline was the original development snapshot. The [handoff directory](../Lean-HOL-Light/README.md) now links to the revised manuscript. The mathematical target is unchanged. For the Stage 14d result and its scope see [the validation-tree argument](source-coverage.md) and [LH_FULL_HISTORY](../proofs/history/full_history.ml).

## Three separate questions

| Question | Evidence and limit |
|---|---|
| Did the written calculus change? | No. The [source file](../Lean-HOL-Light/details/lean-source-calculus.md) has the same Git blob as the baseline `e1370abdc2cb9d95dc586aed75b135f9e1e49ef6`. SHA-256 is `8b72359202eda2324fb405467dde69c2caddd929094bd2411d8596ffc1783586`. The replay checks the 65 retained handoff files, including the source calculus. The obsolete manuscript pair has been removed and the reading guides point to `docs/`. This establishes no new written assumption since the beginning of this project. It does not independently establish what was approved before the handoff. |
| Does the HOL presentation cover the written source? | [The mathematical arguments and formal boundary](source-coverage.md#what-enters-hol) identify the evidence used by [LH_VALIDATED_HISTORY](../proofs/history/independent_nodes.ml). The result is a forward interpretation under the stated reading of the source. The theorem does not recognize the precise class of admissible right-side spellings. |
| What is assumed in HOL? | The stock process uses eta, choice and infinity. It proves implications with the size premise. The separate application process adds the one closed size axiom on a fresh carrier. A postulate in a source history must pass a membership test in the preceding interpretation. It adds no kernel axiom. |

Check the published file against the recorded baseline digests from the project root. The public history begins with the completed development.

```sh
git rev-parse HEAD:Lean-HOL-Light/details/lean-source-calculus.md
git hash-object Lean-HOL-Light/details/lean-source-calculus.md
sha256sum Lean-HOL-Light/details/lean-source-calculus.md
(cd Lean-HOL-Light && sha256sum --check --quiet SHA256SUMS.txt)
```

## Where a valid field could get lost

The [positivity test](../Lean-HOL-Light/details/lean-source-calculus.md#strict-positivity) descends through a product and starts a fresh head exposure. The [U4 test](../Lean-HOL-Light/details/lean-source-calculus.md#guard-u4) needs the compact domains of ordinary fields and of the inputs to recursive fields. The previous HOL recursion requested a compact input witness before learning which kind of field it had.

Take an earlier proposition A and a temporary family T of sort 1. Consider the field

    Π y : Sort 2, (λ Z : Sort 1, A) T

The first scan sees T. Under the product, beta erases T. The whole ordinary type has the compact representative `Π y : Sort 2, A` of sort 0. The former intermediate check asked for a comparison on `Sort 2` itself. The direct classifier is `Sort 3`, exceeding family level 1. The ceiling can be chosen large enough for the full typed exposure. The example exhibits a failing additional check on the displayed witness. It makes no claim that every alternative derivation of a complete declaration fails.

In [LH_EXPOSE](../proofs/source/positivity.ml) the full path, the domain absence test and extension of the full context remain mandatory. The recursive endpoint propagates the child classification back through every binder. Only that branch consumes the intermediate compact comparison. The dummy compact domain on an ordinary branch can be any term. The [regression proofs](../proofs/source/examples.ml) distinguish three failures a weaker review might miss.

* `LH_PLAIN_EXPOSURE` varies even the compact judgment arbitrarily. The same full plain path survives.
* `LH_PLAIN_WHOLE` inverts a complete ordinary field and recovers its required compact domain. Removing the size check entirely would break this statement.
* `LH_CHILD_NEEDS_INPUT` inverts a recursive product at its first input. [LH_INPUT_RECOVER](../proofs/families/compact.ml) preserves the recursive trace through the whole list.

The ordinary marked-path argument needs the full typed path and the actual input membership obtained from the product observation. It must not ask for a small sample domain on a branch that has no recursive sample.

## Check each declaration at its own levels

A use of `T.{0}` at ceiling one can be legal when the caller's first level variable is one. The declaration `T.{u} : Sort u` can be checked independently at zero. A key fitting a numerical bound does not by itself supply a declaration check.

The [older example](../proofs/history/tests.ml) proves that this one-key program is valid and that the caller can use it. [LH_FOREIGN_SCHEDULE](../proofs/history/interface.ml) proves that **no** list of scheduled transactions at that caller assignment extracts this exact record. Its first grant would have been at one. This concerns the precise archive. It does not rule out another program with extra grants.

The [program relation](../proofs/history/schedule.ml) uses a nonempty list of grant vectors, each with its own checked witness for the same written transaction and predecessor. The new `LH_PROGRAM_INTERFACE` applies the prefix induction to this relation directly. It fixes the program before the raw table and judgments. The original `LH_HISTORY_INTERFACE` now follows by forward extraction of a scheduled history. The converse implication is unnecessary and the counterexample excludes it. [The concrete invariant](../proofs/history/concrete_invariant.ml) now discharges preservation for both. [The public interpretation](../proofs/history/interpretation.ml) includes the usual postulates and separation.

### What must be shown for source coverage

The checklist and tests below record the original risks. [The completed comparison](source-coverage.md) gives the proofs and links to the audited HOL results for each test. The internal checks can use a larger bound than the original judgment.

1. Follow a written validation tree in its own level scope. Keep the actual level expressions, public items and supporting checks on earlier keys. Record all required siblings, peer levels, bodies and rows together. A premise at an auxiliary scope is discharged there. No temporary signature or template flag may enter the public table.
2. Prove that those records witness the program checks and that each lookup or step in the written derivation has its required grant. In particular, check the support of repeated uses at different numerical tuples. Do not add a postulate instance just to obtain a common first assignment. That would change the raw axiom test.
3. For [singleton elimination](../Lean-HOL-Light/details/lean-source-calculus.md#elimination-into-propositions-and-data), keep the two quantifiers visible. The current [proof-field test](../proofs/source/positivity.ml) requests a bounded judgment at the actual instance and an assignment-dependent eventual judgment using the template flag. The latter bypasses numerical grant lookup and cannot supply a concrete public typing. Obtain the bounded judgment from the current field typing and the source proof-status evidence, or exhibit an instance separating those tests and fix the encoding. An eventual bound alone gives no derivation at a smaller ceiling. For index recovery test literal occurrence as a whole result argument. No inversion of a proper subexpression is available.
4. Check both directions for the admitted term schemes and the normalized arithmetic catalogue. This concerns the abstract source. General translation from an executable Lean environment remains outside the theorem.

These are tasks for the proof of coverage. They impose no new source guards. If one fails, repair the representation at the failing rule and replay its consumers.

## Three tests before claiming coverage

The [mathematical comparison](source-coverage.md) separates the hypotheses used in the three arguments and explains how to use a larger internal checking bound. The tests here describe the starting point of that work.

The following are separate from the conditional soundness of `lh_program`. Each is a test of the translation from written justifications into the HOL representation. Keep that translation visible in the final statement.

### 1. What is needed from a proof field?

**Checked.** [LH_BOUNDED_PROOF_FIELD](../proofs/history/singleton_support.ml) gives the bounded judgment from a universally zero classifier, positive ceiling and actual field formation, retaining the template test. The same module proves the semantic conclusion for a zero numerical classifier, a classifier bounded by a zero family height, or a typing at Prop at any ceiling over the same live environment.

**A failed generalization.** [LH_TEMPLATE_GAP](../proofs/history/template_gap.ml) uses an accepted declaration `P.{u} : Prop` granted only at zero. The flag makes `P.{1}` a proposition for every assignment and every positive ceiling. In the public environment it has no typing at any ceiling, by the support of every derivation. This rules out unrestricted removal of the flag. It does **not** separate the original singleton guard from the implementation, since the field itself must also have a typing. The remaining issue is support of the proof-status derivation, including its intermediate premises, when the field has an actual positive classifier.

In a large elimination at family height zero, take a singleton field A that is not itself a whole result index. [lh_field_size](../proofs/source/blocks.ml) supplies an actual derivation of A at Sort u. For the semantic comparison the required fact is that A evaluates to a code of class zero at every fitting prefix. Distinguish four cases.

* If u is literally zero the actual judgment is already present. If u is universally equivalent to zero, use [lh_sort_guard](../proofs/source/judgments.ml) at u and zero, then conversion. The strict ceiling test follows from the motive guard, which forces a positive ceiling.
* If only the **actual** value of u is zero, the field derivation gives the semantic fact by relative soundness. This happens automatically when the family level evaluates to zero but is not universally zero, since then u is bounded by that level. It does not prove a universal level equation. A semantic version of the field recovery lemma can use it directly. The present syntactic guard would still have to be reconciled.
* A derivation of A at Prop at a larger ceiling in the **same granted expanded signature**, at the actual assignment, also suffices for this semantic step. [LH_COMPARISON_LIVE](../proofs/history/comparison_table.ml) gives realization there for every ceiling. Fit is independent of the ceiling. Evaluate both typings in the same comparison table and use proof uniqueness in the resulting proposition. This route avoids any downward transfer of derivations. To use it, retain the actual supporting checks, separate the universal source test from this semantic consequence and adjust [singleton recovery](../proofs/families/methods.ml) and the validation translation explicitly.
* The difficult case has universally zero family level, positive actual field classifier and only template evidence for the proposition test. `CONS lh_templates exp` can enable new lookups. A proof over that environment cannot be passed to the preceding argument. First try to account for all lookups of the original proof-status derivation at the actual assignment, including its intermediate equality premises. If its support lies within the real grants, recheck it by induction without the template flag. Otherwise one needs a separate conservativity or uniqueness argument, or a correction to the validation representation. Merely increasing the ceiling or declaring every template instance live is unjustified.

The third case is a route to a semantic proof given the indicated evidence. Neither it nor the second case establishes equivalence of the current admission test with the written rule. In particular the universal proof-status premise remains necessary to exclude an otherwise illicit large eliminator at a favorable specialization.

### 2. Can the independent checks be grouped?

**Checked.** [LH_GRANT_CRITERION](../proofs/history/grant_cover.ml) gives a necessary and sufficient condition for an exact set of grants at a fixed transaction and predecessor. Each requested key needs one whole validating assignment whose other grants are also requested. An empty request needs a check emitting no grants. Choose one such vector for each key and take the list of these vectors. This preserves membership, allowing repetition and different order. `LH_COVER_ADVANCE` selects a list before the raw table and proves the exact equivalence of postulate tests, then gives the extended interpretation.

**Limit.** `LH_SPLIT_GRANT_OBSTRUCTION` proves the failure for same-arity siblings with the asymmetric request below, even in the presence of other entries. The theorem does not assert that a written declaration allows this request. To apply the criterion at successive prefixes, still justify the full supporting assignments and the transport of subsequent checks to the assembled list.

[lh_step_check](../proofs/history/schedule.ml) asks for one whole transaction witness **per grant vector**, not one witness per name. [lh_install](../proofs/source/blocks.ml) checks every pack at that witness. Make a table of the original validation nodes, their parameter projections, checks shared by siblings, earlier dependencies and any postulate keys. For each vector supply one actual assignment with the right projections at every member. Conversely account for every grant produced. Permuting independent rows is harmless only after proving lookup and test preservation.

A useful negative test has two packs over the same base, using the same extra formal coordinate. Individual validations at 0 for one pack and 1 for the other do not witness either simultaneous transaction. They might extend to two such validations. Exhibit the other checks and their support before asserting this. Whether such an incomplete pair is admitted by the written block rule is itself a coverage question. If independent partial validations are allowed and cannot be combined, retain per-pack validation records with common base references and adjust selection and extraction. Never close a missing instance by silently granting a new axiom.

### 3. Is any written syntax lost?

**Checked.** [LH_PROJECT_PACK](../proofs/history/row_projection.ml) keeps signatures literal, uses the generated row for executable checking and proves equality of the resulting public entries and peer names. The original equation at the required result type supplies the generated body's typing by symmetry and transitivity. [LH_RETAIN_ORIGINAL_ROW](../proofs/history/original_row.ml) interprets that original equation at the public table even at another assignment agreeing on the pack key. This projection is a proof about publication and meaning. It is not an admission test for arbitrary replacement bodies. The source-side checks on the prescribed method and recursive calls must still be made. The outstanding translation also needs the generated child contexts, their formation and freshness, and all stored binder comparisons.

The [written row check](../Lean-HOL-Light/details/lean-source-calculus.md#recursors-and-primitive-declarations) fixes method, children, order and arities and requires typed conversion. Compare this with `lh_answer_match` and `lh_row_match`, which prescribe a particular application spine while allowing binder comparisons. If a valid stored row is more general, retain the written row and its comparison in the validation evidence. A projection to the generated body can be justified at publication because `lh_publish` publishes that body. Prove that no use tests the discarded syntax. By contrast, the public signature uses the stored telescope and tail. `lh_prefix` consumes literal products via `lh_spine`, including the formation premises at partial applications. Use the successive binder comparisons of `lh_stored_sig`, and check any conversion of a stored domain at its actual prefix. Equality of the final closed types alone loses that evidence. Apply the same test to the precise arithmetic templates and literal prerequisites.

These checks are falsifiable. For a disputed encoding keep the original judgment tree and identify the first rule for which no matching witness is available. Check whether a different legal witness for the **same** source record suffices. The project does not gain a new source assumption by classification of a case as difficult.

## Why the other corrections matter

| Tempting inference | Test that distinguishes it | Repair and outstanding work |
|---|---|---|
| The same formal has the same observation everywhere. | In a mixed prefix the head comes from a supplied argument. Its last fixed argument comes from the old field. A beta step can discard that entire application. | [§7.8](Lean-interpretation.pdf#page=52) chooses one target and cuts a whole neutral application. Prove the paired scans, initial observations and residual steps for the actual earlier witness. |
| Clean records are empty. | A supplied identity can transmit its input records. A proof point can carry a constructor observation. | [Lemma T5](Lean-interpretation.pdf#page=49) uses actual clean parameter records, a common mask and laws at arbitrary admissible decorations of legal values. Construct those laws for each preceding transaction. |
| The compact tuple is invariant under specialization. | A previously ordinary proposition parameter can become a recursive predicate. The compact list loses a slot. | [Theorem 7.6](Lean-interpretation.pdf#page=58) reconstructs the full old values, aligns each dependent domain, then packs a fresh tuple. Transfer only the new tuple at fixed originals. Keep every matching earlier component. |
| Agreement on stored names covers all caller expressions. | A supplied argument can mention a later global. An empty domain gives no element for testing codomains. | [§8.1](Lean-interpretation.pdf#page=61) evaluates arguments in the caller, then transports values along the stored telescope. Prove this once for constructors, peers and quotient operations using [the actual supplied-prefix definition](../proofs/families/public.ml). |
| Choosing any successful verification gives one history. | Two peer packs can share the same base key yet have different remaining levels. | [Appendix B.1](Lean-interpretation.pdf#page=100) gives the union of the keys issued by whole checks. Use one table over them and keep the motive coordinates of each peer. |

The earlier reviews often checked that a downstream theorem would work *if given* a witness. They did not always construct that witness from the specified upstream premises. The reverse mistake is equally dangerous. A stronger admission check can make every downstream theorem easier while silently dropping the example one intended to interpret. Each new test above keeps the input fixed and changes just the part the disputed inference relied on.

## What a successful replay establishes

Run `bash scripts/review.sh` for the generic audit and `bash scripts/replay-size.sh` separately in Ubuntu WSL. The [stock driver](../proofs/replay.ml) compares the actual three theorem objects at every checkpoint. The [application file](../proofs/application/size_audit.ml) first repeats that check, declares a fresh type with no parameters, and adds exactly

    ∃k : num → lean_carrier → bool. oc_sizes k

It checks the closed axiom, its single choice witness and the resulting universe and program conclusions, including the absence of free term and type variables and open hypotheses. Specialization removes the size premise. The preservation premise is still printed in the program theorem. The application run is an audit of the foundation ahead of Stage 15. It cannot certify a uniform theorem that has yet to be constructed.

The [obligation inventory](proof-obligations.md) now includes the source coverage and supplied-argument proofs. A generic log must carry the matching digest of the replay driver and loaded sources. The wrapper compares those inputs before and after loading. This detects an old log after a definition changes even if all printed theorem names survive. It does not verify an unlisted obligation or the adequacy of the mathematical specification.

The [current review](remaining-proofs.md) separates source coverage, the internal retained run and the public interpretation. The new 14d proofs were checked incrementally against the locked stock session. The earlier size audit applies to the earlier application theorem. Stage 15 will specialize the uniform theorem separately.
