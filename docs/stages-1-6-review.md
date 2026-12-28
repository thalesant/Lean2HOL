# Readiness review after stages 1–6

**Decision.** Keep the order of the stages. The checked foundations support the general recursion theorem and the next construction of small fibers. One source rule needed a correction. The main outstanding work at the boundaries between stages concerns the choice of compact witnesses, the interpretation of public operations and the extraction of finite histories.

The review starts from `c8ac0dd`. I compared the definitions and exported theorems with the later arguments in the [manuscript](Lean-interpretation.tex) and the [source rules](../Lean-HOL-Light/details/lean-source-calculus.md). A [clean replay](../proofs/stage7.md#replay-and-resume) checked all consumers after the change. A replay establishes the stated HOL conclusions. Agreement between the encoded rules and the intended source remains a separate review and proof obligation.

## What changed in stage 5

The [structure contraction rule](../Lean-HOL-Light/details/lean-source-calculus.md#L472) permits the special recursor step only for a row with no recursive fields. Previously [`lh_major_mode`](../proofs/source/recursors.ml) tested the positive level and [`lh_rebuild`](../proofs/source/judgments.ml). The reconstruction check consults the **original** block's list of nonrecursive families. The recursor uses a row of the **expanded** block.

For example, consider a one-field structure `Box α`. Its field of type `α` is ordinary in the original declaration. When a nested declaration uses `Box T`, the copy can have a child at `T`. The original structure test alone cannot tell whether the expanded row needs a recursive hypothesis. This is a difference in the premises of the rules. It does not require assuming that any particular complete block has already been admitted.

`lh_iota` now supplies `lh_row_shapes vs k` for its selected row. The structure branch requires every shape to be `lh_plain`. The exposed-constructor and K-like branches are unchanged. [`LH_NO_RECURSIVE_CONTRACTION`](../proofs/source/examples.ml) proves that a row containing a child can pass only through one of those two other branches. The [audit](../proofs/checks/stage5.ml) checks its statement. Use the new stage 7 session for current work. The original stage 5 and 6 sessions retain the earlier definition.

## Interfaces reviewed

| Stage | What later proofs can use | What the next consumer must prove |
|---|---|---|
| 1. [Universes](../proofs/sets/packing.ml) | `LH_PACK_IFF` requires both containment and a strict cardinal bound. `LH_BOUNDED_IMAGE` allows the witnesses to have a different HOL type. [`LH_LFP_INDUCT`](../proofs/rules/least.ml) retains membership at each premise. | At a fixed parameter and index, bound the witnessing trees and prove that each reconstructed value lies at the required stage. No code for the whole index space is needed. |
| 2. [Graphs](../proofs/sets/graphs.ml), [sequences](../proofs/sets/sequences.ml) and [tags](../proofs/model/tags.ml) | `LH_LIST_BOUND` handles finite paths of unbounded length over a small alphabet. `LH_SEQUENCES_SMALL` packs tuple codes. `LH_SECTION_BELOW` and `LH_TAG_BELOW` give strict membership chains. | Bound the alphabet first. Keep paths separate from the graph of labels on paths. In stage 10 follow a complete legal tuple through graphs and a node using transitivity. An empty input domain has no such descent obligation. |
| 3. [Size](../proofs/model/size.ml), [functions](../proofs/model/sections.ml) and [carriers](../proofs/model/carriers.ml) | `LH_SIZE` admits level zero domains at a positive ambient height. `LH_SECTION_INVERSES` relates restricted functions to interpreted functions. `LH_IND_SHARED` recovers the family and profile from a shared node. | Construct the profile graph on the coded naturals, the descriptor and the carrier, then establish `lh_data` before applying `LH_DATA_CLASS`. Recover the constructor and fields separately by tag and tuple injectivity. A shared node alone need not determine unused parameters. |
| 4. [Syntax](../proofs/syntax/dependencies.ml) | Substitution, opening, grounding and finite dependence are available for levels, terms and telescopes. `LH_CLAIM_CEILING` handles a claim expressed through those grounded lists. | Retain the original occurrence identity across level instantiation. Extend finite dependence to all the declaration and derivation evidence used in the final claim. |
| 5. [Positivity](../proofs/source/positivity.ml), [blocks](../proofs/source/blocks.ml) and [histories](../proofs/source/history.ml) | The two contexts in `lh_pos_fields` distinguish compact witnesses in the predecessor from comparisons in the header extension. K.52, N2, N3, its consequence Q1 and the ordered row checks are explicit. | Extract the chosen compact domains and target arguments. Retain the association to the written field and its directed path. Shape lists alone omit these existential witnesses. See the corrected contraction rule above. |
| 6. [Relative soundness](../proofs/semantics/relative.ml), [signatures](../proofs/semantics/signature.ml) and [schemes](../proofs/semantics/schemes.ml) | `LH_RELATIVE` works in a temporary realizing environment. `LH_EXTENSION` transports old supported requirements under agreement. `LH_SOURCE_SOUND` exposes the required realization in its premises. | Prove support for the old requests and construct the new realization. In particular a use request for the enlarged environment requires its own field, block and primitive laws. A single successful table evaluation does not discharge `lh_stable`. |

## Decisions for the remaining proofs

### Construct the block in two passes

In stage 8, take the predecessor part of each U4 witness first. Compute the compact field and input domains and target indices there. In stage 9, use the generated carriers to install temporary headers, then interpret the full-context comparisons with those headers available. This order prevents the proof of the carrier bound from using the semantics it is meant to construct.

Use an index containing the component and the varying indices, with the block parameters fixed. Put the actual value in the second coordinate. A rule can include a tuple of fields and evidence of legality. Two different pieces of evidence can represent the same fields. Prove compatibility for these representatives or identify them before invoking the injectivity shortcut. For an erased proof, distinguish a proof-valued answer from elimination into data. Only the former follows from proof uniqueness alone.

### Preserve the right hypotheses at publication

Before stages 9 and 11 diverge, state the common obligations for a published block. Include `lh_field_contract` for traversal and skips, `lh_block_laws` for the permitted equations and the agreement hypothesis of `lh_stable`. The stage 6 observation example is a test of one field. The general argument for directed computation must track evidence through specialization and the selected row, including the corrected structure guard.

In stage 13, fix the arithmetic `catalog` used in `lh_transaction` and prove the body laws in the predecessor. The final theorem cannot promise those laws for an arbitrary predicate accepting transparent bodies.

### Make finite extraction checkable

[`lh_extend`](../proofs/source/history.ml) checks the transaction at `r` and at the extra formal assignments supplied for that transaction. [`lh_presentation`](../proofs/source/presentation.ml) retains the original history, including lists of total HOL functions `num -> num`. A finite list of functions alone does not give the numerical serialization required by §9.5.

In stage 14, relate the required formal instances to their callers. Test a caller whose own level differs from the callee's supplied level. Justify the mandatory check at `r` against independent validation of declaration formals, or revise the representation if that check excludes a permitted history. Record the finite coordinates actually read and prove that replacing the remainder by zero preserves the checks. Reconstruct the vocabulary and its use requirements from the prefix. Keep the universal template test for proof fields separate from published ground keys. In stage 15, use the resulting finite-dependence theorem and prove preservation on raising the ceiling for the full claim.

These are obligations for the HOL implementation. The review found no need for an additional mathematical assumption or a change to the target soundness theorem.
