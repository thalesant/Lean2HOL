# Stage 11. Tracking a recursive occurrence through computation

An induction hypothesis for a copied predicate must come from somewhere. Suppose that a field reduces to a product ending in a marked family. At each complete legal tuple, can we find the corresponding earlier premise with the same indices? A proof of equality of the two field types can lose that information.

This stage proves the **local** comparison of §7, Lemmas T5 and T11. It uses the stage 5 judgment for directed steps, stage 6 relative soundness and stage 10 written replacement. The [audit](checks/stage11.ml) gives all 131 lemma statements in HOL syntax. The [section on hypotheses](#what-remains-to-be-instantiated) lists the evidence needed to apply them to an admitted history.

## A small example

In [Indexed.lean](../Lean-HOL-Light/details/evidence/weak-head-20261223/Indexed.lean), a proof of `Tag P` can be a visible constructor `mk P` or an opaque `wrap P`. Both have ordinary value `lh_star k`. A method which returns the constructor's first field can recover a mark on `P` from the first proof. There is no field to read from the opaque proof. `LH_TAG_OBSERVATION` checks both outcomes with the general row evaluator. The [stage 6 prototype](semantics/observations.ml) checks the ordinary value comparison.

The distinction matters because the rejected [LoopTag](../Lean-HOL-Light/details/evidence/weak-head-20261223/Blocked.lean) passes the two conversion examples immediately above it. Treating every conversion as a head step would give an unjustified induction hypothesis.

## How to read the proofs

| Question | File and result |
|---|---|
| What information survives? | [records.ml](nested/records.ml) defines finite trees for calls, domains, product bodies, endpoints and constructors. Indexed finite forests encode field evidence. `LH_PACK_NOTES_EQ` recovers equality of finite inputs. |
| How much evidence is used? | [continuity.ml](nested/continuity.ml) proves monotonicity, finite witnesses and preservation of nonempty directed unions. `LH_TABLES_FIXED` takes the union of iterates starting from the empty set. |
| Why do the tables compute? | [tables.ml](nested/tables.ml) proves the call, projection and constructor reading equations. `LH_READ_BUILD` passes from all finite field witnesses to the full field evidence. |
| What happens at a binder? | [decorated.ml](nested/decorated.ml) keeps `lh_eval` as first coordinate by `LH_ERASE`. Lambdas take finite admissible inputs. Products supply empty evidence at each legal input. `LH_NOTES_SUB`, `LH_NOTES_INST` and `LH_NOTES_BETA` handle substitution, levels and beta. |
| How do mutually recursive calls work? | [peertables.ml](nested/peertables.ml) keeps separate slots by symbol. [rows.ml](nested/rows.ml) restores binder order and opens a generated row. [dispatch.ml](nested/dispatch.ml) curries the instructions. `LH_SIMULTANEOUS_PEERS` proves the fixed point and cleanliness for a clean base. |
| Which source instructions are covered? | [instructions.ml](nested/instructions.ml) opens exactly the witnesses of `lh_iota`. [head.ml](nested/head.ml) proves preservation for the principal cases, frames, the inductively derived step and the reflexive transitive path. |
| How is a result read? | [observations.ml](nested/observations.ml) proves saturation of marked prefixes and the product reading equations. [exposure.ml](nested/exposure.ml) compares exposures through directed paths and specialization. |
| Where did the head come from? | [spines.ml](nested/spines.ml) inverts an application before reduction. [occurrences.ml](nested/occurrences.ml) accounts for subexpressions under binders. [origin.ml](nested/origin.ml) restores the two writings and uses the earlier path to select a premise. |
| What can go wrong? | [head_examples.ml](nested/head_examples.ml) checks blocked proofs, both extra recursor instructions, the expanded structure guard, dependent inputs and a formal supplying a head. |

## Which steps preserve the records?

The function `N` identifies numerical and Boolean values whose evidence is empty. It leaves room for evidence at the proof point. The functions `w` and `d` give ordinary global and local values. `G` and `h` give their record sets. The map `J` selects the constructor tag for a projection.

For a fixed ordinary interpretation, `lh_flow` says that each output record can be justified by finitely many positive input facts. A request for one result of a lambda uses one body evaluation. A constructor read uses one finite forest. Recursive calls use the same property at every finite iterate. No termination theorem for a reduction strategy is needed.

`LH_PATH_NOTES` assumes `lh_watch` at the actual assignment. It proves equality of both coordinates along a typed `lh_path`. The derivation induction uses the ordinary equality premise of `lh_directed` only for the first coordinate. It handles function position, the subject of a projection, a designated major and both arithmetic operands under successors. A change of the type annotation also preserves the comparison.

* `LH_SITE_CASES` retains the literal equality to the generated `lh_row_body`. `LH_PEER_PROGRAM_EQ` opens that row at the actual prefix and fields.
* `LH_ACTION_FIRES` separates a visible constructor, numerical fields, fieldless elimination and reconstruction from legal projections. Reconstruction tests `lh_row_shapes` of the expanded row. The stage 9 one-field example becomes recursive after expansion and fails the shortcut.
* `LH_PROJECT_TABLE_EQ` and `LH_QUOT_TABLE_EQ` recover the selected field or the application to the representative. `LH_NUMERIC_NOTES` also covers a numerical equation returning an open argument.
* Local and transparent definitions supply the decorated body. A string supplies its designated expansion. Proof irrelevance and unrestricted definitional equality have no record preservation rule.

## Reading a complete tuple

`LH_OBSERVATION_STABILITY` proves that for an exposure of a term `t` with endpoint relation `R`, the following two tests agree for every tuple.

`lh_follow k (lh_notes k w r N J G d h t) xs ds b js ⇔ R xs ds b js`

Here `xs` are the successive inputs, `ds` the domain codes in order, `b` the mark and `js` the actual index values. An exposure ends in a clean suffix or a saturated marked prefix. At a product it continues at each legal input. `LH_CLEAN_SPECIAL` excludes endpoints from a clean specialized suffix even after further directed steps. `LH_RIGID_HEAD` prevents a mark inside an argument from escaping through an unmarked rigid head.

For `x : A` followed by `y : B x`, `LH_DEPENDENT_BRANCH` reads exactly `[A; B x]` and the indices at `(x,y)`. `LH_MISSING_INPUT` rules out a complete tuple when the second domain is empty. Neither step inverts equality of proposition codes.

## Using the origin lemma

1. Use the recorded inverse at each hit. `LH_RETRACED_EQ` applies `LH_UNWALK`. `LH_RESTORED_PAIR` composes two term and level substitutions, including arguments of an earlier copy. `LH_TRAIL_SOUND` transports a typed path through substitution in both coordinates.
2. Inspect the full written prefix before contracting anything. `LH_CLASSIFY_PIECE` separates a subexpression supplied without an inherited symbol from a prefix rooted in the template. In the latter case `LH_FORMAL_HEAD` allows a rigid head or an initial application supplied by a formal. In the formal case at least one argument comes from the template for an inherited prefix. `LH_STRADDLING_HEAD` checks this split.
3. Place marks at the recorded positions of the common restored writing. In `LH_ORIGIN`, `paint` acts on the entire expression. `public b` gives the full written prefix for mark `b`. `C i b` identifies an earlier component `i` whose prefix `W i` specializes to `public b`. The relation can retain several positions.
4. Use `lh_past` for the earlier exposure. At a marked earlier leaf it records the available premise `P i` at the evaluated indices. `LH_PAST_PREMISE` follows the given tuple without choosing a new one. The new exposure gives `Q`. An inherited target must be recorded by that new exposure.

The conclusion of `LH_ORIGIN` is a disjunction. The target belongs to `X`, its prefix is a subexpression built without inheritance, or there is an earlier `i` with `public b = lh_sub s (W i)` and `P i xs ds js`. The last case preserves the tuple, successive domain codes and indices. Stage 12 needs all matching earlier positions when it applies the earlier simultaneous induction.

## What remains to be instantiated

The theorem does not manufacture a marked history from bare source admission. Its hypotheses keep four tasks visible.

* **Predecessor operations.** Supply `oc_sizes k`, a realization and a fitting assignment. Instantiate `lh_watch` with admissible local evidence, the numerical convention, bodies, literal tables and the projection and quotient shapes. Show that the fixed tables for the actual symbols, arities, slots, tags and generated rows satisfy `lh_peer_installed`. Stages 9 and 13 provide the operation laws for this check.
* **Written occurrences.** Supply the inverse map for the actual hits, the names excluded from the earlier vocabulary, the level instance and the lifted substitution. Use the stage 10 scope and typed replacement comparisons to relate prefixes and indices at the actual fields.
* **Marked paths.** The old `LH_ORIGIN` route requires a common marking and exposures. The [revised comparison](../docs/marked-occurrences.md) relates two terms and two observation environments, one target at a time. It uses selected application prefixes in the earlier field and returns the exact [child origin](nested/origins.ml). The paired scan and path induction remain open.
* **Predicate induction.** Use the three cases for arbitrary `X` to prove the reverse inclusion for the least copy solution. This belongs to stage 12. The history proof must discharge the local hypotheses for each admitted block.

### Correction to the numerical mask

The old `lh_watch` required a fact about evaluating **every** lambda, including untyped ones. The [coding law](sets/coding.ml) separates codes on small sets. A graph on unconstrained inputs has no such bound. The new [mask proof](nested/mask.ml) works at an actual β-step. Domain and body formation and the body judgment give a typed section. Its value is the proof point or a valid function tagged 6. The mask excludes the proof point and is confined to values tagged 7. The section therefore stays visible. [Unfolding](nested/head.ml) now uses this proof directly. Constructor provenance is still needed to decide which tag-7 nodes to mask.

## Replay and resume

Run `bash scripts/replay.sh` from the repository root in Ubuntu WSL. The [driver](replay.ml) reuses stock HOL Light sets, finite lists, `FINITE_SUBSET_UNIONS_DIRECTED_EQ`, `Library/iter.ml` for iterates and lifts, and `Library/rstc.ml` for directed paths. The [audit](checks/stage11.ml) checks 180 distinct closed theorem values, including 47 definitions and the induction and recursion theorems for one datatype. It compares every proved lemma with an explicit statement.

The original batch replay in `.local/hol-replay.AuCDWt9r.log` passed the handoff checksums, 13 reference conclusions and all stages 0–11. The independent interactive replay in `.local/live11.log` also passed. Reconnection repeated the stage 6 and stage 11 audits and the stock check. The only global axioms are `ETA_AX`, `SELECT_AX` and `INFINITY_AX`. The size premise remains explicit.

The five [Lean reference files](../Lean-HOL-Light/details/evidence/weak-head-20261223/README.md) were rerun separately with Lean 4.36.0. `HeadSteps`, `Indexed`, `Dependent` and `Shared` returned 0. `Blocked` returned 1 with the expected invalid occurrence at `LoopTag.step`. These are additional source checks.

Attach with `tmux attach -t '=lean-hol-stage11'` in Ubuntu WSL. At the HOL Light prompt use

```ocaml
lh_load "checks/stage11.ml";;
lh_check_stock ();;
LH_SIMULTANEOUS_PEERS;;
LH_PATH_NOTES;;
LH_OBSERVATION_STABILITY;;
LH_ORIGIN;;
LH_TAG_OBSERVATION;;
LH_DEPENDENT_BRANCH;;
```
