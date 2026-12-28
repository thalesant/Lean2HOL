# Stage 12. Restoring nested predicates

The [stage 10 proof](stage10.md) compares data by descending through their stored fields. An inhabited proposition has a single proof point, so there is no smaller stored proof to visit. The predicate argument instead uses induction from **earlier declarations**. Stage 12 proves the conditional comparison following Theorem 7.6 in §7 of the [manuscript](../docs/Lean-interpretation.tex). The [audit](checks/stage12.ml) contains every proved statement, including its hypotheses.

## The result

Fix a common parameter tuple. A coordinate is a pair of a member number and the list of its index values. Write `X` for an arbitrary set of true original coordinates. There are two ways to interpret the copied coordinates.

* `P(X)` evaluates the recorded family applications in the earlier public interpretation with the originals assigned `X`.
* `L(X)` is the least solution of the copied constructor rules with those same originals held fixed.

[`LH_RESTORE_PREDICATES`](nested/predicates.ml) proves `P(X) = L(X)` for every `X` under the [local hypotheses below](#what-the-history-proof-must-supply). It then derives monotonicity of `P`. If `H(X) = F(X,P(X))` gives the public rules on the originals, the generated original coordinates are `μH` and the generated copies are `P(μH)`. No variance assumption on an arbitrary parameter of an earlier declaration enters this argument.

The proof uses sets of coordinates throughout. The member test `c` distinguishes copies from originals. `lh_mix c X Y` takes originals only from `X` and copies only from `Y`. This lets the theorem quantify over the whole powerset even if the two arguments contain entries outside their intended coordinates.

## Walk through a shared example

[Example 7.7](nested/shared_predicates.ml) has six distinct positions. The first mutual group defines `A,E`. The second defines `C,D` and already uses both earlier members at `D(t)`. The new predicate `T` uses that specialization inside `C`, directly through `A`, and through a functional parameter of `Wrap`. Fix `t` while solving the copy rules.

| Position | Rule for truth | Least result |
|---|---|---|
| `c` | `a` | `t` |
| `d` | `t ∨ c ∨ e` | `t` |
| `a` | `d ∨ e` | `t` |
| `e` | `u ∧ a` | `u ∧ t` |
| `z` for `Wrap` | `e` | `u ∧ t` |

`LH_FIRST_LEAST` and `LH_SECOND_LEAST` solve the earlier groups in declaration order. `LH_WRAP_LEAST` applies the supplied function. `LH_WRAP_SHARED` compares this separate calculation with the five simultaneous equations. `LH_WRAP_WRONG` changes just the last target to `a`. With `u` false and `t` true the correct value of `z` is false and the changed one is true.

Adding `t = b ∨ c ∨ a ∨ z` gives `T(b) ↔ b` by `LH_SIX_LEAST` and `LH_SHARED_PREDICATE`. When `b` is false, `LH_NONLEAST_SIX` also exhibits a fixed point with `t` true. This is why checking the equations alone would be insufficient. These are HOL proofs of the rule calculation for all values of the input propositions. Formal extraction of the corresponding Lean history belongs to stage 14.

## Why both inclusions hold

### From the least rules to the public interpretation

[truth.ml](nested/truth.ml) uses the stage 7 rule system with just the member and index list as a conclusion. A witness is a compact shape. `LH_TRUTH_GENERATED` identifies its generated truths with membership of `lh_star k` in the actual stage 9 predicate fibers. `LH_PRED_JOINT` and `LH_PRED_LEAST` specialize `LH_SPLIT_JOINT` and `LH_SPLIT_GENERATED` to the two sets of coordinates.

[transfer.ml](nested/transfer.ml) proves `LH_TRUTH_PREMISES`. Given a legal shape, truth at every child position is equivalent to having actual fields with the prescribed compact ordinary tuple. The proof reuses `LH_CHOICE_WIRED`, `LH_FIELD_UNPACK` and `LH_FIELD_REPACK`. It applies to dependent function fields with arbitrarily many inputs. `LH_PUBLIC_INTROS` reduces closure to the public constructor at these fields. `LH_LEAST_PUBLIC` gives `L(X) ⊆ P(X)`.

For the other direction, `LH_RULE_TRANSFER` is Lemma T4. It keeps the same witness and position set. Original premises remain true in `X`. Once every copied premise holds in `L(X)`, the fixed point equation gives the conclusion there.

### Good arguments and the index test

A member is good if its public truths at legal indices are in `L(X)`. An expression is good as an argument if all its complete registered subexpressions select good members and any completion by good arguments also selects a good member. Only members with legal index tuples need the recursive test.

1. [completion.ml](nested/completion.ml) starts with a legal application ending at a proposition code. A type code differs from the proof point. Reading backwards, `LH_SECTION_DROP` uses the section inverse, tagged graph and membership bounds to put both argument and result strictly below the function. `LH_COMPLETION_DROP` applies this at every required argument.
2. [under.ml](nested/under.ml) compares a registered prefix with its weakened spelling at the correct binder depth. [good.ml](nested/good.ml) uses `WF_MEASURE_GEN`, `WF_REC` and `LH_TC_WF` to obtain the recursive test. Its input stays a written term. Equal values do not merge occurrences.
3. [formation.ml](nested/formation.ml) proves Lemma T17 using `LH_TEST_APP` and `LH_ARGUMENT_FORM`. At a new application, prepend the present argument to any proposed completion. Under a binder, lift the supplied substitution and count the extra binder. A member with no legal index tuple satisfies the inclusion vacuously.
4. [argument_examples.ml](nested/argument_examples.ml) distinguishes an unindexed member, with the one tuple `[]`, from its sibling with no legal tuple. It checks variable capture, the supplied head of `f(p)` in `Wrap`, and selection of both matching positions.

### From the public interpretation to the least rules

[lineage.ml](nested/lineage.ml) identifies copied children. A supplied subexpression requires a depth-correct occurrence. For an inherited child, the two retracings give the same painted term. Observation stability and the earlier path premise identify an actual earlier input at the same indices. The Stage 14 review removed the redundant raw subtree test from this branch. It can miss a prefix under a binder, as [`LH_BOUND_PREFIX`](history/scoped.ml) shows. [`LH_ORIGIN`](nested/origin.ml) remains available for the raw occurrence analysis in Stage 11.

[earlier.ml](nested/earlier.ml) defines the matching condition. [origins.ml](nested/origins.ml) proves the inner induction. At each earlier component and index tuple, `lh_matches` asks for the conjunction of the least-copy truths at **every** matching new position. It is vacuous for no matches. The earlier system includes its auxiliaries. For each public rule witness, `LH_ORIGIN_INCLUSION` uses goodness in the supplied case and the induction hypothesis for the selected input in the inherited case. `LH_ORIGIN_INDUCTION` then applies rule transfer. The original `LH_CHILD_INCLUSION` and `LH_EARLIER_INDUCTION` remain as corollaries for callers with trace witnesses.

[declarations.ml](nested/declarations.ml) proves the outer induction by declaration rank. At a tested completion, the supplied arguments are already good by the premise of the test. They can contain symbols later than the earlier declaration. Only the remaining symbols of the template use the induction on rank. `LH_DECLARATIONS_GOOD` establishes goodness for every bare symbol. Structural formation at each registered application now gives `P(X) ⊆ L(X)` by `LH_PUBLIC_LEAST`.

### Return to the joint system

[predicates.ml](nested/predicates.ml) combines the inclusions before applying `LH_BEKIC_EQ`. [predicate_headers.ml](nested/predicate_headers.ml) proves `LH_REPLAY_FILLED` for the earlier witness and `LH_PREDICATE_HEADERS` for the actual compact system, including simultaneous induction at the public solution. [public_truth.ml](nested/public_truth.ml) defines the public vector with `lh_eval` and `lh_run_args`. `LH_PUBLIC_PREDICATE_CODE` yields literal equality of the header and the resulting public proposition code at each legal copy coordinate.

## What the history proof must supply

The local comparison uses no new axiom. The full parameterized theorem takes the following evidence for each common parameter tuple and each choice of originals. [Stage 14](stage14.md#8-restore-a-predicate-at-the-installed-originals) uses the least-pair theorem at the actual original solution. Only the evidence for that solution is needed for the installed code and induction.

* **Typed catalogue.** Provide the copy mask, public prefixes, legal index sets and public assignment. `LH_CATALOGUE_TYPED` reduces the descent hypotheses at all cuts to one typed path from each bare symbol through its fixed arguments and each legal tuple. `LH_PUBLIC_COPY_DATA` instantiates the public set with the evaluator.
* **Earlier blocks.** Give a declaration rank, the earlier vocabulary, restored component prefixes and the already generated earlier system at each specialization. `lh_prior_blocks` requires public truth there to give an earlier generated truth. Its induction ranges over all earlier components, including earlier copies.
* **Constructor comparison.** Supply the legal layouts, public introductions and the correspondence of earlier witnesses to new shapes at `(X,P(X))`. At every copied input prove [lh_child_origin](nested/origins.ml). Its two alternatives are supplied syntax under the lifted substitution, or an exact match to the prefix and actual interpreted indices of an input to the same earlier rule witness. [lh_prior_blocks](nested/declarations.ml) now uses this obligation through `lh_replay_origins`. The earlier trace interface still suffices via `LH_TRACED_ORIGINS`. Neither the prior block condition nor the rule comparison assumes the desired inclusion in `L(X)`. [The paired-scan argument](../docs/marked-occurrences.md) describes what must supply the fact.
* **Original operator.** Identify the public original rules with `F(X,P(X))` at each `X`. Preserve the resulting simultaneous induction in the history for later specializations.

## Replay and resume

Run `bash scripts/replay.sh` in Ubuntu WSL at the repository root. The [driver](replay.ml) uses HOL Light's sets, lists, well-founded recursion in `wf.ml`, `Library/iter.ml` for lifting, `Library/rstc.ml` for transitive closure and the stock propositional tautology procedure. The [stage audit](checks/stage12.ml) checks 116 distinct closed theorem values, including 32 definitions and the induction and recursion theorems for one datatype. It compares the 82 proved statements with explicit HOL terms.

The fresh batch replay in `.local/hol-replay.E8OLxTuQ.log` passed stages 0–12, the handoff checksums and all 13 reference conclusions. An independent interactive replay passed in `.local/live12.log`. Reconnection repeated the stage 11 and 12 audits and the stock check. During `LH_ARGUMENT_FORM` the proof search reported three warnings about unused instantiations. HOL Light proved the theorem and the audit confirmed its exact closed statement. The global axioms remain `ETA_AX`, `SELECT_AX` and `INFINITY_AX`. The generic theory keeps `oc_sizes k` as a hypothesis.

The [Lean example](../Lean-HOL-Light/details/evidence/weak-head-20261223/Shared.lean) passed under Lean 4.36.0. Lean printed six motives and reported the declared proposition `U` as the only axiom dependency of `generated`. The [independent Python calculation](../Lean-HOL-Light/details/evidence/weak-head-20261223/check.py) passed all 128 candidates, the original least solutions and the wrong target check.

For the updated lineage proof attach with `tmux attach -t '=lean-hol-stage14b'` in Ubuntu WSL. The original `lean-hol-stage12` session predates the change. At the HOL Light prompt use

```ocaml
lh_load "checks/stage12.ml";;
lh_check_stock ();;
LH_GOOD_EXISTS;;
LH_EARLIER_INDUCTION;;
LH_RESTORE_PREDICATES;;
LH_PREDICATE_HEADERS;;
LH_PUBLIC_PREDICATE_CODE;;
LH_SHARED_PREDICATE;;
LH_WRAP_WRONG;;
```
