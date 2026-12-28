# Stage 10. Typed replacement and restoration of positive data

When expanding a type of trees with a field of type `List Tree`, the construction introduces a private list family. A value of the old list type must serve directly as a value of the private family. No conversion function should appear in the interpretation of a constructor. This is the positive data case of [§7, Theorem 7.4](../docs/Lean-interpretation.tex).

**Main results** — `LH_RESTORE_DATA` proves equality of the observation sequences, the sets of values and the full type codes at legal indices. `LH_RESTORE_CONSTRUCTOR` proves equality of the curried constructor values when the two telescopes agree and completed arguments give the same node label. Both are local results. The [history proof](../docs/formalization-plan.md#14-extract-the-presentation-and-construct-the-whole-history) must instantiate the premises below for every admitted block.

## Follow one copied occurrence

1. **Find the public call.** [Replacement](nested/replacement.ml) keeps all occurrences of a repeated key. `LH_DISCOVERY_INDUCT` is induction on the position of first discovery. The step may use keys in a strictly shorter prefix. `LH_UNWALK` proves the inverse by induction on the actual syntax, collecting the entire application spine before restoring its head. Returning to a registered key uses lookup. `LH_INVERSE_BLOCK` gives one inverse for all original and specialized constructor telescopes. `LH_SPECIAL_COMPOSE` handles both term and level substitutions.
2. **Type the fixed prefix.** [Prefixes](nested/prefixes.ml) proves `LH_K52_VALUE` at every fitting parameter assignment. The conclusion concerns the whole remaining product. `LH_N2_HEAD` recovers a domain sort from the predecessor context. `LH_COPY_TYPE` uses the ground equality Q1 supplied by N3 to type the section with the required terminal sort. `LH_PUBLIC_PREFIX` extracts the guards from expansion, using the temporary signatures for K.52 and the predecessor for N2. It identifies the earlier application with the curried table from agreement on complete legal inputs. At a prefix with no completion, `LH_PREFIX_EXT` still applies by function extensionality.
3. **Compare the fields in order.** [Transport](nested/transport.ml) lifts parameter agreement under additional binders. `LH_DISCOVERED_VALUES` and `LH_WALK_EVAL` carry it through the source traversal. `LH_REPLACE_SPECIAL` composes specialization with expansion. The relation `lh_parallel` compares the next two domain codes and continues at every element of that domain. At the end it compares the entire list of result indices. This avoids trying to recover the factors from an equality of interpreted products.
4. **Separate the equations.** [Splitting](nested/split.ml) partitions the generated set by the conclusion coordinate. The premises can refer to either group. `LH_SPLIT_JOINT` and `LH_SPLIT_GENERATED` give the jointly monotone least pair. `LH_FROZEN_COPIES` applies `LH_FREEZE_RIGHT`. For the final comparison it suffices to leave all original entries fixed and prove uniqueness on the remaining entries.
5. **Compare labels before carriers.** [Profiles](nested/profiles.ml) describes a public header and its finite observations with `lh_track`. Depth zero records the family and indices. At the next depth the constructor list contributes its first fields. `LH_SEEN_FIRST` uses the stage 8 readback theorem on completed inputs. `LH_DEPTH_RESTORE` compares every legal coordinate simultaneously using all smaller depths. `LH_SEQUENCE_RESTORE` turns these equal observations into equal graphs. No equality of the new and earlier carriers occurs in these premises.
6. **Run one step with public children.** [Data](nested/data.ml) substitutes actual decoded public values for child premises. `LH_PUBLIC_STEP` uses `LH_FIELD_UNPACK` to turn a successful rule into fields, and `LH_FIELD_REPACK` to recover a rule from those fields. `LH_COPY_EQUATION` uses the earlier cases law. In particular `LH_ROW_WIRING` needs class membership only at active targets. Assuming `lh_connected` here for the public codes would already require the fiber comparison.
7. **Prove uniqueness.** [Descent](nested/descent.ml) follows a complete tuple backwards. At a chosen non-star output the enclosing abstraction stores a graph. Its output lies strictly below that graph and the graph below the function. Continue back to a stored field and then to the node. `LH_DIRECT_FALLS` applies this proof both to public children and to generated children. `LH_UNIQUE_DATA` uses well-founded induction for every index at once. It carries the same rule witness in either direction, comparing only its strictly smaller inputs.
8. **Restore the public operations.** [Constructors](nested/constructors.ml) supplies `LH_DIRECT_TRACK` and `LH_OLD_ROWS` for an earlier direct block. `LH_COPIED_ROW` transfers earlier written fields to the expanded row. `LH_WRITTEN_CHOICES` constructs the compact ordinary tuple, even if an earlier ordinary field has become recursive. `LH_PRIOR_PRESENTATION` reindexes the cases law by these tuples. With the original descriptor, the code equality follows by substitution. The label of a completed constructor is the tuple of family, restored sequence and original constructor number. `LH_RESTORE_CONSTRUCTOR` lifts equality of those labels at fitting field lists through the abstractions.

## What the history proof must supply

The comparison fixes the block parameters. A coordinate `q` contains a component number and an index list. `D q` means the coordinate is legal and `C q` identifies the copies. The table `c` uses the constructed original codes on originals and the earlier public codes on copies.

| Local input | Evidence to bring to the proof |
|---|---|
| Discovery and private names | Match the expansion witnesses, use distinct private names for distinct registered pairs of key and sibling, and show absence of private names in the public telescopes. Nothing about unused entries of the numbering function is needed. |
| Realizations and calls | Supply predecessor and temporary header realizations at an agreeing table, fitting parameters, binder lists and the earlier application law at completed indices. Install the earlier parameter application at the corresponding private head for the comparison. |
| Compact rules | Supply `lh_direct_ready` and `lh_targets`. Establish that a legal result has legal child indices on every complete input. Use the ordered rows, U4 traces and the alignment of the temporary header calls with those endpoints. |
| Old observations and cases | Match seeds, constructor order, first field interpretations and the earlier generation law under specialization. `lh_observations` records the recurrence to be compared. `lh_prior_rows` records the earlier cases law and field correspondence. Use `LH_PRIOR_PRESENTATION` with the actual source row numbers and terminal indices. The proof allows the earlier compact representation of a field to differ. |
| Publication | Supply the same public family kind, descriptor evaluated at the actual arguments and constructor number. Identify the original coordinates with their fixed generated fibers. Use the restored sequences to compare labels at completed tuples. Carry the resulting laws to agreeing tables. |

These are proof obligations under the local hypotheses, with no extra axiom. The [readiness review](../docs/stages-1-9-review.md) explains why the argument using strict descent cannot be used unchanged for predicates.

## Examples

[The tests](nested/examples.ml) exercise the parts of [one list, two induction hypotheses](../Lean-HOL-Light/details/one-list-two-motives.md) that matter for replacement and recursion.

* `LH_ALIAS_ARGUMENT` evaluates an identity application. `LH_SHARED_VISIT` calculates the key for a nested argument. `LH_SHARED_ROUTE` checks two distinct keys for three positions, with the same key for the first and third. It links the resulting routing to the input map of the test rule system.
* `LH_SHARED_ANSWERS` uses the stage 7 answer operator on an arbitrary HOL list. The pair requests Q, R, Q on the very same list. Q gives 1 or 3, R gives 2 or 4, and the pair combines the answers as decimal digits. The result is **121 for the empty list and 343 for every nonempty list**. This is a local rule-system test. It does not construct the entire Lean declaration history.
* `LH_NESTED_BLOCKED` gives the first input a singleton domain and the next an empty domain. It proves that there is no child position, that the first view is top, and that the assembled field is the proof point.

## Replay and resume

Run `bash scripts/replay.sh` from the repository root in Ubuntu WSL. The [driver](replay.ml) loads all preceding stages, nine stage 10 files and the [audit](checks/stage10.ml). It reuses HOL Light's lists, pairs, choice, well-founded induction, `Library/iter.ml` and the transitive closure in `Library/rstc.ml`. The audit checks 111 distinct closed theorem values, including 22 definitions, and compares the 89 proved statements with explicit HOL terms.

The final fresh batch replay in `.local/hol-replay.QzNKDw3D.log` passed stages 0–10, the handoff checksums, the 13 reference conclusions and the stock axiom checks. The independent interactive replay in `.local/stage10-final.log` also passed. On reconnection the audit checked all 89 statements again and the stock check passed. The only global axioms are `ETA_AX`, `SELECT_AX` and `INFINITY_AX`. The size assumption `oc_sizes k` remains explicit.

Attach with `tmux attach -t '=lean-hol-stage10'` in Ubuntu WSL. At the HOL Light prompt use

```ocaml
lh_load "checks/stage10.ml";;
lh_check_stock ();;
LH_INVERSE_BLOCK;;
LH_PUBLIC_PREFIX;;
LH_REPLACE_SPECIAL;;
LH_RESTORE_DATA;;
LH_RESTORE_CONSTRUCTOR;;
LH_SHARED_ANSWERS;;
LH_NESTED_BLOCKED;;
```
