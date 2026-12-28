# Stage 9 — direct families and their public operations

Start with [stage 8](stage8.md) at revision `29e61f2`. The mathematical reference is [the direct family and its methods](../docs/Lean-interpretation.tex#L2107). The [audit](checks/stage9.ml) contains the exact 128 lemma statements, including their hypotheses.

A block can introduce several families at once. Fix the common parameters. A point of the simultaneous relation is a pair `((i,js),z)`, where `i` selects a family, `js` lists its index values and `z` is a value at that index. The fiber at `(i,js)` will be the set decoded by its type. Index tuples can be large, so only individual fibers are packed.

**Scope.** This stage constructs the fibers, headers and node operation, and proves the public laws from explicit local conditions on how operations are installed. It does not construct an entire realizing environment from an arbitrary admitted declaration. The [installation requirements](#what-a-later-declaration-must-supply) are hypotheses. In particular a proof of positivity on its own does not establish `lh_public_operations`. The history construction must still discharge the conditions, including agreement for subsequent uses.

## From a declaration to its values

1. **Select the rows once.** [comparison.ml](families/comparison.ml) uses `LH_BLOCK_LAYOUT` and `LH_FIELD_CAP` in `LH_ORDERED_ROWS`. The pair at member `i` and constructor position `j` contains the compact fields and compact result expressions. This choice works for every fitting parameter assignment. `LH_ORDERED_TABLE` uses HOL Light's `list_of_seq` to keep the original order. `LH_ORDERED_PRESENTS` supplies the layout for stage 8. At height zero the ambient ceiling bounds the domains for reading tuples. There is no size condition on a set of predicate witnesses.
2. **Store functions without their future codomains.** [branches.ml](families/branches.ml) curries a function of a complete dependent input tuple. `LH_CURRY_STAGE` uses the graph and function bounds. `LH_CURRY_CONG` needs equality only on legal tuples. Empty input lists have one tuple. An empty domain has no complete tuples. Once the endpoint types are available, `LH_INPUT_FORM`, `LH_INPUT_BETA` and `LH_INPUT_ETA` identify these functions with sections of the iterated product.
3. **Construct the relations.** [direct.ml](families/direct.ml) uses a shape consisting of the row number and the tuple of ordinary fields. Each recursive position is a pair of the field number and a complete input. `lh_assemble` with flag `F` returns the fields in their written order. With `T` it constructs just the recursive hypotheses. `LH_DIRECT_SMALL` discharges both premises about the node in `LH_COMPACT_BOUND`. The label contains the original family code, its observation sequence at the result index and the original constructor number. The descriptor is a separate small input.
4. **Read the headers.** `LH_DIRECT_REALIZE` proves classification at the given positive height and exact decoding of the fiber. `LH_DIRECT_CASES` gives introduction and inversion with the original label. `LH_PRED_REALIZE` and `LH_PRED_INTRO_CASES` do the same at height zero using a truth value. The latter still requires the proof point in every child fiber. `LH_COMPACT_INDUCTION` supplies simultaneous induction for either choice of node.
5. **Return to the written fields.** [fields.ml](families/fields.ml) extracts the ordinary tuple and reads the actual functions at their input tuples. `LH_DIRECT_CONNECTED` and `LH_PRED_CONNECTED` use the realized headers to type those products. `LH_COMPACT_FIELDS` recovers all active children. `LH_COMPACT_CONSTRUCT` takes legal compact fields back to an applicable rule with those fields. A representative can have arbitrary values outside the active positions.
6. **Use the full-context comparisons.** With a realization of the temporary header environment, `LH_DOMAIN_VALUE`, `LH_TRACE_INDICES` and `LH_TRACE_PRODUCT` compare ordinary domains, indices and dependent products. The endpoint hypothesis is restricted to legal complete inputs. [alignment.ml](families/alignment.ml) makes that hypothesis precise for a whole row. `LH_WRITTEN_ROW` equates compact field legality with matching the ordinary tuple and successively inhabiting the source domains. `LH_WRITTEN_INSTANCE` proves equality of the written and compact output indices. In the other direction `LH_WRITTEN_INDICES` produces a valid ordinary tuple from the written walk. Use `LH_EVAL_AGREE` when moving predecessor expressions to the temporary table.

## Methods and computation

[methods.ml](families/methods.ml) uses the stage 7 answer relation. The method value receives **all fields first**, followed by the hypotheses in recursive field order. `LH_COMPACT_METHODS` reduces method legality to membership for the supplied method on each legal vector of child answers. Extensionality in the active answers is proved. The three compatibility arguments are separate.

| Case | Why the result is well defined |
|---|---|
| Positive data | `LH_DIRECT_DISTINGUISHES` uses node injectivity and uniqueness of the original constructor number within an owner. `LH_COMPACT_RECOVER` retrieves the shape and active child values. `LH_DATA_METHODS` proves compatibility without assuming equality of the total child functions. |
| Proof-valued answer | `LH_PROOF_METHOD_ROW` uses `LH_PROOF_COMPATIBLE` and `LH_ANSWER_ROW`. |
| Data answer from a proof | `LH_EMPTY_DISTINGUISHES` handles no constructors. `LH_SINGLETON_RECOVER` walks two field tuples. A proof field has a unique value. For other fields `LH_WHOLE_INDEX` uses the occurrence of the variable as an entire result coordinate. `LH_SINGLETON_DISTINGUISHES` requires the corresponding written walks and index equations. Apply `LH_METHOD_COMPATIBLE` and `LH_METHOD_ROW` with the predicate node. |

[peers.ml](families/peers.ml) works for any member of the simultaneous system. `LH_PARTIAL_APPLICATION` returns the curried suffix at each legal prefix. `LH_COMPLETE_PEER` applies it through the last argument. `LH_EVAL_ROW` computes the method position and argument lists in the generated source term. `LH_STORED_ROW_VALUE` uses the realization for the row check, where peer types suffice. It takes no peer computation equation. `LH_PEER_EQUATION` applies `LH_ANSWER_ROW` once the two argument lists have been identified.

[public.ml](families/public.ml) tracks the remaining syntactic telescope as well as its actual field values. That matters when a product collapses to a proposition. A used binder advances by substitution. An unused binder may be dropped by `LH_PLUG_UNUSED`, with independence of the assignment proved by `LH_TELESCOPE_FREE`. On a proof subject a legal selection needs a proof-valued field. [laws.ml](families/laws.ml) proves projection computation and reconstruction. `LH_MAJOR_VALUE` deals separately with a literal constructor, the fieldless proof guard and the allowed structure reconstruction. The source rule still requires the expanded row to have only plain fields for that third alternative.

## What a later declaration must supply

`LH_PUBLIC_LAWS` derives both `lh_field_contract` and `lh_block_laws` with the specific traversal invariant `lh_residual`. For `LH_STABLE_OPERATIONS` check the following for **each** table agreeing on the relevant symbols. A later argument may mention fresh names.

| Local premise | Evidence required |
|---|---|
| `lh_record_cases` | At legal parameter and index prefixes, every subject of a single-constructor family has a field list inhabiting the residual constructor telescope. It is a legal labelled node or the proof point at height zero. |
| `lh_projection_table` | Projection entries read the fields with `lh_select_field`, returning the proof point on proofs. |
| `lh_builds` | A saturated single constructor produces its fields in a legal node or the proof point. For an unindexed type the possible subjects share its label and arity or are all the proof point. |
| `lh_unique_single` and `lh_row_owner` | Lookup is unambiguous and a reconstructed single constructor has the same public name as the selected expanded constructor. [Stage 14a](history/registry.ml) proves both facts. Specialization can change the field and index expressions, so the old comparison of entire constructor records was too strong. |
| `lh_installed_peers` | For a parameter and method tuple admitting a legal peer call, supply one compact system, legal compatible methods and the evaluation of every peer as its answer section. Match a legal constructor to an applicable rule at the given component and indices. Identify the selected method, fields and evaluations of the recursive calls. The fieldless guard needs a propositional carrier. These matches must also be proved for restored rows. |
| `lh_primitive_laws` | The separate literal, numeric and quotient laws at the same table and traversal invariant. |

Stage 11 may use these predecessor facts to identify the ordinary values of calls, applications, projections and constructors. For proof subjects retain occurrences and the particular row and child witnesses separately. Equality of proof points alone does not identify a constructor. Tracking that information through directed computation remains the task of stage 11. Stage 14 must establish the table conditions from the history in the proper order. In particular the realization used for U4 precedes the public laws, and the realization used to compare row bodies precedes their computation rules.

## Checked examples

The [examples](families/direct_examples.ml) test the following source rules and semantic operations. They are local tests, without a claim of admitting four complete declaration histories.

* `LH_PAIR_SOURCE_ROWS` checks the two peer calls and argument order in a mutual indexed block. `LH_PAIR_DIRECT` uses those source owners, results and constructor numbers with the concrete node. The base at component 0, index 0 gives a value at component 1, index 1 and then at component 0, index 2.
* `LH_EMPTY_SOURCE` checks the source elimination test and `LH_EMPTY_DIRECT` proves the positive header decodes to the empty set.
* `LH_DEPENDENT_TRAVERSE` tests substitution into the second field. `LH_DEPENDENT_RECORD` stores a proposition and its proof, checks that the second projection inhabits the first and reconstructs the node.
* `LH_TOKEN_INDEX` accepts `Token n`. `LH_HIDDEN_INDEX` reduces the test for `Hidden (succ n)` exactly to the proof-field condition. A nonproof argument hidden under successor therefore fails.
* `LH_SPECIAL_SOURCE_ROW` and `LH_SPECIAL_COMPUTES` pass the child and its recursive answer to the ordinary method. `LH_SPECIAL_MAJOR` reduces the allowed major to syntactic equality in this example.

## Replay and resume

Run `bash scripts/replay.sh` from the project root in Ubuntu WSL. The [driver](replay.ml) loads ten new proof files and the stage audit. The audit checks 175 distinct theorem values for empty hypotheses and no free term variables. It also compares each proved lemma with an explicit HOL term. The development reuses the existing HOL Light list, pair, natural number and choice libraries, the project's stage and product results and the generic rule package. No new datatype or axiom is required.

The final batch replay in `.local/hol-replay.Ux2miE2v.log` passed stages 0–9, the handoff checksum test, all 13 reference conclusions and the stock axiom audit. The clean interactive replay also passed, followed by a second check of the stage audit and axioms on reconnection. The only global axioms are `ETA_AX`, `SELECT_AX` and `INFINITY_AX`. The size condition remains a hypothesis. The type inference warning on `LH_DIRECT_READY` reflects a polymorphic row index in this layout predicate. The rule systems and theorems that use it specialize that index to `num`.

Attach with `tmux attach -t '=lean-hol-stage9'` in Ubuntu WSL. At the HOL Light prompt the following commands recheck the audit and display some principal statements.

```ocaml
lh_load "checks/stage9.ml";;
lh_check_stock ();;
LH_DIRECT_REALIZE;;
LH_PRED_INTRO_CASES;;
LH_WRITTEN_ROW;;
LH_WRITTEN_INSTANCE;;
LH_DATA_METHODS;;
LH_PUBLIC_OPERATIONS;;
LH_PUBLIC_LAWS;;
LH_STABLE_OPERATIONS;;
```
