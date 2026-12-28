# Stage 8 — small fibers and labels without cycles

Fix a mutual block, its parameters and a positive result height `h`. There may be far too many indices to put them all into the universe at height `h`. The result needed for a type is smaller in scope. At each given index we must be able to pack its values. A second problem is how to label those values before the new type codes exist.

This stage proves the [tree bound](../docs/Lean-interpretation.tex#L1874), constructs the [compact rules](../docs/Lean-interpretation.tex#L1940) and implements the [observations and readback](../docs/Lean-interpretation.tex#L1996). It starts from `3d4399c`. All results that need the size condition take `oc_sizes k` as a hypothesis.

## What the bound gives

In [shapes.ml](families/shapes.ml), `LH_COMPACT_BOUND` has the following conclusion for **every** external index `u`.

```ocaml
`lh_small k h (lh_fiber (lh_compact_rules k v d cs rows owner result n) u)`
```

`lh_small` gives both containment in the stage and a strict cardinal bound. [`LH_SMALL_PACK`](sets/closure.ml) then gives a code at height `h` with exactly those members. The more general [`LH_FIBER_PACK`](families/paths.ml) states both packing equations for abstract shape rules.

| Input | Meaning |
|---|---|
| `v` and `d` | Evaluation in the predecessor and an assignment for the fixed parameters. |
| `cs` and `rows` | Allowed row numbers and the ordered compact fields of each row. |
| `owner` and `result` | The position in the expanded block and the compact expressions computing the result indices. |
| `n s f` | The node made from shape `s` and a total representative `f` for the child values. |

In addition to the size condition and `0 < h`, the theorem requires a bounded layout for each allowed row. For each legal shape, `n` must give the same result on assignments agreeing at its active positions, and it must preserve membership in the stage when the active child values belong to that stage. These two obligations remain for the particular node operation of stage 9.

## How to follow the proof

### 1. Count witnesses

[paths.ml](families/paths.ml) reuses the answer relation of [stage 7](stage7.md). The answer attached to a generated conclusion is a tree, represented by a set of pairs of a finite address and a label. The empty address names the root. An edge prepends its child position to the address in the subtree. The parent's shape is already recorded at the parent address, so the alphabet can be the union of position sets.

* `LH_WITNESS_EXISTS` uses simultaneous choice for the premise trees. `LH_WITNESS_IN` forgets a witness and recovers generation and the support bound.
* `LH_WITNESS_UNIQUE` proves uniqueness **from tree to indexed conclusion**. Equal trees give equal root labels and equal subtrees at each active position. Induction on the first witness gives equality of the child conclusions. One conclusion can have several witnesses.
* `LH_ADDRESS_BOUND` injects address-label pairs into the coded product of finite sequences and labels. `LH_FOREST_BOUND` uses `CARD_LE_POWERSET` and `CARD_LET_TRANS` from `Library/card.ml`, the size closure law and `LH_SEQUENCES_SMALL`. The latter uses `LH_LIST_BOUND`, including for finite or empty alphabets.
* `LH_TREE_IMAGE` expresses one fiber as an image of its witness set. `LH_GENERATED_STAGE` checks where the values lie. `LH_TREE_BOUND` applies the stage 2 image bound. No height restriction or test of arbitrary tree codes enters generation.

### 2. Recover usable compact fields

[compact.ml](families/compact.ml) makes the existential choices in the [positivity tests](source/positivity.ml) explicit. `LH_ARG_RECOVER`, `LH_ENDPOINT_RECOVER`, `LH_INPUT_RECOVER` and `LH_FIELD_RECOVER` are equivalences. Each trace retains the original syntax, typed path and comparison obligations at their respective contexts. The compact output uses `lh_given a` for an ordinary field and `lh_branch i es ts` for a recursive field targeting component `i` after inputs `es` with index expressions `ts`.

[shapes.ml](families/shapes.ml) uses `LH_RELATIVE` on the predecessor typing premise and `LH_SIZE` at the positive ambient height. `LH_BLOCK_LAYOUT` recovers traces and bounded layouts for the constructors of each position, in order, uniformly over fitting parameter assignments. `LH_ARG_SOUND` validates the compact index arguments successively at the previously supplied arguments. The comparisons in the full constructor context remain available for stage 9, once the temporary headers are legitimate.

A shape pairs the row number with the tuple of ordinary fields. The compact assignment grows only at ordinary fields. A child position pairs the field number with a complete legal argument tuple. Thus two fields retain separate positions even when they target the same index. `LH_SHAPE_SET_SMALL` bounds both sets by dependent sums and images. `lh_shape_index` and `lh_shape_target` return a component and an external list of index values.

### 3. Read a type or preview a recursive field

[shade.ml](families/shade.ml) reads existing codes using the stage 3 decoder and product inversion. It keeps the truth and sort codes, the original quotient relation and domain, or the original family label and the requested profile entry. For a product it reads the domain at depth zero and adds a graph of shallower fiber observations at the next depth. `LH_SHADE_SMALL` bounds each observation.

[readback.ml](families/readback.ml) treats recursive fields before their endpoint codes are available. `lh_along` quantifies over complete legal inputs. `LH_BRANCH_STATUS` proves that the iterated product is `lh_top k` exactly when there is no completion, assuming positive data endpoints. An endpoint whose data carrier is empty still counts as a completion. `LH_PREVIEW_READBACK` shows that agreement through depth `n` at each complete endpoint suffices to recover the view at depth `n`. The proof uses the stage 3 product and graph laws.

### 4. Form the simultaneous sequence

[views.ml](families/views.ml) computes `lh_seed` from the original family label and the particular index. It retains each entry in the stage with tag 15 and marks other entries with tag 16. At the next depth it pairs the seed with the tuple of constructor observations in order. A nullary constructor uses tag 17. Otherwise `lh_first_view` reads the first field only.

`lh_layers` uses ordinary natural-number recursion with the preceding depths available as a function. `LH_LAYERS_STABLE` and `LH_VIEW_STEP` establish the intended recurrence. `LH_SEQUENCE_PACK` packs a graph on the coded naturals, proves `lh_profile` and recovers every entry. The input `lh_presents` requires small original labels and bounded rows at every component number. Unused numbers may be assigned a fixed small label and an empty row list. No graph is formed over all indices.

`LH_SEQUENCE_SHOWS` connects a legal endpoint bearing this sequence to the finite agreement condition. `LH_FIRST_READBACK` also permits another sequence agreeing only through the depth requested. This is the form needed when restoring copies. `LH_NO_SELF_NODE` uses well-foundedness of strict membership chains to exclude a legal data value containing its own type code.

## Checked examples

| Test | Result |
|---|---|
| [Direct child and empty input](families/shapes.ml) | `LH_DIRECT_PORT` gives exactly the position for the empty tuple. `LH_EMPTY_PORTS` gives the empty set if the first input has no values. |
| [Two inputs](families/examples.ml) | `LH_TWO_INPUTS_BLOCKED` has an inhabited first domain and an empty second domain. Its preview is the truth code at every depth. |
| [Unbounded paths](families/infinite.ml) | Rule 0 asks for every positive numeral, rule 1 has no children and rule `n+2` asks for `n+1`. `LH_STAIR_ROOT` proves generation and infinite branching. `LH_UNBOUNDED_TREE` exhibits one witness containing addresses of every finite length. `LH_STAIR_SMALL` bounds this fiber at every positive height. |
| [Nested lists](families/examples.ml) | `LH_LIST_OBSERVATION` reads the head of `cons`. `LH_NESTED_LISTS` proves distinct observations and disjoint carriers at every finite nesting depth from distinct original labels, as for Nat and Bool. It assumes legal codes with the indicated profiles. Construction of the source declarations belongs to later stages. |
| [Unused parameter](families/examples.ml) | `LH_UNUSED_PARAMETER` proves equality of the profiles and the nullary nodes for arbitrary parameter choices. `LH_RETAIN_EQ` characterizes exactly when retained index entries coincide. |

## Replay and resume

Run `bash scripts/replay.sh` in Ubuntu WSL. The [driver](replay.ml) loads eight new files. The [audit](checks/stage8.ml) checks 148 distinct theorem values for empty hypotheses and no free term variables. These comprise 96 lemmas, 50 definitions and the induction and recursion results of one datatype. All 96 lemma statements are checked again against explicit HOL terms.

The clean batch and interactive replays both passed stages 0–8. The batch run verified the handoff checksums and matched all 13 original conclusions. Its local transcript is `.local/hol-replay.CRJ1B94z.log`. Repeating the stage audit and stock check after reconnection also passed. The only global axioms are `ETA_AX`, `SELECT_AX` and `INFINITY_AX`.

Inspect `tmux capture-pane -pt '=lean-hol-stage8:' -S -48` or attach with `tmux attach -t '=lean-hol-stage8'`. At the HOL prompt try

```ocaml
lh_load "checks/stage8.ml";;
lh_check_stock ();;
LH_BLOCK_LAYOUT;;
LH_COMPACT_BOUND;;
LH_SEQUENCE_PACK;;
LH_FIRST_READBACK;;
LH_UNBOUNDED_TREE;;
LH_NESTED_LISTS;;
```

For a fresh session use the [launcher](../README.md#resume-or-restart-in-wsl) and [load the driver](README.md) once.
