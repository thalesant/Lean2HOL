# Stage 2 — sets, graphs and tagged values

This stage covers the closure arguments in [§2.1.4](../docs/Lean-interpretation.tex#L540) and the [encoding dictionary in §2.2](../docs/Lean-interpretation.tex#L599). It builds on [stage 1](stage1.md) at commit `5d89dc2`. The model still uses one coding function for each size sequence. All size assumptions occur inside theorem statements.

## How to read the interface

Keep two kinds of objects separate. A variable `s : A -> bool` denotes a HOL set of codes. Its code `lh_code k s : A` is a single object of the model. Given `oc_sizes k`, the following steps go in both directions.

1. Prove `lh_small k i s`. This means `s SUBSET lh_stage k i` and `s <_c k i`. The first bound controls the elements, the second the cardinality. Even an empty set needs a positive level for packing.
2. Use `LH_SMALL_PACK` to put `lh_code k s` in the same stage and recover `s` as its exact member predicate.
3. Given `a IN lh_stage k i`, use `LH_ELTS_SMALL` to start with the small predicate `lh_elts k a`. Stage 1's `LH_STAGE_INVERSION` recovers `a` from that predicate.

For example, `lh_sections k d b` denotes the set of graph codes with domain `d` and fibers `b x`. First prove `lh_small k i d` and `lh_small k i (b x)` for each `x IN d`. Apply `LH_SECTIONS_SMALL` and then `LH_SMALL_PACK`. The result is a code at level `i` whose members are exactly the sections. The type code `lh_prod k a g s` will later store such a carrier code as its third field. The decoder and its special treatment of propositions belong to stage 3.

## Proof map

| File | Lemmas | Definitions | Main results |
|---|---:|---:|---|
| [Closure](sets/closure.ml) | 20 | 2 | Finite sets, subsets, bounded images, binary and indexed unions, powersets and lifting between stages. `LH_POWER_ELTS` characterizes the coded subsets. |
| [Pairs](sets/pairs.ml) | 19 | 3 | Kuratowski pairs, dependent sums and products. `LH_PAIR_EQ` allows equal coordinates. `LH_TC_WF` and `LH_TC_STAGE` give well-founded descent and stage inheritance. |
| [Graphs](sets/graphs.ml) | 17 | 3 | Domain recovery, lookup, reconstruction, equality, sections, their size bound and descent to inputs and outputs. |
| [Sequences](sets/sequences.ml) | 15 | 5 | Natural codes, tuples, projections and the small set of all finite tuples over a small alphabet. |
| [Tags](model/tags.ml) | 8 | 10 | Generic tags, nine constructors, separation, stage inversion and descent to individual fields. |

### Graphs

`LH_GRAPH_CONG` shows that changes off the domain have no effect. `LH_GRAPH_MEM` lists the members without unfolding the coding function. `LH_GRAPH_PAIR` tests a particular pair of **valid** codes. The validity condition protects the use of pair injectivity. `LH_GET_GRAPH` specifies evaluation on the given domain. Off-domain lookup has no specified meaning.

The proof uses HOL Light's `cartesian_product` and `RESTRICTION` from `sets.ml`. `LH_IN_SECTIONS` allows any total function taking legal values on the domain. `LH_SECTION_RECONSTRUCT` recovers a section by evaluating its graph and forming the graph again. `LH_SECTION_EXT` reduces equality to pointwise equality there.

For the size bound, let `B` be the union of the fibers. Every graph is a subset of the coded pairs in `d × B`. Therefore the set of graph codes is contained in the coded powerset of that product. `LH_SECTIONS_BOUND` proves this inclusion. `LH_SECTIONS_SMALL` combines it with the three closure results. This avoids a bound on the full HOL function space.

### Numbers, tuples and tags

The natural code of zero and the empty tuple are both the empty-set code. A successor takes a singleton. A nonempty tuple pairs its head with its tail. `LH_NAT_EQ` proves injectivity and `LH_NATS_PACK` packs the range in level one. To bound lists even over an empty or finite alphabet, `LH_LIST_BOUND` first adds a disjoint copy of the naturals, then uses `CARD_LE_LIST` and `CARD_EQ_LIST_GEN` from `Library/card.ml`. `LH_PROJ_TUPLE` recovers each in-range coordinate.

`lh_tag k j xs` pairs the natural code of `j` with the tuple of `xs`. Equality recovers both the tag and the entire list of valid fields, including its length. The constructor names follow the manuscript.

| Tag | HOL constructor | Contents |
|---:|---|---|
| 0, 1, 4 | `lh_bot`, `lh_top`, `lh_star` | False, true and the proof point, all with empty field lists |
| 2 | `lh_sort` | Level |
| 3 | `lh_ty` | Level, kind, descriptor and carrier |
| 5 | `lh_prod` | Domain, graph of codomain codes and carrier |
| 6 | `lh_fn` | Domain and graph of actual outputs |
| 7 | `lh_node` | Label and a tuple of fields |
| 8 | `lh_qclass` | Level, domain, original relation and equivalence class |

`TC (lh_mem k) x y` uses HOL Light's **nonempty** transitive closure from `Library/rstc.ml`. It means that starting at `y` and taking one or more membership steps reaches `x`. `LH_TAG_BELOW` reaches the tag number's code, the tuple and every field. `LH_NODE_BELOW` also passes through the inner tuple of a constructor node.

## Replay

Run `bash scripts/replay.sh` from the repository root in WSL. The [stage 2 audit](checks/stage2.ml) checks all 102 distinct results for empty hypothesis lists and absence of free term variables. It compares 26 key statements against explicit HOL terms and exercises coincident coordinates, a singleton with an empty fiber and a function changed off its domain. `LH_SECTIONS_EMPTY_DOMAIN` proves the empty domain has exactly one graph. `LH_SECTIONS_EMPTY` proves that an empty fiber anywhere on the domain is necessary and sufficient for there to be no sections.

The clean batch replay and a separate fresh interactive replay both passed through stage 2. The final local transcript is `.local/hol-replay.q92DLpyl.log`. The batch run verified the handoff checksums and matched all 13 original statements. Both sessions retained exactly `ETA_AX`, `SELECT_AX` and `INFINITY_AX`.

## Resume

Inspect `tmux capture-pane -pt '=lean-hol-stage2:' -S -40` and attach with `tmux attach -t '=lean-hol-stage2'`. At the idle HOL prompt the following commands recheck the loaded bindings.

```ocaml
project_root;;
lh_load "checks/stage2.ml";;
lh_check_stock ();;
LH_SECTIONS_SMALL;;
LH_TAG_STAGE_IFF;;
```

If the session has ended, follow the [startup instructions](../README.md#resume-or-restart-in-wsl) using the name `lean-hol-stage2`, then [load the project driver](README.md) once. After edits use a fresh process for acceptance.
