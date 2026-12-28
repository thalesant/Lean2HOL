# Stage 3 — sorts and dependent functions

This stage formalizes [the decoder and sort table](../docs/Lean-interpretation.tex#L636) and [the dependent function model](../docs/Lean-interpretation.tex#L746). It builds on [stage 2](stage2.md) at commit `27d863d`. For each size sequence `k`, the definitions give a single table valid at every finite ceiling. Theorems that rely on sizes take `oc_sizes k` as a premise.

## Reading a typing assertion

| Expression | Meaning |
|---|---|
| `lh_sort k i` | The code for `Sort i`, called Uᵢ in the manuscript |
| `lh_class k i` | The set of type codes classified at level `i` |
| `lh_class_code k i` | The packed code for that set at the next level |
| `lh_el k a` | The set of values of the type code `a` |
| `lh_typed k i j a b` | Domain `a` belongs to class `i` and every legal `b x` belongs to class `j` |
| `lh_section k a b f` | For every `x IN lh_el k a` the value `f x` lies in `lh_el k (b x)` |

The code for the sort of propositions is U₀. Its carrier contains the two codes `lh_bot k` and `lh_top k`. The true code in turn has a singleton carrier containing `lh_star k`. A function returning the true code therefore returns a type. A function returning a proof of that type returns the proof point.

## Constructing the table

1. [Decode tags](model/decode.ml). Parse a tag with valid fields using stage 2 injectivity. A data or product type stores its carrier in the last field. Only a sort tag needs to consult the table. `LH_DECODE_OFF` gives the empty carrier outside the supported forms.
2. [Restrict the allowed carriers](model/carriers.ml). An inductive carrier contains nodes with an original family label and a sequence graph. A quotient carrier records its level, domain and original relation. At this stage the sequence is a parameter. Later stages construct it from the specific declaration. The noncollapsed product branch stores tagged section graphs.
3. [Build the classes](model/sorts.ml). `lh_table k n` stores the predicates through level `n`. Each successor step uses the [least fixed point](rules/least.ml) from stage 1. A premise at the new level consults the candidate class for membership and the preceding table for decoding. Enlarging the candidate preserves the rule. `LH_CLASS_INDUCT` and `LH_CLASS_SHAPE` provide induction and inversion.
4. Establish `LH_SORT_CLASS`. The only class containing Uᵢ is class `SUC i`. Thus any sort lookup needed at the current step already appears in the preceding table. `LH_DECODER_AGREES` replaces the provisional decoder by `lh_el` on legal inputs. `LH_CLASS_EQ` proves that equality of classes also determines the level.
5. [Recover sizes and the proof point](model/size.ml). `LH_SIZE` lifts a type and its decoded carrier to any positive level at least as large as its classifier. `LH_ZERO_FINITE` proves hereditary finiteness in the base case. `LH_CLASS_PACK` obtains the code of each stored predicate at the next level. `LH_PROOF_POINT` characterizes exactly when a legal type contains the proof point, and `LH_STAR_NOT_TYPE` excludes it from every sort.

For subsequent proofs use [`LH_CLASS_POS`](model/products.ml). This is the final positive-level rule in terms of `lh_pi`, with the auxiliary decoder, carrier bounds and off-domain choices eliminated. Its reverse direction uses the product formation theorem.

## Interpreting a binder

The [binder definitions](model/binders.ml) inspect only what the expression supplies.

| Operation | Test | Result when the test succeeds | Otherwise |
|---|---|---|---|
| `lh_pi k a b` | Every fiber **type** is a proposition | True if all are true, false otherwise | Product code with a graph of types and a carrier of functions |
| `lh_lam k a f` | Every **value** is the proof point | The proof point | Tagged graph of values |
| `lh_app k z x` | The function value is the proof point | The proof point | Evaluation of its stored graph on a legal input |

For a typed family use `LH_PI_FORM` to obtain the classifier `lh_imax i j`. This is zero when `j = 0` and `MAX i j` otherwise. A positive class can share the true code with class zero. In particular an empty domain makes both universal tests true, including when the product has a positive classifier.

The [section proofs](model/sections.ml) work with total HOL functions and require agreement only on the legal domain. `LH_LAM_IN` and `LH_APP_IN` give the two typing laws. `LH_BETA` evaluates a legal section and `LH_ETA` reconstructs any product member. `LH_FUN_EXT` reduces equality to agreement on legal inputs. The three congruence theorems are in [binders.ml](model/binders.ml).

For literal equality of functions, `lh_space` uses the canonical representatives from HOL Light's `cartesian_product`. The inverse sends `z` to `RESTRICTION (lh_el k a) (lh_app k z)`. `LH_SECTION_INVERSES` proves both compositions and `LH_SECTION_BIJ` states the resulting `BIJ`. The proofs use stock list, pair and set theorems, natural recursion, choice, and the existing graph and cardinality bounds. No further external library is needed.

## Separation and overlap

* [`LH_CARRIER_KIND`](model/size.ml) separates proof points, type codes, tagged functions, nodes and quotient classes. [`LH_FAMILY_SHARED` and `LH_QUO_SHARED`](model/separation.ml) recover the common family data or the original quotient relation from a shared value.
* For two noncollapsed products, [`LH_PI_EQ`](model/products.ml) recovers the domain and every legal codomain code. `LH_PI_SHARED` characterizes a common value by equal domains and a common output at each input. HOL choice supplies the converse. `LH_PI_LEVELS` gives the exact possible levels. `LH_SORT_SHARED` limits intersection between different classes to true and noncollapsed products.
* [The examples](model/examples.ml) cover the empty domain, a false fiber, returning a proposition code, and distinct empty targets. `LH_SORT_OVERLAP` proves the manuscript's shared-product argument for any level-one nonpropositional code in the role of `Nat`. `LH_OVERLAP` proves the ordinary function-type example for every inhabited domain. The constant function returning true belongs to both `A → Sort 1` and `A → Sort 2`. The constant function returning U₀ belongs only to the former.
* `LH_CLOSED_OVERLAP` takes `A = Sort 0`, inhabited by the true code. It supplies a closed witness now, independently of the later interpretation of the primitive natural number declarations. It proves that the two carriers intersect and differ.

Stage 3 establishes these laws for the semantic operations. Syntax, substitutions, soundness of source judgments and construction of declaration histories remain separate stages.

## Replay

Run `bash scripts/replay.sh` from the repository root in WSL. The [stage 3 audit](checks/stage3.ml) checks 118 lemmas and 34 definition theorems for distinctness, empty hypothesis lists and absence of free term variables. It compares 37 principal statements to explicit HOL terms and separately proves three concrete boundary cases.

The clean batch run and a separate fresh interactive run both passed stages 0–3. The batch run verified the handoff checksums and matched all 13 original statements. The local transcript is `.local/hol-replay.0P5vywMg.log`. The live audit also passed after reconnecting. The axiom list remained `ETA_AX`, `SELECT_AX` and `INFINITY_AX`.

## Resume

Inspect `tmux capture-pane -pt '=lean-hol-stage3:' -S -45` and attach with `tmux attach -t '=lean-hol-stage3'`. At the idle HOL prompt, run

```ocaml
project_root;;
lh_load "checks/stage3.ml";;
lh_check_stock ();;
LH_CLASS_POS;;
LH_PI_FORM;;
LH_SECTION_INVERSES;;
LH_CLOSED_OVERLAP;;
```

For a new process, follow the [setup instructions](../README.md#resume-or-restart-in-wsl) using the stage 3 session name and [load the driver](README.md) once. Always replay in a fresh process after editing the sources.
