# Stage 7 — dependent recursion for indexed rules

A single value can occur at several indices. Conversely, two constructors of a proposition can produce the same value at the same index. This stage proves [Theorem 5.2](../docs/Lean-interpretation.tex#L1790) in both situations, including rules with infinitely many premises.

## Main theorem

[`LH_DEPENDENT_RECURSION`](rules/answers.ml) has the following statement.

```ocaml
`!s:(I,P,V,W)lh_system m:I#V->A->bool h.
    lh_methods s m h /\ lh_compatible s m h
    ==> ?!f. f IN cartesian_product (lh_generated s) m /\
             (!w. lh_applicable s w ==> f (lh_out s w) = h w (f o lh_input_at s w))`
```

Here `q = (i,v)` is a conclusion. Its index has type `I`, its value type `V` and its possible answers form the set `m q` of elements of an independent type `A`. The theorem uses stock HOL Light. There is no size hypothesis or bound on branching.

[`lh_rules ws c j d`](rules/generation.ml) describes the rule system `s`. Choose the following four arguments.

| Argument | Meaning |
|---|---|
| `ws : W->bool` | The allowed rules, including any static side conditions. |
| `c : W->I#V` | The conclusion of each rule. |
| `j : W->P->bool` | Its set of active premise positions. |
| `d : W->P->I#V` | The conclusion required at each position. Positions may repeat a conclusion. |

The generated set is the least set closed under these rules. A rule is applicable if it is allowed and all its active premises belong to that set. For instance, an allowed rule whose sole premise is its own conclusion cannot by itself generate that conclusion.

**Method conditions.** `lh_methods` requires that a method send legal answers to a legal result and that its value depend only on answers at active positions. `lh_compatible` compares any two applicable rules with the same indexed conclusion. For every pair of positions, one from each rule, equal indexed premises must have equal supplied answers. Whenever this holds, the methods must agree. This compares all matching pairs and permits different position sets.

**Using the result.** Work with `lh_answer s m h` directly. `LH_ANSWER_IN` gives its type on generated inputs. `LH_ANSWER_ROW` gives its value at **each** applicable rule. `LH_SOLVES_UNIQUE` shows that any two solutions agree on generated inputs. The theorem above uses HOL Light’s `cartesian_product`, which fixes a common default outside the domain. `LH_RESTRICT_SOLUTION` justifies this final restriction.

## Proof route

1. [Generation](rules/generation.ml) uses the [stage 1 intersection construction](rules/least.ml). `LH_GENERATED_CASES` recovers a last rule. `LH_GENERATED_INDUCT` supplies both applicability and the induction hypothesis at all premises. `LH_GENERATED_LEAST` transfers generation to another closed predicate.
2. [Answers](rules/answers.ml) form a second least relation, on pairs `(q,y)`. For each applicable rule, supply legal answers already in that relation at every premise and insert the method result. `LH_ANSWER_TYPED` checks membership of both coordinates.
3. `LH_ANSWER_EXISTS` inducts on generation. HOL Light’s `SKOLEM_THM_GEN` selects the premise answers simultaneously, even when there are infinitely many. This step uses method typing alone.
4. `LH_ANSWER_FUNCTIONAL` inducts on the first answer derivation. It leaves the second answer and derivation arbitrary. Inverting the latter lets the induction hypothesis compare every pair of equal premises. Compatibility gives equality of the two results.
5. Choice supplies the representative. Inserting its premise answers into the graph and applying functionality proves the equation for any applicable row. Induction on generation proves uniqueness by method extensionality. The section proof uses `RESTRICTION`, `IN_CARTESIAN_PRODUCT` and `EXTENSIONAL_EQ` from `sets.ml`.

### Simultaneous fixed points

[Coordinates](rules/coordinates.ml) treats two groups of predicates on possibly different types. A group may itself be indexed by a tag. `lh_least_pair f g x y` says that both equations hold and the pair is below every pair closed under `f,g`.

Under joint monotonicity, set `Q(x) = μy. g x y`. `LH_INNER_PARAMETER` gives monotonicity of `Q`, and `LH_BEKIC_EQ` characterizes the simultaneous least pair by

```text
x = μu. f u (Q u)
y = Q x
```

The proof bounds the constructed pair against every closed pair. `LH_FREEZE_RIGHT` and `LH_FREEZE_LEFT` let either group be fixed at its simultaneous value while solving the other. These are the [freezing](../docs/Lean-interpretation.tex#L2342) and [Bekić](../docs/Lean-interpretation.tex#L2793) results used in restoration.

## Checked examples

| [Example](rules/examples.ml) | What HOL Light proves |
|---|---|
| Zero and successor | Rule `SUC n` generates `(0,n)` with answer set `{n}`. Zero has no premises. Each successor asks about its predecessor. `LH_OMEGA_EQUATIONS` derives both equations from the general row theorem. |
| Countably many inputs | Rule 0 concludes `(1,0)`. It asks for `(0,p)` at every natural `p`. The root method returns 7 if every answer equals its position and 0 otherwise. `LH_OMEGA_ROOT` proves applicability and infinitude. `LH_OMEGA_COMPUTATION` gives every natural answer and the root result 7. The value 0 has two different answers at two different indices. |
| Repeated premises and erasure | Two Boolean rule names conclude `(0,lh_star k)`. The first has no premises. The second asks for that very conclusion at both Boolean positions. Under `oc_sizes k`, `LH_ERASED_EQUATIONS` gives the proof value, the equations for both rules and equality of the repeated answers. |
| Incompatible methods | Keep the same rules and return the Boolean rule name. `LH_CONFLICT` proves typing and extensionality, failure of compatibility and nonexistence of a simultaneous solution. |

For later use, `LH_INJECTIVE_COMPATIBLE` covers rules uniquely determined by their conclusions. `LH_PROOF_COMPATIBLE` uses [`LH_PROOF_UNIQUE`](semantics/binders.ml) for proposition-valued motives. Stage 9 must construct actual source methods and justify the appropriate compatibility argument, including the separate case of data-valued elimination from an empty or singleton proposition. The proof of small fibers begins in stage 8.

## Replay and resume

Starting from `c8ac0dd`, this stage also corrects the structure rule described in the [readiness review](../docs/stages-1-6-review.md). Run `bash scripts/replay.sh` in Ubuntu WSL. The [driver](replay.ml) and [audit](checks/stage7.ml) check 72 distinct closed theorem values, comprising 47 lemmas, 23 definitions and the induction and recursion theorems of one datatype. The audit compares all 47 lemmas and both method conditions with explicit HOL terms.

Both the batch and fresh interactive replays passed stages 0–7. The batch verified the handoff checksums and matched all 13 original conclusions. Its local transcript is `.local/hol-replay.UKa9t9vv.log`. Reconnection and repetition of both changed audits passed. The global axioms remain `ETA_AX`, `SELECT_AX` and `INFINITY_AX`.

Inspect `tmux capture-pane -pt '=lean-hol-stage7:' -S -48` or attach with `tmux attach -t '=lean-hol-stage7'`. At the HOL prompt try

```ocaml
lh_load "checks/stage7.ml";;
lh_check_stock ();;
LH_DEPENDENT_RECURSION;;
LH_ANSWER_ROW;;
LH_BEKIC_EQ;;
LH_OMEGA_COMPUTATION;;
LH_ERASED_EQUATIONS;;
LH_CONFLICT;;
```

For a clean process follow the [launcher instructions](../README.md#resume-or-restart-in-wsl) and [load the driver](README.md) once.
