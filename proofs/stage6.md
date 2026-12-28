# Stage 6 — relative soundness

This stage starts at commit `2c988eb`. It proves the [relative soundness argument in §4](../docs/Lean-interpretation.tex#L1464) for the [stage 5 judgments](stage5.md). Its main result applies to every choice of a size sequence and an interpretation satisfying the stated obligations.

## What the theorem says

Suppose the source has checked `x ≡ y : A` in context `Γ`. Choose a table of meanings for the global names and operations. Assume it satisfies the signature. For every assignment that fits `Γ`, evaluating `x` and `y` gives the same value, and this value belongs to the carrier decoded from the value of `A`.

[relative.ml](semantics/relative.ml) gives three ways to use the result.

| Theorem | Inputs and result |
|---|---|
| `LH_RELATIVE` | Given `oc_sizes k`, `lh_realization k w e m r cap` and a raw derivation of typed equality, obtain `lh_holds`. This form also works in a temporary environment. |
| `LH_SIGNATURE_SOUND` | Supply a list of signature entries covering the enabled source instances, a proof that the table satisfies this list and a fitting assignment. Obtain the equality and membership together in `lh_sat`. |
| `LH_SOURCE_SOUND` | Start from the public judgment including its admitted history. The result explicitly states the value equality and carrier membership. |

In the public theorem the conclusion is

```text
lh_eval k w r d x = lh_eval k w r d y /\
lh_eval k w r d x IN lh_el k (lh_eval k w r d a)
```

Here `k` is the size sequence, `w` the interpretation table, `r` the universe assignment, and `d` the sequence of local values. Lowercase `a` is the written classifier. The environment, parameter count and ceiling govern the derivation. Evaluation never inspects the proof of that derivation.

**The open obligation is existence of realizations for the general history.** A source axiom needs a supplied inhabitant, and a block needs proofs of its schemes. This stage constructs one example and proves how to extend a realization. The construction of arbitrary inductive families, recursors, nested copies and primitive schemes belongs to later stages. The size hypothesis remains a premise in stock HOL Light.

## Following the proof

### 1. Interpret expressions and substitutions

[eval.ml](semantics/eval.ml) uses a single HOL function of type `lh_symbol -> A list -> A`. Disjoint constructors separate a constant at its numerical universe tuple, a projection, a numeral, a string and a general operation. Constant and literal entries receive an empty list. A projection receives just its subject. Ordinary applications use `lh_app`, so evaluation works for partial applications too.

The local assignment is a total function `num -> A`. Index zero names the newest binder. `LH_EVAL_FREE` shows that values outside the free indices are immaterial. The binder cases use the [stage 3 congruences](model/binders.ml) on the decoded domain. `LH_EVAL_LIFT` says that evaluating a lifted substitution in an extended assignment keeps the new value and substitutes the older entries. This gives

```text
LH_EVAL_SUB
  lh_eval k w r d (lh_sub s t) =
  lh_eval k w r (lh_eval k w r d o s) t
```

`LH_EVAL_PLUG` specializes this identity to one binder. `LH_EVAL_INST` changes the level assignment when instantiating a declaration. `LH_EVAL_GROUND` shows that evaluation of a numerical copy is independent of the second universe assignment.

### 2. Decide what an assignment must satisfy

[fitting.ml](semantics/fitting.ml) uses the weakened entries returned by `lh_local`. `LH_FITS_SNOC` proves the equivalent, successive reading. To extend an assignment, first check the old context. Check the new value against the domain evaluated in that old assignment. For a definition, require the actual value of its body as well.

[instances.ml](semantics/instances.ml) spells out the source judgments for a legal substitution. At a definition they include an equality with the substituted defining expression. `LH_FITS_SUB` proves the semantic substitution step independently of relative soundness. After the rule induction, `LH_LEGAL_SUB_FITS` derives its hypotheses from the source checks. The resulting `LH_CHECKED_LAW_USE` and `LH_CHECKED_OPERATION_USE` apply the law or operation at the evaluated tuple.

### 3. Specify the realization

[signature.ml](semantics/signature.ml) defines five entry forms. The list of entries is ordinary HOL syntax. Its formation and coverage are separate from the claim that a table meets its obligations.

| Entry | Required property of the table |
|---|---|
| `lh_value_req c ns a` | The constant at the checked numerical tuple `ns` belongs to the decoded declared type. The declaration evaluates its own formal parameters using `lh_from_list ns`. |
| `lh_delta_req c ns a b` | The same entry agrees with the evaluated transparent body at that type. |
| `lh_op_req z g is a` | At every tuple fitting the entire checking context `g`, the operation on the selected indices `is` returns a value of type `a`. Indices are in operand order and must lie in range. A complete telescope uses every operand. |
| `lh_law_req g x y a` | The two expressions agree at their common classifier for every fitting tuple. |
| `lh_use_req s e m cap` | The use-specific implications hold uniformly for every table agreeing on the published symbols `s`. This allows later operands to mention newly introduced names. |

`lh_covers` requires a use entry and the value and unfolding entries for each enabled key. `LH_SIGNATURE_REALIZATION` passes from a covering list to the environment interface. At a constant comparison, universal equality of the supplied lists yields the same table key. `LH_DECL_SOUND` and `LH_DELTA_SOUND` use level substitution to identify the evaluated type and body at that key.

[schemes.ml](semantics/schemes.ml) isolates the assumptions on projections, block laws and primitives. A scheme takes the corresponding stage 5 pattern with a premise predicate `p`. Each equality premise must already hold for every fitting assignment in its own context. A field premise must satisfy a traversal invariant supplied by the block realization. The invariant must hold initially, propagate on each legal advance or skip, and imply membership at selection. `LH_SELECT_SOUND` derives projection congruence because the table receives equal subject values. The block schemes retain the generated row, the two argument lists and the index and major checks. There is no hypothesis granting soundness of an arbitrary source derivation.

### 4. Induct on the actual source rules

[binders.ml](semantics/binders.ml) converts the domain and codomain premises into `lh_typed` and the body premises into `lh_section`. The latter statements quantify over all values in the common decoded domain. The proof uses the existing `LH_PI_FORM`, `LH_LAM_IN`, `LH_APP_IN`, `LH_BETA` and `LH_ETA` results. Weakening keeps the function fixed while entering an η binder. A let uses the assignment extended by the value of its defining expression. The singleton carrier of a true proposition gives proof irrelevance.

[relative.ml](semantics/relative.ml) combines the fixed rules, unfolding and use-specific obligations. In transitivity the middle expression has the same value in both comparisons. `LH_RULE_SOUND` validates a rule from its semantic premises. `LH_DERIVATION_SOUND` applies `LH_DERIVES_INDUCT` to the finite premise lists of stage 5. A context judgment alone carries no promise of inhabitation. A directed step carries its equality, and `LH_PATH_SOUND` uses the stage 5 path theorem. `LH_SORT_SEPARATION` requires a fitting assignment and then gives equality of the two numerical levels at that assignment.

## Extending a prefix

[agreement.ml](semantics/agreement.ml) tracks the global symbols read by an expression. `LH_EVAL_AGREE` gives the same value under two tables agreeing on those symbols. `LH_FITS_AGREE` and `LH_HOLDS_AGREE` transport the fitting and law conditions for arbitrary tuples, including tuples supplied by later declarations.

`LH_EXTENSION` states that if the old list is realized, its entries are supported on the old symbols and the new table agrees there, then realizing the concatenation is equivalent to satisfying the new entries. The proof uses HOL Light's list and set results, including `ALL_APPEND` and `ALL_MEM`. The scheme case uses transitivity of table agreement.

[ordinary.ml](semantics/ordinary.ml) applies this result at a fresh numerical key. `LH_INSTALL_VALUE` requires an explicit inhabitant for an axiom. `LH_BODY_VALUE` gets an inhabitant for a checked closed definition by relative soundness in the predecessor. `LH_INSTALL_BODY` assigns this value and optionally publishes its equation. `LH_OPAQUE_NO_DELTA` proves that the actual opaque transaction leaves membership of every unfolding entry unchanged, including when additional assignments have been checked.

## Worked checks at ceiling one

The [binder examples](semantics/examples.ml) build explicit finite supports for the [source rules](source/head.ml).

* `LH_IDENTITY_PROP` and `LH_IDENTITY_ONE` check `λ P:Prop, λ p:P, p` at `Π P:Prop, P → P`. The formation proof uses a sort comparison to convert the written `imax` classifier to zero. `LH_IDENTITY_VALUE` applies relative soundness in the empty environment.
* In `P : Prop, h : P`, introduce `X : Prop := P`. `LH_ALIAS_EQ` unfolds the local definition and `LH_H_AT_ALIAS` uses the reverse equality to type `h` at `X`. `LH_ALIAS_LET` discharges the definition. `LH_LET_VALUE` returns the assigned proof of `P`.
* `LH_FITS_EMPTY` accepts every assignment at the empty context. Only the in-scope prefix is used.

The [worked history](semantics/history.ml) uses four fresh names.

| Name | Declaration | Interpretation in the example |
|---|---|---|
| 0 | Axiom `P : Prop` | The false proposition code |
| 1 | Transparent `Q : Prop := P` | The same code with a public equation |
| 2 | Opaque `R : Prop := Q` | The same code with a sealed body |
| 3 | Theorem `idProof : Π P:Prop, P → P` | The proof point, with a sealed proof |

`LH_DEMO_ADMITTED` checks the transactions. `LH_DEMO_REALIZATION` proves all realization obligations for the displayed table. `LH_DEMO_APPLICATION` applies `LH_SOURCE_SOUND` to the transparent equation. `LH_DEMO_PUBLISHED` identifies the only delta entry and `LH_DEMO_SEALED` rules out unfolding either sealed name. `LH_DEMO_CONTEXT` checks the context `h : P`. Because the axiom declares a proposition and supplies no proof of it, we can interpret that proposition as false. `LH_DEMO_UNINHABITED` proves that under this realization the context admits no fitting assignment.

### Early observation test

[observations.ml](semantics/observations.ml) isolates the one-field [Tag example](../Lean-HOL-Light/details/evidence/weak-head-20261223/Indexed.lean) from the [observation argument](../docs/Lean-interpretation.tex#L2981). For `Tag.mk P` the proof value is the proof point. Its constructor records store the field value with finite subsets of its occurrence marks. `LH_TAG_UNPACK` recovers every mark using a singleton witness. `LH_MARKED_PROOF` and `LH_BLOCKED_PROOF` give the same ordinary answer for a constructed proof and a proof with empty evidence, with different observations when the field is marked. `LH_FIELD_BLOCKS_K` checks the failed fieldless guard. This prototype assumes the input evidence shown. Proving how general source computations propagate evidence is stage 11.

## Replay

Run `bash scripts/replay.sh` in Ubuntu WSL from the project root. The [driver](replay.ml) reuses the existing HOL Light libraries and the earlier project modules. The [stage audit](checks/stage6.ml) checks 164 distinct theorem bindings for empty hypothesis lists and no free term variables. They comprise 120 proved lemmas, 38 definitions, the induction and recursion results for two datatypes, and the symbol injectivity and distinctness results. It compares 50 statements with explicit HOL terms.

Starting from stage 5 commit `2c988eb`, the stage 6 batch and clean interactive replays both passed stages 0–6. The batch run verified the handoff checksums and matched all 13 original conclusions. The local transcript is `.local/hol-replay.K6fwF6op.log`. The retained session passed the audit again after reconnection. The global axioms remain `ETA_AX`, `SELECT_AX` and `INFINITY_AX`.

## Resume

The original session predates the [structure contraction correction](../docs/stages-1-6-review.md). Use the [stage 7 session](stage7.md#replay-and-resume) for the current definitions.

Inspect `tmux capture-pane -pt '=lean-hol-stage6:' -S -48` or attach with `tmux attach -t '=lean-hol-stage6'`. At the idle HOL Light prompt try

```ocaml
lh_load "checks/stage6.ml";;
lh_check_stock ();;
LH_SOURCE_SOUND;;
LH_SIGNATURE_SOUND;;
LH_EXTENSION;;
LH_DEMO_REALIZATION;;
LH_DEMO_UNINHABITED;;
LH_BLOCKED_PROOF;;
```

For another clean session follow the [launcher instructions](../README.md#resume-or-restart-in-wsl) and [load the driver](README.md) once.
