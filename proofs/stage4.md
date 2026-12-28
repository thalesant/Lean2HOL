# Stage 4 — levels, terms and substitutions

This stage implements the grammar in [§1 of the source calculus](../Lean-HOL-Light/details/lean-source-calculus.md#1-expressions-levels-and-judgments), the [level algebra](../docs/Lean-interpretation.tex#L296), and the syntax needed for the [substitution argument](../docs/Lean-interpretation.tex#L971). It follows commit `663661b`. The syntax theorems require no model or size hypothesis. The numerical operation [`lh_imax`](rules/imax.ml) is shared with stage 3.

## Conventions for readers

A local variable is a de Bruijn index. Zero refers to the nearest binder. A context lists entries from oldest to newest. Thus in `[x : A, y : B x]`, the type of `y` uses index 0 for `x`. Inside the body under both binders, `x` is index 1 and `y` is index 0.

| Object | Order and binding |
|---|---|
| Universe parameters | Numbered in the common scope. Formal parameter 0 selects the first written argument. A local binder leaves this numbering unchanged. |
| Term variables | `lh_var 0` names the most recent entry. A lambda or product binds one variable in its body. The domain stays in the preceding context. |
| Local definitions | `lh_let a v b` binds only in `b`. The type `a` and value `v` see the same preceding entries. `lh_define a v` records both in the context. |
| Term arguments | `lh_apps f [x;y]` represents `(f x) y`. Opening two binders with `[x;y]` replaces index 1 by `x` and index 0 by `y`. |
| Projections | `lh_proj_tm c i t` stores the resolved family number, zero-based field number and subject. Field types and previous projections are derived separately. |
| Names and literals | Global identifiers are resolved natural numbers. A constant also stores the ordered list of written levels. A numeral stores a natural number. A string stores the original byte sequence as a list of numbers. |

The HOL datatypes are `lh_level`, `lh_term` and `lh_entry`. The last has two constructors, `lh_assume` and `lh_define`. A telescope is an `lh_entry list`. Scope checks concern binding. Stage 5 must impose the typing, admission, projection and literal validity rules. For example, the raw string constructor alone imposes no UTF-8 validity condition.

## Following a substitution

For a declaration with formal levels, apply `lh_inst s` first. It replaces each universe parameter by a written level expression. `LH_CONSTANT_INSTANCE` proves that with the right arity and scope the numerical result agrees with evaluation at the caller's actual arguments. The ceiling check in `lh_arguments` concerns supplied universe arguments. Checking all intermediate classifiers remains part of admission.

For local variables use `lh_sub s t`, where `s` maps **indices to terms**. Under a binder, `lh_lift s` fixes the new variable at index 0. For each older variable `i`, it maps `SUC i` to `lh_rename SUC (s i)`. This shift keeps free occurrences in the replacement free. `LH_SUB_USES` gives the exact free indices of the result, and `LH_SUB_COMPOSE` reduces consecutive substitutions to one.

To remove one binder use `lh_plug x b`. To supply a whole prefix use `lh_open_many xs b` or `lh_topen xs es` for the remaining telescope. `LH_TSUB_AT` proves that entry `i` receives the substitution lifted `i` times. `LH_CLOSE_SUB` carries it across an entire telescope, with one lift per entry even for local definitions. `LH_LOCAL_SUB` checks the corresponding weakened entry seen by variable lookup.

### Capture and field order

The [examples](syntax/examples.ml) include two separate checks of the second projection.

* `LH_LET_SECOND` substitutes index 2 from the caller for the variable being opened. In the let type and value the replacement stays at 2. Inside the subject of field 1 it becomes 3. The other argument remains index 0, bound by the let.
* `LH_SECOND_FIELD` starts from the remaining telescope `[b : B a]` and substitutes `t.0` for `a`. The result is `[b : B (t.0)]`. `LH_FIELD_SUB` proves that subsequent substitution updates the subject and dependent type together. If a field is unused, `LH_PLUG_UNUSED` and `LH_SKIP_SCOPE` remove its binder without needing an inhabitant.

These are syntactic calculations. A later field judgment must supply evidence for each projection it actually uses.

## Written identity and finite dependence

`lh_occurrence r path c us` pairs the written position, name and arguments with a numerical instance key. `lh_ground r t` gives a numerical copy. Retain the original syntax when a later rule needs its origin. `LH_MAX_ORIGINS` proves that for distinct `u` and `v` the arguments `max u v` and `max v u` remain distinguishable in the written record even though every assignment produces equal keys. `LH_EQUAL_ONCE` shows that agreement at the all-zero assignment cannot establish universal equality.

`LH_CLAIM_AGREEMENT` supplies one assignment that is zero beyond some finite position and preserves all the given levels, telescope entries and terms together. Include levels used only in side conditions in the level list. `LH_CLAIM_CEILING` proves the corresponding equivalence for predicates of those evaluated data, preserving **for every assignment there exists a bound that works at every larger ceiling**. The more general `LH_FINITE_CLAIM` applies to any predicate once its dependence on a finite set has been established. Later stages must establish this dependence for their own extended records.

## Proof map

| Files | Main interface |
|---|---|
| [Levels](syntax/levels.ml) and [parameters](syntax/parameters.ml) | Evaluation, universal equality and order, instantiation, argument scope, written occurrences and numerical keys |
| [Terms](syntax/terms.ml) and [instances](syntax/instances.ml) | Source grammar, local variable use, free universe parameters, symbolic substitution and numerical copies |
| [Renaming](syntax/renaming.ml), [substitution](syntax/substitution.ml) and [scope](syntax/scope.ml) | Weakening, lifting, composition, interaction with level substitution and exact support |
| [Entries](syntax/entries.ml) and [telescopes](syntax/telescopes.ml) | Lookup, declaration order, local definitions, telescope traversal and iterated binders |
| [Arguments](syntax/arguments.ml) | Left-associated applications, simultaneous opening, suffix substitution and weakened lookup |
| [Dependencies](syntax/dependencies.ml) and [examples](syntax/examples.ml) | Finite agreement, quantifier order and tests of the conventions above |

HOL Light's `define_type` supplies induction and recursion along with constructor injectivity and distinctness. The proofs reuse `list_RECURSION`, `LIST_INDUCT_TAC`, `MAP`, `ALL2`, `ITLIST`, `EL`, `REVERSE`, the finite-set and number-segment results, and `ITER` from `Library/iter.ml` for repeated lifting.

## Replay

Run `bash scripts/replay.sh` in WSL from the repository root. The [audit](checks/stage4.ml) checks 244 distinct theorem bindings for empty hypothesis lists and absence of free term variables. These comprise 186 proved lemmas, 46 definition theorems and 12 datatype results. It compares 46 principal statements with explicit HOL terms and checks the projection payload, an attempted capture and the zero branch of `imax`.

The clean batch replay and a fresh interactive replay passed stages 0–4. Reconnecting to the live session and rerunning the audit also passed. The batch run verified the handoff checksums and matched all 13 original statements. The transcript is `.local/hol-replay.L4hDnSaL.log`.

A second batch run loaded just the stage 0 support, [numerical imax](rules/imax.ml), `Library/iter.ml` and stage 4. It passed the same 244-result audit without loading stages 1–3. Its transcript is `.local/hol-syntax.PQ6FSGKj.log`. HOL Light reported inferred type variables in its stock iteration library. The project syntax files loaded without warnings. The global axioms remained `ETA_AX`, `SELECT_AX` and `INFINITY_AX`.

## Resume

Inspect `tmux capture-pane -pt '=lean-hol-stage4:' -S -48` and attach with `tmux attach -t '=lean-hol-stage4'`. At the idle HOL prompt, run

```ocaml
project_root;;
lh_load "checks/stage4.ml";;
lh_check_stock ();;
LH_SUB_COMPOSE;;
LH_CLOSE_SUB;;
LH_LET_SECOND;;
LH_CLAIM_CEILING;;
```

For a new session, follow the [startup instructions](../README.md#resume-or-restart-in-wsl) with the stage 4 name and [load the driver](README.md) once. Use a fresh replay after changing proof files.
