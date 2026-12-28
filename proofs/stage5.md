# Stage 5 — source judgments and admission

The [source calculus](../Lean-HOL-Light/details/lean-source-calculus.md) supplies the rules. [Stage 4](stage4.md) supplies their expressions, telescopes, substitutions and level algebra. This stage defines which derivations and declaration histories those rules permit. It also proves structural facts about derivations and the map to numerical syntax. It starts from commit `802f306`.

## Reading a judgment

Start with [history.ml](source/history.ml). The public assertion is

```text
lh_source catalog ds e m r cap (lh_eq g x y t)
```

Read this as follows. The finite history `ds` gives the public environment `e`. With `m` universe parameters in scope, assignment `r` and ceiling `cap`, the terms `x` and `y` are equal at type `t` in context `g`. A variable counts binders backwards from zero. Contexts and argument lists run from oldest to newest. The parameter `catalog` identifies permitted transparent arithmetic bodies. The body still needs a typing derivation. [Stage 13](stage13.md#transparent-arithmetic) supplies `lh_catalog` for the reference bodies and alternative predecessor proofs of agreement with the operations.

[head.ml](source/head.ml) defines `lh_derives e m r cap` for the current environment. Block checks use this same relation in their temporary environments. Its four possible conclusions are context validity, typed equality, field traversal and one directed step. A typing is an equality with identical endpoints. The field judgment carries the subject family level for the projection restriction.

A rule reads a finite list of earlier judgments. For example, an application needs two formation judgments, a function comparison and an argument comparison. The predicate `p` inside the rule means membership in this list. `lh_infer` requires every member to have been derived. This gives a monotone operator even for rules with variable numbers of arguments. [Stage 1 leastness](rules/least.ml) gives the least closed predicate. `LH_DERIVES_CASES` retrieves a supporting list. `LH_DERIVES_INDUCT` lets the next proof use both derivability and an induction hypothesis on each listed premise. The finite list is important when traversing an entire telescope.

## Rule comparison

The references below follow source §§1–5. Names beginning with `lh_` are HOL constants. Uppercase names refer to checked theorems. This comparison records the encoding decisions. The later soundness theorem still has to interpret these rules.

### §§1–2 and §4 — typing and equality

See [judgments.ml](source/judgments.ml) and [head.ml](source/head.ml).

| Source rule | Where to find the premises |
|---|---|
| Assignment and scope | `lh_rule` checks local and universe scope of the two endpoints and classifier. `lh_arguments` checks arity, parameter scope and the bound for every supplied level. `lh_lequiv` and `lh_lle` quantify over all assignments. |
| Context | `lh_context_rule` starts empty. Appending an assumption needs a type witness in the preceding context. A definition also needs its value there. All term, field and step conclusions require a context premise. |
| Variable, local δ | `lh_local` retrieves a weakened entry, including the defining value. `lh_core` types either kind of variable. `lh_unfold` uses the definition case. |
| Sort | `lh_sort_guard` compares written levels universally and checks a strict bound. The classifier is the successor of the left level. `lh_type_eq` checks a non-strict bound on a classifier, so the highest classifier need not itself type check. |
| Constant, global δ | `lh_decl` requires a signature and the corresponding checked numerical key. `lh_core` checks both lists, their pointwise universal equality and the left instance of the type. `lh_unfold` requires the matching delta entry. |
| Product | `lh_core` compares domains at a bounded sort and codomains at a bounded sort under the left domain. The result uses `lh_imax_expr`. |
| Lambda | Domain comparison, body type formation and comparison of the bodies use the same left extension. The conclusion carries the left product. |
| Application, partial prefixes | `lh_pi_prem` forms both domain and codomain. `lh_core` compares functions and arguments, opening the result at the left argument. `lh_spine` repeats these checks at successive residual products. The empty list still checks its subject. |
| Let and ζ | `lh_let_prem` checks type and value before entering the local definition. The body sees the equation. `lh_core` and `lh_unfold` substitute the value into the result type, and ζ also substitutes it into the body. |
| Conversion, symmetry, transitivity | `lh_core` requires equality of types at a sort for conversion. Transitivity keeps a single context and classifier. `LH_EQ_TRANS` and `LH_EQ_SYM` imply both endpoint typings in `LH_ENDPOINTS`. No rule reflects an identity proof. |
| β, function η, proof irrelevance | β uses both formation premises, a typed argument and the body under the binder. η weakens the function across a fresh binder. Proof comparison requires the shared type at `Sort 0` and both proofs there. |
| Projection traversal | `lh_single` finds the actual family and unique constructor. `lh_traverse` splits at the declared parameter count, checks saturation and starts with the partially applied constructor type. Advance by a legal typed projection or drop an unused binder with `PRE`. |
| Projection typing, comparison and reduction | `lh_legal` requires formation and, at numerical family level zero, a typed field classifier whose value is also zero. The universe expression stays in the judgment. See the [coverage audit](../docs/source-audit.md). It applies at dependent steps and selection. `lh_project` compares equal subjects with alignment of induced types. `lh_proj_beta` checks the exposed constructor, field bound and both endpoints. |
| Structure η | `lh_nonrec` records components whose fields have no recursive targets. `lh_rebuild` requires that flag, no indices, one constructor, the ordered legal projections and typed reconstruction. The empty list is allowed. |

### §3 — checking one transaction

[history.ml](source/history.ml) folds transactions from the empty list. `LH_HISTORY_APPEND` splits the fold at any point. `LH_HISTORY_PREFIX` proves preservation of the predecessor. Each extension validates the same written items at the current assignment and at the finite list of further formal assignments needed by this claim. `lh_grants` records the resulting name and numerical arguments. Headers and temporary peers receive keys only for their checks. A missing key fails lookup even when a signature has the right arity.

| Source check | Encoding |
|---|---|
| Ordinary declarations | `lh_ordinary_ok` checks freshness and closed type formation. `lh_body_ok` distinguishes a postulate, an open definition, an opaque definition and a theorem. The last requires a proposition. `lh_public_body` publishes only a transparent body. |
| Headers | [blocks.ml](source/blocks.ml) takes parameters and result level from the first family of a nonempty list. `lh_header_ok` checks each header over the predecessor. `lh_align` compares each domain in the context of the earlier left binders. The indices belong to the individual family. |
| Constructors | `lh_check_families` adds signatures for the headers alone. `lh_ctor_ok` compares the parameter prefix, checks fields in order, checks the saturated owner at unchanged parameter variables, excludes block occurrences from result indices and checks the tail at the common level. `lh_field_size` exempts parameters and uses the universal zero or level-order test. |
| Original and expanded passes | `lh_install` runs the same family checks first on the written families and then on the expanded list. The second temporary environment starts again from the predecessor. Only restored public declarations and whole peer groups reach the next transaction. |
| Discovery and scope | [expansion.ml](source/expansion.ml) traverses the written field telescopes before head computation. `lh_walk` accumulates a spine and visits the operator before arguments, left to right. It increases depth in the body of each binder. `lh_visit` tests the full earlier parameter prefix for a new family. `lh_good_hit` weakens the dropped prefix back and requires exact recovery. |
| Sharing and finite closure | Each ordered hit retains its member, depth and written arguments. The key uses the entire earlier family list, written levels and fixed arguments in the common context. `lh_firsts` preserves first occurrence. `lh_discovery` scans originals followed by specialized bundles, and requires each key to occur already in the scan using only earlier keys. This excludes unrelated cycles. |
| Specialization and restoration | `lh_bundle` maps every sibling, including empty ones. `lh_special_ctor` opens parameters under preceding fields and lifts over all fields for result indices. `lh_expand_fam` and `lh_expand_ctor` compare the rewritten syntax with the private records. Parallel `lh_component` records retain the original owner, levels, fixed arguments and specialized public syntax. The list position selects the private component. |
| K.52 | `lh_copy_guards` requires `lh_k52` for every sibling over the predecessor plus original headers. The binder context is exactly the common parameters. Each fixed argument and application is checked. The resulting type is the remaining index product ending in the specialized sort. No index inhabitant is required. |
| N2, N3, Q1 | `lh_n2` forms the specialized indices over the predecessor with the parameters. `lh_n3` tests universal level equality. `lh_q1` tests its value at this assignment. `LH_Q1_FROM_N3` proves the implication. |
| Strict positivity | [positivity.ml](source/positivity.ml) uses `lh_expose` with a finite list of product inputs. Each descent begins with a typed head path and extends the context. A free suffix ends with `lh_plain`. Otherwise a product requires a block-free domain, or `lh_endpoint` checks the selected saturated family, formal levels, unchanged parameters and block-free typed indices. Only a marked endpoint creates a hypothesis. `LH_ENDPOINT_OCCURS` excludes a free endpoint and `LH_EXPOSE_MARK` identifies the recorded input list. |
| U4 | `lh_pos_fields` runs with the full and compact contexts. `lh_compact_domain` and `lh_compact_args` type a representative over the predecessor and compare its renaming in the full context. Arguments open each classifier at its own preceding list. Ordinary fields and recursive inputs extend both contexts. Recursive fields extend only the full context. Positive family levels bound domain sizes. The final constructor indices undergo the same check. |
| Elimination | `lh_elim` checks the strict motive bound. Arbitrary levels require universal positivity or the single-family empty or singleton case. In the latter case each field must be a proof at every assignment or its variable must occur as a whole result index. `lh_proof_field` requires the current checked judgment and separately tests the template for all assignments with assignment-dependent ceilings. The template marker used in that second test is never published. |

### §§3–4 — generated signatures and computation

[recursors.ml](source/recursors.ml) uses positions in the ordered component list and the flattened list of component and constructor pairs. An empty component contributes a motive and a peer and contributes no row.

1. `lh_major_tel` constructs the specialized indices and major. `lh_motive` places that telescope after the preceding motives. `lh_method` introduces every field before the hypotheses, in field order. `lh_insert_prefix` shifts the parameters across the shared arguments and adjusts references to earlier fields. `lh_child_body` also lifts this map through the recursive inputs.
2. `lh_peer_tel` and `lh_peer_result` form each complete signature. [Block installation](source/blocks.ml) checks `lh_stored_sig` over the restored constructors, including both contexts, corresponding binder domains and the entire type. `lh_pack_ok` requires exactly one fresh peer per component. `lh_row_check` sees generated peer signatures with no peer computation rules.
3. `lh_row_match` fixes the owner position, constructor name, method slot, ordered fields and recursive calls. `lh_answer_match` allows different lambda annotations, compares them under preceding inputs and excludes extra peer references. Bound names are already removed. `LH_ROW_COMPARISON` proves that the method slot agrees and that the stored and generated bodies have a typed equality at `lh_method_result`. Only the generated expression is published.
4. At use, `lh_iota` keeps the recursor arguments `ra` and constructor arguments `ca` separate. It checks both spines, aligns the earlier fixed arguments, compares indices at successive types and checks the major and constructor at the carrier. The result type uses the selected motive, actual indices and major. Opening the row supplies only the parameters, shared arguments and actual fields.
5. `lh_major_mode` permits an exposed constructor, the K-like case or structure contraction. K requires a single universally propositional component and one fieldless constructor at the same indices. Structure contraction requires positive height, the legal reconstruction above and only ordinary fields in the selected expanded row. The last check was added during the stage 7 review. A specialization can introduce a recursive field even when the earlier declaration was nonrecursive. Both use the same checked row.

For example `LH_SUCCESSOR_ROW` calculates the body for a natural-number successor. In context `M, zeroMethod, succMethod, x` the result is `succMethod x (peer M zeroMethod succMethod x)`. This tests the variable positions and argument order of the generator. It does not assume a semantic natural-number interpretation.

### Directed computation and §5

[Head computation](source/head.ml) requires the typed equality at each step and a separate derivation of a permitted direction. `lh_principal` collects β, ζ, both δ rules, projection, the three recursor modes, quotient contractions, literal exposure and designated numerical equations. `lh_frame` allows only operator position, a projection subject, a saturated recursor or quotient major, or either arithmetic operand under a finite successor spine. `lh_directed` also allows conversion of the classifier. Equality alone supplies no frame or direction.

`lh_path` combines a starting typing with HOL Light's `RTC` from `Library/rstc.ml`. `LH_PATH_ZERO` characterizes the zero-step case. `LH_WH_EQ` and `LH_PATH_EQ` derive equality using the step witness and transitivity. The choice of zero steps says nothing about whether the final expression is ordinary or recursive.

| Scheme | Checked syntax |
|---|---|
| Data roles | [schemes.ml](source/schemes.ml) matches already installed Nat, Bool, List and identity blocks with their parameters and constructors in order. Roles must be fresh. The schemes use explicit type arguments, with `List.{u}` taking an element type in `Sort (succ u)`. |
| Quotients | `lh_quot_scheme` gives the four signatures, including respectfulness using the designated identity family. [primitives.ml](source/primitives.ml) checks the exposed constructor and each complete lift or induction prefix. Both endpoints of the equation are typed. A soundness axiom, if declared, uses the ordinary axiom transaction. |
| Literals | `lh_literal` types and exposes numerals and strings in the designated vocabulary. `lh_decode_bytes` uses the graph of canonical UTF-8 encoding of scalar values. `lh_chars` builds the ordered list with `Char.ofNat`. The exposure direction never packs a constructor into a literal. |
| Arithmetic | `lh_digits` recognizes numerical patterns with explicit successor prefixes. `lh_arith` uses HOL naturals, truncated subtraction, powers, division, remainder, gcd and the stock `bitset` and `binarysum` from `Library/binary.ml`. `lh_open_eq` lists the open laws separately. Stage 13 added the Nat premise for the variable inside an explicit successor pattern, as required by source §5. `lh_numeric` checks designated operations, dependencies, operands and the result type. |

## Ground presentation

[presentation.ml](source/presentation.ml) pairs written syntax with numerical copies. `lh_presentation` keeps the history, environment, table of resolved checked keys, written judgment and numerical judgment. `lh_num_view` evaluates an earlier owner at the recorded arguments, preserving the selected component and child positions. `LH_RESOLVE_INSTANCE` relates lookup to actual level substitution. `LH_PRESENT_SUB`, `LH_PRESENT_TSUB`, `LH_PRESENT_INST` and `LH_PRESENT_OPEN` cover simultaneous substitution, telescope lifting, level instantiation, opening and closure.

The stage defines a mathematical relation in HOL. It provides no executable decision procedure for universal template tests. Stage 6 begins the interpretation in an arbitrary realization. Stage 14 must prove preservation of the complete source rules by extraction.

## Boundary tests

The [examples](source/examples.ml) prove the following statements. A failed premise excludes the proposed witness. A different derivation would require its own analysis.

| Test | What is proved |
|---|---|
| Ceiling zero, top classifier | The empty history and context work at zero, and the sort guard fails there. At ceiling one the public judgment types `Sort 0` at `Sort 1`, and the sort guard fails on `Sort 1`. |
| Checked instances | An actual one-postulate history produces a signature and a checked empty argument list. Removing a required numerical key blocks lookup in the public vocabulary. |
| U4 after product descent | `LH_PLAIN_EXPOSURE` permits an arbitrary change of compact judgments and context in the plain descent. `LH_PLAIN_WHOLE` still requires the comparison on the entire ordinary field. `LH_CHILD_NEEDS_INPUT` extracts the compact comparison on the first genuine recursive input. [The review](../docs/source-review.md) gives the size example and explains the role of the full context. |
| Empty versus impossible indices | The empty telescope accepts the empty tuple. If no compact representative inhabits the sole domain, every tuple fails the compact argument test. This is a conditional theorem about any uninhabited domain. |
| Discovery and siblings | Repeated keys share the first position. A constructor-local variable cannot be recovered by weakening from the parameter context. A one-member view fails the sibling check for a two-member group. |
| Negative occurrences | The domain test rejects both a family and a function containing that family as the domain of the proposed positive product. |
| Row selection | A different method number fails the exact row check for every candidate body. The successor calculation checks a positive recursive example. |
| Scalars | The tests check both sides of the surrogate interval, the last valid scalar, its successor and the three bytes encoding U+20AC. |

## Replay and audit

Run `bash scripts/replay.sh` from the repository root in Ubuntu WSL. The [driver](replay.ml) loads the modules in dependency order. The [stage audit](checks/stage5.ml) checks 271 distinct theorem values for empty hypotheses and no free term variables. These comprise 46 proved lemmas, 199 definition theorems, the induction and recursion results for 12 datatypes and two constructor results for judgments. It checks 34 statements against explicit HOL terms after all files are loaded.

The original independent batch and interactive replays passed stages 0–5. The original batch run verified the handoff checksums and matched all 13 original conclusions. Its local transcript is `.local/hol-replay.UUhhwWOW.log`. Reconnecting and repeating the audit and `lh_check_stock ()` also passed. The retained session uses only `ETA_AX`, `SELECT_AX` and `INFINITY_AX`. The [stage 7 replay](stage7.md#replay-and-resume) covers the new guard and `LH_NO_RECURSIVE_CONTRACTION`.

## Resume

The original session predates the expanded-row check. Use the [stage 7 session](stage7.md#replay-and-resume) for the current definitions.

Inspect `tmux capture-pane -pt '=lean-hol-stage5:' -S -48` or attach with `tmux attach -t '=lean-hol-stage5'`. At the idle HOL Light prompt try

```ocaml
project_root;;
lh_load "checks/stage5.ml";;
lh_check_stock ();;
LH_DERIVES_INDUCT;;
LH_PATH_EQ;;
LH_ENDPOINT_OCCURS;;
LH_ROW_COMPARISON;;
LH_SUCCESSOR_ROW;;
LH_RESOLVE_INSTANCE;;
```

For a fresh process follow the [launcher instructions](../README.md#resume-or-restart-in-wsl) and [load the driver](README.md) once.
