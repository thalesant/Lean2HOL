# Stage 15 · Uniform interpretation

## Which universe parameters matter?

If two assignments agree below a judgment's arity m, they derive precisely the same judgments in the same environment at the same ceiling. [LH_BELOW_RULE](uniform/assignment_rules.ml) keeps the original finite list of premises. An intermediate classifier gets its scope from its typing, a projection's family level from its traversal, and a substituted level from its actual arguments. This last calculation works even for a formal outside the list because the substitution then supplies zero. Induction on derivations justifies the use of the premises.

[LH_SCOPED_CLAIM](uniform/assignment_layers.ml) chooses one finitely supported representative per scope. It preserves all ceilings, declarations at that arity, temporary headers and generated peers. At the actual valuation of a proof field use the original supported judgment. At other valuations use the separate template judgments. The two cases cannot be exchanged. The caller and each installation have their own assignments.

[The scope audit](checks/stage15_scope.ml) checks 25 lemmas and two definitions in the stock theory. The incremental log `.local/checkpoint-scope.log` starts from `f82194e`. Only new proof files and the exact imported statements are checked at a checkpoint. See the [incremental workflow](stage14.md#incremental-checkpoints).

## Increasing a ceiling

[Pack and transaction lifting](uniform/raise_packs.ml) preserves both submitted and executable judgments. [LH_PROGRAM_CEILING](uniform/raise_history.ml) treats the original schedule, the program of grant vectors, the original records, independent output witnesses and individual ground derivations. Only upper bounds relax. Every assignment, expansion, stored signature, body, argument list and issued item stays fixed. In particular zero is allowed as a starting bound. This is stronger than simply finding an eventual program.

[The ceiling audit](checks/stage15_ceiling.ml) checks 20 lemmas. The incremental log `.local/checkpoint-ceiling.log` starts from `2d99c74`.

## Transparent conversions

[The alias tests](uniform/transparent.ml) exercise unfolding a supplied body, typing a local through it, and checking the same dependent field in both contexts. [The audit](checks/stage15_transparent.ml) checks six new theorems and two definitions. The log `.local/checkpoint-transparent.log` starts from `9013152`. See [the scope discussion](../docs/source-coverage.md#transparent-definitions).

## Finite witnesses for a complete validation

[Block checks](uniform/assignment_blocks.ml) and [transactions](uniform/assignment_transactions.ml) have finite support. This includes the template test with its independently quantified assignments. [LH_FINITE_WITNESSES](uniform/finite_validations.ml) chooses a finite representative for each recorded check separately. It preserves the written transactions, the complete record sequence including grants, and validity at every original ceiling. There is no global cutoff across the family of validations.

[The valuations audit](checks/stage15_valuations.ml) checks 28 lemmas and three definitions. The log `.local/checkpoint-valuations.log` starts from `c18df35`.

## Changing a transparent binder

[General syntactic transport](uniform/context_change.ml) maps the finite supports of the four kinds of judgments. [The single-binder proof](uniform/alias_context.ml) specializes the criterion to changing any one transparent type alias in either direction. See [the precise scope](../docs/source-coverage.md#transparent-definitions). These lemmas are supplementary. Admission and soundness do not assume a transport theorem.

[The conversion audit](checks/stage15_conversion.ml) checks 18 lemmas and three definitions. The log `.local/checkpoint-conversion.log` starts from `e700421`. The incremental preflight caught a scratch name colliding with the earlier `LH_REBASE_ARGS`. That one binding was restored and checked, and the new lemma is named `LH_REBASE_ARG_EQ`.

## Uniform soundness in stock HOL Light

[The claim](uniform/claims.ml) fixes the written transactions, local context, terms, classifier and universe arity. Its validation list supplies the independent checks and grants. Given eventual derivations at all finite-support assignments, choose a finite representative of the caller, take the list at its threshold, reduce all its validation assignments to finite support and lift that same list to larger ceilings. The converse is immediate. The representative preserves the entire derivation predicate at the same environment. Reducing the list preserves that environment, the public table and every postulate test.

[LH_UNIFORM_SOUND](uniform/soundness.ml) has one outer premise, `oc_sizes k`. It gives three conclusions.

1. At every admitted history and every raw table passing the prefix tests, one computed table interprets the entire history, agrees with all earlier interpretations and validates typed equations at every caller and bound. The interpretation includes separation, sort discrimination, and equality and disjointness of quotient codes for distinct relations as specified by `LH_INTERPRETATION`.
2. A polymorphic claim has, for each caller, a fixed finite-support validation list and threshold working above it. Each raw table satisfying its postulate tests gives the claim's equality and membership for every fitting assignment. A single bound for all callers is unnecessary.
3. The standard postulates have their usual witnesses. Only other postulates need independent tests.

[The uniform audit](checks/stage15_uniform.ml) checks six lemmas and one definition. The log `.local/checkpoint-uniform.log` starts from `299763e`. All generic checkpoints retain exactly the three stock axioms.

## Application to a fixed carrier

The [application](application/size_audit.ml) introduces a fresh nullary type `lean_carrier` and exactly one closed axiom.

```text
∃k : num → lean_carrier → bool. oc_sizes k
```

HOL choice supplies the sequence. Instantiating [LH_UNIFORM_SOUND](uniform/soundness.ml) at that witness and applying the size theorem gives `LH_FIXED_SOUND`. The checked result has no local hypotheses, free term variables or free type variables. It retains the source judgments and postulate tests. The complete global axiom set is eta, choice, infinity and this size sentence. No source axiom or rule was added.

### Incremental size audit

Use the [live driver](application/live_size.ml) only from the stock WSL process after its generic checkpoint is locked. If the Unix module has not already been loaded, first run `#load "unix.cma";;`. Then load the driver in the stock toplevel.

```ocaml
loadt (Filename.concat (Filename.dirname project_root) "proofs/application/live_size.ml");;
```

The driver checks the stock axioms and absence of the carrier, compares the source inventory with the committed generic lock and forks. The child checks the exact imported uniform statement and loads only the application. The parent waits, checks its own theory again, checks the inputs for changes and reports a separate application log. Use that log in WSL from the project root.

```sh
python3 scripts/check-obligations.py --size-log .local/fixed-c0d41d.log --self-test --ready
```

The first application checkpoint used `.local/fixed-ba8176.log` at generic commit `9ec0cc2`. The command above uses the subsequent Stage 16 log, which includes both final theorems. Substitute the newly reported log on a later run. Add `--write-lock` only for a reviewed change. The checker binds the application log to both the generic source digest and the hashes of both application files. The stock lock cannot be refreshed from the application alone. A fresh release review also requires the independent stock log. [The cumulative application script](../scripts/replay-size.sh) is available for a clean release process.

[Stage 16](stage16.md) completes the compilation and native transport. Its application audit also checks the imported uniform, source and transport statements.
