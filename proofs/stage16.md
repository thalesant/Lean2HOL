# Stage 16 · From a source proof to HOL arithmetic

## Compilation

[The compilation proof](compile/holds.ml) defines `lh_code_holds` on a code. The existing `lh_holds` concerns a typed equation in context. The code predicate tests whether the proof point inhabits the code. At class zero any inhabitant equals that point. A dependent product over propositions holds precisely when every legal input gives a true proposition, including the case with no legal inputs.

`LH_COMPILE_HOLDS` uses both the formation of the proposition and the typing of the proof in the same interpretation. It retains both membership facts along with truth. `LH_COMPILE_CLOSED` uses the empty context. `LH_COMPILE_WRITTEN` supplies the interpretation from source validations and the usual postulate witnesses. These theorems work at the predecessor, before adding a theorem name.

[The truth audit](checks/stage16_truth.ml) checks six lemmas and one definition in the stock session. The incremental log `.local/checkpoint-truth.log` starts at `b326cc2`.

## Natural numbers and induction

[The derivation generator](examples/source_derivations.ml) extends the two-index example's proof construction with universe instantiation, lambdas and dependent spines. [The first two nodes](examples/natural_history.ml) install Nat, zero, successor and its recursor, then designate the three Nat roles. The recursive argument is a child of the same family. Both validations use the same stored telescopes, method types and computation rows. Their grants include the peer at levels zero and one.

[The naturals audit](checks/stage16_naturals.ml) checks seven lemmas and six definitions. The incremental log `.local/checkpoint-naturals.log` starts at `2b4553a`.

## Identity and reflexivity

[The next two nodes](examples/identity_history.ml) form the identity family over the actual Nat prefix, with two parameters and a dependent index. The reflexivity constructor returns its own left endpoint as index. The small eliminator has the generated dependent motive, method and checked computation row. Identity and reflexivity are then designated at the validated instance.

[The identity audit](checks/stage16_identity.ml) checks seven lemmas and eight definitions. The incremental log `.local/checkpoint-identity.log` starts at `b7f25d3`.

## Transparent addition

[The conversion generator](examples/typed_conversion.ml) constructs source beta, congruence, transitivity, symmetry and conversion steps. [The fifth node](examples/addition_history.ml) uses the Stage 13 addition body and Nat recursor at level one. The body iterates at Nat → Nat, starting at the identity and composing with successor. HOL verifies its source typing, the catalogue entry, the whole history and the absence of source postulate obligations for arbitrary raw tables.

[The addition audit](checks/stage16_addition.ml) checks eight lemmas and five definitions. The incremental log `.local/checkpoint-addition.log` starts at `c75be87`.

## The actual proof

[The source statement and proof](examples/zero_add.ml) use the de Bruijn syntax at ceiling four. For the step, fix k and h witnessing add zero k = k. The second motive takes y and an equality from add zero k to y, and asserts equality of their successors. Identity elimination uses reflexivity at the successor of add zero k. Conversion gives the desired type at successor k. The only arithmetic reductions here inspect the second argument for zero or successor. The Nat recursor at level zero combines the base and step. `LH_ZERO_ADD_SOURCE` retains admission, formation and proof typing. This proof uses no interpretation or axiom about addition.

[The source audit](checks/stage16_source.ml) checks five lemmas and nine definitions. The incremental log `.local/checkpoint-source.log` starts at `f629403`.

## Transport in the constructed table

[The transport proof](compile/transport.ml) obtains the addition operation, the coordinate bijection and the identity code from the final prefix invariant. It derives the restricted product equivalence first for an arbitrary represented binary operation and left input. This avoids any use of the native zero-add theorem in establishing the equivalence. `LH_NATIVE_TRANSPORT` instantiates that result at addition and zero. It uses the statement and the history independently of the source proof. Conversely `LH_ZA_FROM_TABLE` compiles the proof without using arithmetic transport.

[The transport audit](checks/stage16_transport.ml) checks eight lemmas. The incremental log `.local/checkpoint-transport.log` starts at `687dbc7`.

## Fixed application and native theorem

[The last two theorems](application/zero_add.ml) live only in the separate application process. Specialize the first part of `LH_FIXED_SOUND` to the admitted history and discharge every postulate test. `LH_ZA_FROM_TABLE` gives `LH_ZERO_ADD_HOLDS` for every raw table, caller and local assignment. The theorem still displays the interpreted proposition. For the closed example choose the proof point as the unused default value. `EQ_MP` consumes the interpreted theorem using `LH_NATIVE_TRANSPORT` and yields

```text
|- forall n. 0 + n = n
```

The final proof has no arithmetic tactic. It uses the forward direction of the correspondence already proved for this table. Both final conclusions have empty hypothesis lists and no free term or type variables. The [application driver](application/live_size.ml) forked the stock session at `d6b56d7`, checked the imported statements and instantiated the closed size axiom in the child. The earlier application process had exited. No generic source was replayed to reconstruct it. The final log `.local/fixed-c0d41d.log` records the four axioms, the two final checks and the isolation check on the three-axiom parent.

This example starts with an encoded derivation in the abstract source calculus. It does not run a Lean parser or import a binary Lean proof.

## Verifying the checkpoints

For the current proof files see the [final review](../docs/final-review.md). Run `bash scripts/replay.sh --with-application` for a clean replay. To verify a completed clean run without repeating it, use the two log paths printed by that command and omit `--chain`.

The following is the historical audit at `fb78572`, before the joint theorem and the disambiguation of three ML names. Those older logs have different source fingerprints.

```sh
python3 scripts/check-replay.py .local/hol-replay.iSDMJHhs.log
python3 scripts/check-obligations.py --release --self-test \
  --log .local/hol-replay.iSDMJHhs.log --chain .local \
  --size-log .local/fixed-c0d41d.log
```

The cumulative stock log covers the handoff and the generic driver through the history dispatch checkpoint. The verifier starts from the current driver, removes each appended block in reverse order and recomputes both boundary digests from the proof files. It checks the exact ordered list of imported and new theorem names in each log. The remaining prefix must match the cumulative log. Changing an earlier module invalidates this chain. The independent application transcript must match the final generic digest and both application files. Refreshing the stock source hashes by this route requires the same ledger and the same theorem anchors.

The final review caught an ML load-order issue. The live session had seen `LH_ZA_ADD_TY` while testing drafts before loading the conversion helper. Its definition now precedes that helper in [typed_conversion.ml](examples/typed_conversion.ml). Both changed modules were reloaded. The source and transport checkpoints reused the unchanged proof modules and ran their exact statement checks again. The independent application audit was renewed against the corrected digest. The checker also tests that a reversed definition and use are rejected. This is a check on ML bindings within an increment, separate from the HOL proofs.

The audit matched 13 handoff conclusions, 32 incremental checkpoints with 593 new proofs across Stages 14–16, and the separate four-axiom application. It found 686 audited entries and zero open obligations. Self-tests rejected 256 damaged incremental transcripts, 14 damaged application transcripts and 15 invalid dependency graphs. The tests mutate copies in memory.

The logs in `.local` are machine-local. The review lock records the audited inputs, not the proofs. The current driver also checks definition order and duplicate theorem bindings across the project.

| Local commit | Checked result |
|---|---|
| `2b4553a` | Truth and compilation of open and closed proofs |
| `b7f25d3` | Nat and its recursor at levels zero and one |
| `c75be87` | Identity and its small eliminator |
| `f629403` | Transparent addition and complete postulate-free admission |
| `687dbc7` | The source proposition and its induction proof |
| `d6b56d7` | Transport via the model's coordinate bijection |
| `83c4408` | The interpreted and native theorems in the fixed model |

## Joint finite claims

The [final review supplement](compile/validated_claims.ml) starts at validation nodes. A predicate on the written transactions can fix a history exactly or leave auxiliary data unspecified. The list of goals has one caller scope and one public environment. Even a context check or field traversal can be included. The field invariant in `LH_VALIDATED_MEANINGS` is shared by the list at the fixed ceiling. Context validity itself promises no inhabitants.

`LH_FINITE_NODES` preserves the complete records, environment, table and postulate tests on restricting the validation assignments. `LH_POLY_VALIDATIONS` selects the same finite witnesses for every ceiling above the bound for the caller. `LH_POLY_COMPILE` applies this to the formation of a proposition and the typing of its proof. Two unrelated histories for the two derivations would not suffice. The semantic conclusion retains the postulate tests on the selected history.

The [incremental audit](checks/stage16_claims.ml) checked six new lemmas and two definitions after `fb78572`. Its log is `.local/checkpoint-claims.log`. The review graph has two final uses, the native example and this independent general compilation theorem.
