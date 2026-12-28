# Stage 13 · Primitives, arithmetic and source axioms

## What was proved

There are two ways to compute with a transparent arithmetic declaration. The evaluator can unfold the body, or the source can use a numerical equation. The central check is that **both routes use the same curried value**.

For instance, consider addition at a fresh key. For the reference body the [catalogue](primitives/catalog.ml) identifies the earlier Nat recursor. Evaluate the two lambdas and that recursor with the previous declaration table. The zero method returns the first input. The successor method applies successor to the preceding answer at that input. Natural induction identifies the resulting function with addition, and the two abstractions identify its value even before both arguments have been supplied. Only then does [`LH_INSTALL_NUMERIC`](primitives/installation.ml) extend the signature. The proof never invokes a numerical law for the fresh head.

The other major result is [`LH_PRIMITIVE_EXTENSION`](primitives/agreement.ml). Given `oc_sizes k`, supported primitive keys, the current operation tables and alignment of quotient arguments under agreeing extensions, it proves `lh_primitive_laws` at every agreeing table and every field invariant. [`LH_PRIMITIVE_WATCH`](primitives/predecessor.ml) combines the observation laws with the other hypotheses of stage 11. Both are local results. [Stage 14](../docs/formalization-plan.md#14-extract-the-presentation-and-construct-the-whole-history) must construct these inputs from the history.

The [audit](checks/stage13.ml) contains the full statements, including all antecedents. The references are [source §5](../Lean-HOL-Light/details/lean-source-calculus.md#5-quotients-literals-and-arithmetic) and the [manuscript](../docs/Lean-interpretation.tex), §§8.2–8.4 and 9.4.

## Identity, quotients and axioms

* [Identity](primitives/identity.ml) uses reflexivity and cases at the fixed left endpoint. The code is `lh_prp k (x = y)` at each legal right endpoint. This is equality of values. No equality reflection rule is added to the source.
* [Relations](primitives/relations.ml) restricts each edge to two legal representatives. HOL Light's `RSTC` closes those edges under reflexivity, symmetry and transitivity. `LH_EDGE_EXT` uses extensionality twice to recover the original typed relation from its true pairs.
* [Quotient formation](primitives/quotient.ml) bounds those pairs by the coded product and each equivalence class by the carrier. At positive levels both the quotient descriptor and each class tag store the generating relation. [Recovery](primitives/recovery.ml) proves equality of codes exactly when the typed relations agree and disjoint carriers for different relations. At level zero the quotient is the original proposition code.
* [Elimination](primitives/eliminators.ml) reads the actual respectfulness product. `RSTC_INDUCT` extends equality of the proposed outputs from generators to all equivalent representatives. Every legal class has a representative, and every legal proof returned by the induction method equals `lh_star k`. [Currying](primitives/currying.ml), [the four values](primitives/qvalues.ml) and [their applications](primitives/qapplications.ml) retain full product membership and the application equations, including the empty-domain case.
* [Source axioms](primitives/axioms.ml) gives `LH_PROPEXT_FULL`, `LH_QUOT_SOUND_FULL` and `LH_CHOICE_FULL`. Iff cases supply both directions of implication. A true edge implies equality of classes. Nonempty cases supply existence on the domain where choice is called. HOL choice supplies the selected element, so no data projection from a proof is needed. [`LH_INSTALL_WITNESS`](primitives/installation.ml) installs a value when its telescope agrees with the evaluated declaration. Other postulates retain the [individual predecessor membership test](semantics/ordinary.ml).

The [two-point test](primitives/examples.ml) takes `Sort 0` as a type at level one. It constructs one relation with the single edge from false to true and another with that edge reversed. They have exactly the same equivalence closure. Their quotient codes are unequal and their carriers are disjoint. `LH_QUOT_ZERO` covers the different situation of quotienting a proposition itself.

## Coordinates, literals and source rules

[Coordinates](primitives/coordinates.ml) identifies the generated Nat fiber with HOL numbers by iterating successor from zero. The hypotheses are generation induction, introduction, constructor disjointness and successor injectivity. The analogous Boolean proof uses the two cases and distinctness. `LH_COORDS_BIJ` gives both inverse laws. `LH_PARTIAL_AGREEMENT` applies function extensionality on each decoded domain.

[Arithmetic](primitives/arithmetic.ml) transports the fourteen native operations along those coordinates. `LH_DIGIT_VALUE` handles arbitrary successor chains ending at zero or a numeral. [Open computation](primitives/open.ml) deals with the written zero and successor patterns and the extra dependencies in multiplication and power. `LH_NUMERIC_VALUE` covers both open and closed schemes.

**Correction to the stage 5 encoding.** Source §5 quantifies the open laws over natural numbers. Previously the [successor pattern](source/primitives.ml) recognized `succ u` and the enclosing scheme checked the type of `succ u`. This left no premise for `u : Nat` in the abstract set of rule premises used by `lh_primitive_laws`. The rule now requests that premise for an explicit successor. A numeral successor still supplies its predecessor directly. `LH_OPEN_GUARD` verifies the exact test. This changes the predicate used in the earlier source proofs, so use the stage 13 replay for subsequent work.

[UTF-8](primitives/utf8.ml) proves the first encoded scalar and the remaining suffix unique, checks byte bounds, then proves uniqueness for the entire canonical decoding graph. Tests include a mixed ASCII, euro and supplementary-plane word, an overlong zero, both surrogate endpoints and the first value above the scalar range. [Literals](primitives/literals.ml) evaluates the actual `lh_chars` expansion with List at universe argument zero, `Char.ofNat`, nil and cons. String values use `String.ofList` on that same ordered list. The source requires a valid decoding witness.

## Transparent arithmetic

The concrete source parameter is `lh_catalog`. [`LH_CATALOG_OPEN`](primitives/catalog.ml) characterizes a successful open builtin transaction. It still requires the ordinary typing derivation in the predecessor, freshness and the correct primitive signature. For a reference term the catalogue checks designated dependencies and selects a checked Nat recursor with the level-one instance. A typed predecessor conversion to that term also suffices. Independently, a binary typing and typed computations at every numeral pair in the predecessor suffice without using that recursor. The submitted term stays in the delta record. A direct primitive declaration remains possible through the separate bodyless branch of [`lh_transaction`](source/history.ml).

**Representation choice.** The reference expressions are the logical computations of §8.3 normalized to the calculus's `lh_term` syntax. They use de Bruijn variables, lambdas, numerals, the Nat recursor with explicit constant motive and methods, and earlier designated operations. The previous-answer projection is compiled to the preceding recursor result. Tests on numbers use cases, with `y − x = 0` for `y ≤ x`. Proof-irrelevant branches and the pair of arguments of a measure recursion are expanded into these operations. The [examples](primitives/examples.ml) also check the reflection and instance projection identities. This spelling is one sufficient test. The [Lean 4.36.0 printout](../Lean-HOL-Light/details/evidence/interpretation-audit-20261223/Equations.log) includes library wrappers, proof terms and helper constants. Its translation to the chosen spelling is a manual comparison. A verified importer or a proof of syntactic normalization of arbitrary library dumps remains outside the result.

| Operation | Earlier numerical heads | Computation checked on arbitrary inputs |
|---|---|---|
| add, sub | None | Iterate successor or truncated predecessor over the second input. |
| mul, pow | add for mul, mul for pow | Repeated addition from zero or multiplication from one. |
| beq, ble | None | Recurse on the first argument and inspect the second by cases. |
| div, mod | sub | Start with fuel `x+1`, subtract a positive divisor, and use uniqueness of Euclidean quotient and remainder. Verify the outer zero and small-dividend branches separately. |
| gcd | mod | Recur on `(y MOD x,x)` for nonzero `x`. |
| land, lor, xor | div, mod, add | Separate the low bits, compute the remaining digits recursively and double by addition. |
| shiftLeft, shiftRight | mul for left, div for right | Double the argument of the previous function, or divide its previous output by two. |

To follow an operation through the proofs, start at its `_TERM`, `_BODY` and `_LINK` in [elementary computations](primitives/elementary.ml) or [bounded computations](primitives/measured.ml). The first is source syntax, the second a recurrence in coordinates, and the third proves that evaluating the first gives the second. The abstraction proof uses [previous answers and function coordinates](primitives/tables.ml), [recursion](primitives/recursion.ml) and [instruction lemmas](primitives/instructions.ml). `LH_REC_FROM_ROWS` derives the recursion premise from the earlier zero and successor rows.

The `_ALL` theorems in [evaluation](primitives/evaluation.ml), [first-coordinate descent](primitives/measure.ml) and [binary digits](primitives/digits.ml) identify these recurrences. In particular the fuel induction only needs inputs `x < k`. No answer is required at fuel zero. `LH_EARLY_MATH` discharges the needed computations from the preceding table. `LH_DEPS_EARLIER` rules out self-dependency. [`LH_CATALOG_COMPATIBLE`](primitives/bodies.ml) proves equality at the whole function, at every partial application and at all encoded pairs.

For any typed body with the stated freshness and support, [LH_INSTALL_BY_NUMERALS](primitives/installation.ml) proves that the operation value satisfies the extended signature, including the delta, **if and only if** evaluating the body in the predecessor gives the expected answers on all numeral pairs. [LH_NUMERAL_EXT](primitives/bodies.ml) uses the coordinates twice. The reverse implication installs the whole function by `LH_INSTALL_BODY`. The forward implication reads the delta and transfers evaluation back by agreement. This local theorem does not require catalogue membership. The [history argument](../docs/source-audit.md) discharges the compatibility check from the indicated source evidence.

`LH_NUMERIC_EDGES` checks both divisor-zero results, `0^0 = 1`, `gcd(0,0) = 0` and truncated subtraction. `LH_REJECT_ADD` excludes the constant-zero function under the same predecessor soundness and recursion hypotheses as the compatibility proof. `LH_BAD_ADD_TYPED` proves it inhabits the binary function type but returns zero at `(1,0)` and differs from the intended value.

## What the history proof must supply

1. Identify each designated block and its ground keys in the actual predecessor. Derive the counting and Boolean cases laws, Nat recursor rows and identity cases. Supply the typed Char, List and String operations when present. Match each source axiom type with its semantic telescope, including the cases hypotheses for Iff and Nonempty.
2. For [`lh_q_domains`](primitives/schemes.ml), match supplied constructor and eliminator prefixes with the evaluated domains of the published signatures. Include the respectfulness or motive and method arguments. The test is guarded by a quotient major. The conclusions concern admissible inputs and the installed heads. `LH_Q_REDUCE` derives the beta equation.
3. [Stage 14a](history/vocabulary.ml) proves [`lh_prim_support`](primitives/agreement.ml) for the revised vocabulary. It includes the nullary keys of designated names. It adds byte strings and the List, nil and cons keys at level zero when all seven text roles are present. Preserve the literal and numerical tables under agreement. Recheck quotient domains in every agreeing extension, since later arguments can use fresh symbols.
4. Install the [quotient observation tables](primitives/records.ml) at the legal keys, prove the partial applications clear of the numerical mask and supply [the mask and string entries](primitives/watch.ml). [`LH_PRIMITIVE_WATCH`](primitives/predecessor.ml) now requires the numerical coverage lemma only when the Nat roles exist. Both numeric and literal instructions imply their presence. Before designation, the choice of an identifier for an absent role gives no information. The mask must exclude the proof point and select only tag-7 nodes, as explained in the [typed mask proof](stage11.md#correction-to-the-numerical-mask). The other premises concern local records, bodies, projections, peers and the existing realization. Apply this to a realized predecessor before interpreting a new block.

## Replay and resume

Run `bash scripts/replay.sh` from the repository root in Ubuntu WSL. The [driver](replay.ml) reuses HOL Light's `Library/rstc.ml`, `Library/iter.ml`, `Library/binary.ml`, sets, list recursion, natural arithmetic, `DIVMOD_UNIQ`, `DIV_DIV` and `NUMBER_RULE`. It loads 31 stage files. The [audit](checks/stage13.ml) checks 252 distinct closed results, with 158 explicit lemma conclusions, 93 definitions and one role distinctness theorem. This stage introduces no datatype or global axiom.

The clean batch run in `.local/hol-replay.zavlzPpk.log` passed stages 0–13, the handoff checksum test and all thirteen original conclusions. The independent interactive run in `.local/interactive13.log` passed the same stage audits. Reconnection rechecked 235 statements from stages 12 and 13 and the stock audit. The global axioms remain `ETA_AX`, `SELECT_AX` and `INFINITY_AX`. The generic results retain `oc_sizes k` as a hypothesis.

The reference check under Lean 4.36.0 matched all 387 lines of the supplied `Equations.log`. The independent [finite calculation](../Lean-HOL-Light/details/evidence/interpretation-audit-20261223/check.py) passed all fourteen operations on 1,024 pairs and rejected zero addition. These are cross-checks. HOL Light proves the unrestricted claims above.

Attach with `tmux attach -t '=lean-hol-stage13'`. At the prompt use

```ocaml
lh_load "checks/stage13.ml";;
lh_check_stock ();;
LH_PRIMITIVE_EXTENSION;;
LH_PRIMITIVE_WATCH;;
LH_INSTALL_NUMERIC;;
LH_CATALOG_COMPATIBLE;;
LH_REVERSED_EXAMPLE;;
LH_NUMERIC_EDGES;;
LH_BAD_ADD_TYPED;;
```
