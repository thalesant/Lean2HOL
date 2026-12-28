# Reference tests for the global specification

December 18, 2026. [Specification](../../lean-source-calculus.md) ·
[Audit](../../lean-source-comparison.md) · [Proof limits](../../lean-source-limitations.md)

The 17 files ran separately under Lean 4.36.0, commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Six succeeded. Eleven
were rejected at the expected check, each with one diagnostic. See
[complete output](checks.log) and [input hashes, commands and results](manifest.json).
The log combines the invocations with original paths in manifest order with trailing whitespace
stripped. Hashes use UTF-8 and LF. Run `lean <input>` from the extracted bundle
root with the indicated toolchain. The rejection tests require both the
exit code and the diagnostic, including a Prop-valued target for the three
elimination failures.

| Files | What was tested |
|---|---|
| [Ideal](Ideal.lean) | One parameter, two original families with one and two indices, and an unindexed List component. The three printed signatures have three motives and six methods. All six equations check by `rfl`, including the node and List cons equations on variables. Proof-valued fields, whole-index recovery, let conversion, proof irrelevance, quotient lift, gcd and three bitwise operations also check. |
| [LocalParameter](LocalParameter.lean) | Using the constructor's `n` in the fixed List argument instead of `0` fails during nested expansion. The exploratory combined example first exposed this failure. This file isolates it. |
| [HiddenIndex](HiddenIndex.lean) | Changing the result of `mk n` from `Token n` to `Hidden (n+1)` leaves only a Prop-valued motive. The proposed Nat-valued eliminator fails. |
| [Projection](Projection.lean) and [ProofProjection](ProofProjection.lean) | The first constructs a kernel projection on an indexed family and proves its constructor equation. The second tries to project data from a proof and receives a kernel rejection. These probes bypass field notation. The first also checks a Unicode string and two open arithmetic equations. |
| [Seven coverage files](../cases/coverage_scope/) | Positive mutual, nested, indexed and singleton examples. Six rejections cover both negative arrow shapes, a contravariant container, an unknown operator, a local dependency and mismatched universes. The local dependency is rejected during nesting and does not isolate U4. |
| [Three elimination files](../cases/guard_examples/) | Positive singleton and functional cases. Two constructors and specialization of `Nonempty` to a proof argument still reject the data motive. |
| [Discovery](../mutual-restoration-20261212/Discovery.lean) and [Frontier](../mutual-frontier-20261213/Frontier.lean) | Convertible list types retain separate motives and compute 121 and 343. The second probe checks five complete recursor tables including a seven-component case and a four-layer nesting. |

These are reference observations. A successful run establishes neither an
admission derivation in the HOL encoding nor a semantic interpretation of
the new rules. No proof worker, proof source, kernel or prior receipt changed.
