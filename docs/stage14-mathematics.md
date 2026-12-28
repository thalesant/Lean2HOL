# Stage 14 mathematical review and proof supplement

**Status.** This document records the development of the proof. See the [current guide](interpretation-scope.md) for its use in the final interpretation and the checked concrete instances.

Read [Appendix A](Lean-interpretation.pdf#page=88) for the full history construction and [the implementation guide](stage14-construction.md) for local HOL interfaces. Follow [the revised proof order](remaining-proofs.md) and [information audit](information-audit.md) when using these results. This supplement explains the two restoration arguments. The positive history theorem has been checked over a ready prefix. The corresponding predicate theorem, including observation of actual earlier installations, remains open in HOL.

## What must survive a transaction

Fix a checked level instance. Keep the public application law on the **whole** remaining telescope, including the case where no complete list of indices exists. For every legal tuple retain the following evidence.

* For a positive family keep the actual public descriptor, the sequence of finite observations, and the two directions of the constructor cases law with the written field lists and result indices.
* For predicates keep the original simultaneous induction with its earlier auxiliary coordinates, rule witnesses, and marked input paths. Merely knowing that the public propositions have the right sort loses this information.
* Keep the defining block, the constructor correspondence in declaration order and the validity of the applicable laws at agreeing extensions. Use the written occurrences for correspondence, even when two numerical keys coincide.

At an extension, all earlier terms and local contexts read only the earlier vocabulary. Agreement gives the same evaluated domains. Induction down a telescope gives the same legal walks, binder by binder, hence the same result indices. This transports the old laws for *every* fitting parameter assignment. In the new block first solve the expanded system, then install the originals, then evaluate fixed arguments there. The compact fields and index expressions still read the predecessor. This order avoids evaluating an argument containing a new original in a table with a default value for it. The [comparison table](../proofs/history/comparison_table.ml) realizes the private **signatures** with the public values before any equality with the direct private solution is used.

## Positive copies

### A label can see a constructor with no inhabitants

In §7.4 the successor observation uses the first domain of each constructor in order. Consider fields `child : T` followed by `impossible : Empty`. There is no complete tuple of ordinary choices. A lemma about the targets of completed shapes says nothing here. Dropping this constructor from the observation or choosing a completion would both be wrong.

Take the field trace at the initial parameter context. For a nullary row the observation is the nullary marker. For an ordinary first field use the domain comparison at that context. For a recursive first field prove the following two assertions together by induction on its **input** telescope.

1. Every complete legal input leads to a legal recursive index.
2. The evaluated written type equals the nested product with the public code at those indices.

At the endpoint the tracked parameter variables denote the initial parameter assignment. The checked index derivation therefore gives a legal index, and the full application law supplies precisely the claimed code. At an input binder the independent domain trace gives equal domains in the two contexts. For each value of this domain push that same value on both sides. Fitting, the parameter tracking equations and the trace under the binder persist. Apply induction for each such value and product congruence. An empty domain gives a vacuous universal assertion and product congruence still applies. This proof uses no field after the first one and never chooses an input. Transport the compact expressions back by vocabulary agreement. The argument also distinguishes a component with no constructors (an empty list) from a nullary constructor (one marker).

Seed equality uses the same public name, levels, evaluated fixed arguments and indices. At depth zero this gives the claimed entry. Assuming equality through depth n simultaneously at every legal coordinate, the preceding legality assertion permits [first-field readback](../proofs/nested/profiles.ml) on every recursive endpoint. The second assertion identifies the shade with that of the written first domain. Mapping in constructor order gives equality at depth n+1. Extensionality and the series packing law now identify the entire label. This argument precedes any comparison of decoded carriers.

### Which tuple stays fixed

In the two inclusions of §7.4 distinguish a written field list from its compact encoding. Specialization can turn an ordinary field into a recursive one. For example, a field of type parameter A can become a direct child T. Keeping the old ordinary tuple at that transition would leave an extra entry.

Transport the actual written values in order, using the checked substitution and expansion at each binder. At an ordinary slot pair its value with the encoding of the remaining ordinary slots. At a recursive slot omit the value from that encoding and keep its position in the written list. The empty tail has the prescribed terminal encoding. Induction on the slots, using pair projection at each ordinary slot, proves that the resulting tuple is a legal choice and is the unique matching choice. Result transport uses independence from all skipped fields. Conversely, unpack the actual fields of a legal shape, use the matching law, and walk the telescope backwards across the comparison. The identical result indices, public constructor number, restored label and identical **written** values give the same node in both directions.

The [positive restoration theorem](../proofs/nested/data.ml) combines this cases equation with the observation and descriptor laws. Decoding alone would lose the descriptor. The same repacking argument clarifies the instruction to keep the compact tuple in the **predicate** comparison (§7.10, source lines 3401–3407). First repack in the new layout. Then the change from the public copy truths P to the least copy truths L keeps this new tuple. At function fields transfer each child premise pointwise. The ordinary choices, legal inputs and result indices do not change.

As in the manuscript's uniqueness lemma (§7.4), the HOL development finishes the positive argument using [well-founded uniqueness](../proofs/nested/split.ml). At a node, each recursive child lies strictly below it in the transitive closure of membership, also when obtained from a stored function graph. This holds on both the public and generated sides. Induct on the node value simultaneously over legal coordinates. The originals agree by construction. At a copy, each direction of the cases law gives a witness whose children are legal and smaller. Replace their membership tests by the induction hypothesis and reuse the witness. This proves both inclusions without having to retain a separate positive induction for that comparison.

## Predicate copies

### Origin through binders

**Correction.** The former argument here moved from syntactic restoration to equal marked observations without constructing the marks in the old field. The missing case is a formal parameter supplying only the head of an application. The two parameter environments can also have different record sets even when their ordinary values agree. Use the [replacement proof and remaining obligations](marked-occurrences.md). It retains the depth test for a supplied occurrence and gives a local construction for an inherited one. The two inclusions below depend on the comparison, including its observer and history hypotheses.

### From all parameter tuples to one

The replacement in §7.5 ranges over originals at **all** parameter tuples. [Predicate restoration](../proofs/nested/predicate_headers.ml) works at a fixed tuple. A fixed expression can call an original at another tuple. Locality of its public interpretation cannot be assumed.

Index the global system by legal parameter **value lists** p and local coordinates q. A list determines the values of all parameter variables. Unused assignment entries are irrelevant by fitting and support. The empty telescope contributes one list. A telescope with no complete assignment contributes none. Restrict valuations to legal coordinates, extending by false outside. Every enabled rule at p has its output and all of its inputs at p by the common-parameter and compact target checks. Ordinary choices and the index domains are independent of the replacement. Consequently the global direct operators F and G act componentwise. Their joint least solution restricts to the local least solution at each p. Indeed, assembling the local least solutions gives a fixed point, and restricting any global prefixed point gives a local prefixed point at each p. These two inequalities prove the assertion, including the empty product.

Fix p and any subset X of its original coordinates. Extend X to a global original valuation B by using X at p and the originals of the direct joint solution elsewhere. These are already available before comparison. Curry the characteristic propositions on legal tuples, using the telescope typing law. Let P be the copy truths from public specialization under B, restricted to p.

* Closure gives Gₚ(X,P) ⊆ P by transporting each filled constructor back to its public introduction. Hence the local least copy solution L is contained in P.
* For P ⊆ L use the earlier simultaneous induction at the actual fixed arguments under B, including all earlier auxiliary members. At each earlier coordinate require membership in L for **every** matching current copy at p. With no match the requirement is vacuous. Repack the earlier witness. A new original child has its truth from X. A copied child exposed from a supplied argument uses the good-argument proof. An inherited child uses the preceding origin argument and the corresponding induction premise. This supplies all inputs at (X,L), so closure of L gives the required conclusion.

This proof works with any well-typed background on the other tuples. Only now does equality with L imply independence from that background and monotonicity in X. For arbitrary HOL subsets intersect with the legal original coordinates first. Every tested original input is legal, so this changes no rule test. At the direct original solution the chosen extension is exactly the global original solution. The least fixed point projection therefore returns the public truths at the real table. Keep the full joint induction for the next block.

### A shorter proof for the actual installation

The preceding all-valuations argument explains the parameterized manuscript theorem. The history proof already constructs the direct joint least solution at every tuple before installing the public headers. It can therefore use a shorter argument that avoids forming any replacement table. This is the route in [`LH_FROZEN_TRUTH`](../proofs/history/frozen.ml).

At a fixed tuple let (X,Y) be the direct least pair, split into originals and copies. Let L be the least fixed point of G(X,–). Since Y is fixed, L is contained in Y. Monotonicity gives F(X,L) ⊆ F(X,Y) = X. Thus (X,L) is a prefixed pair and joint leastness gives Y ⊆ L. This is [`LH_FREEZE_RIGHT`](../proofs/rules/coordinates.ml). Compare the earlier public copies to L by the same introduction and earlier induction arguments above, just once at the actual installed originals. Those headers already have their values at **every** other argument. Equality with Y gives the original joint induction on the restored coordinates. This specialization proves the required installation result without an assumption of parameter locality.

## Rest of the history argument

| Manuscript argument | Check on its use in the history induction |
|---|---|
| Extraction and prefix persistence in §9 | Retain a witness at each granted check and the written sharing decisions. Coincident keys use a single selected checked witness. Reuse a grant only at its actual tuple. The earlier requests read the earlier vocabulary. |
| Ordinary update and raw tests | Evaluate the domain and any body in the predecessor. Test a raw value there, then publish. Agreement transports earlier tests. A false proposition has no possible proof value. |
| Block publication after restoration | Use the two field directions for constructor typing and reconstruction. For projections use the checked record shape. Build a whole peer group before invoking its computation law. A recursive method argument is justified by the input at its recorded field position, including through a product. Transport the laws to agreeing tables. |
| Designations, builtins and quotient | Use earlier public values and the checked domain and observation laws for the designated operations. The three supplied witnesses remove only their own raw tests. Arbitrary additional postulates still require tests. |
| Theorem 9.2 and Proposition 9.4 | Induct over the finite history retaining the stronger block evidence above. Compose the agreement equations on all prefixes. Apply judgment soundness at the terminal realization and at each earlier prefix. The size sequence remains a hypothesis. |

The highest-risk joins are the [response at a legal ordinary site](stage14-construction.md#23-the-implication-to-prove-before-any-residual-step) and the [recovery of the earlier port](stage14-construction.md#33-two-inductions-on-the-earlier-side). The [inventory](proof-obligations.md) separates these from the [checked local results](../proofs/stage14.md).
