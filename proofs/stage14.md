# Stage 14 · Finite histories, ordinary publication and family specialization

**Stage 14d is checked for the recorded validation trees.** Start with [LH_VALIDATED_HISTORY](history/independent_nodes.ml), [LH_FULL_HISTORY and LH_WR_EQUATION](history/full_history.ml), and the [source comparison](../docs/source-coverage.md#what-enters-hol). For executable programs see [LH_CHECKED_INTERPRETATION](history/interpretation.ml). The [prefix invariant](history/concrete_invariant.ml) is available at every split. Earlier checkpoint notes below record the construction in order.

## What a user of these proofs gets

* [`LH_PLAIN_SOURCE`](history/source.ml) starts with an admitted history consisting of postulates, transparent definitions, opaque definitions and theorems. It produces a finite archive **before** choosing the size sequence, postulate values or a later judgment. If `oc_sizes k` and the predecessor tests hold, the computed table realizes the environment. It validates every derivable typed equality at every fitting assignment. It agrees with the table computed at any earlier prefix on the earlier vocabulary. `LH_PLAIN_INDEPENDENT` proves that neither the axiom test nor the result depends on the unused handler.
* [`LH_NODE_PRESENTATION`](history/preservation.ml), [`LH_HISTORY_KEYS`](history/transaction.ml) and [`LH_PREFIX_KEYS`](history/persistence.ml) apply to mixed histories without any semantic premise. They concern evidence, symbol support and persistence of grants and definitions.
* [`LH_COMPILED_POSITIVE` and `LH_COMPILED_PREDICATE`](history/families.ml) give the decoded direct fibers at a fitting parameter assignment in a realized predecessor. [`LH_INSTALL_TARGETS`](history/legal.ml) proves the legality of all recursive targets for a checked source installation. These results concern the expanded system.
* [`LH_EXPANDED_LIVE`](history/expanded.ml) gives the actual temporary realization and header applications. [`LH_EXPANDED_ROW`](history/block_row.ml) identifies the corresponding field lists for each expanded constructor. Both require a live, indexed predecessor and the syntactic installation check.
* [`LH_COMPARISON_LIVE`](history/comparison_table.ml) constructs a second realization of the expanded signatures, this time denoting each private name by its public specialization. [`LH_COMPARISON_PUBLIC`](history/public_calls.ml) identifies the public application at every legal component. [`LH_COMPARISON_ROOT`](history/root_equation.ml) proves equality with the direct code on the original components. [`LH_RESTORE_PUBLIC`](history/restore_public.ml) extends this to all legal positive components given the descriptor, observation and cases laws on copies.
* [`LH_RESTORE_PREDICATE`](history/restore_predicate.ml) proves equality for predicates and the simultaneous induction on the restored coordinates given the earlier introductions and copy evidence.
* [`LH_RETAIN_PUBLIC`](history/retain_public.ml) takes the written laws on the copies of a positive block and produces them on all legal components. [`LH_RETAIN_UNNESTED`](history/no_copies.ml) starts this argument for a checked positive block with no private keys.
* [Positive transfer](history/between_blocks.ml) and [predicate transfer](history/predicate_transfer.ml) give local laws on the original constructors at agreeing extensions. The latter keeps the whole expanded predicate system available for induction. [Rule replay](history/matched_replay.ml) constructs a later witness given the corresponding written constructor and matches for its occupied copied branches.
* [The predicate base case](history/predicate_unnested.ml) handles a checked predicate installation with no private keys. It needs neither earlier predicate laws nor a marked observer.
* [`LH_MIXED_SOUND`](history/consequences.ml) and `LH_CHECKED_PREFIX` still require [`lh_remaining`](history/mixed.ml). This is a reduction of the mixed problem to local updates. It supplies no implementation of those updates.

## Follow a declaration

### 1. Keep the evidence

A finite record contains the complete written transaction, its new items, and one list of granted ground keys per check. Its type is `lh_tx # lh_item list # (lh_item list)list`. The first column includes the submitted expansion, occurrences, views and recursor packs. Two written occurrences can have the same numerical level values. Their positions and the original sharing decisions stay in that first column.

[Scheduling](history/schedule.ml) distinguishes two questions. Does this record have a valid check for every grant vector? That is `lh_step_check`, iterated by `lh_program`. Does this list record the checks of a particular supplied history at its common assignment and every specified extra assignment? That is `lh_archive`. `LH_ARCHIVE_EXACT` proves equivalence with the original history relation. `LH_ARCHIVE_SPLIT` proves the prefix correspondence. [`LH_RECORD_STEP`](history/records.ml) recovers a first and further assignments separately for each record of an independent program. These assignment functions are witnesses in the logical verifier. They are absent from the finite record. The independent program need not have one common first assignment.

[Proof lists](history/extract.ml) put premises after their users. Each node carries its exact premise list and every premise must occur later. [Marked proof lists](history/certificate.ml) attach the numerical image to every judgment and premise. The verifier checks the numerical column, the supporting edges and the source rule on the written column. `LH_NODE_EXACT` works for arbitrary environments, including temporary ones. These are logical equivalences with witnesses, with no claim that conversion or admission is decidable.

[Grounding](history/ground.ml) preserves local lookup, fitting and semantic equality. The [substitution and opening laws](source/presentation.ml) transport binders and local definitions. `LH_ADMITTED_LOOKUP` uses the callee's actual level tuple to resolve its signature. The archive records exactly the checks supplied to the source history. It does not enumerate all possible assignments below a ceiling.

### 2. Identify what the prefix already means

[Registry proofs](history/registry.ml) use [nominal ownership](history/owners.ml) and [publication](history/publication.ml) to exclude the universal test marker and recover the public constructor names. [Vocabulary](history/vocabulary.ml) includes the symbols required for literals and primitive operations. [Manifests](history/requests.ml) enumerate the finite value and unfolding requests using HOL Light's finite set and list theorems. The use request for the whole current environment is separate.

[Reads](history/reads.ml), [support](history/support.ml), [individual rules](history/rule_support.ml) and [derivation induction](history/derivations.ml) account for the symbols an equation and its context actually use. The argument passes through [temporary scopes](history/temporary.ml), [headers and constructors](history/headers.ml), [ordered packs](history/packs.ml) and the [published block](history/block.ml). [Transaction induction](history/transaction.ml) proves the result for programs. `LH_MANIFEST_STABLE` applies the earlier extension theorem to the old value requests. `LH_CHECKED_PREFIX` also identifies the final evaluation of the numerical terms with the earlier evaluation of the written terms.

### 3. Extend the table

The [fold](history/fold.ml) starts at a total default table. At an ordinary declaration it [evaluates the body](history/build.ml) or consults the raw choice at the declaration's checked tuple. All checks of the same declaration see the same predecessor. [Key evaluation](history/instance.ml) and [value preservation](history/invariant.ml) prove the new requests. Only a transparent body publishes its unfolding entry.

[Transport](history/transport.ml) follows older field, reconstruction and recursor calls across ordinary publication. [`LH_PLAIN_MIXED`](history/use.ml) also transports primitive uses. Thus the ordinary step works even after earlier blocks, given a realized and indexed predecessor. [Prefix induction](history/prefix.ml) proves ordinary soundness from the empty history.

For the other transactions, the fold calls a handler on the actual preceding environment, preceding table and current record. [`lh_extension_data`](history/extension.ml) lists the outstanding obligations for that update. It requires agreement on old keys, new exported values and unfolding laws, primitive readiness, and the record, projection, construction, peer and quotient conditions under agreeing tables. `LH_EXTENSION_LIVE` recovers the remaining public obligations. `lh_remaining` asks for this evidence only at reached nonordinary steps with a live predecessor. Neither condition occurs in `lh_program` or `lh_admitted`.

### 4. Construct the expanded block

[Order](history/order.ml) and [alignment](history/align.ml) recover the constructor positions, field counts and results across originals and flattened sibling bundles. [Numbering](history/numbering.ml) gives one global row per component and local constructor index, and identifies its method slot. [Selection](history/select.ml) uses HOL choice on a source field trace. It makes the choice before evaluating the parameters.

The [direct construction](history/families.ml) uses the globally fresh public family number as a singleton namespace with member slot zero. A copy uses the same public number and its own instantiated level tuple. This convention still needs comparison with the earlier public descriptor at the actual arguments. The positive construction takes the descriptor arguments as a parameter. [Section 6](#6-compare-with-the-public-specializations) supplies the evaluation of the fixed arguments in the original scope.

[Indices](history/indices.ml) recovers the original parameter assignment under the additional locals. [Tuples](history/tuples.ml) verifies the encodings and the field number of a later port. [Inputs](history/inputs.ml) takes the compact trace through every legal function argument. [Fields](history/targets.ml) extends the compact context only for ordinary fields, keeping the local field number when a recursive argument is skipped. [`LH_COMPILED_INDICES`](history/legal.ml) proves legality of each result and every recursive target. This uses the predecessor, with no realization of the expanded block as a premise.

### 5. Install temporary headers and check the fields

This is the first part of 14b. Suppose a block passes `lh_install` and the preceding environment has a live, indexed table `w`. Begin at a tuple of legal parameter values. A copied member uses the earlier public name in its descriptor. Its temporary function is still computed from the expanded system.

1. [Abstraction](history/abstraction.ml) supplies the application law for `lh_curry_telescope` using the earlier typed abstraction and beta proofs. [Parameter alignment](history/aligned.ml) transfers a walk between the common telescope and a member's telescope. [Completion](history/header_value.ml) splits the final assignment back into its parameters and indices. [`LH_CURRIED_HEADER`](history/curried.ml) proves membership in the evaluated header type and the full application law.
2. [Local declarations](history/local.ml) and [extension](history/layer_live.ml) admit fresh signatures with their values while preserving the previous use laws. [Installation](history/heads.ml) uses freshness to select a unique member by its name. [`LH_REALIZE_HEADERS`](history/temporary_value.ml) installs the group at the checked tuple, with no constructor or recursor equation for the group.
3. [`lh_expanded_code`](history/expanded.ml) uses the predicate system at zero and the positive system otherwise. It evaluates fixed arguments in `w`. This suffices for original components, whose arguments are variables. For private components this is a provisional code. `LH_EXPANDED_LIVE` gives a temporary table `v` agreeing with `w` on the earlier vocabulary. It applies to the entire expanded group, including its private members.
4. [Agreement](history/rebase.ml) transports index validity back to `w`. [Endpoint evaluation](history/endpoint.ml) follows the full parameter assignment under the field and input binders. [Wiring](history/wiring.ml) tracks the assignment in which recursive fields have been omitted. The two paths end at the same installed header at every complete input.
5. [Parameter evaluation](history/installed.ml) and [field comparison](history/field_values.ml) discharge the wiring and alignment requirements of [`LH_WRITTEN_ROW`](families/alignment.ml). [`LH_EXPANDED_ROW`](history/block_row.ml) then says exactly which field values are possible at a compact tuple. They must match its ordinary fields and admit a walk through the entire written expanded field telescope in `v`.
6. The direct system used to compute the header was built in `w`. The preceding comparison runs in `v`. [Trace support](history/trace_support.ml) proves that every compact domain and index expression reads only old symbols. [Transport](history/compact_eval.ml) identifies their evaluations, input products, choices and recursive targets. [Written indices](history/written.ml) and [`LH_BLOCK_CORRESPONDENCE`](history/direct_comparison.ml) now compare fields in the direct system over `w` with the written fields in `v`. For any legal written field list, computing the result indices in either presentation gives the same component and index tuple.

### 6. Compare with the public specializations

Suppose a field in a new family `T` contains `List T`. Expansion gives this occurrence a private List name. The fixed argument `T` can already be evaluated after the original header is installed. A lookup in the predecessor might still give a default value for `T`. This explains the two steps in the descriptor computation and the different tables in the proof.

| Table | What it contains | Use |
|---|---|---|
| `w` | The realized predecessor | Check the parameters, compact fields, indices and direct rules. |
| `lh_expanded_table` | Provisional direct codes at all the expanded headers | Check the expanded fields, as in section 5. |
| `lh_root_table` | Only the original group added to `w` | Interpret the fixed arguments and the public application in K.52. |
| `lh_comparison_table` | The original group and a function at each private name computed from its public application | Compare the compact fields against the earlier cases. This is a candidate for restoration. |

1. [Original headers](history/originals.ml) restrict the direct result function to the initial components. [Descriptors](history/descriptors.ml) keep the compact computation in `w` and evaluate the owner's arguments in the original header table. `LH_DESCRIPTOR_ROOT` proves literal equality of codes on the originals. `LH_DESCRIPTOR_EL` proves equality of the decoded sets on **all** components. For a positive copy the descriptor itself can change, so use `lh_descriptor_code` in restoration.
2. The [list of private names](history/private_names.ml) records the renaming, written levels, fixed terms and owner. [Order](history/origins.ml) and [freshness](history/fronts.ml) follow from the expansion and the original admission checks. [The renaming](history/specialized.ml) keeps the witnesses for the expanded constructors. [Address order](history/addresses.ml) identifies the owner and arguments at the same position in the list of views.
3. [`LH_SPECIAL_PREFIX`](history/prefix_value.ml) uses K.52 to type the public call at the whole remaining product. Only the outer parameters are abstracted. Its application law therefore needs no index witness, even at an impossible index domain. This gives the [private entries](history/aliases.ml). [Freshness](history/alias_live.ml) allows them to be installed simultaneously. [Scan induction](history/hit_names.ml) finds the owner of every hit. [`LH_COMPARISON_LIVE`](history/comparison_table.ml) proves agreement on the original scope, realization of the expanded headers, and the equations for **all** hits, including repeated hits under binders.
4. [Application through a telescope](history/apply_header.ml) types the completed calls. [`lh_loaded_code`](history/loaded.ml) takes the result at every legal index and uses a supplied fallback elsewhere. [`LH_COMPARISON_INPUTS`](history/comparison_inputs.ml) uses the descriptor computed at step 1 as the fallback. `LH_COMPARISON_PUBLIC` identifies each legal call with its public application. `LH_COMPARISON_ROOT` proves the direct equation for every original component.
5. [`LH_COMPARISON_ROW`](history/comparison_row.ml) proves the compact field and index comparison in this second realization. [Specialized field checks](history/specialized_fields.ml) and [`LH_SPECIALIZED_PARALLEL` and `LH_ROOT_FIELDS`](history/restored_fields.ml) then compare a corresponding constructor with its expansion by the stage 10 transport lemmas. For a copy the earlier constructor's binder check is needed. `LH_FIELD_BINDERS` obtains it from the earlier checked block. The theorems take the corresponding constructor pair and its expansion witness as arguments. `LH_PARALLEL_WALK` turns the comparison into equivalence of complete field walks with the same result indices.

### 7. Restore a positive family from its written laws

[`LH_RESTORE_PUBLIC`](history/restore_public.ml) starts at a checked installation with a renaming witness, a live indexed predecessor, a parameter walk and a strictly positive evaluated level. On each legal copy it asks for the following facts about the **public application**, using the corresponding expanded written fields.

* `lh_track` identifies the descriptor and a small carrier with observation sequence `t`.
* `lh_written_steps` gives the seed and the next entry of `t` from the first field of every constructor, in declaration order.
* `lh_written_cases` characterizes the decoded values by actual lists of fields and the written result indices. The row tag is the local constructor number.

None of these premises asks for equality with the direct solution. On the original components the proof obtains the sequence and carrier from the direct system. On every legal component the conclusion identifies the descriptor-corrected code with the public application and the decoding of the provisional expanded code with its decoding.

1. [Input induction](history/first_input.ml) follows the complete argument telescope of a first recursive field. It proves legality of each endpoint and equality of the written domain with the product of the loaded codes. [First fields](history/first_field.ml) and [constructor order](history/written_profiles.ml) identify every single observation, even if a later empty domain rules out all shapes. This part uses HOL Light's `ALL_EL`, `LIST_EQ`, `EL_MAP` and `EL_LIST_OF_SEQ`.
2. [Repacking](history/repacked.ml) uses `LH_WRITTEN_CHOICES` and `LH_MATCH_TUPLE` to recover the compact tuple in the current layout. [Written cases](history/written_cases.ml) now supply both directions required by `LH_PRIOR_PRESENTATION`. The old encoding need never equal the new one.
3. [`LH_POSITIVE_COPIES`](history/positive_copies.ml) joins the original and public sequences and applies `LH_RESTORE_DATA`. Its conclusion includes equality of the entire series on copies. [`LH_PUBLIC_AT`](history/restore_public.ml) transports legality from the predecessor to the comparison table. This lets the final theorem use the public call itself in the earlier laws.

The mixed history induction still has to transport these three laws from earlier blocks to the corresponding copies. [Section 9](#9-keep-the-positive-laws-for-the-next-block) derives the laws to keep at the current block.

### 8. Restore a predicate at the installed originals

[`LH_RESTORE_PREDICATE`](history/restore_predicate.ml) treats level zero. Fix a legal parameter walk. Let X be the generated truths on the originals. Take P to consist of exactly the legal copy coordinates where the public application has a proof. The theorem needs two facts about earlier predicates.

1. Every legal written constructor list for a copy proves its public result. The list must walk the fields in the comparison table and give the specified indices.
2. [`lh_copy_data`](nested/predicates.ml) holds at X and P. This includes the catalogue of prefixes and legal domains, the declaration order, and the replay of each earlier applicable rule, with evidence for every copied input. In particular a component with no possible index has no true public instance.

The conclusion gives equality with the public code at every legal index. It also identifies the whole generated set with the combination of X and P and gives simultaneous induction on that combination. This retains the auxiliary components needed for the next installation.

* [`LH_FROZEN_TRUTH`](history/frozen.ml) uses `LH_FREEZE_RIGHT` from Stage 7. With the originals fixed at their actual values the copy part of the joint least solution is the least copy solution. The [mathematical supplement](../docs/stage14-mathematics.md#a-shorter-proof-for-the-actual-installation) explains why this suffices even if a fixed argument refers to a different parameter tuple.
* [`LH_FILLED_WRITTEN`](history/predicate_fields.ml) takes a filled rule to a written field list. [`LH_PREDICATE_COPIES`](history/predicate_copies.ml) applies the introduction law, the earlier induction and the proposition code law. [`LH_LOADED_TRUTHS`](history/public_truths.ml) removes the fallback from the copy evidence. Every true fallback would need a last generating rule, and the result of any such rule is legal.
* [`LH_BOUND_PREFIX`](history/scoped.ml) checks that an unshifted subtree search can miss the parameter and accept a captured variable. The revised [lineage proof](nested/lineage.ml) uses the depth-aware test for arguments and the common marked exposure for inherited inputs. It still requires the actual earlier premise at the same indices. No change to source admission is involved.

### 9. Keep the positive laws for the next block

The input of [`LH_RETAIN_PUBLIC`](history/retain_public.ml) is the same as that of `LH_RESTORE_PUBLIC`. Its output gives an observation sequence and the three written laws in section 7 for **every** legal component in the comparison table. The original components now have exactly the kind of evidence a later block will require.

* [Direct cases](history/direct_cases.ml) use the fixed point equation to express a decoded value by a single generating rule. [Row conversion](history/retain_rows.ml) unpacks its written fields. Conversely, the encoding of the ordinary fields of a written list paired with its row number gives a legal shape. The recursive fields still occupy their places in the node.
* [Observation readback](history/retain_steps.ml) uses `LH_TRACK_SHOWS` and `LH_OBSERVE_STEP` at the current direct sequence. [`LH_RETAIN_POSITIVE`](history/retain_positive.ml) combines this with the two row directions. It requires the application law at the direct code in the chosen realization. The public proof discharges that law by restoration on legal indices.
* As a base case [`LH_RETAIN_UNNESTED`](history/no_copies.ml) uses just the size hypothesis, a live indexed predecessor, a checked installation with an empty private key list, a fitting parameter walk and positive level. It extracts its own renaming and proves the expanded list has exactly the original length. There is no legal copy coordinate, so no earlier family evidence is needed.

For example, one can now obtain the written laws for a positive list family with no nested dependencies. To use those laws for a later field of type `List T`, the remaining proof must specialize the parameters to `T`, match the old and copied constructors and move the laws to the later table. The current result covers the earlier block in its own comparison table.

### 10. Move a positive family law between blocks

[`LH_FAMILY_TRANSFER`](history/between_blocks.ml) starts with the earlier owner's law at the actual copy arguments and ends with both the copy equation and a reusable law for each newly declared original. The latter holds at every table agreeing with the public header scope. In particular it can be used when the next block has introduced new names.

Consider a family whose second constructor is numbered 1 locally. Its global row could be 6 when declared and 19 in a later expansion. The constructor tag in the node is still 1. Neither a private header number nor a global row is part of [`lh_local_laws`](history/local_laws.ml).

1. [Constructor meanings](history/meaning.ml) pair the first-field observation with the relation on actual field values and result indices. [Row lookup](history/local_cases.ml) uses the row existence and outline proofs in both directions. `LH_LOCAL_LAWS_EQ` identifies the resulting local law with the previous three written laws.
2. [Source recovery](history/block_sources.ml) finds an installation for every family listed in a history from the empty environment. [Earlier binders](history/earlier_binders.ml) follow from this evidence. [Component matching](history/paired_blocks.ml) recovers the actual earlier family, levels, arguments and expansion witness at every private coordinate. It uses freshness to distinguish siblings.
3. [`LH_COPY_MEANINGS`](history/copy_meanings.ml) applies the checked specialization to the entire constructor list. This includes empty tails and preserves the first observation even when a complete walk is impossible. [`LH_TRANSFER_COPIES`](history/transfer.ml) chooses sequences at the legal copies and discharges the expanded written premises of restoration.
4. [Original constructors](history/root_meanings.ml) and [agreement](history/stable_meanings.ml) remove the dependency on the expanded syntax. [Later meanings](history/later_meanings.ml) and [calls](history/later_calls.ml) give the original declaration number, numerical levels, actual argument values and header application at any agreeing extension. [`LH_PUBLISHED_LAWS`](history/between_blocks.ml) exports those laws.

The theorem still asks for the earlier owner's local law evaluated at the specialized assignment. The history induction must select the corresponding earlier checked instance, align the level substitution and parameter assignment, and transport index legality. The source recovery lemma alone supplies the binder check, not these semantic facts.

### 11. Construct predicate paths for matched fields

An earlier predicate rule is applied to a constructor and a choice of its ordinary fields. Its premises are indexed by a field number and a complete tuple of inputs to that field. To reuse its induction hypothesis we must show where each copied premise of the later rule comes from, with exactly the right indices.

* [Header marks](history/header_mark.ml) skip the fixed parameters, then record the indices. [Parameter application](history/parameter_marks.ml) proves the change of phase, including zero parameters. Given a [marked scope](history/marked_scope.ml), [endpoint](history/marked_end.ml) and [input](history/marked_inputs.ml) proofs construct the successful exposure from the checked source trace.
* [Route sampling](history/route_samples.ml) relates complete observations to precisely the compact dependent tuples. An empty input list has one empty tuple. An empty input domain has no complete tuple. The [two inductions](history/exposure_past.ml) on an exposure and its [decoration](history/route_past.ml) retain the domains as well as the input values.
* [Retracing](history/retrace_discovery.ml) constructs the undo witness from registered hits at any depth. [Child construction](history/marked_child.ml) compares the two exposures by their notes. It uses the shared route to give each successful later endpoint an earlier premise.
* [Field numbering](history/input_slot.ml) counts ordinary and recursive fields. Only the former advance the compact assignment. [Forward](history/slot_port.ml) and [reverse](history/port_slot.ml) lookup, [bounds](history/branch_bound.ml) and [rule decoding](history/prior_branch.ml) connect a branch to the actual earlier rule's premises. This keeps repeated fields distinct.
* [Matched inputs](history/matched_input.ml) and [predicate paths](history/predicate_paths.ml) prove the last clause of [rule replay](nested/earlier.ml) from a [match](history/route_match.ml) on each occupied copied field. The supplied-argument case needs no earlier port.

The field match is a hypothesis. Applying this to the installed blocks still requires constructing the two observers, proving agreement of the restored observations and identifying the earlier branch or the supplying argument. The theorem does not assume the desired inclusion of generated predicates.

### 12. Replay a predicate rule using the same field values

Take an applicable earlier rule. Its compact witness contains a row number and a tuple of ordinary fields. A later expansion may give that row a different number and change which fields count as ordinary. Reusing the old compact tuple would lose this distinction.

1. [Reading a branch](history/branch_trace.ml) recovers its checked input trace at the [assignment just before that field](history/before_field.ml). The full assignment includes preceding recursive values. The compact assignment omits them. [Route agreement](history/route_agreement.ml) lets the observer use the temporary table while the rule uses the predecessor. [Marked rows](history/marked_row.ml) and [installed branches](history/installed_branch.ml) construct the actual exposure at a chosen expanded field, given the marked scope.
2. A [predicate presentation](history/predicate_presentation.ml) records which written lists represent each compact rule. [Repacking](history/present_written.ml) proves it from the existing constructor comparison. [The installed presentation](history/installed_presentation.ml) holds at the mixture of the direct originals and public copies **before** assuming copy equality.
3. [Reading the earlier rule](history/applied_fields.ml) retains the original ordinary tuple and its field list. [Building the later rule](history/fields_apply.ml) uses the same list to form the later tuple, checks its output and supplies all the premises at the mixture.
4. [Matched replay](history/matched_replay.ml) now concludes the full `lh_replay_rules` property. Its row comparison must supply a corresponding written constructor and the field matches of section 11. The earlier presentation must be for the generated set of the earlier system.

The open comparison is about **occurrences**. A formal parameter may supply the head of an application while the earlier constructor supplies a fixed argument containing a family symbol. A mark for that application belongs to the complete specialized prefix. Treating the parameter variable alone as marked would also mark unrelated uses of that variable. Equality of the ordinary values of two fields does not imply equality of these observations.

### 13. Carry the predicate laws forward

A predicate has two useful descriptions. A later caller wants to know whether any original constructor has a legal list of fields giving the requested indices. The next nested block also needs to use induction on the earlier joint rule system, including its auxiliary families. Keep both.

* [Written cases](history/predicate_cases.ml) gives the equivalence between existence of a written row and membership in the generated system. [Retention](history/retain_predicate.ml) supplies the presentation at that generated set and identifies the public code at each legal coordinate with its characteristic proposition.
* [The local law](history/local_predicate.ml) expresses existence by the owner's constructor number. [Row conversion](history/predicate_rows.ml) identifies this with the expanded rule test. The same [application theorem](history/later_calls.ml) works at positive height and at zero. Its earlier positivity assumption was unused and has been removed from the proof and its statement check.
* [Export](history/predicate_export.ml) gives this local law at every agreeing later table. [Introductions](history/predicate_intros.ml) recovers the public introduction premise from the corresponding earlier local laws on copies. [Predicate transfer](history/predicate_transfer.ml) combines them with `lh_copy_data`. Its remaining hypotheses include the earlier law at the actual specialization and the catalogue and replay obligations of section 8.
* [Empty copy truths](history/no_true_copies.ml) permits an empty index domain at every copy number, including numbers outside the expansion. There is no replay obligation for an empty domain. [The base case](history/predicate_unnested.ml) derives all the retained conclusions directly for an installation with no private keys. This allows recursive and mutually recursive original predicates.

### Where the occurrence comparison stops

The missing part of section 12 is the comparison on a constructor field before and after parameter substitution. The difficult case in the [manuscript](../docs/Lean-interpretation.tex) is a prefix whose head comes from a formal parameter and whose argument contains an inherited occurrence. An argument supplied entirely by the caller has a separate proof. Knowing the ordinary value or relabelling all uses of a parameter does not handle this mixed case.

Here is a small diagnostic checked in the live HOL Light session. With empty records on the variables, a formal head has no requests to answer, regardless of what its argument contains. A completed unmasked marker has a stop record. This rules out an induction that equates those two observations on every subterm. It says nothing about whether that subterm can become the successful endpoint of an accepted earlier field. The latter restriction is essential.

```ocaml
let check_formal_head = prove
 (`!k:num->A->bool w r N J G d i t b js v.
    ~N v ==>
    ~(lh_notes k w r N J G d (\j. {}) (lh_apply (lh_var i) t) =
       lh_marker k N b js v 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\s:A lh_note->bool. lh_stop b js IN s`) THEN
  ASM_REWRITE_TAC[LH_NOTES; LH_ASK; LH_MARKER; LH_MASK;
                  IN_ELIM_THM; NOT_IN_EMPTY; IN_SING] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[NOT_IN_EMPTY; IN_ELIM_THM]);;
```

### 14. Track selected prefixes through substitution

[The relation](history/residual.ml) keeps the original expression on the left. On the right one may replace an application at depth n by a fresh constant if it is exactly an n-fold weakening of an allowed prefix. Two identical subterms may make different choices. Original typing is used only on the left.

* [Scope](history/paint_scope.ml) and [substitution](history/paint_sub.ml) transport the choices through renaming, lifting and plugging. The substitution has to preserve the parameter tail. [Value preservation](history/paint_value.ml) requires every permitted prefix to have the ghost's ordinary value at the base assignment.
* [Spine decomposition](history/paint_spine.ml) and [readback](history/paint_read.ml) isolate an actual cut on the spine when the head initially has no records. [Endpoint recovery](history/paint_endpoint.ml) assumes a policy on allowed prefixes of **this** call. It returns a witness for that policy, the tag and the interpreted indices. It cannot establish ownership from equality of values.
* [Three tests and lemmas](history/paint_cases.ml) exclude a clean endpoint, validate the painted β-step from the raw semantic premises and distinguish the formal application from the untouched formal variable. The mixed example tests observation algebra. It does not assert that this expression in isolation is an accepted field.

The paired scan must still produce the relation, prove the prefix policy and carry it along every allowed head step, with observer tables from the preceding history. See the [replacement argument](../docs/marked-occurrences.md).

### 15. State exactly which earlier input is needed

[Stage 12](nested/origins.ml) now consumes the exact origin disjunction in the [declaration step](nested/declarations.ml). [LH_MATCHED_ORIGINS](history/matched_origins.ml) keeps the matched written row and asks for that disjunction for each actual sample. [LH_POSITION_ORIGIN](history/position_origin.ml) transfers this to every occupied port. A function claiming to paint two unspecified paths is absent from this interface. The [old trace construction](history/matched_replay.ml) is retained as a sufficient method. Both routes still need a producer from the history.

[The catalogue tail](history/catalogue_tail.ml) covers indices outside the expanded list. The copy test includes them. Give them empty domains and prefix `g (var 0)` with a fresh head. This supplies the syntactic shape even for empty domains and cannot create another match if the actual specialization excludes g. Choose g outside the finite support of every possible old output specialization and avoid choosing an arbitrary valid prefix for the tail.

### 16. Make the global premise visible

[lh_preserves_history](history/prefix_invariant.ml) specifies exactly what a local proof must supply. The proof predicate sees the prefix, its environment and current values. Each step proves it again on the extended prefix. Nonordinary steps must also give the public extension laws. Ordinary steps still have to retain the additional information. [LH_INVARIANT_RUN](history/prefix_invariant.ml) derives `lh_remaining` by list induction, using `LH_MIXED_STEP` to produce the next live indexed state.

[LH_HISTORY_INTERFACE](history/interface.ml) fixes the handler before the history, uses the concrete source catalogue, extracts a list before choosing raw values, and concludes realization, all typed equalities and prefix agreement in the same model. It assumes a preservation proof for each raw table and ceiling. This is **conditional**. The needed next theorem must exhibit a concrete handler and prove preservation. Passing a witness for this condition through admission, the postulate test or a final theorem would leave the construction incomplete.

## Tests and remaining work

| Test | Checked result |
|---|---|
| [Dependent postulates](history/tests.ml) | At ceiling two, `T : Sort 1` and `t : T` are admitted. The test is exactly membership of the first value in class one and membership of the second in the decoding of that first value. |
| [False proposition](history/examples.ml) | At ceiling one, `P : Prop` followed by `p : P` passes the syntactic checks. Choosing false for `P` passes the first test and leaves no possible value for `p`. |
| [Different level assignments](history/tests.ml) | A declaration checked at level zero can be called at zero by a caller whose first parameter is one. A reference at one has no grant. Its table entry remains the default. |
| [Four declarations](history/demo.ml) | The original stage 6 history yields its exact finite records. The open and opaque definitions compute to the supplied proposition. The theorem evaluates to the proof point. Only the first value needs an axiom check. |

The checkpoints below select the earlier level grant, recover the legal parameters and indices, and finish the positive induction. For predicates, use those inputs in section 13. Use the catalogue below, establish the occurrence comparison above, and retain the resulting predicate presentation in the history invariant. Then install the constructors, projections, whole peer groups and designated operations. The final mixed statement must discharge `lh_remaining` for a specific construction with the pinned `lh_catalog`. See the [remaining steps](../docs/formalization-plan.md#progress-and-order-of-the-remaining-proofs).

The [independent-program interface](history/interface.ml) derives conditional soundness directly for any checked grant program. It fixes one program before the raw table and all judgments. The earlier scheduled interface follows by extraction. In the foreign-level example `LH_FOREIGN_SCHEDULE` rules out every schedule giving exactly the one-grant record when the caller sets its first parameter to one. This is a result about an exact record. It says nothing about adding a further checked grant.

The [history interface audit](checks/stage14_interface.ml) adds four lemmas and one definition. At that checkpoint Stage 14 listed 463 lemmas and 103 definitions across thirteen inventories. The cumulative batch also checks the typed mask change in Stages 11 and 13. Older interactive sessions have different logical definitions and must be restarted before continuing.

## Selecting an earlier instance

The [selection proofs](history/selection.ml) fix one supporting ceiling by choice on the preceding environment and the transaction record. A supporting assignment must pass the complete transaction at that ceiling and generate a grant vector actually in the record. `LH_HISTORY_SELECTION` recovers this evidence from any issued key. The freshness proof rules out a spurious key hidden in the public items. Every signature of the same arity receives its key from that vector.

The choice of assignment uses the entire numerical tuple, with no argument for the name, caller, proof, or later ceiling. If several grant vectors agree on a shorter tuple, any one that witnesses it suffices. The [manuscript](../docs/Lean-interpretation.tex#L4789) and the implementation use HOL choice for each tuple. This is separate from first-occurrence ordering in source discovery. `LH_SELECT_RESTRICT` proves selecting the base directly or via the selected peer gives the identical assignment. `LH_SELECT_SCOPED` gives evaluation agreement on base-scoped terms. `LH_PEER_BASE` recovers the actual base installation and the peer check at their respective assignments. The two witnesses need only agree on the block variables. `LH_SELECT_FOREIGN` exercises the single zero grant which excluded the earlier schedule.

This supplies the numerical choice needed by a handler. The block handler below uses that choice to publish the family headers. The [selection audit](checks/stage14_selection.ml) adds 13 lemmas and three definitions. The fresh batch log is `.local/hol-replay.hBEPM76R.log`.

## Recovering the earlier parameters

The [supplied walk](history/supplied_walk.ml) relates a syntactic spine to a sequence of semantic values in a stored telescope. The stored telescope is scoped and supported at the original key. Arguments are evaluated in the caller's table and can mention later names. Each step uses substitution under the remaining binders. The reverse direction constructs the residual term from the walk. There is no need to complete a partial application.

[Applying K.52](history/k52_walk.ml) obtains such a walk from a checked application once its earlier header has been identified. Alignment gives the same parameter values at the shared telescope. For every candidate list of indices, legality in the specialized telescope is equivalent to legality in the earlier one. If there are no legal indices this comparison still holds. No index list is chosen to prove the parameter walk.

The [supply audit](checks/stage14_supply.ml) adds 12 lemmas. The clean batch log is `.local/hol-replay.TvyAgln1.log`. The following checkpoint identifies the header and its grant.

## Locating the earlier block

1. [Locate the record](history/locate_block.ml). Split the finite history before the record that contributed the block. Check all four transaction forms and exclude extra grant rows as sources of block metadata.
2. [Identify its signature](history/block_signature.ml). Freshness excludes a declaration from an older transaction, a constructor of this block or one of its peers. Later transactions and the new temporary headers preserve the lookup. The checked key therefore comes from this record.
3. [Select the installation](history/owner_origin.ml). Nonemptiness supplies a sibling even when all index domains are empty. The numerical tuple selects an installation of the whole earlier block. Its validating ceiling can differ from the caller's.
4. [Recover the shared values](history/owner_walks.ml). Determinism of the walk and alignment put every original and every private component at the same parameter values. K.52 compares the domains of all public siblings.
5. [Apply this to a later installation](history/specialized_owner.ml). `LH_INSTALLED_OWNER` evaluates the arguments in the temporary public table. It returns the actual earlier prefix and its table. It assumes `lh_remaining` for the already constructed prefix, which is an induction hypothesis. It makes no assumption about realization of the new block.

The [owner audit](checks/stage14_owner.ml) adds 22 lemmas and one definition. The clean batch log is `.local/hol-replay.L2SYeahj.log`. This identifies legal inputs. Reusing the earlier laws at those inputs still requires comparing constructor meanings and showing that publication preserves the earlier table on the relevant names.

## Publishing the selected headers

The [block handler](history/publish_roots.ml) now computes the public family header at each issued key. `lh_with_roots k next` uses the earlier table, the transaction and the numerical tuple to select the validating levels and ceiling. It delegates the other symbols to `next`. [Prefix readiness](history/prefix_ready.ml) abbreviates the existing size, program, raw-input and earlier extension hypotheses. `LH_HISTORY_ROOT` uses prefix agreement to recover the selected header table on all names needed at the later call.

For constructors, [scope](history/scoped_meanings.ml) and [agreement at actual arguments](history/owner_coordinates.ml) identify the constructor meanings in the later comparison table. The proof checks the first field's domain before extending a walk. Otherwise an empty later domain could hide a mismatch in the label. [The call lemma](history/data_call.ml) combines these identities with the laws of the earlier installation when those are available.

The [issued header audit](checks/stage14_issued.ml) adds 19 lemmas and five definitions. The batch log is `.local/hol-replay.mNDGAdku.log`. Constructors, projections, peers, designations and builtins still require implementations and proofs of extension.

## Positive families over a history

[The induction](history/history_positive.ml) is on the length of the preceding program. For each block checked after that program, `LH_HISTORY_POSITIVE` proves the local positive-family laws for every legal parameter list and every legal index, at every table agreeing on the earlier public vocabulary. No prior family law is assumed. The proof works for any implementation of the other operations for which the **preceding** program is ready.

* [Earlier calls](history/earlier_data.ml) invoke the induction hypothesis strictly before the record which introduced the copied family. The arguments can use the new public headers.
* [The copied laws](history/history_copy_laws.ml) use the expanded component's actual position to identify its sibling, the checked key and the legal index list. The field comparison includes uninhabited domains.
* `LH_POSITIVE_RESTORED` gives equality of the direct descriptor and the public application on every legal component of positive height. It also exports the original laws, with no occurrence or observer premise.

The remaining history task is to prove readiness for the full handler by supplying the other operations and proving their extension laws. The [positive history audit](checks/stage14_positive_history.ml) adds eight lemmas and one definition. The cumulative log is `.local/hol-replay.NASR01if.log`.

## Predicate catalogue and declaration order

The [discovery proof](history/discovered_prefix.ml) traces every key to a visit where the absence test failed. The empty argument list always passes that test, so each real copied prefix has at least one argument. This argument works even when its index domain is empty.

[The earlier header](history/header_to_prop.ml) supplies a typed function at each application on the way to a proposition. [The earlier path](history/earlier_path.ml) uses the selected levels, the shared walk and the actual comparison table to do this for each legal extension by indices. [The catalogue](history/history_catalogue.ml) takes exactly those legal index lists as its domains. `LH_HISTORY_CATALOGUE` proves the completion condition for every cut of the public prefix. Numeric positions past the expanded list receive empty domains and a spare head. Substitution on a registered call never changes its head to this spare one.

[Declaration ranks](history/record_rank.ml) start at one, agree within each earlier group and give zero to unused numbers. The current names receive the next rank, including names appearing in caller arguments. `LH_CALL_RANK_CUT` constructs the finite list comprising the group and later names. Every name outside the list has lower rank, and all names already in scope before the earlier record lie outside the list.

The [catalogue audit](checks/stage14_catalogue.ml) adds 24 lemmas and eight definitions. The cumulative log is `.local/hol-replay.XRdEc6ws.log`. The catalogue and rank conditions do not establish the occurrence argument required by `lh_prior_blocks`.

## Following one selected target

Fix the component that the later branch reaches. The [selected scope](history/marked_scope.ml) asks for a marker and clearance only there. It retains the general observation law and the product test. [Endpoint inversion](history/marked_end.ml) and [the installed row](history/installed_branch.ml) now work with this weaker hypothesis. The previous all-component results follow by specialization.

[LH_SELECTED_SAMPLE](history/selected_sample.ml) starts with a legal shape, matching field values and a sample in the actual branch. It returns the written assumption field, the input values encoded by that sample and a route with the domain codes, selected label and interpreted indices. An empty domain creates no request. The theorem takes the observer hypotheses as inputs. We still need to construct compatible observers and follow that request back to the earlier witness.

The [selected-target audit](checks/stage14_selected.ml) adds six lemmas and one definition. The cumulative log is `.local/hol-replay.AFBW29H5.log`.

## Moving a selected prefix out of a field

An earlier field may have several local binders above the parameters. [Scope reflection](history/cut_scope.ml) shows that if the specialized term is a weakening by that depth, the written term already avoids every intervening variable. Subtracting the depth gives a parameter-scoped term with the exact specialization. `LH_CUT_REJECT_BOUND` tests the boundary by applying a term to the last intervening variable.

[Expansion](history/scan_scope.ml) preserves the upper bound on free indices and introduces no new intervening variable. For a written term already aligned to a certified later hit outside the supplied case, `LH_ALIGNED_CUT` lowers both the term and its expansion and proves that the written specialization template contains an inherited name. These are statements about the isolated prefix. Applying the result inside a longer application requires a separate proof that the scan respects the boundary.

The [scope audit](checks/stage14_cuts.ml) adds 19 lemmas. The cumulative log is `.local/hol-replay.pkME984X.log`.

## Recovering a boundary in a longer application

Suppose the later written term consists of a recorded prefix followed by any number of arguments. [Pulling the prefix back](history/written_boundary.ml) accounts for a formal that supplies a family head and some arguments. If substitution already supplies the whole prefix, the formal itself witnesses `lh_from_args`. Otherwise the earlier written term has an exact split. Substituting the earlier suffix gives the later suffix, argument by argument.

[Registration](history/registered_arity.ml) uses the rank of the family name to identify its unique introducing transaction. Any registration of the head in an earlier prefix has the parameter count of the later hit. This makes [the earlier scan](history/scan_boundary.ml) factor at that boundary even if it replaces the public head by a private one.

[LH_DISCOVERY_CUT](history/discovery_cut.ml) takes the later discovery and a scoped earlier written term whose specialization has the indicated outer call. Outside the supplied case, with a nonempty earlier parameter context, the earlier expansion has a parameter-scoped application that can be marked as a unit. The trailing arguments can be painted independently. The theorem is local to the indicated spine. It leaves the choice of allowed cuts, the whole-field traversal and the observer comparison open.

The [boundary audit](checks/stage14_boundary.ml) adds 26 lemmas. The cumulative log is `.local/hol-replay.60QtmVa7.log`. The separate application replay in `.local/size-audit.mbV36zwH.log` reports the three stock axioms plus `LEAN_SIZES_AX`. History preservation is still a premise.

## Evidence for the selected prefix

The [prefix list lemma](history/prefix_hits.ml) carries hit equations from an application to its operator. It applies even if the full scan later replaces the outer application. [LH_CUT_VALUE](history/cut_value.ml) evaluates the earlier replacement with a shifted assignment, then transfers only the written term across the two public tables. It needs the earlier hit equations and table agreement on the symbols read. It does not require a legal value for each intervening binder.

[LH_CUT_CONTENT](history/cut_content.ml) uses the earlier inverse equations. If the expansion had no private name, undoing it would leave it unchanged. In the temporary signature the only added symbols are the original headers. A projection label comes from the predecessor. Thus the expanded cut still contains an original or private name, given the stated support, freshness and rank conditions.

[The wrapper test](history/wrapper_trace.ml) scans `K (K J) (K J)` with one fixed parameter. Both inner hits are recorded. The outer replacement erases the first and keeps the second. Removing the last argument leaves a discovery for `K J` with no surviving occurrence. This tests the source scanner alone. No admitted block is claimed.

The [evidence audit](checks/stage14_evidence.ml) adds 16 lemmas. The cumulative log is `.local/hol-replay.oI4PYkcc.log`. The separate application log is `.local/size-audit.LFSlV2eN.log`.

## Keeping observations by position

The [duplicate test](history/paint_duplicate.ml) checks the following substitution. Write `x = p t`. Start with `c (z t) (p t)` and mark the second argument by replacing it with a fresh name `g`. Substitute `p` for `z`. The original becomes `c x x`, and its marked counterpart becomes `c x g`. Only one occurrence was selected before substitution.

* `LH_DUPLICATE_PLUG` checks the syntax. `LH_DUPLICATE_TEST` exhibits equal ordinary values and distinct observations. A function on the raw syntax must return the same result both times it sees `x`. It cannot give the required pair of observations. These are local tests, with no claim of an admitted declaration.
* `LH_POSITION_TEST` gives both correct answers when the constructor stores the observations in separate slots. The last field is at de Bruijn index zero.
* [LH_PAINT_OPEN](history/paint_open.ml) opens a scoped row with two lists related position by position. The unused substitution tail can preserve all parameter variables because none of its entries occurs in the row.
* [LH_PAINT_ROW](history/paint_row.ml) uses the values of the original arguments and the observations of the chosen replacements. [LH_PAINT_READ](history/paint_instructions.ml) verifies the ordinary row calculation given that constructor record. `LH_PAINT_PROJECT` handles projection given its record and the ordinary projection equation. `LH_PAINT_LET` preserves the chosen replacements through a local let.

### What still blocks the earlier path

The [installed peer law](nested/instructions.ml) gives a response at a typed source site. The marked site can contain the fresh name, which has no source declaration. The duplicate test also rules out representing the marked vector by changing the observations of the original terms uniformly. This is where the attempted direct use of that law stops.

The [implementation guide](../docs/stage14-construction.md) splits the missing proof into scoped restriction, clearance, argument order, construction of a pure bank, and responses on admissible slots for actual peer, projection and quotient sites. The typed observer and the residual actions are two applications of those stronger equations. [LH_PEER_TABLES](nested/peertables.ml) is the general fixed point lemma to use. [LH_SIMULTANEOUS_PEERS](nested/dispatch.ml) illustrates the restricted case with one level assignment. Keep the ordinary installation facts and reconstruct the proof-only observations when needed. The [inventory](../docs/proof-obligations.md) leaves those uses open.

In parallel, the outer-hit lemma must be used throughout both field scans, at binders and surviving suffixes, with the endpoint policy from [section 14](#14-track-selected-prefixes-through-substitution). The goal remains the exact earlier input of [section 15](#15-state-exactly-which-earlier-input-is-needed), with the same witness and values.

The [position audit](checks/stage14_positions.ml) adds 16 lemmas. The cumulative log is `.local/hol-replay.dhX9gGb6.log`. The separate application log is `.local/size-audit.Njl7VMMR.log`.

### Architecture review after the position checkpoint

[Appendix A](../docs/Lean-interpretation.pdf#page=88) and the [implementation guide](../docs/stage14-construction.md) specify the next proofs. The new contract is a masked response on independent argument slots at fixed legal values. Its diagonal instance supplies the typed theorem. Its use on the painted inputs supplies the residual step. No new hypothesis enters admission.

A fresh `bash scripts/review.sh` run passed through the position checkpoint in `.local/hol-replay.3xqNSjQd.log`. The revised inventory has 106 entries, 59 audited local theorems and 47 open obligations across the project. Splitting 16 tasks out of larger obligations did not change any proof, theorem audit or replay input. The generic run has the three stock axioms with `oc_sizes k` explicit. The earlier separate application log above has the same replay fingerprint and matching audit source, and records `LEAN_SIZES_AX` as the fourth axiom. The [finite diagnostics](../scripts/check-stage14-examples.py) also passed. Neither audit proves the proposed observer or the full history theorem.

## Reading the two-index row

[Stack reading](history/stack_read.ml) drops the major and indices from both stacks. The equality holds even beyond the last argument, with the original default. `LH_STACK_METHOD` locates any global method after the motives. `LH_STACK_PAINT` connects the resulting reader to the open row. A separate empty-field test includes the final mask.

[The first example](history/two_indices.ml) computes the actual generated body, applies the second selector and reads one constructor record. `LH_TWO_INDEX_READ` allows an arbitrary motive expression, arbitrary major value, repeated ordinary index and independent index observations. In `LH_TWO_INDEX_TEST` the two field expressions have equal ordinary values, but only the second has the end record. The same row with a numeral-valued method yields no record. These tests exercise the reader before the final mask. The constant ordinary table used for the separating test gives no installation or typing guarantee.

The [slot audit](checks/stage14_slots.ml) checks 15 lemmas and five definitions. The cumulative replay log is `.local/hol-replay.XAB3CnsJ.log`.

## Admitting the two-index block

The [derivation tactic](history/example_derivations.ml) constructs finite premise lists for `LH_INTRO` and `LH_EQ_INTRO`. It computes local weakenings and substitutions with the syntax library. It keeps the written product universes and explicitly converts between equivalent sorts. This tactic covers the monomorphic fragment used by the test. Every successful call returns a HOL proof.

[Family checks](history/two_families.ml) establish the two applications of the permitted header, constructor size and formation, discovery with no prior blocks and positivity. The compact context retains both plain fields. Each of the two result variables is checked in the compact and full contexts.

[Admission](history/two_admission.ml) uses the generated telescope and row as the stored presentation. The rule still requires formation, alignment and row typing in the appropriate temporary environments. `LH_TWO_ADMITTED` starts at the empty history at ceiling 3 for **every** assignment. `LH_TWO_ISSUED` identifies the group, peer signature and grant. No catalogue extension, new postulate or certificate premise is used. Admission alone gives no semantic response equation.

The [admission audit](checks/stage14_admission.ml) checks nine lemmas and four definitions. The cumulative replay log is `.local/hol-replay.QnmMORDU.log`.

## Applying the installed group

[Curried observers](history/curry_asks.ml) consume independent admissible observations in written order. [The constructor](history/slot_build.ml) drops parameters and builds an indexed record. [Ordinary peers](history/slot_peer.ml) take the union over permitted public tags. `LH_READ_TAG` excludes every other tag. `LH_SLOT_PEER_CALL` gives the response before the result mask. It takes component and row information as arguments.

[The two-index observer](history/two_calls.ml) uses the simultaneous table theorem with the actual constructor and peer entries. The fixed point is pure. `LH_TWO_INSTALLED_CALL` checks the expression through `lh_notes`, using the issued group and the generated row. `LH_TWO_MARKED_CALL` instantiates the inputs by two local variables with the same ordinary value. `LH_TWO_INDEPENDENT_CALL` separates the two index slots from the two fields, giving the marker only to the second field. The marker is external input. No global observation entry supplies it.

This is a single-block observation test with the mask constantly false. The ordinary table is arbitrary. The proof concerns the observer and does not derive a typing judgment for the test call or construct the ordinary history model. The peer telescope and computation rule themselves are source checked in the preceding checkpoint.

The [call audit](checks/stage14_calls.ml) checks 22 lemmas and seven definitions. The cumulative replay log is `.local/hol-replay.gU7tJV1U.log`.

## Ordinary entries for registered groups

[Component tags](history/component_tags.ml) traces a registered owner back to its own fresh block. Two auxiliary views can share an owner. The lookup therefore fixes the component first. Within that component, the public constructor name selects a unique row, even when the expanded block renamed private constructors.

[Ordinary dispatch](history/ordinary_entry.ml) uses the numerical tuple of the peer. Its supplied assignment agrees everywhere with the evaluation of the caller's actuals, since both take value zero past the end. `LH_HISTORY_ROW_STACK` proves the raw observer response for every group of a checked program and every admissible constructor record at the specified arities. It includes auxiliary components. The caller must still supply the correct entry and establish admissibility and clearance. Direct dispatch remains separate.

[Observer support](history/observer_support.ml) permits both tables and the projection tags to vary outside the read symbols. It compares every input of a lambda by using a common substitution that removes the irrelevant locals. [Row defaults](history/row_defaults.ml) counts binders directly from the row judgment and proves agreement with `lh_peer_program` on the diagonal.

The [row stack audit](checks/stage14_row_stack.ml) checks 18 lemmas and four definitions. The cumulative replay log is `.local/hol-replay.ojOkrxLG.log`.

## Support in the public vocabulary

[Generated signatures](history/generated_layer.ml) are formed in the actual environment used to check a pack. The temporary peer layer can therefore be prepared from those formation derivations. Its new symbols are exactly the granted peer names. The stored types may differ syntactically. Their peer names and numerical tuples suffice for inclusion of the read symbols. [Row support](history/row_support.ml) gives both scope bounds and the vocabulary immediately after the introducing record. This step never imports the private expanded family keys.

[Transparent bodies](history/delta_support.ml) are closed by their introducing transactions. The declared key supplies the read condition through the export invariant. [Byte expansions](history/byte_support.ml) use the earlier Nat designation forced by the ofNat scheme. Character lists are supported for every scalar list, covering the total selector on invalid input as well.

[The combined theorem](history/note_support.ml) keeps both the introduction and final vocabularies for the rows. It assumes a checked program. The general source coverage theorem remains separate. The row stack proof now uses the existing `LH_RESOLVE_LEVELS` through the more specific `LH_ROW_ASSIGNMENT`.

The [support audit](checks/stage14_note_support.ml) checks 22 lemmas. The cumulative replay `.local/hol-replay.vPlP0joB.log` and application audit `.local/size-audit.oi7tbRD0.log` have the same proof fingerprint. The generic session uses the three stock axioms. The separate application adds `LEAN_SIZES_AX` and retains history preservation as a premise.

## 14b checkpoint — ordinary constructor action

[Spine masks](history/spine_masks.ml) proves that every proper function prefix of a typed application avoids a mask confined to nonproof data nodes. `LH_PREFIX_ASKS` computes the masked action on this application, leaving only the mask on the last result. [Ordinary calls](history/ordinary_calls.ml) specializes this to constructor and peer entries and extracts equality of the two ordinary values from a legal iota site.

[Ordinary action](history/ordinary_action.ml) proves `LH_ORDINARY_ACTION` for an explicit constructor with an unmasked major, under the two entry equations, checked program, generated row scope, realization and fitting admissible inputs. The proof reads the field records, recovers the instantiated row and removes the last mask by admissibility of the reduct. This is the diagonal instance. Independent positions and the other dispatch modes remain open.

The [audit](checks/stage14_ordinary_action.ml) covers 11 lemmas. Cumulative log `.local/hol-replay.UQJbXjbu.log` and separate application log `.local/size-audit.uAthkFh0.log` check the generic and size-axiom sessions respectively.

## 14b checkpoint — separating the numerical mask

[Designation history](history/numeral_source.ml) inverts the transactions that could have added Nat or Bool. Both require a closed singleton block of height one. [Closed carriers](history/closed_carrier.ml) uses its backing row to recover the empty tuple grant. The public value at that grant satisfies the positive family laws by `LH_RECORDED_ROOT` and `LH_HISTORY_POSITIVE`. The argument does not assume the value of any constructor or the completeness of the primitive implementation.

[The role mask](history/role_mask.ml) guards Nat and Bool separately. `LH_HISTORY_CLEARANCE` proves that every masked value is a nonproof node and that a different family owner stays visible even when its nodes have the same tag. [Terminal cases](history/terminal_clear.ml) handles type codes, quotient introduction including level zero, and every prefix immediately before a typed final argument. Applying this at private headers still requires the legal parameter walk or other membership witness.

The [audit](checks/stage14_clearance.ml) covers 12 lemmas and two definitions. Cumulative log `.local/hol-replay.A8janyRS.log` and separate application log `.local/size-audit.cxFdpEgX.log` check both axiom inventories.

## 14b checkpoint — quotient positions and typed calls

[Independent quotient calls](history/quotient_slots.ml) uses the existing `LH_Q_CALL` and `LH_QUOTIENT_ROW`. Two occurrences of a carrier or relation can carry different observations. The constructor retains its representative. Both eliminators read the method and the representative, skipping the respect proof in the lift case. The equality retains the final mask. Purity holds for the entire curried bank.

[Major clearance](history/quotient_clear.ml) obtains the actual arguments of a legal constructor from `lh_q_domains` and the supplied prefix, including a collapsed quotient. [The typed observer](history/quotient_observer.ml) proves `LH_Q_BANK_OBSERVERS` assuming the equations for registered keys in a non-template signature. It inverts the two shapes of the eliminator and uses the typed final argument to prove clearance before the major. This gives the input expected by `LH_PRIMITIVE_WATCH`. Constructing the common bank and proving the ordinary quotient domains remain separate obligations.

The [audit](checks/stage14_quotient_slots.ml) checks nine lemmas and one definition. Cumulative log `.local/hol-replay.KgAhJw3G.log` and separate application log `.local/size-audit.ABqrIqjs.log` cover both axiom inventories.

## 14b checkpoint — direct entries and the mixed fixed point

[Direct records](history/direct_records.ml) defines field evidence for direct dispatch. For K and decoded numbers this is empty. Structures select from the major and mask each projection at its ordinary value. `LH_DIRECT_RESTORE` recovers the exact position vector on every explicit constructor with admissible field slots. [Direct entries](history/direct_entry.ml) take a field function and a row function on the ordinary major. `LH_DIRECT_CALL` discards the major and index slots, then runs the selected row on the shared tail and new fields.

[Instruction laws](history/instructions.ml) establishes finite dependence and purity for ordinary and direct peers, constructors, quotients and arbitrary terms with a per-key assignment. [Mixed bank](history/mixed_bank.ml) applies `LH_PEER_TABLES` to a partial function from symbols to such instructions. Missing keys receive empty records. This works for an infinite registry, in particular for every byte list. The registry's single-valuedness and its legal choice of dispatch mode are separate requirements.

The [audit](checks/stage14_mixed_bank.ml) checks 18 lemmas and five definitions. Cumulative log `.local/hol-replay.pQBoviyp.log` and separate application log `.local/size-audit.HQX0biNK.log` cover both axiom inventories.

## 14b checkpoint — public observer table from a checked history

[Entry names](history/entry_names.ml) and [freshness](history/entry_freshness.ml) prove that only one item reserves any given public name. A block reserves family and constructor names, a group reserves its peer list, and a transparent definition reserves its own name. Only the three quotient instructions reserve names through roles. An arithmetic builtin may be transparent, so counting its role as well would lose distinctness. Grants issue keys without adding a second instruction.

[Table routes](history/table_routes.ml) separates global keys from bytes. [Block lookup](history/block_instruction.ml) recovers the unique constructor and peer positions. [Issued notes](history/issued_notes.ml) gives family headers empty records and defines the public equations at all numerical tuples. The defaults on unused tuples do not confer source grants.

[The public bank](history/public_bank.ml) proves `LH_HISTORY_NOTE_BANK` for any policy chosen before solving the equations. A policy is a function of the group, component and numerical tuple. It chooses ordinary or direct dispatch and, in the direct case, the projection flag, tag, field decoder and generated row. The theorem provides one pure table including all constructors, peers, registered quotient operations, transparent bodies and byte expansions. The caller may vary its level assignment and local context. Each use of a transparent body requires the actual declaration.

**Remaining dispatch proof.** The theorem proves existence of the table for any such policy. A correct policy still has to be chosen for all legal sites at once. In particular, explicit structure calls can lack the source premises for projection beta. Use the installed constructor node law and `lh_projection_table` in that case. Plain realization alone supplies neither representation fact. For a reconstructed major use the actual projection terms. A separate obligation tracks this distinction before the residual argument.

The [audit](checks/stage14_public_bank.ml) covers 31 lemmas and nine definitions. Cumulative replay `.local/hol-replay.uwSInHQ3.log` and application audit `.local/size-audit.J7cDo4Jz.log` check the stock and size-axiom sessions.

## 14b checkpoint — deciding the mode and decoding the major

[Public nodes](history/public_node.ml) recovers the unique owner, constructor ordinal and field vector of a represented node. `LH_NODE_ROW_AT` looks up the global generated row by the local ordinal. [The height calculation](history/dispatch_height.ml) evaluates the original owner's height at the numerical peer tuple and proves that either written level vector gives that result. `LH_MAJOR_MODE_AT` covers every nonexplicit source major in a registered signature with the given nominal view.

[The policy](history/public_policy.ml) selects K, eligible structure, numerical owner or ordinary reading. It uses the selected specialized row's shapes for the structure test. For reconstruction the projection vectors compute directly, with each observation masked at the corresponding ordinary field. For an explicit structure `LH_PROJECT_EXPLICIT` recovers the field values from a valid public node and the projection equation.

[Base shape](history/base_shape.ml) and [masked fields](history/masked_fields.ml) recover the two actual constructor shapes through the transaction and the original positive family laws. Every field of a masked value is masked. This works for Bool before Nat and does not require an installed arithmetic operation. The earlier numerical and closed-carrier proofs now share their transaction and lookup tactics with these stronger results.

**Representation still required.** Extracting a node from carrier membership yields *some* ordinal and field vector. To apply `LH_NODE_ROW_AT` to a supplied explicit constructor one needs its written ordinal and actual fields. The installer has to retain that equation at all permitted calls and transport it to temporary signatures. A membership proof on its own does not identify the generating call.

The [policy audit](checks/stage14_dispatch_policy.ml) checks 26 lemmas and 11 definitions. The cumulative log is `.local/hol-replay.jFZh9Red.log` and the size application log is `.local/size-audit.ZO8mslBZ.log`.

## 14b checkpoint — from constructor calls to represented rows

[Source dimensions](history/source_dimensions.ml) proves that the view stored in each checked group is either the original family or a specialization of it. The public constructor at the same ordinal has the same name and field count. The index counts agree too. These facts cover auxiliary components. The privately renamed expansion is a separate list.

[Represented rows](history/represented_rows.ml) gives the exact constructor identity in a concrete positive system, and the proof point for a predicate. `LH_DIRECT_PUBLIC_NODE` takes the applicable shape, its row number, its output and the stored ordinary fields. It identifies the ordinal of the constructor within the owner's list. This ordinal survives a change of global method position.

`lh_installed_nodes` states what must hold of a supplied public constructor. Given this law, `LH_INSTALLED_ROW` handles an arbitrary registered copy. `LH_SITE_NODE` derives the law's input conditions from an actual source site in a realization. It concludes an equation for the **constructor expression**. The source can also have a distinct major, in which case one still needs the K or reconstruction branch.

[Transport](history/transport_nodes.ml) proves the lookup step for temporary signatures and later histories with unchanged keys outside template mode. Keep the new table fixed throughout. The argument terms may read new names. Applying this theorem requires the public equation at that same table.

**Open installation step.** The existing peer theorem hides the function which built a node. Membership in the carrier of a two-constructor enumeration admits either ordinal. It cannot determine which constructor was called. Establish the [retained equation](../docs/stage14-construction.md#retaining-the-constructor-equation) in the concrete constructor installation before hiding the witnesses. The inventory records this as `nodeInstall`. No source admission test, axiom or final theorem premise was added.

The [audit](checks/stage14_represented_rows.ml) covers 15 lemmas and two definitions. The cumulative replay log is `.local/hol-replay.etRVgt8b.log` and the separate size application log is `.local/size-audit.d7UxGnCp.log`.

## 14b checkpoint — the selected two-index header

[Archive and restoration](history/two_roots.ml) uses a single checked record. Recover all three grants, select the base assignment and ceiling, and apply positive restoration on the empty prefix. At any two proposition codes the only possible vector of fields is the pair itself. The [constructor reader](history/constructor_values.ml) reads the nominal label from the result code even when no constructor has yet been supplied. The carrier here is exactly the singleton containing that node. Both projections follow. The proof applies to the actual header of the fold with any continuation.

The [audit](checks/stage14_two_roots.ml) covers 13 lemmas and five definitions, including the three [retained facts](history/retained_facts.ml). The cumulative replay log is `.local/hol-replay.JuLjDUO5.log` and the separate size application log is `.local/size-audit.gHbRGivs.log`.

## 14b checkpoint — typed operations and the full observation test

[Dependent binders](history/two_binders.ml) combine formation, application and beta using the model's existing Pi and section lemmas. [Constructor](history/two_constructor.ml) and [recursor](history/two_recursor.ml) laws hold at arbitrary legal semantic arguments. In particular the method's codomain mentions the actual node. The major belongs to a singleton, so the answer is the method applied to its two fields.

[Table and evaluation](history/two_values.ml) installs those values through the header continuation and evaluates the two source lambdas at this table. [Public observations](history/two_accept.ml) uses the public policy and a solution of the entire history's equations. The ordinary result distinguishes true from false. For equal true codes, both index records are empty and the second field alone carries the stop. The row returns exactly that stop. This test concerns evaluation and observations. The full extension contract also requires every supplied call in agreeing tables.

The [audit](checks/stage14_two_accept.ml) checks 19 lemmas and 19 definitions. Fresh logs are `.local/hol-replay.Wl1UzWMn.log` and `.local/size-audit.KOHAV2ow.log`.

## 14b checkpoint — full installation of the two-index block

[Exports](history/two_exports.ml) checks all three stored signatures, including the constructor application inside the method domain. Equality there uses Pi congruence on the legal inputs. [Record uses](history/two_records.ml) recovers the field telescope, both projections and the constructor law at arbitrary agreeing tables. [Supply](history/two_supply.ml) reads a five-argument call without requiring its arguments to be closed or independently derivable.

[Compact system](history/two_system.ml) uses exactly two given slots and no ports, the written result indices, the decoded node, and the actual motive as target. Compatibility follows because the output coordinate identifies both fields. [Both peer clauses](history/two_installed.ml) use this one answer. The second starts with an independently supplied constructor. It proves the stored fields are exactly the caller's evaluations and the vector of recursive answers is empty.

[Extension and soundness](history/two_live.ml) proves the full extension contract, prefix readiness, liveness and indexing. `LH_TWO_SOUND` takes only the size assumption and a derivation in this one environment. The continuation uses this particular block's shape. The general history handler remains open.

The [audit](checks/stage14_two_live.ml) checks 25 lemmas and six definitions. Fresh logs are `.local/hol-replay.vZwyEyuA.log` and `.local/size-audit.5dylT12q.log`.

## 14b checkpoint — constructors at arbitrary valid headers

[Result walks](history/result_walk.ml) starts from the checked owner application in the root environment. Its signature is unique by freshness. The supplied telescope gives the shared parameter walk and the legal indices in the predecessor. [Owner laws](history/owner_laws.ml) identifies the constructor parameter slots with those of this walk. No hypothesis constrains the stack below them.

[The terminal proof](history/constructor_terminal.ml) forms the actual constructor type, constructs a curried value in it and identifies each saturated value with `lh_make` at the evaluated result. The curried value is defined even when some binder has no possible input. [Applications](history/simple_constructor.ml) discharge the owner premise throughout any ready prefix for a positive instance or a height-zero instance with no private keys. The key restriction applies only at height zero.

The [audit](checks/stage14_constructor_terminal.ml) checks 14 lemmas and five definitions. Fresh logs are `.local/hol-replay.uwAyIEuo.log` and `.local/size-audit.qDwWmj1v.log`. The size script now exits if computing the proof fingerprint fails.

## 14b checkpoint — Supplied constructors and inversion

Take an installed constructor value, its predecessor and header tables, and a later caller agreeing on the header vocabulary. [The site theorem](history/constructor_sites.ml) evaluates the caller's actual arguments exactly where they occur. `LH_SITE_SATURATION` returns both walks, the resulting carrier with its restored laws, field validity, the exact node or proof point and membership. `LH_SITE_PUBLIC` extracts the family name and ordinal at positive height. The lookup and the root agreement are still premises.

`LH_SINGLE_SUBJECT` reads any inhabitant of a single-constructor fibre back as a valid field walk ending at the requested indices. [The supply lemmas](history/supply_values.ml) connect semantic field walks to the caller's residual telescope. To avoid reconstructing the fibre from membership, this checkpoint strengthens `LH_OWNER_INTRO` and `LH_CTOR_END` and their earlier statement checks.

The [audit](checks/stage14_constructor_sites.ml) covers 11 lemmas and one definition. Fresh logs are `.local/hol-replay.A6cCnwMh.log` and `.local/size-audit.Jr6e42tD.log`.

## 14b checkpoint — Constructor uses at the public prefix

[Singleton sites](history/singleton_sites.ml) treat the two supplies in `lh_record_cases` independently. The header walk fixes the fibre. The constructor walk fixes the residual field telescope. Equality on the shared parameter coordinates makes the constructor meanings agree. Any subject therefore supplies a field list for that telescope. For `lh_builds`, empty indices identify the supplied result with the header call, so one label works for every subject. No common-label claim is made across different indices.

[Retained constructors](history/kept_constructors.ml) store the site, its support, both signatures and the operation at each checked name and numerical tuple. `LH_KEPT_LATER` moves the same witnesses to an agreeing extension with unchanged keys. In a public environment without templates, `LH_KEPT_NODES`, `LH_KEPT_CASES` and `LH_KEPT_BUILDS` give the actual use clauses from this data for all listed constructors. Producing and preserving the data through the full history remains a separate obligation.

The [audit](checks/stage14_constructor_uses.ml) covers 14 lemmas and one definition. Fresh logs are `.local/hol-replay.q59FHpxX.log` and `.local/size-audit.DAXPGBzF.log`.

## 14b checkpoint — The block constructor handler

[Constructor keys](history/constructor_keys.ml) recover the owner and local ordinal by freshness. The actual checked constructor key supplies the selected installation, both signatures and every sibling header grant. This is an implication about `lh_step_check`. Whether all written validations translate into such records remains a separate coverage question.

[Publication](history/publish_constructors.ml) uses `lh_with_roots k (lh_with_ctors k next)`. The constructor at a global key returns its curried value. Each projection reads its field for every index. The continuation must respect the predecessor. `LH_PUBLISH_CTOR` asks for the restored owner at each issued tuple and proves `lh_keeps_ctor` for that name. `LH_SIMPLE_PUBLISH_CTOR` supplies these laws on a ready prefix whenever each zero-height instance has no private keys. Positive instances may have copies.

[The block invariant](history/constructor_data.ml) covers every listed family. `LH_BLOCK_CTOR_DATA` combines the new cases with all old ones. `LH_CTOR_USES` gives cases, projections, builds, singleton uniqueness and installed nodes at any agreeing table in a prepared indexed environment. Apply the existing `LH_PUBLIC_ETA` to the corresponding clauses. This does not yet prove all exports, the intermediate skeleton's realization or the invariant along every history.

The [audit](checks/stage14_constructor_data.ml) covers 15 lemmas and four definitions. Fresh logs are `.local/hol-replay.mPsSZve7.log` and `.local/size-audit.NnhyHuZo.log`.

## 14b checkpoint — The recursor pack's checking environment

[Prior uses](history/prior_uses.ml) retain the predecessor primitive requirements, quotient domains and installed peer answers at agreeing tables. Their use in a larger environment needs unchanged old keys and roles, and only old groups. The block list may grow. The arguments stay in the caller's table.

[Skeleton data](history/skeleton_data.ml) and [values](history/skeleton_values.ml) cover the new block, headers, constructors and every projection, with no new peers. Constructor export uses the retained key to identify both the operation and its closed type. The old and new clauses give `lh_extension_data` and `lh_live` for exactly this intermediate environment.

[The pack theorem](history/pack_skeleton.ml) starts from a backing assignment, selects the full pack tuple, and then selects the base tuple. `LH_PACK_SKELETON` keeps the written pack checks at the full assignment and returns the live skeleton there. It assumes predecessor liveness, indexing, both retained invariants, continuation agreement and the selected owner laws. `LH_SIMPLE_BASE_OWNERS` supplies the owner premise on a ready prefix at positive height or with no private keys. Proving all these premises along arbitrary histories and constructing the new group remain open.

The [audit](checks/stage14_pack_skeleton.ml) covers 21 lemmas and one definition. Fresh logs are `.local/hol-replay.CJq2UZDR.log` and `.local/size-audit.Oi9SNrRP.log`.

## 14b checkpoint — Method and row binders

[Stack insertion](history/method_insertion.ml) works for arbitrary vectors. It embeds the prefix of fields before a child into a stack containing the shared binders, later fields and any earlier induction hypotheses. `LH_METHOD_INSERTION` proves both directions for dependent input walks, equality of the lifted stacks, and the resulting evaluation law under any number of inputs. The proof uses `lh_row_values` and the existing substitution and renaming library.

[Target evaluations](history/method_targets.ml) apply this to the actual written terms. `LH_METHOD_TARGET` reads the correct motive and constructor after the hypotheses. `LH_IH_TARGET` computes the motive at a child. `LH_ANSWER_TARGET` reads the peer at the full shared vector and applies the same child to its inputs. `LH_ROW_ACTION` selects the method at the correct offset and passes the fields and recursive lambdas. These equations do not assert method typing or that the evaluated lambdas are the semantic sections yet.

The [audit](checks/stage14_method_insertion.ml) checks 16 lemmas. Fresh logs are `.local/hol-replay.GD1V8Qih.log` and `.local/size-audit.yCsQXFR5.log`.

## 14b checkpoint — Restored codes and rule outputs

[The compiled node](history/compiled_node.ml) uses the direct rule for positive data and the proof point at zero. `LH_DIRECT_MAKE` reads back the whole direct label from its carrier. It needs neither a chosen inhabitant nor a nonempty field domain. `LH_DESCRIPTOR_CONNECTED` keeps the legal field relation at the compiled code.

[The restoration argument](history/restored_connected.ml) assumes code equality with the public application on legal indices. `LH_RESTORED_CONNECTED` identifies the entire loaded function with the compiled one, including its fallback. It relates the public code at each output and actual port to the corresponding rule fibre. `LH_RESTORED_REPACK` gives the two field calculations there.

[The output theorem](history/restored_output.ml) proves that a written witness at a fixed index, row and field vector is equivalent to an applicable compact rule with exactly those data. `LH_RESTORED_OUTPUT` computes the rule output as `lh_make` at the public code, with the local ordinal and the stored fields. Identifying it with an actual call to an earlier constructor still requires matching that constructor's own telescope, including the copied fixed arguments.

The [audit](checks/stage14_restored_output.ml) covers eight lemmas and one definition. Fresh logs are `.local/hol-replay.vL5qMktA.log` and `.local/size-audit.g1WooslU.log`.

## 14b checkpoint — Copied constructor calls at semantic arguments

[The grant proof](history/copy_grant.ml) starts at the copy guard, locates the earlier record and uses its selected header grant to recover the constructor declaration at those same levels. This uses the existing grouped record check. The separate question of representing independently granted source checks remains open.

[The site proof](history/site_exact.ml) carries the earlier shared parameters to the constructor’s own telescope and identifies its result carrier by the exact index vector. [LH_COPY_EXACT](history/copy_exact.ml) computes the actual curried constructor and proves membership for arbitrary semantic fields. It assumes a retained operation and a realization at the header scope. The next step relates these inputs to the actual comparison table and matches the earlier meaning against the written expanded row.

The [audit](checks/stage14_copy_exact.ml) covers nine lemmas and one definition. Fresh logs are `.local/hol-replay.uIqVSwx1.log` and `.local/size-audit.dX6a7PFH.log`.

## 14b checkpoint — The constructor is the compact output

[Original rows](history/original_call.ml) use the new operation and the selected root walk. [Copied rows](history/copied_call.ml) use the earlier operation and the same position in the list of constructor meanings. Only the issued global key and the checked fixed arguments have to agree between tables. No private name appears in the public call.

[LH_WRITTEN_CALL](history/written_call.ml) covers both kinds of written witness. [LH_SELECTED_OUTPUT](history/constructor_output.ml) applies the result to every applicable compact rule at the actual handler update. It keeps the written witness, legal coordinate, constructor value, exact output pair and membership together. Its hypotheses include the predecessor invariant, continuation agreement, owner laws and restoration. This is the selected base assignment. Pack-specific typing and the history induction still need proofs.

The [audit](checks/stage14_constructor_output.ml) covers eight lemmas and one definition. Fresh logs are `.local/hol-replay.hmsBpuju.log` and `.local/size-audit.5ulDwtuF.log`.

## 14b checkpoint — Method results at the full pack assignment

The selected base fixes the compact system. [The fixed arguments](history/pack_fixed.ml) and [copied constructors](history/pack_copy.ml) retain their values and meanings when a pack changes coordinates above the base. [The row proof](history/pack_meanings.ml) includes both original and copied positions.

[LH_PACK_OUTPUT](history/pack_output.ml) carries the exact semantic fields to the pack’s own written constructor telescope. It evaluates the result indices there and computes the method target at the actual output major of every applicable rule. The leading values may include any number of earlier methods and the final tail can contain any number of hypotheses. The calculation needs only a sufficient number of leading entries for the motive. It still requires the selected installation, predecessor and header laws. Constructing well-typed induction hypotheses and applying the method are separate obligations.

The [audit](checks/stage14_pack_output.ml) covers fifteen lemmas. Fresh logs are `.local/hol-replay.NsAw5VU6.log` and `.local/size-audit.HNwWRC43.log`.

## 14b checkpoint — Child sections at arbitrary motive levels

[The classifier argument](history/trace_types.ml) uses the checked compact input domains. It chooses the classifier of each binder before varying its values. Induction gives one product universe for any fixed level of the motive, even when positive and below the input bound. The product need not lie in the motive’s universe.

[Domain comparison](history/section_domains.ml) preserves the actual binder codes under insertion. Given that comparison and equality at each legal input, [LH_IH_SECTION](history/input_sections.ml) puts a curried answer in the written hypothesis and reads it back at every sample. `LH_RECUR_SECTION` computes the generated lambda from its terminal equation with the full shared vector. The proof still has to supply those comparisons from an actual child and assemble the hypotheses in child order.

The [audit](checks/stage14_input_sections.ml) covers eight lemmas. Fresh logs are `.local/hol-replay.KlyxVIQn.log` and `.local/size-audit.OUv8t4MY.log`.

## 14b checkpoint — A checked child supplies the input comparison

[The strengthened branch proof](history/branch_trace.ml) retains the exact child at the field position and the fitting compact context when the initial compact context fits. The old `LH_BRANCH_TRACE` statement is a projection. A live session from an earlier revision must reload that file before this checkpoint.

[The input comparison](history/branch_parallel.ml) removes the expanded headers using the absence checks on domains and endpoint arguments. Both are evaluated at the pack assignment in an agreeing table. [The sample proof](history/input_vector.ml) preserves the extended assignment, ordered target indices and application of the child to every written input vector.

[LH_BRANCH_SECTION](history/branch_section.ml) puts a curried function into the actual generated hypothesis and proves its readback. It uses a checked trace, fitting contexts, a fixed motive universe on the samples and legal answers. The comparison table evaluates the compact side here. To apply this at the row, use the table agreement for compact inputs, obtain the actual child from the full vector and order the sections by the filtered field positions. Include children with no samples.

The [audit](checks/stage14_branch_sections.ml) covers nine lemmas and one definition. Fresh logs are `.local/hol-replay.WcFupmqN.log` and `.local/size-audit.5jpVlCf5.log`.

## 14b checkpoint — The ordered hypothesis walk

[LH_CHILD_ORDER](history/child_order.ml) matches each entry of the true-flag assembly with the corresponding child in the filtered list. Ordinary fields shift the field numbers. A child with no legal inputs still takes one hypothesis position. [LH_BRANCH_ANSWERS](history/branch_answers.ml) reads the field value and restricts the legal port answers to that position.

[LH_HYPOTHESIS_WALK](history/ordered_sections.ml) proves a walk of the entire generated hypothesis telescope at the pack assignment. Each binder is evaluated under the preceding hypotheses. It takes the checked field trace and fitting environments, a matching field vector, the port readings, the motive classifier and answer membership as inputs. Application of the method itself still needs product formation over all legal prefixes.

The [audit](checks/stage14_ordered_sections.ml) covers twelve lemmas and one definition. Fresh logs are `.local/hol-replay.llgOype5.log` and `.local/size-audit.rl6ukap4.log`.

## 14b checkpoint — Application of the generated method

[LH_N2_PATH](history/class_path.ml) extracts one list of universe levels from a checked telescope. The list works for every fitting assignment. Transfer it through parallel domains or a renaming. [LH_PATH_ELIM](history/class_path.ml) uses the list to form the iterated product and apply an arbitrary member along any legal walk. The proof uses no inversion of the model's total product operation.

[LH_METHOD_ELIM](history/method_elim.ml) specializes this to the two walks of a generated method. It needs the classifier list for the fields, a level per hypothesis position and a uniform result classifier over all full field walks. It evaluates the method in the context of the motives and preceding methods. No assumption of inhabited input domains or uniqueness of field values is needed.

The [audit](checks/stage14_method_elim.ml) covers nine lemmas and one definition. Fresh logs are `.local/hol-replay.GvWZPohh.log` and `.local/size-audit.Qg8b1zZP.log`.

## 14b checkpoint — Uniform formation of the hypothesis telescope

[LH_BRANCH_LEVEL](history/branch_levels.ml) selects a classifier for each field number from the checked input trace. [LH_HYPOTHESIS_LEVELS](history/hypothesis_levels.ml) reindexes those classifiers by the ordered child list. The levels are fixed **before** varying the parameter assignment, ordinary choices, fields, motives and previous hypothesis values. The compact wiring is for the original fields. The proof needs no recursive answers.

The product identification in [branch_section.ml](history/branch_section.ml) and the port test in [branch_answers.ml](history/branch_answers.ml) are shared with the answer proof. The existing statements remain checked. To use the new result for method elimination one must still obtain the full comparison walk and wiring for every legal public field walk, classify the motive on all ports, and transport the field classifiers.

The [audit](checks/stage14_hypothesis_levels.ml) covers seven lemmas. Fresh logs are `.local/hol-replay.boIDmtX4.log` and `.local/size-audit.wGfBpNJf.log`.

## 14b checkpoint — The shared arguments of a stored peer

[The stored cut](history/stored_shared.ml) splits each checked alignment immediately before the major telescope. It gives both prefix walks and both continuation walks at a fitting prefix. It works for a component with no possible major. A fitting assignment can start with arbitrary values beyond the local context. The proof recovers its ordered vector at the canonical starting assignment and preserves every in-scope coordinate.

[LH_PACK_SHARED](history/pack_shared.ml) applies this to each checked pack. It returns the selected base parameter walk and [the exact prefix for each motive and method](history/shared_walk.ml). Every prefix agrees with the same full shared vector on all earlier positions. The method for row j is at offset `LENGTH vs + j`. Classification on the public fibers and mutual recursion still need to be proved.

The [audit](checks/stage14_pack_shared.ml) covers eleven lemmas. Fresh logs are `.local/hol-replay.70mqJqMH.log` and `.local/size-audit.LNbSXuar.log`.

## 14b checkpoint — Motives on the selected system

[The index comparison](history/pack_indices.ml) returns all binder classifiers and both directions of the legal index walk. For a copy it uses the earlier header application and its checked instance. [LH_PACK_FIBRES](history/pack_motives.ml) identifies the legal public codes at the two assignments. [LH_MOTIVE_ELIM](history/motive_elim.ml) applies the real curried motive with the right fixed arguments and major.

[LH_SELECTED_SHARED](history/selected_shared.ml) goes from the actual backed pack to its split stored signature, the full shared arguments and their typed entries, and classification on all legal compact fibers. It retains the legality of every shape output and port. This includes predicates, with their value fibers. It requires the predecessor clauses, agreement of the continuation, owner laws, renaming and equality of the compiled and public codes on all legal coordinates. Supplying these assumptions throughout the history is still open.

The [audit](checks/stage14_selected_shared.ml) covers eleven lemmas. Fresh logs are `.local/hol-replay.5ew2xruO.log` and `.local/size-audit.abRAzEgz.log`.

## 14b checkpoint — Classify all field prefixes and recover a rule

[LH_CTOR_PATH](history/field_classifiers.ml) uses the actual checked constructor context before varying the values of any fields. For a copy, `LH_KEPT_FIELD_PATH` retrieves the earlier checked grant and the parameter walk from the earlier header prefix, matches the fixed arguments and transports the classifiers through specialization. This handles a later empty field without assuming that a prefix can be completed.

[LH_PACK_ROW_DATA](history/pack_meanings.ml) keeps the whole comparison of constructor meanings and the bounds. The older one-way result follows from it. [LH_PACK_RECOVER](history/pack_fields.ml) supplies a classifier list and, for every full public walk, the expanded written witness and an applicable rule with that row number, those result indices and those exact fields. It assumes the selected restoration equation and the earlier constructor data.

The [audit](checks/stage14_pack_recover.ml) covers nine lemmas. Fresh logs are `.local/hol-replay.Z3LmlrP3.log` and `.local/size-audit.QWQUyhEZ.log`.

## 14b checkpoint — carry the selected child answers to the public method

[LH_PORT_DATA](history/port_data.ml) uses the checked slot support to transfer the wiring, targets and exact answer vector. It retains the value of every occupied input. [LH_PACK_SECTIONS](history/pack_sections.ml) takes the trace of the selected expanded row and obtains one classifier per hypothesis for all applicable rules in that row. Given motive classification at the ports and arbitrary legal child answers it also gives the ordered walk of the stored sections. The proof permits a separate public pack assignment agreeing at the base levels.

The [audit](checks/stage14_pack_sections.ml) checks five lemmas. Fresh logs are `.local/hol-replay.8OI6ABd5.log` and `.local/size-audit.qvafoI1Z.log`.

## 14b checkpoint — one compatible solution for the whole pack

[LH_RULE_ELIM](history/rule_elim.ml) uses recovery at every complete field walk to discharge the classifiers needed for method elimination. [LH_PACK_METHODS](history/pack_methods.ml) then types each actual method on arbitrary legal child answers. It uses the prefix of the pack at that method and compares the motive entries with those of the full vector.

For large elimination [LH_PACK_DISTINGUISHES](history/large_recovery.ml) uses the restored distinction at positive height. At height zero two applicable rules with equal outputs give written rows with the same indices. There is no such row in the empty case. In the singleton case the expanded constructor meaning is unchanged at the pack assignment. The proof uses the actual granted comparison signature and bounded field condition there, with `LH_SINGLETON_RECOVER`. This use of the encoded guard leaves its coverage of the intended source as a separate question.

[LH_PACK_SOLUTION](history/pack_solution.ml) also handles proof-valued motives by classifying every generated point and using proof compatibility. It gives membership, compatibility and the simultaneous equations of `lh_answer` before any peer is called. It assumes the restored system, constructor data, the pack guard, typed motives and method entries. It does not publish a peer or establish those hypotheses by induction over histories.

The [audit](checks/stage14_pack_solution.ml) covers eleven lemmas. Fresh logs are `.local/hol-replay.PkXu2rQk.log` and `.local/size-audit.owraB39P.log`.

## 14b checkpoint — curry the solution at the selected pack

[The stack calculation](history/peer_end.ml) reads the parameters, shared entries, indices and major from the terminal assignment. The common answer uses only the predecessor, selected base system and the first two vectors. [The major calculation](history/major_walk.ml) identifies the shifted index telescope and the final public membership, in both directions.

[LH_PEER_CURRY](history/peer_curry.ml) types the resulting function and computes its saturation under an answer law. The proof uses the generated context and type from the stored signature check. It treats an arbitrary tail outside the bound variables separately from the canonical initial assignment. [LH_SHARED_SOLUTION](history/shared_solution.ml) and `LH_PACK_ANSWER` supply the answer law from the solutions at fitting shared vectors.

[LH_SELECTED_PEER](history/selected_peer.ml) brings these together for every component in a backed pack. It gives membership at the generated type, retains the stored check, and computes the answer for every legal semantic vector. The table at this point is the skeleton. Publication at issued keys, generated row reduction and the two independent use clauses for general blocks remain separate steps.

The [audit](checks/stage14_selected_peer.ml) covers fourteen lemmas and four definitions. Fresh logs are `.local/hol-replay.STNuCBSH.log` and `.local/size-audit.TurjPWLE.log`.

## 14b checkpoint — publish the peers and validate their row environment

[The handler](history/peer_dispatch.ml) uses the checked public name to select a pack and component. Its value is computed on the constructor skeleton, with the common solution fixed before the call. [LH_BACKED_PEER_KEYS](history/peer_publication.ml) gives the actual stored signature and grant at each sibling from a backing assignment. The new continuation preserves the earlier vocabulary and the entire skeleton at those levels.

[LH_PUBLISHED_PEER](history/published_pack.ml) identifies the actual public key, supplies its stored value requirement and computes full calls on semantic arguments. [LH_GENERATED_LIVE](history/generated_live.ml) applies the existing signature extension theorem with the generated types. `LH_PUBLISHED_PACK` gives realization and equality of the checked and generated row expressions at every fitting row assignment. Comparing the recursive calls in these expressions with the child answers is still required. The public operation on arbitrary full vectors does not by itself give the second supplied-use clause.

The [audit](checks/stage14_published_pack.ml) checks fourteen lemmas and four definitions. Fresh logs are `.local/hol-replay.npnnsPIi.log` and `.local/size-audit.RB0F0SQw.log`.

## 14b checkpoint — compute a generated row at the published table

[The port proof](history/recur_ports.ml) uses the bounded input domains to sample each fitting written input. It uses class zero for a constant auxiliary codomain in the readback proof. The actual motive can be at any allowed level. [The vector proof](history/recur_vector.ml) locates the corresponding field, compares the generated lambda on all its inputs and assembles the recursive arguments in child order.

[LH_METHOD_PACK_RECURSION](history/pack_recursion.ml) works with the comparison trace at the selected base and public evaluations at the pack levels. [LH_COMPACT_CALLS](history/compact_calls.ml) specializes full applications to the legal compact coordinates. [LH_COMPACT_ROWS](history/compact_rows.ml) evaluates the row using the solution equation, retaining both the written witness and the recursive argument values.

[LH_PUBLISHED_ROWS](history/published_rows.ml) combines the handler and the solution. At every fitting semantic shared vector it gives the methods, compatibility, the common solution and calls at all legal majors. For every applicable rule it gives the exact generated row equation at the published table. It still assumes the predecessor and restoration hypotheses. The bridge to independently supplied terms at a later caller remains a separate obligation.

The [audit](checks/stage14_published_rows.ml) checks thirteen lemmas and two definitions. Fresh logs are `.local/hol-replay.zoyCfVD2.log` and `.local/size-audit.AOVM3aBN.log`.

## 14b checkpoint — read the two independent supplies

[LH_SUPPLIED_PEER](history/supplied_peers.ml) transfers a caller's full application using the stored signature, its alignment and the issued key. It returns both the generated shared walk and the answer at that major. Its hypotheses include agreement, signature identity and the semantic calls of the issued pack.

For the other clause start again with the constructor lookup. [LH_SUPPLIED_MEANING](history/supplied_meaning.ml) permits any valuation and stack agreeing on its formal coordinates. [LH_SUPPLIED_VIEW and LH_SUPPLIED_RESULT](history/supplied_view.ml) recover the precise result and field values at the caller stack, including for a copied owner. They require no second peer supply. [LH_SUPPLIED_RECURSION](history/supplied_recursion.ml) uses the support of the generated body to transfer the entire recursive vector. The last lemma identifies the reversed method position.

The caller stack still has its own tail. Compare it to the canonical stack only on the formal parameters and keep the issued row and both supplies attached to one chosen system. The [audit](checks/stage14_supplied_peers.ml) covers fourteen lemmas. Fresh logs are `.local/hol-replay.KXO5v9ya.log` and `.local/size-audit.iTmtPAjt.log`.

## 14b checkpoint — put the independent constructor in the same system

[LH_SUPPLY_LAYOUT](history/supply_layout.ml) derives the owner's presence in the public list, its height equation and the scope and length of the fixed arguments. [LH_VIEW_STACK](history/view_stack.ml) compares two interpretations using one retained installation. Original parameters use the same coordinates. A copy first evaluates the scoped fixed arguments and then uses those coordinates in its owner's stack.

[LH_PACK_REALIZE](history/pack_realize.ml) goes from the exact public constructor meaning to the compact rule and identifies its output with the constructor value. [LH_PACK_SUPPLIED](history/pack_supplied.ml) now recovers the rule in the chosen system with the caller's result indices, fields and actual constructor value. The K guard gives class zero by the checked height equation. This argument needs neither a peer supply at that major nor the redundant membership premise of the independent clause. It does require the restored block, retained constructor data, public operations and agreement.

The [audit](checks/stage14_supplied_rule.ml) checks eight lemmas. Fresh logs are `.local/hol-replay.LBts6DUw.log` and `.local/size-audit.XBL1HOdh.log`.

## 14b checkpoint — one pair of supplies, one common answer

[LH_PEER_INSTANCES](history/peer_instance.ml) splits the required universal assertion at its existing existential quantifier. In the same file `LH_PEER_JOIN` uses the canonical system with the same parameter stack, goal and method vector throughout. It derives both clauses before hiding those choices. The row step first obtains the exact constructor and stored fields, then uses the corresponding recursive equation and support for that row.

[LH_PEER_BACKING](history/peer_backing.ml) uses the actual caller key to find a validating assignment in the checked record. Freshness and the unique pack position give the stored signature. [LH_PACK_AGREEMENT](history/pack_agreement.ml) restricts agreement to the two intermediate scopes and recovers all sibling lookups. [LH_RECORD_CALL](history/record_call.ml) combines those facts with the legal semantic calls to recover the shared walk and answer from each supplied peer.

The [audit](checks/stage14_peer_instance.ml) covers seven lemmas and one definition. Fresh logs are `.local/hol-replay.9PUJNMpg.log` and `.local/size-audit.hwDKIYoF.log`.

## 14b checkpoint — install all peers of a restored block

[The restoration hypothesis](history/block_restored.ml) asks for the local owner laws and a comparison of the selected descriptor with the public interpretation on every legal coordinate. It quantifies over assignments backing this record. There is no recursor premise for the new block.

[LH_SELECTED_INSTANCE](history/selected_instance.ml) combines the two supplies with the actual published rows at one selected assignment. [LH_NEW_INSTANCE](history/restored_peers.ml) obtains the backing and uses restoration at its base restriction. [LH_PRIOR_INSTANCE](history/prior_instance.ml) transports an earlier group even if other groups are newly present. [LH_RESTORED_PEERS](history/restored_peers.ml) proves the whole installed peer requirement at every agreeing caller. [LH_RESTORED_USES](history/restored_uses.ml) also preserves primitive and quotient uses and retains constructor data. The predecessor, continuation agreement and restoration are still hypotheses. Value exports for the new keys are separate.

The [audit](checks/stage14_restored_peers.ml) covers eleven lemmas and one definition. Fresh logs are `.local/hol-replay.SD5aKdea.log` and `.local/size-audit.Ry2JXLJO.log`.

## 14b checkpoint — publish a whole restored block

[LH_PUBLISH_RESTORED](history/publish_restored.ml) proves the conditional publication implication. The inputs include the actual checked step and predecessor history, the size premise, liveness, indexing, the predecessor's constructor and use data, agreement of the continuation and [restoration](history/block_restored.ml). The result gives the extension contract, liveness, indexing, preservation of earlier keys, constructor and use data, and nodes and peers in every agreeing caller.

[LH_EXPORT_ISSUE and LH_BLOCK_EXPORT](history/block_export.ml) find the validating tuple of each new requirement. It is a skeleton value or one stored peer. [LH_RESTORED_ROWS](history/restored_rows.ml) keeps the comparison and checked row support together with semantic equations at every fitting shared vector. Use this companion for subsequent observations. The existential installed peers alone do not identify the particular node function.

The [audit](checks/stage14_publish_restored.ml) covers five lemmas. Fresh logs are `.local/hol-replay.jwW4atNR.log` and `.local/size-audit.4PD6GpUh.log`.

## 14b checkpoint — actual direct blocks through the general handler

[Base restoration](history/simple_restored.ml) handles every selected tuple with positive height or no private keys. [LH_SIMPLE_BLOCK](history/simple_block.ml) uses this at a ready prefix with constructor and prior use data, the actual check and predecessor agreement of the continuation. It returns restoration as well as the results after appending the checked record. Use `LH_RESTORED_STEP` with the other restoration proof when private predicates are present.

[LH_TWO_GENERAL](history/two_general.ml) runs the two-index record through this general construction, with arbitrary raw values and continuation. Under sizes alone it proves readiness, liveness, retained constructors and uses, both installed interfaces at agreeing callers and soundness of every derived equality. The earlier observation calculation uses the specialized continuation. No claim of equality of total tables off the issued keys is needed.

The [audit](checks/stage14_simple_block.ml) covers seven lemmas. Fresh logs are `.local/hol-replay.T3HWVZcA.log` and `.local/size-audit.kHdGw8tq.log`.

## 14b checkpoint — pair original and auxiliary written constructors

[The substitution calculation](history/pair_substitution.ml) composes level instantiation and the lifted term substitutions under every binder, including the final depth of the result terms. [The owner proof](history/pair_view.ml) derives the required scope from the declaration and handles an earlier original or copy. [The stack proof](history/view_tail.ml) only compares parameter slots. It preserves the entire meaning, including initial domains.

[LH_PAIR_ROW](history/pair_written.ml) inverts the catalogue call, rules out padding, retains the public head and written arguments, and recovers the later row with the same local ordinal. `LH_PAIR_WRITTEN` transfers the very same field vector and result indices given both row readings at a common public table. The branch part of `LH_MATCHED_ORIGINS` still requires a positional comparison, even with equal written meanings.

The [audit](checks/stage14_pair_written.ml) covers 17 lemmas. Fresh logs are `.local/hol-replay.PY6UXDdG.log` and `.local/size-audit.twNW2hb2.log`.

## 14b checkpoint — two installations and a rule at mixed truth

[The row interface](history/pair_installations.ml) uses the later public header table to compare both written rows. [The prefix calculation](history/past_reading.ml) applies `LH_HISTORY_ROOT` at the selected earlier grant. [LH_HISTORY_WRITTEN](history/history_written.ml) instantiates the comparison at an actual split. It allows two different private tables. It needs the earlier and current constructor data and the installation, renaming and walk witnesses. The earlier feed is compared on its parameter slots only.

[LH_MIXED_COPY_ROWS](history/mixed_copy_rows.ml) adds the earlier presentation at generated truth and obtains the later one at mixed truth. For every applicable earlier witness and matching later component it produces the actual fields, earlier tuple equation, written constructor equation, later compact tuple, output and requirements at the mixed set. This checks the row part of the argument before the origin of any particular branch. Retain the earlier presentation in the induction. Later enabledness and mixed requirements alone do not imply the origin disjunction.

The [audit](checks/stage14_mixed_copy_rows.ml) covers ten lemmas and one definition. Fresh logs are `.local/hol-replay.JI0GiLjz.log` and `.local/size-audit.3u8iR5jE.log`.

## 14b checkpoint — retain both scans and field support

[The row scan](history/row_scan.ml) inverts the expansion at each field and places all its visits in the certified discovery. [LH_PAIR_VISITS](history/pair_visits.ml) matches a *later* expanded position to the earlier one with its written preimage, exact lifted substitution and both expanded terms. [Field access](history/field_access.ml) and [the scope proof](history/scanned_access.ml) use the original check for a root and the earlier constructor grant and fixed arguments for a copy.

[LH_HISTORY_PAIRED_FIELDS](history/paired_fields.ml) combines these for the two row positions and written equality returned by `LH_HISTORY_WRITTEN`. It retains both term and level scopes and both original vocabularies. Use the two prepared public header environments from `LH_ROOT_LIVE`. The two sets of recorded visits can differ. Matching the surviving occurrences and their earlier ports remains open.

The [audit](checks/stage14_paired_fields.ml) covers eighteen lemmas. Fresh logs are `.local/hol-replay.uc8gfvvd.log` and `.local/size-audit.ElgHfQVT.log`.

## 14b checkpoint — invert a cut at a different depth

[The inverse](history/back_address.ml) selects from the actual private links and satisfies every recorded hit. At each coordinate it restores the written level expressions and fixed arguments. [The spine lemmas](history/rigid_visit.ml) distinguish an earlier formal head from a written constant and compare the exact arities. Only the constant case needs registration at the earlier prefix.

[LH_CUT_ENDPOINT](history/cut_endpoint.ml) takes the resulting shape and the visit at the old site. It cancels weakening at the endpoint, applies the inverse at the site and recovers the precise earlier catalogue call. It does not require the two depths to agree. Supply the shape and the site's absence and visit facts in the cut policy.

The [audit](checks/stage14_cut_endpoint.ml) covers sixteen lemmas and one definition. Fresh logs are `.local/hol-replay.8Dvo5xVs.log` and `.local/size-audit.lLpBp0UJ.log`.

## 14b checkpoint — carry the cut facts out of discovery

[LH_HISTORY_SPINE](history/history_spine.ml) derives the shape at the site using registration in the two actual histories. [LH_SITE_CONTENT](history/site_content.ml) excludes private names in the written term and proves the expanded term contains an earlier header. [LH_HISTORY_CUT_POLICY](history/cut_policy.ml) combines this with evaluation at the earlier assignment, subject to the earlier hit equations and the displayed agreement. [LH_MARKED_BOUNDARY](history/cut_policy.ml) applies the result to a selected nonsupplied discovery. It returns the written site, its lowered expansion, the remaining arguments on both sides, the endpoint implication at every depth and the way to extend a painting of the suffix. The choice of placements over the whole field and the comparison of observations remain open.

The [audit](checks/stage14_cut_policy.ml) covers nine lemmas. Fresh logs are `.local/hol-replay.W70aImHi.log` and `.local/size-audit.IigtaEXL.log`.

## 14b checkpoint — descend to an input of the same earlier witness

[LH_MATCHED_INDEX_COUNT](history/matched_indices.ml) derives the common owner and marker arity from the literal prefix equality, including earlier auxiliaries. [LH_COMPACT_STOP](history/compact_stop.ml) uses such counts to read an observed stop at a checked endpoint.

[LH_RESIDUAL_CHAIN](history/paint_chain.ml) lifts a **single-step obligation** along the reflexive transitive closure. [LH_CARRY_PI](history/paint_product.ml) consumes an actual input. [The descent hypotheses](history/descent_data.ml) also require the ordinary live table, ghost value, observer equations, cut addresses, marker arity and purity away from the exceptional symbols. [The two inductions](history/descent_route.ml) exclude a plain field through all its products and recover a recursive route. [LH_FIELD_ROUTE](history/field_route.ml) determines the earlier slot at the later field offset and keeps the support of its compact terms.

[LH_HISTORY_SAMPLE_DESCENT](history/sample_descent.ml) returns the exact input of the **given** earlier witness, together with the public prefix match, compact branch, sample and evaluated indices. Its antecedents still require the initial painted observation, one-step result and data at the actual installation. The [audit](checks/stage14_sample_descent.ml) covers 22 lemmas and five definitions. Fresh logs are `.local/hol-replay.3MRrdd75.log` and `.local/size-audit.HDdlhkWw.log`.

## 14b checkpoint — neutral heads and directed reduction

[Active names](history/active_names.ml) locate delta bodies, role assignments and peers in the predecessor. [LH_MOVING_STEP](history/moving_step.ml) uses induction over finite derivation support. [LH_HISTORY_NEUTRAL](history/history_neutral.ml) excludes reductions headed by a parameter or a temporary family, including all suffixes. Consequently a painted active spine retains its head and all its argument positions.

[The frame proof](history/marked_frames.ml) carries both values and notes through application, projection, major arguments and successor chains on either arithmetic operand. [LH_RESIDUAL_PATH](history/residual_path.ml) covers classifier changes and frames under the principal reductions. [LH_MARKED_UNFOLD](history/marked_unfold.ml) handles beta, lets and unfolding. [LH_TEMPORARY_STEPS](history/marked_cases.ml) includes literals and numeric reductions, leaving ordinary watch laws and the marked projection, recursor and quotient steps in `lh_dispatch_steps`. These are required at the earlier assignment. No typing premise mentions a marked term.

The [audit](checks/stage14_residual_path.ml) covers 40 lemmas and six definitions. Fresh logs are `.local/hol-replay.4tJXB6kN.log` and `.local/size-audit.YGQx4agE.log`.

## 14b checkpoint — construct a fixed finite placement for the field

[LH_SCAN_APPLY](history/walk_push.ml) gives a local alternative. Adding one argument either preserves the application of both scan results or replaces the entire current prefix at a certified hit. Both subterms' visits persist. [The placement](history/paint_scan.ml) selects the ghost on an exact target. At an unselected replacement on either side it keeps the earlier expansion. Otherwise it rebuilds the application, which retains arguments beyond the fixed prefix. The construction visits the written syntax without a separate search through a flattened suffix.

[LH_PLACE_PAINT](history/place_paint.ml) proves the painting using the earlier field's support. [LH_EXACT_SITE](history/exact_site.ml) supplies the site at an exact later occurrence. [LH_PAINT_FINITE](history/finite_paint.ml) restricts the site set after the placements have been determined, before any observation tests. [LH_PAIRED_SCAN](history/paired_scan.ml) retains the sites, values, head forms and endpoint addresses. The target test includes certification by the later discoveries. Use the later visit inclusion from `LH_HISTORY_PAIRED_FIELDS` in the observation comparison. The syntactic placement alone makes no claim of equality of notes.

The [audit](checks/stage14_paired_scan.ml) covers 24 lemmas and ten definitions. Fresh logs are `.local/hol-replay.2msdLpOk.log` and `.local/size-audit.ohyUrG3c.log`.

## 14b checkpoint — observations at individual scan nodes

[LH_UNSELECTED_HIT](history/scan_heads.ml) computes both empty responses at an unselected exact hit. [LH_QUIET_SCAN](history/quiet_scan.ml) preserves observations across the whole scan of a term free of selected targets. [LH_EARLIER_SILENT](history/earlier_silent.ml) handles a replacement made only in the earlier scan. Registration fixes the arity at the later visit, preventing an unexpected shorter hit.

[LH_SUPPLIED_NOTES](history/scan_targets.ml) takes the actual observations of a supplied image. [LH_SELECTED_NODE](history/scan_targets.ml) saturates on the parameter stack and weakens the complete call, so intermediate binder tests may carry arbitrary notes. [LH_RAW_COMPARE](history/scan_inputs.ml) compares the original written terms with the shifted specialization. These results assume the indicated head, valuation and support laws. Their combination on the chosen placement remains to be proved.

The [audit](checks/stage14_scan_observations.ml) covers 21 lemmas and five definitions. Fresh logs are `.local/hol-replay.QjjhHU6d.log` and `.local/size-audit.SWijeBJE.log`.

## 14b checkpoint — One painting for every input test

[LH_PAIRED_START](history/paired_start.ml) compares both the ordinary values and the observations by induction on the written term. It uses [the application cases](history/compare_node.ml) at the exact replacement node. Lambda tests may supply marked inputs. [LH_FIELD_START](history/paired_start.ml) specializes to the actual preceding fields and supplied notes. [LH_HISTORY_PAINTED_START](history/history_painted_start.ml) chooses one finite placement before quantifying over the fields, input values and observations. [LH_PLACED_DESCENT](history/placed_descent.ml) supplies the earlier descent data for that same placement under the observer, dispatch and matching arity hypotheses. These hypotheses still require proofs for the history tables.

The [audit](checks/stage14_paired_start.ml) covers 16 lemmas and 5 definitions. Fresh logs are `.local/hol-replay.2auuZD4l.log` and `.local/size-audit.kRSxiMpx.log`.

## 14b checkpoint — Recover the precise earlier input

[LH_INSTALLED_RETURN](history/installed_return.ml) moves the original field walk across a change outside the expanded vocabulary and recovers the chosen trace and compact choice. [LH_PARAMETER_FRAME](history/return_input.ml) uses the actual notes on parameter slots and leaves the tail empty. [LH_OBSERVED_ORIGIN](history/observed_origin.ml) then gives an earlier component with the same substituted prefix and the observed indices in the inputs of the given witness. [LH_HISTORY_TWINS](history/twin_fields.ml) supplies both scan certificates for every later offset.

[LH_HISTORY_ORIGIN](history/history_origin.ml) reads an occupied later sample. A supplied prefix settles the first case directly. Otherwise the proof uses the selected later observation and the paired earlier field to obtain the second case. The assumptions about the earlier row and `lh_origin_tables` are explicit. Constructing those observers for the history remains open.

The [audit](checks/stage14_history_origin.ml) covers 9 lemmas and 4 definitions. Fresh logs are `.local/hol-replay.xIIA0Afe.log` and `.local/size-audit.ShKngCMf.log`.

## 14b checkpoint — All child origins of an applicable rule

[LH_INSTALLED_TARGET](history/installed_target.ml) rules out the padded tail before choosing observers. [LH_ROW_ORIGINS](history/row_origins.ml) uses one choice per actual nonsupplied copy across all occupied samples. [LH_EXPANDED_ORIGINS](history/expanded_origins.ml) uses the field vector of the given witness in the written comparison. [LH_HISTORY_REPLAY_ORIGINS](history/history_replay_origins.ml) supplies the `lh_replay_origins` clause at the actual split, with the earlier generated presentation and the later mixed presentation. It still assumes constructor data, the earlier presentation, and `lh_observed_copies`. No equality of the later generated and public copy parts is assumed.

The [audit](checks/stage14_replay_origins.ml) covers 9 lemmas and one definition. Fresh logs are `.local/hol-replay.BAKCevF0.log` and `.local/size-audit.MZLWSpNe.log`.

## 14b checkpoint — One prior system per occupied copy

[LH_PRIOR_COORDINATE](history/prior_coordinate.ml) uses level instantiation followed by the feed to recover the exact public call. A true application gives generated earlier truth by the root equation itself. [LH_LINK_PRIOR](history/link_prior.ml) joins this with rule replay on the same earlier system. [LH_HISTORY_PRIOR](history/history_prior.ml) uses the actual rank cut, transferred domain and installation agreement. [LH_PRIOR_OWNER](history/prior_owner.ml) extracts the predicate presentation at the earlier owner.

[LH_HISTORY_COPY_DATA](history/history_copy_data.ml) supplies every nonempty copied domain, checks the catalogue including the padded tail and packages copy data. It assumes retained constructor data, [earlier predicate results and observers](history/predicate_at.ml) for the actual block. The observer obligation remains open. No earlier presentation is requested for a padded coordinate.

The [audit](checks/stage14_history_copy_data.ml) covers 10 lemmas and 5 definitions. Fresh logs are `.local/hol-replay.nKxSQziN.log` and `.local/size-audit.5IEAjQq7.log`.

## 14b checkpoint — General predicate step and block publication

[LH_HISTORY_PREDICATE_LAWS](history/history_predicate.ml) obtains the local introduction laws from the actual earlier owners. [LH_HISTORY_PREDICATE](history/history_predicate.ml) combines these with copy data, eliminating any empty-key restriction. [LH_PREFIX_PREDICATES and LH_PREDICATE_ADVANCE](history/predicate_advance.ml) establish the current result from the observed prefix and extend the collection of earlier results by one record. Earlier observers need no reconstruction.

[LH_HISTORY_RESTORED](history/history_restored.ml) now supplies the selected level assignments for all families. [LH_HISTORY_BLOCK](history/history_block.ml) extends the concrete history and retains constructors, use clauses and agreement for arbitrary caller tables. The proof assumes readiness, earlier predicates, constructor and use data, current prefix observers and continuation agreement. Those antecedents still have to be established in the full preservation proof. [LH_RESTORED_ROWS](history/restored_rows.ml) can be applied to its restoration result for the semantic equations.

The [audit](checks/stage14_history_block.ml) covers 13 lemmas and 2 definitions. Fresh logs are `.local/hol-replay.FbrVZ4t4.log` and `.local/size-audit.ZIez0nZ6.log`.

## 14b checkpoint — select the actual private header

[LH_HIT_SELECTED](history/hit_selected.ml) identifies every registered hit on a chosen private coordinate by equality of its public prefix. [LH_HEADER_PARAMETER_CLEAR](history/clear_parameters.ml) follows the telescope through just the parameter applications, including when there is no legal full index vector. [LH_INSTALLED_SELECTED_HEADS](history/installed_selected_heads.ml) therefore reads the marker from the actual comparison given the selected scope. [The scan laws](history/private_scan_heads.ml) use silence on older families and on unselected temporary names. [LH_ORIGIN_PARAMETERS](history/origin_parameters.ml) supplies the value and purity of each supplied image. [LH_REBASED_HITS](history/alias_rebase.ml) transports every earlier alias equation to a table agreeing on the expanded vocabulary. The common observer and marked computation laws are still needed.

The [audit](checks/stage14_selected_headers.ml) covers 20 lemmas. Fresh logs are `.local/hol-replay.BLMzKd8b.log` and `.local/size-audit.s6cgPljQ.log`.

## 14b checkpoint — use one public bank for both scopes

[LH_GHOST_EXTENSION](history/ghost_extension.ml) puts the selected value at the spare name of the earlier expanded signature while preserving all its keys. [LH_OVERLAY_MATCH](history/public_notes.ml) proves note agreement on the earlier unexpanded vocabulary. The earlier temporary original names are public family names in the later environment. Each temporary table silences its own headers and marks one key, so private names in the two signatures may overlap. [LH_JOINT_OVERLAYS](history/joint_overlays.ml) joins the equations and [LH_ORIGIN_SETUP](history/origin_setup.ml) proves the scan and index conditions at the actual split. [LH_WATCHED_ORIGINS](history/watched_origins.ml) now derives the full block observation obligation from [the two scope laws](history/comparison_pair.ml) at each requested target. These still require the old operations, including their response to marked arguments.

The [audit](checks/stage14_watched_origins.ml) covers 16 lemmas and seven definitions. Fresh logs are `.local/hol-replay.0cOKMr6f.log` and `.local/size-audit.9gwaphdV.log`.

## 14b checkpoint — projection on a marked record

[LH_PAINTED_PREFIX](history/painted_asks.ml) reads values and all intermediate mask tests from the original legal spine, with independent notes at each marked argument. [LH_PAINTED_BUILD](history/painted_build.ml) gives the resulting constructor record. [LH_SINGLE_UNMASKED](history/single_unmasked.ml) excludes the numerical mask on any single constructor using the public owner and the two-constructor test. [LH_SCOPE_PROJECTIONS](history/scope_projections.ml) uses retained constructors, public instructions and the tag chosen at the completed prefix. It applies also to the earlier temporary signature, with its own constructor data. [LH_OBS_PROJECTION_TABLE](history/projected_record.ml) supplies the ordinary watch clause. [LH_MARKED_PROJECTION](history/marked_projection.ml) handles the corresponding marked step. Supply the other watch clauses and the two remaining dispatch branches separately.

The [audit](checks/stage14_marked_projection.ml) covers 19 lemmas and three definitions. Fresh logs are `.local/hol-replay.1ViWKlxk.log` and `.local/size-audit.s2B6qJ5L.log`.

## 14b checkpoint — quotient reductions with independently marked arguments

[LH_PAINTED_QUOTIENT](history/quotient_records.ml) retains separate observations for the carrier and relation in the constructor and eliminator. [LH_PAINTED_Q_METHOD](history/quotient_method.ml) extracts the induction method or lift map at its own position. [LH_MARKED_QUOTIENT](history/marked_quotient.ml) produces the marked application to the surviving representative. [LH_SCOPE_QUOTIENTS](history/scope_quotients.ml) restricts just the required entries of the public solution and reuses the earlier primitive and quotient use laws at the temporary table. [LH_SCOPE_DISPATCH](history/scope_dispatch.ml) leaves just recursor computation given the ordinary watch and these inputs. [LH_WATCH_SELECTED](history/scope_watch.ml) derives both clearance tests from ordinary watch. [LH_WATCH_EARLIER](history/watch_earlier.ml) uses the actual earlier change of notes. The watch premises still include the peer action and the supported public equations.

The [audit](checks/stage14_marked_quotient.ml) covers 19 lemmas. Fresh logs are `.local/hol-replay.ZPltopQO.log` and `.local/size-audit.UxGSOxoq.log`.

## 14b checkpoint — one public solution before all splits

[LH_FROZEN_INSTRUCTIONS](history/frozen_instructions.ml) chooses the bank once for a ready public history. It fixes the public mask and projection tags, the spare name as quotient tag, the public dispatch policy and the simultaneous solution. For any shorter prefix, including the whole history, [LH_FROZEN_SCOPE](history/frozen_scope.ml) uses that prefix's constructor and prior use data and an agreeing live temporary extension. It returns the exact group instructions on the public solution, projections and quotient observers. On binder contexts it reduces ordinary watch to the peer response. [Role persistence](history/stable_roles.ml) fixes the whole earlier set of identifiers for each present role. [The byte proof](history/scope_bytes.ml) uses the actual earlier vocabulary when text is available. [The transparent body proof](history/scope_delta.ml) restricts the equation without demanding the entire bank in the earlier signature. The public row response still needs to be transferred to the temporary reader.

The [audit](checks/stage14_frozen_instructions.ml) covers 15 lemmas and three definitions. Fresh logs are `.local/hol-replay.qDatOeeR.log` and `.local/size-audit.FwCSSjEk.log`.

## 14b checkpoint — dispatch at an actual reduction site

[LH_HISTORY_DISPATCH](history/history_dispatch.ml) classifies every legal recursor site in a live static extension of a prefix with retained constructor data. Both tables are from the same run. [The numeric key proof](history/numeric_key.ml) uses the family header in the completed prefix to get arity zero and the actual earlier constructor grant to get an earlier header key. [LH_NUMERIC_ROW](history/numeric_row.ml) transfers membership at that key even if the designation is later. In the reverse direction the mask excludes the proof point and identifies the public node and masked fields. [The four cases](history/row_modes.ml) retain the actual projected values and the reconstruction premise when the structure major differs. These are conditions for the instruction response. The response on independent observations is still required.

The [audit](checks/stage14_history_dispatch.ml) covers 13 lemmas and 2 definitions. Fresh logs are `.local/hol-replay.iSDMJHhs.log` and `.local/size-audit.lrAEluqm.log`.

## 14b checkpoint — read ordinary and marked recursor calls

[The supplied row](history/supplied_row_reads.ml) is traced to the record that granted the numerical tuple. Its scope and reads allow the public instruction to use the caller's temporary table on exactly that row. [LH_HISTORY_SLOT_RESPONSES](history/slot_responses.ml) computes the result for independently chosen admissible observations at each position. [LH_PAINT_MAJOR](history/paint_major.ml) extracts the residual fields from the marked constructor, or takes the projections of the marked major when the original reduction rebuilt it. The K case needs no field observation. The numeric case uses closure of the mask.

[LH_MARKED_RECURSOR](history/marked_recursor.ml) uses [LH_POSITION_RESPONSE](history/position_response.ml) to open the generated row on those fields. Equality of **ordinary** values and admissibility on the painted reduct remove the final mask. An empty choice of marks gives ordinary computation and [all four actions](history/response_peers.ml). [LH_RESIDUAL_ACTIONS](history/residual_actions.ml) now gives the ordinary watch and the site laws at a temporary signature given the frozen bank, prefix and retained data. Applying the same result to both sides of the comparison is next.

The [audit](checks/stage14_recursor_responses.ml) checks 26 lemmas and 3 definitions. The incremental stock HOL Light log is `.local/checkpoint-recursor_responses.log` on the locked prefix at `fe4c0a3`.

## Incremental checkpoints

Before loading a scratch draft, run `python3 scripts/check-obligations.py --draft .local/draft.ml` in WSL. It checks top-level `LH_` names against the locked project sources without starting HOL. Keep drafts in separate files from the locked prefix. Then use the live stock session at the locked parent. Append one group of new history modules and one statement audit to the driver before its final stock check. Update the proof inventory and the marker in `scripts/replay.sh`.

1. In WSL run `python3 scripts/check-obligations.py --incremental`. This checks the old module hashes, the exact parent driver, the existing audited anchors and the dependency graph. A changed prefix needs separate review.
2. In the live generic session run `loadt (Filename.concat (Filename.dirname project_root) ".local/next-checkpoint.ml");;`. Capture just this run in a log. The file checks the stock axioms and compares referenced audited theorems with their statements. It then loads only the appended files.
3. Run `python3 scripts/check-obligations.py --incremental --log .local/checkpoint-NAME.log --write-lock --self-test` before committing. The incremental log must contain the parent and child fingerprints, all expected checks in order and one new completion marker. This is a development checkpoint. The separate full generic and application audits retain their own checks.

## 14b–14d checkpoint — interleaved ordinary and inductive histories

[LH_CORE_HISTORY_SOUND](history/core_history.ml) takes sizes, the program check and the postulate test for a list of ordinary declarations and inductive blocks. It returns liveness, restored predicates, soundness of each derivable equality and retained evidence with agreement at every split. There is no bound on the number or alternation of these transactions. The restriction excludes designations and built-ins.

[Observer construction](history/prefix_observers.ml) supplies both scopes from one bank. [Strict prefix induction](history/observed_history.ml) discharges the copied predicate hypotheses. [The block step](history/block_handler.ml) works over any underlying update that preserves the old keys on an inductive transaction. The core handler uses the identity there. [The prefix invariant](history/realized_prefix.ml) is reusable at mixed prefixes. Further updates have to preserve it and establish the primitive laws they enable.

The [audit](checks/stage14_core_history.ml) covers 29 lemmas and 6 definitions. The incremental stock log is `.local/checkpoint-core_history.log` on parent `30e5f2c`.

## 14d checkpoint — the four designations

[LH_ROLE_HISTORY_SOUND](history/role_history.ml) proves the same conclusions for arbitrary checked histories without built-ins. It now also covers all four designation transactions. [LH_DESIGNATED_STEP](history/designation_steps.ml) is the reusable version for an arbitrary handler providing the stated update on that transaction. It records Bool independently of Nat. The earlier primitive readiness test alone would forget Bool when it comes first.

[Counting](history/counting_nodes.ml) uses well-founded transitive membership on the stored predecessor. [Closed constructors](history/closed_constructors.ml) uses the issued empty grant and the constructor terminal theorem on semantic fields. The Nat update writes [all numeral keys](history/numeric_designations.ml) by iteration. The other three updates leave the table unchanged. The [dependency proofs](history/role_dependencies.ml) and [preservation argument](history/designation_operations.ml) cover operations that can precede these updates. The [extension proof](history/role_extensions.ml) rechecks uses in agreeing tables. The separate List and identity laws at granted levels still have to be supplied when interpreting the built-ins that use them.

The [audit](checks/stage14_role_history.ml) covers 41 lemmas and 5 definitions. The incremental stock log is `.local/checkpoint-role_history.log` on parent `af386f5`.

## 14d checkpoint — all granted Nat recursors

[LH_HISTORY_NUM_REC](history/nat_recursion.ml) gives both `lh_num_rows` and `lh_num_rec` for every designated level-one Nat peer at a realized prefix. The underlying update leaves inductive records to the block handler. [The actual block](history/nat_record.ml) is identified at the owner's rank. [Inertness of the successor field](history/successor_shape.ml) forces its single immediate child. [The granting transaction](history/retained_peer.ml) supplies the live skeleton and agreement. [The signature proof](history/nat_signature.ml) works for any stored telescope aligned with that generated one.

[The reverse supply lemma](history/semantic_computation.ml) turns a legal semantic walk into supplied arguments. Variables represent arbitrary method values, so no definability assumption on the methods is required. [Both rows](history/nat_supply.ml) follow from the installed equations. Use Stage 13's `LH_REC_FROM_ROWS` and `LH_CATALOG_COMPATIBLE` for the transparent body at the predecessor. Publishing a new operation and preserving its laws is a separate step.

The [audit](checks/stage14_nat_recursion.ml) covers 32 lemmas and 3 definitions. The incremental stock log is `.local/checkpoint-nat_recursion.log` on parent `e3c5d44`.

## 14d checkpoint — arithmetic built-ins

[LH_ARITHMETIC_HISTORY_SOUND](history/arithmetic_history.ml) allows any ordering of ordinary records, inductives, designations and arithmetic built-ins admitted by the program. It retains the raw postulate test. [Installation](history/arithmetic_install.ml) uses the predecessor Boolean and number encodings and the actual supported roles. [Publication](history/arithmetic_update.ml) uses the Nat peer computation proof for the reference bodies and the predecessor interpretation for typed conversions, including independent computations on all numeral pairs. Agreement transports these results without using the fresh head. It preserves the computation equations and the old table on all granted keys. [The handler](history/primitive_update.ml) takes a fallback for the quotient and text cases, still to be implemented.

The [audit](checks/stage14_arithmetic_history.ml) covers 18 lemmas and 3 definitions. The incremental stock log is `.local/checkpoint-arithmetic_history.log` on parent `6e6e03e`.

## 14d checkpoint — postulate witnesses at their own prefixes

[LH_RAW_PREFIX](history/raw_prefix.ml) shows that neither the fold nor the tests through a prefix see raw entries outside its ordinary postulate keys. [LH_CHOICE_AX](history/choose_raw.ml) identifies one raw table with a forward traversal choosing each witness at publication. Repeated grants in one record share a value. Freshness prevents a later record issuing the key again. [LH_CHOICE_AT](history/choice_position.ml) recovers the selected value at any split with the original predecessor table.

[LH_SELECTIVE_AX](history/selective_test.ml) requires membership proofs for selected keys under **earlier** tests alone. It leaves exactly the tests for the other keys, using their original raw values in the new history. Matching and discharging the three concrete postulates remains open.

The [audit](checks/stage14_raw_prefix.ml) covers 18 lemmas and 7 definitions. The incremental stock log is `.local/checkpoint-raw_prefix.log` on parent `e7149bf`.

## 14d checkpoint — the actual keys for text and quotients

[The issuing record](history/builtin_witness.ml) fixes the signature and supplies a checked valuation at each built-in key. [LH_OFLIST_KEY](history/oflist_grant.ml) uses type formation before the role exists. [LH_TEXT_KEYS](history/text_keys.ml) then gives List, nil and cons at zero whenever ofList exists. [LH_VOCAB_GRANTED](history/role_uniqueness.ml) concludes that all one-level globals in a checked vocabulary have grants even when the text shortcut applies.

[LH_HISTORY_QUOTIENT_KEYS](history/quotient_signature.ml) gives each dependency actually read by the stored type. Induction uses mk at the source level. Lift reads identity at the target level, which carries the reflexivity grant with it. Lift's own type does not use mk. In the computation case recover that key from the supplied introduction. These are source facts. Evaluating the families, publishing the operations and proving the residual domains are further steps.

The [audit](checks/stage14_builtin_grants.ml) covers 28 lemmas and 4 definitions. The incremental stock log is `.local/checkpoint-builtin_grants.log` on parent `090c3c7`.

## 14d checkpoint — List and identity at actual levels

[The fibre proof](history/granted_fibres.ml) aligns the public family parameters with the stored constructor site. [LH_HISTORY_IDENTITY](history/identity_fibre.ml) gives the proposition code of endpoint equality for each granted level. [LH_GRANTED_CTOR](history/granted_constructor.ml) returns the actual constructor computation on legal semantic arguments. [LH_HISTORY_LIST](history/list_model.ml) supplies membership and public node equations for nil and cons at each granted instance. The same file proves that the resulting encoding of finite lists of legal elements is injective.

The [audit](checks/stage14_designated_fibres.ml) covers 15 lemmas and 2 definitions. The incremental stock log is `.local/checkpoint-designated_fibres.log` on parent `2b8ea7c`.

## 14d checkpoint — concrete text carriers and conversions

[The level-one data codes](history/text_carriers.ml) use the two declaration numbers as owner labels, the constant zero profile and ordered fields of coded scalars. [The code laws](history/text_types.ml) and [List decoding](history/text_encoding.ml) recover scalar sequences uniquely. [The two functions](history/text_functions.ml) use zero outside the scalar range and the empty string outside the image of legal lists. In particular the List conversion does not depend on ofNat.

[LH_HISTORY_STRINGS](history/text_expansion.ml) recovers the operations at the real List grant, given the four assignments and the byte table. All bytes use the chosen expansion. `LH_BYTE_VALUE_AT` specializes this total choice to the unique decoding at each valid literal. Installing those assignments in the handler and preserving them through history are still open.

The [audit](checks/stage14_text_carriers.ml) covers 24 lemmas and 15 definitions. The incremental stock log is `.local/checkpoint-text_carriers.log` on parent `60b8a16`.

## 14d checkpoint — histories with arithmetic and text

[LH_TEXT_HISTORY_SOUND](history/text_history.ml) permits ordinary, inductive, designation, arithmetic and text records in any checked order, with the original postulate test. [The table lemma](history/table_history.ml) uses the current update's agreement before its primitive laws have been established. It recovers the actual table at each earlier publication. [The text update](history/text_update.ml) computes the assigned operation from that table. [The export proof](history/text_export.ml) checks its type and invokes the concrete string model when the final role enables all byte entries. All previously issued values survive.

The [audit](checks/stage14_text_history.ml) covers 23 lemmas and 7 definitions. The incremental stock log is `.local/checkpoint-text_history.log` on parent `177e590`.

## 14d checkpoint — all program transactions

[LH_COMBINED_HISTORY_SOUND](history/combined_history.ml) removes the fragment condition. It uses the concrete block and primitive handler, `oc_sizes k`, a checked program and its raw postulate test. It returns a live realization, predicate completeness, equality soundness and agreement with every prefix.

[The quotient types](history/quotient_typed.ml) use restricted product congruence and the original level assignments. [The binder proof](history/quotient_binders.ml) checks each actual supplied argument, including respectfulness at the correct identity level. [The domain proof](history/quotient_domains.ml) applies in every agreeing caller, including newly enabled uses of old constructors. [The update](history/quotient_update.ml) publishes only granted tuples. [The quotient step](history/quotient_history.ml) reuses the other branches and the table agreement invariant.

The [audit](checks/stage14_combined_history.ml) covers 31 lemmas and 6 definitions. The incremental stock log is `.local/checkpoint-combined_history.log` on parent `6816a07`.

## 14d checkpoint — the concrete interpretation of an admitted history

Start with [LH_ADMITTED_SOUND](history/concrete_invariant.ml). For a given size witness and an `lh_admitted` history it selects the archive once, before the postulates and judgments. Every raw assignment passing the tests yields the same concrete procedure at all prefixes. The result gives liveness, the equality and typing interpretation, agreement and the invariant at every split. Use `LH_HISTORY_INV_ELIM` for the retained facts. The invariant and handler have been constructed.

[Caller laws](history/history_callers.ml) cover transparent bodies, primitives, grants and constructors. [Block publication](history/history_publication.ml) recovers the nested predicates, actual constructor outputs and induction hypotheses. [The selected pack](history/history_pack.ml) records both field vectors and the common semantic answer. [The resulting equations](history/history_equations.ml) supply the public curried peer, temporary signature checks, methods and a single observer bank across earlier splits. These proofs discharge the 21 implementation obligations from predicate restoration through retention. They leave the written-source comparison and special postulate work separate.

The [audit](checks/stage14_history_interface.ml) covers 25 lemmas and 3 definitions. The incremental stock log is `.local/checkpoint-history_interface.log` on parent `49bb7d0`.

## 14d checkpoint — source postulates and separation

[Read the two main theorems](history/interpretation.ml). `LH_CHECKED_INTERPRETATION` is for independently checked transactions. `LH_ADMITTED_INTERPRETATION` extracts one archive from the scheduled admission predicate before any choice of additional postulates. Both give [the interpretation](history/separation.ml) and the retained data at each prefix. The separation clauses include distinct sort codes, the five classes of values, data profiles, exact product overlap and recovery of the original semantic relation from a positive quotient at a granted key. Equality of sorts in a source context requires a fitting assignment.

[The three signature patterns](history/usual_types.ml) use [ordinary predicate constructors](history/usual_families.ml) with literal telescopes. [The selector](history/usual_keys.ml) checks these shapes and the actual grants at the issuing prefix. A declaration's name alone confers nothing. [LH_USUAL_INSTANCES](history/usual_instances.ml) eliminates exactly the selected tests. `lh_only_usual` makes the remaining condition vacuous. A different encoding of the same postulate still needs the general membership test unless its match is proved.

The [audit](checks/stage14_usual_interpretation.ml) covers 19 lemmas and 15 definitions. The incremental stock log is `.local/checkpoint-usual_interpretation.log` on parent `d782628`.

## 14d checkpoint — three source coverage tests

[Grant vectors](history/grant_cover.ml) give a necessary and sufficient test for exact membership. They include a negative result for two same-arity names and a positive extension theorem preserving the precise postulate tests. [Singleton support](history/singleton_support.ml) covers zero classifiers and larger ceilings at a fixed signature. [The missing-grant example](history/template_gap.ml) rules out general removal of the template flag. [Canonical rows](history/row_projection.ml) preserve published data and [the original equation](history/original_row.ml) at any assignment with the actual pack key. See [the scope of these results](../docs/source-review.md#three-tests-before-claiming-coverage) before applying them.

The [audit](checks/stage14_source_tests.ml) covers 23 lemmas and 6 definitions. The incremental stock log is `.local/checkpoint-source_tests.log` on parent `e0031c1`.

## 14d checkpoint — Supported proof fields and larger checking bounds

[Derivation lifting](history/ceiling_rules.ml) preserves the signature, role choice, block and equation tests. [Status specialization](history/status_bound.ml) uses the actual validated keys and erases the other template instances. [Check lifting](history/ceiling_checks.ml) covers the family, expansion, positivity, comparison and ordinary cases. The [audit](checks/stage14_scope_bound.ml) covers 30 lemmas and 6 definitions. The incremental stock log is `.local/checkpoint-scope_bound.log` on parent `4e8e2db`.

## 14d checkpoint — From stored arguments to checked transactions

[Binder checks](history/written_binders.ml) start at matching positions in the two lists. The [row projection](history/written_rows.ml) retains the typed comparison and derives the generated child contexts. [Transaction translation](history/written_block.ml) preserves public output at every sufficiently large ceiling. The [audit](checks/stage14_stored_block.ml) covers 14 lemmas and 9 definitions. The incremental stock log is `.local/checkpoint-stored_block.log` on parent `92605f6`.

## 14d checkpoint — Independent source records and every history prefix

[History translation](history/written_grants.ml) fixes the program before the auxiliary bound and preserves all splits. [Postulate tests](history/written_postulates.ml) use the original assignments. [LH_FULL_HISTORY](history/full_history.ml) gives interpretation, the retained prefix invariant and agreement. `LH_WR_EQUATION` applies this at the original ceiling and `LH_WR_USUAL` supplies the usual postulates. The [audit](checks/stage14_full_history.ml) covers 18 lemmas and 8 definitions. The incremental stock log is `.local/checkpoint-full_history.log` on parent `5baeea2`.

## 14d checkpoint — Original validation nodes and regression proofs

[The family argument](history/valuation_family.ml) specializes the typed judgment in its own predecessor. The HOL proof permits the checked keys and bounds to vary at each assignment. [LH_VALIDATED_HISTORY](history/independent_nodes.ml) needs no supplied public items, grant vectors or common schedule. [Examples](history/coverage_examples.ml) include the missing grant, the independent caller and the complete two-index block. The [audit](checks/stage14_validation_nodes.ml) covers 24 lemmas and 6 definitions. The incremental stock log is `.local/checkpoint-validation_nodes.log` on parent `9b1c2c6`.

## 14d checkpoint — Constructor parameters and changing keys

[The scope proof](history/constructor_scope.ml) locates every field after the common parameters and its exact preceding fields. The stored spelling also gives semantic uniqueness by alignment. [The changing-key example](history/varying_status.ml) has one permitted key at each valuation and an unbounded level argument. The [audit](checks/stage14_constructor_scope.ml) covers 7 lemmas and 2 definitions. The incremental stock log is `.local/checkpoint-constructor_scope.log` on parent `bf583d2`.

## 14d follow-up — Different parameter spellings

[The parameter checks](history/parameter_checks.ml) retain the two distinct contexts. The first expanded parameter telescope is the shared one. Constructor typing and size use the stored prefix. The example has X declared at Prop and at Sort (imax u 0), with a dependent proof field of type X. Both spellings pass at ceiling one. The [audit](checks/stage14_parameter_checks.ml) covers four lemmas. The incremental log is `.local/checkpoint-parameter_checks.log` on parent `af43778`.

## Replay and resume

**Resume the loaded session with [incremental checkpoints](#incremental-checkpoints).** The historical batch notes and the list of loads below document how the initial results were obtained. Do not run the file list in a session that already contains them.

The initial batch used `bash scripts/replay.sh` in Ubuntu WSL. The [driver](replay.ml) loads the 50 initial history modules in dependency order. The [audit](checks/stage14.ml) checks 301 distinct closed results, comparing all 241 proved lemma conclusions with explicit HOL statements. The other 60 results are definitions. The development reuses HOL Light list recursion, lists and finite sets, `FINITE_UNIONS`, `FINITE_IMAGE`, `list_of_set`, choice, arithmetic and the earlier project library. No new datatype or global axiom is introduced.

The first checkpoint's fresh batch log is `.local/hol-replay.VxAYjKNy.log`. The separate session log is `.local/interactive14a.log`. The interactive session loaded the first 45 files from scratch, then the last five in dependency order. Reconnection checked 397 lemma statements from stages 13 and 14a together and the stock audit. The only axioms are `ETA_AX`, `SELECT_AX` and `INFINITY_AX`. The hypothesis `oc_sizes k` remains explicit where needed.

The header work adds 19 modules and a [second audit](checks/stage14_headers.ml) with 46 lemma conclusions and ten definitions. The cumulative fresh batch log is `.local/hol-replay.YzIEfI9z.log`. The same live session loaded those modules and rechecked all 287 stage 14 lemma statements and the stock audit in `.local/headers14.log`. The two audits together cover 357 distinct closed results.

The [specialization audit](checks/stage14_specialization.ml) adds 48 lemmas and 11 definitions in 20 modules. The three checks now cover 335 lemmas and 81 definitions. The session loaded the new files and reran all three checks and the stock audit in `.local/specialization14.log`. The cumulative batch log is `.local/hol-replay.J1k0pE5L.log`.

The [positive restoration audit](checks/stage14_restoration.ml) adds 12 lemmas and six definitions in seven modules. The live session log is `.local/restoration14.log` and the cumulative batch log is `.local/hol-replay.14o2QfqX.log`. The four Stage 14 audits cover 347 lemmas and 87 definitions.

The [predicate audit](checks/stage14_predicates.ml) adds eight lemmas and one definition in six modules. The five Stage 14 checks cover 355 lemmas and 88 definitions. The updated live session loaded through positive restoration from scratch in `.local/live14b.log`, then checked the predicate checkpoint in `.local/predicates14.log`. The cumulative batch log is `.local/hol-replay.31VsQBoq.log`.

The [retention audit](checks/stage14_retention.ml) adds eight lemmas in six modules. To keep the Stage 9 names available, the Stage 14 constructor comparison is now `LH_SPECIALIZED_PARALLEL` and the decoded cases lemma is `LH_DIRECT_DECODED_CASES`. The live session rechecked Stages 9 and 12 and all six Stage 14 audits in `.local/retention14.log`. A combined check found 451 distinct closed history results, comprising 363 lemmas and 88 definitions. The cumulative batch log is `.local/hol-replay.SYLRGYr7.log`.

The [transfer audit](checks/stage14_transfer.ml) adds 34 lemmas and five definitions. The live replay in `.local/history14.log` began with a fresh session through retention. The cumulative batch log is `.local/hol-replay.bUAHUaBY.log`.

The [paths audit](checks/stage14_paths.ml) adds 22 lemmas and five definitions. The eight audits cover 419 lemmas and 98 definitions. The live replay is in `.local/history14.log` and the cumulative batch log is `.local/hol-replay.15zrIzlG.log`.

The [repacking audit](checks/stage14_repacking.ml) adds ten lemmas and two definitions, bringing Stage 14 to 429 lemmas and 100 definitions. The live session log is `.local/history14.log` and the cumulative batch log is `.local/hol-replay.Hw6AeTPo.log`.

The [predicate publication audit](checks/stage14_publication.ml) adds nine lemmas and one definition. The ten Stage 14 audits cover 438 lemmas and 101 definitions. The combined live check in `.local/history14.log` verified 539 distinct closed results, including the strengthened `LH_LATER_AT`. The batch through that point is `.local/hol-replay.fuWmmyFI.log`.

The [prefix audit](checks/stage14_paint.ml) adds 17 lemmas and one definition. The eleven Stage 14 inventories now list 455 lemmas and 102 definitions. Fresh batch through this checkpoint in `.local/hol-replay.ST15ocTX.log`.

The [origins audit](checks/stage14_origins.ml) adds four lemmas, bringing the Stage 14 inventories to 459 lemmas and 102 definitions. The fresh replay in `.local/hol-replay.Hrjv9Buu.log` also checks the revised induction at Stage 12. Reload from a clean process after the change to `lh_prior_blocks`.

The clean cumulative batch through the [history interface](history/interface.ml) is `.local/hol-replay.ffq939rf.log`. Use `tmux attach -t '=lean-hol-u4'` for the revised definitions. The earlier `lean-hol-audit14` predates the U4 change. Run `bash scripts/replay-size.sh` separately for the [four-axiom application check](application/size_audit.ml). The sessions `lean-hol-history` and `lean-hol-stage14b` predate the mask and induction changes. The earlier session `lean-hol-stage14a` stops at positive restoration and has the previous lineage definition. At the prompt use

```ocaml
lh_load "checks/stage14.ml";;
lh_load "checks/stage14_headers.ml";;
lh_load "checks/stage14_specialization.ml";;
lh_load "checks/stage14_restoration.ml";;
lh_load "checks/stage14_predicates.ml";;
lh_load "checks/stage14_retention.ml";;
lh_load "checks/stage14_transfer.ml";;
lh_load "checks/stage14_paths.ml";;
lh_load "checks/stage14_repacking.ml";;
lh_load "checks/stage14_publication.ml";;
lh_load "checks/stage14_paint.ml";;
lh_load "checks/stage14_origins.ml";;
lh_load "checks/stage14_interface.ml";;
lh_load "checks/stage14_selection.ml";;
lh_load "checks/stage14_supply.ml";;
lh_load "checks/stage14_owner.ml";;
lh_load "checks/stage14_issued.ml";;
lh_load "checks/stage14_positive_history.ml";;
lh_load "checks/stage14_catalogue.ml";;
lh_load "checks/stage14_selected.ml";;
lh_load "checks/stage14_cuts.ml";;
lh_load "checks/stage14_boundary.ml";;
lh_load "checks/stage14_evidence.ml";;
lh_load "checks/stage14_positions.ml";;
lh_load "history/stack_read.ml";;
lh_load "history/two_indices.ml";;
lh_load "checks/stage14_slots.ml";;
lh_load "history/example_derivations.ml";;
lh_load "history/two_families.ml";;
lh_load "history/two_admission.ml";;
lh_load "checks/stage14_admission.ml";;
lh_load "history/curry_asks.ml";;
lh_load "history/slot_build.ml";;
lh_load "history/slot_peer.ml";;
lh_load "history/two_calls.ml";;
lh_load "checks/stage14_calls.ml";;
lh_load "history/observer_support.ml";;
lh_load "history/row_defaults.ml";;
lh_load "history/component_tags.ml";;
lh_load "history/ordinary_entry.ml";;
lh_load "checks/stage14_row_stack.ml";;
lh_load "history/generated_layer.ml";;
lh_load "history/row_support.ml";;
lh_load "history/byte_support.ml";;
lh_load "history/delta_support.ml";;
lh_load "history/note_support.ml";;
lh_load "checks/stage14_note_support.ml";;
lh_load "history/spine_masks.ml";;
lh_load "history/ordinary_calls.ml";;
lh_load "history/ordinary_action.ml";;
lh_load "checks/stage14_ordinary_action.ml";;
lh_load "history/numeral_source.ml";;
lh_load "history/closed_carrier.ml";;
lh_load "history/role_mask.ml";;
lh_load "history/terminal_clear.ml";;
lh_load "checks/stage14_clearance.ml";;
lh_load "history/quotient_slots.ml";;
lh_load "history/quotient_clear.ml";;
lh_load "history/quotient_observer.ml";;
lh_load "checks/stage14_quotient_slots.ml";;
lh_load "history/direct_records.ml";;
lh_load "history/direct_entry.ml";;
lh_load "history/instructions.ml";;
lh_load "history/mixed_bank.ml";;
lh_load "checks/stage14_mixed_bank.ml";;
lh_load "history/entry_names.ml";;
lh_load "history/entry_freshness.ml";;
lh_load "history/table_routes.ml";;
lh_load "history/block_instruction.ml";;
lh_load "history/issued_notes.ml";;
lh_load "history/public_bank.ml";;
lh_load "checks/stage14_public_bank.ml";;
lh_load "history/public_node.ml";;
lh_load "history/dispatch_height.ml";;
lh_load "history/public_policy.ml";;
lh_load "history/base_shape.ml";;
lh_load "history/masked_fields.ml";;
lh_load "checks/stage14_dispatch_policy.ml";;
lh_load "history/source_dimensions.ml";;
lh_load "history/represented_rows.ml";;
lh_load "history/transport_nodes.ml";;
lh_load "checks/stage14_represented_rows.ml";;
lh_load "history/retained_facts.ml";;
lh_load "history/constructor_values.ml";;
lh_load "history/two_roots.ml";;
lh_load "checks/stage14_two_roots.ml";;
lh_load "history/two_binders.ml";;
lh_load "history/two_constructor.ml";;
lh_load "history/two_recursor.ml";;
lh_load "history/two_values.ml";;
lh_load "history/two_accept.ml";;
lh_load "checks/stage14_two_accept.ml";;
lh_load "history/two_exports.ml";;
lh_load "history/two_records.ml";;
lh_load "history/two_system.ml";;
lh_load "history/two_supply.ml";;
lh_load "history/two_installed.ml";;
lh_load "history/two_live.ml";;
lh_load "checks/stage14_two_live.ml";;
lh_load "history/result_walk.ml";;
lh_load "history/owner_laws.ml";;
lh_load "history/constructor_terminal.ml";;
lh_load "history/simple_constructor.ml";;
lh_load "checks/stage14_constructor_terminal.ml";;
lh_load "history/supply_values.ml";;
lh_load "history/constructor_sites.ml";;
lh_load "checks/stage14_constructor_sites.ml";;
lh_load "history/singleton_sites.ml";;
lh_load "history/kept_constructors.ml";;
lh_load "checks/stage14_constructor_uses.ml";;
lh_load "history/constructor_keys.ml";;
lh_load "history/publish_constructors.ml";;
lh_load "history/constructor_data.ml";;
lh_load "checks/stage14_constructor_data.ml";;
lh_load "history/prior_uses.ml";;
lh_load "history/skeleton_values.ml";;
lh_load "history/skeleton_data.ml";;
lh_load "history/pack_skeleton.ml";;
lh_load "checks/stage14_pack_skeleton.ml";;
lh_load "history/method_insertion.ml";;
lh_load "history/method_targets.ml";;
lh_load "checks/stage14_method_insertion.ml";;
lh_load "history/compiled_node.ml";;
lh_load "history/restored_connected.ml";;
lh_load "history/restored_output.ml";;
lh_load "checks/stage14_restored_output.ml";;
lh_load "history/copy_grant.ml";;
lh_load "history/site_exact.ml";;
lh_load "history/copy_exact.ml";;
lh_load "checks/stage14_copy_exact.ml";;
lh_load "history/copied_call.ml";;
lh_load "history/original_call.ml";;
lh_load "history/written_call.ml";;
lh_load "history/constructor_output.ml";;
lh_load "checks/stage14_constructor_output.ml";;
lh_load "history/pack_fixed.ml";;
lh_load "history/pack_copy.ml";;
lh_load "history/pack_meanings.ml";;
lh_load "history/pack_output.ml";;
lh_load "checks/stage14_pack_output.ml";;
lh_load "history/trace_types.ml";;
lh_load "history/section_domains.ml";;
lh_load "history/input_sections.ml";;
lh_load "checks/stage14_input_sections.ml";;
lh_load "history/branch_parallel.ml";;
lh_load "history/input_vector.ml";;
lh_load "history/branch_section.ml";;
lh_load "checks/stage14_branch_sections.ml";;
lh_load "history/child_order.ml";;
lh_load "history/branch_answers.ml";;
lh_load "history/ordered_sections.ml";;
lh_load "checks/stage14_ordered_sections.ml";;
lh_load "history/class_path.ml";;
lh_load "history/method_elim.ml";;
lh_load "checks/stage14_method_elim.ml";;
lh_load "history/branch_levels.ml";;
lh_load "history/hypothesis_levels.ml";;
lh_load "checks/stage14_hypothesis_levels.ml";;
lh_load "history/shared_walk.ml";;
lh_load "history/stored_shared.ml";;
lh_load "history/pack_shared.ml";;
lh_load "checks/stage14_pack_shared.ml";;
lh_load "history/motive_elim.ml";;
lh_load "history/pack_indices.ml";;
lh_load "history/pack_motives.ml";;
lh_load "history/selected_shared.ml";;
lh_load "checks/stage14_selected_shared.ml";;
lh_load "history/field_classifiers.ml";;
lh_load "history/pack_fields.ml";;
lh_load "checks/stage14_pack_recover.ml";;
lh_load "history/port_data.ml";;
lh_load "history/pack_sections.ml";;
lh_load "checks/stage14_pack_sections.ml";;
lh_load "history/rule_elim.ml";;
lh_load "history/pack_methods.ml";;
lh_load "history/large_recovery.ml";;
lh_load "history/pack_solution.ml";;
lh_load "checks/stage14_pack_solution.ml";;
lh_load "history/peer_end.ml";;
lh_load "history/major_walk.ml";;
lh_load "history/peer_curry.ml";;
lh_load "history/shared_solution.ml";;
lh_load "history/selected_peer.ml";;
lh_load "checks/stage14_selected_peer.ml";;
lh_load "history/peer_dispatch.ml";;
lh_load "history/peer_publication.ml";;
lh_load "history/generated_live.ml";;
lh_load "history/published_pack.ml";;
lh_load "checks/stage14_published_pack.ml";;
lh_load "history/recur_ports.ml";;
lh_load "history/recur_vector.ml";;
lh_load "history/pack_recursion.ml";;
lh_load "history/compact_calls.ml";;
lh_load "history/compact_rows.ml";;
lh_load "history/published_rows.ml";;
lh_load "checks/stage14_published_rows.ml";;
lh_load "history/supplied_peers.ml";;
lh_load "history/supplied_meaning.ml";;
lh_load "history/supplied_view.ml";;
lh_load "history/supplied_recursion.ml";;
lh_load "checks/stage14_supplied_peers.ml";;
lh_load "history/view_stack.ml";;
lh_load "history/supply_layout.ml";;
lh_load "history/pack_realize.ml";;
lh_load "history/supplied_rule.ml";;
lh_load "history/pack_supplied.ml";;
lh_load "checks/stage14_supplied_rule.ml";;
lh_load "history/peer_instance.ml";;
lh_load "history/peer_backing.ml";;
lh_load "history/pack_agreement.ml";;
lh_load "history/record_call.ml";;
lh_load "checks/stage14_peer_instance.ml";;
lh_load "history/selected_instance.ml";;
lh_load "history/prior_instance.ml";;
lh_load "history/block_restored.ml";;
lh_load "history/restored_peers.ml";;
lh_load "history/restored_uses.ml";;
lh_load "checks/stage14_restored_peers.ml";;
lh_load "history/block_export.ml";;
lh_load "history/publish_restored.ml";;
lh_load "history/restored_rows.ml";;
lh_load "checks/stage14_publish_restored.ml";;
lh_load "history/simple_restored.ml";;
lh_load "history/simple_block.ml";;
lh_load "history/two_general.ml";;
lh_load "checks/stage14_simple_block.ml";;
lh_load "history/pair_substitution.ml";;
lh_load "history/pair_view.ml";;
lh_load "history/view_tail.ml";;
lh_load "history/pair_written.ml";;
lh_load "checks/stage14_pair_written.ml";;
lh_load "history/pair_installations.ml";;
lh_load "history/past_reading.ml";;
lh_load "history/history_written.ml";;
lh_load "history/mixed_copy_rows.ml";;
lh_load "checks/stage14_mixed_copy_rows.ml";;
lh_load "history/row_scan.ml";;
lh_load "history/pair_visits.ml";;
lh_load "history/field_access.ml";;
lh_load "history/scanned_access.ml";;
lh_load "history/paired_fields.ml";;
lh_load "checks/stage14_paired_fields.ml";;
lh_load "history/back_address.ml";;
lh_load "history/rigid_visit.ml";;
lh_load "history/cut_endpoint.ml";;
lh_load "checks/stage14_cut_endpoint.ml";;
lh_load "history/history_spine.ml";;
lh_load "history/site_content.ml";;
lh_load "history/cut_policy.ml";;
lh_load "checks/stage14_cut_policy.ml";;
lh_load "history/matched_indices.ml";;
lh_load "history/compact_stop.ml";;
lh_load "history/paint_chain.ml";;
lh_load "history/paint_product.ml";;
lh_load "history/descent_data.ml";;
lh_load "history/descent_route.ml";;
lh_load "history/field_route.ml";;
lh_load "history/sample_descent.ml";;
lh_load "checks/stage14_sample_descent.ml";;
lh_load "history/active_names.ml";;
lh_load "history/moving_step.ml";;
lh_load "history/history_neutral.ml";;
lh_load "history/marked_frames.ml";;
lh_load "history/residual_path.ml";;
lh_load "history/marked_unfold.ml";;
lh_load "history/marked_cases.ml";;
lh_load "checks/stage14_residual_path.ml";;
lh_load "history/walk_push.ml";;
lh_load "history/finite_paint.ml";;
lh_load "history/paint_scan.ml";;
lh_load "history/place_paint.ml";;
lh_load "history/exact_site.ml";;
lh_load "history/paired_scan.ml";;
lh_load "checks/stage14_paired_scan.ml";;
lh_load "history/scan_heads.ml";;
lh_load "history/quiet_scan.ml";;
lh_load "history/earlier_silent.ml";;
lh_load "history/scan_targets.ml";;
lh_load "history/scan_inputs.ml";;
lh_load "checks/stage14_scan_observations.ml";;
lh_load "history/scan_observers.ml";;
lh_load "history/selected_compare.ml";;
lh_load "history/compare_node.ml";;
lh_load "history/paired_start.ml";;
lh_load "history/history_painted_start.ml";;
lh_load "history/placed_descent.ml";;
lh_load "checks/stage14_paired_start.ml";;
lh_load "history/return_input.ml";;
lh_load "history/observed_origin.ml";;
lh_load "history/installed_return.ml";;
lh_load "history/twin_fields.ml";;
lh_load "history/history_origin.ml";;
lh_load "checks/stage14_history_origin.ml";;
lh_load "history/installed_target.ml";;
lh_load "history/row_origins.ml";;
lh_load "history/expanded_origins.ml";;
lh_load "history/origin_access.ml";;
lh_load "history/history_replay_origins.ml";;
lh_load "checks/stage14_replay_origins.ml";;
lh_load "history/prior_coordinate.ml";;
lh_load "history/link_prior.ml";;
lh_load "history/history_prior.ml";;
lh_load "history/predicate_at.ml";;
lh_load "history/prior_owner.ml";;
lh_load "history/history_copy_data.ml";;
lh_load "checks/stage14_history_copy_data.ml";;
lh_load "history/predicate_call.ml";;
lh_load "history/earlier_predicate.ml";;
lh_load "history/history_predicate.ml";;
lh_load "history/predicate_advance.ml";;
lh_load "history/history_restored.ml";;
lh_load "history/history_block.ml";;
lh_load "checks/stage14_history_block.ml";;
lh_load "history/hit_selected.ml";;
lh_load "history/clear_parameters.ml";;
lh_load "history/installed_selected_heads.ml";;
lh_load "history/private_scan_heads.ml";;
lh_load "history/origin_parameters.ml";;
lh_load "history/alias_rebase.ml";;
lh_load "checks/stage14_selected_headers.ml";;
lh_load "history/joint_watch.ml";;
lh_load "history/origin_setup.ml";;
lh_load "history/ghost_extension.ml";;
lh_load "history/public_notes.ml";;
lh_load "history/joint_overlays.ml";;
lh_load "history/comparison_pair.ml";;
lh_load "history/observed_target.ml";;
lh_load "history/watched_origins.ml";;
lh_load "checks/stage14_watched_origins.ml";;
lh_load "history/painted_asks.ml";;
lh_load "history/painted_build.ml";;
lh_load "history/single_unmasked.ml";;
lh_load "history/projection_tag.ml";;
lh_load "history/projection_calls.ml";;
lh_load "history/projected_record.ml";;
lh_load "history/marked_projection.ml";;
lh_load "history/scope_projections.ml";;
lh_load "checks/stage14_marked_projection.ml";;
lh_load "history/quotient_paint.ml";;
lh_load "history/quotient_method.ml";;
lh_load "history/quotient_records.ml";;
lh_load "history/marked_quotient.ml";;
lh_load "history/scope_quotients.ml";;
lh_load "history/scope_dispatch.ml";;
lh_load "history/scope_watch.ml";;
lh_load "history/watch_earlier.ml";;
lh_load "checks/stage14_marked_quotient.ml";;
lh_load "history/stable_roles.ml";;
lh_load "history/stable_values.ml";;
lh_load "history/scope_bytes.ml";;
lh_load "history/scope_delta.ml";;
lh_load "history/frozen_bank.ml";;
lh_load "history/frozen_scope.ml";;
lh_load "history/frozen_instructions.ml";;
lh_load "checks/stage14_frozen_instructions.ml";;
lh_load "history/numeric_key.ml";;
lh_load "history/numeric_row.ml";;
lh_load "history/structure_values.ml";;
lh_load "history/row_modes.ml";;
lh_load "history/history_dispatch.ml";;
lh_load "checks/stage14_history_dispatch.ml";;
lh_load "history/policy_response.ml";;
lh_load "history/supplied_row_reads.ml";;
lh_load "history/slot_responses.ml";;
lh_load "history/position_response.ml";;
lh_load "history/paint_major.ml";;
lh_load "history/site_responses.ml";;
lh_load "history/marked_recursor.ml";;
lh_load "history/response_peers.ml";;
lh_load "history/residual_actions.ml";;
lh_load "checks/stage14_recursor_responses.ml";;
lh_load "history/comparison_access.ml";;
lh_load "history/prefix_observers.ml";;
lh_load "history/prefix_facts.ml";;
lh_load "history/observed_history.ml";;
lh_load "history/block_from_prefixes.ml";;
lh_load "history/handler_raw.ml";;
lh_load "history/static_facts.ml";;
lh_load "history/realized_prefix.ml";;
lh_load "history/block_handler.ml";;
lh_load "history/core_history.ml";;
lh_load "checks/stage14_core_history.ml";;
lh_load "history/counting_nodes.ml";;
lh_load "history/closed_constructors.ml";;
lh_load "history/numeric_designations.ml";;
lh_load "history/role_extensions.ml";;
lh_load "history/role_dependencies.ml";;
lh_load "history/designation_operations.ml";;
lh_load "history/designation_steps.ml";;
lh_load "history/role_history.ml";;
lh_load "checks/stage14_role_history.ml";;
lh_load "history/semantic_computation.ml";;
lh_load "history/nat_view.ml";;
lh_load "history/nat_supply.ml";;
lh_load "history/nat_registration.ml";;
lh_load "history/successor_shape.ml";;
lh_load "history/nat_record.ml";;
lh_load "history/retained_peer.ml";;
lh_load "history/nat_signature.ml";;
lh_load "history/nat_recursion.ml";;
lh_load "checks/stage14_nat_recursion.ml";;
lh_load "history/builtin_pages.ml";;
lh_load "history/builtin_extension.ml";;
lh_load "history/arithmetic_install.ml";;
lh_load "history/arithmetic_update.ml";;
lh_load "history/primitive_update.ml";;
lh_load "history/arithmetic_history.ml";;
lh_load "checks/stage14_arithmetic_history.ml";;
lh_load "history/raw_prefix.ml";;
lh_load "history/choose_raw.ml";;
lh_load "history/choice_position.ml";;
lh_load "history/selective_test.ml";;
lh_load "checks/stage14_raw_prefix.ml";;
lh_load "history/list_registration.ml";;
lh_load "history/identity_registration.ml";;
lh_load "history/builtin_origin.ml";;
lh_load "history/oflist_grant.ml";;
lh_load "history/text_keys.ml";;
lh_load "history/role_uniqueness.ml";;
lh_load "history/quotient_keys.ml";;
lh_load "history/builtin_witness.ml";;
lh_load "history/quotient_signature.ml";;
lh_load "checks/stage14_builtin_grants.ml";;
lh_load "history/granted_fibres.ml";;
lh_load "history/identity_fibre.ml";;
lh_load "history/granted_constructor.ml";;
lh_load "history/list_constructors.ml";;
lh_load "history/list_model.ml";;
lh_load "checks/stage14_designated_fibres.ml";;
lh_load "history/text_carriers.ml";;
lh_load "history/text_types.ml";;
lh_load "history/text_encoding.ml";;
lh_load "history/text_functions.ml";;
lh_load "history/text_expansion.ml";;
lh_load "checks/stage14_text_carriers.ml";;
lh_load "history/table_history.ml";;
lh_load "history/text_table.ml";;
lh_load "history/text_update.ml";;
lh_load "history/keep_operations.ml";;
lh_load "history/text_entries.ml";;
lh_load "history/text_export.ml";;
lh_load "history/text_history.ml";;
lh_load "checks/stage14_text_history.ml";;
lh_load "history/quotient_inputs.ml";;
lh_load "history/quotient_typed.ml";;
lh_load "history/quotient_binders.ml";;
lh_load "history/quotient_entries.ml";;
lh_load "history/quotient_domains.ml";;
lh_load "history/quotient_update.ml";;
lh_load "history/quotient_export.ml";;
lh_load "history/quotient_history.ml";;
lh_load "history/combined_history.ml";;
lh_load "checks/stage14_combined_history.ml";;
lh_load "history/concrete_invariant.ml";;
lh_load "history/history_callers.ml";;
lh_load "history/history_publication.ml";;
lh_load "history/history_pack.ml";;
lh_load "history/history_equations.ml";;
lh_load "checks/stage14_history_interface.ml";;
lh_load "history/usual_families.ml";;
lh_load "history/usual_types.ml";;
lh_load "history/usual_keys.ml";;
lh_load "history/usual_instances.ml";;
lh_load "history/separation.ml";;
lh_load "history/interpretation.ml";;
lh_load "checks/stage14_usual_interpretation.ml";;
lh_load "history/grant_cover.ml";;
lh_load "history/singleton_support.ml";;
lh_load "history/template_gap.ml";;
lh_load "history/row_projection.ml";;
lh_load "history/original_row.ml";;
lh_load "checks/stage14_source_tests.ml";;
lh_load "history/ceiling_rules.ml";;
lh_load "history/status_bound.ml";;
lh_load "history/ceiling_checks.ml";;
lh_load "checks/stage14_scope_bound.ml";;
lh_load "history/written_binders.ml";;
lh_load "history/written_rows.ml";;
lh_load "history/written_block.ml";;
lh_load "checks/stage14_stored_block.ml";;
lh_load "history/written_grants.ml";;
lh_load "history/written_postulates.ml";;
lh_load "history/full_history.ml";;
lh_load "checks/stage14_full_history.ml";;
lh_load "history/valuation_family.ml";;
lh_load "history/independent_nodes.ml";;
lh_load "history/coverage_examples.ml";;
lh_load "checks/stage14_validation_nodes.ml";;
lh_load "history/constructor_scope.ml";;
lh_load "history/varying_status.ml";;
lh_load "checks/stage14_constructor_scope.ml";;
lh_load "history/parameter_checks.ml";;
lh_load "checks/stage14_parameter_checks.ml";;
lh_check_stock ();;
LH_NODE_PRESENTATION;;
LH_HISTORY_KEYS;;
LH_PLAIN_SOURCE;;
LH_INSTALL_TARGETS;;
LH_EXPANDED_LIVE;;
LH_EXPANDED_ROW;;
LH_BLOCK_CORRESPONDENCE;;
LH_COMPARISON_LIVE;;
LH_COMPARISON_PUBLIC;;
LH_COMPARISON_ROOT;;
LH_COMPARISON_ROW;;
LH_SPECIALIZED_PARALLEL;;
LH_RESTORE_PUBLIC;;
LH_RESTORE_PREDICATE;;
LH_RETAIN_PUBLIC;;
LH_RETAIN_UNNESTED;;
LH_FAMILY_TRANSFER;;
LH_MARKED_INPUT;;
LH_PREDICATE_PATHS;;
LH_INSTALLED_BRANCH;;
LH_INSTALLED_PRESENTATION;;
LH_MATCHED_REPLAY;;
LH_PREDICATE_UNNESTED;;
LH_PREDICATE_TRANSFER;;
LH_PAINT_BETA;;
LH_PAINT_ENDPOINT;;
LH_HISTORY_POSITIVE;;
LH_HISTORY_CATALOGUE;;
LH_SELECTED_SAMPLE;;
LH_DISCOVERY_CUT;;
LH_CUT_VALUE;;
LH_CUT_CONTENT;;
LH_WRAPPER_TRACE;;
LH_DUPLICATE_TEST;;
LH_POSITION_TEST;;
LH_PAINT_READ;;
LH_STACK_PAINT;;
LH_STACK_METHOD;;
LH_TWO_INDEX_TEST;;
LH_TWO_PACK_OK;;
LH_TWO_ADMITTED;;
LH_TWO_ISSUED;;
LH_SLOT_PEER_CALL;;
LH_TWO_INSTALLED_CALL;;
LH_TWO_INDEPENDENT_CALL;;
LH_NOTES_SUPPORT_AT;;
LH_SLOT_PROGRAM;;
LH_HISTORY_ROW_STACK;;
LH_BACKED_ROW_SUPPORT;;
LH_HISTORY_NOTE_SUPPORT;;
LH_CLEAR_SPINE_IFF;;
LH_PREFIX_ASKS;;
LH_ORDINARY_ACTION;;
LH_CLOSED_CARRIER;;
LH_HISTORY_CLEARANCE;;
LH_CLASS_UNMASKED;;
LH_MK_UNMASKED;;
LH_SPINE_BEFORE_LAST;;
LH_HISTORY_Q_RESPONSES;;
LH_Q_BANK_PURE;;
LH_Q_BANK_OBSERVERS;;
LH_DIRECT_RESTORE;;
LH_DIRECT_CALL;;
LH_DIRECT_INSTRUCTION;;
LH_MIXED_BANK;;
LH_HISTORY_ENTRY_NAMES;;
LH_HISTORY_TABLE;;
LH_ISSUED_GROUP;;
LH_ISSUED_BLOCK;;
LH_ISSUED_DELTA;;
LH_ISSUED_BYTES;;
LH_HISTORY_NOTE_BANK;;
LH_NODE_CONTENTS_AT;;
LH_NODE_ROW_AT;;
LH_DISPATCH_HEIGHT_AT;;
LH_MAJOR_MODE_AT;;
LH_POLICY_AT;;
LH_MASKED_FIELDS;;
LH_NUMERIC_VIEW;;
LH_HISTORY_DIMENSIONS;;
LH_DIRECT_PUBLIC_NODE;;
LH_PRED_PUBLIC_STAR;;
LH_INSTALLED_NODES;;
LH_INSTALLED_ROW;;
LH_SITE_NODE;;
LH_PUBLIC_SUPPLIED;;
LH_TRANSPORT_NODES;;
LH_PAINT_PROJECT;;
LH_MATCHED_ORIGINS;;
LH_REMAINING;;
LH_MIXED_SOUND;;
LH_PROGRAM_INTERFACE;;
LH_FOREIGN_SCHEDULE;;
LH_HISTORY_INTERFACE;;
```

Checkpoint 14a is `aec89fa`. The temporary header checkpoint is `b9de873`.
