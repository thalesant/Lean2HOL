# Checked obligations for the bounded interpretation

Read upward from the native example or the general polymorphic compilation theorem. Each row names a result and the facts needed to use it. A `local` theorem is checked under its own hypotheses. A `closed` row also requires every listed dependency to be discharged. An `open` row would require a new proof. The graph records the mathematical argument for using the lemmas. The HOL driver supplies the separate ML load order.

The [revised design](remaining-proofs.md) gives the proof order and the [Stage 14 construction](stage14-construction.md) gives the local formulas and the [architecture review](architecture-review.md) gives the failure tests. The [marked-occurrence argument](marked-occurrences.md) details the most delicate comparison. Run `python3 scripts/check-obligations.py` for an inventory, `--ready` for the next proofs, with outstanding induction hypotheses shown explicitly, and `--release` to test completion. The last requires both a cumulative generic log and a separate application log. For incremental verification use the procedure in [Stage 16](../proofs/stage16.md). Run `bash scripts/review.sh` for the inventory tied to a fresh cumulative HOL replay. The checker only sees the declared obligations. It cannot prove that the list exhausts the mathematics.

| ID | State | Requires | Theorem | What must be established |
|---|---|---|---|---|
| archive | local | - | LH_FINITE_PRESENTATION | Extract the written program and grants from a scheduled history. |
| plainSuffix | local | - | LH_PLAIN_EXPOSURE | A plain descent is independent of the compact judgments, context and weakening. |
| plainBound | local | - | LH_PLAIN_WHOLE | The whole ordinary domain still needs its U4 comparison. |
| childBound | local | - | LH_CHILD_NEEDS_INPUT | A recursive exposure through a product still requires the compact input comparison. |
| foreign | local | - | LH_FOREIGN_SCHEDULE | The single grant at zero cannot be extracted with a common first assignment at one. |
| actualZero | local | - | LH_BOUNDED_PROOF_FIELD | Recover the actual bounded test when the field classifier is universally zero. |
| semanticZero | local | - | LH_SINGLETON_SEMANTIC_TEST | Supply the proof point at a zero instance or from any typing at Prop over the same live signature. |
| templateGap | local | keys | LH_TEMPLATE_GAP | Show why the template flag cannot simply be removed from a derivation even when a larger ceiling is available. |
| raiseRule | local | - | LH_WR_DERIVATION | Lift finite ground trees under increases of the bound or permission to use more instances of the same declarations. |
| raiseScan | local | raiseRule,plainBound,childBound | LH_WR_POSITIVE | Keep the original paths and compact witnesses when changing the internal bound. |
| statusBound | local | raiseRule,templateGap | LH_WR_STATUS_BOUND | Separate the actual support of a proof from template erasure at other assignments. |
| familySyntax | local | raiseRule | LH_WR_PUBLIC_LIST | Public items are determined by the transactions for every choice of their independent validating assignments. |
| familyStatus | local | familySyntax,statusBound | LH_SOURCE_STATUS | Specialize a polymorphic proof over the actual revalidated predecessors, allowing the supporting keys to vary. |
| missingStatus | local | statusBound,templateGap | LH_WR_MISSING_KEY | The erased-only counterexample still fails the validation test. |
| proofStatus | local | plainBound,childBound,actualZero,semanticZero,templateGap,statusBound,raiseScan,familyStatus,missingStatus | LH_SOURCE_SINGLETON | At a shared prefix with supported actual proof evidence the entire elimination check succeeds at all sufficiently large bounds. |
| exactGrants | local | archive | LH_GRANT_CRITERION | Characterize when full check vectors give exactly the requested grant membership. |
| splitGrants | local | exactGrants | LH_SPLIT_GRANT_OBSTRUCTION | Exhibit the incompatible asymmetric request for two signatures of arity one. |
| exactStep | local | exactGrants,retained | LH_COVER_ADVANCE | Choose the vectors before the raw assignment and preserve precisely the original postulate tests. |
| grantScope | local | foreign,archive,splitGrants,exactStep,writtenBlock | LH_SOURCE_GRANTS | Each complete validation supplies exactly its own public keys. The next environment is identical. |
| mergeOutputs | local | writtenBlock,familySyntax | LH_WR_EXTRACT | Compute items and extract all records directly from independent nodes with separately witnessed outputs. |
| foreignCall | local | mergeOutputs,foreign | LH_WR_FOREIGN | Accept the foreign-level use, with no common first caller assignment. |
| fieldFamily | local | familyStatus,mergeOutputs | LH_WR_FAMILY | Give the proof-field construction for independent validation nodes, with separate assignment-dependent bounds. |
| projectPack | local | - | LH_PROJECT_PACK | Check the canonical rows with the stored signatures and identical publication, given the generated child contexts and the original typed comparisons. |
| retainOriginal | local | projectPack,temporaryPeers | LH_RETAIN_ORIGINAL_ROW | Recover the original converted row in the actual public table, even at another assignment with the same pack key. |
| writtenSig | local | retainOriginal | LH_WR_SIG_CHECK | Derive the stored check from per-binder formations, comparison at equal positions and the whole equation. |
| writtenRow | local | retainOriginal | LH_WR_ROW_CHECK | Obtain child self-alignment and contexts from generated input formations with fresh original domains. |
| storedSyntax | local | writtenSig,writtenRow,proofStatus,retainOriginal | LH_SOURCE_STORED | Preserve literal signatures and all publication data while checking the generated bodies. |
| writtenBlock | local | storedSyntax,raiseScan | LH_WR_TRANSACTION_BOUND | Translate a written validation at all large internal bounds with exactly its original output. |
| parameterScope | local | fieldFamily | LH_WR_COMMON | Expansion preserves the first original telescope literally. |
| storedParameter | local | parameterScope | LH_EXPANDED_PARAMETERS | Separate the shared parameter telescope from ordinary checking in the stored prefix. |
| parameterExample | local | storedParameter | LH_BOTH_SPELLINGS | Check a dependent proof field in distinct universally equal sort spellings. |
| deltaAlias | local | storedParameter | LH_TRANSPARENT_NULLARY | A transparent alias of a nullary type constant unfolds in every valid context where it has the declared type and grant. |
| deltaField | local | deltaAlias,parameterExample | LH_TRANSPARENT_FIELD | Check a dependent proof field under a declared transparent alias of Prop and under Prop itself. |
| singleConstructor | local | parameterScope,fieldFamily,proofStatus | LH_WR_SINGLE_CTOR | Derive the full singleton elimination test from proof or index evidence at each field split. |
| alignedRecovery | local | statusBound | LH_WR_ALIGNED_RECOVERY | Equality of fields also follows semantically with proofs in the aligned stored parameter context. |
| changingKeys | local | fieldFamily | LH_WR_CHANGING_KEYS | A polymorphic proposition can use a different singleton key at each assignment without granting the others. |
| coverage | local | plainSuffix,plainBound,childBound,proofStatus,grantScope,storedSyntax,writtenBlock,foreignCall,fieldFamily,singleConstructor,alignedRecovery,changingKeys,parameterExample,deltaField | LH_SOURCE_COVERAGE | Translate the explicit source validation trees of lh_wr_history to one program independent of the checking bound. |
| keys | local | archive | LH_HISTORY_KEYS | Recover support and ownership through a finite prefix. |
| plain | local | archive | LH_PLAIN_SOURCE | Conditional realization for the ordinary fragment. |
| direct | local | keys | LH_INSTALL_TARGETS | Actual recursive targets are legal under the predecessor hypotheses. |
| shapeRange | local | keys | LH_COMPILED_INDICES | Obtain legality of the output and all ports from a shape alone, before choosing a filling. |
| positiveSystem | local | direct | LH_COMPILED_POSITIVE | Keep the direct distinction, connectedness, class and all fiber equations together, instantiated with actual fixed argument meanings. |
| predicateSystem | local | direct | LH_COMPILED_PREDICATE | Keep the connected proof-valued system and all fiber equations for the chosen rows. |
| rootScope | local | select | LH_ROOT_LIVE | Use the original header environment with live root values, agreement and application. |
| comparisonScope | local | rootScope | LH_COMPARISON_LIVE | Keep realization of the expanded comparison signature for all verification parameters along with the inverse equations. |
| comparisonInputs | local | comparisonScope | LH_COMPARISON_INPUTS | Obtain completeness for the loaded codes using the chosen descriptor fallback. |
| legalReturn | local | comparisonInputs | LH_INDEX_RETURN | Return each legal comparison index to the predecessor via agreement. |
| publicAt | local | comparisonInputs,legalReturn | LH_PUBLIC_AT | Identify the loaded and public codes at legal indices. |
| repackAll | local | comparisonInputs | LH_REPACK_ALL | Obtain both the compact choice and the exact actual-field characterization of written rows. |
| readVector | local | - | LH_WALK_SEQUENCE | Read the ordered values in a completed binder walk. |
| runVector | local | readVector | LH_RUN_TELESCOPE | Apply a curried terminal operation under formation and membership for every fitting stack. |
| align | local | direct | LH_SPECIALIZED_PARALLEL | Compare written constructor telescopes under specialization. |
| select | local | keys | LH_HISTORY_SELECTION | Select an actual grant witness by transaction and numerical tuple, independent of the caller. |
| peerBase | local | select | LH_PEER_BASE | Recover the base installation and the pack at its own levels, with the same base selection on overlapping grants. |
| walk | local | supplied,align | LH_K52_WALK | Recover earlier shared parameters and compare every specialized index domain once lookup and the prefix are identified. |
| owner | local | select,align,walk | LH_SPECIALIZED_OWNER | Use earlier grants to recover all required legal parameter walks, including auxiliary components. |
| installedOwner | local | owner | LH_INSTALLED_OWNER | Recover the specific prefix, installation, shared and private walks, and index comparisons for any key in an actual later block. |
| data | local | installedOwner | LH_FAMILY_TRANSFER | Transfer the positive laws at agreeing tables. |
| call | local | data,walk | LH_DATA_CALL | Read earlier laws at the later call, preserving the first field even when the constructor has no complete argument list. |
| published | local | installedOwner,select | LH_HISTORY_ROOT | The fold with public headers retains the chosen earlier table on the vocabulary needed for transfer. |
| positive | local | call,published | LH_HISTORY_POSITIVE | Derive the positive laws by history length at every installation over a ready prefix with the header handler. |
| restored | local | positive | LH_POSITIVE_RESTORED | Identify every legal positive descriptor with the public application, including the copies. Export the original laws. |
| clear | local | - | LH_BETA_UNMASKED | A typed lambda avoids any mask confined to data nodes. |
| observer | local | - | LH_SIMULTANEOUS_PEERS | Solve a pure simultaneous observer program with specified instructions. |
| primitiveWatch | local | clear | LH_PRIMITIVE_WATCH | Combine primitive observations, given the observer inputs. |
| scopedNotes | local | keys | LH_NOTES_SUPPORT_AT | Compare scoped terms at equal formal coordinates with two tables and projection maps agreeing on the symbols read. |
| rowScope | local | scopedNotes | LH_ROW_INPUT_SCOPE | Count the shared and field binders in a checked computation row and recover both scope conditions. |
| publicRow | local | slotProgram,select | LH_BACKED_ROW_SUPPORT | Supply both scopes and the actual record vocabulary for every generated row of the backed installation. |
| textReads | local | scopedNotes | LH_BYTE_SUPPORT | Recover Nat from the ofNat declaration and verify the closed expansion at all bytes. |
| bodyReads | local | scopedNotes | LH_DELTA_SUPPORT | Derive closure and the vocabulary read by a transparent body at a declared key. |
| support | local | publicRow,textReads,bodyReads | LH_HISTORY_NOTE_SUPPORT | Establish public support from the checked history for generated rows, transparent bodies and byte expansions. |
| spineClear | local | clear | LH_CLEAR_SPINE_IFF | Reduce clearance of a typed spine to its terminal value. |
| spineMask | local | spineClear,currySlots | LH_PREFIX_ASKS | Evaluate a typed spine with just the terminal mask. |
| buildCall | local | buildSlots,spineMask | LH_PREFIX_BUILD | Obtain the masked constructor record from its entry on the typed spine. |
| ordinaryAction | local | buildCall,slotProgram,tagLookup | LH_ORDINARY_ACTION | Prove the ordinary explicit constructor branch at an unmasked major given the two entries. |
| designatedBlock | local | keys | LH_NUMERAL_PROGRAM | Trace either arithmetic designation to its checked closed block. |
| closedCarrier | local | designatedBlock,positive | LH_CLOSED_CARRIER | Recover the actual carrier of a closed singleton positive family of height one. |
| clearance | local | closedCarrier | LH_HISTORY_CLEARANCE | Separate the guarded Nat and Bool carrier mask from proofs and every other public owner. |
| classClear | local | clearance,spineClear | LH_CLASS_UNMASKED | Exclude a terminal type in any class from the mask. |
| quotientClear | local | clearance | LH_MK_UNMASKED | Exclude a quotient introduction at both zero and positive levels. |
| beforeMajor | local | spineMask | LH_SPINE_BEFORE_LAST | Derive clearance up to the major of a typed spine. |
| methodSlot | local | positions | LH_STACK_METHOD | Locate the global method under later arguments in a right-growing list. |
| slotRead | local | methodSlot,readRow | LH_STACK_PAINT | Remove the major and index slots for both values and observations, then open the selected row. |
| indexRead | local | slotRead,counter | LH_TWO_INDEX_TEST | Read the second of two equal ordinary field values through the generated indexed row. |
| emptyMethod | local | slotRead | LH_STACK_EMPTY | Handle an empty field vector and the result mask. |
| numeralMethod | local | slotRead | LH_TWO_NUMERAL | Check a numeral-valued method on the same indexed row. |
| twoFamily | local | indexRead | LH_TWO_FAMILIES | Check the two-index header and constructor using finite source derivations. |
| twoExpansion | local | twoFamily | LH_TWO_EXPANSION | Verify discovery and expansion with no older registrations. |
| twoPositive | local | twoFamily | LH_TWO_POSITIVE | Check both plain fields and both compact result arguments. |
| twoPack | local | twoPositive,twoExpansion | LH_TWO_PACK_OK | Check telescope formation and alignment and the generated computation row. |
| twoAdmission | local | twoPack | LH_TWO_ADMITTED | Admit the two-index block with generated peer from the empty history. |
| twoIssued | local | twoAdmission | LH_TWO_ISSUED | Find the peer signature, grant and group in the resulting environment. |
| currySlots | local | slotRead | LH_CURRY_ASKS | Recover the complete value and observation stacks from any admissible input list. |
| buildSlots | local | currySlots | LH_SLOT_BUILD_CALL | Drop parameters and retain distinct field records on a fully applied constructor. |
| tagSlots | local | currySlots,buildSlots | LH_SLOT_PEER_CALL | Read exactly one permitted tag at an ordinary component under arbitrary admissible inputs. |
| twoBank | local | twoIssued,tagSlots | LH_TWO_BANK_LAWS | Supply a pure simultaneous solution for this one-block observer. |
| indexedCall | local | twoBank,indexRead | LH_TWO_INSTALLED_CALL | Evaluate the admitted group's five-argument recursor application with the two-index observer. |
| independentCall | local | indexedCall | LH_TWO_INDEPENDENT_CALL | Observe only the second field when both indices have empty evidence. |
| tagLookup | local | independentCall | LH_HISTORY_TAG_ROW | Recover the unique generated row by component and public constructor name, including copies. |
| stack | local | tagLookup,emptyMethod,numeralMethod | LH_HISTORY_ROW_STACK | Evaluate the saturated ordinary entry at its numerical tuple for any published group and admissible constructor inputs. |
| slotProgram | local | stack,rowScope | LH_SLOT_PROGRAM | On scoped templates recover the source peer program independently of the stack defaults. |
| directSlots | local | currySlots,slotRead | LH_DIRECT_CALL | Compute a direct row at its numerical tuple given the ordinary field and row functions. |
| directFields | local | directSlots,buildSlots | LH_DIRECT_RESTORE | Show that individually masked projections recover every admissible input record of a constructor. |
| directRule | local | directSlots | LH_DIRECT_INSTRUCTION | Establish finite dependence and purity for direct entries. |
| mixedBank | local | observer,stack,qPure,directRule | LH_MIXED_BANK | Solve the simultaneous equations for any single-valued registry of pure, finitely dependent instructions. |
| entryNames | local | keys | LH_HISTORY_ENTRY_NAMES | Prove pairwise distinctness of names that reserve a public observer instruction, including transparent arithmetic bodies. |
| routes | local | entryNames,mixedBank | LH_HISTORY_TABLE | Route global keys to their owning item and every byte key to its own instruction. |
| issuedNotes | local | routes | LH_ISSUED_NOTES_EXISTS | Supply the public equations given any finitely dependent and pure peer instructions. |
| issuedGroup | local | entryNames,issuedNotes | LH_ISSUED_GROUP | Recover the actual ordinal of a peer from the public name. |
| issuedBlock | local | entryNames,issuedNotes | LH_ISSUED_BLOCK | Give headers empty records and constructors their parameter and field arities. |
| issuedDelta | local | support,issuedNotes | LH_ISSUED_DELTA | Evaluate the transparent body at the caller's actuals and local inputs. |
| issuedBytes | local | support,issuedNotes | LH_ISSUED_BYTES | Obtain byte observations for every caller and byte list when text is present. |
| bank | local | issuedGroup,issuedBlock,issuedDelta,issuedBytes | LH_HISTORY_NOTE_BANK | Construct a simultaneous public solution for any per-key choice of ordinary or direct peer instructions. |
| nodeRow | local | tagLookup | LH_NODE_ROW_AT | Decode a represented public node to its fields and its global generated row by local ordinal. |
| maskedOwner | local | clearance,nodeRow | LH_HISTORY_MASK_OWNER | Recover either arithmetic designation from a masked represented node. |
| maskedFields | local | closedCarrier,maskedOwner | LH_MASKED_FIELDS | Prove closure of the numerical mask under extracting fields, even before operations have been installed. |
| numericView | local | designatedBlock | LH_NUMERIC_VIEW | Prove that a specialized numerical owner has two constructors and cannot be a singleton. |
| keyHeight | local | keys | LH_DISPATCH_HEIGHT_AT | Evaluate the original owner's height at the numerical tuple of a specialized copy. |
| structureMode | local | keyHeight | LH_MAJOR_MODE_AT | Recover the K or structure test for a nonexplicit major in its registered signature. |
| projected | local | directFields | LH_PROJECT_RECORDS | Compute masked structure evidence from projections of a reconstructed major. |
| policyAt | local | structureMode,nodeRow,projected,bank | LH_POLICY_AT | Specify a single public policy and reduce its tests at the supplied row. |
| dimensions | local | keys | LH_HISTORY_DIMENSIONS | Preserve the constructor ordinal, public name, index count and field count at every actual group row. |
| directNode | local | nodeRow | LH_DIRECT_PUBLIC_NODE | Identify the node of a concrete direct rule from its label, row and stored fields before hiding witnesses. |
| siteNode | local | dimensions,keyHeight | LH_SITE_NODE | Given the installed constructor equations, recover the proof point or exact public node of the constructor at a typed site. |
| transportNodes | local | keys | LH_TRANSPORT_NODES | Reuse installed equations under static extensions or unchanged keys outside template mode, keeping the caller's value table fixed. |
| retainedRoles | local | keys | LH_PREFIX_ROLES | Retain the choice of every earlier role at the completed prefix. |
| scopeNumMask | local | retainedRoles,clearance | LH_SCOPE_NUM_MASK | Use the final Nat and Bool mask even in temporary signatures over a shorter prefix. |
| scopeBytes | local | retainedRoles,support | LH_SCOPE_BYTES | Transfer the chosen byte equation when text roles actually exist in the earlier scope. |
| scopeDelta | local | bank,support | LH_SCOPE_DELTA | Evaluate a transparent body on the vocabulary from its earlier supported declaration. |
| freezeBank | local | bank,policyAt,projectionTag | LH_FREEZE_BANK | Fix one public solution using the recorded mask, tags and policy. |
| frozenGroup | local | freezeBank,overlayPublic | LH_FROZEN_GROUP | Read each earlier group entry on the temporary table using the same public solution. |
| frozenScope | local | scopeNumMask,scopeBytes,scopeDelta,frozenGroup,scopeWatch | LH_FROZEN_SCOPE | Assemble all watch clauses except peer response at a temporary table with its earlier constructor and use data. |
| frozen | local | freezeBank,frozenScope | LH_FROZEN_INSTRUCTIONS | Choose a single solution before all splits, preserving public group equations, projections, quotients and conditional watch on both scopes. |
| numericKey | local | designatedBlock,keptCall | LH_NUMERIC_KEY | Use the arity of the registered header to force the actual granted constructor key to be empty. |
| numericRow | local | numericKey,numericView,dimensions | LH_NUMERIC_ROW | Use the earlier header key to transport the typed major to the public numeric carrier, including roles designated later. |
| rowModes | local | structureMode,projectionTag,projected | LH_ROW_MODES_AT | Separate explicit and rebuilt structures and preserve the actual field list or constructor record for each policy test. |
| modes | local | frozen,policyAt,numericRow,rowModes,maskedFields,siteNode,scopeNodes | LH_HISTORY_DISPATCH | On every legal site in an agreeing static extension of a prefix with retained constructor data, connect public policy tests to the actual source major. |
| policyResponse | local | policyAt,directSlots,directFields,stack | LH_MODE_RESPONSE | Evaluate all dispatch modes with independent observations and the actual field records. |
| suppliedReads | local | support,peerBacking | LH_SUPPLIED_ROW_READS | Trace the exact level grant to the publishing record and recover scope and reads for the row. |
| responses | local | modes,ordinaryAction,classClear,supplied,readRow,projection,policyResponse,suppliedReads | LH_HISTORY_SLOT_RESPONSES | Obtain the positional response in the temporary reader for each supplied site. |
| positionResponse | local | responses,slotProgram,paintedAsks | LH_POSITION_RESPONSE | Read the opened generated row on independently marked argument lists. |
| siteResponses | local | responses,dimensions | LH_HISTORY_SITE_RESPONSES | Keep the two public names, constructor instruction, mask implications and value equality for each call. |
| paintMajor | local | paintedBuild,directFields | LH_PAINT_MAJOR | Extract the residual fields from the actual major or from its rebuilt projections. |
| markedRecursor | local | paintMajor,positionResponse,siteResponses | LH_MARKED_RECURSOR | Produce the marked reduct using legal values and independently marked fields. |
| responsePeers | local | markedRecursor,ordinaryAction | LH_RESPONSE_PEERS | Specialize to empty marking and recover all four ordinary actions. |
| qResponses | local | currySlots | LH_HISTORY_Q_RESPONSES | Compute induction and lift with separate records for both carrier and relation positions and the intervening respect proof. |
| qObserver | local | beforeMajor,quotientClear | LH_Q_BANK_OBSERVERS | Derive the typed observer from the three granted instructions and actual quotient domains. |
| qPure | local | observer | LH_Q_BANK_PURE | Prove quotient instructions pure at every key. |
| prefixObserver | local | residualActions,watchEarlier,markedRecursor | LH_PREFIX_OBSERVER | Check marked reduction under the ghost extension at an earlier split. |
| prefixSelection | local | residualActions,watchSelected | LH_PREFIX_SELECTION | Apply the same watch to the selected temporary header at the full prefix. |
| common | local | prefixObserver,prefixSelection,residualActions,frozen,responses,qResponses,qObserver,primitiveWatch,projectionTable,watchSelected,scopeWatch | LH_COMMON_OBSERVERS | Restrict the same bank at one mask. Add temporary entries separately and derive the typed observer and selected scope on the actual signatures. |
| mixed | local | - | LH_PAINT_MIXED | A marked application leaves an unrelated formal use untouched. |
| plug | local | - | LH_PAINT_PLUG | Propagate choices through capture-free substitution. |
| value | local | plug | LH_PAINT_VALUE | First values agree at shifted assignments with the stipulated ghost value. |
| reflect | local | - | LH_CUT_SCOPE | A lifted substitution matching a weakening recovers the earlier parameter-scoped term and its exact specialization. |
| lowering | local | reflect | LH_ALIGNED_CUT | Given alignment with a recorded hit outside the supplied case, lower both the written term and its expansion and recover inherited content in the written term. |
| arity | local | ranks | LH_RECORDED_BOUNDARY | From the certified discovery get the nonempty prefix and the common parameter count in each earlier registration. |
| written | local | - | LH_WRITTEN_BOUNDARY | Outside the supplied case pull the prefix and its exact suffix back through level and term substitution. |
| boundary | local | arity,written,lowering | LH_DISCOVERY_CUT | For an outer hit on a specialized written spine with nonempty earlier parameter context, locate a paintable application inside the earlier expansion and preserve the suffix. |
| firstValue | local | boundary,align | LH_CUT_VALUE | Evaluate the lowered expansion under shifted assignments and transfer the written prefix using agreement and the earlier hit equations. |
| content | local | boundary,ranks | LH_CUT_CONTENT | Recover an original or private name in the cut using support and the earlier inverse equations. |
| wrapper | local | - | LH_WRAPPER_TRACE | The same key occurs twice. Only the second rewritten occurrence survives in the suffix. |
| pairCtor | local | align | LH_PAIR_CTOR | Compose substitutions under each binder in the scoped owner and retain the result terms at final depth. |
| pairView | local | pairCtor,supplyLayout | LH_PAIR_VIEW | Obtain exact written constructors at the same local ordinal through either earlier view. |
| viewTail | local | supplyLayout | LH_VIEW_TAIL | Compare view meanings on parameter slots only, independent of the unobserved stack tail. |
| pairRow | local | pairView,viewTail,catalogue | LH_PAIR_ROW | Invert the actual prefix and select a later row with this ordinal and the same constructor meaning. |
| pairCopy | local | align | LH_PAIR_COPY | Supply the later owner and specification from the private expansion. |
| pairWritten | local | pairRow,pairCopy,packBoth | LH_PAIR_WRITTEN | Move the identical fields and indices through two row readings at one public table. |
| pairInstalled | local | pairWritten,supplyLayout,pairCopy | LH_PAIR_INSTALLATIONS | Get both view layouts from checked installations and transfer each matching written row. |
| readCurrent | local | packBoth | LH_READ_CURRENT | Read all current rows at the selected public header table. |
| readPast | local | packBoth,installedOwner | LH_READ_PAST | Read the earlier rows at that table using the selected grant, actual prefix and composed assignment. |
| historyWritten | local | pairInstalled,readCurrent,readPast | LH_HISTORY_WRITTEN | Keep exact ordinals, constructor syntax and fields at an actual earlier split under retained constructor data and both sets of installation witnesses. |
| rowScan | local | align | LH_ROW_SCAN | Recover a written field and the complete list of its recorded visits in either view. |
| pairVisits | local | rowScan,historyWritten | LH_PAIR_VISITS | At each later field ordinal recover both original visits, expansions and the lifted written substitution. |
| fieldAccess | local | pairCtor | LH_SPECIAL_FIELD_ACCESS | Obtain term and level bounds and public support of a copied body from its grant and typed fixed arguments. |
| rowAccess | local | fieldAccess,rowScan | LH_ROW_ACCESS | Recover this support at the exact position for original and copied constructors. |
| pairFields | local | owner,installedOwner,align,pairWritten,historyWritten,pairVisits,rowAccess | LH_HISTORY_PAIRED_FIELDS | Given the matching row ordinals and constructor equality from historyWritten, recover both field visits and supports at each position. |
| backAll | local | pairFields | LH_BACK_ALL | Build a single inverse for all certified hits of the chosen earlier renaming. |
| backCoordinate | local | backAll | LH_BACK_COORDINATE | Invert each original or private endpoint with unchanged parameter variables at every depth. |
| olderReflect | local | arity | LH_OLDER_REFLECT | A registered family with an already named head was registered in the earlier prefix. |
| cutSpine | local | olderReflect,boundary | LH_CUT_SPINE | Classify the site under the two arity implications as a variable application or a temporary header at full parameter length. |
| cutEndpoint | local | cutSpine,backCoordinate | LH_CUT_ENDPOINT | Cancel weakening at the endpoint and apply the inverse at the site to identify the exact catalogue call given the lowered shape. |
| historySpine | local | cutSpine,olderReflect,arity | LH_HISTORY_SPINE | Obtain the formal or full temporary head at a selected site by reflection of registration and both arities. |
| siteContent | local | backAll,content | LH_SITE_CONTENT | Exclude private names in the written prefix and prove presence of an earlier header in its expanded image. |
| installedValue | local | firstValue | LH_INSTALLED_CUT_VALUE | Apply earlier hit values at their actual assignment, comparing parameter and level slots on their support. |
| policy | local | pairFields,boundary,firstValue,content,cutEndpoint,historySpine,siteContent,installedValue | LH_HISTORY_CUT_POLICY | Given both histories and site witnesses derive the cut value, inherited content, head form and endpoint implication across depths. |
| markedBoundary | local | policy,boundary | LH_MARKED_BOUNDARY | Retrieve that site and its suffix from a selected later hit outside the supplied case. |
| scanApply | local | boundary,wrapper | LH_SCAN_APPLY | At a certified application recover the exact hit or compute the two scans as an application. |
| suppliedNoTarget | local | scanApply | LH_SUPPLIED_NO_TARGET | Absence of the selected prefix under a supplied argument excludes an exact replacement by that target. |
| finitePaint | local | plug | LH_PAINT_FINITE | Restrict a completed painting to finitely many permitted sites while keeping the placements fixed. |
| placePaint | local | scanApply,finitePaint | LH_PLACE_PAINT | Recursively choose placements, preserving only the old scan where an unselected substitution erases arguments. |
| exactSite | local | markedBoundary,scanApply | LH_EXACT_SITE | Apply the boundary theorem at the actual node with empty suffix. |
| locatedPolicy | local | exactSite,policy | LH_LOCATED_POLICY | Keep depth, written and expanded sites, values, shape and endpoint addresses at every retained cut. |
| scan | local | placePaint,locatedPolicy,mixed,value,wrapper | LH_PAIRED_SCAN | Construct the finite policy and fixed field painting in the two histories under the earlier valuation and support hypotheses. |
| unselected | local | scanApply,common | LH_UNSELECTED_HIT | A nonselected exact hit has empty records on both the public and expanded application under the scan head laws. |
| quiet | local | unselected,suppliedNoTarget | LH_QUIET_SCAN | Preserve notes on a certified scan excluding the selected public prefixes under all binders. |
| suppliedNotes | local | quiet | LH_SUPPLIED_NOTES | Use the actual notes of the supplied argument, excluding a target by the nonsupplied premise. |
| earlierSilent | local | arity,unselected | LH_EARLIER_SILENT | At an earlier exact hit left public later, reflect its arity and exclude a shorter replacement. |
| selectedNode | local | scanApply,common | LH_SELECTED_NODE | Read the marker after shifting the whole saturated parameter call. |
| scanFields | local | pairFields | LH_SCAN_FIELDS | Push identical fields over the two stacks, preserving agreement on the supported slots. |
| rawCompare | local | scanFields,support | LH_RAW_COMPARE | Compare raw written values and notes with the specialized expression at the two actual assignments. |
| expandedCompare | local | rawCompare,quiet | LH_EXPANDED_COMPARE | Compare the earlier unmarked scan to the later written term at every pair of stacks. |
| selectedCompare | local | selectedNode | LH_SELECTED_COMPARE | The chosen ghost and the selected later expansion have the same first value and marker. |
| erasedCompare | local | expandedCompare,earlierSilent,unselected | LH_ERASED_COMPARE | Preserve the comparison at an unselected replacement in either scan. |
| compareNode | local | selectedCompare,erasedCompare,scan | LH_COMPARE_NODE | At a pair of applications handle both replacement cases or use both subterm comparisons. |
| start | local | compareNode,suppliedNotes,common | LH_PAIRED_START | Obtain both value and note equality on the chosen placement under arbitrary common pushes, given the scan observer hypotheses. |
| fieldStart | local | start,scanFields | LH_FIELD_START | Specialize at the observed field offset with the real records of the supplied parameters. |
| paintedStart | local | fieldStart,scan | LH_HISTORY_PAINTED_START | Produce one finite painting carrying every later sample across both histories under the comparison hypotheses. |
| beta | local | clear,value | LH_PAINT_BETA | Transport one painted beta step. |
| duplicate | local | mixed | LH_DUPLICATE_PLUG | Substitution can create identical raw arguments while leaving just one occurrence marked. |
| counter | local | duplicate | LH_DUPLICATE_TEST | Equal first values do not let a function on the raw term distinguish the two occurrences. |
| positions | local | counter | LH_POSITION_TEST | Test both selectors for a constructor with equal ordinary field values. |
| openRow | local | plug | LH_PAINT_OPEN | Open a scoped row with individually marked arguments and fields. |
| readRow | local | openRow,value,positions | LH_PAINT_READ | Read an ordinary constructor at its original values with notes indexed by residual position. |
| projection | local | value | LH_PAINT_PROJECT | Select the field on the marked subject given the constructor record and the original projection equation. |
| letStep | local | plug | LH_PAINT_LET | Preserve a chosen residual across a local let. |
| paintedAsks | local | spineMask,value | LH_PAINTED_PREFIX | Read observations from the marked argument vector and use the original typed spine for all mask tests. |
| paintedBuild | local | paintedAsks,buildSlots | LH_PAINTED_BUILD | Read the constructor with the legal field values and the marked notes in position order. |
| singleUnmasked | local | clearance,numericView,maskedOwner | LH_SINGLE_UNMASKED | A single constructor is outside the Nat and Bool mask, including the proof case. |
| projectionTag | local | keys | LH_PROJECTION_TAG_AT | Fix the tag once at the completed public prefix. |
| builderOverlay | local | bank,overlayPublic | LH_BUILDER_OVERLAY | Keep all earlier constructor instructions on a temporary table. |
| projectionCalls | local | projectionTag,singleUnmasked,transportNodes | LH_HISTORY_PROJECTION_CALLS | Read the exact singleton tag and recover clearance on a supplied call from installed nodes. |
| scopeNodes | local | keptNodes,transportNodes | LH_SCOPE_NODES | Transfer earlier constructors to their actual temporary signatures. |
| scopeProjections | local | projectionCalls,scopeNodes,builderOverlay | LH_SCOPE_PROJECTIONS | Supply the projection laws at an expanded table under the public mask and the corresponding local change of notes. |
| projectionTable | local | scopeProjections,paintedBuild | LH_OBS_PROJECTION_TABLE | Supply the ordinary projection clause for the observer. |
| markedProjection | local | scopeProjections,paintedBuild,projection | LH_MARKED_PROJECTION | Invert the painted constructor and keep the selected field with its own marks. |
| paintedClear | local | value | LH_PAINTED_CLEAR | Carry all mask tests through an application with marked arguments. |
| quotientMethod | local | paintedClear | LH_PAINTED_Q_METHOD | Recover the induction method or lift map from its painted call, retaining the separate respect proof for lift. |
| paintedQuotient | local | quotientMethod,qResponses | LH_PAINTED_QUOTIENT | Build the marked output with the actual representative and separately marked copies of the carrier and relation. |
| restrictedQ | local | bank | LH_ISSUED_Q_AT | Use only the earlier roles and their actual keys in the completed bank. |
| scopeQuotient | local | restrictedQ,overlayPublic,qObserver | LH_SCOPE_QUOTIENTS | Retain the primitive laws, quotient entries and all typed quotient observers on the temporary table. |
| markedQuotient | local | scopeQuotient,paintedQuotient | LH_MARKED_QUOTIENT | Transfer both quotient reductions to the marked output using equality only at the original site. |
| scopeDispatch | local | markedProjection,markedQuotient | LH_SCOPE_DISPATCH | Supply projection and quotient branches under the scope hypotheses, leaving recursor computation. |
| scopeWatch | local | primitiveWatch,projectionTable,scopeQuotient | LH_SCOPE_WATCH | Join the primitive watch and projection table on binder contexts. |
| watchSelected | local | scopeWatch,spineMask | LH_WATCH_SELECTED | Deduce both clearance tests and the selected scope from watch on binders with empty notes. |
| watchEarlier | local | scopeWatch,scopeDispatch | LH_WATCH_EARLIER | Reduce the earlier scope to watch on frames and the marked recursor instruction. |
| residualActions | local | responsePeers,frozenScope,siteResponses,qResponses,readRow,watchEarlier | LH_RESIDUAL_ACTIONS | Derive the site responses and ordinary watch at any agreeing temporary extension with retained constructor and use facts. |
| moving | local | - | LH_MOVING_STEP | In a context of assumptions, exclude a variable head and locate any active constant in the predecessor under the active name conditions. |
| neutral | local | policy,moving | LH_HISTORY_NEUTRAL | Derive those conditions and exclude a directed step on any weakened permitted head even with an arbitrary suffix. |
| markedFrame | local | neutral | LH_MARKED_STEP_FRAME | Carry residuals through all frames, including arbitrary successor depth on either operand. |
| markedUnfold | local | neutral,beta,letStep,value | LH_MARKED_UNFOLD | Handle beta, lets and local or global unfolding at the original typed site under the watch laws. |
| markedCases | local | common,markedUnfold,residualActions | LH_MARKED_CASES | Reduce all principal steps to the raw watch and the three dispatch families, using the masked result for arithmetic. |
| steps | local | markedFrame,markedCases | LH_RESIDUAL_PATH | Lift marked principal reductions to the single-step residual obligation through classifier changes and every frame. |
| temporarySteps | local | neutral,steps | LH_TEMPORARY_STEPS | Assemble the residual law in the earlier temporary signature under watch and dispatch hypotheses. |
| clean | local | plug | LH_PAINT_CLEAN | Exclude an actual inherited follow on the absent suffix. |
| endpoint | local | plug | LH_PAINT_ENDPOINT | Read an earlier prefix and its indices given the cut policy. |
| later | local | common,align | LH_SELECTED_BRANCH | Recover the selected branch assuming the observer laws for that target. |
| sample | local | later | LH_SELECTED_SAMPLE | Read an occupied later sample and recover its inputs, domain codes, target label and terminal indices. |
| matchedCount | local | pairInstalled,policy | LH_MATCHED_INDEX_COUNT | A matched public prefix at a copied target determines the same owner and number of indices in both expanded groups. |
| compactStop | local | endpoint,matchedCount | LH_COMPACT_STOP | Given the endpoint addresses and marker count, read the earlier compact indices from a successful stop. |
| residualChain | local | temporarySteps | LH_RESIDUAL_CHAIN | Lift the one-step residual obligation to any finite raw path by transitivity. |
| carryProduct | local | value | LH_CARRY_PI | A successful product observation consumes one actual input and extends the earlier stack with empty notes there. |
| plainDescent | local | clean,residualChain,carryProduct | LH_PLAIN_NO_SAMPLE | Rule out an observation along the full plain exposure including all products. |
| childDescent | local | compactStop,residualChain,carryProduct | LH_DESCENT_ROUTE | Recover the earlier compact route including the domain codes, input list and index values. |
| fieldSplit | local | branchContext | LH_FIELD_ALTERNATIVES | Recover either earlier exposure or a branch with its trace and stack at the exact observed offset. |
| fieldRoute | local | fieldSplit,plainDescent,childDescent | LH_FIELD_ROUTE | Recover the earlier branch without assuming it recursive and retain support for its compact reads. |
| routePrior | local | fieldRoute | LH_ROUTE_PRIOR | Move the route to the predecessor and exhibit a port of the given witness using the observed inputs. |
| descent | local | routePrior,sample | LH_HISTORY_SAMPLE_DESCENT | Given the painted start, residual steps, observer and installation data, reconstruct the same witness's earlier input and the exact public prefix. |
| placedDescent | local | paintedStart,temporarySteps,matchedCount | LH_PLACED_DESCENT | Supply the descent data on the same placement given the observer, dispatch and count conditions. |
| parameterFrame | local | scanFields | LH_PARAMETER_FRAME | The actual parameter notes and an empty tail give a pure admissible earlier frame under support and value hypotheses. |
| returnWalk | local | pairInstalled | LH_RETURN_WALK | Transfer the same written field values to the expanded table with the fresh symbol by vocabulary agreement. |
| installedReturn | local | returnWalk,mixedRows | LH_INSTALLED_RETURN | Assemble the exact earlier walk, chosen trace and compact data of the applicable witness. |
| returnInput | local | descent | LH_RETURN_INPUT | Make both contexts the parameter context and read the earlier input of that witness. |
| observedOrigin | local | returnInput,parameterFrame,placedDescent | LH_OBSERVED_ORIGIN | Use the finite painting and the earlier frame together, retaining both the syntactic target and observed numerical indices. |
| twinFields | local | pairFields | LH_HISTORY_TWINS | Keep both visits at each later field offset in the expanded constructors. |
| twinOrigin | local | twinFields,observedOrigin | LH_TWIN_ORIGIN | Specialize the two scans to the actual observed later field. |
| origin | local | twinOrigin,installedReturn,sample,common,matchedCount,residualActions | LH_HISTORY_ORIGIN | Return the supplied case or the exact input of the same witness at an occupied later sample under the installed row and observer hypotheses. |
| matched | local | origin,mixedRows | LH_MATCHED_ORIGINS | Transfer this disjunction to rule replay on the matched written fields. |
| induction | local | matched | LH_ORIGIN_INDUCTION | Earlier induction uses exact syntax and actual input pairs. |
| tail | local | - | LH_PAD_CATALOGUE | Pad the out-of-range domain with a fresh, nonempty prefix. |
| ranks | local | owner | LH_CALL_RANK_CUT | Order public names by introducing record and mask every later name including those in the new block. |
| padding | local | tail | LH_NO_PAD_HEAD | A substituted call with a registered head cannot match any padded prefix. |
| catalogue | local | owner,tail,published | LH_HISTORY_CATALOGUE | Every actual copied prefix is nonempty and every legal index list gives a typed completion at the comparison table. |
| mixedPresentation | local | direct | LH_INSTALLED_PRESENTATION | Supply the later presentation at the mixed truth set before restoring copies. |
| mixedRows | local | mixedPresentation,historyWritten,owner,align | LH_MIXED_COPY_ROWS | Given the earlier generated presentation, split and constructor data, repack an applicable witness at every matching copy and prove the new requirements at mixed truth. |
| installedTarget | local | align | LH_INSTALLED_TARGET | Prove the selected target is in the actual expanded list before asking for observers. |
| rowTwins | local | twinFields | LH_ROW_TWINS | Supply both scans at the row numbers and local ordinals actually chosen. |
| rowOrigins | local | installedTarget,origin | LH_ROW_ORIGINS | Use one choice per real nonsupplied copy for all branches and occupied samples. |
| persistentReturn | local | installedReturn | LH_PERSISTENT_RETURN | Allow the earlier observer table to vary off the expanded vocabulary. |
| expandedOrigins | local | matched,rowTwins,rowOrigins,persistentReturn | LH_EXPANDED_ORIGINS | Apply the written comparison to the exact vector furnished by the earlier presentation. |
| originBlock | local | pairInstalled | LH_ORIGIN_BLOCK | Recover the nonempty parameter list and the earlier block entry from the copied key and walks. |
| replayOrigins | local | expandedOrigins,originBlock,historyWritten,mixedPresentation,common,residualActions | LH_HISTORY_REPLAY_ORIGINS | Supply the replay law for a concrete history split given earlier presentation, constructors and observed copies. |
| originalSyntax | local | pairInstalled | LH_ORIGINAL_SPECIALIZATION | Reconstruct the earlier original public prefix by level instantiation and feeding the actual terms. |
| originalTruth | local | rootScope,predicateSystem | LH_ORIGINAL_TRUTH | Read generated earlier truth from the root application at a legal index tuple. |
| priorCoordinate | local | originalSyntax,originalTruth | LH_PRIOR_COORDINATE | Use one earlier original for the syntax and for all true applications at that copy. |
| copiedDomain | local | installedOwner | LH_COPIED_DOMAIN | Transfer the entire legal index domain to the earlier original. |
| linkPrior | local | priorCoordinate,replayOrigins | LH_LINK_PRIOR | Package one earlier system with its rank cut, truth implication and replay proof. |
| hitSelected | local | backAll,arity | LH_HIT_SELECTED | The actual hit selects the private header exactly when its written prefix equals the target public call. |
| clearParameters | local | rootScope | LH_HEADER_PARAMETER_CLEAR | Keep the application clear through the parameters even when no index tuple exists. |
| installedSelected | local | hitSelected,clearParameters,common | LH_INSTALLED_SELECTED_HEADS | Read the selected marker from the true private header at that comparison. |
| earlierHeads | local | common | LH_EARLIER_SCAN_HEADS | Derive earlier scan silence from silent temporary and public family names. |
| laterHeads | local | hitSelected,common | LH_LATER_SCAN_HEADS | Derive the later scan law from silence away from the marked coordinate. |
| originParameters | local | walk,common | LH_ORIGIN_PARAMETERS | The supplied parameters use only the public vocabulary, so their real notes are pure. |
| rebaseAlias | local | backAll,walk | LH_ALIAS_REBASE | Transfer the earlier private and public alias calls to the table with the fresh name. |
| rebaseHits | local | rebaseAlias,comparisonScope | LH_REBASED_HITS | Keep every earlier hit equation on that table. |
| ghostExtension | local | ranks | LH_GHOST_EXTENSION | Take the spare name of the earlier expanded signature and install only the selected value at its empty key. |
| overlayPublic | local | freezeBank | LH_OVERLAY_PUBLIC | Silence the temporary names and add one exceptional head, preserving all named public keys. |
| overlayMatch | local | overlayPublic,ghostExtension | LH_OVERLAY_MATCH | The earlier original names are public family names later. Derive agreement without identifying the private names. |
| jointOverlays | local | overlayMatch | LH_JOINT_OVERLAYS | Use one pure public bank, two local changes and the same projection map. |
| comparisonPair | local | jointOverlays,common,residualActions | LH_COMPARISON_PAIR | Given the earlier observer and selected scope of those changes, supply the ghost, marker, silence and agreement. |
| originSetup | local | matchedCount,installedSelected,earlierHeads,laterHeads,originParameters,rebaseHits | LH_ORIGIN_SETUP | Derive the full scan observer and index laws at the actual history split. |
| observedTarget | local | originSetup,comparisonPair | LH_OBSERVED_TARGET | Supply every origin table at a nonsupplied target from the two scope laws. |
| watchedOrigins | local | observedTarget | LH_WATCHED_ORIGINS | Take the same implication over all earlier splits in this installation. |
| factsAdvance | local | keys | LH_FACTS_ADVANCE | Retain the constructor and operation facts at every preceding table without carrying any later mask. |
| watchedHistory | local | factsAdvance,common,comparisonScope | LH_WATCHED_HISTORY | Use one frozen bank across all requests at a given history. |
| observedBlock | local | watchedHistory,common,residualActions,watchedOrigins | LH_OBSERVED_HISTORY | Construct the two scope laws for one public bank at each nonsupplied target of the actual split and rank mask. |
| historyPrior | local | linkPrior,copiedDomain,ranks,published,observedBlock | LH_HISTORY_PRIOR | Recover the rank mask and agreement with the earlier installation at the actual split. |
| priorOwner | local | historyPrior,installedOwner | LH_PRIOR_OWNER | Use the earlier predicate result and selected owner to get a prior witness. |
| priorBlocks | local | priorOwner,padding | LH_HISTORY_PRIOR_BLOCKS | Supply prior witnesses only for nonempty copied domains. |
| copies | local | induction,replayOrigins,mixedRows,catalogue,ranks,padding,priorBlocks | LH_HISTORY_COPY_DATA | Obtain copy data given current constructors, earlier constructors and predicates and the block observers. |
| transfer | local | copies | LH_PREDICATE_TRANSFER | Restore predicates given copy data and local predicate laws. |
| predicateExport | local | select | LH_PRIOR_EXPORT | Read the earlier local predicate at any member and agreeing table. |
| predicateCall | local | predicateExport,call | LH_PREDICATE_CALL | Transport the earlier owner law at the assigned arguments and indices. |
| earlierPredicate | local | predicateCall,published,owner | LH_HISTORY_PREDICATE_CALL | Select the exact earlier installation with the stored predicate result. |
| predicateIntros | local | earlierPredicate,installedOwner | LH_HISTORY_PREDICATE_LAWS | Give all local predicate introductions at the current comparison. |
| predicateStep | local | transfer,owner,predicateIntros | LH_HISTORY_PREDICATE | Use copy data and local introductions to return the entire presentation, cases, public truth and local law given the earlier data and current observers. |
| prefixInduction | local | predicateAdvance,observedBlock | LH_PREDICATES_FROM_PREFIXES | Derive all earlier predicate results and the current one by strict prefix induction from retained constructor and use facts. |
| predicate | closed | prefixInduction,predicateAdvance,observedBlock,transfer,owner | LH_INSTALLED_PREDICATES | Establish the retained predicate result at every actual prefix in the history induction, supplying the observer and constructor assumptions of the step. |
| predicateStart | local | - | LH_PREDICATE_EMPTY | The empty prefix has no earlier predicate results or observer requests. |
| prefixPredicates | local | predicateStep,observedBlock | LH_PREFIX_PREDICATES | Close the current predicate result for every installation under the observed prefix hypothesis. |
| predicateAdvance | local | prefixPredicates,predicateStart | LH_PREDICATE_ADVANCE | Carry the complete predicate results into the strict prefixes of an extended history. |
| supplied | local | keys | LH_SUPPLIED_WALK | Relate membership in each supplied residual to a walk of semantic values in the stored telescope at any agreeing table, including later arguments. |
| basePred | local | direct | LH_PREDICATE_UNNESTED | Supply the predicate presentation, cases and truth in the empty key case. |
| baseExport | local | basePred | LH_PREDICATE_EXPORT | Export the local predicate laws at all agreeing tables from cases and truth. |
| readLabel | local | - | LH_READ_HEADER_LABEL | Extract the exact family label and profile from a valid positive type, including empty carriers. |
| make | local | readLabel | LH_LOCAL_MAKE | Read a positive constructor label from its result code and recover the public node and fields for valid vectors. |
| resultWalk | local | supplied,align,rootScope | LH_RESULT_WALK | Recover the old shared parameters and owner index walk from the checked constructor result in the root environment. |
| ownerIntro | local | make | LH_OWNER_INTRO | Introduce the exact constructor for either height using equality on the parameter slots. |
| terminalLaw | local | rootScope,runVector,readLabel,make,align,resultWalk,ownerIntro | LH_CONSTRUCTOR_TERMINAL | Under the local header laws compute each constructor at all semantic vectors, with arbitrary fitting tails and the correct local ordinal. |
| supplyValues | local | supplied | LH_WALK_TELESCOPE | Read the remaining telescope on any semantic field walk after specializing a caller prefix. |
| siteLaw | local | terminalLaw,supplied | LH_SITE_SATURATION | Given the lookup and root agreement, recover both walks, the result fibre, exact constructor equation and membership. |
| nodeLaw | local | siteLaw | LH_SITE_PUBLIC | Compute the public family and ordinal at a supplied instance, or the proof point at zero. |
| subjectLaw | local | siteLaw | LH_SINGLE_SUBJECT | Invert an arbitrary singleton subject into a valid field walk with the requested result indices. |
| siteCases | local | subjectLaw,supplyValues | LH_SITE_RECORD_CASES | Use independent parameter and header supplies to derive the residual telescope and record cases at a site. |
| siteBuilds | local | subjectLaw,siteLaw | LH_SITE_BUILDS | Establish the build clause, including the common unindexed label, at a site. |
| keptCall | local | keys,siteLaw | LH_KEPT_CALL | Recover the site, signatures and selected operation at the issued tuple from retained lookup data. |
| keptLater | local | keptCall | LH_KEPT_LATER | Carry the very same installation under table agreement and unchanged old keys. |
| keptCases | local | keptCall,siteCases | LH_KEPT_CASES | Derive public record cases when all listed constructors have retained lookup data. |
| keptBuilds | local | keptCall,siteBuilds | LH_KEPT_BUILDS | Derive the public build clause from retained lookup data. |
| keptNodes | local | keptCall,nodeLaw | LH_KEPT_NODES | Obtain installed nodes for the public environment from retained lookup data. |
| ctorKey | local | select,keys | LH_RECORD_CTOR_KEY | Recover a checked constructor's selected installation, sibling header grants and both exact signatures. |
| advanceCtor | local | ctorKey,terminalLaw | LH_ADVANCE_CTOR | Compute the curried constructor in the block continuation at its correct local ordinal. |
| publishCtor | local | advanceCtor,keptCall,ctorKey | LH_PUBLISH_CTOR | Establish retained data for a new constructor given the selected owner laws and agreement of the continuation. |
| simplePublish | local | publishCtor,simpleOwners | LH_SIMPLE_PUBLISH_CTOR | Discharge this premise for every selected positive instance and every zero instance without copies. |
| ctorDataStep | local | keptLater,keys | LH_CTOR_DATA_STEP | Extend the constructor and projection invariant at one transaction given agreement and new keys. |
| blockCtorData | local | ctorDataStep,publishCtor | LH_BLOCK_CTOR_DATA | Combine old and new keys for the actual block handler under owner laws and continuation agreement. |
| ctorUses | local | ctorDataStep,keptCases,keptBuilds,keptNodes | LH_CTOR_USES | Obtain cases, projections, builds, singleton uniqueness and installed nodes at every agreeing table. |
| terminal | closed | terminalLaw,siteLaw,select,keptLater,blockCtorData | LH_HISTORY_TERMINAL | Retain the exact saturated operation at the issued key and its chosen installation through every later agreeing extension. |
| constructors | closed | terminal,ctorUses | LH_HISTORY_CONSTRUCTORS | Given restored headers, install curried constructors, cases, fields, projections and structure equality. |
| nodeInstall | closed | constructors,directNode,keptNodes | LH_HISTORY_INSTALLED_NODES | Retain the concrete constructor equation at the installation and prove lh_installed_nodes in every agreeing table for the public prefix. |
| packFields | local | shapeRange | LH_COMPACT_CONSTRUCT | Repack actual fields and a compact choice as an applicable rule under the connectedness hypotheses. |
| revealFields | local | shapeRange | LH_COMPACT_FIELDS | Recover the actual fields of a compact witness. |
| truthFiber | local | - | LH_TRUTH_GENERATED | Identify the generated truth coordinates of the proof-valued system. |
| loadedEq | local | publicAt,legalReturn | LH_RESTORED_LOADED | Given restored code equality on legal indices, equate the loaded function to its descriptor on all indices by the fallback clause. |
| directMake | local | readLabel,make | LH_DIRECT_MAKE | Compute the entire node from a direct header at the shape output without assuming an inhabitant. |
| descriptorConnected | local | directMake,positiveSystem,predicateSystem | LH_DESCRIPTOR_CONNECTED | At both heights keep the compiled code, system, fibre, distinction when positive, and exact node equation. |
| connected | local | descriptorConnected,loadedEq,repackAll,positiveSystem,predicateSystem,shapeRange,truthFiber | LH_RESTORED_CONNECTED | Given restoration, transfer only legal port and output comparisons to the public codes. Keep connectedness on the compiled codes. |
| rowRepack | local | connected,repackAll | LH_RESTORED_REPACK | Use the loaded function equality to obtain both directions for actual fields at the compiled code. |
| rowApplicable | local | rowRepack,packFields,revealFields | LH_RESTORED_APPLICABLE | Match the written row and compact witness at fixed ordinal, index and field vector in both directions. |
| restoredOutput | local | rowApplicable,connected | LH_RESTORED_OUTPUT | Identify the rule output with the exact node or proof point at its public code and retain the written witness. |
| copyGrant | local | keys,select | LH_COPY_CTOR_DECL | Obtain the earlier constructor declaration from the family request and sibling selection in the same record. |
| siteExact | local | terminalLaw,align,readVector | LH_SITE_EXACT | Compute the caller's semantic constructor directly from a parameter walk and a result witness at the retained site. |
| keptExact | local | keptCall,siteExact,walk | LH_KEPT_EXACT | Carry the earlier meaning through a level substitution and a change of table at all semantic fields. |
| copyExact | local | copyGrant,keptExact | LH_COPY_EXACT | Use the written copy checks and retained operation to obtain the exact call at evaluated fixed parameters. |
| copiedCall | local | copyExact,comparisonScope,keptLater | LH_COPIED_CALL | Use the expanded row witness to call the earlier constructor at the comparison table and transfer to the public table. |
| originalCall | local | siteExact,comparisonScope | LH_ORIGINAL_CALL | Compute a new root constructor on the same walk as its expansion. |
| writtenCall | local | originalCall,copiedCall | LH_WRITTEN_CALL | Read the complete constructor operation at a written row of either kind. |
| outputLaw | local | writtenCall,restoredOutput | LH_CONSTRUCTOR_OUTPUT | Identify the full constructor value with the compact output and keep the written row and membership. |
| selectedOutput | local | outputLaw,baseTable | LH_SELECTED_OUTPUT | Apply this equation at the actual block update given restored headers and predecessor constructor data. |
| exactOutput | closed | selectedOutput,constructors,terminal,connected,packFields,revealFields | LH_HISTORY_CONSTRUCTOR_OUTPUT | Supply retained predecessor data and restoration in the history induction for each selected system. |
| oldGroup | local | keys,supplied | LH_OLD_GROUP | Reuse both supplied peer clauses when all groups are earlier and their keys unchanged. |
| priorExtension | local | oldGroup,keys | LH_PRIOR_EXTENSION | Transport the retained peer, primitive and quotient clauses to a larger scope without new groups or roles. |
| keptExport | local | keptCall,terminalLaw | LH_KEPT_EXPORT | Check the exact exported constructor value at its issued tuple from the stored installation. |
| skelValues | local | keptExport,ctorUses,priorExtension | LH_SKELETON_EXTENSION | Establish all exports and realize the actual intermediate layer from its constructor data and earlier operations. |
| skelData | local | keptLater,ctorKey | LH_SKELETON_DATA | Combine old constructors with precisely the current base grants and all projections in the intermediate environment. |
| baseTable | local | advanceCtor,select | LH_BASE_TABLE | Identify the roots, constructor values and projections at the selected base of the actual handler. |
| packSkeleton | local | skelData,skelValues,baseTable,peerBase | LH_PACK_SKELETON | Realize the precise pack checking environment at the pack assignment given prior data and restored owner laws. |
| simpleBase | local | simpleOwners,baseTable | LH_SIMPLE_BASE_OWNERS | Supply those owner laws for positive data and predicates with no private keys. |
| previousUses | closed | keys,supplied,transportNodes,priorExtension | LH_PRIOR_USE_TRANSPORT | Reapply earlier operations at unchanged keys in any agreeing caller. Include the skeleton with its fresh block. |
| skeleton | closed | previousUses,constructors,nodeInstall,packSkeleton,simpleBase | LH_SKELETON_LIVE | Supply the retained predecessor clauses for the pack skeleton throughout the actual history, before the new group is usable. |
| sharedEntries | local | - | LH_SHARED_ARGUMENTS | Split the generated walk and read each motive and method at its actual prefix. |
| storedShared | local | - | LH_STORED_SHARED | Cut the checked alignment before the major and transfer each fitting stored prefix while preserving all coordinates in scope. |
| packParams | local | - | LH_PACK_PARAMETERS | Identify parameter walks between the pack and base assignments. |
| packShared | local | sharedEntries,storedShared,packParams | LH_PACK_SHARED | Use the checked pack to recover the base parameter walk and the actual generated motive and method values. |
| n2Parallel | local | - | LH_N2_PARALLEL | Transport all binder domains of a checked telescope under agreement on its scope and tuple. |
| packIndices | local | n2Parallel,parallelLevels | LH_PACK_INDICES | Identify the full index domain with the walks at the pack assignment and transport the classifiers. |
| packCoordinate | local | - | LH_PACK_COORDINATE | Identify expanded indices with the public ones and compare root and copied applications at the pack assignment. |
| packFibres | local | packIndices,packCoordinate | LH_PACK_FIBRES | Classify the public code at every legal coordinate using the loaded comparison. |
| motiveElim | local | pathElim | LH_MOTIVE_ELIM | Apply the actual curried motive to the indices and the major. |
| packMotives | local | packFibres,motiveElim | LH_PACK_MOTIVES | Classify each shared motive at the actual public values. |
| selectedShared | local | packSkeleton,packShared,connected,packMotives | LH_SELECTED_SHARED | Recover the parameter and shared vectors at the selected pack with typed motives on all legal compact fibers, given predecessor data, owner laws and restoration. |
| shared | closed | skeleton,peerBase,selectedShared,exactOutput | LH_HISTORY_SHARED | Supply the predecessor, owner and restoration hypotheses of the selected shared-vector proof at every history step, including nested predicates. |
| insertion | closed | readVector | LH_METHOD_INSERTION | Compare both method and row environments across lifted input binders at arbitrary hypothesis depth. |
| ihTarget | local | insertion | LH_IH_TARGET | Evaluate a hypothesis body on an actual field and input walk at the method width. |
| methodTarget | local | insertion | LH_METHOD_TARGET | Recover the motive at the written constructor and its result indices, including any preceding hypotheses. |
| answerTarget | local | insertion | LH_ANSWER_TARGET | Evaluate the recursive application with the same supplied shared arguments and the actual input vector. |
| rowAction | local | insertion | LH_ROW_ACTION | Evaluate the computation row at full width with the correct method slot, fields and recursive lambdas. |
| inputTypes | local | - | LH_TRACE_INPUT_TYPES | Get one uniform product classifier from the trace at any motive level, including levels below the input bound. |
| sectionShift | local | insertion | LH_SECTION_SHIFT | Insert extra binders in a parallel domain comparison without changing its legal input values. |
| ihSection | local | sectionShift,inputTypes,ihTarget | LH_IH_SECTION | Given matching domains and terminal codes, curry arbitrary legal answers into the written hypothesis and read them at all samples. |
| recurSection | local | sectionShift,answerTarget | LH_RECUR_SECTION | Given the same input comparison and answer equation, compute the actual generated recursive lambda at full width. |
| branchContext | local | - | LH_BRANCH_CONTEXT | Retain the written child, its position, both fitting assignments and the exact compact input trace together. |
| branchParallel | local | comparisonScope | LH_BRANCH_PARALLEL | Compare the compact domains with the public input telescope by the checked absence of expanded names and agreement on base levels. |
| sectionSample | local | inputTypes | LH_SECTION_SAMPLE | Turn a written walk into a legal compact sample with the same endpoint indices and child application. |
| childProduct | local | sectionSample,sectionShift,ihTarget | LH_CHILD_PRODUCT | Identify the generated hypothesis code with the input product without assuming any answer exists. |
| branchSection | local | branchContext,branchParallel,childProduct,inputTypes | LH_BRANCH_SECTION | Use an actual input trace to curry arbitrary legal answers into the hypothesis, given motive formation on its samples. |
| childOrder | local | - | LH_CHILD_ORDER | Recover the original field number and compact branch at every entry of the true-flag vector, including empty domains. |
| portTest | local | revealFields | LH_BRANCH_TEST | Transfer a property of a port and its motive code to the corresponding input sample. |
| branchAnswers | local | portTest | LH_BRANCH_ANSWERS | Read the child from the false-flag vector and convert the legal port premises to the sample premises. |
| fieldSection | local | branchSection,branchAnswers | LH_FIELD_SECTION | Put the section in its generated domain with any preceding hypotheses and the same checked field trace. |
| hypothesisWalk | local | childOrder,fieldSection | LH_HYPOTHESIS_WALK | Assemble the ordered dependent hypothesis walk at a fitting field vector under the motive and legal answer premises. |
| sections | closed | shared,insertion,ihTarget,ihSection,branchSection,hypothesisWalk,packSections | LH_HISTORY_IH_SECTIONS | Curry arbitrary legal child answers through every input telescope and prove membership in each generated hypothesis domain. |
| compactMethods | local | sections | LH_COMPACT_METHODS | Lift the row criterion for arbitrary legal answers to the whole compact system. |
| singleton | local | - | LH_SINGLETON_DISTINGUISHES | At the actual pack, prove recovery of fields from indices or proof status under the encoded guard. |
| dataCompatible | local | connected | LH_METHOD_COMPATIBLE | Use connectedness and distinction to prove compatibility for arbitrary legal child answers. |
| proofCompatible | local | compactMethods | LH_PROOF_COMPATIBLE | Use the proof class of the motive on generated points and method membership for compatibility. |
| packFixed | local | walk | LH_PACK_FIXED | Transfer evaluated fixed arguments at a copy along table agreement and equality on the base level coordinates. |
| packCopy | local | packFixed,copyGrant,keptLater | LH_PACK_COPY | Relate the specialized constructor at full levels to the old interpretation at the base assignment. |
| packRowData | local | packCopy,originalCall,comparisonScope | LH_PACK_ROW_DATA | Compare the entire constructor meaning before choosing a field vector, including the owner and tag bounds. |
| packRow | local | packRowData | LH_PACK_ROW | Recover the same fields and results for a written expanded witness at any pack assignment agreeing on the base. |
| packWritten | local | packRow,methodTarget,writtenCall | LH_PACK_WRITTEN | Evaluate the method target with the exact constructor, keeping the field walk, lengths and result vector. |
| packOutput | local | packWritten,restoredOutput | LH_PACK_OUTPUT | Target the motive at the actual compact output for every applicable rule at the pack assignment. |
| domainLevels | local | - | LH_N2_PATH | Extract one list of domain classifiers from a checked telescope before varying any fitting values. |
| parallelLevels | local | domainLevels | LH_PARALLEL_PATH | Carry a classifier list across equality of domains at every legal prefix. |
| pathElim | local | - | LH_PATH_ELIM | Form and apply the entire dependent product using these levels and a uniform terminal classifier. |
| methodElim | local | pathElim | LH_METHOD_ELIM | Apply an actual generated method to its two walks given field levels and the hypothesis and terminal classifiers for each full field walk. |
| branchLevel | local | inputTypes | LH_BRANCH_LEVEL | Fix the classifier at a field number before varying compact choices or child motive codes. |
| fieldLevel | local | childProduct,portTest,branchContext,branchParallel | LH_FIELD_LEVEL | Classify the actual hypothesis product using the legal port readings. |
| hypothesisLevels | local | branchLevel,fieldLevel,childOrder | LH_HYPOTHESIS_LEVELS | Choose one level for each filtered child over every fitting field vector, independently of answers. |
| portData | local | revealFields,connected | LH_PORT_DATA | Preserve child reads, wiring, target indices and the entire assembled answer vector across agreeing tables. |
| rowSections | local | portData,hypothesisLevels,hypothesisWalk | LH_ROW_SECTIONS | Use a checked trace to classify and supply the hypotheses of each applicable rule in a row. |
| packSections | local | rowSections,restoredOutput,comparisonScope | LH_PACK_SECTIONS | Apply the chosen expanded row trace to the selected system and keep the classifiers independent of the rule and answers. |
| ctorPath | local | n2Parallel,parallelLevels | LH_CTOR_PATH | Transport all classifier levels from a checked constructor to every agreeing caller and matching parameter tuple. |
| copyPath | local | ctorPath,packFixed,keptCall,copyGrant,walk | LH_COPY_FIELD_PATH | Recover the classifier list for a specialized earlier constructor through its actual grant and fixed arguments. |
| packPath | local | ctorPath,copyPath,packParams | LH_PACK_FIELD_PATH | Classify the original and copied field telescopes for every legal row. |
| packBoth | local | packPath,packRowData | LH_PACK_FIELDS | Retain the classifier list and both directions of the row comparison, without assuming a complete walk exists. |
| packRecover | local | packBoth,rowApplicable | LH_PACK_RECOVER | Turn any complete public field walk back into an applicable compact rule at the exact result indices. |
| ruleElim | local | methodElim | LH_RULE_ELIM | Reduce the method result to classifier and section data for all rules covering the field walks. |
| ruleMotives | local | packMotives | LH_RULE_MOTIVES | Compare leading motive entries at every occupied child and output of an applicable rule. |
| packMethodAt | local | ruleElim,ruleMotives,packRecover,packOutput,packSections | LH_PACK_METHOD_AT | Prove membership of the generated method at one actual prefix, row and set of legal child answers. |
| packMethods | local | packMethodAt,compactMethods | LH_PACK_METHODS | Type the entire compact method action at arbitrary legal answers before fixing a solution. |
| comparePack | local | comparisonScope,packParams | LH_COMPARISON_PACK | Realize the expanded signature at the actual pack assignment and keep its parameter fit. |
| largeRecover | local | singleton | LH_LARGE_RECOVER | Use the expanded bounded guard at the pack assignment and recover the same row and fields from equal indices at zero family height. |
| packDistinguish | local | largeRecover,comparePack,connected,restoredOutput | LH_PACK_DISTINGUISHES | Transfer the large elimination guard to distinction of the restored compact rules at either family height. |
| generatedMotives | local | packMotives | LH_GENERATED_MOTIVES | Classify motives at all generated points using the legal output indices. |
| packSolution | local | generatedMotives,packMethods,packDistinguish,dataCompatible,proofCompatible | LH_PACK_SOLUTION | Given the restored system, predecessor data and typed pack, prove compatibility and solve the simultaneous answer equations. |
| methods | closed | sections,methodTarget,packOutput,packRecover,methodElim,hypothesisLevels,parallelLevels,compactMethods,singleton,dataCompatible,proofCompatible,comparisonScope,packSolution | LH_HISTORY_METHODS | Supply the hypotheses of the method and solution theorems in every actual history, including nested predicates. |
| peerRead | local | readVector | LH_PEER_END_READ | Read the parameter and shared vectors, index list and major from a completed peer stack. |
| peerResult | local | insertion | LH_PEER_RESULT_READ | Evaluate the generated peer codomain at its selected motive and major. |
| majorWalk | local | insertion | LH_MAJOR_WALK | Compare the entire remaining peer telescope with the unshifted index walk and public membership. |
| peerArgs | local | majorWalk,sharedEntries | LH_PEER_ARGUMENTS | Read all four vectors and the legal major from any complete generated walk. |
| peerTerminal | local | peerRead,peerResult,peerArgs | LH_PEER_TERMINAL | Type the terminal value for every fitting stack under the answer law, independently of its unused tail. |
| peerCurry | local | runVector,peerTerminal | LH_PEER_CURRY | Derive generated type membership and saturation for the curried peer. |
| peerFull | local | peerCurry,majorWalk,peerRead | LH_PEER_FULL | Compute the full application at arbitrary legal vectors. |
| sharedValues | local | sharedEntries,packParams | LH_SHARED_VALUES | Transfer the parameters and type each entry at a given split of the generated shared walk. |
| sharedSolution | local | sharedValues,packSolution,packMotives | LH_SHARED_SOLUTION | Fix a common answer before choosing a component and retain the fiber, method and solution laws. |
| packAnswer | local | sharedSolution,packFibres | LH_PACK_ANSWER | Type the common answer on every legal public major. |
| selectedPeer | local | packAnswer,peerFull,storedShared,packSkeleton,baseTable | LH_SELECTED_PEER | At the selected pack obtain the stored check, generated peer type and exact full application at the skeleton. |
| peerUnique | local | - | LH_PEER_UNIQUE | The public name identifies a unique pack, level arity and component. |
| peerDispatch | local | peerUnique | LH_ADVANCE_PEER | At an issued peer key compute the curried value from the skeleton before adding the peer layer. |
| peerKeys | local | peerBase | LH_BACKED_PEER_KEYS | Recover every stored signature and peer grant from one backing assignment. |
| peerPreserve | local | - | LH_PEERS_PRESERVE | Preserve any prepared environment where the peer names are fresh. |
| peerPublication | local | packSkeleton,peerDispatch,peerKeys,peerPreserve | LH_PEER_PUBLICATION | Give all selected sibling values and keep the previous vocabulary and live skeleton. |
| generatedLive | local | - | LH_GENERATED_LIVE | Realize the temporary generated signatures using the semantic value test at the skeleton. |
| storedValue | local | - | LH_STORED_PEER_VALUE | Compare generated and stored types and satisfy the stored export at every assignment. |
| publishedPeer | local | selectedPeer,peerPublication,storedValue | LH_PUBLISHED_PEER | Type and compute the selected public key at every legal semantic argument vector. |
| publishedPack | local | publishedPeer,generatedLive | LH_PUBLISHED_PACK | Realize the generated layer and compare the stored checked rows with the generated expressions. |
| recurPort | local | sectionSample,childOrder | LH_RECUR_PORT | Compare an actual written input with its occupied child and recursive call, preserving all indices. |
| recurPosition | local | recurPort,recurSection | LH_RECUR_POSITION | Compute the generated recursive lambda at a field position with the same shared prefix. |
| recurField | local | recurPosition,branchContext,branchParallel | LH_RECUR_FIELD | Supply the comparison using the original and compact contexts at the selected field. |
| recurVector | local | recurField,childOrder | LH_RECUR_VECTOR | Obtain all the recursive lambdas in child order and at full width. |
| rowRecursion | local | portData,recurVector | LH_ROW_RECURSION | Rebase the port equations and the stored recursive vector to the comparison table. |
| packRecursion | local | rowRecursion,restoredOutput,comparisonScope | LH_METHOD_PACK_RECURSION | Use the selected trace and the written witness for every applicable rule. |
| publishedCalls | local | publishedPeer | LH_PUBLISHED_CALLS | Evaluate every component on the legal semantic arguments at one issued pack tuple. |
| compactCalls | local | sharedSolution,packFibres | LH_COMPACT_CALLS | Specialize those calls to every legal compact coordinate and value. |
| compactRecursion | local | compactCalls,packRecursion,connected | LH_COMPACT_RECURSION | Identify the true-flag vector of simultaneous child answers with the evaluated recursive lambdas. |
| compactAction | local | rowAction | LH_COMPACT_ROW_ACTION | Evaluate the generated row at the solution of a single compact rule. |
| compactRows | local | compactAction,compactRecursion,sharedSolution,restoredOutput | LH_COMPACT_ROWS | Retain the written witness and both vectors together with the semantic reduction equation. |
| publishedRows | local | compactRows,publishedCalls,peerPublication,baseTable | LH_PUBLISHED_ROWS | Prove the generated row equation at the actual published table under the restored block hypotheses. |
| generated | closed | methods,peerBase,selectedPeer,publishedPeer,answerTarget,rowAction,recurSection,publishedRows | LH_HISTORY_GENERATED_GROUP | Supply the retained predecessor and header hypotheses for the published group throughout the actual history. |
| semanticPeers | closed | generated,exactOutput | LH_SEMANTIC_PEERS | Retain the common answer and both field vectors for all legal semantic arguments before restricting to supplied terms. |
| temporaryPeers | closed | semanticPeers,skeleton,publishedPack | LH_TEMPORARY_PEERS | Supply the installation and restoration hypotheses for every generated layer of the history and retain its signature and row comparisons. |
| suppliedPeer | local | supplied,peerArgs,publishedCalls,storedShared | LH_SUPPLIED_PEER | Reuse the stored alignment and recover the shared walk and common answer at an agreeing caller with the issued signature. |
| suppliedMeaning | local | keptCall,siteLaw | LH_SUPPLIED_MEANING | Obtain an actual constructor witness on the evaluated fields from the independent supply, allowing any stack and valuation agreeing on the formal coordinates. |
| suppliedView | local | suppliedMeaning | LH_SUPPLIED_VIEW | Recover the field witness for either kind of view using the written fixed argument equality at the caller. |
| suppliedResult | local | suppliedView | LH_SUPPLIED_RESULT | Identify that witness at the exact evaluated result indices, still on the caller stack. |
| suppliedRecursion | local | publicRow | LH_SUPPLIED_RECURSION | Transfer each opened recursive argument to its position in the issued row under the checked support bounds. |
| suppliedMethod | local | - | LH_SUPPLIED_METHOD | Identify the absolute method offset with the reverse index used in the supplied clause. |
| keptStack | local | keptCall | LH_KEPT_STACK | Use the very same retained constructor site twice to compare meanings on agreeing parameter stacks. |
| viewStack | local | keptStack,packFixed | LH_VIEW_STACK | Move original and specialized constructor meanings and fixed arguments across a change of stack tail. |
| supplyLayout | local | - | LH_SUPPLY_LAYOUT | Recover the owner, height, shape of the view and scope of its fixed arguments from the expansion. |
| suppliedBase | local | suppliedResult,viewStack | LH_SUPPLIED_BASE | Read the independently supplied fields and result indices at the canonical stack. |
| packRealize | local | packBoth,packFibres,outputLaw,rowApplicable | LH_PACK_REALIZE | Find the exact compact output and classify the public carrier from the meaning at any matching pack assignment. |
| suppliedRule | local | suppliedBase | LH_SUPPLIED_RULE | Obtain the K class and the same constructor value on a matching semantic rule. |
| packSupplied | local | supplyLayout,suppliedRule,packRealize | LH_PACK_SUPPLIED | Discharge the independent constructor part under restoration and retained operations at the caller. |
| peerInstances | local | - | LH_PEER_INSTANCES | Split the installed requirement at the exact quantifier before the system witnesses. |
| peerJoin | local | peerInstances,suppliedMethod,suppliedRecursion,packSupplied,publishedRows | LH_PEER_JOIN | Combine calls and the independent constructor rule with a common answer and both ordered vectors before hiding the system. |
| issuedPeer | local | peerKeys | LH_ISSUED_PEER | Identify the unique stored signature and freshness in a checked record. |
| peerBacking | local | issuedPeer,keys | LH_PEER_BACKING | Obtain a validating assignment at the exact numerical tuple of a supplied peer. |
| packAgreement | local | peerKeys | LH_PACK_AGREEMENT | Recover agreement on the skeleton, headers, public owner keys and all siblings from the record vocabulary. |
| recordCall | local | packAgreement,issuedPeer,suppliedPeer,packSkeleton | LH_RECORD_CALL | Recover the shared walk and answer at every supplied peer of a backed record in an agreeing table. |
| selectedInstance | local | recordCall,peerJoin,publishedRows,packSupplied,publicRow | LH_SELECTED_INSTANCE | Install both clauses at the exact selected tuple in any agreeing caller given restoration and constructor data. |
| priorInstance | local | oldGroup,peerInstances | LH_PRIOR_INSTANCE | Reuse one older group even when other groups are new. |
| restoredCtors | local | blockCtorData,peerPreserve,keys | LH_RESTORED_CTORS | Derive constructor data at the full public handler and at every agreeing caller from restored base tuples. |
| newInstance | local | peerBacking,selectedInstance | LH_NEW_INSTANCE | Apply the stored restoration laws to the validating tuple of any supplied new peer. |
| restoredPeers | local | priorInstance,newInstance,restoredCtors | LH_RESTORED_PEERS | Install all new and inherited groups of a checked block at every agreeing caller given restoration. |
| restoredUses | local | restoredPeers,priorExtension | LH_RESTORED_USES | Retain constructor and peer data and transport prior primitive and quotient uses through the restored block. |
| group | closed | semanticPeers,temporaryPeers,shared,supplied,suppliedPeer,suppliedResult,packSupplied,suppliedRecursion,suppliedMethod,peerJoin,peerBacking,recordCall,restoredUses | LH_HISTORY_GROUP | Supply the predecessor, handler and block restoration laws of the checked group construction in the history induction. |
| public | local | group | LH_PUBLIC_LAWS | Derive public block and field contracts under the operational hypotheses. |
| actions | closed | group,semanticPeers,support,stack,nodeInstall | LH_HISTORY_ACTIONS | Retain the generated expressions, checked scope, labels and semantic operation laws needed to instantiate the bank at a strictly later step. |
| exportIssue | local | keys | LH_EXPORT_ISSUE | Recover a signature and the validating tuple for any newly exported requirement. |
| blockExport | local | exportIssue | LH_BLOCK_EXPORT | Split a new block export into a skeleton value or one stored peer at its actual position. |
| restoredExports | local | blockExport,skelValues,peerPreserve,publishedPeer | LH_RESTORED_EXPORTS | Verify all new values at the full public table from the selected base restoration. |
| restoredRows | local | publicRow,publishedRows | LH_RESTORED_ROWS | Retain the selected comparison, row support and semantic calls, fields and ordered recursive equations under the restoration hypothesis. |
| publish | local | public,actions,restoredUses,restoredExports,restoredRows | LH_PUBLISH_RESTORED | Given the predecessor and restoration, extend the actual table with all exports and uses. The companion restoredRows preserves semantic equations. The history still has to supply the assumptions. |
| twoRoot | local | restored,make,select | LH_TWO_ROOT_FIBRES | Prove singleton carriers and projections for the selected two-index header at every legal pair. |
| twoReduce | local | twoRoot | LH_TWO_REDUCE | Reduce the curried peer at every semantic motive, method and legal major. |
| twoEvaluate | local | twoReduce | LH_TWO_EVALUATE | Type the example inputs, evaluate the chosen constructor and projections and compute the peer in the handler table. |
| twoAccept | local | twoEvaluate,twoIssued,bank,stack | LH_TWO_ACCEPT | Run unequal values and the independent second-field observation on equal values at the issued public bank. |
| twoExports | local | twoEvaluate,rootScope | LH_TWO_EXPORTS | Interpret the actual three stored signatures, using equality on legal arguments in the method type. |
| twoSystem | local | twoReduce | LH_TWO_SOLUTION | Identify the five-argument result with the compatible compact system answer at every legal major. |
| twoPeers | local | twoSystem,supplied | LH_TWO_INSTALLED_PEERS | Handle all supplied peers and independent constructor witnesses using one compact system and the given method. |
| twoExtension | local | twoExports,twoPeers | LH_TWO_EXTENSION | Verify every use clause on all agreeing tables for this installation. |
| twoLive | local | twoExtension,twoAccept | LH_TWO_LIVE | Obtain readiness of the actual one-record prefix, live interpretation and indexing. |
| twoSound | local | twoLive | LH_TWO_SOUND | Interpret all derivable equalities in this particular environment. |
| simpleOwners | local | restored,baseExport | LH_SIMPLE_OWNER_LAWS | Obtain the owner laws for a positive instance or a predicate without private keys at all agreeing header tables. |
| simpleCtor | local | simpleOwners,terminalLaw | LH_SIMPLE_CONSTRUCTOR | Construct the typed curried operation and prove saturation for both cases at the selected root table. |
| simpleCodes | local | restored,basePred | LH_SIMPLE_CODES | Establish descriptor equality for every fitting parameter walk at a fixed renaming for the two direct cases. |
| simpleRestored | local | simpleCodes,simpleOwners | LH_SIMPLE_RESTORED | Obtain block restoration per issued tuple on a ready prefix when private keys are absent at height zero. |
| restoredStep | local | publish | LH_RESTORED_STEP | Extend readiness and retain constructor and use facts after appending the actual record. |
| simpleBlock | local | publish,restored,baseExport,twoRoot,twoAccept,twoSound,simpleCtor,simplePublish,simpleRestored,restoredStep | LH_SIMPLE_BLOCK | Instantiate the same publication proof for positive data and empty-key predicates on a ready prefix independently of the origin theorem. |
| twoGeneral | local | simpleBlock,twoRoot | LH_TWO_GENERAL | Exercise the two-index block through the general handler at every assignment without a specialized constructor or peer. |
| historyOwner | local | predicateExport,simpleCtor | LH_HISTORY_OWNER_LAWS | Combine the earlier positive proof with retained predicates in the common owner interface. |
| historyCodes | local | prefixPredicates,simpleRestored | LH_HISTORY_CODES | Read the public equality at every legal tuple in the selected system. |
| historyRestored | local | historyCodes,historyOwner | LH_HISTORY_RESTORED | Restore all backing levels of the selected record from complete predicate results. |
| block | local | simpleBlock,publish,predicate,twoGeneral,predicateAdvance,historyRestored,restoredStep | LH_HISTORY_BLOCK | Extend the actual record list through an arbitrary block given the previous use, constructor and predicate facts, the observed prefix and continuation agreement. |
| operations | local | - | LH_PRIMITIVE_EXTENSION | Primitive stability given support, operations and residuals. |
| countingNodes | local | keys | LH_MAKE_COUNTING | Use the public field of the successor node for well-founded induction, with distinct and injective public nodes. |
| basePair | local | countingNodes,realizedElim | LH_BASE_PAIR_VALUES | Recover actual zero-level grants and stored constructor values. Use the terminal equation on the field itself. |
| numbersAssigned | local | basePair | LH_NAT_DESIGNATION | Set all number entries to the iterates of the actual successor and keep old vocabulary agreement. |
| booleansAssigned | local | basePair | LH_BOOL_DESIGNATION | Recover the two designated Boolean values even before Nat is present. |
| roleUses | local | priorExtension,operations | LH_DESIGNATION_ADVANCE | Preserve old groups and quotient uses under a change of base roles, given arithmetic and text. |
| opDependency | local | keys | LH_OP_DEPENDENCY | Exclude earlier operations without Nat and earlier comparisons without Bool. |
| listDependency | local | keys | LH_LIST_NO_TEXT | A new List designation cannot finish the text package because ofList requires List already. |
| roleArithmetic | local | numbersAssigned,booleansAssigned,opDependency,listDependency | LH_ASSIGNED_ROLES | Preserve or establish all arithmetic and text laws at the actual role update. |
| roleStep | local | roleUses,roleArithmetic | LH_DESIGNATED_STEP | Extend the arithmetic prefix across each of the four designations. |
| roleSound | local | roleStep,ordinaryStep,inductiveStep,realizedElim | LH_ROLE_HISTORY_SOUND | Interpret arbitrary checked interleavings excluding built-ins, with the original postulate test and agreement at every split. |
| issuedFibre | local | ctorDataStep,align | LH_ISSUED_FIBRE | At a one-level grant recover the family cases with the actual parameter and index walks. |
| grantedCtor | local | ctorDataStep,ownerIntro | LH_GRANTED_CTOR | Apply the actual constructor operation to semantic arguments at a single granted level. |
| identityValue | local | issuedFibre,idGrants | LH_HISTORY_IDENTITY | At every granted identity level the family code expresses equality on the actual endpoints. |
| listValue | local | issuedFibre,grantedCtor,listGrants | LH_HISTORY_LIST | Recover the actual nil and cons values, their membership and their public fields for each List type. |
| listEmbed | local | listValue | LH_LIST_EMBED_INJECTIVE | A finite list of legal elements can be recovered uniquely from its constructor encoding. |
| designation | closed | roleSound,operations,keys,identityValue,listValue | LH_HISTORY_DESIGNATION | Apply the designation step to the final handler. Use the checked level-specific List and identity behavior at built-in consumers. |
| suppliedComputation | local | supplied,peerJoin | LH_SUPPLIED_COMPUTATION | Evaluate one row with semantic arguments. The caller can use variables with arbitrary values. |
| supplyStored | local | supplied | LH_SUPPLY_STORED | From a legal generated walk obtain the supplied instance of the aligned stored telescope. |
| constantRows | local | supplyStored,suppliedComputation | LH_NAT_SIGNATURE_ROWS | Establish both rows and result membership for any legal constant motive given the stored signature. |
| natRegistration | local | keys | LH_NAT_REGISTRATION | Trace the three role assignments to the actual Nat block. |
| successorShape | local | keys | LH_SUCCESSOR_SHAPES | Invert the inert header path in the successor field to recover exactly one immediate recursive child. |
| natRecord | local | successorShape,natRegistration | LH_NAT_RECORD | Identify the recursor's transaction by the rank of its owner and recover the exact original view. |
| retainPeer | local | blocksFromFacts,peerJoin | LH_RETAIN_PEER_SKELETON | Keep the live skeleton for the selected grant and its agreement at a later prefix. |
| natSignature | local | retainPeer,natRecord | LH_HISTORY_NAT_SIGNATURE | Obtain the stored Nat signature at each granted level-one recursor. |
| grantSiblings | local | keys | LH_BLOCK_GRANT_SIGNATURE | Transfer the family grant to a constructor and keep its exact signature. |
| numRec | local | basePair,keys,constantRows,natSignature,grantSiblings | LH_HISTORY_NUM_REC | For every designated level-one peer prove both recursion equations at a realized prefix for a handler that leaves inductive records to the block construction. |
| bodyCompatibility | local | numRec | LH_HISTORY_CATALOG_COMPATIBLE | Interpret the whole transparent catalogue in its predecessor once operations hold. |
| listRegistration | local | keys | LH_LIST_REGISTRATION | Identify the actual designated List family and constructor order. |
| identityRegistration | local | keys | LH_IDENTITY_REGISTRATION | Recover the designated identity family with its one reflexivity row. |
| listGrants | local | listRegistration,grantSiblings | LH_LIST_GRANTS | At any granted List level recover both constructors with their signatures. |
| idGrants | local | identityRegistration,grantSiblings | LH_IDENTITY_GRANTS | At any granted identity level recover reflexivity and its signature. |
| builtinOrigin | local | keys | LH_BUILTIN_ORIGIN | Locate the issuing record for any role outside the four designations. |
| builtinReads | local | keys | LH_BUILTIN_READS | At the selected assignment recover the actual vocabulary of the signature before publication. |
| ofListKey | local | builtinOrigin,builtinReads | LH_OFLIST_KEY | The List key was available in the predecessor of the ofList record. |
| textKeys | local | grantSiblings,keys,textReads,listGrants,ofListKey | LH_TEXT_KEYS | Recover the real List zero grant and siblings from the ofList formation at its predecessor before the text vocabulary shortcut applies. |
| roleCanonical | local | keys | LH_ROLE_CANONICAL | Every stored role name is the unique selected name. |
| singleLevel | local | roleCanonical,textKeys | LH_VOCAB_GRANTED | Every one-level global in a program vocabulary is actually granted, including the special text keys. |
| builtinWitness | local | builtinOrigin,builtinReads,builtinShape | LH_BUILTIN_WITNESS | Retain the issuing split, selected valuation and unique signature at any granted built-in key. |
| quotientSignature | local | builtinWitness | LH_QUOTIENT_SIGNATURE | Identify the stored signature and its support in the current vocabulary. |
| quotientKeys | local | quotientSignature,singleLevel,idGrants | LH_HISTORY_QUOTIENT_KEYS | Recover all dependencies read by each quotient type at its actual numerical tuple. |
| textData | local | - | LH_TEXT_DATA | Pack the scalar and sequence nodes into level-one data codes with independent owner labels. |
| textTypes | local | textData | LH_TEXT_TYPES | Identify membership and equality for concrete character and string codes. |
| textDecoder | local | textTypes,listEmbed | LH_READ_TEXT_AT | Invert the public List image of legal scalar sequences, with the empty list as default. |
| charMap | local | textTypes | LH_TO_CHARACTER_LAWS | Prove the conversion from Nat, with scalar zero outside the scalar range. |
| stringMap | local | textDecoder | LH_TO_STRING_LAWS | Prove conversion from the actual List type, independently of the ofNat role. |
| byteValue | local | textTypes | LH_BYTE_VALUE_AT | Identify the total byte choice at every valid decoding. |
| textExpansion | local | charMap,stringMap,textKeys,byteValue | LH_HISTORY_STRINGS | Establish the string laws at a checked history given the four concrete assignments and byte table. |
| tableStep | local | prefixInduction | LH_TABLE_HISTORY_STEP | Extend agreement to the latest table before proving the new primitive laws. |
| builtinAccess | local | tableStep,builtinOrigin,builtinShape | LH_BUILTIN_ACCESS | Recover the issuing tables and the handler assignment at each visible built-in. |
| textLater | local | textKeys | LH_TEXT_VALUE_LATER | Retain each conversion and its arguments across arbitrary later checks. |
| textValue | local | textLater,builtinAccess | LH_HISTORY_TEXT_VALUE | Identify all assigned text values at the caller, including partially installed packages. |
| textExport | local | textValue,textExpansion,builtinReads | LH_TEXT_EXPORT | Supply the checked value of each new text entry. |
| keepOperations | local | operations | LH_KEEP_OPERATIONS | Preserve Boolean and number operations while discharging the possibly new text uses separately. |
| text | local | textKeys,supplied,listEmbed,textExpansion,textExport,builtinAdvance,keepOperations,keepQuot | LH_HISTORY_TEXT | Install text assignments and all byte entries when enabled. Preserve earlier operations. |
| textStep | local | text,arithmeticStep | LH_TEXT_ADVANCE | Extend an arbitrary accepted prefix by any record in the text or arithmetic fragment. |
| textSound | local | textStep,realizedElim | LH_TEXT_HISTORY_SOUND | From the empty table prove soundness for interleaved histories with arithmetic and text built-ins. |
| suppliedBind | local | supplied | LH_SUPPLIED_BIND | Peel a written dependent binder while retaining the original caller and accumulated substitution. |
| qInputs | local | quotientKeys,identityValue | LH_QUOTIENT_INPUTS_AT | Recover the values and identity semantics at each supporting level. |
| qTyped | local | qInputs | LH_QUOTIENT_TYPED | Evaluate the four stored signatures using the semantic quotient operations and restricted product congruence. |
| qSupplied | local | suppliedBind,qInputs,quotientSignature | LH_QUOTIENT_SUPPLIED | Recover the supplied signature and evaluated levels of each call. |
| qCallers | local | qSupplied,ctorDataStep | LH_QUOTIENT_CALLERS | Derive constructor and eliminator domain conditions in every agreeing table, including newly enabled cases. |
| qEntries | local | builtinAccess,quotientKeys | LH_COMBINED_ENTRIES | Identify actual quotient values at every issued tuple in the combined table. |
| qExport | local | qEntries,qTyped | LH_QUOTIENT_GRANTED_VALUE | Check any installed quotient entry at its actual exported type. |
| quotient | local | keys,supplied,quotientKeys,identityValue,qExport,qCallers,builtinAdvance,keepOperations | LH_HISTORY_QUOTIENT | Install quotient values, check all uses and retain existing arithmetic and text. |
| builtinShape | local | keys | LH_BUILTIN_SHAPE | Recover the checked pages of a built-in and the successor environment. |
| builtinAdvance | local | builtinShape,roleUses | LH_BUILTIN_ADVANCE | Extend a realized prefix when the installed values satisfy the new signature and primitive laws. |
| keepQuot | local | roleUses | LH_UNCHANGED_QUOTIENT | Preserve quotient use when the relevant roles remain unchanged. |
| installArithmetic | local | operations | LH_ARITHMETIC_INSTALL | Install an arithmetic operation at its checked type and retain its computation law. |
| arithmetic | local | numRec,bodyCompatibility,builtinAdvance,installArithmetic,keepQuot | LH_HISTORY_ARITHMETIC | Establish each transparent body in the predecessor and install the primitive values. |
| arithmeticStep | local | arithmetic,roleStep,inductiveStep,ordinaryStep | LH_ARITHMETIC_ADVANCE | Advance any accepted prefix by an ordinary, block, designation or arithmetic record. |
| arithmeticSound | local | arithmeticStep,realizedElim | LH_ARITHMETIC_HISTORY_SOUND | Prove soundness from the empty table for histories whose built-ins are all arithmetic. |
| builtinStep | local | quotient,arithmetic,arithmeticSound,text,textSound,operations | LH_HISTORY_BUILTIN | Close all primitive branches, preserving old operations and recording the supporting equations for later observation. |
| builtin | closed | builtinStep,combinedSound,quotient,arithmetic,text,operations | LH_INSTALLED_BUILTINS | At every actual prefix recover primitive domains under arbitrary agreement and the corresponding installed operations. |
| combinedStep | local | builtinStep,textStep | LH_COMBINED_ADVANCE | Advance through any checked record in the combined fold. |
| combinedSound | local | combinedStep,realizedElim | LH_COMBINED_HISTORY_SOUND | Check the concrete program result with all transaction classes and the original raw tests. |
| ordinaryStep | local | plain,keys,support,priorExtension | LH_HISTORY_ORDINARY | Advance a realized prefix through an ordinary record without losing constructor or prior use data. |
| ordinary | closed | ordinaryStep,plain,keys,support | LH_RETAINED_DEFINITIONS | Preserve the actual run and earlier installation witnesses. Retain a transparent body's support and value for later observation. |
| blocksFromFacts | local | block,prefixInduction,factsAdvance | LH_BLOCK_FROM_PREFIXES | Supply nested predicate and observation premises from the actual prefix data, including copies of copies. |
| rawPeers | local | peerPreserve | LH_PEERS_RAW | The public peer handler is independent of the raw parameter since the skeleton consults only the inductive branch. |
| inductiveStep | local | blocksFromFacts,rawPeers | LH_INDUCTIVE_ADVANCE | Publish an arbitrary block with a fixed public handler and preserve all prefix facts. |
| realizedElim | local | prefixInduction,rawPeers,scopeNodes | LH_REALIZED_ELIM | Extract predicate completeness, agreeing caller operations and equality soundness from the invariant. |
| coreSound | local | ordinaryStep,inductiveStep,realizedElim | LH_CORE_HISTORY_SOUND | Interpret interleaved ordinary and inductive histories at every checked prefix under sizes and the raw postulate test. |
| uses | closed | combinedSound,coreSound,previousUses,ordinary,block,designation,builtin | LH_HISTORY_ALL_USES | Complete extension_data for nonordinary steps. Prove the use clauses at every agreeing table for old, new and newly enabled requests by evaluating external arguments in that table. |
| keepPrefix | local | - | LH_INVARIANT_PREFIX | Generic induction retaining the actual invariant at every prefix, independently of the eventual handler. |
| invariant | closed | select,uses,block,builtin,ordinary | LH_CONCRETE_PRESERVATION | Define one handler and establish lh_preserves_history uniformly in raw and cap. Append the current ready step only after proving its extension data. |
| run | local | invariant | LH_INVARIANT_RUN | Derive lh_remaining from local preservation. |
| program | local | run | LH_PROGRAM_INTERFACE | Conditional soundness at every independently checked program, fixed before raw and judgments. |
| interface | local | program,archive | LH_HISTORY_INTERFACE | Extract before raw and judgments, then derive realization, validity and prefix agreement. |
| retained | closed | invariant,keepPrefix,run | LH_HISTORY_FACTS | Keep the full installation invariant at every split under program and raw tests for the concrete fold. |
| admittedSound | closed | retained,interface,program | LH_ADMITTED_SOUND | Select the archive before the raw postulates and interpret all judgments of the executable admission relation with the same concrete handler, retaining every prefix. |
| usualProgram | closed | retained,axiomShapes,rawPrefix,selectiveAx | LH_USUAL_PROGRAM | Eliminate the raw assumption entirely for programs with only the three syntactically identified postulates or no postulates. |
| programInterpretation | closed | admittedSound,usualProgram | LH_CHECKED_INTERPRETATION | Interpret all checked programs and every prefix with the separation results and only the other postulate tests. |
| admittedInterpretation | closed | programInterpretation,admittedSound | LH_ADMITTED_INTERPRETATION | Choose the archive for executable admission before supplying other postulates. |
| writtenTests | local | grantScope,coverage,keys | LH_WR_POSTULATES | Raw tests are equivalent to membership at the original postulate assignments and their own prefixes. |
| history | closed | admittedInterpretation,admittedSound,retained,interface,program,coverage,writtenTests | LH_FULL_HISTORY | Interpret lh_wr_history at every split given only sizes and original tests. See source-coverage.md for the scope of this presentation. |
| writtenEquation | local | history | LH_WR_EQUATION | Apply the result at the original judgment ceiling and at any caller assignment. |
| originalNodes | local | history,mergeOutputs | LH_VALIDATED_HISTORY | Interpret each prefix with no supplied public items, grant vectors or common schedule. |
| twoValidated | local | history,storedSyntax | LH_WR_TWO_HISTORY | Interpret the two-index block at the precise environment issued by the source witness. |
| writtenUsual | local | history,axioms | LH_WR_USUAL | Specialize to the standard postulates with tests for any other postulate. |
| rawPrefix | local | plain,keys | LH_RAW_PREFIX | The fold and raw tests through a prefix depend only on its issued postulate keys. |
| postDisjoint | local | keys | LH_POST_DISJOINT | Distinct records of an admitted program cannot issue the same postulate key. |
| choiceTable | local | rawPrefix | LH_CHOICE_TABLE | Choosing all the witnesses at once gives the same earlier tables as stopping at each prefix. |
| choiceAx | local | postDisjoint,rawPrefix | LH_CHOICE_AX | Identify the global membership test with a forward sequence of tests at the actual declarations. |
| choiceAt | local | postDisjoint,rawPrefix | LH_CHOICE_AT | At every issued key the chosen value uses the actual predecessor and the issuing record. |
| selectiveAx | local | choiceAt,choiceAx,choiceTable | LH_SELECTIVE_AX | Given selected witness proofs under the earlier tests alone, leave exactly the tests for unselected keys. |
| axiomShapes | closed | retained | LH_USUAL_SHAPES | Identify the precise signatures and actual cases for Iff, Nonempty, identity and quotient at the corresponding prefixes. |
| axioms | local | history,rawPrefix,selectiveAx,axiomShapes | LH_USUAL_INSTANCES | Identify and discharge exactly the three specified postulates at their prefixes. Checked for programs, with source coverage pending. |
| separation | local | history,retained | LH_HISTORY_COROLLARIES | Sort and separation consequences and quotient laws in the actual history. Checked at every concrete prefix. |
| finite | local | - | LH_CLAIM_CEILING | Finite support for the listed part of a claim. |
| scopedRules | local | finite,raiseRule | LH_BELOW_RULE | Level agreement covers each rule with its supported premise list, including major levels and field traversal. |
| scopedTrees | local | scopedRules | LH_BELOW_EQUAL | At the same scope every ground derivation transfers in either direction in every environment. |
| finiteStatus | local | scopedTrees,statusBound | LH_FINITE_STATUS | At a finite assignment the auxiliary template test can quantify over finite assignments only. |
| agreement | local | finite,grantScope,scopedTrees,finiteStatus | LH_SCOPED_CLAIM | Choose finite representatives for each caller or auxiliary arity covering all ground derivations, status and header or peer layers. |
| raiseSubmission | local | raiseScan,storedSyntax | LH_RAISE_SUBMITTED_TX | Preserve original signatures, row checks and all submitted transactions at every larger bound. |
| raiseTransaction | local | raiseScan | LH_RAISE_TRANSACTION | Raise executable transactions, including all partial application and recursive row checks. |
| ceiling | local | agreement,archive,coverage,raiseSubmission,raiseTransaction | LH_PROGRAM_CEILING | Lift ground judgments, programs, written histories, independent checks and the original schedule with the same witnesses. |
| witnessSupport | local | agreement,coverage | LH_VALIDATION_SUPPORT | Bound the coordinates read by any submitted validation, including recursor packs. |
| finiteWitness | local | witnessSupport,ceiling | LH_FINITE_WITNESSES | Choose finite-support witnesses preserving written transactions and all published records. |
| contextTransport | local | deltaField | LH_CONTEXT_CONVERSION | Transport a derivation by checking variables and preserving local definitions. |
| aliasTransport | local | contextTransport | LH_TRANSPARENT_CONTEXT | Equivalent source judgments on either side of a transparent type alias, including every later binder. |
| polyClaim | local | finiteWitness,agreement,ceiling | LH_POLY_CLAIM | Fix one list of validations and one threshold per assignment for the whole written judgment. |
| groundSound | closed | history,writtenEquation | LH_GROUND_SOUND | Interpret all judgments and agree with all prefix tables independently of the caller. |
| polySound | closed | polyClaim,groundSound | LH_POLYMORPHIC_SOUND | Interpret the polymorphic claim for each caller with one table above the threshold. |
| generic | closed | history,axioms,separation,ceiling,writtenEquation,writtenUsual,originalNodes,twoValidated,finiteWitness,aliasTransport,polySound | LH_UNIFORM_SOUND | Stock theory, complete quantifier order, concrete fold, all admitted histories, no hidden semantic inputs. |
| fixed | closed | generic | LH_FIXED_SOUND | Fresh closed carrier, one exact size sentence in addition to the stock axioms. |
| truthCode | local | generic | LH_CODE_TRUTH | Decode propositions and characterize their inhabitance. |
| allCode | local | truthCode | LH_CODE_FORALL | Decode dependent universal quantification over the actual carrier. |
| emptyCode | local | allCode | LH_CODE_EMPTY | Exercise an empty domain. |
| closedCode | local | truthCode | LH_COMPILE_CLOSED | Extract truth from a typed closed proof. |
| usualCode | local | truthCode,writtenUsual | LH_COMPILE_WRITTEN | Compile from validations and the usual axiom witnesses. |
| holds | closed | generic,emptyCode,closedCode,usualCode | LH_COMPILE_HOLDS | Obtain both directions of truth-code laws and compile open and closed proofs. |
| finiteNodes | local | finiteWitness,writtenTests,mergeOutputs | LH_FINITE_NODES | Restrict each validation assignment without changing the public run, records, table or postulate tests. |
| claimList | closed | finiteNodes,scopedTrees,ceiling | LH_POLY_VALIDATIONS | Choose one history of independent validations for a finite list of judgments above the caller's bound. |
| listMeaning | closed | originalNodes | LH_VALIDATED_MEANINGS | Interpret all four judgment forms together at one table with the same field invariant at each fixed ceiling. |
| polyCompile | closed | claimList,listMeaning,holds | LH_POLY_COMPILE | Compile formation and proof together under the finite-support quantifiers before supplying any raw values. |
| natPeerExample | local | - | LH_ZA_NPACK_OK | Check the motive, telescopes, both methods and both stored rows at levels zero and one. |
| natExample | closed | natPeerExample | LH_ZA_NHISTORY | Admit Nat and register the numeral roles independently of the model. |
| idPeerExample | local | natExample | LH_ZA_IPACK_OK | Check the dependent motive and reflexivity row in the actual preceding environment. |
| idExample | closed | idPeerExample | LH_ZA_IHISTORY | Admit identity at level one and designate identity and reflexivity. |
| addBodyExample | local | idExample | LH_ZA_ADD_CHECK | Type the actual transparent recursion over the function space, including beta conversions. |
| admittedExample | closed | addBodyExample | LH_ZA_ADMITTED | Check all five nodes including the arithmetic catalogue entry and every issued key. |
| noSourcePost | closed | admittedExample | LH_ZA_NO_POST | Discharge the postulate test at every prefix for arbitrary raw choices. |
| baseExample | closed | admittedExample | LH_ZA_BASE | Use reflexivity and the source zero equation in the base method. |
| stepExample | closed | admittedExample | LH_ZA_INDUCTION_STEP | Derive the successor method using dependent identity elimination and the successor equation. |
| example | closed | natExample,idExample,baseExample,stepExample | LH_ZERO_ADD_SOURCE | Admit the explicit history, proposition and proof, including elimination levels and all grants. |
| useSource | local | example,holds | LH_ZA_FROM_TABLE | Compile the supplied derivations at a realizing table for every assignment. |
| interpreted | closed | holds,example,fixed,retained,noSourcePost,useSource | LH_ZERO_ADD_HOLDS | Discharge the source postulates and derive truth of the interpreted proposition. |
| zaTable | local | retained,noSourcePost | LH_ZA_TABLE_FACTS | Recover the constructor data, operations and program on the final table. |
| zaIdentity | local | zaTable,designation | LH_ZA_ID_CODE | Compute the designated identity code for any two legal points. |
| zaNumbers | local | zaTable,arithmetic | LH_ZA_COUNTS | Recover the coordinate bijection and the binary addition equation. |
| codeTransport | local | allCode | LH_CODE_TRANSPORT | Transport a restricted product for an arbitrary represented operation and left input. |
| transport | closed | holds,retained,arithmetic,designation,zaIdentity,zaNumbers,codeTransport | LH_NATIVE_TRANSPORT | Prove restricted product, equality and arithmetic transport including empty fibers. |
| native | closed | interpreted,transport | LH_ZERO_ADD_NATIVE | Consume the interpreted theorem in the native derivation. |

## Uses of the induction hypothesis

Every line below names a consumer in the current step and a fact proved when processing an **earlier** record. Each such fact must belong to the invariant construction. The decrease is from processing record n to an installation at j < n, even if the comparison uses all n preceding records. These lines are checked as part of the inventory.

```text
earlier modes nodeInstall
earlier frozen actions
earlier frozen ordinary
earlier common builtin
earlier common designation
earlier pairFields predicate
earlier mixedRows predicate
earlier copies predicate
earlier copies constructors
earlier predicate predicate
earlier exactOutput terminal
earlier designation constructors
earlier numRec semanticPeers
earlier numRec designation
earlier textKeys constructors
earlier textKeys designation
earlier quotient designation
earlier previousUses actions
earlier previousUses builtin
earlier previousUses designation
```

The ordinary graph describes **local implication proofs**. In particular `publish` takes the restoration equations as antecedents. Only `simpleBlock` and `block` instantiate it. No ordinary edge may go backwards through the induction. A self-reference in the list above means the same predicate theorem at a strictly earlier installation. For earlier positive data use the independent positive induction. When there are no older owners the corresponding universal statements have empty range.

The checker tests reachability, the recorded dependencies and the separation of source derivation from semantics. The concrete preservation and history theorems discharge the induction hypotheses in HOL. A graph check by itself cannot show that the written rules and the encoded evidence agree. See [the source comparison](source-coverage.md) and Appendix B of the manuscript.

A change to an audited statement or a definition it reads requires rechecking the corresponding consumer and the meaning of its hypotheses. Keep the review lock in version control. Review changes to the graph, expected conclusions and definition text before updating the lock. The log must match the current driver and loaded sources. The separate [application audit](../proofs/application/size_audit.ml) checks the four axioms and the exact closed specialization of the uniform theorem. Supply its independent log with `--size-log`. Release requires both audits. An application log cannot serve as the stock replay.
