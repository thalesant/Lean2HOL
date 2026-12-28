(* Audit every closed result and compare each proved statement. *)
let () =
  let results =
    [LH_PROOF_LIST; LH_PROOF_APPEND; LH_PROOF_JOIN; LH_PROOF_SOUND; LH_PROOF_COMPLETE;
     LH_VERIFY_GOAL; LH_GOAL_EXACT; LH_NUM_LOCAL; LH_NUM_FITS; LH_NUM_HOLDS; LH_FORMAL_KEY;
     LH_KEY_TERM; LH_KEY_EVAL; LH_GROUND_REQUEST; LH_RECORD_OUT; LH_RECORD_RUN; LH_PAYLOAD;
     LH_STEP_CHECK; LH_PROGRAM; LH_ARCHIVE; LH_FLAT_MAP; LH_ARCHIVE_EXACT; LH_ARCHIVE_CHECK;
     LH_PROGRAM_APPEND; LH_FINITE_PRESENTATION; LH_MEM_FLAT; LH_MEM_ENUM; LH_PAIR_RIGHT;
     LH_ROW_BOUNDS; LH_SINGLETON_MAP; LH_GRANT_ITEM; LH_ISSUED; LH_LISTED; LH_NOMINAL;
     LH_REGISTER; LH_REGISTER_LAWS; LH_SPECIAL_NAMES; LH_COPY_NAMES; LH_EXPANSION_NAMES;
     LH_PUBLISH_SHAPE; LH_INSTALL_SHAPE; LH_FRESH_LISTED; LH_REGISTER_BLOCK;
     LH_REGISTER_APPEND; LH_ROLE_ITEMS; LH_BODY_ITEMS; LH_REGISTER_TX; LH_REGISTER_EXTEND;
     LH_REGISTER_HISTORY; LH_ADMITTED_NAMES; LH_ADMITTED_LOOKUP; LH_PRESENT_EXISTS;
     LH_VOCAB_APPEND; LH_PRIM_VOCAB; LH_ADMITTED_USE; LH_READS_MONO; LH_READS_RENAME;
     LH_READS_LIFT; LH_READS_SUB; LH_READS_PLUG; LH_READS_INST; LH_READS_GROUND; LH_KEY_READS;
     LH_READS_ENTRY; LH_READS_SNOC; LH_REQUEST_MONO; LH_EXPORT; LH_EXPORT_FINITE; LH_MANIFEST;
     LH_MANIFEST_MEM; LH_ENV_SUPPORT; LH_MANIFEST_COVERS; LH_MANIFEST_STABLE; LH_FOOTPRINT;
     LH_KNOWN; LH_KNOWN_EQ; LH_KNOWN_CTX; LH_KNOWN_FIELD; LH_KNOWN_LOCAL; LH_READS_DECL;
     LH_KNOWN_SPINE; LH_KNOWN_PREFIX; LH_CORE_SUPPORT; LH_LITERAL_SUPPORT; LH_FIELD_SUPPORT;
     LH_UNFOLD_SUPPORT; LH_ETA_REFERENCE; LH_EQ_READS; LH_RULE_READS; LH_DERIVATION_SUPPORT;
     LH_SUPPORTED_LAW; LH_PAGES; LH_ORDINARY_EXTEND; LH_BOUND_NAMES; LH_FRESH_KEY;
     LH_PAGES_INFO; LH_PAGES_BOUND; LH_PAGES_EXPORT; LH_PAYLOADS; LH_RECORD_STEP;
     LH_PROGRAM_REGISTER; LH_PROGRAM_NAMES; LH_AT_BODY; LH_UPDATE; LH_RAW_TEST;
     LH_CONTRIBUTION; LH_OUT_CONTRIBUTION; LH_UPDATE_OLD; LH_UPDATE_AT; LH_AT_KEY;
     LH_INSTANCE_VALUE; LH_PREPARED; LH_EQUATION_KEYS; LH_ORDINARY_KEYS; LH_NEW_KEY;
     LH_MANIFEST_VALUES; LH_PAGES_SUPPORT; LH_PAGES_VALUES; LH_DECIDE; LH_ADVANCE; LH_BUILD;
     LH_AX; LH_FOLD_APPEND; LH_INITIAL; LH_PLAIN; LH_LIVE; LH_LIVE_EMPTY; LH_PLAIN_STEP;
     LH_AGREES_SMALLER; LH_PLAIN_RUN; LH_LIVE_SIGNATURE; LH_PLAIN_PREFIX; LH_PLAIN_SOUND;
     LH_POST; LH_TWO_POSTS; LH_POST_RULE; LH_USE_SORT; LH_TEST_ADMIT; LH_POST_AX;
     LH_POST_INSTALL; LH_TEST_PAIR; LH_TEST_FALSE; LH_INCLUDES; LH_VOCAB_INCLUDES;
     LH_FRESH_BATCH; LH_READ_BATCH; LH_BATCH_OUT; LH_BATCH_MEM; LH_BATCH_ONE; LH_BATCH_WEAKEN;
     LH_BATCH_BOUND; LH_BATCH_SPLIT; LH_BATCH_SUPPORT; LH_PREPARE_LAYER; LH_LAYER_INCLUDES;
     LH_LAYER_READ; LH_FRESH_HEADERS; LH_HEADER_KEYS; LH_HEADER_SCOPE; LH_ALIGN_KEYS;
     LH_CTOR_KEYS; LH_SKELETON; LH_SKELETON_PERMIT; LH_SKELETON_ITEMS; LH_SKELETON_FRESH;
     LH_SKELETON_REGISTER; LH_SKELETON_READ; LH_SKELETON_SCOPE; LH_PACK_NAME; LH_ENUM_CHECK;
     LH_PACK_ORDER; LH_PEER_KEY; LH_PACK_KEY; LH_BLOCK_ITEMS; LH_INSTALL_SPLIT; LH_FRESH_BLOCK;
     LH_READ_BLOCK; LH_BLOCK_SUPPORT; LH_NAMED; LH_INDEXED; LH_SKELETON_INDEX;
     LH_PUBLISH_INDEX; LH_INDEX_APPEND; LH_INDEX_FLAT; LH_INDEX_BLOCK; LH_DESIGNATION_NAMES;
     LH_INDEX_MORE; LH_PUBLISH_ONE; LH_PUBLISH_ROLES; LH_TX_SUPPORT; LH_TX_CHAIN; LH_ALL_KEYS;
     LH_HISTORY_KEYS; LH_SINGLE_NAMES; LH_PEER_NAMES_AT; LH_ROW_NAMED; LH_QUOT_NAMES;
     LH_STATIC; LH_PAGES_STATIC; LH_STATIC_PREFIX; LH_STATIC_SINGLE; LH_STATIC_REBUILD;
     LH_STATIC_FIELD; LH_STATIC_BETA; LH_STATIC_ETA; LH_STATIC_PEER; LH_STATIC_IOTA;
     LH_STATIC_ROLES; LH_STATIC_PRIMITIVES; LH_STATIC_QUOT; LH_STATIC_SCHEMES; LH_STATIC_USE;
     LH_PLAIN_MIXED; LH_PARALLEL_MAP; LH_FLATTEN; LH_ROW_DATA; LH_OUTLINE; LH_EXPANDED_OUTLINE;
     LH_BUNDLE_OUTLINE; LH_WIDE_ORDER; LH_WIDE_ROW; LH_CHOSEN_ROWS; LH_ENUM_NODUP;
     LH_ROW_NODUP; LH_DISTINCT_EL; LH_ROW_UNIQUE; LH_ROW_EXISTS; LH_METHOD_SLOT; LH_PICK_ROW;
     LH_PICK_TRACE; LH_PICK_LAYOUT; LH_ROW_RANGE; LH_ROW_INDEX; LH_ROW_TAG; LH_AT_ROW;
     LH_ROW_RANGE_AT; LH_CHOSEN_TRACE; LH_ORIGINAL_LABEL; LH_ORIGINAL_DESC; LH_ORIGINAL_SMALL;
     LH_COMPILED_LAYOUT; LH_COMPILED_READY; LH_COMPILED_POSITIVE; LH_COMPILED_PREDICATE;
     LH_LEVEL_RECORD; LH_LEVEL_ADMIT; LH_FOREIGN_CALL; LH_LEVEL_FOLD; LH_DEPENDENT_TEST;
     LH_FALSE_TEST; LH_EXTENSION_DATA; LH_LIVE_EXPORTS; LH_EXTENDED_VALUES; LH_EXTENSION_LIVE;
     LH_REMAINING; LH_REMAINING_APPEND; LH_MIXED_STEP; LH_MIXED_RUN; LH_MIXED_PREFIX;
     LH_MIXED_SOUND; LH_PLAIN_CLOSED; LH_ARCHIVE_SPLIT; LH_MARK_GOAL; LH_MARK_PROOF;
     LH_VERIFY_NODES; LH_MARK_MAP; LH_MARK_MEM; LH_MARK_VALID; LH_NODE_SOUND; LH_NODE_EXACT;
     LH_NODE_PRESENTATION; LH_PRESERVE_EQUATION; LH_CHECKED_PREFIX; LH_PLAIN_INDEPENDENT;
     LH_PLAIN_ARCHIVE; LH_PLAIN_SOURCE; LH_SAME_KEYS; LH_KEYS_TRANS; LH_KEYS_STEP; LH_KEYS_RUN;
     LH_PREFIX_KEYS; LH_DEMO_RECORDS; LH_DEMO_EXTRACT; LH_DEMO_FOLD; LH_INDEX_FREE;
     LH_SPINE_LENGTH; LH_FEED_PARAMS; LH_INDEX_DOMAIN; LH_TRACE_LEGAL; LH_EXTEND_NIL;
     LH_VIS_MEMBER; LH_TYPED_SAMPLES; LH_TYPED_CHOICES; LH_LATER_CHOICE; LH_TRACK_PARAMS;
     LH_TRACK_START; LH_TRACK_PUSH; LH_INPUT_LEGAL; LH_FIELD_LEGAL; LH_COMPILED_INDICES;
     LH_INSTALL_TARGETS] in
  if List.length results <> 301 || List.length (List.sort_uniq compare results) <> 301
  then failwith "Stage 14 inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 14 result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_PROOF_APPEND" LH_PROOF_APPEND
    `!l j e m r cap. lh_proof_list e m r cap l /\ lh_proof_list e m r cap j
      ==> lh_proof_list e m r cap (APPEND l j)`;
  lh_check "LH_PROOF_JOIN" LH_PROOF_JOIN
    `!ps e m r cap.
   ALL (\z. ?l. lh_proof_list e m r cap l /\ MEM z (MAP FST l)) ps
   ==> ?l. lh_proof_list e m r cap l /\ ALL (\z. MEM z (MAP FST l)) ps`;
  lh_check "LH_PROOF_SOUND" LH_PROOF_SOUND
    `!l e m r cap. lh_proof_list e m r cap l ==> ALL (lh_derives e m r cap) (MAP FST l)`;
  lh_check "LH_PROOF_COMPLETE" LH_PROOF_COMPLETE
    `!e m r cap z. lh_derives e m r cap z <=>
     ?l. lh_proof_list e m r cap l /\ MEM z (MAP FST l)`;
  lh_check "LH_GOAL_EXACT" LH_GOAL_EXACT
    `!e m r cap z y. (?l. lh_verify_goal e m r cap (z,y) l) <=>
      lh_derives e m r cap z /\ y = lh_num_goal r z`;
  lh_check "LH_NUM_LOCAL" LH_NUM_LOCAL
    `!g r i u. lh_local (lh_tground r g) i u <=>
    ?a. lh_local g i a /\ u = lh_emap (lh_ground r) a`;
  lh_check "LH_NUM_FITS" LH_NUM_FITS
    `!k:num->A->bool w r s g d.
    lh_fits k w s (lh_tground r g) d <=> lh_fits k w r g d`;
  lh_check "LH_NUM_HOLDS" LH_NUM_HOLDS
    `!k:num->A->bool w r s g x y a.
    lh_holds k w s (lh_tground r g) (lh_ground r x) (lh_ground r y) (lh_ground r a)
    <=> lh_holds k w r g x y a`;
  lh_check "LH_FORMAL_KEY" LH_FORMAL_KEY
    `!n r. MAP (lh_leval r) (lh_formals n) = list_of_seq r n`;
  lh_check "LH_KEY_TERM" LH_KEY_TERM
    `!n r t. lh_uscope n t
     ==> lh_ground (lh_from_list (list_of_seq r n)) t = lh_ground r t`;
  lh_check "LH_KEY_EVAL" LH_KEY_EVAL
    `!k:num->A->bool w r d n t. lh_uscope n t
   ==> lh_eval k w (lh_from_list (list_of_seq r n)) d t = lh_eval k w r d t`;
  lh_check "LH_GROUND_REQUEST" LH_GROUND_REQUEST
    `!e m r cap c us a. lh_decl e m r cap c us a /\ ~MEM lh_templates e
   ==> MEM (lh_checked c (MAP (lh_leval r) us)) e /\
       MEM (lh_sig c (LENGTH us) (lh_ground r a)) (lh_resolve e c (MAP (lh_leval r) us))`;
  lh_check "LH_FLAT_MAP" LH_FLAT_MAP
    `!xs f:A->B list. lh_concat_map I (MAP f xs) = lh_concat_map f xs`;
  lh_check "LH_ARCHIVE_EXACT" LH_ARCHIVE_EXACT
    `!ds catalog r cap e out. lh_history catalog r cap e ds out <=>
    ?l. lh_archive catalog r cap e ds l /\ out = lh_record_run e l`;
  lh_check "LH_ARCHIVE_CHECK" LH_ARCHIVE_CHECK
    `!ds catalog r cap e l. lh_archive catalog r cap e ds l
    ==> lh_program catalog cap e l /\ MAP FST l = MAP FST ds`;
  lh_check "LH_PROGRAM_APPEND" LH_PROGRAM_APPEND
    `!xs ys catalog cap e.
   lh_record_run e (APPEND xs ys) = lh_record_run (lh_record_run e xs) ys /\
   (lh_program catalog cap e (APPEND xs ys) <=>
      lh_program catalog cap e xs /\ lh_program catalog cap (lh_record_run e xs) ys)`;
  lh_check "LH_FINITE_PRESENTATION" LH_FINITE_PRESENTATION
    `!catalog ds e m r cap z. lh_source catalog ds e m r cap z <=>
   ?l proof. lh_archive catalog r cap [] ds l /\ lh_program catalog cap [] l /\
     e = lh_record_run [] l /\ lh_verify_goal e m r cap (z,lh_num_goal r z) proof`;
  lh_check "LH_MEM_FLAT" LH_MEM_FLAT
    `!xs f:A->B list y. MEM y (lh_concat_map f xs) <=> ?x. MEM x xs /\ MEM y (f x)`;
  lh_check "LH_MEM_ENUM" LH_MEM_ENUM
    `!xs:A list i. MEM i (lh_enum xs) <=> i < LENGTH xs`;
  lh_check "LH_PAIR_RIGHT" LH_PAIR_RIGHT
    `!xs:A list ys:B list p y.
    ALL2 p xs ys /\ MEM y ys ==> ?x. MEM x xs /\ p x y`;
  lh_check "LH_ROW_BOUNDS" LH_ROW_BOUNDS
    `!vs i j k. lh_row_at vs i j k ==>
     i < LENGTH vs /\ k < LENGTH (lh_ctors (lh_spec (EL i vs)))`;
  lh_check "LH_SINGLETON_MAP" LH_SINGLETON_MAP
    `!xs:A list f:A->B x y. PAIRWISE (\i j. ~(i = j)) (MAP f xs) /\
      MEM x xs /\ MEM y xs /\ f x = f y ==> x = y`;
  lh_check "LH_GRANT_ITEM" LH_GRANT_ITEM
    `!xs r t. MEM t (lh_grants r xs) <=>
   ?c n a. MEM (lh_sig c n a) xs /\ t = lh_checked c (list_of_seq r n)`;
  lh_check "LH_ISSUED" LH_ISSUED
    `!ss items t. MEM t (lh_concat_map (\s. lh_grants s items) ss) <=>
     ?s c n a. MEM s ss /\ MEM (lh_sig c n a) items /\ t = lh_checked c (list_of_seq s n)`;
  lh_check "LH_REGISTER_LAWS" LH_REGISTER_LAWS
    `!e m r cap. lh_register e ==> lh_unique_single e m r cap /\ lh_row_owner e m r cap`;
  lh_check "LH_SPECIAL_NAMES" LH_SPECIAL_NAMES
    `!ps us qs f. MAP lh_cname (lh_ctors (lh_special ps us qs f)) = MAP lh_cname (lh_ctors f)`;
  lh_check "LH_COPY_NAMES" LH_COPY_NAMES
    `!key e sigs m r cap ps h vs out.
    lh_copy_guards e sigs m r cap ps h key /\ lh_copy_view ps key vs /\
    (!a. lh_listed e a ==> lh_listed out a) ==> ALL (lh_nominal out) vs`;
  lh_check "LH_EXPANSION_NAMES" LH_EXPANSION_NAMES
    `!e m r cap fs ps h keys hits wide vs out.
   lh_expansion e m r cap fs ps h keys hits wide vs /\
   (!a. lh_listed e a \/ MEM a fs ==> lh_listed out a)
   ==> ALL (lh_nominal out) vs`;
  lh_check "LH_PUBLISH_SHAPE" LH_PUBLISH_SHAPE
    `!p vs t. MEM t (lh_publish vs p) ==>
     (?c n a. t = lh_sig c n a) \/ (?n h cs rs. t = lh_group n h vs cs rs)`;
  lh_check "LH_INSTALL_SHAPE" LH_INSTALL_SHAPE
    `!e m r cap fs keys hits wide vs packs out.
    lh_install e m r cap fs keys hits wide vs packs out ==>
    (!t. MEM t e ==> MEM t out) /\
    (!f. MEM f fs ==> MEM (lh_sig (lh_name f) m (lh_header f)) out) /\
    (!f. lh_listed out f <=> lh_listed e f \/ MEM f fs) /\
    (!n h ws cs rs. MEM (lh_group n h ws cs rs) out ==>
        MEM (lh_group n h ws cs rs) e \/ ws = vs) /\
    (MEM lh_templates out <=> MEM lh_templates e)`;
  lh_check "LH_FRESH_LISTED" LH_FRESH_LISTED
    `!e fs. lh_register e /\ lh_fresh e (lh_names fs)
   ==> (!a b. MEM a fs /\ MEM b fs /\ lh_name a = lh_name b ==> a = b) /\
       (!a b. lh_listed e a /\ MEM b fs ==> ~(lh_name a = lh_name b))`;
  lh_check "LH_REGISTER_BLOCK" LH_REGISTER_BLOCK
    `!e m r cap fs keys hits wide vs packs out.
     lh_register e /\ lh_install e m r cap fs keys hits wide vs packs out
     ==> lh_register out`;
  lh_check "LH_REGISTER_APPEND" LH_REGISTER_APPEND
    `!e items. lh_register e /\ ~MEM lh_templates items /\
     (!n fs nr. ~MEM (lh_block n fs nr) items) /\
     (!n h vs cs rs. ~MEM (lh_group n h vs cs rs) items)
     ==> lh_register (APPEND e items)`;
  lh_check "LH_ROLE_ITEMS" LH_ROLE_ITEMS
    `!ks cs t. MEM t (MAP2 lh_roleof ks cs) ==> ?k c. t = lh_roleof k c`;
  lh_check "LH_BODY_ITEMS" LH_BODY_ITEMS
    `!b c n t. MEM t (lh_public_body c n b) ==> ?a. t = lh_delta c n a`;
  lh_check "LH_REGISTER_TX" LH_REGISTER_TX
    `!tx catalog e r cap out. lh_register e /\ lh_transaction catalog e r cap tx out
      ==> lh_register out`;
  lh_check "LH_REGISTER_EXTEND" LH_REGISTER_EXTEND
    `!catalog r cap e tx more out. lh_register e /\ lh_extend catalog r cap e tx more out
   ==> lh_register out`;
  lh_check "LH_REGISTER_HISTORY" LH_REGISTER_HISTORY
    `!ds catalog r cap e out. lh_register e /\ lh_history catalog r cap e ds out
    ==> lh_register out`;
  lh_check "LH_ADMITTED_NAMES" LH_ADMITTED_NAMES
    `!catalog r cap ds e m s b. lh_admitted catalog r cap ds e
    ==> ~MEM lh_templates e /\ lh_unique_single e m s b /\ lh_row_owner e m s b`;
  lh_check "LH_ADMITTED_LOOKUP" LH_ADMITTED_LOOKUP
    `!catalog r cap ds e m s b c us a.
    lh_admitted catalog r cap ds e /\ lh_decl e m s b c us a
    ==> MEM (lh_checked c (MAP (lh_leval s) us)) e /\
        MEM (lh_sig c (LENGTH us) (lh_ground s a)) (lh_resolve e c (MAP (lh_leval s) us))`;
  lh_check "LH_PRESENT_EXISTS" LH_PRESENT_EXISTS
    `!e ks. lh_present e ks <=> !k. MEM k ks ==> ?c. MEM (lh_roleof k c) e`;
  lh_check "LH_VOCAB_APPEND" LH_VOCAB_APPEND
    `!e items. lh_vocab e SUBSET lh_vocab (APPEND e items)`;
  lh_check "LH_PRIM_VOCAB" LH_PRIM_VOCAB
    `!e. lh_prim_support e (lh_vocab e)`;
  lh_check "LH_ADMITTED_USE" LH_ADMITTED_USE
    `!k:num->A->bool w catalog ds r cap e m s b.
   oc_sizes k /\ lh_admitted catalog r cap ds e /\
   lh_primitives_ready k w e m s b /\
   (!v. lh_agrees (lh_vocab e) w v ==>
       lh_record_cases k v e m s b /\ lh_projection_table k v e m s b /\
       lh_builds k v e m s b /\ lh_installed_peers k v e m s b /\ lh_q_domains k v e m s b)
   ==> lh_meets k w s (lh_use_req (lh_vocab e) e m b)`;
  lh_check "LH_READS_MONO" LH_READS_MONO
    `!a s t r. s SUBSET t /\ lh_reads s r a ==> lh_reads t r a`;
  lh_check "LH_READS_RENAME" LH_READS_RENAME
    `!a s r f. lh_reads s r (lh_rename f a) <=> lh_reads s r a`;
  lh_check "LH_READS_LIFT" LH_READS_LIFT
    `!s r f. (!i. lh_reads s r (f i)) ==> !i. lh_reads s r (lh_lift f i)`;
  lh_check "LH_READS_SUB" LH_READS_SUB
    `!a s r f. lh_reads s r a /\ (!i. lh_reads s r (f i)) ==> lh_reads s r (lh_sub f a)`;
  lh_check "LH_READS_PLUG" LH_READS_PLUG
    `!s r a b. lh_reads s r a /\ lh_reads s r b ==> lh_reads s r (lh_plug a b)`;
  lh_check "LH_READS_INST" LH_READS_INST
    `!a s r f. lh_reads s r (lh_inst f a) <=> lh_reads s (lh_leval r o f) a`;
  lh_check "LH_READS_GROUND" LH_READS_GROUND
    `!a s r q. lh_reads s q (lh_ground r a) <=> lh_reads s r a`;
  lh_check "LH_KEY_READS" LH_KEY_READS
    `!s r n a. lh_uscope n a /\ lh_reads s r a
    ==> lh_reads s (lh_from_list (list_of_seq r n)) a`;
  lh_check "LH_READS_ENTRY" LH_READS_ENTRY
    `!a s r f. lh_entry_reads s r (lh_emap (lh_rename f) a) <=> lh_entry_reads s r a`;
  lh_check "LH_READS_SNOC" LH_READS_SNOC
    `!s r g a. lh_treads s r (APPEND g [a]) <=> lh_treads s r g /\ lh_entry_reads s r a`;
  lh_check "LH_REQUEST_MONO" LH_REQUEST_MONO
    `!j s t r. s SUBSET t /\ lh_supported s r j ==> lh_supported t r j`;
  lh_check "LH_EXPORT_FINITE" LH_EXPORT_FINITE
    `!e. FINITE {j | lh_export e j}`;
  lh_check "LH_MANIFEST_MEM" LH_MANIFEST_MEM
    `!e j. MEM j (lh_manifest e) <=> lh_export e j`;
  lh_check "LH_MANIFEST_COVERS" LH_MANIFEST_COVERS
    `!e m cap. ~MEM lh_templates e
    ==> lh_covers e m cap (CONS (lh_use_req (lh_vocab e) e m cap) (lh_manifest e))`;
  lh_check "LH_MANIFEST_STABLE" LH_MANIFEST_STABLE
    `!k:num->A->bool w v r e items news.
    lh_env_support e /\ lh_signature k w r (lh_manifest e) /\ lh_agrees (lh_vocab e) w v
    ==> ALL (lh_supported (lh_vocab (APPEND e items)) r) (lh_manifest e) /\
        (lh_signature k v r (APPEND (lh_manifest e) news) <=> lh_signature k v r news)`;
  lh_check "LH_KNOWN_EQ" LH_KNOWN_EQ
    `!e r p g x y a. lh_known e r p /\ p (lh_eq g x y a)
    ==> lh_reads (lh_vocab e) r x /\ lh_reads (lh_vocab e) r y /\ lh_reads (lh_vocab e) r a`;
  lh_check "LH_KNOWN_CTX" LH_KNOWN_CTX
    `!e r p g. lh_known e r p /\ p (lh_ctx g) ==> lh_treads (lh_vocab e) r g`;
  lh_check "LH_KNOWN_FIELD" LH_KNOWN_FIELD
    `!e r p g f x u i a. lh_known e r p /\ p (lh_field g f x u i a)
    ==> lh_reads (lh_vocab e) r x /\ (!j. lh_projection f j IN lh_vocab e)`;
  lh_check "LH_KNOWN_LOCAL" LH_KNOWN_LOCAL
    `!e r p g i a. lh_known e r p /\ p (lh_ctx g) /\ lh_local g i a
    ==> lh_entry_reads (lh_vocab e) r a`;
  lh_check "LH_READS_DECL" LH_READS_DECL
    `!e m r cap c us a. ~MEM lh_templates e /\ lh_env_support e /\
     lh_decl e m r cap c us a ==>
     lh_reads (lh_vocab e) r (lh_const_tm c us) /\ lh_reads (lh_vocab e) r a /\
     (!j b. MEM (lh_delta c j b) e ==> lh_reads (lh_vocab e) r (lh_inst (lh_actuals us) b))`;
  lh_check "LH_KNOWN_SPINE" LH_KNOWN_SPINE
    `!xs e r cap p g f a b. lh_known e r p /\ lh_spine r cap p g f a xs b
    ==> lh_reads (lh_vocab e) r (lh_apps f xs) /\ lh_reads (lh_vocab e) r b`;
  lh_check "LH_KNOWN_PREFIX" LH_KNOWN_PREFIX
    `!e m r cap p g c us xs b. lh_known e r p /\ lh_prefix e m r cap p g c us xs b
    ==> lh_reads (lh_vocab e) r (lh_call c us xs) /\ lh_reads (lh_vocab e) r b`;
  lh_check "LH_CORE_SUPPORT" LH_CORE_SUPPORT
    `!e m r cap p g x y t. ~MEM lh_templates e /\ lh_env_support e /\
   lh_known e r p /\ p (lh_ctx g) /\ lh_core e m r cap p g x y t
   ==> lh_footprint (lh_vocab e) r (lh_eq g x y t)`;
  lh_check "LH_LITERAL_SUPPORT" LH_LITERAL_SUPPORT
    `!e r x y a. lh_literal e x y a ==> lh_reads (lh_vocab e) r x /\ lh_reads (lh_vocab e) r a`;
  lh_check "LH_FIELD_SUPPORT" LH_FIELD_SUPPORT
    `!e m r cap p g f x u i a. lh_known e r p /\ lh_traverse e m r cap p g f x u i a
    ==> lh_footprint (lh_vocab e) r (lh_field g f x u i a)`;
  lh_check "LH_UNFOLD_SUPPORT" LH_UNFOLD_SUPPORT
    `!e m r cap p g x y t. ~MEM lh_templates e /\ lh_env_support e /\ lh_known e r p /\
     p (lh_ctx g) /\ lh_unfold e m r cap p g x y t
     ==> lh_footprint (lh_vocab e) r (lh_eq g x y t)`;
  lh_check "LH_ETA_REFERENCE" LH_ETA_REFERENCE
    `!e m r cap p g x y t. lh_unique_single e m r cap /\ lh_struct_eta e m r cap p g x y t
     ==> lh_has p g x t /\ ?c us xs. y = lh_call c us xs /\ lh_prefix e m r cap p g c us xs t`;
  lh_check "LH_EQ_READS" LH_EQ_READS
    `!e m r cap p g x y t. ~MEM lh_templates e /\ lh_env_support e /\ lh_known e r p /\
     lh_unique_single e m r cap /\ p (lh_ctx g) /\ lh_equation e m r cap p g x y t
     ==> lh_footprint (lh_vocab e) r (lh_eq g x y t)`;
  lh_check "LH_RULE_READS" LH_RULE_READS
    `!e m r cap p z. ~MEM lh_templates e /\ lh_env_support e /\ lh_unique_single e m r cap /\
     lh_known e r p /\ lh_rule e m r cap p z ==> lh_footprint (lh_vocab e) r z`;
  lh_check "LH_DERIVATION_SUPPORT" LH_DERIVATION_SUPPORT
    `!e m r cap. ~MEM lh_templates e /\ lh_env_support e /\ lh_unique_single e m r cap
    ==> lh_known e r (lh_derives e m r cap)`;
  lh_check "LH_SUPPORTED_LAW" LH_SUPPORTED_LAW
    `!e m r cap g x y a. ~MEM lh_templates e /\ lh_env_support e /\ lh_unique_single e m r cap /\
     lh_derives e m r cap (lh_eq g x y a)
     ==> lh_supported (lh_vocab e) r (lh_law_req g x y a)`;
  lh_check "LH_ORDINARY_EXTEND" LH_ORDINARY_EXTEND
    `!catalog r cap e c n a b more out.
     lh_extend catalog r cap e (lh_ordinary c n a b) more out <=>
     ALL (\s. lh_ordinary_ok e s cap c n a b) (CONS r more) /\
     out = APPEND e (lh_pages c n a b (CONS r more))`;
  lh_check "LH_FRESH_KEY" LH_FRESH_KEY
    `!e c. lh_bound_names e /\ ~MEM lh_templates e /\ lh_fresh e [c] ==>
    (!ns. ~(lh_global c ns IN lh_vocab e)) /\
    (!ns. ~MEM (lh_checked c ns) e) /\ (!j b. ~MEM (lh_delta c j b) e)`;
  lh_check "LH_PAGES_INFO" LH_PAGES_INFO
    `!c n a b ss.
    (!i j t. MEM (lh_sig i j t) (lh_pages c n a b ss) <=> i = c /\ j = n /\ t = a) /\
    (!i j t. MEM (lh_delta i j t) (lh_pages c n a b ss)
          <=> i = c /\ j = n /\ b = lh_open_def t) /\
    (!i ns. MEM (lh_checked i ns) (lh_pages c n a b ss)
          <=> i = c /\ ?s. MEM s ss /\ ns = list_of_seq s n) /\
    ~MEM lh_templates (lh_pages c n a b ss) /\ lh_ordinary_env (lh_pages c n a b ss)`;
  lh_check "LH_PAGES_BOUND" LH_PAGES_BOUND
    `!e c n a b ss. lh_bound_names e ==> lh_bound_names (APPEND e (lh_pages c n a b ss))`;
  lh_check "LH_PAGES_EXPORT" LH_PAGES_EXPORT
    `!e c n a b ss j. lh_bound_names e /\ ~MEM lh_templates e /\ lh_fresh e [c] /\
   lh_export (APPEND e (lh_pages c n a b ss)) j ==>
    lh_export e j \/
    ?s. MEM s ss /\ (j = lh_value_req c (list_of_seq s n) a \/
      ?t. b = lh_open_def t /\ j = lh_delta_req c (list_of_seq s n) a t)`;
  lh_check "LH_PAYLOADS" LH_PAYLOADS
    `!rows catalog cap e tx items.
   ALL (\gs. ?s. lh_payload catalog cap e tx items s gs) rows <=>
   ?ss. rows = MAP (\s. lh_grants s items) ss /\
        ALL (\s. lh_transaction catalog e s cap tx (APPEND e items)) ss`;
  lh_check "LH_RECORD_STEP" LH_RECORD_STEP
    `!a catalog cap e. lh_step_check catalog cap e a ==>
    ?r more. lh_extend catalog r cap e (FST a) more (lh_record_out e a)`;
  lh_check "LH_PROGRAM_REGISTER" LH_PROGRAM_REGISTER
    `!l catalog cap e. lh_register e /\ lh_program catalog cap e l
      ==> lh_register (lh_record_run e l)`;
  lh_check "LH_PROGRAM_NAMES" LH_PROGRAM_NAMES
    `!l catalog cap m r b. lh_program catalog cap [] l ==>
     ~MEM lh_templates (lh_record_run [] l) /\
     lh_unique_single (lh_record_run [] l) m r b /\ lh_row_owner (lh_record_run [] l) m r b`;
  lh_check "LH_OUT_CONTRIBUTION" LH_OUT_CONTRIBUTION
    `!e a. lh_record_out e a = APPEND e (lh_contribution a)`;
  lh_check "LH_UPDATE_OLD" LH_UPDATE_OLD
    `!k:num->A->bool w raw c b items e.
     lh_bound_names e /\ ~MEM lh_templates e /\ lh_fresh e [c] ==>
     lh_agrees (lh_vocab e) w (lh_update k w raw c b items)`;
  lh_check "LH_UPDATE_AT" LH_UPDATE_AT
    `!k:num->A->bool w raw c b items ns.
    MEM (lh_checked c ns) items ==>
    lh_update k w raw c b items (lh_global c ns) [] = lh_at_body k w raw c ns b`;
  lh_check "LH_AT_KEY" LH_AT_KEY
    `!k:num->A->bool w e n s cap t a.
    oc_sizes k /\ lh_realization k w e n s cap /\ lh_derives e n s cap (lh_eq [] t t a)
    ==> !d u. lh_eval k w (lh_from_list (list_of_seq s n)) d t =
              lh_eval k w (lh_from_list (list_of_seq s n)) u t /\
              lh_eval k w (lh_from_list (list_of_seq s n)) d t IN
              lh_el k (lh_eval k w (lh_from_list (list_of_seq s n)) u a)`;
  lh_check "LH_INSTANCE_VALUE" LH_INSTANCE_VALUE
    `!b k:num->A->bool w raw e n s cap c a items.
    oc_sizes k /\ lh_realization k w e n s cap /\ lh_ordinary_ok e s cap c n a b /\
    MEM (lh_checked c (list_of_seq s n)) items /\
    lh_raw_test k w raw items (lh_ordinary c n a b) ==>
    !d. lh_at_body k w raw c (list_of_seq s n) b IN
       lh_el k (lh_eval k w (lh_from_list (list_of_seq s n)) d a)`;
  lh_check "LH_EQUATION_KEYS" LH_EQUATION_KEYS
    `!e r n cap x a. lh_prepared e /\ lh_derives e n r cap (lh_eq [] x x a)
   ==> lh_reads (lh_vocab e) (lh_from_list (list_of_seq r n)) x /\
       lh_reads (lh_vocab e) (lh_from_list (list_of_seq r n)) a`;
  lh_check "LH_ORDINARY_KEYS" LH_ORDINARY_KEYS
    `!e r cap c n a b. lh_prepared e /\ lh_ordinary_ok e r cap c n a b
   ==> lh_reads (lh_vocab e) (lh_from_list (list_of_seq r n)) a /\
       (!t. b = lh_open_def t ==> lh_reads (lh_vocab e) (lh_from_list (list_of_seq r n)) t)`;
  lh_check "LH_NEW_KEY" LH_NEW_KEY
    `!k:num->A->bool w raw e n s cap c a b items r v.
    oc_sizes k /\ lh_prepared e /\ lh_realization k w e n s cap /\
    lh_ordinary_ok e s cap c n a b /\ MEM (lh_checked c (list_of_seq s n)) items /\
    lh_raw_test k w raw items (lh_ordinary c n a b) /\
    v = lh_update k w raw c b items ==>
    lh_meets k v r (lh_value_req c (list_of_seq s n) a) /\
    (!t. b = lh_open_def t ==> lh_meets k v r (lh_delta_req c (list_of_seq s n) a t))`;
  lh_check "LH_MANIFEST_VALUES" LH_MANIFEST_VALUES
    `!k:num->A->bool w e r. ~MEM lh_templates e ==>
    (lh_signature k w r (lh_manifest e) <=> lh_values k w r e)`;
  lh_check "LH_PAGES_SUPPORT" LH_PAGES_SUPPORT
    `!e c n a b ss cap. lh_prepared e /\ lh_fresh e [c] /\
    ALL (\s. lh_ordinary_ok e s cap c n a b) ss
    ==> lh_env_support (APPEND e (lh_pages c n a b ss))`;
  lh_check "LH_PAGES_VALUES" LH_PAGES_VALUES
    `!k:num->A->bool w raw e c n a b ss cap r v.
    oc_sizes k /\ lh_prepared e /\ lh_fresh e [c] /\
    (!s. lh_realization k w e n s cap) /\
    ALL (\s. lh_ordinary_ok e s cap c n a b) ss /\
    lh_raw_test k w raw (lh_pages c n a b ss) (lh_ordinary c n a b) /\
    v = lh_update k w raw c b (lh_pages c n a b ss)
    ==> lh_values k v r (APPEND e (lh_pages c n a b ss))`;
  lh_check "LH_FOLD_APPEND" LH_FOLD_APPEND
    `!xs ys k:num->A->bool raw handler e w.
    lh_build k raw handler e w (APPEND xs ys) =
      lh_build k raw handler (lh_record_run e xs) (lh_build k raw handler e w xs) ys /\
    (lh_ax k raw handler e w (APPEND xs ys) <=>
      lh_ax k raw handler e w xs /\
      lh_ax k raw handler (lh_record_run e xs) (lh_build k raw handler e w xs) ys)`;
  lh_check "LH_LIVE_EMPTY" LH_LIVE_EMPTY
    `!k:num->A->bool w. lh_live k [] w /\ lh_ordinary_env []`;
  lh_check "LH_PLAIN_STEP" LH_PLAIN_STEP
    `!k:num->A->bool raw handler e w a catalog cap.
    oc_sizes k /\ lh_live k e w /\ lh_step_check catalog cap e a /\
    lh_raw_test k w raw (lh_contribution a) (FST a) /\ lh_plain_record a ==>
    lh_agrees (lh_vocab e) w (lh_advance k raw handler e w a) /\
    lh_prepared (lh_record_out e a) /\
    (!r. lh_values k (lh_advance k raw handler e w a) r (lh_record_out e a)) /\
    (lh_ordinary_env e ==> lh_ordinary_env (lh_record_out e a))`;
  lh_check "LH_AGREES_SMALLER" LH_AGREES_SMALLER
    `!w:lh_symbol->A list->A v e a.
   lh_agrees (lh_vocab (lh_record_out e a)) w v ==> lh_agrees (lh_vocab e) w v`;
  lh_check "LH_PLAIN_RUN" LH_PLAIN_RUN
    `!l k:num->A->bool raw handler catalog cap e w.
    oc_sizes k /\ lh_live k e w /\ lh_ordinary_env e /\
    lh_program catalog cap e l /\ lh_ax k raw handler e w l /\ ALL lh_plain_record l
    ==> lh_live k (lh_record_run e l) (lh_build k raw handler e w l) /\
        lh_ordinary_env (lh_record_run e l) /\ lh_agrees (lh_vocab e) w (lh_build k raw handler e w l)`;
  lh_check "LH_LIVE_SIGNATURE" LH_LIVE_SIGNATURE
    `!k:num->A->bool e w m r cap. lh_live k e w ==>
    let js = CONS (lh_use_req (lh_vocab e) e m cap) (lh_manifest e) in
      lh_covers e m cap js /\ ALL (lh_supported (lh_vocab e) r) js /\ lh_signature k w r js`;
  lh_check "LH_PLAIN_PREFIX" LH_PLAIN_PREFIX
    `!k:num->A->bool raw handler catalog cap xs ys.
    oc_sizes k /\ lh_program catalog cap [] (APPEND xs ys) /\
    lh_ax k raw handler [] (lh_initial k) (APPEND xs ys) /\ ALL lh_plain_record (APPEND xs ys)
    ==> let e = lh_record_run [] xs and w = lh_build k raw handler [] (lh_initial k) xs in
        lh_live k e w /\ lh_agrees (lh_vocab e) w
                    (lh_build k raw handler [] (lh_initial k) (APPEND xs ys))`;
  lh_check "LH_PLAIN_SOUND" LH_PLAIN_SOUND
    `!k:num->A->bool raw handler catalog cap l.
    oc_sizes k /\ lh_program catalog cap [] l /\
    lh_ax k raw handler [] (lh_initial k) l /\ ALL lh_plain_record l
    ==> let e = lh_record_run [] l and w = lh_build k raw handler [] (lh_initial k) l in
        !m r b g x y t. lh_derives e m r b (lh_eq g x y t) ==> lh_holds k w r g x y t`;
  lh_check "LH_POST_RULE" LH_POST_RULE
    `!catalog cap e c a r. lh_ordinary_ok e r cap c 0 a lh_postulate
    ==> lh_step_check catalog cap e (lh_post c a)`;
  lh_check "LH_USE_SORT" LH_USE_SORT
    `!e m r cap c u. MEM (lh_sig c 0 (lh_sort_tm u)) e /\ MEM (lh_checked c []) e /\
    lh_lscope 0 u /\ lh_lsub (lh_actuals []) u = u
    ==> lh_derives e m r cap (lh_eq [] (lh_const_tm c []) (lh_const_tm c []) (lh_sort_tm u))`;
  lh_check "LH_TEST_ADMIT" LH_TEST_ADMIT
    `!catalog cap u. lh_lscope 0 u /\ lh_lsub (lh_actuals []) u = u /\
    lh_leval (\i. 0) u < cap
    ==> lh_program catalog cap [] (lh_two_posts u) /\ ALL lh_plain_record (lh_two_posts u)`;
  lh_check "LH_POST_AX" LH_POST_AX
    `!k:num->A->bool raw w c a.
     lh_raw_test k w raw (lh_contribution (lh_post c a)) (FST (lh_post c a)) <=>
     raw (lh_global c []) IN lh_el k (lh_eval k w (lh_from_list []) (\i. lh_star k) a)`;
  lh_check "LH_POST_INSTALL" LH_POST_INSTALL
    `!k:num->A->bool raw handler e w c a.
    lh_advance k raw handler e w (lh_post c a) (lh_global c []) [] = raw (lh_global c [])`;
  lh_check "LH_TEST_PAIR" LH_TEST_PAIR
    `!k:num->A->bool raw handler u. oc_sizes k ==>
     (lh_ax k raw handler [] (lh_initial k) (lh_two_posts u) <=>
      raw (lh_global 0 []) IN lh_class k (lh_leval (lh_from_list []) u) /\
      raw (lh_global 1 []) IN lh_el k (raw (lh_global 0 [])))`;
  lh_check "LH_TEST_FALSE" LH_TEST_FALSE
    `!k:num->A->bool raw handler. oc_sizes k /\ raw (lh_global 0 []) = lh_bot k
    ==> ~(lh_ax k raw handler [] (lh_initial k) (lh_two_posts lh_zero))`;
  lh_check "LH_VOCAB_INCLUDES" LH_VOCAB_INCLUDES
    `!e out. lh_includes e out ==> lh_vocab e SUBSET lh_vocab out`;
  lh_check "LH_BATCH_MEM" LH_BATCH_MEM
    `!e items ss t. MEM t (lh_batch_out e items ss) <=>
    MEM t e \/ MEM t items \/
    ?s c n a. MEM s ss /\ MEM (lh_sig c n a) items /\ t = lh_checked c (list_of_seq s n)`;
  lh_check "LH_BATCH_ONE" LH_BATCH_ONE
    `!e items r. lh_batch_out e items [r] = APPEND e (lh_permit r items)`;
  lh_check "LH_BATCH_WEAKEN" LH_BATCH_WEAKEN
    `!e items ss s. MEM s ss ==>
      lh_vocab (APPEND e (lh_permit s items)) SUBSET lh_vocab (lh_batch_out e items ss)`;
  lh_check "LH_BATCH_BOUND" LH_BATCH_BOUND
    `!e items ss. lh_bound_names e /\ lh_fresh_batch e items ==>
    lh_bound_names (lh_batch_out e items ss)`;
  lh_check "LH_BATCH_SPLIT" LH_BATCH_SPLIT
    `!e items ss c n a ns. lh_prepared e /\ lh_fresh_batch e items /\
    MEM (lh_sig c n a) (lh_batch_out e items ss) /\ LENGTH ns = n /\
    MEM (lh_checked c ns) (lh_batch_out e items ss)
    ==> (MEM (lh_sig c n a) e /\ MEM (lh_checked c ns) e /\
          (!j b. MEM (lh_delta c j b) (lh_batch_out e items ss) ==> MEM (lh_delta c j b) e)) \/
        (MEM (lh_sig c n a) items /\ (?s. MEM s ss /\ ns = list_of_seq s n) /\
          (!j b. MEM (lh_delta c j b) (lh_batch_out e items ss) ==> MEM (lh_delta c j b) items))`;
  lh_check "LH_BATCH_SUPPORT" LH_BATCH_SUPPORT
    `!e items ss. lh_prepared e /\ lh_fresh_batch e items /\ ALL (lh_read_batch e items) ss
     ==> lh_env_support (lh_batch_out e items ss)`;
  lh_check "LH_PREPARE_LAYER" LH_PREPARE_LAYER
    `!e items r. lh_prepared e /\ lh_fresh_batch e items /\ lh_read_batch e items r /\
     lh_register (APPEND e (lh_permit r items))
    ==> lh_prepared (APPEND e (lh_permit r items))`;
  lh_check "LH_LAYER_INCLUDES" LH_LAYER_INCLUDES
    `!e items items' r. lh_includes items items' ==>
   lh_includes (APPEND e (lh_permit r items)) (APPEND e (lh_permit r items'))`;
  lh_check "LH_LAYER_READ" LH_LAYER_READ
    `!e items items' r a n. lh_includes items items' /\
     lh_reads (lh_vocab (APPEND e (lh_permit r items))) (lh_from_list (list_of_seq r n)) a ==>
     lh_reads (lh_vocab (APPEND e (lh_permit r items'))) (lh_from_list (list_of_seq r n)) a`;
  lh_check "LH_FRESH_HEADERS" LH_FRESH_HEADERS
    `!e m fs. lh_fresh e (lh_names fs) ==> lh_fresh_batch e (lh_headers m fs)`;
  lh_check "LH_HEADER_KEYS" LH_HEADER_KEYS
    `!e m r cap fs ps h. lh_prepared e /\ lh_check_families e m r cap fs ps h
      ==> lh_read_batch e (lh_headers m fs) r`;
  lh_check "LH_HEADER_SCOPE" LH_HEADER_SCOPE
    `!e m r cap fs ps h. lh_prepared e /\ lh_check_families e m r cap fs ps h
   ==> lh_prepared (APPEND e (lh_permit r (lh_headers m fs)))`;
  lh_check "LH_ALIGN_KEYS" LH_ALIGN_KEYS
    `!xs ys e m r cap g t. lh_prepared e /\
    lh_align r cap (lh_derives e m r cap) g xs ys /\
    lh_reads (lh_vocab e) (lh_from_list (list_of_seq r m)) t ==>
    lh_reads (lh_vocab e) (lh_from_list (list_of_seq r m)) (lh_close ys t)`;
  lh_check "LH_CTOR_KEYS" LH_CTOR_KEYS
    `!c e m r cap fs ps h f. lh_prepared e /\ lh_ctor_ok e m r cap fs ps h f c
    ==> lh_reads (lh_vocab e) (lh_from_list (list_of_seq r m)) (lh_con_type m f c)`;
  lh_check "LH_SKELETON_PERMIT" LH_SKELETON_PERMIT
    `!e r m fs vs.
    APPEND (APPEND e (lh_skeleton m fs vs))
        (lh_grants r (APPEND (lh_headers m fs) (lh_con_sigs m fs))) =
    APPEND e (lh_permit r (lh_skeleton m fs vs))`;
  lh_check "LH_SKELETON_ITEMS" LH_SKELETON_ITEMS
    `!m fs vs t. MEM t (lh_skeleton m fs vs) <=>
    (?f. MEM f fs /\ t = lh_sig (lh_name f) m (lh_header f)) \/
    (?f c. MEM f fs /\ MEM c (lh_ctors f) /\ t = lh_sig (lh_cname c) m (lh_con_type m f c)) \/
    t = lh_block m fs (lh_nonrec fs vs)`;
  lh_check "LH_SKELETON_FRESH" LH_SKELETON_FRESH
    `!e m fs vs. lh_fresh e (lh_names fs) ==> lh_fresh_batch e (lh_skeleton m fs vs)`;
  lh_check "LH_SKELETON_REGISTER" LH_SKELETON_REGISTER
    `!e m r fs vs. lh_register e /\ lh_fresh e (lh_names fs)
    ==> lh_register (APPEND e (lh_permit r (lh_skeleton m fs vs)))`;
  lh_check "LH_SKELETON_READ" LH_SKELETON_READ
    `!e m r cap fs ps h vs. lh_prepared e /\ lh_check_families e m r cap fs ps h
     ==> lh_read_batch e (lh_skeleton m fs vs) r`;
  lh_check "LH_SKELETON_SCOPE" LH_SKELETON_SCOPE
    `!e m r cap fs ps h vs. lh_prepared e /\ lh_check_families e m r cap fs ps h
     ==> lh_prepared (APPEND e (lh_permit r (lh_skeleton m fs vs)))`;
  lh_check "LH_PACK_NAME" LH_PACK_NAME
    `!p vs c n a. MEM (lh_sig c n a) (lh_publish vs p) ==> MEM c (lh_peer_names p)`;
  lh_check "LH_ENUM_CHECK" LH_ENUM_CHECK
    `!xs:A list ys:B list p. ALL2 p (lh_enum xs) ys ==>
    LENGTH ys = LENGTH xs /\ !i. i < LENGTH xs ==> p i (EL i ys)`;
  lh_check "LH_PACK_ORDER" LH_PACK_ORDER
    `!e exp m r cap ps h wide vs n v peers tys rows.
    lh_pack_ok e exp m r cap ps h wide vs (lh_peers n v peers tys rows) ==>
    LENGTH peers = LENGTH vs /\ LENGTH tys = LENGTH vs /\ LENGTH rows = LENGTH (lh_rows vs) /\
    lh_elim exp m r cap wide h v /\
    (!i. i < LENGTH vs ==> lh_stored_sig ps vs v r cap (lh_derives e n r cap) i (EL i tys)) /\
    (!j. j < LENGTH (lh_rows vs) ==>
       lh_row_check (APPEND e (lh_permit r (lh_generated_sigs n ps vs v peers)))
         n r cap ps vs v peers j (EL j rows))`;
  lh_check "LH_PEER_KEY" LH_PEER_KEY
    `!vs ys ps v r cap e n.
   ALL2 (lh_stored_sig ps vs v r cap (lh_derives e n r cap)) (lh_enum vs) ys /\
   lh_prepared e ==> !i. i < LENGTH vs ==>
     lh_reads (lh_vocab e) (lh_from_list (list_of_seq r n))
              (lh_close (FST (EL i ys)) (SND (EL i ys)))`;
  lh_check "LH_PACK_KEY" LH_PACK_KEY
    `!p e exp m r cap ps h wide vs c j a.
     lh_prepared e /\ lh_pack_ok e exp m r cap ps h wide vs p /\
     MEM (lh_sig c j a) (lh_publish vs p)
     ==> lh_reads (lh_vocab e) (lh_from_list (list_of_seq r j)) a`;
  lh_check "LH_INSTALL_SPLIT" LH_INSTALL_SPLIT
    `!e m r cap fs ks hits wide vs packs items.
    lh_install e m r cap fs ks hits wide vs packs (APPEND e items) ==>
    items = lh_block_items m fs vs packs /\
    lh_check_families e m r cap fs (lh_pars (HD fs)) (lh_height (HD fs)) /\
    lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs) /\
    ALL (lh_pack_ok (APPEND e (lh_permit r (lh_skeleton m fs vs)))
        (APPEND e (lh_permit r (lh_headers m wide))) m r cap
        (lh_pars (HD fs)) (lh_height (HD fs)) wide vs) packs`;
  lh_check "LH_FRESH_BLOCK" LH_FRESH_BLOCK
    `!e m fs vs packs. lh_fresh e (lh_names fs) /\
    lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs)
    ==> lh_fresh_batch e (lh_block_items m fs vs packs)`;
  lh_check "LH_READ_BLOCK" LH_READ_BLOCK
    `!e m r cap fs ps h vs packs exp wide.
    lh_prepared e /\ lh_check_families e m r cap fs ps h /\
    ALL (lh_pack_ok (APPEND e (lh_permit r (lh_skeleton m fs vs)))
       exp m r cap ps h wide vs) packs
    ==> lh_read_batch e (lh_block_items m fs vs packs) r`;
  lh_check "LH_BLOCK_SUPPORT" LH_BLOCK_SUPPORT
    `!e m r cap fs ks hits wide vs packs items.
     lh_prepared e /\ lh_install e m r cap fs ks hits wide vs packs (APPEND e items)
     ==> lh_fresh_batch e items /\ lh_read_batch e items r`;
  lh_check "LH_SKELETON_INDEX" LH_SKELETON_INDEX
    `!m fs vs. lh_indexed (lh_skeleton m fs vs)`;
  lh_check "LH_PUBLISH_INDEX" LH_PUBLISH_INDEX
    `!p vs. lh_indexed (lh_publish vs p)`;
  lh_check "LH_INDEX_APPEND" LH_INDEX_APPEND
    `!xs ys. lh_indexed xs /\ lh_indexed ys ==> lh_indexed (APPEND xs ys)`;
  lh_check "LH_INDEX_FLAT" LH_INDEX_FLAT
    `!xs f:A->lh_item list. (!x. lh_indexed (f x)) ==> lh_indexed (lh_concat_map f xs)`;
  lh_check "LH_INDEX_BLOCK" LH_INDEX_BLOCK
    `!m fs vs packs. lh_indexed (lh_block_items m fs vs packs)`;
  lh_check "LH_DESIGNATION_NAMES" LH_DESIGNATION_NAMES
    `!e ks cs items. lh_indexed e /\ lh_designate e ks cs (APPEND e items)
    ==> (!k c. MEM (lh_roleof k c) items ==> lh_named e c) /\
        (!t. MEM t items ==> ?k c. t = lh_roleof k c)`;
  lh_check "LH_INDEX_MORE" LH_INDEX_MORE
    `!e items ss. lh_indexed e /\ lh_indexed items ==> lh_indexed (lh_batch_out e items ss)`;
  lh_check "LH_PUBLISH_ONE" LH_PUBLISH_ONE
    `!e r cap c n a b items. lh_prepared e /\ lh_ordinary_ok e r cap c n a b /\
    (items = CONS (lh_sig c n a) (lh_public_body c n b) \/
     ?op. items = CONS (lh_sig c n a) (CONS (lh_roleof op c) (lh_public_body c n b)))
   ==> lh_fresh_batch e items /\ lh_indexed items /\ lh_read_batch e items r`;
  lh_check "LH_PUBLISH_ROLES" LH_PUBLISH_ROLES
    `!e ks cs items r. lh_indexed e /\ lh_designate e ks cs (APPEND e items)
    ==> lh_fresh_batch e items /\ lh_indexed items /\ lh_read_batch e items r`;
  lh_check "LH_TX_SUPPORT" LH_TX_SUPPORT
    `!tx catalog e s cap items. lh_prepared e /\ lh_indexed e /\
     lh_transaction catalog e s cap tx (APPEND e items)
     ==> lh_fresh_batch e items /\ lh_indexed items /\ lh_read_batch e items s`;
  lh_check "LH_TX_CHAIN" LH_TX_CHAIN
    `!catalog r cap e tx more out. lh_prepared e /\ lh_indexed e /\
    lh_extend catalog r cap e tx more out ==> lh_prepared out /\ lh_indexed out`;
  lh_check "LH_ALL_KEYS" LH_ALL_KEYS
    `!l catalog cap e. lh_program catalog cap e l /\ lh_prepared e /\ lh_indexed e ==>
    lh_prepared (lh_record_run e l) /\ lh_indexed (lh_record_run e l)`;
  lh_check "LH_HISTORY_KEYS" LH_HISTORY_KEYS
    `!ds catalog r cap e. lh_admitted catalog r cap ds e
    ==> lh_prepared e /\ lh_indexed e /\
        (!j s. MEM j (lh_manifest e) ==> lh_supported (lh_vocab e) s j) /\
        (!m s b. lh_known e s (lh_derives e m s b))`;
  lh_check "LH_SINGLE_NAMES" LH_SINGLE_NAMES
    `!e m r cap f us a c. lh_indexed e /\ lh_single e m r cap f us a c
    ==> lh_named e f /\ lh_named e (lh_cname c)`;
  lh_check "LH_PEER_NAMES_AT" LH_PEER_NAMES_AT
    `!e m r cap n v vs peers rows i us ps ls js.
   lh_indexed e /\ lh_peer_at e m r cap n v vs peers rows i us ps ls js
   ==> lh_named e (EL i peers)`;
  lh_check "LH_ROW_NAMED" LH_ROW_NAMED
    `!e n v vs peers rows i k j.
    lh_register e /\ lh_indexed e /\ MEM (lh_group n v vs peers rows) e /\ lh_row_at vs i k j
    ==> lh_named e (lh_cname (lh_row_ctor vs k))`;
  lh_check "LH_QUOT_NAMES" LH_QUOT_NAMES
    `!e f. lh_bound_names e /\ lh_qmajor e f ==>
    lh_named e (lh_id_of e lh_r_mk) /\
    (!u a d b h. f = lh_call (lh_id_of e lh_r_qind) [u] [a;d;b;h]
           ==> lh_named e (lh_id_of e lh_r_qind)) /\
    (!u v a d b l h. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;d;b;l;h]
           ==> lh_named e (lh_id_of e lh_r_qlift))`;
  lh_check "LH_PAGES_STATIC" LH_PAGES_STATIC
    `!e c n a b ss. lh_fresh e [c] ==> lh_static e (APPEND e (lh_pages c n a b ss))`;
  lh_check "LH_STATIC_PREFIX" LH_STATIC_PREFIX
    `!e out m r cap p g c us xs a. lh_static e out /\ lh_named e c /\
   lh_prefix out m r cap p g c us xs a ==> lh_prefix e m r cap p g c us xs a`;
  lh_check "LH_STATIC_SINGLE" LH_STATIC_SINGLE
    `!e out m r cap f us a c. lh_static e out ==>
    (lh_single out m r cap f us a c <=> lh_single e m r cap f us a c)`;
  lh_check "LH_STATIC_REBUILD" LH_STATIC_REBUILD
    `!e out m r cap p g f us ps z xs t. lh_static e out /\ lh_indexed e /\
    lh_rebuild out m r cap p g f us ps z xs t ==> lh_rebuild e m r cap p g f us ps z xs t`;
  lh_check "LH_STATIC_FIELD" LH_STATIC_FIELD
    `!e out m r cap p g f x u i a. lh_static e out /\ lh_indexed e /\
     lh_traverse out m r cap p g f x u i a ==> lh_traverse e m r cap p g f x u i a`;
  lh_check "LH_STATIC_BETA" LH_STATIC_BETA
    `!e out m r cap p g x y t. lh_static e out /\ lh_indexed e /\
    lh_proj_beta out m r cap p g x y t ==> lh_proj_beta e m r cap p g x y t`;
  lh_check "LH_STATIC_ETA" LH_STATIC_ETA
    `!e out m r cap p g x y t. lh_static e out /\ lh_indexed e /\
    lh_struct_eta out m r cap p g x y t ==> lh_struct_eta e m r cap p g x y t`;
  lh_check "LH_STATIC_PEER" LH_STATIC_PEER
    `!e out m r cap n v vs peers rs i us ps ls js. lh_static e out /\
    lh_peer_at out m r cap n v vs peers rs i us ps ls js
    ==> lh_peer_at e m r cap n v vs peers rs i us ps ls js`;
  lh_check "LH_STATIC_IOTA" LH_STATIC_IOTA
    `!e out m r cap p g x y t. lh_static e out /\ lh_indexed e /\ lh_register e /\
    lh_iota out m r cap p g x y t ==> lh_iota e m r cap p g x y t`;
  lh_check "LH_STATIC_ROLES" LH_STATIC_ROLES
    `!e out. lh_static e out ==> lh_id_of out = lh_id_of e /\ lh_present out = lh_present e`;
  lh_check "LH_STATIC_PRIMITIVES" LH_STATIC_PRIMITIVES
    `!e out. lh_static e out ==> lh_literal out = lh_literal e /\
      lh_numeric out = lh_numeric e /\ lh_qmajor out = lh_qmajor e`;
  lh_check "LH_STATIC_QUOT" LH_STATIC_QUOT
    `!e out m r cap p g x y a. lh_static e out /\ lh_bound_names e /\
    lh_quot_beta out m r cap p g x y a ==> lh_quot_beta e m r cap p g x y a`;
  lh_check "LH_STATIC_SCHEMES" LH_STATIC_SCHEMES
    `!k:num->A->bool w e out m r cap q.
    lh_static e out /\ lh_indexed e /\ lh_prepared e /\ lh_schemes k w e m r cap q ==>
    lh_schemes k w out m r cap q`;
  lh_check "LH_STATIC_USE" LH_STATIC_USE
    `!k:num->A->bool w v e items m r cap.
   lh_static e (APPEND e items) /\ lh_indexed e /\ lh_live k e w /\
   lh_agrees (lh_vocab e) w v ==>
   lh_meets k v r (lh_use_req (lh_vocab (APPEND e items)) (APPEND e items) m cap)`;
  lh_check "LH_PLAIN_MIXED" LH_PLAIN_MIXED
    `!k:num->A->bool raw handler e w a catalog cap.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_step_check catalog cap e a /\
    lh_raw_test k w raw (lh_contribution a) (FST a) /\ lh_plain_record a ==>
    lh_agrees (lh_vocab e) w (lh_advance k raw handler e w a) /\
    lh_live k (lh_record_out e a) (lh_advance k raw handler e w a)`;
  lh_check "LH_PARALLEL_MAP" LH_PARALLEL_MAP
    `!xs:A list ys:B list p f:A->C g:B->C.
    ALL2 p xs ys /\ (!x y. p x y ==> f x = g y) ==> MAP f xs = MAP g ys`;
  lh_check "LH_FLATTEN" LH_FLATTEN
    `!xs:A list ys:(B list)list p f:A->C list g:B->C.
   ALL2 p xs ys /\ (!x y. p x y ==> f x = MAP g y)
   ==> lh_concat_map f xs = MAP g (lh_concat_map I ys)`;
  lh_check "LH_EXPANDED_OUTLINE" LH_EXPANDED_OUTLINE
    `!f e s p q ren g. lh_expand_fam e s p q ren f g ==> lh_outline f = lh_outline g`;
  lh_check "LH_BUNDLE_OUTLINE" LH_BUNDLE_OUTLINE
    `!key ps vs. lh_copy_view ps key vs ==>
     MAP lh_outline (lh_bundle ps key) = MAP (lh_outline o lh_spec) vs`;
  lh_check "LH_WIDE_ORDER" LH_WIDE_ORDER
    `!e m r cap fs ps h keys hits wide vs.
    lh_expansion e m r cap fs ps h keys hits wide vs ==>
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs`;
  lh_check "LH_WIDE_ROW" LH_WIDE_ROW
    `!wide vs i k j.
     MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ lh_row_at vs i k j
     ==> i < LENGTH wide /\ j < LENGTH (lh_ctors (EL i wide)) /\
         lh_results (EL j (lh_ctors (EL i wide))) = lh_results (lh_row_ctor vs k) /\
         LENGTH (lh_fields (EL j (lh_ctors (EL i wide)))) = LENGTH (lh_fields (lh_row_ctor vs k)) /\
         EL j (lh_shapes (EL i vs)) = lh_row_shapes vs k`;
  lh_check "LH_CHOSEN_ROWS" LH_CHOSEN_ROWS
    `!k:num->A->bool w e exp m r cap wide ps h vs.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs
    ==> ?pick. !i z j. lh_row_at vs i z j ==>
        lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
          wide ps h ps ps I i (lh_results (lh_row_ctor vs z))
          (lh_fields (EL j (lh_ctors (EL i wide)))) (lh_row_shapes vs z)
          (FST (pick z)) (SND (pick z)) /\
        (!d. lh_fits k w r ps d ==>
          lh_layout k (lh_eval k w r) (lh_layout_height r cap h) d (FST (pick z)))`;
  lh_check "LH_ENUM_NODUP" LH_ENUM_NODUP
    `!xs:A list. PAIRWISE (\i j. ~(i = j)) (lh_enum xs)`;
  lh_check "LH_ROW_NODUP" LH_ROW_NODUP
    `!vs. PAIRWISE (\x y. ~(x = y)) (lh_rows vs)`;
  lh_check "LH_DISTINCT_EL" LH_DISTINCT_EL
    `!xs:A list. PAIRWISE (\x y. ~(x = y)) xs ==>
      !i j. i < LENGTH xs /\ j < LENGTH xs /\ EL i xs = EL j xs ==> i = j`;
  lh_check "LH_ROW_UNIQUE" LH_ROW_UNIQUE
    `!vs i j z u. lh_row_at vs i z j /\ lh_row_at vs i u j ==> z = u`;
  lh_check "LH_ROW_EXISTS" LH_ROW_EXISTS
    `!vs i j. i < LENGTH vs /\ j < LENGTH (lh_ctors (lh_spec (EL i vs))) ==>
     ?z. lh_row_at vs i z j`;
  lh_check "LH_METHOD_SLOT" LH_METHOD_SLOT
    `!vs i k j. lh_row_at vs i k j ==> k < lh_width vs /\
    lh_width vs - SUC (LENGTH vs + k) = LENGTH (lh_rows vs) - SUC k`;
  lh_check "LH_PICK_TRACE" LH_PICK_TRACE
    `!e exp m r cap wide ps h vs i j.
    lh_positive e exp m r cap wide ps h vs /\ i < LENGTH wide /\
    j < LENGTH (lh_ctors (EL i wide))
    ==> let u = lh_pick_row e exp m r cap wide ps h vs i j in
        lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
          wide ps h ps ps I i (lh_results (EL j (lh_ctors (EL i wide))))
          (lh_fields (EL j (lh_ctors (EL i wide)))) (EL j (lh_shapes (EL i vs)))
          (FST u) (SND u)`;
  lh_check "LH_PICK_LAYOUT" LH_PICK_LAYOUT
    `!k:num->A->bool w e exp m r cap wide ps h vs d i j.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_positive e exp m r cap wide ps h vs /\ i < LENGTH wide /\
    j < LENGTH (lh_ctors (EL i wide))
    ==> lh_layout k (lh_eval k w r) (lh_layout_height r cap h) d
          (FST (lh_pick_row e exp m r cap wide ps h vs i j))`;
  lh_check "LH_ROW_RANGE_AT" LH_ROW_RANGE_AT
    `!vs z. z IN lh_row_range vs ==> lh_row_at vs (lh_row_index vs z) z (lh_row_tag vs z)`;
  lh_check "LH_CHOSEN_TRACE" LH_CHOSEN_TRACE
    `!e exp m r cap wide ps h vs z.
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ z IN lh_row_range vs
    ==> let u = lh_at_row vs (lh_pick_row e exp m r cap wide ps h vs) z in
        let i = lh_row_index vs z and j = lh_row_tag vs z in
        lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
          wide ps h ps ps I i (lh_results (lh_row_ctor vs z))
          (lh_fields (EL j (lh_ctors (EL i wide)))) (lh_row_shapes vs z)
          (FST u) (SND u)`;
  lh_check "LH_ORIGINAL_SMALL" LH_ORIGINAL_SMALL
    `!k:num->A->bool h r vs args q. oc_sizes k /\ 0 < h
   ==> lh_original_desc k h (lh_original_label k h r vs) args q IN lh_stage k h`;
  lh_check "LH_COMPILED_LAYOUT" LH_COMPILED_LAYOUT
    `!k:num->A->bool w e exp m r cap wide ps h vs d z.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ z IN lh_row_range vs
    ==> lh_layout k (lh_eval k w r) (lh_layout_height r cap h) d
         ((FST o lh_at_row vs (lh_pick_row e exp m r cap wide ps h vs)) z)`;
  lh_check "LH_COMPILED_READY" LH_COMPILED_READY
    `!k:num->A->bool w e exp m r cap wide ps h vs d.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ 0 < lh_leval r h
    ==> let pick = lh_pick_row e exp m r cap wide ps h vs in
        lh_direct_ready k (lh_leval r h) (lh_eval k w r) d
          (lh_original_label k (lh_leval r h) r vs)
          (lh_ordered_table wide (\i j. FST (pick i j))) (lh_row_range vs)
          (FST o lh_at_row vs pick)`;
  lh_check "LH_COMPILED_POSITIVE" LH_COMPILED_POSITIVE
    `!k:num->A->bool w e exp m r cap wide ps h vs d args.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ 0 < lh_leval r h
    ==> let pick = lh_pick_row e exp m r cap wide ps h vs in
        let l = lh_leval r h and ev = lh_eval k w r in
        let b = lh_original_label k l r vs and tab = lh_ordered_table wide (\i j. FST (pick i j)) in
        let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
        let sys = lh_direct_rules k l ev d b tab (lh_row_range vs) rows
                    (lh_row_index vs) result (lh_row_tag vs) in
        let a = lh_direct_header k l ev d b tab (lh_row_range vs) rows
                   (lh_row_index vs) result (lh_row_tag vs) (lh_original_desc k l b args) in
        lh_distinguishes k ev d rows sys /\
        lh_connected k ev d (lh_row_range vs) rows (lh_row_index vs) result
           (lh_direct_node k l ev d b tab rows (lh_row_index vs) result (lh_row_tag vs)) a /\
        (!q. a q IN lh_class k l /\ lh_el k (a q) = lh_fiber sys q)`;
  lh_check "LH_COMPILED_PREDICATE" LH_COMPILED_PREDICATE
    `!k:num->A->bool w e exp m r cap wide ps h vs d.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ lh_leval r h = 0
    ==> let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
        let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
        let sys = lh_pred_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result in
        let a = lh_pred_header k ev d (lh_row_range vs) rows (lh_row_index vs) result in
        lh_connected k ev d (lh_row_range vs) rows (lh_row_index vs) result (\s f. lh_star k) a /\
        (!q. a q IN lh_class k 0 /\ lh_el k (a q) = lh_fiber sys q)`;
  lh_check "LH_LEVEL_ADMIT" LH_LEVEL_ADMIT
    `!catalog. lh_program catalog 1 [] [lh_level_record] /\
     lh_record_run [] [lh_level_record] =
        [lh_sig 4 1 (lh_sort_tm (lh_param 0)); lh_checked 4 [0]]`;
  lh_check "LH_FOREIGN_CALL" LH_FOREIGN_CALL
    `!r. r 0 = 1 ==>
    let e = lh_record_run [] [lh_level_record] in
      lh_decl e 1 r 1 4 [lh_zero] (lh_sort_tm lh_zero) /\
      (!a. ~lh_decl e 1 r 1 4 [lh_param 0] a) /\
      lh_derives e 1 r 1 (lh_eq [] (lh_const_tm 4 [lh_zero])
                           (lh_const_tm 4 [lh_zero]) (lh_sort_tm lh_zero))`;
  lh_check "LH_LEVEL_FOLD" LH_LEVEL_FOLD
    `!k:num->A->bool raw handler r d.
   lh_eval k (lh_build k raw handler [] (lh_initial k) [lh_level_record]) r d
             (lh_const_tm 4 [lh_zero]) = raw (lh_global 4 [0]) /\
   (r 0 = 1 ==> lh_build k raw handler [] (lh_initial k) [lh_level_record]
              (lh_global 4 [r 0]) [] = lh_bot k)`;
  lh_check "LH_DEPENDENT_TEST" LH_DEPENDENT_TEST
    `!k:num->A->bool raw handler. oc_sizes k ==>
    lh_program lh_catalog 2 [] (lh_two_posts (lh_succ lh_zero)) /\
    (lh_ax k raw handler [] (lh_initial k) (lh_two_posts (lh_succ lh_zero)) <=>
      raw (lh_global 0 []) IN lh_class k 1 /\
      raw (lh_global 1 []) IN lh_el k (raw (lh_global 0 [])))`;
  lh_check "LH_FALSE_TEST" LH_FALSE_TEST
    `!k:num->A->bool raw handler. oc_sizes k /\ raw (lh_global 0 []) = lh_bot k
    ==> lh_program lh_catalog 1 [] (lh_two_posts lh_zero) /\
        lh_ax k raw handler [] (lh_initial k) [lh_post 0 (lh_sort_tm lh_zero)] /\
        ~lh_ax k raw handler [] (lh_initial k) (lh_two_posts lh_zero)`;
  lh_check "LH_LIVE_EXPORTS" LH_LIVE_EXPORTS
    `!k:num->A->bool w e j r. lh_live k e w /\ lh_export e j ==> lh_meets k w r j`;
  lh_check "LH_EXTENDED_VALUES" LH_EXTENDED_VALUES
    `!k:num->A->bool w e out v r. lh_live k e w /\ lh_prepared out /\
    lh_extension_data k e w out v ==> lh_values k v r out`;
  lh_check "LH_EXTENSION_LIVE" LH_EXTENSION_LIVE
    `!k:num->A->bool w e out v. oc_sizes k /\ lh_live k e w /\ lh_prepared out /\
    lh_extension_data k e w out v ==> lh_live k out v`;
  lh_check "LH_REMAINING_APPEND" LH_REMAINING_APPEND
    `!xs ys k:num->A->bool raw handler e w.
    lh_remaining k raw handler e w (APPEND xs ys) <=>
      lh_remaining k raw handler e w xs /\
      lh_remaining k raw handler (lh_record_run e xs) (lh_build k raw handler e w xs) ys`;
  lh_check "LH_MIXED_STEP" LH_MIXED_STEP
    `!k:num->A->bool raw handler e w a catalog cap.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_step_check catalog cap e a /\
    lh_raw_test k w raw (lh_contribution a) (FST a) /\
    (~lh_plain_record a /\ lh_live k e w ==>
      lh_extension_data k e w (lh_record_out e a) (lh_advance k raw handler e w a))
    ==> lh_agrees (lh_vocab e) w (lh_advance k raw handler e w a) /\
        lh_live k (lh_record_out e a) (lh_advance k raw handler e w a) /\
        lh_indexed (lh_record_out e a)`;
  lh_check "LH_MIXED_RUN" LH_MIXED_RUN
    `!l k:num->A->bool raw handler catalog cap e w.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_program catalog cap e l /\ lh_ax k raw handler e w l /\ lh_remaining k raw handler e w l
    ==> lh_live k (lh_record_run e l) (lh_build k raw handler e w l) /\
        lh_indexed (lh_record_run e l) /\ lh_agrees (lh_vocab e) w (lh_build k raw handler e w l)`;
  lh_check "LH_MIXED_PREFIX" LH_MIXED_PREFIX
    `!k:num->A->bool raw handler catalog cap xs ys.
    oc_sizes k /\ lh_program catalog cap [] (APPEND xs ys) /\
    lh_ax k raw handler [] (lh_initial k) (APPEND xs ys) /\ lh_remaining k raw handler [] (lh_initial k) (APPEND xs ys)
    ==> let e = lh_record_run [] xs and w = lh_build k raw handler [] (lh_initial k) xs in
        lh_live k e w /\ lh_agrees (lh_vocab e) w
                    (lh_build k raw handler [] (lh_initial k) (APPEND xs ys))`;
  lh_check "LH_MIXED_SOUND" LH_MIXED_SOUND
    `!k:num->A->bool raw handler catalog cap l.
    oc_sizes k /\ lh_program catalog cap [] l /\
    lh_ax k raw handler [] (lh_initial k) l /\ lh_remaining k raw handler [] (lh_initial k) l
    ==> let e = lh_record_run [] l and w = lh_build k raw handler [] (lh_initial k) l in
        !m r b g x y t. lh_derives e m r b (lh_eq g x y t) ==> lh_holds k w r g x y t`;
  lh_check "LH_PLAIN_CLOSED" LH_PLAIN_CLOSED
    `!l k:num->A->bool raw handler e w.
    ALL lh_plain_record l ==> lh_remaining k raw handler e w l`;
  lh_check "LH_ARCHIVE_SPLIT" LH_ARCHIVE_SPLIT
    `!ds more catalog r cap e l.
   lh_archive catalog r cap e (APPEND ds more) l <=>
    ?xs ys. l = APPEND xs ys /\ lh_archive catalog r cap e ds xs /\
       lh_archive catalog r cap (lh_record_run e xs) more ys`;
  lh_check "LH_MARK_MAP" LH_MARK_MAP
    `!r l. MAP FST (MAP (lh_mark_goal r) l) = l`;
  lh_check "LH_MARK_MEM" LH_MARK_MEM
    `!l z r. MEM (lh_mark_goal r z) (MAP FST (lh_mark_proof r l)) <=> MEM z (MAP FST l)`;
  lh_check "LH_MARK_VALID" LH_MARK_VALID
    `!l e m r cap. lh_verify_nodes e m r cap (lh_mark_proof r l) <=> lh_proof_list e m r cap l`;
  lh_check "LH_NODE_SOUND" LH_NODE_SOUND
    `!l e m r cap. lh_verify_nodes e m r cap l ==>
     !z. MEM z (MAP FST l) ==>
       lh_derives e m r cap (FST z) /\ SND z = lh_num_goal r (FST z)`;
  lh_check "LH_NODE_EXACT" LH_NODE_EXACT
    `!e m r cap z y. (?l. lh_verify_nodes e m r cap l /\ MEM (z,y) (MAP FST l)) <=>
    lh_derives e m r cap z /\ y = lh_num_goal r z`;
  lh_check "LH_NODE_PRESENTATION" LH_NODE_PRESENTATION
    `!catalog ds e m r cap z. lh_source catalog ds e m r cap z <=>
    ?l nodes. lh_archive catalog r cap [] ds l /\ lh_program catalog cap [] l /\
      e = lh_record_run [] l /\ lh_verify_nodes e m r cap nodes /\
      MEM (z,lh_num_goal r z) (MAP FST nodes)`;
  lh_check "LH_PRESERVE_EQUATION" LH_PRESERVE_EQUATION
    `!k:num->A->bool w v e m r b g x y t.
    oc_sizes k /\ lh_live k e w /\ lh_agrees (lh_vocab e) w v /\
    lh_derives e m r b (lh_eq g x y t) ==>
    lh_holds k v r g x y t /\
    (!s d. (lh_fits k w r g d <=> lh_fits k v s (lh_tground r g) d) /\
           lh_eval k w r d x = lh_eval k v s d (lh_ground r x) /\
           lh_eval k w r d y = lh_eval k v s d (lh_ground r y) /\
           lh_eval k w r d t = lh_eval k v s d (lh_ground r t))`;
  lh_check "LH_CHECKED_PREFIX" LH_CHECKED_PREFIX
    `!k:num->A->bool raw handler catalog cap xs ys m r b g x y t nodes.
    oc_sizes k /\ lh_program catalog cap [] (APPEND xs ys) /\
    lh_ax k raw handler [] (lh_initial k) (APPEND xs ys) /\
    lh_remaining k raw handler [] (lh_initial k) (APPEND xs ys) /\
    lh_verify_nodes (lh_record_run [] xs) m r b nodes /\
    MEM (lh_eq g x y t,lh_num_goal r (lh_eq g x y t)) (MAP FST nodes)
    ==> let w = lh_build k raw handler [] (lh_initial k) xs in
        let v = lh_build k raw handler [] (lh_initial k) (APPEND xs ys) in
        lh_holds k v r g x y t /\
        (!s d. (lh_fits k w r g d <=> lh_fits k v s (lh_tground r g) d) /\
           lh_eval k w r d x = lh_eval k v s d (lh_ground r x) /\
           lh_eval k w r d y = lh_eval k v s d (lh_ground r y) /\
           lh_eval k w r d t = lh_eval k v s d (lh_ground r t))`;
  lh_check "LH_PLAIN_INDEPENDENT" LH_PLAIN_INDEPENDENT
    `!l k:num->A->bool raw f g e w. ALL lh_plain_record l ==>
     lh_build k raw f e w l = lh_build k raw g e w l /\
     (lh_ax k raw f e w l <=> lh_ax k raw g e w l)`;
  lh_check "LH_PLAIN_ARCHIVE" LH_PLAIN_ARCHIVE
    `!catalog ds r cap e l. lh_archive catalog r cap e ds l /\
    ALL (\d. ?c n a b. FST d = lh_ordinary c n a b) ds ==> ALL lh_plain_record l`;
  lh_check "LH_PLAIN_SOURCE" LH_PLAIN_SOURCE
    `!catalog ds r cap e. lh_admitted catalog r cap ds e /\
   ALL (\d. ?c n a b. FST d = lh_ordinary c n a b) ds ==>
   ?l. lh_archive catalog r cap [] ds l /\ lh_program catalog cap [] l /\
       e = lh_record_run [] l /\ ALL lh_plain_record l /\
       (!k:num->A->bool raw handler. oc_sizes k /\ lh_ax k raw handler [] (lh_initial k) l ==>
         let w = lh_build k raw handler [] (lh_initial k) l in
         lh_live k e w /\
         (!m s b g x y t. lh_derives e m s b (lh_eq g x y t) ==> lh_holds k w s g x y t) /\
         (!xs ys. l = APPEND xs ys ==>
            lh_agrees (lh_vocab (lh_record_run [] xs))
               (lh_build k raw handler [] (lh_initial k) xs) w))`;
  lh_check "LH_KEYS_TRANS" LH_KEYS_TRANS
    `!e u v. lh_same_keys e u /\ lh_same_keys u v ==> lh_same_keys e v`;
  lh_check "LH_KEYS_STEP" LH_KEYS_STEP
    `!catalog r cap e tx more out. lh_prepared e /\ lh_indexed e /\
    lh_extend catalog r cap e tx more out ==> lh_same_keys e out`;
  lh_check "LH_KEYS_RUN" LH_KEYS_RUN
    `!l catalog cap e. lh_program catalog cap e l /\ lh_prepared e /\ lh_indexed e
    ==> lh_same_keys e (lh_record_run e l)`;
  lh_check "LH_PREFIX_KEYS" LH_PREFIX_KEYS
    `!xs ys catalog cap. lh_program catalog cap [] (APPEND xs ys)
    ==> let e = lh_record_run [] xs and out = lh_record_run [] (APPEND xs ys) in
       lh_same_keys e out /\
       (!m r b c us a. lh_named e c ==> (lh_decl out m r b c us a <=> lh_decl e m r b c us a))`;
  lh_check "LH_DEMO_EXTRACT" LH_DEMO_EXTRACT
    `!catalog r. lh_archive catalog r 1 [] lh_demo_history lh_demo_records /\
    lh_program catalog 1 [] lh_demo_records /\ lh_record_run [] lh_demo_records = lh_demo_env /\
    ALL lh_plain_record lh_demo_records`;
  lh_check "LH_DEMO_FOLD" LH_DEMO_FOLD
    `!k:num->A->bool raw handler. oc_sizes k ==>
    let w = lh_build k raw handler [] (lh_initial k) lh_demo_records in
     (lh_ax k raw handler [] (lh_initial k) lh_demo_records <=>
         raw (lh_global 0 []) IN lh_class k 0) /\
     w (lh_global 0 []) [] = raw (lh_global 0 []) /\
     w (lh_global 1 []) [] = raw (lh_global 0 []) /\
     w (lh_global 2 []) [] = raw (lh_global 0 []) /\
     w (lh_global 3 []) [] = lh_star k`;
  lh_check "LH_INDEX_FREE" LH_INDEX_FREE
    `!es k:num->A->bool w e m r cap g d u xs.
    lh_derives e m r cap (lh_ctx (APPEND g es)) /\
    (!i. i < LENGTH g ==> d i = u i) /\
    lh_index_spine k (lh_eval k w r) d es xs
    ==> lh_index_spine k (lh_eval k w r) u es xs`;
  lh_check "LH_SPINE_LENGTH" LH_SPINE_LENGTH
    `!xs r cap p g ys. lh_align r cap p g xs ys ==> LENGTH xs = LENGTH ys`;
  lh_check "LH_FEED_PARAMS" LH_FEED_PARAMS
    `!k:num->A->bool w r d n u l. lh_shifted d n u ==>
   !i. i < l ==> (lh_eval k w r u o lh_feed lh_var (lh_vars l n)) i = d i`;
  lh_check "LH_TRACE_LEGAL" LH_TRACE_LEGAL
    `!k:num->A->bool w e exp m r cap p fs ps h g c u i js a ts d base.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_check_families e m r cap fs ps h /\
    lh_fits k w r c d /\ lh_shifted base (LENGTH c - LENGTH ps) d /\
    lh_endpoint_trace exp m r cap p (lh_derives e m r cap) fs ps g c u i js a ts
    ==> lh_index_domain k w r base fs (lh_index_at (lh_eval k w r) d i ts)`;
  lh_check "LH_EXTEND_NIL" LH_EXTEND_NIL
    `!k:num->A->bool d. oc_sizes k ==> lh_extend_tuple k d (lh_tuple k []) = d`;
  lh_check "LH_VIS_MEMBER" LH_VIS_MEMBER
    `!k:num->A->bool n a x. oc_sizes k /\ lh_visible k n a /\ x IN lh_el k a
    ==> lh_valid k x`;
  lh_check "LH_TYPED_SAMPLES" LH_TYPED_SAMPLES
    `!ds k:num->A->bool v d h x.
    oc_sizes k /\ lh_bounded k v h d ds /\ x IN lh_samples k v d ds
    ==> ?xs. x = lh_tuple k xs /\ ALL (lh_valid k) xs`;
  lh_check "LH_TYPED_CHOICES" LH_TYPED_CHOICES
    `!zs k:num->A->bool v d h x.
    oc_sizes k /\ lh_layout k v h d zs /\ x IN lh_choices k v d zs
    ==> ?xs. x = lh_tuple k xs /\ ALL (lh_valid k) xs`;
  lh_check "LH_LATER_CHOICE" LH_LATER_CHOICE
    `!zs k:num->A->bool v d j x y l.
   oc_sizes k /\ lh_layout k v l d zs /\ x IN lh_choices k v d zs /\ y IN lh_ports k v d zs j x
   ==> j <= lh_row_number k y`;
  lh_check "LH_TRACK_START" LH_TRACK_START
    `!ps d:num->A. lh_track_params ps d ps d`;
  lh_check "LH_TRACK_PUSH" LH_TRACK_PUSH
    `!ps base:num->A c d a x. lh_track_params ps base c d ==>
     lh_track_params ps base (lh_ext c a) (lh_push x d)`;
  lh_check "LH_INPUT_LEGAL" LH_INPUT_LEGAL
    `!bs k:num->A->bool w e exp m r cap p fs ps h g c u a i js ds ts d base y.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_check_families e m r cap fs ps h /\
    lh_fits k w r c d /\ lh_track_params ps base c d /\
    lh_input_trace exp m r cap p (lh_derives e m r cap) fs ps h g c u a bs i js ds ts /\
    y IN lh_samples k (lh_eval k w r) d ds
    ==> lh_index_domain k w r base fs
          (lh_index_at (lh_eval k w r) (lh_extend_tuple k d y) i ts)`;
  lh_check "LH_FIELD_LEGAL" LH_FIELD_LEGAL
    `!zs k:num->A->bool w e exp m r cap p fs ps h g c u i js ss slots ts d base j x.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_check_families e m r cap fs ps h /\
    lh_fits k w r c d /\ lh_track_params ps base c d /\
    lh_field_trace exp m r cap p (lh_derives e m r cap) fs ps h g c u i js zs ss slots ts /\
    x IN lh_choices k (lh_eval k w r) d slots
    ==> lh_index_domain k w r base fs
          (lh_index_at (lh_eval k w r) (lh_extend_tuple k d x) i ts) /\
        (!y. y IN lh_ports k (lh_eval k w r) d slots j x ==>
           lh_index_domain k w r base fs (lh_port_target k (lh_eval k w r) d slots j x y))`;
  lh_check "LH_COMPILED_INDICES" LH_COMPILED_INDICES
    `!k:num->A->bool w e exp m r cap wide ps h vs d.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_check_families e m r cap wide ps h /\
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs
    ==> let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
        let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
        let legal = lh_index_domain k w r d wide in
        !s. s IN lh_shape_set k ev d (lh_row_range vs) rows ==>
            legal (lh_shape_index k ev d (lh_row_index vs) result s) /\
            !x. x IN lh_shape_ports k ev d rows s ==> legal (lh_shape_target k ev d rows s x)`;
  lh_check "LH_INSTALL_TARGETS" LH_INSTALL_TARGETS
    `!k:num->A->bool w e m r cap fs ks hits wide vs packs out d.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r (lh_pars (HD fs)) d /\
    lh_install e m r cap fs ks hits wide vs packs out
    ==> let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
        let exp = APPEND e (lh_permit r (lh_headers m wide)) in
        let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
        let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
        lh_targets k ev d (lh_row_range vs) rows (lh_row_index vs) result
                   (lh_index_domain k w r d wide)`;;
