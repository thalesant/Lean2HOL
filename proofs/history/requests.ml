(* One manifest, generated from actual declarations and checked keys.
   No semantic test occurs in its construction. *)
let LH_EXPORT = new_definition
 `lh_export e j <=>
   ?c n a ns. MEM (lh_sig c n a) e /\ LENGTH ns = n /\ MEM (lh_checked c ns) e /\
      (j = lh_value_req c ns a \/
       ?p b. MEM (lh_delta c p b) e /\ j = lh_delta_req c ns a b)`;;

let LH_EXPORT_FINITE = prove
 (`!e. FINITE {j | lh_export e j}`,
  GEN_TAC THEN
  SUBGOAL_THEN `!t u v. FINITE {j | ?c n a ns.
     t = lh_sig c n a /\ u = lh_checked c ns /\
     (j = lh_value_req c ns a \/ ?p b. v = lh_delta c p b /\ j = lh_delta_req c ns a b)}`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{(@j. ?c n a ns. t = lh_sig c n a /\ u = lh_checked c ns /\ j = lh_value_req c ns a),
          (@j. ?c n a ns p b. t = lh_sig c n a /\ u = lh_checked c ns /\ v = lh_delta c p b /\
                               j = lh_delta_req c ns a b)}` THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    REPEAT STRIP_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    ASM_REWRITE_TAC[injectivity "lh_item"] THEN MESON_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `UNIONS (IMAGE (\t. UNIONS (IMAGE (\u. UNIONS (IMAGE (\v.
     {j | ?c n a ns. t = lh_sig c n a /\ u = lh_checked c ns /\
     (j = lh_value_req c ns a \/ ?p b. v = lh_delta c p b /\ j = lh_delta_req c ns a b)})
      (set_of_list e))) (set_of_list e))) (set_of_list e))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FINITE_SET_OF_LIST; FORALL_IN_IMAGE];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; LH_EXPORT; UNIONS_IMAGE; IN_ELIM_THM; IN_SET_OF_LIST] THEN
      MESON_TAC[]]]);;

let LH_MANIFEST = new_definition
 `lh_manifest e = list_of_set {j | lh_export e j}`;;

let LH_MANIFEST_MEM = prove
 (`!e j. MEM j (lh_manifest e) <=> lh_export e j`,
  SIMP_TAC[LH_MANIFEST; GSYM IN_SET_OF_LIST; SET_OF_LIST_OF_SET; LH_EXPORT_FINITE; IN_ELIM_THM]);;

let LH_ENV_SUPPORT = new_definition
 `lh_env_support e <=> !j r. lh_export e j ==> lh_supported (lh_vocab e) r j`;;

let LH_MANIFEST_COVERS = prove
 (`!e m cap. ~MEM lh_templates e
    ==> lh_covers e m cap (CONS (lh_use_req (lh_vocab e) e m cap) (lh_manifest e))`,
  SIMP_TAC[LH_COVERS; MEM; LH_MANIFEST_MEM; LH_EXPORT] THEN MESON_TAC[]);;

let LH_MANIFEST_STABLE = prove
 (`!k:num->A->bool w v r e items news.
    lh_env_support e /\ lh_signature k w r (lh_manifest e) /\ lh_agrees (lh_vocab e) w v
    ==> ALL (lh_supported (lh_vocab (APPEND e items)) r) (lh_manifest e) /\
        (lh_signature k v r (APPEND (lh_manifest e) news) <=> lh_signature k v r news)`,
  REWRITE_TAC[LH_ENV_SUPPORT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM; LH_MANIFEST_MEM] THEN ASM_MESON_TAC[LH_VOCAB_APPEND; LH_REQUEST_MONO];
    MATCH_MP_TAC LH_EXTENSION THEN
    MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`lh_vocab e`] THEN
    ASM_SIMP_TAC[GSYM ALL_MEM; LH_MANIFEST_MEM]]);;
