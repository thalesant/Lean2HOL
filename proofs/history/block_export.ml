(* A new requirement has a new name, its own signature and an
   assignment which validated exactly this tuple. *)
let LH_EXPORT_ISSUE = prove
 (`!limit e a j.
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
    lh_export (lh_record_out e a) j /\ ~lh_export e j
    ==> ?s c n t. lh_backs e a s /\ MEM (lh_sig c n t) (FST (SND a)) /\
          (j = lh_value_req c (list_of_seq s n) t \/
           ?p b. MEM (lh_delta c p b) (FST (SND a)) /\
                 j = lh_delta_req c (list_of_seq s n) t b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_same_keys e (lh_record_out e a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_KEYS_STEP; LH_RECORD_STEP]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_EXPORT]) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (X_CHOOSE_THEN `n:num`
    (X_CHOOSE_THEN `t:lh_term` (X_CHOOSE_THEN `ns:num list`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  SUBGOAL_THEN `~lh_named e c` ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `c:num` o GEN_REWRITE_RULE I [LH_SAME_KEYS]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN UNDISCH_TAC `~lh_export e j` THEN
    REWRITE_TAC[LH_EXPORT; NOT_CLAUSES; TAUT `(~p ==> F) <=> p`] THEN
    MAP_EVERY EXISTS_TAC [`c:num`;`n:num`;`t:lh_term`;`ns:num list`] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!p b. MEM (lh_delta c p b) (lh_record_out e a) ==>
      MEM (lh_delta c p b) (FST (SND a))) /\
    MEM (lh_sig c n t) (FST (SND a)) /\ MEM (lh_checked c ns) (lh_contribution a)`
    STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_OUT_CONTRIBUTION; MEM_APPEND]) THEN
    REWRITE_TAC[LH_OUT_CONTRIBUTION; MEM_APPEND] THEN
    ASM_MESON_TAC[LH_RECORD_ITEMS; distinctness "lh_item"; LH_PREPARED; LH_BOUND_NAMES; LH_NAMED];
    ALL_TAC] THEN
  MP_TAC(SPECL [`limit:num`;`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `c:num`;`ns:num list`] LH_BACKING_KEY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC [`s:num->num`;`c:num`;`n:num`;`t:lh_term`] THEN ASM_MESON_TAC[]);;

let LH_BLOCK_EXPORT = prove
 (`!limit e a m fs ks hits wide vs packs j.
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_export (lh_record_out e a) j /\ ~lh_export e j
    ==> ?s. lh_backs e a s /\
       (lh_export (APPEND e (lh_permit s (lh_skeleton m fs vs))) j \/
        ?n l peers tys rows i. MEM (lh_peers n l peers tys rows) packs /\ i < LENGTH vs /\
          j = lh_value_req (EL i peers) (list_of_seq s n)
            (lh_close (FST (EL i tys)) (SND (EL i tys))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`limit:num`;`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `j:lh_request`] LH_EXPORT_ISSUE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `s:num->num` (X_CHOOSE_THEN `c:num`
      (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `t:lh_term` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))))] THEN
  EXISTS_TAC `s:num->num` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p -> STRIP_ASSUME_TAC
    (MATCH_MP LH_INSTALL_SPLIT (MATCH_MP LH_BACKED_INSTALL (CONJ th p))))) THEN
  SUBGOAL_THEN `j = lh_value_req c (list_of_seq s n) t` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_SKELETON_ITEMS; LH_MEM_FLAT;
      distinctness "lh_item"] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `x:lh_pack` (cases "lh_pack")) THEN
    DISCH_THEN(REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [LH_PUBLISH]) THEN
    REWRITE_TAC[MEM_APPEND; LH_STORED_SIGS; MEM_MAP; MEM; distinctness "lh_item"];
    ALL_TAC] THEN
  UNDISCH_TAC `MEM (lh_sig c n t) (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))` THEN
  ASM_REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_MEM_FLAT] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `p:lh_pack` STRIP_ASSUME_TAC)) THENL
   [DISJ1_TAC THEN REWRITE_TAC[LH_EXPORT] THEN
    MAP_EVERY EXISTS_TAC [`c:num`;`n:num`;`t:lh_term`;`list_of_seq (s:num->num) n`] THEN
    ASM_REWRITE_TAC[LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM; LENGTH_LIST_OF_SEQ] THEN ASM_MESON_TAC[];
    DISJ2_TAC] THEN
  MP_TAC(ISPEC `p:lh_pack` (cases "lh_pack")) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `l:lh_level`
    (X_CHOOSE_THEN `peers:num list` (X_CHOOSE_THEN `tys:(lh_entry list#lh_term)list`
      (X_CHOOSE_THEN `rows:(num#num#num#lh_shape list#lh_term)list` SUBST_ALL_TAC))))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [LH_PUBLISH]) THEN
  REWRITE_TAC[MEM_APPEND; LH_STORED_SIGS; MEM_MAP; MEM; distinctness "lh_item";
    injectivity "lh_item"; LH_MEM_ENUM] THEN DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`k:num`;`l:lh_level`;`peers:num list`;`tys:(lh_entry list#lh_term)list`;
    `rows:(num#num#num#lh_shape list#lh_term)list`;`i:num`] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM ALL_MEM]) THEN
  DISCH_THEN(MP_TAC o SPEC `lh_peers k l peers tys rows`) THEN
  ASM_REWRITE_TAC[LH_PACK_OK] THEN ASM_MESON_TAC[]);;
