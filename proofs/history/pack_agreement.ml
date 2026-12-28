let LH_PACK_AGREEMENT = prove
 (`!e a r m fs ks hits wide vs packs n l peers tys rows pub:lh_symbol->A list->A y.
    let env = lh_record_out e a in
    lh_backs e a r /\ FST a = lh_inductives m fs ks hits wide vs packs /\
    MEM (lh_peers n l peers tys rows) packs /\ lh_agrees (lh_vocab env) pub y
    ==> lh_includes e env /\ MEM (lh_block m fs (lh_nonrec fs vs)) env /\
        lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_skeleton m fs vs)))) pub y /\
        lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) pub y /\
        (!c. MEM c (lh_names fs) ==>
          pub (lh_global c (list_of_seq r m)) = y (lh_global c (list_of_seq r m))) /\
        (!i. i < LENGTH vs ==>
          y (lh_global (EL i peers) (list_of_seq r n)) [] =
          pub (lh_global (EL i peers) (list_of_seq r n)) [])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p -> STRIP_ASSUME_TAC
    (MATCH_MP LH_INSTALL_SPLIT (MATCH_MP LH_BACKED_INSTALL (CONJ th p))))) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[ASSUME `FST (SND (a:lh_tx#lh_item list#(lh_item list)list)) = lh_block_items m fs vs packs`] o
    MATCH_MP LH_BACKS_INCLUDES) THEN
  SUBGOAL_THEN `lh_includes (APPEND e (lh_permit r (lh_skeleton m fs vs))) (lh_record_out e a)`
     ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_INCLUDES; LH_PERMIT; LH_BLOCK_ITEMS; MEM_APPEND; LH_GRANT_ITEM]) THEN
    REWRITE_TAC[LH_INCLUDES; LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `lh_includes (APPEND e (lh_permit r (lh_headers m fs))) (lh_record_out e a)`
    ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> aconv (concl th)
      `lh_includes (APPEND e (lh_permit r (lh_skeleton m fs vs))) (lh_record_out e a)`)) THEN
    REWRITE_TAC[LH_INCLUDES; LH_PERMIT; LH_SKELETON; MEM_APPEND; LH_GRANT_ITEM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c ns. MEM (lh_checked c ns) (lh_contribution a) ==>
       (pub:lh_symbol->A list->A) (lh_global c ns) = y (lh_global c ns)` (LABEL_TAC "agree") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [LH_AGREES]) THEN
    REWRITE_TAC[LH_VOCAB; IN_ELIM_THM; LH_OUT_CONTRIBUTION; MEM_APPEND] THEN DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`c:num`;`ns:num list`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LH_INCLUDES; LH_RECORD_OUT; MEM_APPEND] THEN MESON_TAC[];
    ASM_REWRITE_TAC[LH_RECORD_OUT; MEM_APPEND; LH_BLOCK_ITEMS; LH_SKELETON_ITEMS];
    ASM_MESON_TAC[LH_AGREES; LH_VOCAB_INCLUDES; SUBSET];
    ASM_MESON_TAC[LH_AGREES; LH_VOCAB_INCLUDES; SUBSET];
    REPEAT STRIP_TAC THEN REMOVE_THEN "agree" MATCH_MP_TAC THEN
    MATCH_MP_TAC LH_BACKS_ISSUE THEN EXISTS_TAC `e:lh_item list` THEN
    REWRITE_TAC[ASSUME `FST (SND (a:lh_tx#lh_item list#(lh_item list)list)) = lh_block_items m fs vs packs`; LH_BLOCK_ITEMS;
      MEM_APPEND; LH_SKELETON_ITEMS] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_NAMES; MEM_APPEND; MEM_MAP; LH_MEM_FLAT]) THEN ASM_MESON_TAC[];
    MP_TAC(SPECL [`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;`r:num->num`;
      `m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
      `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`n:num`;`l:lh_level`;
      `peers:num list`;`tys:(lh_entry list#lh_term)list`;`rows:(num#num#num#lh_shape list#lh_term)list`]
      LH_BACKED_PEER_KEYS) THEN ASM_MESON_TAC[]]);;
