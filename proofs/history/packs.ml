let LH_PACK_NAME = prove
 (`!p vs c n a. MEM (lh_sig c n a) (lh_publish vs p) ==> MEM c (lh_peer_names p)`,
  MATCH_MP_TAC LH_PACK_INDUCT THEN REWRITE_TAC[LH_PUBLISH; LH_PEER_NAMES;
    LH_STORED_SIGS; MEM_APPEND; MEM; MEM_MAP; LH_MEM_ENUM; distinctness "lh_item";
    injectivity "lh_item"] THEN MESON_TAC[MEM_EL]);;

let LH_ENUM_CHECK = prove
 (`!xs:A list ys:B list p. ALL2 p (lh_enum xs) ys ==>
    LENGTH ys = LENGTH xs /\ !i. i < LENGTH xs ==> p i (EL i ys)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_ORDERED_AT) THEN
  REWRITE_TAC[LH_ENUM; LENGTH_LIST_OF_SEQ] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ; I_THM]);;

let LH_PACK_ORDER = prove
 (`!e exp m r cap ps h wide vs n v peers tys rows.
    lh_pack_ok e exp m r cap ps h wide vs (lh_peers n v peers tys rows) ==>
    LENGTH peers = LENGTH vs /\ LENGTH tys = LENGTH vs /\ LENGTH rows = LENGTH (lh_rows vs) /\
    lh_elim exp m r cap wide h v /\
    (!i. i < LENGTH vs ==> lh_stored_sig ps vs v r cap (lh_derives e n r cap) i (EL i tys)) /\
    (!j. j < LENGTH (lh_rows vs) ==>
       lh_row_check (APPEND e (lh_permit r (lh_generated_sigs n ps vs v peers)))
         n r cap ps vs v peers j (EL j rows))`,
  REWRITE_TAC[LH_PACK_OK] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  POP_ASSUM_LIST(fun ths -> MAP_EVERY ASSUME_TAC (mapfilter (MATCH_MP LH_ENUM_CHECK) ths @ ths)) THEN
  ASM_MESON_TAC[]);;

let LH_PEER_KEY = prove
 (`!vs ys ps v r cap e n.
   ALL2 (lh_stored_sig ps vs v r cap (lh_derives e n r cap)) (lh_enum vs) ys /\
   lh_prepared e ==> !i. i < LENGTH vs ==>
     lh_reads (lh_vocab e) (lh_from_list (list_of_seq r n))
              (lh_close (FST (EL i ys)) (SND (EL i ys)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_ENUM_CHECK) THEN
  REWRITE_TAC[LH_STORED_SIG; LET_DEF; LET_END_DEF; LH_FORM; LH_TYPE_EQ] THEN
  ASM_MESON_TAC[LH_EQUATION_KEYS]);;

let LH_PACK_KEY = prove
 (`!p e exp m r cap ps h wide vs c j a.
     lh_prepared e /\ lh_pack_ok e exp m r cap ps h wide vs p /\
     MEM (lh_sig c j a) (lh_publish vs p)
     ==> lh_reads (lh_vocab e) (lh_from_list (list_of_seq r j)) a`,
  MATCH_MP_TAC LH_PACK_INDUCT THEN REWRITE_TAC[LH_PUBLISH; LH_PACK_OK; LH_STORED_SIGS;
    MEM_APPEND; MEM; MEM_MAP; LH_MEM_ENUM; distinctness "lh_item"; injectivity "lh_item"] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] LH_PEER_KEY)) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
