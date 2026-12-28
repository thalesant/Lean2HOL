(* Give the checker the generated signature and RHS as the stored
   presentation. Its formation, alignment and comparison are still checked. *)
let LH_TWO_PACK = new_definition
 `lh_two_pack = lh_peers 0 (lh_succ lh_zero) [2]
    [(lh_peer_tel [] lh_two_views (lh_succ lh_zero) 0,lh_peer_result lh_two_views 0)]
    [(0,1,0,[lh_plain;lh_plain],lh_row_body [] lh_two_views [2] 0)]`;;

let LH_TWO_PUBLIC = new_definition
 `lh_two_public = APPEND (lh_headers 0 [lh_two_family])
    (APPEND (lh_con_sigs 0 [lh_two_family])
      [lh_block 0 [lh_two_family] (lh_nonrec [lh_two_family] lh_two_views)])`;;

let LH_TWO_OUT = new_definition
 `lh_two_out = APPEND lh_two_public (lh_publish lh_two_views lh_two_pack)`;;

let LH_TWO_TX = new_definition
 `lh_two_tx = lh_inductives 0 [lh_two_family] [] [] [lh_two_family]
                          lh_two_views [lh_two_pack]`;;

let LH_ALIGN_IDENTICAL = prove
 (`!r cap p g a xs.
     lh_align r cap p g (CONS (lh_assume a) xs) (CONS (lh_assume a) xs) <=>
     lh_form r cap p g a /\ lh_align r cap p (lh_ext g a) xs xs`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [LH_ALIGN] THEN
  REWRITE_TAC[LH_ENTRY_INJ; CONS_11; LH_FORM] THEN MESON_TAC[]);;

let lh_two_generated =
 [LH_TWO_PUBLIC; LH_TWO_PACK; LH_CON_SIGS; LH_CON_TYPE; LH_CON_TAIL;
  LH_NONREC; LH_OWNER; LH_LEVELS; LH_FIXED_ARGS; LH_ENUM; LH_ROWS;
  LH_WIDTH; LH_AT_POS; LH_ROW_CTOR; LH_ROW_SHAPES; LH_CHILDREN;
  LH_INSERT_PREFIX; LH_SELECT_METHOD; LH_ROW_BODY; LH_MAJOR_TEL;
  LH_MOTIVE; LH_METHOD_RESULT; LH_METHOD; LH_SHARED; LH_PEER_TEL;
  LH_PEER_RESULT; LH_PEER_TYPE; LH_GENERATED_SIGS; LH_TREN; LH_TSUB;
  o_THM; FILTER; LT_SUC; LT_0; CONJUNCT1 LT] @ lh_two_rules;;

let LH_TWO_PACK_OK = prove
 (`!r. lh_pack_ok
     (APPEND lh_two_public (lh_grants r (APPEND (lh_headers 0 [lh_two_family])
                                                 (lh_con_sigs 0 [lh_two_family]))))
     (lh_permit r (lh_headers 0 [lh_two_family])) 0 r 3 [] (lh_succ lh_zero)
     [lh_two_family] lh_two_views lh_two_pack`,
  GEN_TAC THEN REWRITE_TAC ([LH_PACK_OK; LH_ELIM; LH_LARGE_ELIM;
    LH_FRESH; PAIRWISE; MEM; distinctness "lh_item"; injectivity "lh_item";
    LH_STORED_SIG; LH_ROW_CHECK; LH_ALIGN_IDENTICAL; CONJUNCT1 LH_ALIGN]
    @ lh_two_generated) THEN
  lh_example_side THEN REPEAT CONJ_TAC THEN
  TRY (REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
       REWRITE_TAC[SUC_INJ;NOT_SUC]) THEN
  TRY (EXISTS_TAC (rand(concl(lh_example_reduce `lh_apply
          (lh_apply (lh_var 2) (lh_var 1)) (lh_var 0)`))) THEN
       REWRITE_TAC ([LH_ROW_MATCH; PAIR_EQ] @ lh_two_generated) THEN
       CONJ_TAC THENL [EXISTS_TAC `[]:lh_term list` THEN
         REWRITE_TAC lh_two_generated; ALL_TAC]) THEN
  lh_example_goals);;

let LH_TWO_INSTALL = prove
 (`!r. lh_install [] 0 r 3 [lh_two_family] [] [] [lh_two_family]
                  lh_two_views [lh_two_pack] lh_two_out`,
  GEN_TAC THEN REWRITE_TAC[LH_INSTALL; LET_DEF; LET_END_DEF; HD;
    APPEND; LH_CONCAT_MAP; ITLIST; NOT_CONS_NIL; APPEND_NIL; ALL;
    GSYM LH_TWO_PUBLIC; LH_TWO_PACK_OK; LH_TWO_OUT] THEN
  REWRITE_TAC[REWRITE_CONV [LH_TWO_FAMILY;LH_PARS] `lh_pars lh_two_family`;
    REWRITE_CONV [LH_TWO_FAMILY;LH_HEIGHT] `lh_height lh_two_family`;
    LH_TWO_FAMILIES; LH_TWO_POSITIVE; LH_TWO_EXPANSION; LH_TWO_PACK_OK] THEN
  REWRITE_TAC ([LH_PEER_NAMES; LH_FRESH; PAIRWISE; MEM;
    distinctness "lh_item"; injectivity "lh_item"] @ lh_two_generated) THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SUC_INJ;NOT_SUC]);;

let LH_TWO_ADMITTED = prove
 (`!r. lh_admitted lh_catalog r 3 [(lh_two_tx,[])] (lh_permit r lh_two_out)`,
  GEN_TAC THEN REWRITE_TAC[LH_ADMITTED; LH_HISTORY; LH_EXTEND; FST; SND] THEN
  EXISTS_TAC `lh_permit r lh_two_out` THEN REWRITE_TAC[] THEN
  EXISTS_TAC `lh_two_out` THEN
  REWRITE_TAC[LH_TWO_TX; LH_TRANSACTION; LH_TWO_INSTALL; ALL; APPEND;
              LH_CONCAT_MAP; ITLIST; APPEND_NIL; LH_PERMIT]);;

let LH_TWO_ISSUED = prove
 (`!r. let e = lh_permit r lh_two_out in
    MEM (lh_group 0 (lh_succ lh_zero) lh_two_views [2]
           [lh_row_body [] lh_two_views [2] 0]) e /\
    MEM (lh_sig 2 0 (lh_peer_type [] lh_two_views (lh_succ lh_zero) 0)) e /\
    MEM (lh_checked 2 []) e`,
  REWRITE_TAC ([LH_TWO_OUT; LH_PUBLISH; LH_STORED_SIGS; MEM] @ lh_two_generated));;
