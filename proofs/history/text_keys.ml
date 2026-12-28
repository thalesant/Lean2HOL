let LH_ONE_SIBLING = prove
 (`!l limit f nr c i. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ MEM (lh_block 1 [f] nr) e /\
    MEM (lh_checked (lh_name f) [i]) e /\ MEM c (lh_ctors f)
    ==> MEM (lh_sig (lh_cname c) 1 (lh_con_type 1 f c)) e /\
        MEM (lh_checked (lh_cname c) [i]) e`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_BLOCK_GRANT_SIGNATURE) THEN
  MAP_EVERY EXISTS_TAC [`limit:num`;`[f:lh_family]`;`nr:num list`] THEN
  ASM_REWRITE_TAC[MEM; LENGTH; ARITH]);;

let LH_LIST_GRANTS = prove
 (`!l limit i. let e = lh_record_run [] l in
    let f = lh_list_family (lh_id_of e lh_r_list) (lh_id_of e lh_r_nil) (lh_id_of e lh_r_cons) in
    lh_program lh_catalog limit [] l /\ lh_present e [lh_r_list;lh_r_nil;lh_r_cons] /\
    MEM (lh_checked (lh_id_of e lh_r_list) [i]) e
    ==> (!c. MEM c (lh_ctors f) ==>
          MEM (lh_sig (lh_cname c) 1 (lh_con_type 1 f c)) e /\
          MEM (lh_checked (lh_cname c) [i]) e) /\
        MEM (lh_checked (lh_id_of e lh_r_nil) [i]) e /\
        MEM (lh_checked (lh_id_of e lh_r_cons) [i]) e`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (TAUT `(p ==> q) /\ p ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[LH_LIST_FAMILY;LET_DEF;LET_END_DEF;LH_CTORS;MEM] THEN
    MESON_TAC[LH_CNAME]; ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_ONE_SIBLING) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> CHOOSE_TAC(MATCH_MP
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_LIST_REGISTRATION) (CONJ p q)))) THEN
  MAP_EVERY EXISTS_TAC [`limit:num`;`nr:num list`] THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[LH_LIST_FAMILY;LET_DEF;LET_END_DEF;LH_NAME]);;

let LH_IDENTITY_GRANTS = prove
 (`!l limit i. let e = lh_record_run [] l in
    let f = lh_identity_family (lh_id_of e lh_r_identity) (lh_id_of e lh_r_refl) in
    lh_program lh_catalog limit [] l /\ lh_present e [lh_r_identity;lh_r_refl] /\
    MEM (lh_checked (lh_id_of e lh_r_identity) [i]) e
    ==> (!c. MEM c (lh_ctors f) ==>
          MEM (lh_sig (lh_cname c) 1 (lh_con_type 1 f c)) e /\
          MEM (lh_checked (lh_cname c) [i]) e) /\
        MEM (lh_checked (lh_id_of e lh_r_refl) [i]) e`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (TAUT `(p ==> q) /\ p ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[LH_IDENTITY_FAMILY;LET_DEF;LET_END_DEF;LH_CTORS;MEM] THEN
    MESON_TAC[LH_CNAME]; ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_ONE_SIBLING) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> CHOOSE_TAC(MATCH_MP
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_IDENTITY_REGISTRATION) (CONJ p q)))) THEN
  MAP_EVERY EXISTS_TAC [`limit:num`;`nr:num list`] THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[LH_IDENTITY_FAMILY;LET_DEF;LET_END_DEF;LH_NAME]);;

let LH_TEXT_KEYS = prove
 (`!l limit c. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ MEM (lh_roleof lh_r_oflist c) e
    ==> lh_present e [lh_r_list;lh_r_nil;lh_r_cons] /\
        (!op. MEM op [lh_r_list;lh_r_nil;lh_r_cons] ==>
              MEM (lh_checked (lh_id_of e op) [0]) e)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN STRIP_ASSUME_TAC
    (MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_OFLIST_GRANT) th)) THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`0`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_LIST_GRANTS)) THEN
  ASM_REWRITE_TAC[MEM] THEN ASM_MESON_TAC[]);;
