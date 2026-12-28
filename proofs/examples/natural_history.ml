(* The identifiers 0,1,2,3 stand for Nat, zero, successor and recursion.
   The peer has one universe parameter, checked at both 0 and 1. *)
let LH_ZA_NPACK = new_definition
 `lh_za_npack =
    let vs = [lh_nat_view 0 1 2] and v = lh_param 0 in
    lh_peers 1 v [3] [(lh_peer_tel [] vs v 0,lh_peer_result vs 0)]
      [(0,1,0,[],lh_row_body [v] vs [3] 0);
       (0,2,1,[lh_child 0 [] []],lh_row_body [v] vs [3] 1)]`;;

let LH_ZA_NBASE = new_definition
 `lh_za_nbase =
    let fs = [lh_nat_family 0 1 2] in
    APPEND (lh_headers 0 fs) (APPEND (lh_con_sigs 0 fs)
       [lh_block 0 fs (lh_nonrec fs [lh_nat_view 0 1 2])])`;;

let LH_ZA_NTX = new_definition
 `lh_za_ntx = lh_inductives 0 [lh_nat_family 0 1 2] [] [] [lh_nat_family 0 1 2]
    [lh_nat_view 0 1 2] [lh_za_npack]`;;

let LH_ZA_NOUT = new_definition
 `lh_za_nout = APPEND lh_za_nbase (lh_publish [lh_nat_view 0 1 2] lh_za_npack)`;;

let LH_ZA_NODES = new_definition
 `lh_za_nodes = [(lh_za_ntx,lh_za_nout,[(\i:num. 0);(\i:num. 1)]);
   (lh_designation lh_nat_roles [0;1;2],MAP2 lh_roleof lh_nat_roles [0;1;2],[(\i:num. 0)])]`;;

let LH_ZA_NENV = new_definition
 `lh_za_nenv = lh_wr_run [] lh_za_nodes`;;

let LH_ZA_NFAM = prove
 (`!r. lh_check_families [] 0 r 4 [lh_nat_family 0 1 2] [] (lh_succ lh_zero)`,
  GEN_TAC THEN REWRITE_TAC ([LH_CHECK_FAMILIES; LH_NAMES; LH_BINDERS;
    LH_HEADER_OK; LH_CTOR_OK; LH_FIELD_SIZE; UNWIND_THM1; UNWIND_THM2; EXISTS_REFL]
    @ lh_za_rules) THEN REPEAT CONJ_TAC THEN
  TRY (MAP_EVERY EXISTS_TAC [`lh_const_tm 0 []`; `lh_succ lh_zero`] THEN
       REWRITE_TAC lh_za_rules) THEN lh_za_finish);;

let LH_ZA_NEXPAND = prove
 (`!r. lh_expansion [] 0 r 4 [lh_nat_family 0 1 2] [] (lh_succ lh_zero)
             [] [] [lh_nat_family 0 1 2] [lh_nat_view 0 1 2]`,
  GEN_TAC THEN REWRITE_TAC[LH_EXPANSION] THEN
  MAP_EVERY EXISTS_TAC [`\k:lh_instance. (I:num->num)`; `[lh_nat_view 0 1 2]`;
    `[]:(lh_view list)list`; `[lh_nat_family 0 1 2]`; `[]:(lh_family list)list`] THEN
  let rules = [LH_DISCOVERY; LH_FIRSTS; LH_SCAN; LH_WALK; LH_PAIR_WALK; LH_VISIT;
    LH_OLDER; LH_ORIGINAL_VIEW; LH_EXPAND_FAM; LH_EXPAND_CTOR; LT] @ lh_za_rules in
  REWRITE_TAC rules THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `[[];[lh_child 0 [] []]]` THEN REFL_TAC;
    EXISTS_TAC `lh_ctors (lh_nat_family 0 1 2)` THEN REWRITE_TAC rules THEN
    CONJ_TAC THENL [EXISTS_TAC `[]:lh_entry list`;
      EXISTS_TAC `[lh_assume (lh_const_tm 0 [])]`] THEN REWRITE_TAC rules]);;

let LH_ZA_NPOS = prove
 (`!r. lh_positive [] (lh_permit r (lh_headers 0 [lh_nat_family 0 1 2]))
    0 r 4 [lh_nat_family 0 1 2] [] (lh_succ lh_zero) [lh_nat_view 0 1 2]`,
  GEN_TAC THEN REWRITE_TAC ([LH_POSITIVE; LT] @ lh_za_rules) THEN
  GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC lh_za_rules THEN
  let finish = REWRITE_TAC[LH_POS_FIELDS] THEN EXISTS_TAC `lh_const_tm 0 []` THEN
    REWRITE_TAC ([LH_ENDPOINT; LH_COMPACT_ARGS] @ lh_za_rules) THEN lh_za_finish in
  CONJ_TAC THENL [finish; ALL_TAC] THEN
  GEN_REWRITE_TAC I [LH_POS_FIELDS] THEN MAP_EVERY EXISTS_TAC
    [`lh_const_tm 0 []`; `lh_child 0 [] []`; `[]:lh_shape list`; `[]:lh_entry list`] THEN
  REWRITE_TAC[distinctness "lh_shape"; LH_EXPOSE] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`lh_succ lh_zero`; `lh_const_tm 0 []`] THEN
    REWRITE_TAC ([LH_PATH_ZERO] @ lh_za_rules) THEN CONJ_TAC THENL
     [lh_za_goals; MAP_EVERY EXISTS_TAC [`0`; `[]:lh_term list`] THEN
      REWRITE_TAC ([LH_ENDPOINT; LH_COMPACT_ARGS] @ lh_za_rules) THEN lh_za_finish];
    finish]);;

let LH_ZA_NPACK_OK = prove
 (`!r. r = (\i:num. 0) \/ r = (\i:num. 1) ==>
    lh_submitted_pack
      (APPEND lh_za_nbase (lh_grants r (APPEND (lh_headers 0 [lh_nat_family 0 1 2])
                                              (lh_con_sigs 0 [lh_nat_family 0 1 2]))))
      (lh_permit r (lh_headers 0 [lh_nat_family 0 1 2])) 0 r 4 [] (lh_succ lh_zero)
      [lh_nat_family 0 1 2] [lh_nat_view 0 1 2] lh_za_npack`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LH_ZA_NPACK; LET_DEF; LET_END_DEF; LH_WR_PACK; LH_WR_ELIM;
    LH_LEVAL; LT_0; REWRITE_CONV lh_za_rules `lh_enum [lh_nat_view 0 1 2]`;
    REWRITE_CONV lh_za_rules `lh_enum(lh_rows [lh_nat_view 0 1 2])`; ALL2] THEN
  REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_WR_SELF_SIG)) THEN
  REWRITE_TAC ([LH_ZA_NBASE; LH_STORED_SIG; LH_WR_ROW; LH_WR_DOMAINS;
      APPEND_EQ_NIL; PAIR_EQ] @ lh_za_rules) THEN REPEAT CONJ_TAC THEN
  TRY (REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC ([MESON[APPEND_EQ_NIL; NOT_CONS_NIL] `~([] = APPEND xs (CONS (x:A) ys))`] @ lh_za_rules) THEN NO_TAC) THEN
  TRY (W(fun (_,w) -> EXISTS_TAC (lhs(lhand(body(rand w))))) THEN REWRITE_TAC[]) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC lh_za_rules THEN lh_za_goals);;

let LH_ZA_NSTEP = prove
 (`lh_wr_step lh_catalog 4 [] (HD lh_za_nodes)`,
  REWRITE_TAC[LH_ZA_NODES; HD; LH_WR_STEP; LH_ZA_NTX; LH_WR_TRANSACTION; LH_WR_INSTALL;
    LET_DEF; LET_END_DEF; SND; FST; ALL; NOT_CONS_NIL; APPEND; LH_CONCAT_MAP; ITLIST;
    APPEND_NIL; GSYM (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ZA_NBASE); LH_ZA_NOUT;
    REWRITE_CONV lh_za_rules `lh_pars (lh_nat_family 0 1 2)`;
    REWRITE_CONV [LH_NAT_FAMILY; LH_HEIGHT] `lh_height (lh_nat_family 0 1 2)`;
    LH_ZA_NFAM; LH_ZA_NEXPAND; LH_ZA_NPOS] THEN
  SIMP_TAC[LH_ZA_NPACK_OK] THEN
  REWRITE_TAC ([LH_ZA_NBASE; LH_ZA_NPACK] @ lh_za_rules) THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC lh_za_rules);;

let LH_ZA_NLIST = prove
 (`lh_wr_items (HD lh_za_nodes) =
    [lh_sig 0 0 (lh_sort_tm (lh_succ lh_zero)); lh_sig 1 0 (lh_const_tm 0 []);
     lh_sig 2 0 (lh_pi_tm (lh_const_tm 0 []) (lh_const_tm 0 []));
     lh_block 0 [lh_nat_family 0 1 2] [];
     lh_sig 3 1 (lh_peer_type [] [lh_nat_view 0 1 2] (lh_param 0) 0);
     lh_group 1 (lh_param 0) [lh_nat_view 0 1 2] [3]
       [lh_row_body [lh_param 0] [lh_nat_view 0 1 2] [3] 0;
        lh_row_body [lh_param 0] [lh_nat_view 0 1 2] [3] 1];
     lh_checked 0 []; lh_checked 1 []; lh_checked 2 []; lh_checked 3 [0];
     lh_checked 0 []; lh_checked 1 []; lh_checked 2 []; lh_checked 3 [1]]`,
  REWRITE_TAC ([LH_WR_ITEMS; LH_ZA_NODES; LH_ZA_NBASE; LH_ZA_NOUT; LH_ZA_NPACK]
    @ lh_za_rules));;

let LH_ZA_NHISTORY = prove
 (`lh_wr_history lh_catalog 4 [] lh_za_nodes /\
    lh_za_nenv = APPEND (lh_wr_items (HD lh_za_nodes))
                        (MAP2 lh_roleof lh_nat_roles [0;1;2])`,
  let step = REWRITE_RULE[LH_ZA_NODES; HD] LH_ZA_NSTEP
  and items = REWRITE_RULE[LH_ZA_NODES; HD] LH_ZA_NLIST in
  REWRITE_TAC[LH_ZA_NLIST] THEN REWRITE_TAC[LH_ZA_NENV; LH_ZA_NODES; LH_WR_HISTORY; LH_WR_RUN; step; items; HD;
              APPEND; LH_WR_STEP; NOT_CONS_NIL; LH_WR_ITEMS; ALL; FST; SND;
              LH_WR_TRANSACTION; LH_CONCAT_MAP; ITLIST; LH_GRANTS; LH_GRANT;
              LH_NAT_ROLES; MAP2; APPEND_NIL] THEN
  REWRITE_TAC[LH_DESIGNATE] THEN
  MAP_EVERY EXISTS_TAC [`0`;`[lh_nat_family 0 1 2]`;`[]:num list`] THEN
  REWRITE_TAC[MAP2; MEM; distinctness "lh_item"; APPEND] THEN
  REWRITE_TAC[LH_BASE_DATA; LH_NAT_ROLES] THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`0`;`1`;`2`] THEN REWRITE_TAC[LH_NAT_FAMILY]);;
