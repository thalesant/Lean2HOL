(* Identity at the universe of Nat, with a small eliminator.
   The indices of the constructor result contain the left endpoint. *)
let LH_ZA_IPS = new_definition
 `lh_za_ips = [lh_assume (lh_sort_tm (lh_param 0)); lh_assume (lh_var 0)]`;;

let LH_ZA_IV = new_definition
 `lh_za_iv = lh_component (lh_identity_family 4 5) [lh_param 0]
      [lh_var 1;lh_var 0] (lh_identity_family 4 5) [[]]`;;

let LH_ZA_IPACK = new_definition
 `lh_za_ipack = lh_peers 1 lh_zero [6]
    [(lh_peer_tel lh_za_ips [lh_za_iv] lh_zero 0,lh_peer_result [lh_za_iv] 0)]
    [(0,5,0,[],lh_row_body [lh_param 0] [lh_za_iv] [6] 0)]`;;

let LH_ZA_IBASE = new_definition
 `lh_za_ibase = APPEND (lh_headers 1 [lh_identity_family 4 5])
    (APPEND (lh_con_sigs 1 [lh_identity_family 4 5])
      [lh_block 1 [lh_identity_family 4 5] (lh_nonrec [lh_identity_family 4 5] [lh_za_iv])])`;;

let LH_ZA_ITX = new_definition
 `lh_za_itx = lh_inductives 1 [lh_identity_family 4 5] [] []
      [lh_identity_family 4 5] [lh_za_iv] [lh_za_ipack]`;;

let LH_ZA_IOUT = new_definition
 `lh_za_iout = APPEND lh_za_ibase (lh_publish [lh_za_iv] lh_za_ipack)`;;

let LH_ZA_INODES = new_definition
 `lh_za_inodes = [(lh_za_itx,lh_za_iout,[(\i:num. 1)]);
   (lh_designation [lh_r_identity;lh_r_refl] [4;5],
    MAP2 lh_roleof [lh_r_identity;lh_r_refl] [4;5],[(\i:num. 0)])]`;;

let LH_ZA_IENV = new_definition
 `lh_za_ienv = lh_wr_run lh_za_nenv lh_za_inodes`;;

let lh_za_nr = [CONJUNCT2 LH_ZA_NHISTORY; LH_ZA_NLIST; LH_NAT_ROLES; MAP2; APPEND] @ lh_za_steps;;

let lh_za_ir = [LH_ZA_IPS; LH_ZA_IV; FORALL_UNWIND_THM1; FORALL_UNWIND_THM2]
  @ lh_za_rules;;

let LH_ZA_IFAM = prove
 (`lh_check_families lh_za_nenv 1 (\i:num. 1) 4 [lh_identity_family 4 5] lh_za_ips lh_zero`,
  REWRITE_TAC ([LH_CHECK_FAMILIES; LH_NAMES; LH_BINDERS; LH_HEADER_OK; LH_CTOR_OK;
    LH_FIELD_SIZE; UNWIND_THM1; UNWIND_THM2; EXISTS_REFL] @ lh_za_ir) THEN
  REWRITE_TAC ([MEM; distinctness "lh_item"; injectivity "lh_item"; NOT_SUC; SUC_INJ] @ lh_za_nr) THEN
  REPEAT CONJ_TAC THEN
  TRY (REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
       REWRITE_TAC[NOT_SUC; SUC_INJ] THEN NO_TAC) THEN
  TRY (MATCH_ACCEPT_TAC (MESON[] `!x:A. ?a. x = a`)) THEN lh_za_finish);;

let LH_ZA_IEXPAND = prove
 (`lh_expansion lh_za_nenv 1 (\i:num. 1) 4 [lh_identity_family 4 5] lh_za_ips lh_zero
             [] [] [lh_identity_family 4 5] [lh_za_iv]`,
  REWRITE_TAC[LH_EXPANSION] THEN
  MAP_EVERY EXISTS_TAC [`\k:lh_instance. (I:num->num)`; `[lh_za_iv]`;
    `[]:(lh_view list)list`; `[lh_identity_family 4 5]`; `[]:(lh_family list)list`] THEN
  let rules = [LH_DISCOVERY; LH_FIRSTS; LH_SCAN; LH_WALK; LH_PAIR_WALK;
    LH_ORIGINAL_VIEW; LH_EXPAND_FAM; LH_EXPAND_CTOR; LT] @ lh_za_ir in
  REWRITE_TAC rules THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `[[]:lh_shape list]` THEN REFL_TAC;
    EXISTS_TAC `lh_ctors (lh_identity_family 4 5)` THEN REWRITE_TAC rules THEN
    EXISTS_TAC `[]:lh_entry list` THEN REWRITE_TAC rules]);;

let LH_ZA_IPOS = prove
 (`lh_positive lh_za_nenv
    (APPEND lh_za_nenv (lh_permit (\i:num. 1) (lh_headers 1 [lh_identity_family 4 5])))
    1 (\i:num. 1) 4 [lh_identity_family 4 5] lh_za_ips lh_zero [lh_za_iv]`,
  REWRITE_TAC ([LH_POSITIVE; LT; LH_POS_FIELDS] @ lh_za_ir) THEN
  EXISTS_TAC `lh_call 4 [lh_param 0] [lh_var 1;lh_var 0;lh_var 0]` THEN
  REWRITE_TAC ([LH_ENDPOINT] @ lh_za_ir) THEN
  CONJ_TAC THENL [REWRITE_TAC lh_za_nr THEN lh_za_prefix; ALL_TAC] THEN
  GEN_REWRITE_TAC I [LH_COMPACT_ARGS] THEN
  MAP_EVERY EXISTS_TAC [`lh_var 1`;`lh_var 0`;`lh_var 0`;`[]:lh_term list`] THEN
  REWRITE_TAC ([LH_COMPACT_ARGS] @ lh_za_ir) THEN
  REWRITE_TAC lh_za_nr THEN lh_za_finish);;

let LH_ZA_IPACK_OK = prove
 (`lh_submitted_pack
      (APPEND (APPEND lh_za_nenv lh_za_ibase)
        (lh_grants (\i:num. 1) (APPEND (lh_headers 1 [lh_identity_family 4 5])
                                       (lh_con_sigs 1 [lh_identity_family 4 5]))))
      (APPEND lh_za_nenv (lh_permit (\i:num. 1) (lh_headers 1 [lh_identity_family 4 5])))
      1 (\i:num. 1) 4 lh_za_ips lh_zero [lh_identity_family 4 5] [lh_za_iv] lh_za_ipack`,
  REWRITE_TAC[LH_ZA_IPACK; LH_WR_PACK; LH_WR_ELIM; LH_LEQUIV; LH_LEVAL; LT_0;
    REWRITE_CONV lh_za_ir `lh_enum [lh_za_iv]`;
    REWRITE_CONV lh_za_ir `lh_enum(lh_rows [lh_za_iv])`; ALL2] THEN
  REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_WR_SELF_SIG)) THEN
  REWRITE_TAC ([LH_ZA_IBASE; LH_STORED_SIG; LH_WR_ROW; PAIR_EQ] @ lh_za_ir) THEN
  REWRITE_TAC ([MEM; distinctness "lh_item"; injectivity "lh_item"; NOT_SUC;
    SUC_INJ; FORALL_UNWIND_THM1; FORALL_UNWIND_THM2] @ lh_za_nr) THEN
  REPEAT CONJ_TAC THEN
  TRY (REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NOT_SUC; SUC_INJ] THEN NO_TAC) THEN
  TRY (W(fun (_,w) -> EXISTS_TAC (lhs(lhand(body(rand w))))) THEN REWRITE_TAC[]) THEN
  lh_za_goals);;

let LH_ZA_ISTEP = prove
 (`lh_wr_step lh_catalog 4 lh_za_nenv (HD lh_za_inodes)`,
  REWRITE_TAC[LH_ZA_INODES; HD; LH_WR_STEP; LH_ZA_ITX; LH_WR_TRANSACTION; LH_WR_INSTALL;
    LET_DEF; LET_END_DEF; SND; FST; ALL; NOT_CONS_NIL; LH_CONCAT_MAP; ITLIST;
    APPEND_NIL; GSYM LH_ZA_IBASE; LH_ZA_IOUT;
    prove(`lh_pars (lh_identity_family 4 5) = lh_za_ips`,REWRITE_TAC lh_za_ir);
    prove(`lh_height (lh_identity_family 4 5) = lh_zero`,REWRITE_TAC lh_za_ir);
    LH_ZA_IFAM; LH_ZA_IEXPAND; LH_ZA_IPOS; LH_ZA_IPACK_OK] THEN
  REWRITE_TAC[APPEND; GSYM APPEND_ASSOC] THEN
  REWRITE_TAC ([LH_ZA_IBASE; LH_ZA_IPACK] @ lh_za_ir) THEN
  REWRITE_TAC ([MEM; distinctness "lh_item"; injectivity "lh_item"; SUC_INJ; NOT_SUC]
    @ lh_za_nr) THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NOT_SUC; SUC_INJ]);;

let LH_ZA_ILIST = prove
 (`lh_wr_items (HD lh_za_inodes) =
    [lh_sig 4 1 (lh_header (lh_identity_family 4 5));
     lh_sig 5 1 (lh_con_type 1 (lh_identity_family 4 5)
                   (lh_con 5 lh_za_ips [] [lh_var 0]));
     lh_block 1 [lh_identity_family 4 5] [4];
     lh_sig 6 1 (lh_peer_type lh_za_ips [lh_za_iv] lh_zero 0);
     lh_group 1 lh_zero [lh_za_iv] [6] [lh_row_body [lh_param 0] [lh_za_iv] [6] 0];
     lh_checked 4 [1]; lh_checked 5 [1]; lh_checked 6 [1]]`,
  REWRITE_TAC ([LH_WR_ITEMS; LH_ZA_INODES; LH_ZA_IBASE; LH_ZA_IOUT; LH_ZA_IPACK]
    @ lh_za_ir));;

let LH_ZA_IHISTORY = prove
 (`lh_wr_history lh_catalog 4 lh_za_nenv lh_za_inodes /\
    lh_za_ienv = APPEND (APPEND lh_za_nenv (lh_wr_items (HD lh_za_inodes)))
                        (MAP2 lh_roleof [lh_r_identity;lh_r_refl] [4;5])`,
  let step = REWRITE_RULE[LH_ZA_INODES; HD] LH_ZA_ISTEP
  and items = REWRITE_RULE[LH_ZA_INODES; HD] LH_ZA_ILIST in
  REWRITE_TAC[LH_ZA_ILIST] THEN REWRITE_TAC[LH_ZA_IENV; LH_ZA_INODES; LH_WR_HISTORY;
    LH_WR_RUN; step; items; HD; LH_WR_STEP; NOT_CONS_NIL; LH_WR_ITEMS; ALL; FST; SND;
    LH_WR_TRANSACTION; LH_CONCAT_MAP; ITLIST; LH_GRANTS; LH_GRANT; MAP2; APPEND; APPEND_NIL] THEN
  REWRITE_TAC[LH_DESIGNATE] THEN
  MAP_EVERY EXISTS_TAC [`1`;`[lh_identity_family 4 5]`;`[4]`] THEN
  REWRITE_TAC[MAP2; MEM_APPEND; MEM; APPEND; distinctness "lh_item"] THEN CONJ_TAC THENL
   [REWRITE_TAC[LH_BASE_DATA] THEN REPLICATE_TAC 3 DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`4`;`5`;`lh_za_ips`] THEN REWRITE_TAC lh_za_ir;
    REWRITE_TAC ([MEM; distinctness "lh_item"; injectivity "lh_item"] @ lh_za_nr) THEN
    REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[distinctness "lh_role"]]);;
