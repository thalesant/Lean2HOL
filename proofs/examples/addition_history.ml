let LH_ZA_ADD_TX = new_definition
 `lh_za_add_tx = lh_builtin lh_r_add 7 0 lh_za_add_ty
                    (lh_open_def (lh_add_term lh_za_ienv 3))`;;

let LH_ZA_ADD_ITEMS = new_definition
 `lh_za_add_items = [lh_sig 7 0 lh_za_add_ty; lh_roleof lh_r_add 7;
                    lh_delta 7 0 (lh_add_term lh_za_ienv 3)]`;;

let LH_ZA_HISTORY = new_definition
 `lh_za_history = APPEND lh_za_nodes (APPEND lh_za_inodes
                   [(lh_za_add_tx,lh_za_add_items,[(\i:num. 0)])])`;;

let LH_ZA_ENV = new_definition
 `lh_za_env = lh_wr_run [] lh_za_history`;;

let lh_za_env_rules =
  [CONJUNCT2 LH_ZA_IHISTORY; LH_ZA_ILIST; LH_ID_OF; MEM; LH_PRESENT; ALL;
   LH_OPS; LH_COMPARE; distinctness "lh_role"; distinctness "lh_item";
   injectivity "lh_item"; NOT_SUC; SUC_INJ; SELECT_REFL; EXISTS_REFL] @ lh_za_nr;;

let LH_ZA_ROLES = prove
 (`lh_present lh_za_ienv lh_nat_roles /\
    lh_id_of lh_za_ienv lh_r_nat = 0 /\ lh_id_of lh_za_ienv lh_r_z = 1 /\
    lh_id_of lh_za_ienv lh_r_s = 2 /\ (!i. ~MEM (lh_roleof lh_r_add i) lh_za_ienv)`,
  REWRITE_TAC lh_za_env_rules THEN REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC SELECT_UNIQUE THEN MESON_TAC[]; MESON_TAC[]]);;

let LH_ZA_CATALOG = prove
 (`lh_catalog lh_za_ienv lh_r_add 7 (lh_add_term lh_za_ienv 3)`,
  REWRITE_TAC[LH_CATALOG; LH_OPS; MEM; LH_ZA_ROLES; LH_COMPARE; distinctness "lh_role";
    LH_BODY_DEPS; LH_PRESENT; ALL] THEN
  DISJ1_TAC THEN EXISTS_TAC `3` THEN REWRITE_TAC[LH_BODY_TM; LH_NAT_PEER] THEN
  REWRITE_TAC lh_za_env_rules THEN MAP_EVERY EXISTS_TAC
    [`lh_nat_view 0 (SUC 0) (SUC (SUC 0))`;
     `[lh_row_body [lh_param 0] [lh_nat_view 0 (SUC 0) (SUC (SUC 0))] [SUC (SUC (SUC 0))] 0;
       lh_row_body [lh_param 0] [lh_nat_view 0 (SUC 0) (SUC (SUC 0))] [SUC (SUC (SUC 0))] (SUC 0)]`] THEN
  REWRITE_TAC lh_za_ir);;

let lh_za_typed env arithmetic =
  let find = lh_za_compiler in
  fun (_,w as gl) ->
    let p = rator w in
    let g,x,t = match snd(strip_comb(rand w)) with
      | [g;x;y;t] when x = y -> g,x,t
      | _ -> failwith "Typing expected" in
    ACCEPT_TAC (find p env arithmetic g x t) gl;;

let LH_ZA_ADD_CHECK = prove
 (`lh_ordinary_ok lh_za_ienv (\i:num. 0) 4 7 0 lh_za_add_ty
      (lh_open_def (lh_add_term lh_za_ienv 3))`,
  let env = REWRITE_CONV lh_za_env_rules `lh_za_ienv` in
  let check = lh_za_typed env (fun _ _ _ _ -> raise Not_found) in
  REWRITE_TAC[LH_ORDINARY_OK; LH_BODY_OK; LH_HAS] THEN
  CONJ_TAC THENL
   [REWRITE_TAC ([LH_FRESH; PAIRWISE] @ lh_za_env_rules) THEN
    REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NOT_SUC; SUC_INJ];
    ALL_TAC] THEN
  REWRITE_TAC ([LH_ZA_ADD_TY; LH_ARR_TM; LH_ADD_TERM; LH_ITER_TM; LH_SYM; LH_ZA_ROLES]
               @ lh_za_steps) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LH_FORM; LH_TYPE_EQ] THEN EXISTS_TAC `lh_succ lh_zero` THEN
    REWRITE_TAC ([LH_LEVAL; LE_SUC; LE_0] @ lh_za_steps) THEN check;
    check]);;

let LH_ZA_ADD_STEP = prove
 (`lh_wr_step lh_catalog 4 lh_za_ienv (lh_za_add_tx,lh_za_add_items,[(\i:num. 0)])`,
  REWRITE_TAC[LH_WR_STEP; FST; SND; NOT_CONS_NIL; ALL; LH_ZA_ADD_TX; LH_ZA_ADD_ITEMS;
    LH_WR_TRANSACTION; LH_ZA_ADD_CHECK; LH_ZA_ROLES; LH_PUBLIC_BODY] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LH_PRIM_SCHEME] THEN DISJ2_TAC THEN
    REWRITE_TAC[LH_OPS; MEM; LH_COMPARE; distinctness "lh_role"; LH_SYM;
      LH_ZA_ADD_TY; LH_ZA_ROLES];
    DISJ2_TAC THEN EXISTS_TAC `lh_add_term lh_za_ienv 3` THEN
    REWRITE_TAC[LH_ZA_CATALOG; LH_OPS; MEM]]);;

let LH_ZA_JOIN = prove
 (`!l e m cap catalog.
    (lh_wr_history catalog cap e (APPEND l m) <=>
      lh_wr_history catalog cap e l /\ lh_wr_history catalog cap (lh_wr_run e l) m) /\
    lh_wr_run e (APPEND l m) = lh_wr_run (lh_wr_run e l) m`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_WR_HISTORY; LH_WR_RUN; APPEND; CONJ_ASSOC]);;

let LH_ZA_ADMITTED = prove
 (`lh_wr_history lh_catalog 4 [] lh_za_history /\
   lh_za_env = APPEND lh_za_ienv (APPEND lh_za_add_items [lh_checked 7 []])`,
  REWRITE_TAC[LH_ZA_ENV; LH_ZA_HISTORY; LH_ZA_JOIN; CONJUNCT1 LH_ZA_NHISTORY;
     GSYM LH_ZA_NENV; CONJUNCT1 LH_ZA_IHISTORY; GSYM LH_ZA_IENV;
     LH_WR_HISTORY; LH_ZA_ADD_STEP; LH_WR_RUN; LH_WR_ITEMS; FST; SND] THEN
  REWRITE_TAC[LH_ZA_ADD_ITEMS; LH_CONCAT_MAP; ITLIST; LH_GRANTS; LH_GRANT;
    LH_FORMALS; MAP; list_of_seq; APPEND]);;

let lh_za_final = [CONJUNCT2 LH_ZA_ADMITTED; LH_ZA_ADD_ITEMS] @ lh_za_env_rules;;

let LH_ZA_NAMES = prove
 (`lh_present lh_za_env (CONS lh_r_add lh_nat_roles) /\
   lh_id_of lh_za_env lh_r_nat = 0 /\ lh_id_of lh_za_env lh_r_z = 1 /\
   lh_id_of lh_za_env lh_r_s = 2 /\ lh_id_of lh_za_env lh_r_identity = 4 /\
   lh_id_of lh_za_env lh_r_refl = 5 /\ lh_id_of lh_za_env lh_r_add = 7`,
  REWRITE_TAC lh_za_final THEN REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC SELECT_UNIQUE THEN MESON_TAC[]; MESON_TAC[]]);;

let LH_ZA_NO_POST = prove
 (`!k:num->A->bool raw. lh_wr_tests k raw lh_za_history`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM(MATCH_MP LH_WR_POSTULATES (CONJUNCT1 LH_ZA_ADMITTED))] THEN
  REWRITE_TAC[LH_ZA_HISTORY; LH_ZA_NODES; LH_ZA_INODES; MAP; APPEND; LH_AX;
    LH_WR_POST; LH_RAW_TEST; FST; LH_ZA_NTX; LH_ZA_ITX; LH_ZA_ADD_TX;
    distinctness "lh_tx"]);;
