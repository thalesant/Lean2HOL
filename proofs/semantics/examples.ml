(* Context P : Prop, h : P and the closed polymorphic identity. *)
let LH_PROPS = new_definition
 `lh_props = [lh_assume (lh_sort_tm lh_zero)]`;;

let LH_PROOF_CTX = new_definition
 `lh_proof_ctx = APPEND lh_props [lh_assume (lh_var 0)]`;;

let LH_IDENTITY_TY = new_definition
 `lh_identity_ty = lh_pi_tm (lh_sort_tm lh_zero) (lh_pi_tm (lh_var 0) (lh_var 1))`;;

let LH_IDENTITY_TM = new_definition
 `lh_identity_tm = lh_lam_tm (lh_sort_tm lh_zero) (lh_lam_tm (lh_var 0) (lh_var 0))`;;

let lh_example_scope_tac =
  REWRITE_TAC[LH_SCOPED; LH_USCOPE; LH_SCOPE; LH_PARAMS; LH_LVARS; LH_COLLECT_CLAUSES;
     UNION_EMPTY; NOT_IN_EMPTY; LH_PROOF_CTX; LH_PROPS; APPEND; LENGTH;
     LH_IDENTITY_TY; LH_IDENTITY_TM; ALL] THEN CONV_TAC NUM_REDUCE_CONV;;

let lh_example_rule_tac ps =
  MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC ps THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[ALL; LH_EMPTY_CTX]; ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[MEM]; ALL_TAC] THEN
  CONJ_TAC THENL [lh_example_scope_tac; ALL_TAC] THEN
  REWRITE_TAC[LH_EQUATION];;

let lh_example_core_tac ps i =
  lh_example_rule_tac ps THEN DISJ1_TAC THEN REWRITE_TAC[LH_CORE] THEN
  REPLICATE_TAC i DISJ2_TAC THEN DISJ1_TAC;;

let lh_example_var_tac g i =
  lh_example_core_tac (mk_list([mk_comb(`lh_ctx`,g)],`:lh_goal`)) 0 THEN
  EXISTS_TAC (mk_small_numeral i) THEN REWRITE_TAC[] THEN DISJ1_TAC THEN
  REWRITE_TAC[LH_LOCAL; LH_PROOF_CTX; LH_PROPS; APPEND; REVERSE; LENGTH;
              EL; HD; TL; LH_WEAKEN; LH_EMAP; LH_RENAME; ONE; ARITH_RULE `2 = SUC (SUC 0)`; ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV;;

let LH_P_CONTEXT = prove
 (`!e r. lh_derives e 0 r 1 (lh_ctx lh_props)`,
  REPEAT GEN_TAC THEN SUBGOAL_THEN `lh_props = lh_ext [] (lh_sort_tm lh_zero)` SUBST1_TAC THENL
   [REWRITE_TAC[LH_PROPS; LH_EXT; APPEND]; ALL_TAC] THEN
  MATCH_MP_TAC LH_ADD_ASSUMPTION THEN EXISTS_TAC `lh_succ lh_zero` THEN
  SIMP_TAC[LH_PROP_IN_CTX; LH_LEVAL; ARITH; LH_EMPTY_CTX]);;

let LH_P_TYPED = prove
 (`!e r. lh_derives e 0 r 1 (lh_eq lh_props (lh_var 0) (lh_var 0) (lh_sort_tm lh_zero))`,
  REPEAT GEN_TAC THEN ASSUME_TAC(SPECL [`e:lh_item list`;`r:num->num`] LH_P_CONTEXT) THEN
  lh_example_var_tac `lh_props` 0);;

let LH_H_CONTEXT = prove
 (`!e r. lh_derives e 0 r 1 (lh_ctx lh_proof_ctx)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_PROOF_CTX; GSYM LH_EXT] THEN
  MATCH_MP_TAC LH_ADD_ASSUMPTION THEN EXISTS_TAC `lh_zero` THEN
  REWRITE_TAC[LH_LEVAL; LH_P_TYPED; ARITH]);;

let LH_P_WEAK = prove
 (`!e r. lh_derives e 0 r 1 (lh_eq lh_proof_ctx (lh_var 1) (lh_var 1) (lh_sort_tm lh_zero))`,
  REPEAT GEN_TAC THEN ASSUME_TAC(SPECL [`e:lh_item list`;`r:num->num`] LH_H_CONTEXT) THEN
  lh_example_var_tac `lh_proof_ctx` 1);;

let LH_H_TYPED = prove
 (`!e r. lh_derives e 0 r 1 (lh_eq lh_proof_ctx (lh_var 0) (lh_var 0) (lh_var 1))`,
  REPEAT GEN_TAC THEN ASSUME_TAC(SPECL [`e:lh_item list`;`r:num->num`] LH_H_CONTEXT) THEN
  lh_example_var_tac `lh_proof_ctx` 0);;

(* A product has the symbolic imax classifier. Convert to the written
   zero using an actual sort comparison at ceiling one. *)
let LH_IMAX_ZERO_CAST = prove
 (`!e r g t u.
    lh_derives e 0 r 1 (lh_eq g t t (lh_sort_tm (lh_imax_expr u lh_zero))) /\
    lh_lscope 0 u
    ==> lh_derives e 0 r 1 (lh_eq g t t (lh_sort_tm lh_zero))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_EQ_SUPPORT) THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_CHANGE_TYPE THEN MAP_EVERY EXISTS_TAC
    [`lh_sort_tm (lh_imax_expr u lh_zero)`;`lh_succ (lh_imax_expr u lh_zero)`] THEN
  ASM_REWRITE_TAC[LH_LEVAL; LH_IMAX; ARITH] THEN
  MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC `[lh_ctx g]` THEN
  ASM_REWRITE_TAC[ALL; MEM; LH_SCOPED; LH_SCOPE; LH_USCOPE; LH_PARAMS; LH_LVARS;
    UNION_EMPTY; NOT_IN_EMPTY; GSYM LH_LSCOPE; LH_EQUATION] THEN
  DISJ1_TAC THEN REWRITE_TAC[LH_CORE] THEN DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`lh_imax_expr u lh_zero`;`lh_zero`] THEN
  REWRITE_TAC[LH_SORT_GUARD; LH_LEQUIV; LH_LEVAL; LH_IMAX; ARITH]);;

let lh_example_facts ths =
  MAP_EVERY (fun th -> ASSUME_TAC(SPECL [`e:lh_item list`;`r:num->num`] th)) ths;;

let LH_INNER_PI = prove
 (`!e r. lh_derives e 0 r 1 (lh_eq lh_props
       (lh_pi_tm (lh_var 0) (lh_var 1)) (lh_pi_tm (lh_var 0) (lh_var 1))
       (lh_sort_tm lh_zero))`,
  REPEAT GEN_TAC THEN lh_example_facts [LH_P_CONTEXT; LH_P_TYPED; LH_P_WEAK] THEN
  MATCH_MP_TAC LH_IMAX_ZERO_CAST THEN EXISTS_TAC `lh_zero` THEN
  REWRITE_TAC[LH_LSCOPE; LH_LVARS; NOT_IN_EMPTY] THEN
  lh_example_core_tac
   `[lh_ctx lh_props;lh_eq lh_props (lh_var 0) (lh_var 0) (lh_sort_tm lh_zero);
     lh_eq lh_proof_ctx (lh_var 1) (lh_var 1) (lh_sort_tm lh_zero)]` 3 THEN
  MAP_EVERY EXISTS_TAC [`lh_var 0`;`lh_var 0`;`lh_var 1`;`lh_var 1`;`lh_zero`;`lh_zero`] THEN
  REWRITE_TAC[MEM; LH_EXT; LH_PROOF_CTX; LH_LEVAL; ARITH]);;

let LH_INNER_LAM = prove
 (`!e r. lh_derives e 0 r 1 (lh_eq lh_props
       (lh_lam_tm (lh_var 0) (lh_var 0)) (lh_lam_tm (lh_var 0) (lh_var 0))
       (lh_pi_tm (lh_var 0) (lh_var 1)))`,
  REPEAT GEN_TAC THEN lh_example_facts [LH_P_CONTEXT; LH_P_TYPED; LH_P_WEAK; LH_H_TYPED] THEN
  lh_example_core_tac
   `[lh_ctx lh_props;lh_eq lh_props (lh_var 0) (lh_var 0) (lh_sort_tm lh_zero);
     lh_eq lh_proof_ctx (lh_var 1) (lh_var 1) (lh_sort_tm lh_zero);
     lh_eq lh_proof_ctx (lh_var 0) (lh_var 0) (lh_var 1)]` 4 THEN
  MAP_EVERY EXISTS_TAC [`lh_var 0`;`lh_var 0`;`lh_var 1`;`lh_var 0`;`lh_var 0`] THEN
  REWRITE_TAC[LH_TYPE_EQ; LH_FORM; LH_EXT; LH_PROOF_CTX; MEM] THEN
  CONJ_TAC THEN EXISTS_TAC `lh_zero` THEN REWRITE_TAC[LH_LEVAL; ARITH]);;

let LH_PROP_EMPTY = prove
 (`!e r. lh_derives e 0 r 1 (lh_eq [] (lh_sort_tm lh_zero) (lh_sort_tm lh_zero)
                                       (lh_sort_tm (lh_succ lh_zero)))`,
  SIMP_TAC[LH_PROP_IN_CTX; LH_EMPTY_CTX]);;

let LH_IDENTITY_PROP = prove
 (`!e r. lh_derives e 0 r 1 (lh_eq [] lh_identity_ty lh_identity_ty (lh_sort_tm lh_zero))`,
  REPEAT GEN_TAC THEN lh_example_facts [LH_PROP_EMPTY; LH_INNER_PI] THEN
  MATCH_MP_TAC LH_IMAX_ZERO_CAST THEN EXISTS_TAC `lh_succ lh_zero` THEN
  REWRITE_TAC[LH_LSCOPE; LH_LVARS; NOT_IN_EMPTY] THEN
  lh_example_core_tac
   `[lh_ctx [];lh_eq [] (lh_sort_tm lh_zero) (lh_sort_tm lh_zero)
                       (lh_sort_tm (lh_succ lh_zero));
     lh_eq lh_props (lh_pi_tm (lh_var 0) (lh_var 1)) (lh_pi_tm (lh_var 0) (lh_var 1))
                    (lh_sort_tm lh_zero)]` 3 THEN
  MAP_EVERY EXISTS_TAC [`lh_sort_tm lh_zero`;`lh_sort_tm lh_zero`;
     `lh_pi_tm (lh_var 0) (lh_var 1)`;`lh_pi_tm (lh_var 0) (lh_var 1)`;
     `lh_succ lh_zero`;`lh_zero`] THEN
  REWRITE_TAC[MEM; LH_EXT; LH_PROPS; APPEND; LH_LEVAL; ARITH; LH_IDENTITY_TY]);;

let LH_IDENTITY_ONE = prove
 (`!e r. lh_derives e 0 r 1 (lh_eq [] lh_identity_tm lh_identity_tm lh_identity_ty)`,
  REPEAT GEN_TAC THEN lh_example_facts [LH_PROP_EMPTY; LH_INNER_PI; LH_INNER_LAM] THEN
  lh_example_core_tac
   `[lh_ctx [];lh_eq [] (lh_sort_tm lh_zero) (lh_sort_tm lh_zero) (lh_sort_tm (lh_succ lh_zero));
     lh_eq lh_props (lh_pi_tm (lh_var 0) (lh_var 1)) (lh_pi_tm (lh_var 0) (lh_var 1))
                    (lh_sort_tm lh_zero);
     lh_eq lh_props (lh_lam_tm (lh_var 0) (lh_var 0)) (lh_lam_tm (lh_var 0) (lh_var 0))
                    (lh_pi_tm (lh_var 0) (lh_var 1))]` 4 THEN
  MAP_EVERY EXISTS_TAC [`lh_sort_tm lh_zero`;`lh_sort_tm lh_zero`;
     `lh_pi_tm (lh_var 0) (lh_var 1)`;`lh_lam_tm (lh_var 0) (lh_var 0)`;
     `lh_lam_tm (lh_var 0) (lh_var 0)`] THEN
  REWRITE_TAC[LH_TYPE_EQ; LH_FORM; LH_EXT; LH_PROPS; MEM; APPEND; LH_IDENTITY_TY; LH_IDENTITY_TM] THEN
  CONJ_TAC THENL [EXISTS_TAC `lh_succ lh_zero`; EXISTS_TAC `lh_zero`] THEN
  REWRITE_TAC[LH_LEVAL; ARITH]);;

(* P : Prop, h : P, X : Prop := P. We deliberately check h at X
   by the local equation before discharging the definition. *)
let LH_ALIAS_CTX = new_definition
 `lh_alias_ctx = APPEND lh_proof_ctx [lh_define (lh_sort_tm lh_zero) (lh_var 1)]`;;

let LH_ALIAS_CONTEXT = prove
 (`!e r. lh_derives e 0 r 1 (lh_ctx lh_alias_ctx)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_ALIAS_CTX] THEN MATCH_MP_TAC LH_ADD_DEFINITION THEN
  EXISTS_TAC `lh_succ lh_zero` THEN SIMP_TAC[LH_P_WEAK; LH_PROP_IN_CTX; LH_H_CONTEXT;
                                            LH_LEVAL; ARITH]);;

let LH_ALIAS_EQ = prove
 (`!e r. lh_derives e 0 r 1 (lh_eq lh_alias_ctx (lh_var 0) (lh_var 2) (lh_sort_tm lh_zero))`,
  REPEAT GEN_TAC THEN lh_example_facts [LH_ALIAS_CONTEXT] THEN
  MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC `[lh_ctx lh_alias_ctx]` THEN
  ASM_REWRITE_TAC[MEM; ALL] THEN CONJ_TAC THENL
   [REWRITE_TAC[LH_ALIAS_CTX] THEN lh_example_scope_tac; ALL_TAC] THEN
  REWRITE_TAC[LH_EQUATION] THEN REPLICATE_TAC 3 DISJ2_TAC THEN DISJ1_TAC THEN
  REWRITE_TAC[LH_PRINCIPAL] THEN DISJ1_TAC THEN REWRITE_TAC[LH_UNFOLD] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN EXISTS_TAC `0` THEN
  REWRITE_TAC[LH_ALIAS_CTX; LH_LOCAL_LAST; LH_EMAP; LH_WEAKEN; LH_RENAME] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let LH_H_AT_ALIAS = prove
 (`!e r. lh_derives e 0 r 1 (lh_eq lh_alias_ctx (lh_var 1) (lh_var 1) (lh_var 0))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC LH_CHANGE_TYPE THEN
  MAP_EVERY EXISTS_TAC [`lh_var 2`;`lh_zero`] THEN
  REWRITE_TAC[LH_LEVAL; ARITH] THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC LH_EQ_SYM THEN REWRITE_TAC[LH_ALIAS_EQ]] THEN
  REWRITE_TAC[LH_ALIAS_CTX] THEN
  MP_TAC(SPECL [`e:lh_item list`;`r:num->num`] LH_ALIAS_CONTEXT) THEN
  REWRITE_TAC[LH_ALIAS_CTX] THEN DISCH_TAC THEN
  lh_example_var_tac `APPEND lh_proof_ctx [lh_define (lh_sort_tm lh_zero) (lh_var 1)]` 1);;

let LH_ALIAS_LET = prove
 (`!e r. lh_derives e 0 r 1 (lh_eq lh_proof_ctx
     (lh_let (lh_sort_tm lh_zero) (lh_var 1) (lh_var 1)) (lh_var 0) (lh_var 1))`,
  REPEAT GEN_TAC THEN lh_example_facts [LH_H_CONTEXT; LH_P_WEAK; LH_H_AT_ALIAS] THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP LH_PROP_IN_CTX th)) THEN
  lh_example_rule_tac
    `[lh_ctx lh_proof_ctx; lh_eq lh_proof_ctx (lh_sort_tm lh_zero) (lh_sort_tm lh_zero)
       (lh_sort_tm (lh_succ lh_zero)); lh_eq lh_proof_ctx (lh_var 1) (lh_var 1) (lh_sort_tm lh_zero);
       lh_eq lh_alias_ctx (lh_var 1) (lh_var 1) (lh_var 0)]` THEN
  REPLICATE_TAC 3 DISJ2_TAC THEN DISJ1_TAC THEN
  REWRITE_TAC[LH_PRINCIPAL] THEN DISJ1_TAC THEN REWRITE_TAC[LH_UNFOLD] THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`lh_sort_tm lh_zero`;`lh_var 1`;`lh_var 1`;`lh_var 0`] THEN
  REWRITE_TAC[LH_LET_PREM; LH_FORM; LH_TYPE_EQ; LH_HAS; LH_ALIAS_CTX; MEM;
              LH_PLUG; LH_SUB; LH_PUSH; ONE] THEN
  EXISTS_TAC `lh_succ lh_zero` THEN REWRITE_TAC[LH_LEVAL; ARITH]);;

let LH_IDENTITY_VALUE = prove
 (`!k:num->A->bool w r d. oc_sizes k ==>
    lh_eval k w r d lh_identity_tm IN lh_el k (lh_eval k w r d lh_identity_ty)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`[]:lh_item list`;
      `0`;`r:num->num`;`1`;`[]:lh_entry list`;`lh_identity_tm`;`lh_identity_tm`;
      `lh_identity_ty`] LH_RELATIVE) THEN
  ASM_SIMP_TAC[LH_EMPTY_REALIZATION; LH_IDENTITY_ONE; LH_HOLDS; LH_FITS_EMPTY; LH_SAT]);;

let LH_LET_VALUE = prove
 (`!k:num->A->bool w r d. oc_sizes k /\ lh_fits k w r lh_proof_ctx d ==>
    lh_eval k w r d (lh_let (lh_sort_tm lh_zero) (lh_var 1) (lh_var 1)) = d 0 /\
    d 0 IN lh_el k (d 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`[]:lh_item list`;
     `0`;`r:num->num`;`1`;`lh_proof_ctx`;
     `lh_let (lh_sort_tm lh_zero) (lh_var 1) (lh_var 1)`;`lh_var 0`;`lh_var 1`] LH_RELATIVE) THEN
  ASM_REWRITE_TAC[LH_EMPTY_REALIZATION; LH_ALIAS_LET; LH_HOLDS; LH_SAT; LH_EVAL] THEN
  ASM_MESON_TAC[]);;
