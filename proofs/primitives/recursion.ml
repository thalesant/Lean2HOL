(* Constant motives at level one. The four arguments are the motive,
   the two methods and the major. *)
let LH_ITER_TM = new_definition
 `lh_iter_tm e c b z s x =
    lh_call c [lh_succ lh_zero]
      [lh_lam_tm (lh_sym e lh_r_nat) (lh_weaken 1 b); z;
       lh_lam_tm (lh_sym e lh_r_nat) (lh_lam_tm (lh_weaken 1 b) s); x]`;;

let LH_RUN_REC = new_definition
 `lh_run_rec (k:num->A->bool) a rc b z s x =
    lh_twice k (lh_twice k rc (lh_const k a b) z)
       (lh_lam k a (\u. lh_lam k b (s u))) x`;;

let LH_NUM_REC = new_definition
 `lh_num_rec (k:num->A->bool) a en rc <=>
    !b z s. b IN lh_class k 1 /\ z IN lh_el k b /\
      (!u v. u IN lh_el k a /\ v IN lh_el k b ==> s u v IN lh_el k b)
      ==> lh_run_rec k a rc b z s (en 0) = z /\
          (!n. lh_run_rec k a rc b z s (en (SUC n)) =
               s (en n) (lh_run_rec k a rc b z s (en n)))`;;

let LH_REC_COORDS = prove
 (`!k:num->A->bool a en rc b rep:B->A z s f.
    lh_num_rec k a en rc /\ lh_coords (lh_el k a) en /\
    b IN lh_class k 1 /\ lh_coords (lh_el k b) rep /\
    (!n x. s (en n) (rep x) = rep (f n x))
    ==> !n. lh_run_rec k a rc b (rep z) s (en n) = rep (lh_iteration z f n)`,
  REWRITE_TAC[LH_NUM_REC; LH_COORDS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`b:A`;`(rep:B->A) z`;`s:A->A->A`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`lh_decode_num (en:num->A) u`;`lh_decode_num (rep:B->A) v`]) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    STRIP_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[LH_LOOP_CLAUSES]]);;

let LH_LINK = new_definition
 `lh_link (k:num->A->bool) w r d (rep:B->A) v tm <=>
    lh_eval k w r d tm = rep v`;;

let LH_REP_AT = new_definition
 `lh_rep_at (k:num->A->bool) w r d (rep:B->A) b <=>
    lh_eval k w r d b IN lh_class k 1 /\ lh_coords (lh_el k (lh_eval k w r d b)) rep`;;

let LH_REP_ARR = prove
 (`!k:num->A->bool w r d e en rep:B->A b.
    oc_sizes k /\ lh_numbers k w e en /\ lh_rep_at k w r d rep b ==>
    lh_rep_at k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en rep)
      (lh_arr_tm (lh_sym e lh_r_nat) b)`,
  REWRITE_TAC[LH_REP_AT; LH_ARR_TM; LH_EVAL; LH_EVAL_WEAKEN; LH_EVAL_SYM;
              GSYM LH_ARROW; LH_NUMBERS] THEN
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`1`;`1`;`lh_val (w:lh_symbol->A list->A) e lh_r_nat`;
      `lh_eval (k:num->A->bool) w r d b`] LH_ARROW_FORM) THEN
    ASM_REWRITE_TAC[LH_IMAX; MAX; LE_REFL; ARITH];
    MATCH_MP_TAC LH_ARROW_COORDS THEN ASM_REWRITE_TAC[]]);;

let LH_LINK_ITER = prove
 (`!k:num->A->bool w e r d en c rep:B->A b z s x v f n.
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_rep_at k w r d rep b /\ lh_link k w r d en n x /\ lh_link k w r d rep v z /\
    (!i u. lh_link k w r (lh_push (rep u) (lh_push (en i) d)) rep (f i u) s)
    ==> lh_link k w r d rep (lh_iteration v f n) (lh_iter_tm e c b z s x)`,
  REWRITE_TAC[LH_LINK; LH_REP_AT; LH_NUMBERS; LH_ITER_TM; LH_CALL; LH_APPS; LH_EVAL;
    LH_EVAL_SYM; LH_EVAL_WEAKEN; MAP; LH_LEVAL; GSYM (num_CONV `1`)] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_val (w:lh_symbol->A list->A) e lh_r_nat`;
    `en:num->A`;`(w:lh_symbol->A list->A) (lh_global c [1]) []`;
    `lh_eval (k:num->A->bool) w r d b`;`rep:B->A`;`v:B`;
    `\i u. lh_eval (k:num->A->bool) w r (lh_push u (lh_push i d)) s`;`f:num->B->B`]
     LH_REC_COORDS) THEN
  ASM_REWRITE_TAC[LH_RUN_REC; LH_TWICE; LH_CONST] THEN SIMP_TAC[]);;

let LH_LINK_LAM = prove
 (`!k:num->A->bool w e r d en rep:B->A t f. lh_numbers k w e en /\
    (!i. lh_link k w r (lh_push (en i) d) rep (f i) t)
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en rep)
          f (lh_lam_tm (lh_sym e lh_r_nat) t)`,
  REWRITE_TAC[LH_LINK; LH_EVAL; LH_EVAL_SYM; LH_ARROW_MAP; LH_NUMBERS; LH_COORDS] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_LAM_CONG THEN REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lh_decode_num (en:num->A) x`) THEN ASM_SIMP_TAC[]);;

let LH_AT_NUM = new_definition
 `lh_at_num (f:num->B) n = f n`;;

let LH_LINK_APP = prove
 (`!k:num->A->bool w e r d en rep:B->A b t x f i.
    oc_sizes k /\ lh_numbers k w e en /\ lh_rep_at k w r d rep b /\
    lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en rep) f t /\
    lh_link k w r d en i x
    ==> lh_link k w r d rep (lh_at_num f i) (lh_apply t x)`,
  REWRITE_TAC[LH_LINK; LH_EVAL; LH_AT_NUM; LH_NUMBERS; LH_REP_AT] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_val (w:lh_symbol->A list->A) e lh_r_nat`;
    `lh_eval (k:num->A->bool) w r d b`;`en:num->A`;`rep:B->A`] LH_ARROW_MAP_LAWS) THEN
  ASM_SIMP_TAC[]);;
