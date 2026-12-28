(* Two nested uses of extensionality. Coordinates cover the entire
   semantic domain, so no assumption on undefinable inputs is needed. *)
let LH_NUMERAL_EXT = prove
 (`!k:num->A->bool a b en u v.
    oc_sizes k /\ a IN lh_class k 1 /\ b IN lh_class k 1 /\
    lh_coords (lh_el k a) (en:num->A) /\
    u IN lh_el k (lh_arrow k a (lh_arrow k a b)) /\
    v IN lh_el k (lh_arrow k a (lh_arrow k a b))
    ==> (u = v <=> !i j. lh_twice k u (en i) (en j) = lh_twice k v (en i) (en j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_TWICE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_arrow (k:num->A->bool) a b IN lh_class k (lh_imax 1 1)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LH_ARROW_FORM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`1`;`lh_imax 1 1`;`a:A`;
    `lh_arrow (k:num->A->bool) a b`;`u:A`;`v:A`] LH_ARROW_EXT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`1`;`1`;`a:A`;`b:A`;
    `lh_app (k:num->A->bool) u x`;`lh_app (k:num->A->bool) v x`] LH_ARROW_EXT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC LH_ARROW_OUT THEN
    MAP_EVERY EXISTS_TAC [`1`;`lh_imax 1 1`;`a:A`] THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`lh_decode_num (en:num->A) x`;`lh_decode_num (en:num->A) y`]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_COORDS]) THEN ASM_SIMP_TAC[]]);;

(* The equation is proved in the predecessor table, with no value,
   unfolding or numerical computation for the fresh head. *)
let LH_CATALOG_COMPATIBLE = prove
 (`!k:num->A->bool w e op name t en bt.
    oc_sizes k /\ lh_catalog e op name t /\ lh_operations k w e en bt /\
    (!r b x y a. lh_derives e 0 r b (lh_eq [] x y a) ==> lh_holds k w r [] x y a) /\
    (!c. lh_nat_peer e c ==>
         lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []))
    ==> !r d. lh_eval k w r d t = lh_operation_value k w e en bt op /\
        (!x. lh_app k (lh_eval k w r d t) x = lh_app k (lh_operation_value k w e en bt op) x) /\
        (!m n. lh_twice k (lh_eval k w r d t) (en m) (en n) = lh_result en bt op m n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  SUBGOAL_THEN `lh_numbers (k:num->A->bool) w e en /\
    (lh_compare op ==> lh_booleans k w e bt)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_OPERATIONS; LH_CATALOG]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
     `en:num->A`;`bt:bool->A`;`op:lh_role`] LH_OPERATION_FULL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d t = lh_operation_value k w e en bt op`
    ASSUME_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `!x y a. (?b. lh_derives e 0 r b (lh_eq [] x y a))
    ==> lh_eval (k:num->A->bool) w r d x = lh_eval k w r d y /\
        lh_eval k w r d x IN lh_el k (lh_eval k w r d a)` (LABEL_TAC "prior") THENL
   [ASM_MESON_TAC[LH_HOLDS; LH_FITS_EMPTY; LH_SAT]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_CATALOG]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC))) THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CHOOSE_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d t = lh_eval k w r d (lh_body_tm e c op)`
      SUBST1_TAC THENL [ASM_MESON_TAC[]; MATCH_MP_TAC LH_BODY_EVAL] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC LH_EARLY_MATH THEN EXISTS_TAC `bt:bool->A` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(CONJUNCTS_THEN2 (MP_TAC o SPEC `r:num->num`) (LABEL_TAC "pairs")) THEN
    USE_THEN "prior" (fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
    REWRITE_TAC[LH_ARR_TM;LH_ARROW;LH_SYM;LH_VAL;LH_EVAL;LH_WEAKEN;LH_RENAME;MAP] THEN
    REWRITE_TAC[GSYM LH_ARROW; GSYM LH_VAL] THEN DISCH_TAC THEN
    let a = `lh_val (w:lh_symbol->A list->A) e lh_r_nat` and
        z = `lh_val (w:lh_symbol->A list->A) e (if lh_compare op then lh_r_bool else lh_r_nat)` in
    MP_TAC(ISPECL [`k:num->A->bool`;a;z;`en:num->A`;`lh_eval (k:num->A->bool) w r d t`;
      `lh_operation_value (k:num->A->bool) w e en bt op`] LH_NUMERAL_EXT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_MESON_TAC[LH_NUMBERS; LH_BOOLEANS];
      DISCH_THEN SUBST1_TAC THEN MAP_EVERY X_GEN_TAC [`i:num`;`j:num`] THEN
      USE_THEN "pairs" (MP_TAC o SPECL [`r:num->num`;`i:num`;`j:num`]) THEN
      DISCH_THEN(CHOOSE_THEN(CHOOSE_THEN ASSUME_TAC)) THEN
      USE_THEN "prior" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[LEFT_IMP_EXISTS_THM] th))) THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_NUMBERS]) THEN
      ASM_REWRITE_TAC[LH_EVAL;LH_TWICE] THEN
      MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
        `d:num->A`;`e:lh_item list`;`en:num->A`;`bt:bool->A`;`op:lh_role`;
        `i:num`;`j:num`] LH_CLOSED_RESULT) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]]]);;

let LH_BAD_ADD = new_definition
 `lh_bad_add e = lh_lam_tm (lh_sym e lh_r_nat)
                       (lh_lam_tm (lh_sym e lh_r_nat) (lh_numeral 0))`;;

let LH_BAD_ADD_TYPED = prove
 (`!k:num->A->bool w e en bt r d. oc_sizes k /\ lh_numbers k w e en ==>
    lh_eval k w r d (lh_bad_add e) IN
     lh_el k (lh_arrow k (lh_val w e lh_r_nat)
               (lh_arrow k (lh_val w e lh_r_nat) (lh_val w e lh_r_nat))) /\
    lh_twice k (lh_eval k w r d (lh_bad_add e)) (en 1) (en 0) = en 0 /\
    ~(lh_eval k w r d (lh_bad_add e) = lh_operation_value k w e en bt lh_r_add)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_val (w:lh_symbol->A list->A) e lh_r_nat IN lh_class k 1 /\
    lh_coords (lh_el (k:num->A->bool) (lh_val w e lh_r_nat)) en /\
    (!n. w (lh_number n) [] = en n)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_NUMBERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_val (w:lh_symbol->A list->A) e lh_r_nat`;
   `lh_val (w:lh_symbol->A list->A) e lh_r_nat`;`en:num->A`;`\m:num n:num. (en:num->A) 0`]
     LH_TRANSPORT_FULL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_COORDS]; ALL_TAC] THEN
  REWRITE_TAC[LH_TRANSPORT_OP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_twice k (lh_eval (k:num->A->bool) w r d (lh_bad_add e)) (en 1) (en 0) = en 0`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[LH_BAD_ADD; LH_EVAL; LH_EVAL_SYM]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[LH_BAD_ADD; LH_EVAL; LH_EVAL_SYM]; ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
     `en:num->A`;`bt:bool->A`;`lh_r_add`] LH_OPERATION_FULL) THEN
  ASM_REWRITE_TAC[LH_COMPARE; LH_ROLE_DISTINCT; LH_RESULT; LH_NATIVE] THEN
  DISCH_THEN(MP_TAC o SPECL [`1`;`0`] o CONJUNCT2) THEN REWRITE_TAC[ADD_CLAUSES] THEN
  UNDISCH_TAC `lh_twice k (lh_eval (k:num->A->bool) w r d (lh_bad_add e)) (en 1) (en 0) = en 0` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_COORDS; ARITH_RULE `~(1 = 0)`]);;

let LH_REJECT_ADD = prove
 (`!k:num->A->bool w e name en bt.
    oc_sizes k /\ lh_operations k w e en bt /\
    (!r b x y a. lh_derives e 0 r b (lh_eq [] x y a) ==> lh_holds k w r [] x y a) /\
    (!c. lh_nat_peer e c ==>
         lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []))
    ==> ~lh_catalog e lh_r_add name (lh_bad_add e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `lh_r_add`;`name:num`;`lh_bad_add e`;`en:num->A`;`bt:bool->A`] LH_CATALOG_COMPATIBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1 o SPECL
    [`lh_from_list []`;`\i:num. lh_star (k:num->A->bool)`]) THEN
  ASM_MESON_TAC[LH_BAD_ADD_TYPED; LH_OPERATIONS]);;

let LH_NUMERIC_EDGES = prove
 (`(!m. lh_div_body m 0 = 0 /\ lh_mod_body m 0 = m) /\
    lh_pow_body 0 0 = 1 /\ lh_gcd_body 0 0 = 0 /\ lh_subtract_body 2 5 = 0`,
  REWRITE_TAC[LH_DIV_ALL; LH_MOD_ALL; LH_POW_ALL; LH_GCD_ALL; LH_SUBTRACT_ALL;
     DIV_ZERO; MOD_ZERO; EXP; NUMBER_RULE `gcd(0,0) = 0`] THEN CONV_TAC NUM_REDUCE_CONV);;
