let LH_DECODE_NUM = new_definition
 `lh_decode_num (en:B->A) x = @n. en n = x`;;

let LH_COORDS = new_definition
 `lh_coords (d:A->bool) (en:B->A) <=>
    (!n. en n IN d /\ lh_decode_num en (en n) = n) /\
    (!x. x IN d ==> en (lh_decode_num en x) = x)`;;

let LH_COORDS_BIJ = prove
 (`!d:A->bool en:B->A. lh_coords d en <=> BIJ en (:B) d`,
  REWRITE_TAC[LH_COORDS; BIJ; INJ; SURJ; IN_UNIV] THEN REPEAT GEN_TAC THEN EQ_TAC THENL
   [MESON_TAC[]; STRIP_TAC THEN ASM_REWRITE_TAC[LH_DECODE_NUM] THEN CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[];
      REPEAT STRIP_TAC THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[]]]);;

let LH_COUNTING = new_definition
 `lh_counting (d:A->bool) z s <=>
    z IN d /\ (!x. x IN d ==> s x IN d /\ ~(s x = z)) /\
    (!x y. x IN d /\ y IN d /\ s x = s y ==> x = y) /\
    (!p. p z /\ (!x. x IN d /\ p x ==> p (s x)) ==> !x. x IN d ==> p x)`;;

let LH_NAT_COORDS = prove
 (`!d:A->bool z s. lh_counting d z s ==> lh_coords d (\n. ITER n s z)`,
  REWRITE_TAC[LH_COUNTING; LH_COORDS_BIJ; BIJ; INJ; SURJ; IN_UNIV] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. ITER n s (z:A) IN d` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [INDUCT_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ITER; SUC_INJ] THEN
    ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `\x:A. ?n. ITER n s z = x`) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [EXISTS_TAC `0` THEN REWRITE_TAC[ITER];
      REPEAT STRIP_TAC THEN EXISTS_TAC `SUC y` THEN ASM_REWRITE_TAC[ITER]]]);;

let LH_BOOL_COORDS = prove
 (`!d:A->bool f t. ~(f = t) /\ (!x. x IN d <=> x = f \/ x = t)
    ==> lh_coords d (\b. if b then t else f)`,
  REWRITE_TAC[LH_COORDS_BIJ; BIJ; INJ; SURJ; IN_UNIV; FORALL_BOOL_THM;
              EXISTS_BOOL_THM] THEN MESON_TAC[]);;

let LH_VAL = new_definition
 `lh_val (w:lh_symbol->A list->A) e op = w (lh_global (lh_id_of e op) []) []`;;

let LH_EVAL_SYM = prove
 (`!k:num->A->bool w r d e op. lh_eval k w r d (lh_sym e op) = lh_val w e op`,
  REWRITE_TAC[LH_SYM; LH_EVAL; MAP; LH_VAL]);;

let LH_NUMBERS = new_definition
 `lh_numbers (k:num->A->bool) w e en <=>
    lh_val w e lh_r_nat IN lh_class k 1 /\
    lh_coords (lh_el k (lh_val w e lh_r_nat)) en /\
    lh_val w e lh_r_z = en 0 /\
    (!n. lh_app k (lh_val w e lh_r_s) (en n) = en (SUC n)) /\
    (!n. w (lh_number n) [] = en n)`;;

let LH_BOOLEANS = new_definition
 `lh_booleans (k:num->A->bool) w e bt <=>
    lh_val w e lh_r_bool IN lh_class k 1 /\
    lh_coords (lh_el k (lh_val w e lh_r_bool)) bt /\
    lh_val w e lh_r_false = bt F /\ lh_val w e lh_r_true = bt T`;;

let LH_TRANSPORT_OP = new_definition
 `lh_transport_op (k:num->A->bool) a en (f:num->num->A) =
    lh_lam k a (\x. lh_lam k a (\y. f (lh_decode_num en x) (lh_decode_num en y)))`;;

let LH_TRANSPORT_FULL = prove
 (`!k:num->A->bool a b en:num->A f. oc_sizes k /\ a IN lh_class k 1 /\ b IN lh_class k 1 /\
    lh_coords (lh_el k a) en /\ (!m n. f m n IN lh_el k b)
    ==> lh_transport_op k a en f IN lh_el k (lh_arrow k a (lh_arrow k a b)) /\
        (!m n. lh_twice k (lh_transport_op k a en f) (en m) (en n) = f m n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_COORDS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_delivers (k:num->A->bool) (lh_imax 1 (lh_imax 1 1))
      (lh_arrow k a (lh_arrow k a b)) (lh_transport_op k a en f)
      (lh_next_arg k a (\x. lh_next_arg k a (\y z.
             z = f (lh_decode_num en x) (lh_decode_num en y))))` MP_TAC THENL
   [REWRITE_TAC[LH_TRANSPORT_OP; LH_ARROW] THEN
    MATCH_MP_TAC LH_DELIVERS_STEP THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LH_DELIVERS_STEP THEN ASM_SIMP_TAC[LH_DELIVERS];
    REWRITE_TAC[LH_DELIVERS; LH_NEXT_ARG; LH_TWICE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let LH_PARTIAL_AGREEMENT = prove
 (`!k:num->A->bool a b en:num->A f g. oc_sizes k /\ a IN lh_class k 1 /\
    b IN lh_class k 1 /\ lh_coords (lh_el k a) en /\
    f IN lh_el k (lh_arrow k a (lh_arrow k a b)) /\
    g IN lh_el k (lh_arrow k a (lh_arrow k a b)) /\
    (!m n. lh_twice k f (en m) (en n) = lh_twice k g (en m) (en n))
    ==> f = g /\ (!x. x IN lh_el k a ==> lh_app k f x = lh_app k g x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_COORDS; LH_TWICE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_arrow (k:num->A->bool) a b IN lh_class k (lh_imax 1 1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LH_ARROW_FORM]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN lh_el (k:num->A->bool) a ==> lh_app k f x = lh_app k g x`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`1`;`1`;`a:A`;`b:A`;
       `lh_app (k:num->A->bool) f x`;`lh_app (k:num->A->bool) g x`] LH_ARROW_EXT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC LH_ARROW_OUT THEN
      MAP_EVERY EXISTS_TAC [`1`;`lh_imax 1 1`;`a:A`] THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`lh_decode_num (en:num->A) x`;`lh_decode_num (en:num->A) x'`]) THEN
      ASM_SIMP_TAC[]];
    MP_TAC(ISPECL [`k:num->A->bool`;`1`;`lh_imax 1 1`;`a:A`;
       `lh_arrow (k:num->A->bool) a b`;`f:A`;`g:A`] LH_ARROW_EXT) THEN ASM_REWRITE_TAC[]]);;
