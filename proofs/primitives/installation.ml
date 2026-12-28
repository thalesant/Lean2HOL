(* Ordinary zero and successor computation for the level-one motive.
   The second method accepts the predecessor and then the answer. *)
let LH_NUM_ROWS = new_definition
 `lh_num_rows (k:num->A->bool) a en rc <=>
    !b z m. b IN lh_class k 1 /\ z IN lh_el k b /\
      m IN lh_el k (lh_arrow k a (lh_arrow k b b)) ==>
      lh_twice k (lh_twice k rc (lh_const k a b) z) m (en 0) = z /\
      (!i. lh_twice k (lh_twice k rc (lh_const k a b) z) m (en (SUC i)) =
           lh_twice k m (en i) (lh_twice k (lh_twice k rc (lh_const k a b) z) m (en i)) /\
           lh_twice k (lh_twice k rc (lh_const k a b) z) m (en i) IN lh_el k b)`;;

let LH_METHOD_VALUE = prove
 (`!k:num->A->bool a b s. oc_sizes k /\ a IN lh_class k 1 /\ b IN lh_class k 1 /\
    (!u v. u IN lh_el k a /\ v IN lh_el k b ==> s u v IN lh_el k b)
    ==> lh_delivers k (lh_imax 1 (lh_imax 1 1)) (lh_arrow k a (lh_arrow k b b))
         (lh_lam k a (\u. lh_lam k b (s u)))
         (lh_next_arg k a (\u. lh_next_arg k b (\v w. w = s u v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_ARROW] THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LH_DELIVERS_STEP THEN ASM_SIMP_TAC[LH_DELIVERS]);;

let LH_REC_FROM_ROWS = prove
 (`!k:num->A->bool a en rc. oc_sizes k /\ a IN lh_class k 1 /\
    lh_coords (lh_el k a) en /\ lh_num_rows k a en rc
    ==> lh_num_rec k a en rc`,
  REWRITE_TAC[LH_COORDS; LH_NUM_ROWS; LH_NUM_REC] THEN REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[LH_DELIVERS; LH_NEXT_ARG] (ISPECL
    [`k:num->A->bool`;`a:A`;`b:A`;`s:A->A->A`] LH_METHOD_VALUE)) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`b:A`;`z:A`;`lh_lam (k:num->A->bool) a (\u. lh_lam k b (s u))`]) THEN
  ASM_REWRITE_TAC[LH_RUN_REC; LH_TWICE] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* Exact local criterion, independent of the syntax of a designated body.
   The old signature and the new delta must hold at the operation value.
   The test on the right uses the old table throughout. *)
let LH_INSTALL_BY_NUMERALS = prove
 (`!k:num->A->bool w e cap s js c op t en bt.
    let r = lh_from_list [] in
    let a = lh_arr_tm (lh_sym e lh_r_nat) (lh_arr_tm (lh_sym e lh_r_nat)
             (lh_sym e (if lh_compare op then lh_r_bool else lh_r_nat))) in
    let v = lh_operation_value k w e en bt op in
    oc_sizes k /\ lh_realization k w e 0 r cap /\ lh_derives e 0 r cap (lh_eq [] t t a) /\
    lh_numbers k w e en /\ (lh_compare op ==> lh_booleans k w e bt) /\
    lh_signature k w r js /\ ALL (lh_supported s r) js /\ ~(lh_global c [] IN s) /\
    lh_reads s r a /\ lh_reads s r t
    ==> (lh_signature k (lh_put w (lh_global c []) v) r
           (APPEND js (lh_body_entries T c [] a t)) <=>
         !i j. lh_twice k (lh_eval k w r (\n. lh_star k) t) (en i) (en j) =
               lh_result en bt op i j)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let k = `k:num->A->bool` and w = `w:lh_symbol->A list->A` and r = `lh_from_list []` and
      d = `\n:num. lh_star (k:num->A->bool)` and e = `e:lh_item list` in
  let v = `lh_operation_value (k:num->A->bool) w e en bt op` and
      u = `lh_eval (k:num->A->bool) w (lh_from_list []) (\n. lh_star k) t` in
  let a = `lh_arr_tm (lh_sym e lh_r_nat) (lh_arr_tm (lh_sym e lh_r_nat)
             (lh_sym e (if lh_compare op then lh_r_bool else lh_r_nat)))` in
  let put = `lh_put (w:lh_symbol->A list->A) (lh_global c [])
                (lh_operation_value (k:num->A->bool) w e en bt op)` in
  MP_TAC(ISPECL [k;w;e;`en:num->A`;`bt:bool->A`;`op:lh_role`] LH_OPERATION_FULL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  W(fun (_,goal) -> SUBGOAL_THEN (mk_iff(mk_eq(u,v),rand goal))
    (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th])) THENL
   [MP_TAC(ISPECL [k;w;e;`0`;r;`cap:num`;`t:lh_term`;a;d] LH_BODY_VALUE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT2 o SPEC d)] THEN
    REWRITE_TAC[LH_ARR_TM;LH_SYM;LH_EVAL;LH_WEAKEN;LH_RENAME;MAP] THEN
    REWRITE_TAC[GSYM LH_ARROW; GSYM LH_VAL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [k;`lh_val (w:lh_symbol->A list->A) e lh_r_nat`;
     `lh_val (w:lh_symbol->A list->A) e (if lh_compare op then lh_r_bool else lh_r_nat)`;
     `en:num->A`;u;v] LH_NUMERAL_EXT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_MESON_TAC[LH_NUMBERS;LH_BOOLEANS];
      ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  EQ_TAC THENL
   [REWRITE_TAC[LH_SIGNATURE; ALL_APPEND; LH_BODY_ENTRIES; ALL; LH_MEETS] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`t:lh_term`;`s:lh_symbol->bool`;k;w;put;r] LH_EVAL_AGREE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[LH_PUT_AGREES]; DISCH_THEN(MP_TAC o SPEC d)] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o SPEC d) THEN REWRITE_TAC[LH_PUT] THEN MESON_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC LH_INSTALL_BODY THEN
    MAP_EVERY EXISTS_TAC [e;`0`;`cap:num`;`s:lh_symbol->bool`] THEN ASM_REWRITE_TAC[]]);;

let LH_INSTALL_NUMERIC = prove
 (`!k:num->A->bool w e cap s js name a t op out en bt.
    oc_sizes k /\ (!r b. lh_realization k w e 0 r b) /\
    lh_transaction lh_catalog e (lh_from_list []) cap (lh_builtin op name 0 a (lh_open_def t)) out /\
    lh_operations k w e en bt /\
    (!c. lh_nat_peer e c ==> lh_num_rows k (lh_val w e lh_r_nat) en (w (lh_global c [1]) [])) /\
    lh_signature k w (lh_from_list []) js /\ ALL (lh_supported s (lh_from_list [])) js /\
    ~(lh_global name [] IN s) /\ lh_reads s (lh_from_list []) a /\ lh_reads s (lh_from_list []) t
    ==> lh_signature k (lh_put w (lh_global name []) (lh_operation_value k w e en bt op))
         (lh_from_list []) (APPEND js (lh_body_entries T name [] a t))`,
  REWRITE_TAC[LH_CATALOG_OPEN; LH_ORDINARY_OK; LH_BODY_OK; LH_HAS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `op:lh_role`;`name:num`;`t:lh_term`;`en:num->A`;`bt:bool->A`] LH_CATALOG_COMPATIBLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[LH_RELATIVE]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_REC_FROM_ROWS THEN
    ASM_SIMP_TAC[] THEN UNDISCH_TAC `lh_operations (k:num->A->bool) w e en bt` THEN
    SIMP_TAC[LH_OPERATIONS; LH_NUMBERS];
    DISCH_THEN(MP_TAC o CONJUNCT1 o SPECL [`lh_from_list []`;`\i:num. lh_star (k:num->A->bool)`]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC LH_INSTALL_BODY THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`0`;`cap:num`;`s:lh_symbol->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* Use the three constructed telescope witnesses when the evaluated
   declaration matches. All other postulates keep the pointwise test. *)
let LH_INSTALL_WITNESS = prove
 (`!k:num->A->bool w r s js c ns a i b x test.
    lh_signature k w r js /\ ALL (lh_supported s r) js /\
    ~(lh_global c ns IN s) /\ lh_reads s (lh_from_list ns) a /\
    (!d. lh_eval k w (lh_from_list ns) d a = b) /\ lh_delivers k i b x test
    ==> lh_signature k (lh_put w (lh_global c ns) x) r (APPEND js [lh_value_req c ns a])`,
  REWRITE_TAC[LH_DELIVERS] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_INSTALL_VALUE THEN
  EXISTS_TAC `s:lh_symbol->bool` THEN ASM_REWRITE_TAC[]);;
