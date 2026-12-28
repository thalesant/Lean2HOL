(* Recover the constructor and arithmetic laws at the final public table. *)
let LH_ZA_TABLE_FACTS = prove
 (`!k:num->A->bool raw. oc_sizes k ==>
    let w = lh_wr_table k raw lh_za_history in
    lh_ctor_data k w lh_za_env /\ lh_has_arithmetic k w lh_za_env /\
    ?b. lh_program lh_catalog b [] (MAP lh_wr_record lh_za_history)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_ZA_ENV] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`4`;`lh_za_history`] LH_FULL_HISTORY) THEN
  ASM_REWRITE_TAC[CONJUNCT1 LH_ZA_ADMITTED; LH_ZA_NO_POST] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` (MP_TAC o SPEC `b:num` o CONJUNCT2) o CONJUNCT2) THEN
  REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(MP_TAC o SPECL [`lh_za_history`; `[]:(lh_tx#lh_item list#(num->num)list)list`]) THEN
  REWRITE_TAC[APPEND_NIL] THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP LH_HISTORY_INV_ELIM o CONJUNCT1) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN EXISTS_TAC `b:num` THEN
  FIRST_ASSUM ACCEPT_TAC);;

let LH_ZA_REGISTRATIONS = prove
 (`lh_present lh_za_env lh_nat_roles /\ lh_present lh_za_env [lh_r_add] /\
   lh_present lh_za_env [lh_r_identity;lh_r_refl] /\
   MEM (lh_checked 4 [1]) lh_za_env`,
  REWRITE_TAC lh_za_final THEN MESON_TAC[]);;

let LH_ZA_ID_CODE = prove
 (`!k:num->A->bool raw. oc_sizes k ==>
    let w = lh_wr_table k raw lh_za_history in
    !a x y. a IN lh_class k 1 /\ x IN lh_el k a /\ y IN lh_el k a ==>
       lh_app k (lh_app k (lh_app k (w (lh_global 4 [1]) []) a) x) y =
          lh_prp k (x = y)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`] LH_ZA_TABLE_FACTS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `b:num`))) THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `lh_wr_table (k:num->A->bool) raw lh_za_history`;
   `MAP lh_wr_record lh_za_history`; `b:num`; `1`] LH_HISTORY_IDENTITY) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_WR_PREFIX; GSYM LH_ZA_ENV;
                  LH_ZA_NAMES; LH_ZA_REGISTRATIONS]);;

let LH_ZA_COUNTS = prove
 (`!k:num->A->bool raw. oc_sizes k ==>
    let w = lh_wr_table k raw lh_za_history in
    let a = w (lh_global 0 []) [] in
    ?en. a IN lh_class k 1 /\ lh_coords (lh_el k a) en /\
         w (lh_global 1 []) [] = en 0 /\
         !m n. lh_app k (lh_app k (w (lh_global 7 []) []) (en m)) (en n) = en (m + n)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`] LH_ZA_TABLE_FACTS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [LH_HAS_ARITHMETIC] o
    CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[LH_ZA_REGISTRATIONS] THEN
  DISCH_THEN(X_CHOOSE_THEN `en:num->A` (X_CHOOSE_THEN `bt:bool->A`
    (MP_TAC o GEN_REWRITE_RULE I [LH_OPERATIONS] o CONJUNCT1))) THEN
  REWRITE_TAC[LH_NUMBERS; LH_VAL; LH_ZA_NAMES] THEN STRIP_TAC THEN
  EXISTS_TAC `en:num->A` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lh_r_add`) THEN
  REWRITE_TAC[LH_ZA_REGISTRATIONS; LH_OPS; MEM; LH_ZA_NAMES; LH_TWICE;
              LH_RESULT; distinctness "lh_role"; LH_NATIVE]);;

(* Change variables only on the restricted domain. No arithmetic rule
   appears in this proof. The operation on numbers is arbitrary. *)
let LH_COORDINATE_TRANSPORT = prove
 (`!d:A->bool en:num->A. lh_coords d en ==>
      !op f i. (!m n. f (en m) (en n) = en (op m n)) ==>
        ((!x. x IN d ==> f (en i) x = x) <=> (!n. op i n = n))`,
  REWRITE_TAC[LH_COORDS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(en:num->A) n`) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `lh_decode_num (en:num->A)`) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> FIRST_ASSUM(fun a ->
      SUBST1_TAC(SYM(MATCH_MP (SPEC `x:A` th) a)))) THEN
    ASM_REWRITE_TAC[]]);;

let LH_CODE_TRANSPORT = prove
 (`!k:num->A->bool a (en:num->A) eqv f op i.
    oc_sizes k /\ lh_coords (lh_el k a) en /\
    (!x y. x IN lh_el k a /\ y IN lh_el k a ==> eqv x y = lh_prp k (x = y)) /\
    (!m n. f (en m) (en n) = en (op m n))
    ==> (lh_code_holds k (lh_pi k a (\x. eqv (f (en i) x) x)) <=>
         !n. op i n = n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN lh_el (k:num->A->bool) a ==> f ((en:num->A) i) x IN lh_el k a` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_COORDS]) THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> FIRST_ASSUM(fun a ->
      SUBST1_TAC(SYM(MATCH_MP (SPEC `x:A` th) a)))) THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `a:A`; `\x:A. eqv ((f:A->A->A) ((en:num->A) i) x) x:A`]
    LH_CODE_FORALL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LH_PRP_LAWS]; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS `!x:A. x IN lh_el (k:num->A->bool) a ==> f ((en:num->A) i) x = x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (MESON[] `(!x. q x ==> (p x <=> r x)) ==>
      ((!x:A. q x ==> p x) <=> (!x. q x ==> r x))`) THEN
    ASM_SIMP_TAC[LH_CODE_TRUTH];
    FIRST_ASSUM(fun th -> MATCH_MP_TAC (MATCH_MP LH_COORDINATE_TRANSPORT th)) THEN
    ASM_REWRITE_TAC[]]);;

let LH_NATIVE_TRANSPORT = prove
 (`!k:num->A->bool raw r d. oc_sizes k ==>
     (lh_code_holds k (lh_eval k (lh_wr_table k raw lh_za_history) r d lh_za_prop)
      <=> !n:num. 0 + n = n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`] LH_ZA_COUNTS) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`] LH_ZA_ID_CODE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `w = lh_wr_table (k:num->A->bool) raw lh_za_history` THEN
  DISCH_TAC THEN DISCH_THEN(X_CHOOSE_THEN `en:num->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(BETA_RULE(ISPECL
    [`k:num->A->bool`; `(w:lh_symbol->A list->A) (lh_global 0 []) []`; `en:num->A`;
     `\x y. lh_app (k:num->A->bool)
       (lh_app k (lh_app k ((w:lh_symbol->A list->A) (lh_global 4 [1]) []) ((w:lh_symbol->A list->A) (lh_global 0 []) [])) x) y`;
     `\x y. lh_app (k:num->A->bool) (lh_app k ((w:lh_symbol->A list->A) (lh_global 7 []) []) x) y`;
     `(+):num->num->num`; `0`] LH_CODE_TRANSPORT)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_ZA_PROP; LH_ZA_EQ; LH_ZA_SUM; LH_CALL; LH_APPS; LH_EVAL;
                  LH_LEVAL; LH_PUSH; MAP; GSYM (num_CONV `1`)]);;

(* Compile the source proof in the model supplied by uniform soundness.
   The source statement has arity zero, hence any caller gives the same
   typing derivations. No arithmetic correspondence enters this step. *)
let LH_ZA_FROM_TABLE = prove
 (`!k:num->A->bool w. oc_sizes k /\ lh_interpretation k (lh_wr_run [] lh_za_history) w
    ==> !r d. lh_code_holds k (lh_eval k w r d lh_za_prop)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC LH_COMPILE_CLOSED THEN
  MAP_EVERY EXISTS_TAC [`lh_wr_run [] lh_za_history`; `0`; `4`; `lh_za_proof`] THEN
  MP_TAC(SPECL [`0`; `r:num->num`; `\i:num. 0`] LH_BELOW_EQUAL) THEN
  REWRITE_TAC[LH_AGREE_BELOW; CONJUNCT1 LT] THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[th; LH_ZERO_ADD_SOURCE]));;
