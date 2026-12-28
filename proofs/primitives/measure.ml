(* The bound decreases on every call. There is no legal input
   at the initial bound zero. *)
let LH_FIRST_MEASURE = prove
 (`!step:(num->num->num)->num->num->num f.
    (!x y g. (!u v. u < x ==> g u v = f u v) ==> step g x y = f x y)
    ==> !x y. lh_iteration (\m n. 0) (\i g. step g) (SUC x) x y = f x y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!k x y. x < k ==>
     lh_iteration (\m n. 0) (\i g. (step:(num->num->num)->num->num->num) g) k x y = (f:num->num->num) x y`
    (fun th -> MESON_TAC[th; LT]) THEN
  INDUCT_TAC THEN REWRITE_TAC[CONJUNCT1 LT; LH_LOOP_CLAUSES] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if length(fst(strip_forall(concl th))) = 3 then MATCH_MP_TAC th else failwith "step") THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let LH_GCD_EUCLID = prove
 (`!x y. gcd(x,y) = gcd(y MOD x,x)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`x:num`;`y DIV x`;`y MOD x`]
    (NUMBER_RULE `!x q r. gcd(x,q*x+r) = gcd(r,x)`)) THEN REWRITE_TAC[DIVISION_SIMP]);;

let LH_GCD_ALL = prove
 (`!x y. lh_gcd_body x y = gcd(x,y)`,
  REWRITE_TAC[LH_GCD_BODY; LH_NATIVE; LH_ROLE_DISTINCT; LH_AT_NUM; LH_CASE_NUM] THEN
  MP_TAC(ISPECL [`\g:num->num->num m n. if m = 0 then n else g (n MOD m) m`;
     `\x y. gcd(x,y)`] LH_FIRST_MEASURE) THEN BETA_TAC THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[NUMBER_RULE `!y. gcd(0,y) = y`; MOD_LT_EQ] THEN
  CONV_TAC SYM_CONV THEN MATCH_ACCEPT_TAC LH_GCD_EUCLID);;

let LH_DIGITWISE = new_definition
 `lh_digitwise f m n = binarysum {i | f (i IN bitset m) (i IN bitset n)}`;;

let LH_DIGIT_READ = prove
 (`!f. ~f F F ==>
    !m n i. (i IN bitset (lh_digitwise f m n) <=> f (i IN bitset m) (i IN bitset n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_DIGITWISE] THEN
  SUBGOAL_THEN `FINITE {i | f (i IN bitset m) (i IN bitset n)}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `bitset m UNION bitset n` THEN
    REWRITE_TAC[FINITE_UNION; FINITE_BITSET; SUBSET; IN_ELIM_THM; IN_UNION] THEN
    X_GEN_TAC `j:num` THEN ASM_CASES_TAC `j IN bitset m` THEN
    ASM_CASES_TAC `j IN bitset n` THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[BITSET_BINARYSUM; IN_ELIM_THM]]);;

let LH_LOW_DIGIT = prove
 (`(!m. 0 IN bitset m <=> m MOD 2 = 1) /\
   (!m i. SUC i IN bitset m <=> i IN bitset (m DIV 2))`,
  REWRITE_TAC[bitset; IN_ELIM_THM; EXP; DIV_1; DIV_DIV; ODD_MOD]);;

let LH_DIGIT_STEP = prove
 (`!f. ~f F F ==> !m n.
    lh_digitwise f m n =
    2 * lh_digitwise f (m DIV 2) (n DIV 2) +
          (if f (m MOD 2 = 1) (n MOD 2 = 1) then 1 else 0)`,
  GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP LH_DIGIT_READ) THEN
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM BITSET_EQ] THEN COND_CASES_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; BITSET_STEP; EXTENSION; IN_INSERT; IN_IMAGE] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[NOT_SUC; SUC_INJ; UNWIND_THM1; UNWIND_THM2;
     MESON[NOT_SUC] `~(0 = SUC n)`] THEN ASM_REWRITE_TAC[LH_LOW_DIGIT; NOT_SUC; MESON[NOT_SUC] `~(0 = SUC n)`]);;

let LH_DIGIT_ZERO = prove
 (`!f. ~f F F ==>
   (!n. lh_digitwise f 0 n = if f F T then n else 0) /\
   (!m. lh_digitwise f m 0 = if f T F then m else 0)`,
  GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_DIGIT_READ) THEN
  CONJ_TAC THEN GEN_TAC THEN ONCE_REWRITE_TAC[GSYM BITSET_EQ] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[EXTENSION; BITSET_0; NOT_IN_EMPTY] THEN
  X_GEN_TAC `j:num` THEN ASM_CASES_TAC `j IN bitset n` THEN ASM_CASES_TAC `j IN bitset m` THEN ASM_REWRITE_TAC[]);;
