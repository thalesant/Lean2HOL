let LH_BIT_ITER = prove
 (`!f. ~f F F ==> !x y.
    lh_iteration (\m n. 0) (\i prev m n.
      if m = 0 then (if f F T then n else 0) else
      if n = 0 then (if f T F then m else 0) else
      (prev (m DIV 2) (n DIV 2) + prev (m DIV 2) (n DIV 2)) +
        (if f (m MOD 2 = 1) (n MOD 2 = 1) then 1 else 0)) (SUC x) x y =
      lh_digitwise f x y`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
    [`\prev:num->num->num m n.
      if m = 0 then (if f F T then n else 0) else
      if n = 0 then (if f T F then m else 0) else
      (prev (m DIV 2) (n DIV 2) + prev (m DIV 2) (n DIV 2)) +
        (if f (m MOD 2 = 1) (n MOD 2 = 1) then 1 else 0)`;
     `lh_digitwise f`] LH_FIRST_MEASURE) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `x = 0` THEN ASM_SIMP_TAC[LH_DIGIT_ZERO] THEN
  ASM_CASES_TAC `y = 0` THEN ASM_SIMP_TAC[LH_DIGIT_ZERO] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(x = 0) ==> x DIV 2 < x`; ARITH_RULE `x+x = 2*x`] THEN
  CONV_TAC SYM_CONV THEN FIRST_ASSUM (MATCH_ACCEPT_TAC o MATCH_MP LH_DIGIT_STEP));;

let LH_LOW_BRANCHES = prove
 (`!m n.
    (if m MOD 2 = 0 then 0 else n MOD 2) =
      (if m MOD 2 = 1 /\ n MOD 2 = 1 then 1 else 0) /\
    (if m MOD 2 = 0 then n MOD 2 else 1) =
      (if m MOD 2 = 1 \/ n MOD 2 = 1 then 1 else 0) /\
    (if m MOD 2 = 0 then n MOD 2 else if n MOD 2 = 0 then 1 else 0) =
      (if ~(m MOD 2 = 1 <=> n MOD 2 = 1) then 1 else 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MOD_2_CASES] THEN
  ASM_CASES_TAC `EVEN m` THEN ASM_CASES_TAC `EVEN n` THEN ASM_REWRITE_TAC[ARITH]);;

let LH_LAND_ALL = prove
 (`!x y. lh_land_body x y = binarysum (bitset x INTER bitset y)`,
  MP_TAC(ISPEC `\a b. a /\ b` LH_BIT_ITER) THEN
  REWRITE_TAC[LH_LAND_BODY; LH_AT_NUM; LH_CASE_NUM; LH_NATIVE; LH_ROLE_DISTINCT;
              LH_LOW_BRANCHES; LH_DIGITWISE; INTER]);;

let LH_LOR_ALL = prove
 (`!x y. lh_lor_body x y = binarysum (bitset x UNION bitset y)`,
  MP_TAC(ISPEC `\a b. a \/ b` LH_BIT_ITER) THEN
  REWRITE_TAC[LH_LOR_BODY; LH_AT_NUM; LH_CASE_NUM; LH_NATIVE; LH_ROLE_DISTINCT;
              LH_LOW_BRANCHES; LH_DIGITWISE; UNION]);;

let LH_XOR_ALL = prove
 (`!x y. lh_xor_body x y =
          binarysum ((bitset x DIFF bitset y) UNION (bitset y DIFF bitset x))`,
  MP_TAC(ISPEC `\a b. ~(a <=> b)` LH_BIT_ITER) THEN
  REWRITE_TAC[LH_XOR_BODY; LH_AT_NUM; LH_CASE_NUM; LH_NATIVE; LH_ROLE_DISTINCT;
    LH_LOW_BRANCHES; LH_DIGITWISE;
    SET_RULE `((s:num->bool) DIFF t) UNION (t DIFF s) = {x | ~(x IN s <=> x IN t)}`]);;
