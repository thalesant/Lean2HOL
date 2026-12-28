let LH_SCAN_DOMAIN = new_definition
 `lh_scan_domain e old p q hits m keys r n t <=>
    lh_scope (n + SND p) t /\ lh_uscope m t /\ lh_reads keys r t /\
    lh_visits_in e old p q hits n t`;;

let LH_SCAN_APPLICATION = prove
 (`!e old p q hits m keys r n t x.
    lh_scan_domain e old p q hits m keys r n (lh_apply t x)
    ==> lh_scan_domain e old p q hits m keys r n t /\
        lh_scan_domain e old p q hits m keys r n x`,
  REWRITE_TAC[LH_SCAN_DOMAIN; LH_SCOPE; LH_USCOPE; LH_PARAMS; IN_UNION; LH_READS] THEN
  MESON_TAC[LH_VISITS_APPLY]);;

let LH_SCAN_BINDERS = prove
 (`(!e old p q hits m keys r n t x.
    lh_scan_domain e old p q hits m keys r n (lh_lam_tm t x)
    ==> lh_scan_domain e old p q hits m keys r n t /\
        lh_scan_domain e old p q hits m keys r (SUC n) x) /\
   (!e old p q hits m keys r n t x.
    lh_scan_domain e old p q hits m keys r n (lh_pi_tm t x)
    ==> lh_scan_domain e old p q hits m keys r n t /\
        lh_scan_domain e old p q hits m keys r (SUC n) x) /\
   (!e old p q hits m keys r n t x b.
    lh_scan_domain e old p q hits m keys r n (lh_let t x b)
    ==> lh_scan_domain e old p q hits m keys r n t /\
        lh_scan_domain e old p q hits m keys r n x /\
        lh_scan_domain e old p q hits m keys r (SUC n) b) /\
   (!e old p q hits m keys r n c i t.
    lh_scan_domain e old p q hits m keys r n (lh_proj_tm c i t)
    ==> lh_scan_domain e old p q hits m keys r n t)`,
  REWRITE_TAC[LH_SCAN_DOMAIN; LH_SCOPE; LH_USCOPE; LH_PARAMS; IN_UNION; LH_READS;
    LH_VISITS_IN; LH_WALK; LET_DEF; LET_END_DEF; LH_PAIR_WALK; FST; MEM_APPEND;
    ADD_CLAUSES] THEN MESON_TAC[]);;

let LH_PLACE_APPLY = prove
 (`!e old p q hits m keys r A C P g fs ps ks n t x.
    let U = lh_scanned_term e old p q and D = lh_scan_domain e old p q hits m keys r in
    let mask = \j a. C j a \/ ?B. lh_appears e old p q j a B in
    let paint = lh_paint_scan A mask U g in
    lh_discovery e old p q fs ps ks hits /\
    (!j a. D j a /\ A j a ==> lh_painted P g j (U j a) (lh_const_tm g [])) /\
    (D n t ==> lh_painted P g n (U n t) (paint n t)) /\
    (D n x ==> lh_painted P g n (U n x) (paint n x)) /\ D n (lh_apply t x)
    ==> lh_painted P g n (U n (lh_apply t x)) (paint n (lh_apply t x))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV) [LH_PAINT_SCAN] THEN BETA_TAC THEN
  COND_CASES_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THENL [REWRITE_TAC[LH_PAINT_ID]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_scanned_term e old p q n (lh_apply t x) =
    lh_apply (lh_scanned_term e old p q n t) (lh_scanned_term e old p q n x)` SUBST1_TAC THENL
   [REWRITE_TAC[LH_SCANNED_TERM] THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SCAN_AT_NODE) THEN
    MAP_EVERY EXISTS_TAC [`fs:lh_family list`;`ps:lh_entry list`;`ks:lh_instance list`;
      `hits:lh_hit list`] THEN ASM_MESON_TAC[LH_SCAN_DOMAIN; LH_VISITS_IN];
    REWRITE_TAC[LH_PAINTED] THEN DISJ2_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_SCAN_APPLICATION) THEN ASM_MESON_TAC[]]);;

let LH_PLACE_PAINT = prove
 (`!e old p q hits m keys r A C P g fs ps ks.
    let U = lh_scanned_term e old p q and D = lh_scan_domain e old p q hits m keys r in
    let mask = \j a. C j a \/ ?B. lh_appears e old p q j a B in
    lh_discovery e old p q fs ps ks hits /\
    (!j a. D j a /\ A j a ==> lh_painted P g j (U j a) (lh_const_tm g []))
    ==> !t n. D n t ==> lh_painted P g n (U n t) (lh_paint_scan A mask U g n t)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_TERM_INDUCT THEN REPEAT CONJ_TAC THENL
   [ALL_TAC; ALL_TAC; ALL_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PLACE_APPLY) THEN
    MAP_EVERY EXISTS_TAC [`hits:lh_hit list`;`m:num`;`keys:lh_symbol->bool`;`r:num->num`;
      `fs:lh_family list`;`ps:lh_entry list`;`ks:lh_instance list`] THEN ASM_SIMP_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  REWRITE_TAC[LH_SCANNED_TERM; LH_WALK_CONST] THEN
  REWRITE_TAC[LH_WALK; LH_PAIR_WALK; LET_DEF; LET_END_DEF; SND; LH_APPS; LH_PAINT_SCAN; LH_PAINTED] THEN
  REPEAT STRIP_TAC THEN
  FIRST (map (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) (CONJUNCTS LH_SCAN_BINDERS)) THEN
  ASM_MESON_TAC[]);;
