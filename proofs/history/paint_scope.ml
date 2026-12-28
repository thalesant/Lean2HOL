let LH_PAINT_ID = prove
 (`!t P g n. lh_painted P g n t t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_PAINTED] THEN MESON_TAC[]);;

let LH_ABSENCE_RENAME = prove
 (`!t r cs. lh_absent cs (lh_rename r t) <=> lh_absent cs t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_RENAME; LH_ABSENT]);;

let LH_PAINT_ABSENT = prove
 (`!t P g n u cs.
    lh_painted P g n t u /\ lh_absent cs t /\ (!p. P p ==> ~lh_absent cs p)
    ==> u = t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_PAINTED] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[LH_WEAKEN; LH_ABSENCE_RENAME];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_ABSENT]) THEN ASM_MESON_TAC[]);;

let LH_PAINT_RENAME = prove
 (`!t P g n u r m.
    lh_painted P g n t u /\ (!i. r (n + i) = m + i)
    ==> lh_painted P g m (lh_rename r t) (lh_rename r u)`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_PAINTED; LH_RENAME] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_RENAME] THENL
   [DISJ1_TAC THEN EXISTS_TAC `p:lh_term` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(AP_TERM `lh_rename r` (ASSUME `lh_apply a0 a1 = lh_weaken n p`)) THEN
    ASM_REWRITE_TAC[LH_RENAME; LH_WEAKEN; LH_RENAME_COMPOSE; o_DEF];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  (SUBGOAL_THEN `!i. lh_rup r (SUC n + i) = SUC m + i` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[ADD_CLAUSES; LH_RUP]; ASM_MESON_TAC[]]));;
