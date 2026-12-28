(* Substitution may duplicate or delete a painted argument. No variable
   of a selected prefix may come from the part being substituted. *)
let LH_PAINT_LIFT = prove
 (`!P g n s t m.
     (!i. lh_painted P g m (s i) (t i)) /\ (!i. s (n+i) = lh_var (m+i))
     ==> (!i. lh_painted P g (SUC m) (lh_lift s i) (lh_lift t i)) /\
         (!i. lh_lift s (SUC n+i) = lh_var (SUC m+i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[LH_LIFT_CLAUSES; LH_PAINT_ID] THEN
    MATCH_MP_TAC LH_PAINT_RENAME THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[ADD_CLAUSES];
    ASM_REWRITE_TAC[ADD_CLAUSES; LH_LIFT_CLAUSES; LH_RENAME]]);;

let LH_PAINT_SUB = prove
 (`!a P g n b s t m.
    lh_painted P g n a b /\ (!i. lh_painted P g m (s i) (t i)) /\
    (!i. s (n+i) = lh_var (m+i))
    ==> lh_painted P g m (lh_sub s a) (lh_sub t b)`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_PAINTED; LH_SUB] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_SUB] THENL
   [DISJ1_TAC THEN EXISTS_TAC `p:lh_term` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(AP_TERM `lh_sub s` (ASSUME `lh_apply a0 a1 = lh_weaken n p`)) THEN
    ASM_REWRITE_TAC[LH_SUB; LH_WEAKEN; LH_SUB_RENAME; o_DEF] THEN
    REWRITE_TAC[LH_RENAME_AS_SUB; o_DEF];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`P:lh_term->bool`;`g:num`;`n:num`;`s:num->lh_term`;`t:num->lh_term`;
    `m:num`] LH_PAINT_LIFT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[]);;

let LH_PAINT_PLUG = prove
 (`!P g n b b' a a'.
     lh_painted P g (SUC n) b b' /\ lh_painted P g n a a'
     ==> lh_painted P g n (lh_plug a b) (lh_plug a' b')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_PLUG] THEN MATCH_MP_TAC LH_PAINT_SUB THEN
  EXISTS_TAC `SUC n` THEN ASM_REWRITE_TAC[ADD_CLAUSES; LH_PUSH] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[LH_PUSH; LH_PAINT_ID]);;
