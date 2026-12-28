(* Replacing a written prefix with a private family call can erase
   dependencies on intervening binders but cannot introduce any. *)
let LH_SPINE_USES = prove
 (`!xs t i. lh_uses i (lh_apps t xs) <=> lh_uses i t \/ ?x. MEM x xs /\ lh_uses i x`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_APPS; LH_USES; MEM] THEN MESON_TAC[]);;

let LH_AFTER_MEMBER = prove
 (`!xs:A list n t. MEM t (lh_after n xs) ==> MEM t xs`,
  REWRITE_TAC[LH_AFTER; MEM_EXISTS_EL; LENGTH_LIST_OF_SEQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `n + i:num` THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN ASM_ARITH_TAC);;

let LH_MEM_REVERSE = prove
 (`!xs:A list x. MEM x (REVERSE xs) <=> MEM x xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[REVERSE; MEM_APPEND; MEM] THEN MESON_TAC[]);;

let LH_VARS_BELOW = prove
 (`!n d i t. i < d /\ MEM t (lh_vars n d) ==> ~lh_uses i t`,
  REWRITE_TAC[LH_VARS; LH_MEM_REVERSE] THEN REWRITE_TAC[MEM_EXISTS_EL; LENGTH_LIST_OF_SEQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ; LH_USES] THEN ASM_ARITH_TAC);;

let LH_VISIT_BELOW = prove
 (`!e s p q d f us xs ys i.
    i < d /\ lh_uses i (SND (lh_visit e s p q d f us xs ys)) ==>
    ?t. MEM t ys /\ lh_uses i t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_VISIT; LET_DEF; LET_END_DEF] THEN COND_CASES_TAC THEN
  REWRITE_TAC[SND; LH_CALL; LH_SPINE_USES; LH_USES; MEM_APPEND] THEN
  MESON_TAC[LH_VARS_BELOW; LH_AFTER_MEMBER]);;

let LH_WALK_BELOW = prove
 (`!a e s p q d xs ys i.
    i < d /\ lh_uses i (SND (lh_walk e s p q d xs ys a))
    ==> lh_uses i a \/ ?t. MEM t ys /\ lh_uses i t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  REWRITE_TAC[LH_WALK; LH_PAIR_WALK; LET_DEF; LET_END_DEF; SND; LH_SPINE_USES; LH_USES] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_MESON_TAC[LH_VISIT_BELOW; LT_SUC; MEM]);;

let LH_VARS_SCOPE = prove
 (`!n d. ALL (lh_scope (d + n)) (lh_vars n d)`,
  REWRITE_TAC[GSYM ALL_MEM; LH_VARS; LH_MEM_REVERSE] THEN
  REWRITE_TAC[MEM_EXISTS_EL; LENGTH_LIST_OF_SEQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ; LH_SCOPE] THEN ASM_ARITH_TAC);;

let LH_VISIT_SCOPE = prove
 (`!e s ls m q d f us xs ys.
    ALL (lh_scope (d + m)) ys ==>
    lh_scope (d + m) (SND (lh_visit e s (ls,m) q d f us xs ys))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_VISIT; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[SND; LH_CALL; LH_APPS_SCOPE; LH_SCOPE;
    ALL_APPEND; LH_VARS_SCOPE; GSYM ALL_MEM] THEN MESON_TAC[LH_AFTER_MEMBER]);;

let LH_WALK_SCOPE = prove
 (`!a e s ls m q d xs ys.
    lh_scope (d + m) a /\ ALL (lh_scope (d + m)) ys ==>
    lh_scope (d + m) (SND (lh_walk e s (ls,m) q d xs ys a))`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  REWRITE_TAC[LH_WALK; LH_PAIR_WALK; LET_DEF; LET_END_DEF; SND; LH_APPS_SCOPE; LH_SCOPE] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ALL; LH_VISIT_SCOPE; GSYM (CONJUNCT2 ADD)]);;

let LH_EXPANDED_CUT = prove
 (`!n m s q t b e names ls ren.
    lh_scope (n + m) t /\ lh_sub (ITER n lh_lift s) (lh_inst q t) = lh_weaken n b
    ==> ?p. lh_scope m p /\
            SND (lh_walk e names (ls,m) ren n [] [] t) = lh_weaken n p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_LOWER_SCOPED THEN
  ASM_SIMP_TAC[LH_WALK_SCOPE; ALL] THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_WALK_BELOW o CONJ (ASSUME `i < n:num`)) THEN
  REWRITE_TAC[MEM] THEN FIRST_ASSUM(MP_TAC o SPEC `i:num` o MATCH_MP LH_CUT_REFLECT) THEN
  ASM_MESON_TAC[NOT_LT]);;

(* The hit certificate supplies the weakening equation. Alignment of
   this particular written application with that hit is a separate duty. *)
let LH_HIT_WEAKEN = prove
 (`!ps fs us qs f n xs.
    lh_good_hit ps (lh_found (lh_nested fs us qs) f n xs)
    ==> lh_call f us xs = lh_weaken n (lh_call f us qs)`,
  REWRITE_TAC[LH_GOOD_HIT; injectivity "lh_hit"; injectivity "lh_instance"] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_CALL; LH_WEAKEN; LH_APPS_RENAME; LH_RENAME] THEN
  ASM_MESON_TAC[LH_WEAKEN]);;

let LH_ALIGNED_CUT = prove
 (`!ps fs us qs f n xs t m s q names e old ls ren.
    lh_good_hit ps (lh_found (lh_nested fs us qs) f n xs) /\
    lh_scope (n + m) t /\
    lh_sub (ITER n lh_lift s) (lh_inst q t) = lh_call f us xs /\
    ~lh_from_args names s (lh_call f us qs)
    ==> ~lh_absent names (lh_inst q t) /\
        (?p. lh_scope m p /\ t = lh_weaken n p /\
             lh_sub s (lh_inst q p) = lh_call f us qs) /\
        (?u. lh_scope m u /\
             SND (lh_walk e old (ls,m) ren n [] [] t) = lh_weaken n u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_HIT_WEAKEN) THEN
  SUBGOAL_THEN `lh_sub (ITER n lh_lift s) (lh_inst q t) =
                lh_weaken n (lh_call f us qs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_CUT_INHERITED];
    ASM_MESON_TAC[LH_CUT_SCOPE];
    ASM_MESON_TAC[LH_EXPANDED_CUT]]);;
