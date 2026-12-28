let LH_WALK_PREFIX_ALL = prove
 (`!P e s p q n t args.
    ALL P (FST (lh_walk e s p q n [] [] (lh_apps t args)))
    ==> ALL P (FST (lh_walk e s p q n [] [] t))`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[LH_WALK_PREFIX_HITS]);;

let LH_READS_APPS = prove
 (`!xs keys r t. lh_reads keys r (lh_apps t xs) <=>
    lh_reads keys r t /\ ALL (lh_reads keys r) xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_APPS; LH_READS; ALL] THEN MESON_TAC[]);;

(* Use a total shifted assignment to evaluate the isolated cut. No
   inhabitant of the intervening field types is needed. *)
let LH_CUT_EVAL = prove
 (`!k:num->A->bool w r d e names p ren n t args a u.
    ALL (lh_hit_value k w r d p ren) (FST (lh_walk e names p ren n [] [] (lh_apps t args))) /\
    t = lh_weaken n a /\ SND (lh_walk e names p ren n [] [] t) = lh_weaken n u
    ==> lh_eval k w r d u = lh_eval k w r d a`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP LH_WALK_PREFIX_ALL)
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`d:num->A`; `t:lh_term`; `k:num->A->bool`; `w:lh_symbol->A list->A`;
    `r:num->num`; `e:lh_item list`; `names:num list`; `p:lh_level list#num`;
    `ren:lh_instance->num->num`; `n:num`; `\i. (d:num->A) (i - n)`;
    `[]:lh_term list`; `[]:lh_term list`] LH_WALK_EVAL) THEN
  SUBGOAL_THEN `(\i. (d:num->A) (i - n)) o (\i. n + i) = d` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ADD_SUB2]; ALL_TAC] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MAP; LH_SHIFTED] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MP_TAC o REWRITE_RULE[LH_APPS;
      ASSUME `SND (lh_walk e names p ren n [] [] t) = lh_weaken n u`]) THEN
    ASM_REWRITE_TAC[LH_WEAKEN; LH_EVAL_RENAME]]);;

(* Cross the two public interpretations only on symbols read by
   the written term. Private names may overlap numerically. *)
let LH_CUT_VALUE = prove
 (`!k:num->A->bool w v r d q s keys e names p ren n t args a u b.
    let level = lh_leval r o q and base = lh_eval k v r d o s in
    lh_agrees keys w v /\ lh_reads keys level (lh_apps t args) /\
    ALL (lh_hit_value k w level base p ren)
        (FST (lh_walk e names p ren n [] [] (lh_apps t args))) /\
    t = lh_weaken n a /\ SND (lh_walk e names p ren n [] [] t) = lh_weaken n u /\
    lh_sub s (lh_inst q a) = b
    ==> lh_eval k w level base u = lh_eval k v r d b`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_READS_APPS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_reads keys (lh_leval r o q) a` ASSUME_TAC THENL
   [UNDISCH_TAC `lh_reads keys (lh_leval r o q) t` THEN
    ASM_REWRITE_TAC[LH_WEAKEN; LH_READS_RENAME]; ALL_TAC] THEN
  SUBST1_TAC(SYM(ASSUME `lh_sub s (lh_inst q a) = b`)) THEN
  REWRITE_TAC[LH_EVAL_SUB; LH_EVAL_INST] THEN
  TRANS_TAC EQ_TRANS `lh_eval (k:num->A->bool) w (lh_leval r o q) (lh_eval k v r d o s) a` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_CUT_EVAL THEN MAP_EVERY EXISTS_TAC
     [`e:lh_item list`; `names:num list`; `p:lh_level list#num`;
      `ren:lh_instance->num->num`; `n:num`; `t:lh_term`; `args:lh_term list`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_MESON_TAC[LH_EVAL_AGREE]]);;
