(* Agreement about private constants is required at the parameter
   application, before any indices have been supplied. *)
let LH_SHIFTED = new_definition
 `lh_shifted (d:num->A) n u <=> u o (\i. n + i) = d`;;

let LH_SHIFTED_PUSH = prove
 (`!d:num->A n u x. lh_shifted d n u ==> lh_shifted d (SUC n) (lh_push x u)`,
  SIMP_TAC[LH_SHIFTED; FUN_EQ_THM; o_THM; ADD; LH_PUSH]);;

let LH_SHIFTED_ARGS = prove
 (`!k:num->A->bool w r d n u xs.
    lh_shifted d n u ==> MAP (lh_eval k w r u) (MAP (lh_weaken n) xs) =
                          MAP (lh_eval k w r d) xs`,
  REWRITE_TAC[LH_SHIFTED; GSYM MAP_o; LH_WEAKEN] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM; o_THM; LH_EVAL_RENAME] THEN ASM_REWRITE_TAC[]);;

let LH_SHIFTED_VARS = prove
 (`!k:num->A->bool w r d n u l.
    lh_shifted d n u ==> MAP (lh_eval k w r u) (lh_vars l n) =
                          MAP (lh_eval k w r d) (lh_vars l 0)`,
  REWRITE_TAC[LH_SHIFTED; LH_VARS; GSYM MAP_REVERSE; ADD_CLAUSES] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN GEN_REWRITE_TAC I [LIST_EQ] THEN
  REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN
  ASM_SIMP_TAC[EL_MAP; EL_LIST_OF_SEQ; LENGTH_LIST_OF_SEQ; LH_EVAL] THEN
  ASM_MESON_TAC[FUN_EQ_THM; o_THM]);;

let LH_HIT_VALUE = new_recursive_definition LH_HIT_RECURSION
 `!k:num->A->bool w r d p q key f n xs.
    lh_hit_value k w r d p q (lh_found key f n xs) <=>
    !u us. lh_shifted d n u /\ (?fs qs. key = lh_nested fs us qs) ==>
      lh_eval k w r u (lh_call (q key f) (FST p) (lh_vars (SND p) n)) =
      lh_eval k w r u (lh_call f us xs)`;;

let LH_HIT_VALUE_AT = prove
 (`!k:num->A->bool w r d p q ps t.
    lh_good_hit ps t /\
    (!fs us qs f n xs. t = lh_found (lh_nested fs us qs) f n xs ==>
      lh_eval k w r d (lh_call (q (lh_nested fs us qs) f) (FST p) (lh_vars (SND p) 0)) =
      lh_eval k w r d (lh_call f us qs))
    ==> lh_hit_value k w r d p q t`,
  REWRITE_TAC[LH_GOOD_HIT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_HIT_VALUE; injectivity "lh_instance"] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_RUN_CALL] THEN
  SUBGOAL_THEN `MAP (lh_eval (k:num->A->bool) w r u) (lh_vars (SND (p:lh_level list#num)) d') =
                MAP (lh_eval k w r d) (lh_vars (SND p) 0)` SUBST1_TAC THENL
   [ASM_MESON_TAC[LH_SHIFTED_VARS]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_RUN_CALL]) THEN
  ASM_MESON_TAC[LH_SHIFTED_ARGS]);;

let LH_VISIT_EVAL = prove
 (`!k:num->A->bool w r d e s p q n u f us xs ys.
    lh_shifted d n u /\ ALL (lh_hit_value k w r d p q) (FST (lh_visit e s p q n f us xs ys)) /\
    MAP (lh_eval k w r u) ys = MAP (lh_eval k w r u) xs
    ==> lh_eval k w r u (SND (lh_visit e s p q n f us xs ys)) =
        lh_eval k w r u (lh_call f us xs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_VISIT; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[ALL; LH_HIT_VALUE; LH_RUN_CALL; MAP_APPEND;
    LH_RUN_APPEND; LH_AFTER_MAP] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:num->A`;`us:lh_level list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM LH_RUN_APPEND; GSYM LH_AFTER_MAP; GSYM MAP_APPEND] THEN
  ASM_SIMP_TAC[LH_PREFIX_SPLIT]);;

let LH_WALK_EVAL = prove
 (`!d:num->A. !t k:num->A->bool w r e s p q n u xs ys.
    lh_shifted d n u /\ ALL (lh_hit_value k w r d p q) (FST (lh_walk e s p q n xs ys t)) /\
    MAP (lh_eval k w r u) ys = MAP (lh_eval k w r u) xs
    ==> lh_eval k w r u (SND (lh_walk e s p q n xs ys t)) =
        lh_eval k w r u (lh_apps t xs)`,
  GEN_TAC THEN MATCH_MP_TAC LH_TERM_INDUCT THEN
  REWRITE_TAC[LH_WALK; LH_PAIR_WALK; LET_DEF; LET_END_DEF; ALL; ALL_APPEND] THEN
  REPEAT STRIP_TAC THENL
   [ALL_TAC; ALL_TAC;
    REWRITE_TAC[GSYM LH_CALL] THEN MATCH_MP_TAC LH_VISIT_EVAL THEN
    EXISTS_TAC `d:num->A` THEN ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[GSYM (CONJUNCT2 LH_APPS)] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[MAP; CONS_11] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM (CONJUNCT1 LH_APPS)] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[MAP];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_RUN_APPS; LH_RUN_ARGS; LH_EVAL; LH_SHIFTED_PUSH; MAP; LH_APPS]);;

(* Consume one field at a time. The two continuations can, for example,
   return the list of result indices in two different environments. *)
let LH_PARALLEL = new_recursive_definition list_RECURSION
 `(!k:num->A->bool w r d bs w' r' u f:(num->A)->B g.
    lh_parallel k w r d [] w' r' u bs f g <=> bs = [] /\ f d = g u) /\
  (!k w r d z zs w' r' u bs f g.
    lh_parallel k w r d (CONS z zs) w' r' u bs f g <=>
    ?a b ts. z = lh_assume a /\ bs = CONS (lh_assume b) ts /\
      lh_eval k w r d a = lh_eval k w' r' u b /\
      (!x. x IN lh_el k (lh_eval k w r d a) ==>
        lh_parallel k w r (lh_push x d) zs w' r' (lh_push x u) ts f g))`;;

let LH_PARALLEL_CONS = prove
 (`!k:num->A->bool w r d a zs w' r' u b ts f:(num->A)->B g.
    lh_parallel k w r d (CONS (lh_assume a) zs) w' r' u (CONS (lh_assume b) ts) f g <=>
    lh_eval k w r d a = lh_eval k w' r' u b /\
    (!x. x IN lh_el k (lh_eval k w r d a) ==>
      lh_parallel k w r (lh_push x d) zs w' r' (lh_push x u) ts f g)`,
  REWRITE_TAC[LH_PARALLEL; LH_ENTRY_INJ; CONS_11] THEN MESON_TAC[]);;

let LH_PARALLEL_WALK = prove
 (`!zs k:num->A->bool w r d w' r' u bs f:(num->A)->B g ys z.
    lh_parallel k w r d zs w' r' u bs f g ==>
    ((?e. lh_walk_fields k w r d zs ys e /\ f e = z) <=>
     (?e. lh_walk_fields k w' r' u bs ys e /\ g e = z))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LH_PARALLEL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[LH_WALK_FIELDS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_PARALLEL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_WALK_FIELDS; LH_ENTRY_INJ] THEN ASM_MESON_TAC[]);;

let LH_PARALLEL_CURRY = prove
 (`!zs k:num->A->bool w r d w' r' u bs f g.
    lh_parallel k w r d zs w' r' u bs f g ==>
    lh_curry_telescope k w r d zs f = lh_curry_telescope k w' r' u bs g`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PARALLEL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_CURRY_TELESCOPE_STEP; CONJUNCT1 LH_CURRY_TELESCOPE] THEN
  MATCH_MP_TAC LH_LAM_CONG THEN ASM_MESON_TAC[]);;

let LH_WALK_FIELD_DOMAINS = prove
 (`!zs k:num->A->bool w r d e s p q n u bs f:(num->A)->B.
    lh_binders zs /\ lh_binders bs /\ LENGTH bs = LENGTH zs /\ lh_shifted d n u /\
    ALL (lh_hit_value k w r d p q)
        (FST (lh_walk e s p q n [] [] (lh_close zs (lh_sort_tm lh_zero)))) /\
    lh_close bs (lh_sort_tm lh_zero) =
       SND (lh_walk e s p q n [] [] (lh_close zs (lh_sort_tm lh_zero)))
    ==> lh_parallel k w r u zs w r u bs f f`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[LENGTH; LENGTH_EQ_NIL; LH_PARALLEL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `bs:lh_entry list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `z:lh_entry` (X_CHOOSE_THEN `ts:lh_entry list` SUBST1_TAC))) THEN
  REWRITE_TAC[LENGTH; NOT_SUC; SUC_INJ; LH_BINDERS; ALL] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
     then SUBST_ALL_TAC th else failwith "entry")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_CLOSE; ITLIST; LH_BIND; LH_WALK; LH_PAIR_WALK;
    LH_APPS; ALL_APPEND; LH_TERM_INJ]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM LH_CLOSE]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  REWRITE_TAC[LH_PARALLEL_CONS] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM (CONJUNCT1 LH_APPS)] THEN
    MATCH_MP_TAC LH_WALK_EVAL THEN EXISTS_TAC `d:num->A` THEN ASM_REWRITE_TAC[MAP] THEN
    ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`d:num->A`;`e:lh_item list`;`s:num list`;`p:lh_level list#num`;
      `q:lh_instance->num->num`;`SUC n`] THEN
    ASM_SIMP_TAC[LH_BINDERS; LH_SHIFTED_PUSH] THEN ASM_MESON_TAC[]]);;

let LH_SPECIAL_DOMAINS = prove
 (`!zs k:num->A->bool w r d s l js.
    lh_binders zs ==>
    lh_parallel k w (lh_leval r o l) (lh_eval k w r d o s) zs
      w r d (lh_tsub s (lh_tinst l zs))
      (\u. MAP (lh_eval k w (lh_leval r o l) u) js)
      (\u. MAP (lh_eval k w r u)
        (MAP (lh_sub (ITER (LENGTH zs) lh_lift s) o lh_inst l) js))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LH_PARALLEL; LH_TINST; LH_TMAP; MAP; LH_TSUB; LENGTH; ITER_ALT] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM MAP_o] THEN MATCH_MP_TAC MAP_EQ THEN
    REWRITE_TAC[GSYM ALL_MEM; o_THM; LH_EVAL_SUB; LH_EVAL_INST]; ALL_TAC] THEN
  REWRITE_TAC[LH_BINDERS; ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_TINST; LH_TMAP; MAP; LH_EMAP; LH_TSUB; LH_PARALLEL_CONS;
    GSYM LH_INST; LH_EVAL_SUB; LH_EVAL_INST; LENGTH; ITER_ALT] THEN
  REWRITE_TAC[GSYM (REWRITE_RULE[LH_TMAP; GSYM LH_INST] LH_TINST)] THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM LH_EVAL_LIFT] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[LH_BINDERS]);;

let LH_PARALLEL_TRANS = prove
 (`!zs k:num->A->bool w r d w' r' u bs w'' r'' v ts f:(num->A)->B g h.
    lh_parallel k w r d zs w' r' u bs f g /\
    lh_parallel k w' r' u bs w'' r'' v ts g h
    ==> lh_parallel k w r d zs w'' r'' v ts f h`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LH_PARALLEL] THEN STRIP_TAC THEN
    ASM_MESON_TAC[LH_PARALLEL];
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
      (STRIP_ASSUME_TAC o REWRITE_RULE[LH_PARALLEL]) MP_TAC) THEN
    ASM_REWRITE_TAC[LH_PARALLEL; CONS_11; LH_ENTRY_INJ] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[LH_ENTRY_INJ; CONS_11] THEN ASM_MESON_TAC[]]);;

let LH_EXPANDED_DOMAINS = prove
 (`!zs k:num->A->bool w r d e s p q rename j ps js b.
    lh_binders zs /\ lh_binders (lh_fields b) /\
    lh_expand_ctor e s p q rename (lh_con j ps zs js) b /\
    ALL (lh_hit_value k w r d p q)
        (FST (lh_walk e s p q 0 [] [] (lh_close zs (lh_sort_tm lh_zero))))
    ==> lh_parallel k w r d zs w r d (lh_fields b)
          (\u. MAP (lh_eval k w r u) js)
          (\u. MAP (lh_eval k w r u) (lh_results b))`,
  REWRITE_TAC[LH_EXPAND_CTOR] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_RESULTS; LH_FIELDS] THEN MATCH_MP_TAC LH_WALK_FIELD_DOMAINS THEN
  MAP_EVERY EXISTS_TAC [`d:num->A`;`e:lh_item list`;`s:num list`;`p:lh_level list#num`;
    `q:lh_instance->num->num`;`0`] THEN
  ASM_REWRITE_TAC[LH_SHIFTED; ADD_CLAUSES; FUN_EQ_THM; o_THM] THEN
  ASM_MESON_TAC[LH_FIELDS]);;

let LH_REPLACE_SPECIAL = prove
 (`!k:num->A->bool w r d e s p q rename ps us qs a b.
    lh_binders (lh_fields a) /\ lh_binders (lh_fields (lh_special_ctor ps us qs a)) /\
    lh_binders (lh_fields b) /\
    lh_expand_ctor e s p q rename (lh_special_ctor ps us qs a) b /\
    ALL (lh_hit_value k w r d p q)
        (FST (lh_walk e s p q 0 [] []
          (lh_close (lh_fields (lh_special_ctor ps us qs a)) (lh_sort_tm lh_zero))))
    ==> lh_parallel k w (lh_leval r o lh_actuals us)
           (lh_eval k w r d o lh_feed lh_var qs) (lh_fields a) w r d (lh_fields b)
          (\u. MAP (lh_eval k w (lh_leval r o lh_actuals us) u) (lh_results a))
          (\u. MAP (lh_eval k w r u) (lh_results b))`,
  REWRITE_TAC[LH_SPECIAL_CTOR; LET_DEF; LET_END_DEF; LH_FIELDS; LH_TOPEN] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_PARALLEL_TRANS THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
    `lh_tsub (lh_feed lh_var qs) (lh_tinst (lh_actuals us) (lh_fields a))`;
    `\u. MAP (lh_eval (k:num->A->bool) w r u)
       (MAP (lh_sub (ITER (LENGTH (lh_fields a)) lh_lift (lh_feed lh_var qs)) o
                 lh_inst (lh_actuals us)) (lh_results a))`] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LH_SPECIAL_DOMAINS]; ALL_TAC] THEN
  MATCH_MP_TAC LH_EXPANDED_DOMAINS THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`s:num list`;`p:lh_level list#num`;
    `q:lh_instance->num->num`;`rename:num->num`;`lh_cname a`;`ps:lh_entry list`] THEN
  ASM_REWRITE_TAC[]);;

let LH_DISCOVERED_VALUES = prove
 (`!k:num->A->bool w r d e s p q fs ps keys hits a c.
    lh_discovery e s p q fs ps keys hits /\
    MEM a (APPEND fs (lh_concat_map (lh_bundle ps) keys)) /\ MEM c (lh_ctors a) /\
    (!gs us qs f n xs. MEM (lh_nested gs us qs) keys /\
       MEM (lh_found (lh_nested gs us qs) f n xs) hits ==>
       lh_eval k w r d (lh_call (q (lh_nested gs us qs) f) (FST p) (lh_vars (SND p) 0)) =
       lh_eval k w r d (lh_call f us qs))
    ==> ALL (lh_hit_value k w r d p q)
          (FST (lh_walk e s p q 0 [] [] (lh_close (lh_fields c) (lh_sort_tm lh_zero))))`,
  REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_HIT_VALUE_AT THEN EXISTS_TAC `ps:lh_entry list` THEN
  ASM_MESON_TAC[LH_CTOR_HITS; LH_DISCOVERED; LH_HIT_KEY]);;
