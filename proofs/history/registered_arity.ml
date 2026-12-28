(* Two registrations for a public name must come from the same
   introducing transaction. Read it at the rank of that name. *)
let LH_OLDER_AT_RANK = prove
 (`!l cap c fs.
    lh_program lh_catalog cap [] l /\ lh_older (lh_record_run [] l) c fs
    ==> ?m ks hits wide vs packs.
      FST (EL (lh_record_rank l c - 1) l) = lh_inductives m fs ks hits wide vs packs`,
  REWRITE_TAC[LH_OLDER; MEM_MAP] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_LOCATE_BLOCK) THEN
  REWRITE_TAC[MEM] THEN DISCH_THEN(CHOOSE_THEN(CHOOSE_THEN(CHOOSE_THEN
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX) THEN
  SUBGOAL_THEN `?ks hits wide vs packs. FST (a:lh_tx#lh_item list#(lh_item list)list) = lh_inductives n fs ks hits wide vs packs`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_RECORD_BLOCK]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_record_rank (APPEND xs (CONS a ys)) c = SUC (LENGTH xs)`
    SUBST1_TAC THENL [ASM_MESON_TAC[LH_RANK_BLOCK]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `SUC n - 1 = n`; EL_APPEND; LT_REFL; SUB_REFL; EL; HD] THEN
  ASM_MESON_TAC[]);;

let LH_OLDER_UNIQUE = prove
 (`!l cap c fs gs.
    lh_program lh_catalog cap [] l /\ lh_older (lh_record_run [] l) c fs /\
    lh_older (lh_record_run [] l) c gs ==> fs = gs`,
  MESON_TAC[LH_OLDER_AT_RANK; injectivity "lh_tx"]);;

let LH_OLDER_RUN = prove
 (`!l e c fs. lh_older e c fs ==> lh_older (lh_record_run e l) c fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_RECORD_RUN] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[LH_OUT_CONTRIBUTION; LH_OLDER; MEM_APPEND] THEN ASM_MESON_TAC[LH_OLDER]);;

let LH_VISIT_ARITY = prove
 (`!e s p q d f us xs ys gs ts qs c j zs.
    MEM (lh_found (lh_nested gs ts qs) c j zs) (FST (lh_visit e s p q d f us xs ys))
    ==> lh_older e c gs /\ LENGTH zs = LENGTH (lh_pars (HD gs))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_VISIT; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[MEM; FST; injectivity "lh_hit"; injectivity "lh_instance"] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LH_FIRST_N; LENGTH_LIST_OF_SEQ]);;

let LH_WALK_ARITY = prove
 (`!t e s p q d xs ys gs us qs c j zs.
    MEM (lh_found (lh_nested gs us qs) c j zs) (FST (lh_walk e s p q d xs ys t))
    ==> lh_older e c gs /\ LENGTH zs = LENGTH (lh_pars (HD gs))`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  REWRITE_TAC[LH_WALK; LH_PAIR_WALK; LET_DEF; LET_END_DEF; FST; MEM_APPEND; MEM] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[LH_VISIT_ARITY]);;

let LH_HIT_ARITY = prove
 (`!e s p q fs ps keys hits gs us qs c j zs.
    lh_discovery e s p q fs ps keys hits /\
    MEM (lh_found (lh_nested gs us qs) c j zs) hits
    ==> lh_older e c gs /\ LENGTH zs = LENGTH (lh_pars (HD gs))`,
  REWRITE_TAC[LH_DISCOVERY; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC MP_TAC) THEN DISCH_THEN(fun th ->
   DISCH_THEN(CONJUNCTS_THEN2 (fun eq -> MP_TAC(REWRITE_RULE[eq] th)) (K ALL_TAC))) THEN
  REWRITE_TAC[LH_SCAN; LH_MEM_FLAT] THEN MESON_TAC[LH_WALK_ARITY]);;

let LH_PAST_ARITY = prove
 (`!xs ys cap s p q fs ps keys hits gs us qs c j zs.
    let e = lh_record_run [] (APPEND xs ys) in
    lh_program lh_catalog cap [] (APPEND xs ys) /\
    lh_discovery e s p q fs ps keys hits /\ MEM (lh_found (lh_nested gs us qs) c j zs) hits
    ==> !hs. lh_older (lh_record_run [] xs) c hs ==> LENGTH zs = LENGTH (lh_pars (HD hs))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_older (lh_record_run [] (APPEND xs ys)) c gs /\
                   LENGTH (zs:lh_term list) = LENGTH (lh_pars (HD gs))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_HIT_ARITY]; ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN `hs:lh_family list = gs` SUBST1_TAC THENL
   [MATCH_MP_TAC LH_OLDER_UNIQUE THEN MAP_EVERY EXISTS_TAC
      [`APPEND xs ys:(lh_tx#lh_item list#(lh_item list)list)list`; `cap:num`; `c:num`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[LH_PROGRAM_APPEND] THEN ASM_MESON_TAC[LH_OLDER_RUN];
    ASM_REWRITE_TAC[]]);;

let LH_RECORDED_BOUNDARY = prove
 (`!xs ys cap later params q fs ps keys hits gs us qs f n zs.
    lh_program lh_catalog cap [] (APPEND xs ys) /\
    lh_discovery (lh_record_run [] (APPEND xs ys)) later params q fs ps keys hits /\
    MEM (lh_found (lh_nested gs us qs) f n zs) hits
    ==> lh_good_hit ps (lh_found (lh_nested gs us qs) f n zs) /\ ~(zs = []) /\
        (!hs. lh_older (lh_record_run [] xs) f hs ==> LENGTH zs = LENGTH (lh_pars (HD hs)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_good_hit ps (lh_found (lh_nested gs us qs) f n zs) /\
                MEM (lh_nested gs us qs) keys` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_DISCOVERED; LH_HIT_KEY]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `~(qs:lh_term list = [])` MP_TAC THENL
     [ASM_MESON_TAC[LH_KEY_NONEMPTY]; ALL_TAC] THEN
    UNDISCH_TAC `lh_good_hit ps (lh_found (lh_nested gs us qs) f n zs)` THEN
    REWRITE_TAC[LH_GOOD_HIT; injectivity "lh_hit"; injectivity "lh_instance"] THEN
    MESON_TAC[MAP_EQ_NIL];
    ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PAST_ARITY]]);;
