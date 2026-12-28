(* A rigid head at its registered arity either stays public or creates
   an exact hit. No shorter private prefix can expose an inner mark. *)
let LH_RIGID_ARITY = prove
 (`!e s p q n f us xs ys.
    LENGTH ys = LENGTH xs /\
    (!gs. lh_older e f gs ==> LENGTH xs = LENGTH (lh_pars (HD gs)))
    ==> SND (lh_visit e s p q n f us xs ys) = lh_call f us ys \/
        ?gs qs. MEM (lh_found (lh_nested gs us qs) f n xs) (FST (lh_visit e s p q n f us xs ys)) /\
          SND (lh_visit e s p q n f us xs ys) = lh_call (q (lh_nested gs us qs) f)
            (FST p) (lh_vars (SND p) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_VISIT; LET_DEF; LET_END_DEF] THEN COND_CASES_TAC THENL
   [DISJ2_TAC; REWRITE_TAC[]] THEN
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `@gs. lh_older e f gs`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN `lh_first_n (LENGTH xs) xs = xs:lh_term list /\
                lh_after (LENGTH (xs:lh_term list)) ys = ([]:lh_term list)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_TAKE_PREFIX; LH_AFTER_APPEND; APPEND_NIL];
    ASM_REWRITE_TAC[MEM; FST; SND; APPEND_NIL] THEN MESON_TAC[]]);;

let LH_KEEP_RIGID = prove
 (`!e s p q n f us xs fs ps keys hits.
    let t = lh_call f us xs in
    lh_discovery e s p q fs ps keys hits /\ lh_visits_in e s p q hits n t /\
    (!gs. lh_older e f gs ==> LENGTH xs = LENGTH (lh_pars (HD gs))) /\
    ~(?B. lh_appears e s p q n t B)
    ==> ?ys. lh_scanned_term e s p q n t = lh_call f us ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `ys = MAP (\x. SND (lh_walk e s p q n [] [] x)) xs` THEN
  SUBGOAL_THEN `lh_scanned_term e s p q n (lh_call f us xs) =
                SND (lh_visit e s p q n f us xs ys)` ASSUME_TAC THENL
   [EXPAND_TAC "ys" THEN REWRITE_TAC[LH_SCANNED_TERM; LH_CALL; LH_WALK_SPINE;
       APPEND_NIL; LH_WALK]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL LH_RIGID_ARITY) THEN ANTS_TAC THENL
   [EXPAND_TAC "ys" THEN ASM_REWRITE_TAC[LENGTH_MAP]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> EXISTS_TAC `ys:lh_term list` THEN
    ASM_REWRITE_TAC[th]) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `MEM (lh_found (lh_nested gs us qs) f n xs)
    (FST (lh_walk e s p q n [] [] (lh_call f us xs)))` ASSUME_TAC THENL
   [REWRITE_TAC[LH_CALL] THEN MATCH_MP_TAC LH_OUTER_VISIT THEN
    EXPAND_TAC "ys" THEN ASM_REWRITE_TAC[LH_WALK; APPEND_NIL] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_good_hit ps (lh_found (lh_nested gs us qs) f n xs)` MP_TAC THENL
   [ASM_MESON_TAC[LH_VISITS_IN; LH_DISCOVERED]; ALL_TAC] THEN
  REWRITE_TAC[LH_GOOD_HIT; injectivity "lh_hit"; injectivity "lh_instance"] THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP (lh_weaken n) qs = xs` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `lh_call f us qs`) THEN
  REWRITE_TAC[TAUT `~p ==> q <=> p \/ q`] THEN DISJ1_TAC THEN REWRITE_TAC[LH_APPEARS] THEN
  MAP_EVERY EXISTS_TAC [`gs:lh_family list`;`us:lh_level list`;`qs:lh_term list`;`f:num`] THEN
  REWRITE_TAC[LH_EXACT_HIT; LET_DEF; LET_END_DEF; LH_WEAKEN_CALL; GSYM LH_SCANNED_TERM] THEN
  REWRITE_TAC[ASSUME `MAP (lh_weaken n) qs = xs`] THEN ASM_MESON_TAC[]);;

let LH_EARLIER_EXACT = prove
 (`!xs ys limit old p0 q0 n t s rho B.
    let e = lh_record_run [] xs and now = lh_record_run [] (APPEND xs ys) in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ lh_appears e old p0 q0 n t B
    ==> ?f us zs gs. lh_special_term s rho n t = lh_call f us zs /\
         lh_older now f gs /\
         (!hs. lh_older now f hs ==> LENGTH zs = LENGTH (lh_pars (HD hs)))`,
  REWRITE_TAC[LH_APPEARS; LH_EXACT_HIT; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_WALK_ARITY) THEN
  MAP_EVERY EXISTS_TAC [`f:num`;`MAP (lh_lsub rho) us`;
     `MAP (lh_sub (ITER n lh_lift s)) (MAP (lh_inst rho) (MAP (lh_weaken n) qs))`;
     `gs:lh_family list`] THEN
  SUBGOAL_THEN `lh_older (lh_record_run [] (APPEND xs ys)) f gs` ASSUME_TAC THENL
   [REWRITE_TAC[LH_PROGRAM_APPEND] THEN ASM_MESON_TAC[LH_OLDER_RUN]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[LH_SPECIAL_TERM; LH_WEAKEN_CALL; LH_CALL; LH_INST; LH_APPS_MAP;
      LH_MAP_LEVELS; LH_APPS_SUB; LH_SUB];
    FIRST_ASSUM ACCEPT_TAC;
    RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_MAP]) THEN REWRITE_TAC[LENGTH_MAP] THEN
    ASM_MESON_TAC[LH_OLDER_UNIQUE]]);;

let LH_EARLIER_SILENT = prove
 (`!k:num->A->bool w r N J G d h xs ys limit old p0 q0 n t s rho B
       later p q hits pick fs ps keys.
    let e = lh_record_run [] xs and now = lh_record_run [] (APPEND xs ys) in
    let z = lh_special_term s rho n t in
    lh_program lh_catalog limit [] (APPEND xs ys) /\ lh_appears e old p0 q0 n t B /\
    lh_discovery now later p q fs ps keys hits /\ lh_scan_heads G r now p q hits pick /\
    lh_visits_in now later p q hits n z /\ ~(?C. lh_appears now later p q n z C)
    ==> lh_notes k w r N J G d h (lh_scanned_term now later p q n z) = {} /\
        lh_notes k w r N J G d h z = {}`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_EARLIER_EXACT)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?args. lh_scanned_term (lh_record_run [] (APPEND xs ys)) later p q n
    (lh_call f us zs) = lh_call f us args` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_KEEP_RIGID) THEN
    MAP_EVERY EXISTS_TAC [`fs:lh_family list`;`ps:lh_entry list`;`keys:lh_instance list`;`hits:lh_hit list`] THEN
    ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THEN MATCH_MP_TAC LH_ZERO_HEAD THEN ASM_MESON_TAC[LH_SCAN_HEADS]);;
