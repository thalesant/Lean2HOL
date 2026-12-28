let LH_OLDER_REFLECT = prove
 (`!l e cap c fs.
    lh_program lh_catalog cap e l /\ lh_named e c /\ lh_older (lh_record_run e l) c fs
    ==> lh_older e c fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PROGRAM; LH_RECORD_RUN] THENL [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_older (lh_record_out e h) c fs` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `cap:num` THEN
    ASM_MESON_TAC[LH_OUT_CONTRIBUTION; LH_NAMED; MEM_APPEND]; ALL_TAC] THEN
  REWRITE_TAC[LH_OUT_CONTRIBUTION; LH_OLDER; MEM_APPEND; MEM_MAP] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN2 (DISJ_CASES_THEN ASSUME_TAC)
    (X_CHOOSE_THEN `f:lh_family` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[];
    SUBGOAL_THEN `?ks hits wide vs packs. FST (h:lh_tx#lh_item list#(lh_item list)list) =
       lh_inductives n fs ks hits wide vs packs` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_RECORD_BLOCK]; ALL_TAC] THEN
    ASM_MESON_TAC[LH_ISSUED_HEADER; LH_FRESH_ONE; LH_NAMED]]);;

(* A rigid site is either an original or a full private application.
   The guard on the earlier visit consumes exactly the fixed arguments. *)
let LH_RIGID_VISIT = prove
 (`!e s ls l ren n f us xs ys priv.
    LENGTH ys = LENGTH xs /\ ~lh_absent s (lh_call f us xs) /\
    (MEM f s ==> LENGTH xs = l /\ ~(?gs. lh_older e f gs)) /\
    (~MEM f s ==> ?gs. lh_older e f gs) /\
    (!gs. lh_older e f gs ==> LENGTH xs = LENGTH (lh_pars (HD gs))) /\
    (!key. MEM (lh_found key f n xs) (FST (lh_visit e s (ls,l) ren n f us xs ys)) ==>
       MEM (ren key f) priv)
    ==> ?c vs zs. SND (lh_visit e s (ls,l) ren n f us xs ys) = lh_call c vs zs /\
        MEM c (APPEND s priv) /\ LENGTH zs = l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `MEM (f:num) s` THENL
   [SUBGOAL_THEN `~lh_older e f (@gs. lh_older e f gs)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`f:num`;`us:lh_level list`;`ys:lh_term list`] THEN
    ASM_REWRITE_TAC[LH_VISIT; LET_DEF; LET_END_DEF; SND; MEM_APPEND] THEN ASM_MESON_TAC[];
    SUBGOAL_THEN `lh_older e f (@gs. lh_older e f gs)` ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH (lh_pars (HD (@gs. lh_older e f gs))) = LENGTH (xs:lh_term list)`
      ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `lh_first_n (LENGTH xs) xs = xs:lh_term list /\
        lh_after (LENGTH xs) ys = ([]:lh_term list) /\ ~ALL (lh_absent s) xs` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MESON_TAC[LH_TAKE_PREFIX; APPEND_NIL];
        REWRITE_TAC[GSYM (ASSUME `LENGTH (ys:lh_term list) = LENGTH (xs:lh_term list)`)] THEN
        MESON_TAC[LH_AFTER_APPEND; APPEND_NIL];
        UNDISCH_TAC `~lh_absent s (lh_call f us xs)` THEN
        ASM_REWRITE_TAC[LH_CALL; LH_ABSENT_APPS; LH_ABSENT]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall (concl th) &&
      type_of (fst (dest_forall (concl th))) = `:lh_instance`)) THEN
    ASM_REWRITE_TAC[LH_VISIT; LET_DEF; LET_END_DEF; SND; FST; LE_REFL; MEM; APPEND_NIL;
      injectivity "lh_hit"; MEM_APPEND] THEN
    SUBGOAL_THEN `LENGTH (lh_vars l n) = l` ASSUME_TAC THENL
     [REWRITE_TAC[LH_VARS; LENGTH_REVERSE; LENGTH_LIST_OF_SEQ]; MP_TAC (ASSUME `LENGTH (lh_vars l n) = l`) THEN MESON_TAC[]]]);;

let LH_OUTER_VISIT = prove
 (`!zs e s p q n xs ys t h.
    MEM h (FST (lh_walk e s p q n (APPEND zs xs)
      (APPEND (MAP (\x. SND (lh_walk e s p q n [] [] x)) zs) ys) t))
    ==> MEM h (FST (lh_walk e s p q n xs ys (lh_apps t zs)))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; MAP; LH_APPS] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[LH_WALK; LET_DEF; LET_END_DEF; FST; MEM_APPEND] THEN ASM_REWRITE_TAC[]);;

let LH_OUTER_PRIVATE = prove
 (`!e s p q n f us xs fs ps keys hits.
    let t = lh_call f us xs in
    let ys = MAP (\x. SND (lh_walk e s p q n [] [] x)) xs in
    lh_discovery e s p q fs ps keys hits /\
    (!u. MEM u (FST (lh_walk e s p q n [] [] t)) ==> MEM u hits)
    ==> !key. MEM (lh_found key f n xs) (FST (lh_visit e s p q n f us xs ys))
        ==> MEM (q key f) (MAP FST (lh_concat_map (lh_sibling_list q) keys))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM (lh_found key f n xs) hits` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(SPECL [`xs:lh_term list`;`e:lh_item list`;`s:num list`;`p:lh_level list#num`;
      `q:lh_instance->num->num`;`n:num`;`[]:lh_term list`;`[]:lh_term list`;`lh_const_tm f us`;
      `lh_found key f n xs`] LH_OUTER_VISIT) THEN
    ASM_REWRITE_TAC[APPEND_NIL; LH_WALK; LH_CALL]; ALL_TAC] THEN
  MP_TAC(ISPEC `key:lh_instance` (cases "lh_instance")) THEN
  DISCH_THEN(X_CHOOSE_THEN `gs:lh_family list` (X_CHOOSE_THEN `ls:lh_level list`
    (X_CHOOSE_THEN `qs:lh_term list` SUBST_ALL_TAC))) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun a ->
    STRIP_ASSUME_TAC(MATCH_MP LH_HIT_OWNER (CONJ th a)))) THEN
  REWRITE_TAC[MEM_MAP] THEN
  EXISTS_TAC `q (lh_nested gs ls qs) (lh_name f'):num,ls:lh_level list,qs:lh_term list,f':lh_family` THEN
  ASM_REWRITE_TAC[LH_PRIVATE_AT; FST] THEN EXISTS_TAC `gs:lh_family list` THEN
  ASM_MESON_TAC[LH_DISCOVERED; LH_HIT_KEY]);;

let LH_CUT_SPINE = prove
 (`!t s q f us xs e fs ls ps ren keys hits n.
    let names = MAP lh_name fs and d = LENGTH (ps:lh_entry list) in
    let p = (ls,d) and priv = MAP FST (lh_concat_map (lh_sibling_list ren) keys) in
    let a = SND (lh_walk e names p ren n [] [] t) in
    lh_sub s (lh_inst q t) = lh_call f us xs /\ ~lh_absent names t /\
    lh_discovery e names p ren fs ps keys hits /\
    (!u. MEM u (FST (lh_walk e names p ren n [] [] t)) ==> MEM u hits) /\
    (MEM f names ==> LENGTH xs = d /\ ~(?gs. lh_older e f gs)) /\
    ((?vs ys. t = lh_call f vs ys) /\ ~MEM f names ==> ?gs. lh_older e f gs) /\
    (!gs. lh_older e f gs ==> LENGTH xs = LENGTH (lh_pars (HD gs)))
    ==> (?i zs. a = lh_apps (lh_var i) zs) \/
        ?c vs zs. a = lh_call c vs zs /\ MEM c (APPEND names priv) /\ LENGTH zs = d`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t:lh_term`;`[]:lh_term list`;`s:num->lh_term`;`q:num->lh_level`;
    `f:num`;`us:lh_level list`;`xs:lh_term list`] LH_BOUNDARY_HEAD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MAP; LH_CALL; LH_TIP_APPS; LH_TIP; APPEND_NIL]; ALL_TAC] THEN
  REWRITE_TAC[LH_APPS] THEN DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [DISJ2_TAC THEN SUBST_ALL_TAC (ASSUME `t = lh_call f vs ys`) THEN
    ONCE_REWRITE_TAC[prove
      (`!e names p ren n f vs ys. SND (lh_walk e names p ren n [] [] (lh_call f vs ys)) =
        SND (lh_visit e names p ren n f vs ys (MAP (\x. SND (lh_walk e names p ren n [] [] x)) ys))`,
       REWRITE_TAC[LH_CALL; LH_WALK_SPINE; APPEND_NIL; LH_WALK])] THEN
    MATCH_MP_TAC LH_RIGID_VISIT THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[LENGTH_MAP]; FIRST_ASSUM ACCEPT_TAC;
      ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[];
      MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_OUTER_PRIVATE) THEN
      MAP_EVERY EXISTS_TAC [`fs:lh_family list`;`ps:lh_entry list`;`hits:lh_hit list`] THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISJ1_TAC THEN ASM_REWRITE_TAC[LH_WALK_SPINE; APPEND_NIL; LH_WALK; SND] THEN MESON_TAC[]]);;
