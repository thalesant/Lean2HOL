(* The scan collects hits inside discarded arguments as well. This
   factorization concerns the surviving application, the second output. *)
let LH_WALK_SPINE = prove
 (`!zs e s p q n xs ys t.
    SND (lh_walk e s p q n xs ys (lh_apps t zs)) =
    SND (lh_walk e s p q n (APPEND zs xs)
      (APPEND (MAP (\x. SND (lh_walk e s p q n [] [] x)) zs) ys) t)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_APPS; LH_WALK; LET_DEF; LET_END_DEF;
    APPEND; MAP; SND]);;

let LH_TAKE_PREFIX = prove
 (`!xs ys:A list. lh_first_n (LENGTH xs) (APPEND xs ys) = xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_FIRST_N] THEN GEN_REWRITE_TAC I [LIST_EQ] THEN
  REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN SIMP_TAC[EL_LIST_OF_SEQ; EL_APPEND]);;

let LH_VISIT_SUFFIX = prove
 (`!e s p q n f us xs ys zs ws.
    LENGTH ys = LENGTH xs /\
    (!gs. lh_older e f gs ==> LENGTH xs = LENGTH (lh_pars (HD gs)))
    ==> SND (lh_visit e s p q n f us (APPEND xs zs) (APPEND ys ws)) =
        lh_apps (SND (lh_visit e s p q n f us xs ys)) ws`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_VISIT; LET_DEF; LET_END_DEF] THEN
  ASM_CASES_TAC `lh_older e f (@gs. lh_older e f gs)` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `@gs. lh_older e f gs`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun eq -> REWRITE_TAC[GSYM eq]) THEN
    REWRITE_TAC[LENGTH_APPEND; LE_ADD; LE_REFL; LH_TAKE_PREFIX] THEN
    SUBGOAL_THEN `lh_first_n (LENGTH xs) xs = xs:lh_term list` SUBST1_TAC THENL
     [MESON_TAC[LH_TAKE_PREFIX; APPEND_NIL]; ALL_TAC] THEN
    SUBGOAL_THEN `lh_after (LENGTH (xs:lh_term list)) (APPEND ys ws) = ws /\
                  lh_after (LENGTH xs) ys = ([]:lh_term list)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(ASSUME `LENGTH (ys:lh_term list) = LENGTH (xs:lh_term list)`);
        LH_AFTER_APPEND] THEN MESON_TAC[LH_AFTER_APPEND; APPEND_NIL]; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[SND; LH_CALL; LH_APPS_APPEND; APPEND_NIL; LH_APPS];
    ASM_REWRITE_TAC[SND; LH_CALL; LH_APPS_APPEND]]);;

let LH_WALK_SUFFIX = prove
 (`!t s q f us xs e names p ren n zs.
    lh_sub s (lh_inst q t) = lh_call f us xs /\
    (!gs. lh_older e f gs ==> LENGTH xs = LENGTH (lh_pars (HD gs)))
    ==> SND (lh_walk e names p ren n [] [] (lh_apps t zs)) =
        lh_apps (SND (lh_walk e names p ren n [] [] t))
          (MAP (\x. SND (lh_walk e names p ren n [] [] x)) zs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t:lh_term`; `[]:lh_term list`; `s:num->lh_term`; `q:num->lh_level`;
    `f:num`; `us:lh_level list`; `xs:lh_term list`] LH_BOUNDARY_HEAD) THEN
  ASM_REWRITE_TAC[MAP; LH_APPS; LH_CALL; LH_TIP_APPS; LH_TIP; APPEND_NIL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LH_WALK_SPINE; APPEND_NIL; LH_WALK; SND;
    LH_APPS_APPEND; LH_APPS] THEN
  MATCH_MP_TAC LH_VISIT_SUFFIX THEN ASM_REWRITE_TAC[LENGTH_MAP]);;

(* The later call may have any suffix. Recover the precise prefix
   inside the earlier scan, not just the expansion in isolation. *)
let LH_SCAN_BOUNDARY = prove
 (`!t n m s q f us xs qs names ps fs e old ls ren tail.
    lh_good_hit ps (lh_found (lh_nested fs us qs) f n xs) /\
    (!gs. lh_older e f gs ==> LENGTH xs = LENGTH (lh_pars (HD gs))) /\
    lh_scope (n + m) t /\
    lh_sub (ITER n lh_lift s) (lh_inst q t) = lh_apps (lh_call f us xs) tail /\
    ~lh_from_args names s (lh_call f us qs)
    ==> ?p ys a u.
        t = lh_apps p ys /\
        tail = MAP (lh_sub (ITER n lh_lift s) o lh_inst q) ys /\
        lh_sub (ITER n lh_lift s) (lh_inst q p) = lh_call f us xs /\
        ~lh_absent names (lh_inst q p) /\
        lh_scope m a /\ p = lh_weaken n a /\ lh_sub s (lh_inst q a) = lh_call f us qs /\
        lh_scope m u /\ SND (lh_walk e old (ls,m) ren n [] [] p) = lh_weaken n u /\
        SND (lh_walk e old (ls,m) ren n [] [] t) =
          lh_apps (lh_weaken n u) (MAP (\x. SND (lh_walk e old (ls,m) ren n [] [] x)) ys)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_HIT_WEAKEN) THEN
  MP_TAC(SPECL [`tail:lh_term list`; `t:lh_term`; `n:num`; `s:num->lh_term`;
    `q:num->lh_level`; `lh_call f us qs`; `names:num list`] LH_WRITTEN_BOUNDARY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_scope (n+m) p` ASSUME_TAC THENL
   [UNDISCH_TAC `lh_scope (n+m) t` THEN ASM_REWRITE_TAC[LH_APPS_SCOPE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `lh_sub (ITER n lh_lift s) (lh_inst q p) = lh_call f us xs` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`ps:lh_entry list`; `fs:lh_family list`; `us:lh_level list`;
    `qs:lh_term list`; `f:num`; `n:num`; `xs:lh_term list`; `p:lh_term`; `m:num`;
    `s:num->lh_term`; `q:num->lh_level`; `names:num list`; `e:lh_item list`; `old:num list`;
    `ls:lh_level list`; `ren:lh_instance->num->num`] LH_ALIGNED_CUT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `a:lh_term` STRIP_ASSUME_TAC) (X_CHOOSE_THEN `u:lh_term` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`p:lh_term`; `ys:lh_term list`; `a:lh_term`; `u:lh_term`] THEN
  MP_TAC(SPECL [`p:lh_term`; `ITER n lh_lift s`; `q:num->lh_level`; `f:num`;
    `us:lh_level list`; `xs:lh_term list`; `e:lh_item list`; `old:num list`;
    `(ls:lh_level list,m:num)`; `ren:lh_instance->num->num`; `n:num`; `ys:lh_term list`]
    LH_WALK_SUFFIX) THEN
  ASM_MESON_TAC[]);;
