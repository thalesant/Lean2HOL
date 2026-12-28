(* A selected application must be replaceable as a unit. The
   nonempty earlier parameter context keeps even a private replacement
   from collapsing to a bare constant. *)
let LH_APPS_NONEMPTY = prove
 (`!xs t. ~(xs = []) ==> ?a b. lh_apps t xs = lh_apply a b`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP LIST_SNOC_EXISTS) THEN
  ASM_REWRITE_TAC[LH_APPS_APPEND; LH_APPS] THEN MESON_TAC[]);;

let LH_VISIT_APPLIED = prove
 (`!e s ls m ren d c us xs ys. 0 < m /\ ~(ys = [])
    ==> ?a b. SND (lh_visit e s (ls,m) ren d c us xs ys) = lh_apply a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_VISIT; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[SND; LH_CALL] THEN MATCH_MP_TAC LH_APPS_NONEMPTY THEN
  ASM_REWRITE_TAC[APPEND_EQ_NIL] THEN DISCH_THEN(MP_TAC o AP_TERM `LENGTH:lh_term list->num` o CONJUNCT1) THEN
  REWRITE_TAC[LH_VARS; LENGTH_REVERSE; LENGTH_LIST_OF_SEQ; LENGTH] THEN ASM_ARITH_TAC);;

let LH_WALK_APPLIED = prove
 (`!t e s ls m ren d xs ys. 0 < m /\ ~(ys = [])
    ==> ?a b. SND (lh_walk e s (ls,m) ren d xs ys t) = lh_apply a b`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  REWRITE_TAC[LH_WALK; LH_PAIR_WALK; LET_DEF; LET_END_DEF; SND] THEN
  REPEAT STRIP_TAC THEN TRY (MATCH_MP_TAC LH_APPS_NONEMPTY THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[LH_VISIT_APPLIED; NOT_CONS_NIL]);;

let LH_INHERITED_APPLICATION = prove
 (`!p n s q f us xs names.
    ~(xs = []) /\ lh_sub (ITER n lh_lift s) (lh_inst q p) = lh_call f us xs /\
    ~lh_absent names (lh_inst q p)
    ==> ?a b. p = lh_apply a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:lh_term`; `[]:lh_term list`; `ITER n lh_lift s`; `q:num->lh_level`;
    `f:num`; `us:lh_level list`; `xs:lh_term list`] LH_BOUNDARY_HEAD) THEN
  ASM_REWRITE_TAC[MAP; LH_APPS; LH_CALL; LH_TIP_APPS; LH_TIP; APPEND_NIL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_APPS_NONEMPTY THENL
   [ASM_MESON_TAC[LENGTH_EQ_NIL];
    DISCH_TAC THEN UNDISCH_TAC `~lh_absent names (lh_inst q p)` THEN
    ASM_REWRITE_TAC[LH_APPS; LH_INST; LH_MAP_LEVELS; LH_ABSENT]]);;

let LH_PAINT_ARGUMENTS = prove
 (`!xs ys f h P g n.
    lh_painted P g n f h /\ ALL2 (lh_painted P g n) xs ys
    ==> lh_painted P g n (lh_apps f xs) (lh_apps h ys)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[ALL2_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_APPS];
    STRUCT_CASES_TAC (ISPEC `ys:lh_term list` list_CASES) THEN
    REWRITE_TAC[ALL2; LH_APPS] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[LH_PAINTED] THEN ASM_MESON_TAC[]]);;

let LH_APPLICATION_REMAINS = prove
 (`!p e old ls m ren n.
    0 < m /\ (?a b. p = lh_apply a b)
    ==> ?h x. SND (lh_walk e old (ls,m) ren n [] [] p) = lh_apply h x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_WALK; LET_DEF; LET_END_DEF; SND] THEN
  MATCH_MP_TAC LH_WALK_APPLIED THEN ASM_REWRITE_TAC[NOT_CONS_NIL]);;

let LH_PAINT_BOUNDARY = prove
 (`!u n xs. (?h x. lh_weaken n u = lh_apply h x)
    ==> !P g ys. P u /\ ALL2 (lh_painted P g n) xs ys
      ==> lh_painted P g n (lh_apps (lh_weaken n u) xs) (lh_apps (lh_const_tm g []) ys)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_PAINT_ARGUMENTS THEN
  ASM_REWRITE_TAC[LH_PAINTED] THEN DISJ1_TAC THEN ASM_MESON_TAC[]);;

(* A top-level hit in the specialized written term. Other occurrences
   in its discarded arguments do not have to be painted. *)
let LH_DISCOVERY_CUT = prove
 (`!xs ys cap later params r fs ps keys hits gs us qs f n zs t m s q names old ls ren tail.
    let e = lh_record_run [] xs in
    (lh_program lh_catalog cap [] (APPEND xs ys) /\
     lh_discovery (lh_record_run [] (APPEND xs ys)) later params r fs ps keys hits /\
     MEM (lh_found (lh_nested gs us qs) f n zs) hits) /\
    0 < m /\ lh_scope (n + m) t /\
    lh_sub (ITER n lh_lift s) (lh_inst q t) = lh_apps (lh_call f us zs) tail /\
    ~lh_from_args names s (lh_call f us qs)
    ==> ?p args a u.
        t = lh_apps p args /\ tail = MAP (lh_sub (ITER n lh_lift s) o lh_inst q) args /\
        ~lh_absent names (lh_inst q p) /\
        lh_scope m a /\ p = lh_weaken n a /\ lh_sub s (lh_inst q a) = lh_call f us qs /\
        lh_scope m u /\ SND (lh_walk e old (ls,m) ren n [] [] p) = lh_weaken n u /\
        (!P g more.
          P u /\ ALL2 (lh_painted P g n) (MAP (\x. SND (lh_walk e old (ls,m) ren n [] [] x)) args) more
          ==> lh_painted P g n (SND (lh_walk e old (ls,m) ren n [] [] t))
                (lh_apps (lh_const_tm g []) more))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP LH_RECORDED_BOUNDARY) STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`t:lh_term`; `n:num`; `m:num`; `s:num->lh_term`; `q:num->lh_level`;
    `f:num`; `us:lh_level list`; `zs:lh_term list`; `qs:lh_term list`; `names:num list`;
    `ps:lh_entry list`; `gs:lh_family list`; `lh_record_run [] xs`; `old:num list`;
    `ls:lh_level list`; `ren:lh_instance->num->num`; `tail:lh_term list`] LH_SCAN_BOUNDARY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:lh_term` (X_CHOOSE_THEN `args:lh_term list`
    (X_CHOOSE_THEN `a:lh_term` (X_CHOOSE_THEN `u:lh_term` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `?h x. lh_weaken n u = lh_apply h x` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM (ASSUME `SND (lh_walk (lh_record_run [] xs) old (ls,m) ren n [] [] p) = lh_weaken n u`)] THEN
    MATCH_MP_TAC LH_APPLICATION_REMAINS THEN ASM_MESON_TAC[LH_INHERITED_APPLICATION];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`p:lh_term`; `args:lh_term list`; `a:lh_term`; `u:lh_term`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (BINDER_CONV o BINDER_CONV o BINDER_CONV o RAND_CONV o
    LAND_CONV) [th]) THEN
  MATCH_MP_TAC LH_PAINT_BOUNDARY THEN FIRST_ASSUM ACCEPT_TAC);;
