(* Strip the continuation after a later hit. If any part of the
   requested boundary is already inside a substituted variable,
   that variable witnesses the supplied case at this very depth. *)
let LH_UNDER_SPINE = prove
 (`!xs t n b. lh_under n t b ==> lh_under n (lh_apps t xs) b`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_APPS] THEN ASM_MESON_TAC[LH_UNDER]);;

let LH_SUPPLIED_SPINE = prove
 (`!n s i b xs names.
    ITER n lh_lift s i = lh_apps (lh_weaken n b) xs
    ==> lh_from_args names s b`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_FROM_ARGS] THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `lh_var i`] THEN ASM_REWRITE_TAC[LH_SUB; LH_ABSENT] THEN
  MATCH_MP_TAC LH_UNDER_SPINE THEN REWRITE_TAC[LH_UNDER_WEAKEN; LH_UNDER_ROOT]);;

let LH_SPLIT_UNSUPPLIED = prove
 (`!t n s q b xs x names.
    ~lh_from_args names s b /\
    lh_sub (ITER n lh_lift s) (lh_inst q t) =
       lh_apply (lh_apps (lh_weaken n b) xs) x
    ==> ?f a. t = lh_apply f a /\
          lh_sub (ITER n lh_lift s) (lh_inst q f) = lh_apps (lh_weaken n b) xs /\
          lh_sub (ITER n lh_lift s) (lh_inst q a) = x`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  REWRITE_TAC[LH_INST; LH_MAP_LEVELS; LH_SUB; LH_TERM_INJ; LH_TERM_DISTINCT] THEN
  REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`n:num`; `s:num->lh_term`; `a:num`; `b:lh_term`;
      `APPEND xs [x:lh_term]`; `names:num list`] LH_SUPPLIED_SPINE) THEN
    ASM_REWRITE_TAC[LH_APPS_APPEND; LH_APPS];
    MAP_EVERY EXISTS_TAC [`a0:lh_term`; `a1:lh_term`] THEN ASM_REWRITE_TAC[]]);;

let LH_WRITTEN_BOUNDARY = prove
 (`!xs t n s q b names.
    ~lh_from_args names s b /\
    lh_sub (ITER n lh_lift s) (lh_inst q t) = lh_apps (lh_weaken n b) xs
    ==> ?p ys. t = lh_apps p ys /\
        lh_sub (ITER n lh_lift s) (lh_inst q p) = lh_weaken n b /\
        xs = MAP (lh_sub (ITER n lh_lift s) o lh_inst q) ys`,
  MATCH_MP_TAC (MESON[REVERSE_REVERSE]
    `!P:lh_term list->bool. (!xs. P (REVERSE xs)) ==> !xs. P xs`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[REVERSE; LH_APPS_APPEND; LH_APPS] THEN
  REPEAT GEN_TAC THENL
   [STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`t:lh_term`; `[]:lh_term list`] THEN
    ASM_REWRITE_TAC[LH_APPS; MAP];
    DISCH_THEN(fun h -> ASSUME_TAC(CONJUNCT1 h) THEN
      STRIP_ASSUME_TAC(MATCH_MP LH_SPLIT_UNSUPPLIED h)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`f:lh_term`; `n:num`; `s:num->lh_term`;
      `q:num->lh_level`; `b:lh_term`; `names:num list`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`p:lh_term`; `APPEND ys [a:lh_term]`] THEN
    ASM_REWRITE_TAC[LH_APPS_APPEND; LH_APPS; MAP_APPEND; MAP; o_THM]]);;

let LH_BOUNDARY_HEAD = prove
 (`!t args s q f us xs.
    lh_tip (lh_sub s (lh_inst q t)) (MAP (lh_sub s o lh_inst q) args) =
      (lh_const_tm f us,xs)
    ==> (?ys vs. lh_apps t args = lh_call f vs ys /\ LENGTH ys = LENGTH xs) \/
        (?ys i. lh_apps t args = lh_apps (lh_var i) ys)`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  REWRITE_TAC[LH_INST; LH_MAP_LEVELS; LH_SUB; LH_TIP; LH_TERM_DISTINCT; LH_TERM_INJ;
    PAIR_EQ] THEN REPEAT STRIP_TAC THENL
   [DISJ2_TAC THEN MESON_TAC[];
    DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`args:lh_term list`; `a1:lh_level list`] THEN
    ASM_REWRITE_TAC[LH_CALL] THEN ASM_MESON_TAC[LENGTH_MAP];
    FIRST_X_ASSUM(MP_TAC o SPECL [`CONS a1 args:lh_term list`; `s:num->lh_term`;
      `q:num->lh_level`; `f:num`; `us:lh_level list`; `xs:lh_term list`] o
      check (fun th -> vfree_in `a0:lh_term` (concl th))) THEN
    ASM_REWRITE_TAC[MAP; o_THM; LH_APPS]]);;
