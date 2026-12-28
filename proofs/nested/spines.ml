(* Decompose the written application, before any contraction. *)
let LH_TIP = new_recursive_definition LH_TERM_RECURSION
 `(!i ys. lh_tip (lh_var i) ys = (lh_var i,ys:lh_term list)) /\
  (!u ys. lh_tip (lh_sort_tm u) ys = (lh_sort_tm u,ys)) /\
  (!f us ys. lh_tip (lh_const_tm f us) ys = (lh_const_tm f us,ys)) /\
  (!t x ys. lh_tip (lh_apply t x) ys = lh_tip t (CONS x ys)) /\
  (!a b ys. lh_tip (lh_lam_tm a b) ys = (lh_lam_tm a b,ys)) /\
  (!a b ys. lh_tip (lh_pi_tm a b) ys = (lh_pi_tm a b,ys)) /\
  (!a v b ys. lh_tip (lh_let a v b) ys = (lh_let a v b,ys)) /\
  (!f i t ys. lh_tip (lh_proj_tm f i t) ys = (lh_proj_tm f i t,ys)) /\
  (!n ys. lh_tip (lh_numeral n) ys = (lh_numeral n,ys)) /\
  (!bs ys. lh_tip (lh_string bs) ys = (lh_string bs,ys))`;;

let LH_TIP_APPS = prove
 (`!xs f ys. lh_tip (lh_apps f xs) ys = lh_tip f (APPEND xs ys)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_APPS; LH_TIP; APPEND]);;

let LH_TIP_APPEND = prove
 (`!t xs ys. lh_tip t (APPEND xs ys) =
     (FST (lh_tip t xs),APPEND (SND (lh_tip t xs)) ys)`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_TIP; FST; SND; GSYM APPEND]);;

let LH_TIP_INVERSE = prove
 (`!t xs. lh_apps (FST (lh_tip t xs)) (SND (lh_tip t xs)) = lh_apps t xs`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN SIMP_TAC[LH_TIP; FST; SND; LH_APPS]);;

let LH_SHORTER_CALL = prove
 (`!t ys f us xs. lh_apps t ys = lh_call f us xs ==>
    ?zs. t = lh_call f us zs /\ xs = APPEND zs ys`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_CALL] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\u. lh_tip u []`) THEN
  REWRITE_TAC[LH_TIP_APPS; LH_TIP; APPEND_NIL] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [GSYM(CONJUNCT1 APPEND)] THEN
  REWRITE_TAC[LH_TIP_APPEND; LH_TIP; PAIR_EQ] THEN
  STRIP_TAC THEN EXISTS_TAC `SND (lh_tip t [])` THEN
  MP_TAC(ISPECL [`t:lh_term`;`[]:lh_term list`] LH_TIP_INVERSE) THEN
  ASM_REWRITE_TAC[LH_APPS] THEN MESON_TAC[]);;

let LH_SUPPLIED_HEAD = prove
 (`!t ys f us xs. lh_tip t ys = (lh_const_tm f us,xs) ==>
    ?zs. t = lh_call f us zs /\ xs = APPEND zs ys`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_SHORTER_CALL THEN
  MP_TAC(SPECL [`t:lh_term`;`ys:lh_term list`] LH_TIP_INVERSE) THEN
  ASM_REWRITE_TAC[FST; SND; LH_CALL] THEN MESON_TAC[]);;

let LH_SPINE_SOURCE = prove
 (`!t args s f us xs.
    lh_tip (lh_sub s t) (MAP (lh_sub s) args) = (lh_const_tm f us,xs) ==>
      (?ys. lh_apps t args = lh_call f us ys /\ xs = MAP (lh_sub s) ys) \/
      (?i ys zs. lh_apps t args = lh_apps (lh_var i) ys /\
           s i = lh_call f us zs /\ xs = APPEND zs (MAP (lh_sub s) ys))`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  REWRITE_TAC[LH_SUB; LH_TIP; PAIR_EQ; distinctness "lh_term"; injectivity "lh_term"] THEN
  REPEAT STRIP_TAC THENL
   [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`a:num`;`args:lh_term list`] THEN
    ASM_MESON_TAC[LH_SUPPLIED_HEAD];
    DISJ1_TAC THEN EXISTS_TAC `args:lh_term list` THEN ASM_REWRITE_TAC[LH_CALL];
    FIRST_X_ASSUM(MP_TAC o SPECL [`CONS a1 args:lh_term list`;`s:num->lh_term`;
      `f:num`;`us:lh_level list`;`xs:lh_term list`] o check (fun th -> vfree_in `a0:lh_term` (concl th))) THEN
    ASM_REWRITE_TAC[MAP; LH_APPS]]);;

let LH_FORMAL_HEAD = prove
 (`!t s f us xs. lh_sub s t = lh_call f us xs ==>
      (?ys. t = lh_call f us ys /\ xs = MAP (lh_sub s) ys) \/
      (?i ys zs. t = lh_apps (lh_var i) ys /\
          s i = lh_call f us zs /\ xs = APPEND zs (MAP (lh_sub s) ys))`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`t:lh_term`;`[]:lh_term list`;
    `s:num->lh_term`;`f:num`;`us:lh_level list`;`xs:lh_term list`] LH_SPINE_SOURCE) THEN
  ASM_REWRITE_TAC[LH_CALL; MAP; LH_APPS; LH_TIP_APPS; APPEND_NIL; LH_TIP]);;

(* Evidence strictly inside a rigid application cannot escape. *)
let LH_RIGID_HEAD = prove
 (`!xs k:num->A->bool w r N J G d h f.
    lh_notes k w r N J G d h f = {} ==> lh_notes k w r N J G d h (lh_apps f xs) = {}`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_APPS] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[LH_NOTES; LH_MASK; LH_ASK; NOT_IN_EMPTY] THEN
  COND_CASES_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]);;
