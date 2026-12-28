(* The two maps on sections. No condition is imposed off the domain. *)
let LH_SECTION_MAP = prove
 (`!k:num->A->bool h a d b e f.
     lh_ready k h a d b e /\ (!x. x IN d ==> f x IN e x)
     ==> !x. x IN d ==> f x IN lh_stage k h`,
  REWRITE_TAC[LH_READY] THEN MESON_TAC[LH_SMALL_IN]);;

let LH_SECTION_BOUND = prove
 (`!k:num->A->bool i j a b f.
     oc_sizes k /\ lh_typed k i j a b /\ lh_section k a b f
     ==> lh_valid k a /\ lh_small k (SUC (MAX i j)) (lh_el k a) /\
         (!x. x IN lh_el k a ==> f x IN lh_stage k (SUC (MAX i j))) /\
         lh_valid k (lh_graph k (lh_el k a) f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> ASSUME_TAC (MATCH_MP LH_TYPED_BOUND th) THEN STRIP_ASSUME_TAC th)
    ASSUME_TAC) THEN
  SUBGOAL_THEN `!x. x IN lh_el (k:num->A->bool) a
                    ==> f x IN lh_stage k (SUC (MAX i j))` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_SECTION_MAP THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `b:A->A`; `lh_el (k:num->A->bool) o (b:A->A)`] THEN
    ASM_REWRITE_TAC[o_THM; GSYM LH_SECTION]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `lh_small k (SUC (MAX i j)) (lh_el (k:num->A->bool) a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_READY]; ASM_MESON_TAC[LH_TYPE_VALID; LH_TYPED; LH_STAGE_VALID; LH_GRAPH_PACK]]);;

let LH_BETA = prove
 (`!k:num->A->bool i j a b f.
     oc_sizes k /\ lh_typed k i j a b /\ lh_section k a b f
     ==> !x. x IN lh_el k a ==> lh_app k (lh_lam k a f) x = f x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_SECTION_BOUND) THEN
  REWRITE_TAC[LH_LAM] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[LH_APP_STAR];
    ASM_SIMP_TAC[LH_APP_FN] THEN ASM_MESON_TAC[LH_GET_GRAPH]]);;

let LH_SECTION_FN = prove
 (`!k:num->A->bool i j a b f.
     oc_sizes k /\ lh_typed k i j a b /\ ~lh_collapses k a b /\ lh_section k a b f
     ==> lh_lam k a f = lh_fn k a (lh_graph k (lh_el k a) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_LAM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~lh_collapses (k:num->A->bool) a b` THEN
  REWRITE_TAC[LH_COLLAPSES] THEN
  SUBGOAL_THEN `!x. x IN lh_el (k:num->A->bool) a ==> b x = lh_top k` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_SECTION; LH_TYPED; LH_PROOF_POINT];
    ASM_SIMP_TAC[LH_TRUTHS; IN_INSERT]]);;

let LH_COLLAPSE_SECTION = prove
 (`!k:num->A->bool a b f.
     oc_sizes k /\ lh_collapses k a b
     ==> (lh_section k a b f <=>
          (!x. x IN lh_el k a ==> b x = lh_top k) /\
          (!x. x IN lh_el k a ==> f x = lh_star k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_SECTION] THEN
  SUBGOAL_THEN `!x. x IN lh_el (k:num->A->bool) a
                   ==> (f x IN lh_el k (b x) <=> b x = lh_top k /\ f x = lh_star k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:A->A) x = lh_bot k \/ b x = lh_top k` MP_TAC THENL
     [ASM_MESON_TAC[LH_COLLAPSES; LH_TRUTHS; IN_INSERT; NOT_IN_EMPTY];
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
      ASM_SIMP_TAC[LH_EL_POINTS; IN_SING; NOT_IN_EMPTY; LH_POINTS_DISTINCT]];
    ASM_MESON_TAC[]]);;

let LH_COLLAPSE_MEMBER = prove
 (`!k:num->A->bool a b z.
     oc_sizes k /\ lh_collapses k a b
     ==> (z IN lh_el k (lh_pi k a b) <=> ?f. lh_section k a b f /\ z = lh_lam k a f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_PI; LH_PRP; LH_COLLAPSE_SECTION] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[LH_EL_POINTS; IN_SING; NOT_IN_EMPTY] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `\x:A. lh_star (k:num->A->bool)` THEN
    ASM_REWRITE_TAC[LH_LAM];
    DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[LH_LAM]]);;

let LH_PI_EL = prove
 (`!k:num->A->bool i j a b.
     oc_sizes k /\ lh_typed k i j a b /\ ~lh_collapses k a b
     ==> lh_el k (lh_pi k a b) = lh_functions k a (lh_el k a) (lh_el k o b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_PI] THEN
  ASM_MESON_TAC[LH_TYPED_BOUND; LH_RAW_EL]);;

let LH_PI_MEMBER = prove
 (`!k:num->A->bool i j a b.
     oc_sizes k /\ lh_typed k i j a b
     ==> !z. z IN lh_el k (lh_pi k a b) <=> ?f. lh_section k a b f /\ z = lh_lam k a f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:A` THEN
  ASM_CASES_TAC `lh_collapses (k:num->A->bool) a b` THENL
   [ASM_SIMP_TAC[LH_COLLAPSE_MEMBER]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:num->A->bool`; `i:num`; `j:num`; `a:A`; `b:A->A`] LH_PI_EL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LH_FUNCTIONS; IN_IMAGE; LH_IN_SECTIONS; o_THM; GSYM LH_SECTION] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `g:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `f:A->A` THEN ASM_MESON_TAC[LH_SECTION_FN];
    DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `lh_graph k (lh_el (k:num->A->bool) a) f` THEN
    ASM_MESON_TAC[LH_SECTION_FN]]);;

let LH_LAM_IN = prove
 (`!k:num->A->bool i j a b f.
     oc_sizes k /\ lh_typed k i j a b /\ lh_section k a b f
     ==> lh_lam k a f IN lh_el k (lh_pi k a b)`,
  MESON_TAC[LH_PI_MEMBER]);;

let LH_ETA = prove
 (`!k:num->A->bool i j a b z.
     oc_sizes k /\ lh_typed k i j a b /\ z IN lh_el k (lh_pi k a b)
     ==> lh_section k a b (lh_app k z) /\ lh_lam k a (lh_app k z) = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->A->bool`; `i:num`; `j:num`; `a:A`; `b:A->A`] LH_PI_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:A`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!x. x IN lh_el (k:num->A->bool) a ==> lh_app k z x = f x` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_BETA]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[LH_SECTION];
    TRANS_TAC EQ_TRANS `lh_lam (k:num->A->bool) a f` THEN
    CONJ_TAC THENL [MATCH_MP_TAC LH_LAM_CONG THEN ASM_REWRITE_TAC[] THEN
                     ASM_MESON_TAC[LH_BETA]; ASM_MESON_TAC[]]]);;

let LH_APP_IN = prove
 (`!k:num->A->bool i j a b z x.
     oc_sizes k /\ lh_typed k i j a b /\ z IN lh_el k (lh_pi k a b) /\ x IN lh_el k a
     ==> lh_app k z x IN lh_el k (b x)`,
  MESON_TAC[LH_ETA; LH_SECTION]);;

let LH_FUN_EXT = prove
 (`!k:num->A->bool i j a b z w.
     oc_sizes k /\ lh_typed k i j a b /\
     z IN lh_el k (lh_pi k a b) /\ w IN lh_el k (lh_pi k a b)
     ==> (z = w <=> !x. x IN lh_el k a ==> lh_app k z x = lh_app k w x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `lh_lam (k:num->A->bool) a (lh_app k z) = lh_lam k a (lh_app k w)`
  MP_TAC THENL [MATCH_MP_TAC LH_LAM_CONG THEN ASM_REWRITE_TAC[]; ASM_MESON_TAC[LH_ETA]]);;

(* HOL Light chooses canonical representatives of functions modulo
   equality on the domain. With these representatives the inverses
   hold as literal HOL equalities. *)
let LH_SPACE = new_definition
 `lh_space (k:num->A->bool) a b = cartesian_product (lh_el k a) (lh_el k o b)`;;

let LH_SECTION_INVERSES = prove
 (`!k:num->A->bool i j a b. oc_sizes k /\ lh_typed k i j a b
     ==> (!f. f IN lh_space k a b
              ==> lh_lam k a f IN lh_el k (lh_pi k a b) /\
                  RESTRICTION (lh_el k a) (lh_app k (lh_lam k a f)) = f) /\
         (!z. z IN lh_el k (lh_pi k a b)
              ==> RESTRICTION (lh_el k a) (lh_app k z) IN lh_space k a b /\
                  lh_lam k a (RESTRICTION (lh_el k a) (lh_app k z)) = z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[LH_SPACE; IN_CARTESIAN_PRODUCT; o_THM; GSYM LH_SECTION;
                RESTRICTION_UNIQUE] THEN ASM_MESON_TAC[LH_LAM_IN; LH_BETA];
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:num->A->bool`; `i:num`; `j:num`; `a:A`; `b:A->A`; `z:A`] LH_ETA) THEN
    ASM_REWRITE_TAC[LH_SPACE; RESTRICTION_IN_CARTESIAN_PRODUCT; o_THM; GSYM LH_SECTION] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[ETA_AX] THEN
    TRANS_TAC EQ_TRANS `lh_lam k a (lh_app (k:num->A->bool) z)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC LH_LAM_CONG THEN SIMP_TAC[RESTRICTION_DEFINED];
                    ASM_REWRITE_TAC[]]]);;

let LH_SECTION_BIJ = prove
 (`!k:num->A->bool i j a b. oc_sizes k /\ lh_typed k i j a b
     ==> BIJ (lh_lam k a) (lh_space k a b) (lh_el k (lh_pi k a b))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LH_SECTION_INVERSES) THEN
  REWRITE_TAC[BIJ; INJ; SURJ] THEN MESON_TAC[]);;
