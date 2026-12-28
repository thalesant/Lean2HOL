(* Section 3.3. A noncollapsed product determines its whole family on
   its own domain, even when its carrier happens to be empty. *)
let LH_PROPER = new_definition
 `lh_proper (k:num->A->bool) a b <=>
    (?i j. lh_typed k i j a b) /\ ~lh_collapses k a b`;;

let LH_PI_VIEW = prove
 (`!k:num->A->bool a b. oc_sizes k /\ lh_proper k a b
     ==> lh_view k (lh_pi k a b) =
         (5,[a; lh_graph k (lh_el k a) b;
             lh_code k (lh_functions k a (lh_el k a) (lh_el k o b))])`,
  REWRITE_TAC[LH_PROPER] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_PI; LH_RAW; LH_PROD] THEN
  MATCH_MP_TAC LH_VIEW_TAG THEN REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[LH_TYPED_BOUND; LH_RAW_FIELDS]);;

let LH_PI_LABEL = prove
 (`!k:num->A->bool a b. oc_sizes k /\ lh_proper k a b
     ==> lh_label k (lh_pi k a b) = 5`,
  SIMP_TAC[LH_LABEL; LH_PI_VIEW]);;

let LH_FAMILY_READ = prove
 (`!k:num->A->bool a b. oc_sizes k /\ lh_proper k a b
     ==> !x. x IN lh_el k a ==> lh_get k (lh_graph k (lh_el k a) b) x = b x`,
  REWRITE_TAC[LH_PROPER] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?h. lh_ready (k:num->A->bool) h a (lh_el k a) b (lh_el k o b)`
  MP_TAC THENL [ASM_MESON_TAC[LH_TYPED_BOUND]; ALL_TAC] THEN
  REWRITE_TAC[LH_READY] THEN ASM_MESON_TAC[LH_GET_GRAPH]);;

let LH_PI_EQ = prove
 (`!k:num->A->bool a b u c.
     oc_sizes k /\ lh_proper k a b /\ lh_proper k u c
     ==> (lh_pi k a b = lh_pi k u c <=>
          a = u /\ !x. x IN lh_el k a ==> b x = c x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `lh_view (k:num->A->bool)`) THEN
    ASM_SIMP_TAC[LH_PI_VIEW; PAIR_EQ; CONS_11] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    ASM_MESON_TAC[LH_FAMILY_READ];
    MESON_TAC[LH_PI_CONG]]);;

let LH_MEMBER_DOMAIN = prove
 (`!k:num->A->bool a b z.
     oc_sizes k /\ lh_proper k a b /\ z IN lh_el k (lh_pi k a b)
     ==> HD (SND (lh_view k z)) = a`,
  REWRITE_TAC[LH_PROPER] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?f. lh_section (k:num->A->bool) a b f /\ z = lh_lam k a f`
  MP_TAC THENL [ASM_MESON_TAC[LH_PI_MEMBER]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `z = lh_fn (k:num->A->bool) a (lh_graph k (lh_el k a) f) /\
                lh_valid k a /\ lh_valid k (lh_graph k (lh_el k a) f)`
  MP_TAC THENL [ASM_MESON_TAC[LH_SECTION_FN; LH_SECTION_BOUND]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[LH_FN; LH_VIEW_TAG; ALL; HD]);;

let LH_PI_SHARED = prove
 (`!k:num->A->bool a b u c.
     oc_sizes k /\ lh_proper k a b /\ lh_proper k u c
     ==> ((?z. z IN lh_el k (lh_pi k a b) /\ z IN lh_el k (lh_pi k u c)) <=>
          a = u /\ !x. x IN lh_el k a ==> ?v. v IN lh_el k (b x) /\ v IN lh_el k (c x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `a:A = u` ASSUME_TAC THENL [ASM_MESON_TAC[LH_MEMBER_DOMAIN]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXISTS_TAC `lh_app (k:num->A->bool) z x` THEN
    ASM_MESON_TAC[LH_PROPER; LH_APP_IN];
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) MP_TAC) THEN
    CONV_TAC (LAND_CONV (REWRITE_CONV[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
    DISCH_THEN(X_CHOOSE_TAC `f:A->A`) THEN EXISTS_TAC `lh_lam (k:num->A->bool) a f` THEN
    CONJ_TAC THEN MATCH_MP_TAC LH_LAM_IN THEN ASM_MESON_TAC[LH_SECTION; LH_PROPER]]);;

(* A rule witness may choose arbitrary fiber sets outside the domain. *)
let LH_RAW_PI = prove
 (`!k:num->A->bool a d b e.
     d = lh_el k a /\ (!x. x IN d ==> e x = lh_el k (b x)) /\
     ~(!x. x IN d ==> b x IN lh_truths k)
     ==> lh_raw k a d b e = lh_pi k a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `lh_sections (k:num->A->bool) (lh_el k a) e =
                lh_sections k (lh_el k a) (lh_el k o b)` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_SECTIONS_CONG THEN ASM_SIMP_TAC[o_THM];
    ASM_REWRITE_TAC[LH_PI; LH_COLLAPSES; LH_RAW; LH_FUNCTIONS]]);;

let LH_PRODUCT_LEVEL = prove
 (`!k:num->A->bool h z.
     oc_sizes k /\ z IN lh_class k h /\ lh_label k z = 5
     ==> ?i j a b. 0 < j /\ MAX i j = h /\ lh_typed k i j a b /\
                   lh_proper k a b /\ z = lh_pi k a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < h` ASSUME_TAC THENL
   [ASM_CASES_TAC `h = 0` THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    UNDISCH_TAC `z IN lh_class (k:num->A->bool) h` THEN
    ASM_REWRITE_TAC[LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[LH_BASIC_LABELS; ARITH_RULE `~(5=0) /\ ~(5=1)`]; ALL_TAC] THEN
  UNDISCH_TAC `z IN lh_class (k:num->A->bool) h` THEN
  ASM_SIMP_TAC[LH_CLASS_RULE] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[LH_BASIC_LABELS; ARITH_RULE `~(5=1)`];
    ASM_MESON_TAC[LH_BASIC_LABELS; ARITH_RULE `~(5=2)`];
    ASM_MESON_TAC[LH_DATA_LABEL; ARITH_RULE `~(5=3)`];
    MAP_EVERY EXISTS_TAC [`i:num`; `j:num`; `a:A`; `b:A->A`] THEN
    SUBGOAL_THEN `lh_typed (k:num->A->bool) i j a b` ASSUME_TAC THENL
     [REWRITE_TAC[LH_TYPED] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[LH_PROPER; LH_COLLAPSES] THEN
    ASM_MESON_TAC[LH_RAW_PI]]);;

let LH_PI_LEVELS = prove
 (`!k:num->A->bool a b h.
     oc_sizes k /\ lh_proper k a b
     ==> (lh_pi k a b IN lh_class k h <=>
          ?i j. 0 < j /\ MAX i j = h /\ lh_typed k i j a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`k:num->A->bool`; `h:num`; `lh_pi (k:num->A->bool) a b`] LH_PRODUCT_LEVEL) THEN
    ASM_SIMP_TAC[LH_PI_LABEL] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
     (X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `c:A->A` STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`i:num`; `j:num`] THEN
    SUBGOAL_THEN `a = u /\ !x. x IN lh_el (k:num->A->bool) a ==> (b:A->A) x = c x`
    (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC) THENL
     [ASM_MESON_TAC[LH_PI_EQ];
      UNDISCH_TAC `lh_typed (k:num->A->bool) i j a c` THEN
      ASM_REWRITE_TAC[LH_TYPED] THEN ASM_MESON_TAC[]];
    ASM_MESON_TAC[LH_PI_RAW_FORM; LH_PROPER]]);;

let LH_DATA_CLASS = prove
 (`!k:num->A->bool h b d s.
     oc_sizes k /\ lh_data k h b d s ==> lh_ty k h b d s IN lh_class k h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < h` ASSUME_TAC THENL [ASM_MESON_TAC[LH_DATA_STAGE; LH_STAGE_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_CLASS_RULE] THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`b:A`; `d:A`; `s:A`] THEN ASM_REWRITE_TAC[]);;

(* The final rule has no auxiliary table, side condition on size,
   or arbitrary choices of fiber sets off the domain. *)
let LH_CLASS_POS = prove
 (`!k:num->A->bool h z. oc_sizes k /\ 0 < h
     ==> (z IN lh_class k h <=>
          z = lh_top k \/ z = lh_sort k (h-1) \/
          (?b d s. lh_data k h b d s /\ z = lh_ty k h b d s) \/
          (?i j a b. 0 < j /\ MAX i j = h /\ lh_typed k i j a b /\
                     ~lh_collapses k a b /\ z = lh_pi k a b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`k:num->A->bool`; `h:num`; `z:A`] LH_CLASS_SHAPE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(MATCH_MP_TAC MONO_OR THEN
      CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC]) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `lh_label (k:num->A->bool) z = 5` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_RAW_LABEL]; ALL_TAC] THEN
    MP_TAC(SPECL [`k:num->A->bool`; `h:num`; `z:A`] LH_PRODUCT_LEVEL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    REWRITE_TAC[LH_PROPER] THEN MESON_TAC[];
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC)) THENL
     [ASM_REWRITE_TAC[LH_TOP_CLASS];
      ASM_SIMP_TAC[LH_SORT_CLASS] THEN ASM_ARITH_TAC;
      ASM_MESON_TAC[LH_DATA_CLASS];
      ASM_MESON_TAC[LH_PI_RAW_FORM]]]);;
