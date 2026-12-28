(* Reading a previously constructed type needs no access to its history. *)
let LH_UNPAIR = new_definition
 `lh_unpair (k:num->A->bool) z =
    @p. lh_valid k (FST p) /\ lh_valid k (SND p) /\ z = lh_pair k (FST p) (SND p)`;;

let LH_UNPAIR_PAIR = prove
 (`!k:num->A->bool x y. oc_sizes k /\ lh_valid k x /\ lh_valid k y
     ==> lh_unpair k (lh_pair k x y) = (x,y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_UNPAIR] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN ASM_MESON_TAC[LH_PAIR_EQ]);;

let LH_ATOM_VIEW = new_definition
 `lh_atom_view (k:num->A->bool) n z =
    if lh_label k z = 3 then
      let xs = SND (lh_view k z) in
      let b = HD (TL xs) and d = HD (TL (TL xs)) in
      let ys = SND (lh_view k b) in
      if lh_label k b = 9 then
        lh_tag k 12 [HD ys;lh_get k (HD (TL ys)) (lh_nat k n)]
      else lh_tag k 11 [HD xs;FST (lh_unpair k d);SND (lh_unpair k d)]
    else z`;;

let LH_SHADE = new_recursive_definition num_RECURSION
 `(!k:num->A->bool z. lh_shade k 0 z =
      if lh_label k z = 5 then lh_tag k 13 [HD (SND (lh_view k z))]
      else lh_atom_view k 0 z) /\
  (!k n z. lh_shade k (SUC n) z =
      if lh_label k z = 5 then
        let xs = SND (lh_view k z) in
        let a = HD xs and g = HD (TL xs) in
        lh_tag k 14 [a;lh_graph k (lh_el k a) (\x. lh_shade k n (lh_get k g x))]
      else lh_atom_view k (SUC n) z)`;;

let LH_SHADE_ATOM = prove
 (`!k:num->A->bool n z.
     ~(lh_label k z = 5) ==> lh_shade k n z = lh_atom_view k n z`,
  GEN_TAC THEN INDUCT_TAC THEN SIMP_TAC[LH_SHADE]);;

let LH_SHADE_POINTS = prove
 (`!k:num->A->bool n. oc_sizes k ==>
    lh_shade k n (lh_bot k) = lh_bot k /\ lh_shade k n (lh_top k) = lh_top k /\
    (!i. lh_shade k n (lh_sort k i) = lh_sort k i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LH_SHADE_ATOM; LH_ATOM_VIEW; LH_BASIC_LABELS;
    ARITH_RULE `~(0=5) /\ ~(1=5) /\ ~(2=5)`] THEN CONV_TAC NUM_REDUCE_CONV);;

let LH_SHADE_IND = prove
 (`!k:num->A->bool n i r p d s.
     oc_sizes k /\ lh_valid k r /\ lh_valid k p /\ lh_valid k d /\ lh_valid k s
     ==> lh_shade k n (lh_ty k i (lh_tag k 9 [r;p]) d s) =
         lh_tag k 12 [r;lh_get k p (lh_nat k n)]`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LH_TY; LH_SHADE_ATOM; LH_ATOM_VIEW; LH_LABEL_TAG;
               LH_VIEW_TAG; LH_TAG_VALID; ALL; LH_NAT_VALID; LET_DEF; LET_END_DEF;
               HD; TL; ARITH_RULE `~(3=5)`]);;

let LH_SHADE_QUO = prove
 (`!k:num->A->bool n i a r s.
     oc_sizes k /\ lh_valid k a /\ lh_valid k r /\ lh_valid k s
     ==> lh_shade k n (lh_ty k i (lh_tag k 10 []) (lh_pair k a r) s) =
         lh_tag k 11 [lh_nat k i;a;r]`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LH_TY; LH_SHADE_ATOM; LH_ATOM_VIEW; LH_LABEL_TAG; LH_UNPAIR_PAIR;
               LH_VIEW_TAG; LH_TAG_VALID; LH_PAIR_ELTS; ALL; LH_NAT_VALID;
               LET_DEF; LET_END_DEF; HD; TL; ARITH_RULE `~(3=5) /\ ~(10=9)`]);;

let LH_SHADE_PI = prove
 (`!k:num->A->bool a b.
     oc_sizes k /\ lh_proper k a b ==>
     lh_shade k 0 (lh_pi k a b) = lh_tag k 13 [a] /\
     (!n. lh_shade k (SUC n) (lh_pi k a b) =
          lh_tag k 14 [a;lh_graph k (lh_el k a) (\x. lh_shade k n (b x))])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_SHADE; LH_PI_LABEL; LH_PI_VIEW; LET_DEF; LET_END_DEF; HD; TL] THEN
  GEN_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CONS_11] THEN MATCH_MP_TAC LH_GRAPH_CONG THEN
  ASM_SIMP_TAC[LH_FAMILY_READ]);;

let LH_PROFILE_ENTRY = prove
 (`!k:num->A->bool i p n.
     oc_sizes k /\ 0 < i /\ lh_profile k i p
     ==> lh_get k p (lh_nat k n) IN lh_stage k i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_PROFILE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_nat (k:num->A->bool) n IN IMAGE (lh_nat k) (:num)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
    ASM_MESON_TAC[LH_GET_GRAPH; LH_NATS_SMALL]]);;

let LH_IND_SHADE_SMALL = prove
 (`!k:num->A->bool i r p d s n.
     oc_sizes k /\ 0 < i /\ lh_profile k i p /\ lh_ind_carrier k r p s /\
     lh_tag k 9 [r;p] IN lh_stage k i /\ d IN lh_stage k i /\ s IN lh_stage k i
     ==> lh_shade k n (lh_ty k i (lh_tag k 9 [r;p]) d s) IN lh_stage k i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_IND_CARRIER] THEN STRIP_TAC THEN
  SUBGOAL_THEN `r IN lh_stage (k:num->A->bool) i` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`9`;`[r:A;p]`] LH_TAG_STAGE_IFF) THEN
    ASM_REWRITE_TAC[ALL] THEN MESON_TAC[];
    ASM_SIMP_TAC[LH_SHADE_IND; ISPECL [`k:num->A->bool`;`i:num`] LH_STAGE_VALID; LH_TAG_STAGE; ALL; LH_PROFILE_ENTRY]]);;

let LH_QUO_SHADE_SMALL = prove
 (`!k:num->A->bool i a r s n.
     oc_sizes k /\ 0 < i /\ lh_quo_carrier k i a r s /\
     lh_pair k a r IN lh_stage k i /\ s IN lh_stage k i
     ==> lh_shade k n (lh_ty k i (lh_tag k 10 []) (lh_pair k a r) s) IN lh_stage k i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_QUO_CARRIER] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_SHADE_QUO; ISPECL [`k:num->A->bool`;`i:num`] LH_STAGE_VALID] THEN MATCH_MP_TAC LH_TAG_STAGE THEN
  ASM_SIMP_TAC[ALL; LH_NAT_STAGE] THEN ASM_MESON_TAC[LH_PAIR_BELOW; LH_TC_STAGE]);;

let LH_DATA_SHADE = prove
 (`!k:num->A->bool i b d s n.
     oc_sizes k /\ 0 < i /\ lh_data k i b d s
     ==> lh_shade k n (lh_ty k i b d s) IN lh_stage k i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_DATA] THEN STRIP_TAC THEN
  ASM_MESON_TAC[LH_IND_SHADE_SMALL; LH_QUO_SHADE_SMALL]);;

let LH_VISIBLE = new_definition
 `lh_visible (k:num->A->bool) h a <=> ?i. i <= h /\ a IN lh_class k i`;;

let LH_VISIBLE_SIZE = prove
 (`!k:num->A->bool h a. oc_sizes k /\ 0 < h /\ lh_visible k h a
     ==> a IN lh_stage k h /\ lh_small k h (lh_el k a)`,
  REWRITE_TAC[LH_VISIBLE] THEN MESON_TAC[LH_SIZE]);;

let LH_VISIBLE_CASES = prove
 (`!k:num->A->bool h z.
    oc_sizes k /\ lh_visible k h z ==>
    z = lh_bot k \/ z = lh_top k \/ (?i. z = lh_sort k i) \/
    (?i b d s. 0 < i /\ i <= h /\ lh_data k i b d s /\ z = lh_ty k i b d s) \/
    (?a b. lh_proper k a b /\ lh_visible k h a /\
           (!x. x IN lh_el k a ==> lh_visible k h (b x)) /\ z = lh_pi k a b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_VISIBLE] THEN STRIP_TAC THEN
  ASM_CASES_TAC `i = 0` THENL
   [ASM_MESON_TAC[LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`z:A`] LH_CLASS_POS) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < i <=> ~(i = 0)`] THEN
  STRIP_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[]; ALL_TAC] THEN
  REPLICATE_TAC 4 DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`a:A`;`b:A->A`] THEN
  ASM_REWRITE_TAC[LH_PROPER] THEN
  SUBGOAL_THEN `i' <= h /\ j <= h` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_MESON_TAC[LH_TYPED]]);;

let LH_SHADE_SMALL = prove
 (`!k:num->A->bool h. oc_sizes k /\ 0 < h ==>
    !n z. lh_visible k h z ==> lh_shade k n z IN lh_stage k h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  (MP_TAC(ISPECL [`k:num->A->bool`;`h:num`;`z:A`] LH_VISIBLE_CASES) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
    [ASM_SIMP_TAC[LH_SHADE_POINTS; LH_BASIC_STAGE];
     ASM_SIMP_TAC[LH_SHADE_POINTS; LH_BASIC_STAGE];
     ASM_SIMP_TAC[LH_SHADE_POINTS; LH_BASIC_STAGE];
     ASM_REWRITE_TAC[] THEN
     ASM_MESON_TAC[LH_DATA_SHADE; REWRITE_RULE[SUBSET] LH_STAGE_MONOTONE];
     SUBGOAL_THEN `a IN lh_stage (k:num->A->bool) h /\ lh_small k h (lh_el k a)`
       STRIP_ASSUME_TAC THENL
      [ASM_SIMP_TAC[LH_VISIBLE_SIZE]; ALL_TAC] THEN
     ASM_SIMP_TAC[LH_SHADE_PI] THEN MATCH_MP_TAC LH_TAG_STAGE THEN
     ASM_REWRITE_TAC[ALL] THEN ASM_MESON_TAC[LH_GRAPH_PACK]]));;
