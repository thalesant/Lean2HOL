(* Separation concerns equality of sort codes. Different positive levels
   may have common elements, as recorded in the final two clauses. *)
let LH_SEPARATION_LAWS = new_definition
 `lh_separation_laws (k:num->A->bool) <=>
    (!i j. lh_sort k i = lh_sort k j <=> i = j) /\
    lh_kind k (lh_star k) = 4 /\ lh_el k (lh_top k) = {lh_star k} /\
    (!i a. a IN lh_class k i ==>
       (lh_star k IN lh_el k a <=> a = lh_top k) /\
       (a = lh_top k \/ ?j. j IN {2,6,7,8} /\ !v. v IN lh_el k a ==> lh_kind k v = j)) /\
    (!n us m h p s n' vs m' j q t v.
       lh_ind_carrier k (lh_family k n us m h) p s /\
       lh_ind_carrier k (lh_family k n' vs m' j) q t /\
       v IN lh_elts k s /\ v IN lh_elts k t
       ==> n = n' /\ us = vs /\ m = m' /\ h = j /\ p = q) /\
    (!h a r s j u q t v.
       lh_quo_carrier k h a r s /\ lh_quo_carrier k j u q t /\
       v IN lh_elts k s /\ v IN lh_elts k t
       ==> h = j /\ a = u /\ r = q) /\
    (!a b u c. lh_proper k a b /\ lh_proper k u c
       ==> (lh_pi k a b = lh_pi k u c <=> a = u /\ !x. x IN lh_el k a ==> b x = c x) /\
           ((?z. z IN lh_el k (lh_pi k a b) /\ z IN lh_el k (lh_pi k u c)) <=>
             a = u /\ !x. x IN lh_el k a ==> ?v. v IN lh_el k (b x) /\ v IN lh_el k (c x))) /\
    (!i j z. ~(i = j) /\ z IN lh_class k i /\ z IN lh_class k j
       ==> z = lh_top k \/ ?a b. lh_proper k a b /\ z = lh_pi k a b) /\
    (!a b h. lh_proper k a b ==> (lh_pi k a b IN lh_class k h <=>
          ?i j. 0 < j /\ MAX i j = h /\ lh_typed k i j a b))`;;

let LH_MODEL_SEPARATION = prove
 (`!k:num->A->bool. oc_sizes k ==> lh_separation_laws k`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_SEPARATION_LAWS] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[LH_SORT_EQ];ASM_SIMP_TAC[LH_STAR_KIND];ASM_SIMP_TAC[LH_EL_POINTS];
    REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC LH_PROOF_POINT THEN ASM_MESON_TAC[];
      MATCH_MP_TAC LH_CARRIER_KIND THEN ASM_MESON_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[LH_FAMILY_SHARED];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[LH_QUO_SHARED];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[LH_PI_EQ;LH_PI_SHARED];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[LH_SORT_SHARED];
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[LH_PI_LEVELS]]);;

let LH_CHECKED_QUOTIENT = prove
 (`!k:num->A->bool raw limit xs e w u c i a r s.
    let q = lh_app k (u (lh_global c [i]) []) a in
    lh_history_inv k raw limit xs e w /\ lh_agrees (lh_vocab e) w u /\
    MEM (lh_roleof lh_r_quot c) e /\ MEM (lh_checked c [i]) e /\
    0 < i /\ a IN lh_class k i /\ r IN lh_el k (lh_reltype k a) /\ s IN lh_el k (lh_reltype k a)
    ==> (lh_app k q r = lh_app k q s <=> r = s) /\
        (~(r = s) ==> DISJOINT (lh_el k (lh_app k q r)) (lh_el k (lh_app k q s)))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun p -> STRIP_ASSUME_TAC p THEN
    let facts = CONJUNCTS p in
    let sized = hd(CONJUNCTS(MATCH_MP LH_HISTORY_INV_ELIM (hd facts))) in
    ASSUME_TAC sized THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2(REWRITE_RULE[LH_DELIVERS;LH_NEXT_ARG]
      (MATCH_MP (ISPECL [`k:num->A->bool`;`i:num`] LH_QUOT_VALUE_FULL) sized)))) THEN
    MP_TAC(SPECL [`lh_r_quot`;`c:num`;`[i:num]`] (REWRITE_RULE[LH_QUOTIENT_ENTRIES]
      (MATCH_MP LH_QUOTIENT_ENTRIES_AGREE
       (CONJ (MATCH_MP LH_HISTORY_QUOTIENT_ENTRIES (hd facts)) (el 1 facts)))))) THEN
  ASM_REWRITE_TAC[LH_QUOTIENT_ROLES;MEM;LH_QUOTIENT_OPERATION;LH_FROM_LIST;LENGTH;LT;EL;HD] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[LH_EL_POINTS;LH_QUOT_RECOVER]);;

let LH_INTERPRETATION = new_definition
 `lh_interpretation (k:num->A->bool) e w <=>
    lh_live k e w /\ lh_separation_laws k /\
    (!m r cap g x y t d. lh_derives e m r cap (lh_eq g x y t) /\ lh_fits k w r g d
       ==> lh_eval k w r d x = lh_eval k w r d y /\
           lh_eval k w r d x IN lh_el k (lh_eval k w r d t)) /\
    (!m r cap g i j t d.
       lh_derives e m r cap (lh_eq g (lh_sort_tm i) (lh_sort_tm j) t) /\ lh_fits k w r g d
       ==> lh_leval r i = lh_leval r j) /\
    (!u c i a r s. let q = lh_app k (u (lh_global c [i]) []) a in
       lh_agrees (lh_vocab e) w u /\ MEM (lh_roleof lh_r_quot c) e /\ MEM (lh_checked c [i]) e /\
       0 < i /\ a IN lh_class k i /\ r IN lh_el k (lh_reltype k a) /\ s IN lh_el k (lh_reltype k a)
       ==> (lh_app k q r = lh_app k q s <=> r = s) /\
           (~(r = s) ==> DISJOINT (lh_el k (lh_app k q r)) (lh_el k (lh_app k q s))))`;;

let LH_HISTORY_COROLLARIES = prove
 (`!k:num->A->bool raw limit xs e w.
    lh_history_inv k raw limit xs e w ==> lh_interpretation k e w`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun inv ->
    let facts = CONJUNCTS(MATCH_MP LH_HISTORY_INV_ELIM inv) in
    REWRITE_TAC[LH_INTERPRETATION] THEN REPEAT CONJ_TAC THENL
     [ACCEPT_TAC(el 5 facts);ACCEPT_TAC(MATCH_MP LH_MODEL_SEPARATION (hd facts));
      MP_TAC(last facts) THEN REWRITE_TAC[LH_HOLDS;LH_SAT] THEN MESON_TAC[];
      ASSUME_TAC(hd facts) THEN MP_TAC(el 5 facts) THEN REWRITE_TAC[LH_LIVE] THEN
      ASM_MESON_TAC[LH_SORT_SEPARATION];
      REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_CHECKED_QUOTIENT) THEN
      MAP_EVERY EXISTS_TAC [`raw:lh_symbol->A`;`limit:num`;`xs:(lh_tx#lh_item list#(lh_item list)list)list`;
                            `e:lh_item list`;`w:lh_symbol->A list->A`] THEN
      ASM_REWRITE_TAC[inv]]));;
