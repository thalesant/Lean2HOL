(* Recover data identities from a single shared value. *)
let LH_INSTANCE_EQ = prove
 (`!k:num->A->bool. oc_sizes k
     ==> !us vs. MAP (lh_nat k) us = MAP (lh_nat k) vs <=> us = vs`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `lh_nat (k:num->A->bool)` INJECTIVE_MAP) THEN
  ASM_SIMP_TAC[LH_NAT_EQ] THEN MESON_TAC[]);;

let LH_FAMILY_EQ = prove
 (`!k:num->A->bool n us m h n' vs m' j. oc_sizes k
     ==> (lh_family k n us m h = lh_family k n' vs m' j <=>
          n = n' /\ us = vs /\ m = m' /\ h = j)`,
  SIMP_TAC[LH_FAMILY; LH_TUPLE_EQ; LH_TUPLE_VALID; ALL; ALL_MAP; o_DEF;
           LH_NAT_VALID; ALL_T; CONS_11; LH_NAT_EQ; LH_INSTANCE_EQ]);;

let LH_IND_SHARED = prove
 (`!k:num->A->bool r p s u q t v.
     oc_sizes k /\ lh_ind_carrier k r p s /\ lh_ind_carrier k u q t /\
     v IN lh_elts k s /\ v IN lh_elts k t
     ==> r = u /\ p = q`,
  REWRITE_TAC[LH_IND_CARRIER] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:A`) THEN FIRST_X_ASSUM(MP_TAC o SPEC `v:A`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (X_CHOOSE_THEN `xs:A list`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `ys:A list`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  ASM_SIMP_TAC[LH_NODE_EQ; LH_TUPLE_VALID; LH_TUPLE_EQ; ALL; LH_NAT_VALID; CONS_11] THEN
  MESON_TAC[]);;

let LH_FAMILY_SHARED = prove
 (`!k:num->A->bool n us m h p s n' vs m' j q t v.
     oc_sizes k /\ lh_ind_carrier k (lh_family k n us m h) p s /\
     lh_ind_carrier k (lh_family k n' vs m' j) q t /\
     v IN lh_elts k s /\ v IN lh_elts k t
     ==> n = n' /\ us = vs /\ m = m' /\ h = j /\ p = q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_IND_SHARED) THEN
  ASM_MESON_TAC[LH_FAMILY_EQ]);;

let LH_QUO_SHARED = prove
 (`!k:num->A->bool h a r s j u q t v.
     oc_sizes k /\ lh_quo_carrier k h a r s /\ lh_quo_carrier k j u q t /\
     v IN lh_elts k s /\ v IN lh_elts k t
     ==> h = j /\ a = u /\ r = q`,
  REWRITE_TAC[LH_QUO_CARRIER] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:A`) THEN FIRST_X_ASSUM(MP_TAC o SPEC `v:A`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[LH_QCLASS; LH_TAG_EQ; ALL; LH_NAT_VALID; CONS_11; LH_NAT_EQ] THEN
  MESON_TAC[]);;

(* Except for truth and products, a type carries enough information
   to recover the index of its unique class. *)
let LH_INDEX = new_definition
 `lh_index (k:num->A->bool) z =
    @i. lh_nat k i = HD (SND (lh_view k z))`;;

let LH_INDEX_TAG = prove
 (`!k:num->A->bool i j xs.
     oc_sizes k /\ ALL (lh_valid k) xs
     ==> lh_index k (lh_tag k j (CONS (lh_nat k i) xs)) = i`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LH_INDEX; LH_VIEW_TAG; ALL; LH_NAT_VALID; HD] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN ASM_SIMP_TAC[LH_NAT_EQ]);;

let LH_HOME = new_definition
 `lh_home (k:num->A->bool) z =
    if lh_label k z = 0 then 0
    else if lh_label k z = 2 then SUC (lh_index k z) else lh_index k z`;;

let LH_UNIQUE_HOME = prove
 (`!k:num->A->bool h z.
     oc_sizes k /\ z IN lh_class k h /\ ~(z = lh_top k) /\ ~(lh_label k z = 5)
     ==> lh_home k z = h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `h = 0` THENL
   [UNDISCH_TAC `z IN lh_class (k:num->A->bool) h` THEN
    ASM_REWRITE_TAC[LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT; NOT_IN_EMPTY] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[LH_HOME; LH_BASIC_LABELS]; ALL_TAC] THEN
  SUBGOAL_THEN `0 < h` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`k:num->A->bool`; `h:num`; `z:A`] LH_CLASS_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
    (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC)) THENL
   [ASM_SIMP_TAC[LH_HOME; LH_SORT; LH_LABEL_TAG; LH_INDEX_TAG; LH_NAT_VALID; ALL] THEN
    ASM_ARITH_TAC;
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_DATA_FIELDS) THEN
    ASM_SIMP_TAC[LH_HOME; LH_TY; LH_LABEL_TAG; LH_INDEX_TAG; LH_NAT_VALID; ALL] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ASM_MESON_TAC[LH_RAW_LABEL]]);;

let LH_SORT_SHARED = prove
 (`!k:num->A->bool i j z.
     oc_sizes k /\ ~(i = j) /\ z IN lh_class k i /\ z IN lh_class k j
     ==> z = lh_top k \/ ?a b. lh_proper k a b /\ z = lh_pi k a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `z = lh_top (k:num->A->bool)` THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `lh_label (k:num->A->bool) z = 5` THENL
   [ASM_MESON_TAC[LH_PRODUCT_LEVEL]; ASM_MESON_TAC[LH_UNIQUE_HOME]]);;
