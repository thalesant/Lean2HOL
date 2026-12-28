let LH_EXTEND_NIL = prove
 (`!k:num->A->bool d. oc_sizes k ==> lh_extend_tuple k d (lh_tuple k []) = d`,
  SIMP_TAC[LH_EXTEND_TUPLE; LH_UNTUPLE_TUPLE; ALL; REVERSE; ITLIST]);;

let LH_VIS_MEMBER = prove
 (`!k:num->A->bool n a x. oc_sizes k /\ lh_visible k n a /\ x IN lh_el k a
    ==> lh_valid k x`,
  REWRITE_TAC[LH_VISIBLE] THEN MESON_TAC[LH_ELEMENT_VALID]);;

let LH_TYPED_SAMPLES = prove
 (`!ds k:num->A->bool v d h x.
    oc_sizes k /\ lh_bounded k v h d ds /\ x IN lh_samples k v d ds
    ==> ?xs. x = lh_tuple k xs /\ ALL (lh_valid k) xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_BOUNDED; LH_SAMPLES; IN_SING; LH_IN_SIGMA] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL [ASM_MESON_TAC[ALL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;
    `lh_push (x':A) d`;`h':num`;`y:A`]) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `CONS (x':A) xs` THEN
  ASM_REWRITE_TAC[LH_TUPLE; ALL] THEN ASM_MESON_TAC[LH_VIS_MEMBER]);;

let LH_TYPED_CHOICES = prove
 (`!zs k:num->A->bool v d h x.
    oc_sizes k /\ lh_layout k v h d zs /\ x IN lh_choices k v d zs
    ==> ?xs. x = lh_tuple k xs /\ ALL (lh_valid k) xs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LH_CHOICES; IN_SING] THEN MESON_TAC[ALL]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_LAYOUT; LH_CHOICES; LH_SLOT_CASE; LH_IN_SIGMA] THEN
  REPEAT STRIP_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `?xs. y = lh_tuple (k:num->A->bool) xs /\ ALL (lh_valid k) xs`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `CONS (x':A) xs` THEN
  ASM_REWRITE_TAC[LH_TUPLE; ALL] THEN ASM_MESON_TAC[LH_VIS_MEMBER]);;

let LH_LATER_CHOICE = prove
 (`!zs k:num->A->bool v d j x y l.
   oc_sizes k /\ lh_layout k v l d zs /\ x IN lh_choices k v d zs /\ y IN lh_ports k v d zs j x
   ==> j <= lh_row_number k y`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LH_PORTS; NOT_IN_EMPTY]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_LAYOUT; LH_CHOICES; LH_PORTS; LH_SLOT_CASE; LH_IN_SIGMA; IN_UNION; IN_IMAGE] THEN
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `lh_valid (k:num->A->bool) x' /\ lh_valid k y'` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_VIS_MEMBER; LH_TYPED_CHOICES; LH_TUPLE_VALID]; ALL_TAC] THEN
    UNDISCH_TAC `y IN lh_ports (k:num->A->bool) v (lh_push (FST (lh_unpair k x)) d) t (SUC j) (SND (lh_unpair k x))` THEN
    ASM_SIMP_TAC[LH_UNPAIR_PAIR] THEN ASM_MESON_TAC[ARITH_RULE `SUC j <= m ==> j <= m`];
    SUBGOAL_THEN `lh_valid (k:num->A->bool) x'` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_TYPED_SAMPLES; LH_TUPLE_VALID]; ASM_SIMP_TAC[LH_NUMBERED_PAIR; LE_REFL]];
    ASM_MESON_TAC[ARITH_RULE `SUC j <= m ==> j <= m`]]);;
