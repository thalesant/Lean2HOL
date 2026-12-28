(* Complete inputs, including empty products, and ordinary choices
   must land at indices legal for the original parameter assignment. *)
let LH_FIELD_LEGAL = prove
 (`!zs k:num->A->bool w e exp m r cap p fs ps h g c u i js ss slots ts d base j x.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_check_families e m r cap fs ps h /\
    lh_fits k w r c d /\ lh_track_params ps base c d /\
    lh_field_trace exp m r cap p (lh_derives e m r cap) fs ps h g c u i js zs ss slots ts /\
    x IN lh_choices k (lh_eval k w r) d slots
    ==> lh_index_domain k w r base fs
          (lh_index_at (lh_eval k w r) (lh_extend_tuple k d x) i ts) /\
        (!y. y IN lh_ports k (lh_eval k w r) d slots j x ==>
           lh_index_domain k w r base fs (lh_port_target k (lh_eval k w r) d slots j x y))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_FIELD_TRACE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `x IN lh_choices (k:num->A->bool) (lh_eval k w r) d slots` THEN
  ASM_REWRITE_TAC[LH_CHOICES; LH_SLOT_CASE; IN_SING; LH_IN_SIGMA] THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[LH_EXTEND_NIL; LH_PORTS; NOT_IN_EMPTY] THEN
    MATCH_MP_TAC LH_TRACE_LEGAL THEN ASM_MESON_TAC[LH_TRACK_PARAMS];
    SUBGOAL_THEN `lh_valid (k:num->A->bool) x' /\ lh_fits k w r (lh_ext c b) (lh_push x' d)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_U4_CAP; LH_VIS_MEMBER; LH_U4_PUSH]; ALL_TAC] THEN
    SUBGOAL_THEN `?xs. y = lh_tuple (k:num->A->bool) xs /\ ALL (lh_valid k) xs` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_FIELD_CAP; LH_TYPED_CHOICES]; ALL_TAC] THEN
    SUBGOAL_THEN `lh_extend_tuple (k:num->A->bool) d x = lh_extend_tuple k (lh_push x' d) y /\
                  lh_unpair k x = (x',y)` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:num->A->bool`;`d:num->A`;`x':A`;`xs:A list`] LH_EXTEND_TUPLE_CONS) THEN
      ASM_SIMP_TAC[LH_TUPLE; LH_UNPAIR_PAIR; LH_TUPLE_VALID]; ALL_TAC] THEN
    ASM_REWRITE_TAC[LH_PORTS; LH_PORT_TARGET; LH_SLOT_CASE; FST; SND] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[LH_TRACK_PUSH];
    ALL_TAC] THEN
  SUBGOAL_THEN `lh_index_domain (k:num->A->bool) w r base fs
          (lh_index_at (lh_eval k w r) (lh_extend_tuple k d x) i ts) /\
        (!y. y IN lh_ports k (lh_eval k w r) d tail (SUC j) x ==>
           lh_index_domain k w r base fs (lh_port_target k (lh_eval k w r) d tail (SUC j) x y))`
  STRIP_ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_PORTS; LH_PORT_TARGET; LH_SLOT_CASE; IN_UNION; IN_IMAGE] THEN
  GEN_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `lh_valid (k:num->A->bool) x'` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_INPUT_CAP; LH_TYPED_SAMPLES; LH_TUPLE_VALID]; ALL_TAC] THEN
    ASM_SIMP_TAC[LH_NUMBERED_PAIR] THEN MATCH_MP_TAC LH_INPUT_LEGAL THEN ASM_MESON_TAC[];
    SUBGOAL_THEN `SUC j <= lh_row_number (k:num->A->bool) y` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_LATER_CHOICE; LH_FIELD_CAP];
      ASM_SIMP_TAC[ARITH_RULE `SUC j <= n ==> ~(n = j)`]]]);;
