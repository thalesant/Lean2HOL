let LH_LINKS = new_definition
 `lh_links (k:num->A->bool) v d slots j x (b:A->B) code <=>
    !y. y IN lh_ports k v d slots j x ==> b y = code (lh_port_target k v d slots j x y)`;;

let LH_LINKS_TAIL = prove
 (`!k:num->A->bool v d i ds ts tail j x b code.
    oc_sizes k /\ lh_wired k v d tail (SUC j) x b /\
    lh_links k v d (CONS (lh_branch i ds ts) tail) j x b code
    ==> lh_links k v d tail (SUC j) x b code /\
        (!xs. ALL (lh_valid k) xs /\ lh_tuple k xs IN lh_samples k v d ds ==>
          b (lh_pair k (lh_nat k j) (lh_tuple k xs)) =
          code (lh_index_at v (lh_extend_tuple k d (lh_tuple k xs)) i ts))`,
  REWRITE_TAC[LH_LINKS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `SUC j <= lh_row_number (k:num->A->bool) y` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_WIRED_LATER]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:A`) THEN
    ASM_SIMP_TAC[LH_PORTS; LH_PORT_TARGET; LH_SLOT_CASE; IN_UNION;
       ARITH_RULE `SUC j <= i ==> ~(i = j)`];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`d:num->A`;`i:num`;
      `ds:lh_term list`;`ts:lh_term list`;`tail:lh_slot list`;`j:num`;`x:A`;
      `lh_tuple (k:num->A->bool) xs`] LH_BRANCH_TARGET) THEN
    ASM_SIMP_TAC[LH_TUPLE_VALID] THEN ASM_MESON_TAC[]]);;

let LH_WIRE_ALIGNED = prove
 (`!zs k:num->A->bool v e exp m r cap p fs ps h g c u i js ss slots ts d base n z j x b code.
    oc_sizes k /\ lh_realization k v e m r cap /\ lh_check_families e m r cap fs ps h /\
    lh_fits k v r c d /\ lh_track_params ps base c d /\ lh_full_params ps base n z /\
    lh_completes k v r m fs ps base code /\
    lh_field_trace exp m r cap p (lh_derives e m r cap) fs ps h g c u i js zs ss slots ts /\
    lh_wired k (lh_eval k v r) d slots j x b /\
    lh_links k (lh_eval k v r) d slots j x b code
    ==> lh_aligned k v r m fs ps n z d slots j x b`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_FIELD_TRACE] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)))))))) THEN
  ASM_REWRITE_TAC[LH_WIRED; LH_ALIGNED; LH_SLOT_CASE; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`exp:lh_item list`;`cap:num`;`p:lh_goal->bool`;
      `h':lh_level`;`lh_ext g a`;`lh_ext c b'`;`lh_rup u`;`i:num`;`js:lh_term list`;
      `rest:lh_shape list`;`ts:lh_term list`;`base:num->A`;`code:num#A list->A`] THEN
    ASM_SIMP_TAC[LH_U4_PUSH; LH_TRACK_PUSH; LH_FULL_PUSH] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_LINKS; LH_PORTS; LH_PORT_TARGET; LH_SLOT_CASE]) THEN
    ASM_REWRITE_TAC[LH_LINKS];
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_LINKS_TAIL o
      (fun th -> CONJ (ASSUME `oc_sizes (k:num->A->bool)`)
       (CONJ (ASSUME `lh_wired (k:num->A->bool) (lh_eval k v r) d tail (SUC j) x b`) th))) THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] LH_COMPLETE_INPUT) THEN
      ASM_MESON_TAC[];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[LH_FULL_PUSH]]]);;
