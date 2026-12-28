(* The guard is independent for each designation, including a history
   with Bool but no Nat. A missing role's arbitrary id is never used. *)
let LH_ROLE_MASK = new_definition
 `lh_role_mask (k:num->A->bool) w e x <=>
    (lh_present e lh_nat_roles /\ x IN lh_el k (lh_val w e lh_r_nat)) \/
    (lh_present e lh_bool_roles /\ x IN lh_el k (lh_val w e lh_r_bool))`;;

let LH_ROLE_NUM_MASK = prove
 (`!k:num->A->bool w e. lh_present e lh_nat_roles
    ==> lh_num_mask k w e (lh_role_mask k w e)`,
  REWRITE_TAC[LH_NUM_MASK; LH_ROLE_MASK] THEN MESON_TAC[]);;

let LH_MASKED_CARRIER = prove
 (`!k:num->A->bool raw next cap l x.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler cap l /\ lh_role_mask k w e x
    ==> ?c p s. ((lh_present e lh_nat_roles /\ c = lh_id_of e lh_r_nat) \/
                 (lh_present e lh_bool_roles /\ c = lh_id_of e lh_r_bool)) /\
                lh_ind_carrier k (lh_family k c [] 0 1) p s /\ x IN lh_elts k s`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `?c. ((lh_present (lh_record_run [] l) lh_nat_roles /\
            c = lh_id_of (lh_record_run [] l) lh_r_nat) \/
           (lh_present (lh_record_run [] l) lh_bool_roles /\
            c = lh_id_of (lh_record_run [] l) lh_r_bool)) /\
         x IN lh_el (k:num->A->bool)
          (lh_prefix_table k raw (lh_with_roots k next) l (lh_global c []) [])`
    STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_ROLE_MASK; LH_VAL]) THEN ASM_MESON_TAC[];
    ALL_TAC; ALL_TAC] THEN
  EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `raw:lh_symbol->A`; `next:lh_item list->(lh_symbol->A list->A)->
    lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`; `cap:num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`; `c:num`]
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CLOSED_CARRIER)) THEN
  (ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;
      `cap:num`; `[]:lh_item list`] LH_NUMERAL_PROGRAM) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
    ASM_REWRITE_TAC[MEM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_NAT_ROLES; LH_BOOL_ROLES; LH_PRESENT; ALL]) THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[]]));;

let LH_HISTORY_CLEARANCE = prove
 (`!k:num->A->bool raw next cap l.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let N = lh_role_mask k (lh_prefix_table k raw handler l) e in
    lh_prefix_ready k raw handler cap l
    ==> (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
        (!n us m h p s x.
          lh_ind_carrier k (lh_family k n us m h) p s /\ x IN lh_elts k s /\
          (lh_present e lh_nat_roles ==> ~(n = lh_id_of e lh_r_nat)) /\
          (lh_present e lh_bool_roles ==> ~(n = lh_id_of e lh_r_bool)) ==> ~N x)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `raw:lh_symbol->A`; `next:lh_item list->(lh_symbol->A list->A)->
    lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`; `cap:num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`]
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_MASKED_CARRIER)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_THEN(fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    SUBGOAL_THEN `lh_label (k:num->A->bool) x = 7` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_IND_LABEL]; ASM_MESON_TAC[LH_BASIC_LABELS; ARITH_RULE `~(4 = 7)`];
      ASM_MESON_TAC[LH_IND_LABEL]; ASM_MESON_TAC[LH_BASIC_LABELS; ARITH_RULE `~(4 = 7)`]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    ASM_MESON_TAC[LH_FAMILY_SHARED]]);;
