(* No existence premise about a member of the carrier. *)
let LH_READ_HEADER_LABEL = prove
 (`!k:num->A->bool h r p d s.
    oc_sizes k /\ lh_data k h (lh_tag k 9 [r;p]) d s /\
    lh_ind_carrier k r p s
    ==> SND (lh_view k (EL 1 (SND (lh_view k
          (lh_ty k h (lh_tag k 9 [r;p]) d s))))) = [r;p]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ALL (lh_valid (k:num->A->bool)) [lh_nat k h;lh_tag k 9 [r;p];d;s] /\
    ALL (lh_valid k) [r;p]` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN ASM_MESON_TAC[LH_DATA; LH_IND_CARRIER;
      LH_NAT_VALID; LH_STAGE_VALID];
    ASM_SIMP_TAC[LH_TY; LH_VIEW_TAG; ARITH_RULE `1 = SUC 0`; EL; HD; TL]]);;

(* At legal indices combine LH_PUBLIC_AT with restoration. Outside,
   the fallback supplied to lh_loaded_code is the descriptor itself. *)
let LH_RESTORED_LOADED = prove
 (`!k:num->A->bool w u e m r cap fs ps h xs d c public.
    lh_prepared e /\ lh_agrees (lh_vocab e) w u /\
    lh_check_families e m r cap fs ps h /\
    (!z. lh_index_domain k w r d fs z ==>
         lh_loaded_code k u r m fs xs d c z = public z) /\
    (!z. lh_index_domain k w r d fs z ==> c z = public z)
    ==> lh_loaded_code k u r m fs xs d c = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `z:num#A list` THEN
  ASM_CASES_TAC `lh_index_domain (k:num->A->bool) u r d fs z` THENL
   [SUBGOAL_THEN `lh_index_domain (k:num->A->bool) w r d fs z` ASSUME_TAC THENL
     [MATCH_MP_TAC LH_INDEX_RETURN THEN
      MAP_EVERY EXISTS_TAC [`e:lh_item list`;`u:lh_symbol->A list->A`;`m:num`;
        `cap:num`;`ps:lh_entry list`;`h:lh_level`] THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]];
    ASM_REWRITE_TAC[LH_LOADED_CODE]]);;

(* Unlike an implication returning only lh_remaining, this can be used
   with the actual invariant at an arbitrary prefix. *)
let LH_INVARIANT_PREFIX = prove
 (`!l k:num->A->bool handler raw cap invp xs e w.
    oc_sizes k /\ lh_preserves_history k handler raw cap invp /\ invp xs e w /\
    lh_live k e w /\ lh_indexed e /\ lh_program lh_catalog cap e l /\
    lh_ax k raw handler e w l
    ==> invp (APPEND xs l) (lh_record_run e l) (lh_build k raw handler e w l)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[LH_PROGRAM; LH_AX; LH_RECORD_RUN; LH_BUILD; APPEND_NIL] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `e:lh_item list`;`w:lh_symbol->A list->A`;`h:lh_tx#lh_item list#(lh_item list)list`] o
    CONJUNCT2 o REWRITE_RULE[LH_PRESERVES_HISTORY; LET_DEF; LET_END_DEF]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`e:lh_item list`;`w:lh_symbol->A list->A`;
    `h:lh_tx#lh_item list#(lh_item list)list`;`lh_catalog`;`cap:num`] LH_MIXED_STEP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`raw:lh_symbol->A`;`cap:num`;
    `invp:(lh_tx#lh_item list#(lh_item list)list)list->
          lh_item list->(lh_symbol->A list->A)->bool`;
    `APPEND xs [h:lh_tx#lh_item list#(lh_item list)list]`;
    `lh_record_out e (h:lh_tx#lh_item list#(lh_item list)list)`;`lh_advance (k:num->A->bool) raw handler e w h`]) THEN
  ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]);;
