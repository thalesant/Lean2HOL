let LH_EMPTY_PUSH = prove
 (`lh_push ({}:A->bool) (\j. {}) = (\j. {})`,
  REWRITE_TAC[FUN_EQ_THM] THEN INDUCT_TAC THEN REWRITE_TAC[LH_PUSH]);;

let LH_SELECTED_INPUT = prove
 (`!bs k:num->A->bool w e m r cap fs ps N J G label q h g c u a i js ds ts d.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_selected_scope k w e m r cap fs ps N J G label i /\ lh_binders g /\ lh_fits k w r g d /\
    lh_input_trace e m r cap (lh_derives e m r cap) q fs ps h g c u a bs i js ds ts
    ==> lh_exposure k w r N J G d (\j. {}) a
          (lh_input_route k (lh_eval k w r) (d o u) ds ts (label i)) (LENGTH bs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_INPUT_TRACE; LENGTH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_SELECTED_END THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`g:lh_entry list`;`d:num->A`] o CONJUNCT2 o
    GEN_REWRITE_RULE I [LH_SELECTED_SCOPE]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d b = lh_eval k w r (d o (u:num->num)) d'`
    ASSUME_TAC THENL [ASM_MESON_TAC[LH_DOMAIN_VALUE]; ALL_TAC] THEN
  REWRITE_TAC[LH_EXPOSURE] THEN MAP_EVERY EXISTS_TAC [`b:lh_term`;`c':lh_term`;
    `\x. lh_input_route (k:num->A->bool) (lh_eval k w r) (lh_push x (d o (u:num->num)))
           rest ts ((label:num->num) i)`] THEN
  ASM_REWRITE_TAC[LH_INPUT_ROUTE; LH_EMPTY_PUSH] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LH_TRAIL_PATH THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;
    `N:A->bool`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;`label:num->num`;`q:lh_goal->bool`;
    `h':lh_level`;`lh_ext g b`;`lh_ext c d'`;`lh_rup u`;`c':lh_term`;
    `i:num`;`js:lh_term list`;`rest:lh_term list`;`ts:lh_term list`;`lh_push (x:A) d`]) THEN
  ASM_REWRITE_TAC[LH_TRACE_PUSH; LH_FITS_EXT] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_BINDERS]) THEN
  REWRITE_TAC[LH_BINDERS; LH_EXT; ALL_APPEND; ALL] THEN MESON_TAC[]);;

let LH_MARKED_INPUT = prove
 (`!bs k:num->A->bool w e m r cap fs ps N J G label q h g c u a i js ds ts d.
    oc_sizes k /\ lh_realization k w e m r cap /\
    lh_marked_scope k w e m r cap fs ps N J G label /\ lh_binders g /\ lh_fits k w r g d /\
    lh_input_trace e m r cap (lh_derives e m r cap) q fs ps h g c u a bs i js ds ts
    ==> lh_exposure k w r N J G d (\j. {}) a
          (lh_input_route k (lh_eval k w r) (d o u) ds ts (label i)) (LENGTH bs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL LH_SELECTED_INPUT) THEN
  ASM_SIMP_TAC[LH_ALL_SELECTED]);;
