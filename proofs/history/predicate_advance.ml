(* The current comparison may choose a fresh observer bank. Earlier
   applications retain the resulting predicate theorems. *)
let LH_OBSERVED_PREFIX = new_definition
 `lh_observed_prefix (k:num->A->bool) raw next l <=>
    let e = lh_record_run [] l and w = lh_prefix_table k raw (lh_with_roots k next) l in
    !m r cap fs ks hits wide vs packs out q roots bundles zs d.
      lh_install e m r cap fs ks hits wide vs packs out /\
      lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\
      lh_walk_fields k w r (\j. lh_star k) (lh_pars (HD fs)) zs d /\
      lh_leval r (lh_height (HD fs)) = 0
      ==> lh_observed_block k raw next l m r cap fs ks hits wide vs q d`;;

let LH_PREDICATE_EMPTY = prove
 (`!k:num->A->bool raw next.
      lh_earlier_predicates k raw (lh_with_roots k next) [] /\
      lh_observed_prefix k raw next []`,
  REWRITE_TAC[LH_EARLIER_PREDICATES; LH_OBSERVED_PREFIX; LH_OBSERVED_BLOCK;
    LET_DEF; LET_END_DEF; APPEND_EQ_NIL; NOT_CONS_NIL] THEN
  MESON_TAC[APPEND_EQ_NIL; NOT_CONS_NIL]);;

let LH_PREFIX_PREDICATES = prove
 (`!k:num->A->bool raw next limit l.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k w e /\
    lh_earlier_predicates k raw handler l /\ lh_observed_prefix k raw next l
    ==> lh_predicate_complete k w e`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PREDICATE_COMPLETE; LH_OBSERVED_PREFIX] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`xs:A list`,`zs:A list`]
    (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_PREDICATE))) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`packs:lh_pack list`;`out:lh_item list`;`roots:lh_family list`;
    `bundles:(lh_family list)list`;`xs:A list`] THEN ASM_REWRITE_TAC[]);;

let LH_PREDICATE_ADVANCE = prove
 (`!k:num->A->bool raw handler l a.
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_earlier_predicates k raw handler l /\ lh_ctor_data k w e /\ lh_predicate_complete k w e
    ==> lh_earlier_predicates k raw handler (APPEND l [a])`,
  REWRITE_TAC[LH_EARLIER_PREDICATES; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `BUTLAST:(lh_tx#lh_item list#(lh_item list)list)list->
    (lh_tx#lh_item list#(lh_item list)list)list`) THEN
  REWRITE_TAC[BUTLAST_APPEND; NOT_CONS_NIL; BUTLAST; APPEND_NIL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[APPEND_NIL] THEN ASM_MESON_TAC[]);;
