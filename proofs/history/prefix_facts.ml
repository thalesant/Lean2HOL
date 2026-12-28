(* Preserve the two semantic results at the table where they were proved.
   The later comparison may have more designated roles. *)
let LH_PREFIX_FACTS = new_definition
 `lh_prefix_facts (k:num->A->bool) raw handler l <=>
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_ctor_data k w e /\ lh_prior_uses k w e`;;

let LH_ALL_PREFIX_FACTS = new_definition
 `lh_all_prefix_facts (k:num->A->bool) raw handler l <=>
    !xs ys. l = APPEND xs ys ==> lh_prefix_facts k raw handler xs`;;

let LH_FACTS_HERE = prove
 (`!k:num->A->bool raw handler l.
    lh_all_prefix_facts k raw handler l ==> lh_prefix_facts k raw handler l`,
  REWRITE_TAC[LH_ALL_PREFIX_FACTS] THEN MESON_TAC[APPEND_NIL]);;

let LH_FACTS_BEFORE = prove
 (`!k:num->A->bool raw handler xs ys.
    lh_all_prefix_facts k raw handler (APPEND xs ys) ==> lh_all_prefix_facts k raw handler xs`,
  REWRITE_TAC[LH_ALL_PREFIX_FACTS] THEN MESON_TAC[APPEND_ASSOC]);;

let LH_FACTS_ADVANCE = prove
 (`!k:num->A->bool raw handler l a.
    lh_all_prefix_facts k raw handler l /\ lh_prefix_facts k raw handler (APPEND l [a])
    ==> lh_all_prefix_facts k raw handler (APPEND l [a])`,
  REWRITE_TAC[LH_ALL_PREFIX_FACTS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `ys = ([]:(lh_tx#lh_item list#(lh_item list)list)list)` THENL
   [ASM_MESON_TAC[APPEND_NIL];
    FIRST_ASSUM(MP_TAC o AP_TERM `BUTLAST:(lh_tx#lh_item list#(lh_item list)list)list->
      (lh_tx#lh_item list#(lh_item list)list)list`) THEN
    ASM_REWRITE_TAC[BUTLAST_APPEND; NOT_CONS_NIL; BUTLAST; APPEND_NIL] THEN ASM_MESON_TAC[]]);;

let LH_PREFIX_COMPARISON = prove
 (`!k:num->A->bool raw next limit l m r cap fs ks hits wide vs packs out q roots bundles.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let w = lh_prefix_table k raw handler l in
    let u = lh_comparison_table k w e m r cap fs wide (lh_pars (HD fs)) (lh_height (HD fs)) vs ks q in
    lh_prefix_ready k raw handler limit l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles
    ==> lh_fresh e (lh_names wide) /\ lh_agrees (lh_vocab e) w u /\
        lh_live k (APPEND e (lh_permit r (lh_headers m wide))) u`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_COMPARISON_ACCESS) THEN
  MAP_EVERY EXISTS_TAC [`hits:lh_hit list`;`packs:lh_pack list`;`out:lh_item list`;
    `roots:lh_family list`;`bundles:(lh_family list)list`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
