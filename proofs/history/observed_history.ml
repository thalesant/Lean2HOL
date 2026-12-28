let LH_WATCHED_HISTORY = prove
 (`!k:num->A->bool raw next limit l m r cap fs ks hits wide vs packs out q roots bundles P d.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler limit l /\ lh_all_prefix_facts k raw handler l /\
    lh_frozen_bank k w e P /\ lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles
    ==> lh_watched_block k raw next l m r cap fs ks hits wide vs q d`,
  REWRITE_TAC[LH_WATCHED_BLOCK; LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let use th = MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] th) THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  use (SPEC_ALL LH_PREFIX_COMPARISON) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_PREFIX_FACTS; LET_DEF;LET_END_DEF] o MATCH_MP LH_FACTS_HERE) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  SUBST_ALL_TAC(ASSUME `l = APPEND xs (CONS a (ys:(lh_tx#lh_item list#(lh_item list)list)list))`) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LH_READY_PREFIX) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_PREFIX_FACTS; LET_DEF;LET_END_DEF] o MATCH_MP LH_FACTS_HERE o
    MATCH_MP LH_FACTS_BEFORE) THEN
  use (ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    `limit:num`;`xs:(lh_tx#lh_item list#(lh_item list)list)list`;`LENGTH (us:lh_level list)`;
    `lh_select_levels (lh_record_run [] xs) a (MAP (lh_leval r) us)`;
    `lh_select_cap (lh_record_run [] xs) a`;`gs:lh_family list`;`ks0:lh_instance list`;`hits0:lh_hit list`;
    `wide0:lh_family list`;`vs0:lh_view list`;`packs0:lh_pack list`;
    `APPEND (lh_record_run [] xs) (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`;
    `q0:lh_instance->num->num`;`roots0:lh_family list`;`bundles0:(lh_family list)list`] LH_PREFIX_COMPARISON) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_COMMON_OBSERVERS) THEN
  MAP_EVERY EXISTS_TAC [`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    `limit:num`;`P:lh_symbol->A lh_note->bool`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let LH_OBSERVED_HISTORY = prove
 (`!k:num->A->bool raw next limit l.
    let handler = lh_with_roots k next in
    lh_prefix_ready k raw handler limit l /\ lh_all_prefix_facts k raw handler l
    ==> lh_observed_prefix k raw next l`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_OBSERVED_PREFIX] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) l`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`] LH_FREEZE_BANK) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_PREFIX_READY]; DISCH_THEN(X_CHOOSE_TAC `P:lh_symbol->A lh_note->bool`)] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_WATCHED_HISTORY)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_WATCHED_ORIGINS) THEN
  MAP_EVERY EXISTS_TAC [`limit:num`;`packs:lh_pack list`;`out:lh_item list`;
    `roots:lh_family list`;`bundles:(lh_family list)list`;`zs:A list`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
