(* The tail has empty domains and a head distinct from every registered
   public head in the preceding history. Substitution preserves the head. *)
let LH_CATALOGUE_CALL = new_definition
 `lh_catalogue_call vs i =
    lh_call (lh_name (lh_owner (EL i vs))) (lh_levels (EL i vs)) (lh_fixed_args (EL i vs))`;;

let LH_CATALOGUE_PREFIX = new_definition
 `lh_catalogue_prefix e wide vs i =
    if i < LENGTH (wide:lh_family list) then lh_catalogue_call vs i
    else lh_call (lh_spare e) [] [lh_var 0]`;;

let LH_CATALOGUE_DOMAIN = new_definition
 `lh_catalogue_domain (k:num->A->bool) y r d wide i =
    {js | lh_index_domain k y r d wide (i,js)}`;;

let LH_CALL_INJECTIVE = prove
 (`!f us qs g ts xs. lh_call f us qs = lh_call g ts xs <=>
                     f = g /\ us = ts /\ qs = xs`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[LH_CALL] THEN DISCH_THEN(MP_TAC o AP_TERM `\t. lh_tip t []`) THEN
    REWRITE_TAC[LH_TIP_APPS; LH_TIP; APPEND_NIL; PAIR_EQ; LH_TERM_INJ] THEN MESON_TAC[];
    MESON_TAC[]]);;

let LH_NO_PAD_HEAD = prove
 (`!e wide vs i f us qs s.
    lh_named e f /\ lh_catalogue_prefix e wide vs i = lh_sub s (lh_call f us qs)
    ==> i < LENGTH wide /\ lh_catalogue_call vs i = lh_call f us (MAP (lh_sub s) qs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_CATALOGUE_PREFIX] THEN
  SUBGOAL_THEN `lh_sub s (lh_call f us qs) = lh_call f us (MAP (lh_sub s) qs)` SUBST1_TAC THENL
   [REWRITE_TAC[LH_CALL; LH_APPS_SUB; LH_SUB]; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LH_CALL_INJECTIVE] THEN
  MESON_TAC[LH_SPARE_BOUND; LT_REFL]);;

let LH_CATALOGUE_COVER = prove
 (`!k:num->A->bool y r d wide c:num->bool z.
    lh_index_domain k y r d wide z /\ c (FST z)
    ==> c (FST z) /\ SND z IN lh_catalogue_domain k y r d wide (FST z)`,
  REWRITE_TAC[LH_CATALOGUE_DOMAIN; IN_ELIM_THM; PAIR] THEN MESON_TAC[]);;

let LH_CATALOGUE_REAL = prove
 (`!k:num->A->bool raw next cap l w m r bound gs keys hits wide vs packs out q roots bundles d.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let y = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD gs) and h = lh_height (HD gs) in
    lh_prefix_ready k raw handler cap l /\
    lh_agrees (lh_vocab e) y w /\ lh_live k (APPEND e (lh_permit r (lh_headers m gs))) w /\
    lh_fits k w r ps d /\ lh_leval r h = 0 /\
    lh_install e m r bound gs keys hits wide vs packs out /\
    lh_renaming e m gs ps keys hits wide q roots bundles
    ==> lh_catalogue k (lh_eval k w r d) (\i. ~(i < LENGTH gs))
          (lh_catalogue_prefix e wide vs) (lh_catalogue_domain k y r d wide)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[prove
    (`!e wide vs. lh_catalogue_prefix e wide vs =
        (\i. if i < LENGTH wide then lh_catalogue_call vs i else lh_call (lh_spare e) [] [lh_var 0])`,
     REWRITE_TAC[FUN_EQ_THM; LH_CATALOGUE_PREFIX])] THEN
  MATCH_MP_TAC LH_PAD_CATALOGUE THEN CONJ_TAC THENL
   [REWRITE_TAC[LH_CATALOGUE_DOMAIN; EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; LH_INDEX_DOMAIN; FST] THEN
    MESON_TAC[NOT_LE]; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[NOT_LT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(lh_fixed_args (EL i vs) = [])` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_REAL_PREFIX]; ALL_TAC] THEN
  MP_TAC(ISPEC `lh_fixed_args (EL i vs)` list_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:lh_term` (X_CHOOSE_THEN `xs:lh_term list` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`lh_name (lh_owner (EL i vs))`;`lh_levels (EL i vs)`;`x:lh_term`;`xs:lh_term list`] THEN
  ASM_REWRITE_TAC[LH_CATALOGUE_CALL; LH_CATALOGUE_DOMAIN; IN_ELIM_THM] THEN
  X_GEN_TAC `js:A list` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
       lh_symbol->A list->A`;`cap:num`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;
    `w:lh_symbol->A list->A`;`m:num`;`r:num->num`;`bound:num`;`gs:lh_family list`;
    `keys:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;
    `out:lh_item list`;`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `d:num->A`;`i:num,js:A list`] LH_TYPED_COPY) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; FST; SND]);;

let LH_HISTORY_CATALOGUE = prove
 (`!k:num->A->bool raw next cap l m r bound gs keys hits wide vs packs out q roots bundles xs d.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let y = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD gs) and h = lh_height (HD gs) in
    let w = lh_comparison_table k y e m r bound gs wide ps h vs keys q in
    lh_prefix_ready k raw handler cap l /\
    lh_install e m r bound gs keys hits wide vs packs out /\
    lh_renaming e m gs ps keys hits wide q roots bundles /\
    lh_walk_fields k y r (\j. lh_star k) ps xs d /\ lh_leval r h = 0
    ==> lh_catalogue k (lh_eval k w r d) (\i. ~(i < LENGTH gs))
          (lh_catalogue_prefix e wide vs) (lh_catalogue_domain k y r d wide)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE) THEN
  SUBGOAL_THEN `oc_sizes (k:num->A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PREFIX_READY]; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CATALOGUE_REAL) THEN
  MAP_EVERY EXISTS_TAC [`cap:num`;`m:num`;`bound:num`;`keys:lh_instance list`;`hits:lh_hit list`;
    `packs:lh_pack list`;`out:lh_item list`;`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`] THEN
  ABBREV_TAC `y = lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) l` THEN
  ABBREV_TAC `e = lh_record_run [] l` THEN
  let args = [`k:num->A->bool`;`y:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`r:num->num`;`bound:num`;`gs:lh_family list`;`keys:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let more = args @ [`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`] in
  MP_TAC(ISPECL args LH_ROOT_LIVE) THEN
  MP_TAC(ISPECL more LH_COMPARISON_LIVE) THEN
  MP_TAC(ISPECL (more @ [`xs:A list`;`d:num->A`]) LH_COMPARISON_INPUTS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[LH_LIVE_AGREE]);;
