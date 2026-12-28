let LH_PROJECTION_CALLS = new_definition
 `lh_projection_calls (k:num->A->bool) w old e m r cap N J G <=>
    !ctx p d f us a c ps xs b.
      lh_fits k w r ctx d /\ (!z. p z ==> lh_derives e m r cap z) /\
      lh_single e m r cap f us a c /\ LENGTH ps = LENGTH (lh_pars a) /\
      LENGTH xs = LENGTH (lh_fields c) /\
      lh_prefix e m r cap p ctx (lh_cname c) us (APPEND ps xs) b
      ==> lh_named old (lh_cname c) /\ J f = lh_cname c /\
          G (lh_global (lh_cname c) (MAP (lh_leval r) us)) = lh_ctor_instruction N (lh_cname c) a c G /\
          ~N (lh_eval k w r d (lh_call (lh_cname c) us (APPEND ps xs)))`;;

let LH_HISTORY_PROJECTION_CALLS = prove
 (`!k:num->A->bool raw next limit l w old e m r cap G.
    let public = lh_record_run [] l and handler = lh_with_roots k next in
    let N = lh_role_mask k (lh_prefix_table k raw handler l) public in
    lh_prefix_ready k raw handler limit l /\ lh_includes old public /\ lh_indexed old /\
    lh_static old e /\ lh_realization k w e m r cap /\
    lh_installed_nodes k w old e m r cap /\ lh_builder_notes old N G
    ==> lh_projection_calls k w old e m r cap N (lh_projection_tag public) G`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PROJECTION_CALLS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PREPARED] o
     CONJUNCT1 o GEN_REWRITE_RULE I [LH_LIVE] o CONJUNCT1 o MATCH_MP LH_READY_LIVE) THEN
  SUBGOAL_THEN `lh_single old m r cap f us a c` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_STATIC_SINGLE]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_SINGLE_NAMES o CONJ th)) THEN
  SUBGOAL_THEN `lh_listed old a /\ lh_listed (lh_record_run [] l) a /\
      lh_name a = f /\ lh_ctors a = [c]` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_INCLUDES; LH_LISTED; LH_SINGLE]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_MESON_TAC[LH_PROJECTION_TAG_AT]; ASM_MESON_TAC[LH_BUILDER_NOTES; MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_supplied_prefix (k:num->A->bool) w e m r cap d (lh_cname c) us (APPEND ps xs) b`
    ASSUME_TAC THENL
   [MATCH_MP_TAC LH_TYPED_PREFIX_VALUES THEN
    MAP_EVERY EXISTS_TAC [`p:lh_goal->bool`;`ctx:lh_entry list`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SINGLE_UNMASKED) THEN
  MAP_EVERY EXISTS_TAC [`limit:num`;`a:lh_family`;`c:lh_ctor`;`MAP (lh_eval (k:num->A->bool) w r d) xs`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`a:lh_family`;`0`;`us:lh_level list`;`ps:lh_term list`;
    `xs:lh_term list`;`d:num->A`;`b:lh_term`] o GEN_REWRITE_RULE I [LH_INSTALLED_NODES]) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; EL; HD; LENGTH; LT_0] THEN COND_CASES_TAC THEN MESON_TAC[]);;
