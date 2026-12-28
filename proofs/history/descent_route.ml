(* A plain field can expose arbitrarily many products before it
   becomes absent. Follow the entire checked exposure in that case. *)
let LH_PLAIN_NO_SAMPLE = prove
 (`!k:num->A->bool w exp m r cap N J G fs ps base P g W B tag count q height.
    lh_descent_data k w exp m r cap N J G fs ps base P g W B tag count
    ==> !bs ctx c u a d h xs ds j is.
      lh_expose exp m r cap (lh_derives exp m r cap) q fs ps height ctx c u a bs lh_plain /\
      lh_paint_frame k w r N ps base ctx d h /\
      lh_carries k w r N J G ps P g ctx d h a xs ds j is
      ==> F`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LH_EXPOSE; distinctness "lh_shape"] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[LH_DESCENT_PLAIN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`exp:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`N:A->bool`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;
    `fs:lh_family list`;`ps:lh_entry list`;`base:num->A`;`P:lh_term->bool`;`g:num`;
    `W:num->lh_term`;`B:lh_term`;`tag:num`;`count:num`;`ctx:lh_entry list`;`d:num->A`;
    `h':num->A lh_note->bool`;`a:lh_term`;`b:lh_term`;`c':lh_term`;
    `lh_sort_tm u'`;`xs:A list`;`ds:A list`;`j:num`;`is:A list`] LH_DESCENT_PI) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[]);;

let LH_DESCENT_ROUTE = prove
 (`!k:num->A->bool w exp m r cap N J G fs ps base P g W B tag count q height.
    lh_descent_data k w exp m r cap N J G fs ps base P g W B tag count
    ==> !bs ctx c u a i js ds ts d h xs cs j is.
      lh_input_trace exp m r cap (lh_derives exp m r cap) q fs ps height ctx c u a bs i js ds ts /\
      lh_paint_frame k w r N ps base ctx d h /\
      lh_carries k w r N J G ps P g ctx d h a xs cs j is
      ==> W i = B /\ i < LENGTH fs /\
          lh_input_route k (lh_eval k w r) (d o u) ds ts tag xs cs j is`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LH_INPUT_TRACE] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[LH_INPUT_ROUTE] THEN ASM_MESON_TAC[LH_DESCENT_STOP]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d b = lh_eval k w r (d o (u:num->num)) d'`
     ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`exp:lh_item list`;
      `m:num`;`r:num->num`;`cap:num`;`q:lh_goal->bool`;`height:lh_level`;
      `ctx:lh_entry list`;`c:lh_entry list`;`u:num->num`;`b:lh_term`;`d':lh_term`;
      `d:num->A`] LH_DOMAIN_VALUE) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_DESCENT_DATA]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PAINT_FRAME]) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_LIVE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`exp:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`N:A->bool`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;
    `fs:lh_family list`;`ps:lh_entry list`;`base:num->A`;`P:lh_term->bool`;`g:num`;
    `W:num->lh_term`;`B:lh_term`;`tag:num`;`count:num`;`ctx:lh_entry list`;`d:num->A`;
    `h':num->A lh_note->bool`;`a:lh_term`;`b:lh_term`;`c':lh_term`;
    `lh_sort_tm u'`;`xs:A list`;`cs:A list`;`j:num`;`is:A list`] LH_DESCENT_PI) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`lh_ext ctx b`;`lh_ext c d'`;`lh_rup u`;`c':lh_term`;
    `i:num`;`js:lh_term list`;`rest:lh_term list`;`ts:lh_term list`;`lh_push (x:A) d`;
    `lh_push ({}:A lh_note->bool) h'`;`ys:A list`;`es:A list`;`j:num`;`is:A list`]) THEN
  ASM_REWRITE_TAC[LH_INPUT_ROUTE; LH_TRACE_PUSH] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`x:A`;`ys:A list`;`es:A list`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;
