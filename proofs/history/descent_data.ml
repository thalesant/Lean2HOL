(* Fixed throughout a descent. The only assertion about reduction is
   the single-step obligation. All paths and traces are in exp. *)
let LH_DESCENT_DATA = new_definition
 `lh_descent_data (k:num->A->bool) w exp m r cap N J G fs ps base P g W B tag count <=>
    oc_sizes k /\ lh_live k exp w /\ ~lh_named exp g /\
    lh_residual_steps k w exp m r cap N J G ps base P g /\
    (!p. P p ==> lh_eval k w r base p = w (lh_global g []) []) /\
    lh_cut_addresses P m fs ps W B /\
    (!j. j < LENGTH fs /\ W j = B ==> count = LENGTH (lh_indices (EL j fs))) /\
    G (lh_global g []) = lh_marker k N tag [] (w (lh_global g []) []) count /\
    (!j. j < LENGTH fs ==> G (lh_global (lh_name (EL j fs)) (list_of_seq r m)) = {}) /\
    (!j ns. ~(j = g) /\ ~MEM j (MAP lh_name fs) ==> lh_pure (G (lh_global j ns))) /\
    (!bs. lh_pure (G (lh_bytes bs)))`;;

let LH_DESCENT_PATH = prove
 (`!k:num->A->bool w exp m r cap N J G fs ps base P g W B tag count ctx d h a y c xs ds b is.
    lh_descent_data k w exp m r cap N J G fs ps base P g W B tag count /\
    lh_paint_frame k w r N ps base ctx d h /\
    lh_path (lh_derives exp m r cap) ctx a y c /\
    lh_carries k w r N J G ps P g ctx d h a xs ds b is
    ==> lh_carries k w r N J G ps P g ctx d h y xs ds b is /\ lh_absent [g] y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_DESCENT_DATA]) THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL LH_CARRY_PATH) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_known exp r (lh_derives exp m r cap)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LIVE; LH_DERIVATION_SUPPORT; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS]; ALL_TAC] THEN
  MATCH_MP_TAC LH_FRESH_ABSENT THEN MAP_EVERY EXISTS_TAC [`exp:lh_item list`;`r:num->num`] THEN
  REWRITE_TAC[MEM] THEN ASM_MESON_TAC[LH_LIVE; LH_KNOWN_EQ; LH_PATH_EQ]);;

let LH_DESCENT_PLAIN = prove
 (`!k:num->A->bool w exp m r cap N J G fs ps base P g W B tag count ctx d h a y c xs ds b is.
    lh_descent_data k w exp m r cap N J G fs ps base P g W B tag count /\
    lh_paint_frame k w r N ps base ctx d h /\
    lh_path (lh_derives exp m r cap) ctx a y c /\
    lh_carries k w r N J G ps P g ctx d h a xs ds b is
    ==> ~lh_absent (MAP lh_name fs) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL LH_DESCENT_PATH) THEN ASM_REWRITE_TAC[LH_CARRIES] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_DESCENT_DATA]) THEN
  UNDISCH_TAC `lh_follow (k:num->A->bool) (lh_notes k w r N J G d h t) xs ds b is` THEN
  REWRITE_TAC[GSYM NOT_DEF] THEN MATCH_MP_TAC LH_PAINT_CLEAN THEN
  MAP_EVERY EXISTS_TAC [`APPEND (MAP lh_name fs) [g]`;`P:lh_term->bool`;`g:num`;
    `LENGTH (ctx:lh_entry list) - LENGTH (ps:lh_entry list)`;`y:lh_term`] THEN
  ASM_REWRITE_TAC[LH_ABSENT_APPEND; MEM_APPEND; MEM] THEN
  ASM_MESON_TAC[LH_CUT_ADDRESSES; LH_PAINT_FRAME]);;

let LH_DESCENT_PI = prove
 (`!k:num->A->bool w exp m r cap N J G fs ps base P g W B tag count ctx d h a y c l xs ds b is.
    lh_descent_data k w exp m r cap N J G fs ps base P g W B tag count /\
    lh_paint_frame k w r N ps base ctx d h /\
    lh_path (lh_derives exp m r cap) ctx a (lh_pi_tm y c) l /\
    lh_carries k w r N J G ps P g ctx d h a xs ds b is
    ==> ?x ys es. xs = CONS x ys /\ ds = CONS (lh_eval k w r d y) es /\
          x IN lh_el k (lh_eval k w r d y) /\
          lh_paint_frame k w r N ps base (lh_ext ctx y) (lh_push x d) (lh_push {} h) /\
          lh_carries k w r N J G ps P g (lh_ext ctx y)
            (lh_push x d) (lh_push {} h) c ys es b is`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_CARRY_PI THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_DESCENT_DATA];
    MATCH_MP_TAC LH_CARRY_PATH THEN
    MAP_EVERY EXISTS_TAC [`exp:lh_item list`;`m:num`;`cap:num`;`base:num->A`;`a:lh_term`;`l:lh_term`] THEN
    ASM_MESON_TAC[LH_DESCENT_DATA]]);;

let LH_DESCENT_STOP = prove
 (`!k:num->A->bool w exp m r cap N J G fs ps base P g W B tag count ctx d h a y l xs ds b is q c u i js ts.
    lh_descent_data k w exp m r cap N J G fs ps base P g W B tag count /\
    lh_paint_frame k w r N ps base ctx d h /\
    lh_path (lh_derives exp m r cap) ctx a y l /\
    lh_carries k w r N J G ps P g ctx d h a xs ds b is /\
    lh_endpoint_trace exp m r cap (lh_derives exp m r cap) q fs ps ctx c u i js y ts
    ==> W i = B /\ i < LENGTH fs /\ xs = [] /\ ds = [] /\ b = tag /\
        is = MAP (lh_eval k w r (d o u)) ts`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_carries (k:num->A->bool) w r N J G ps P g ctx d h y xs ds b is`
    (STRIP_ASSUME_TAC o REWRITE_RULE[LH_CARRIES]) THENL
   [MATCH_MP_TAC LH_CARRY_PATH THEN
    MAP_EVERY EXISTS_TAC [`exp:lh_item list`;`m:num`;`cap:num`;`base:num->A`;`a:lh_term`;`l:lh_term`] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_DESCENT_DATA]) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LH_COMPACT_STOP THEN
  MAP_EVERY EXISTS_TAC [`N:A->bool`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;
    `h:num->A lh_note->bool`;`P:lh_term->bool`;`g:num`;`exp:lh_item list`;`m:num`;`cap:num`;
    `q:lh_goal->bool`;`ps:lh_entry list`;`ctx:lh_entry list`;`c:lh_entry list`;
    `js:lh_term list`;`y:lh_term`;`t:lh_term`;`count:num`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_DESCENT_DATA]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PAINT_FRAME]) THEN
  ASM_MESON_TAC[LH_LIVE]);;
