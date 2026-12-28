(* The first field is inspected even if no tuple reaches the end of the
   row. Traverse its argument binders without requiring a shape. *)
let LH_ALONG_TRACE = prove
 (`!bs k:num->A->bool w e exp m r cap p fs ps h g c u a i js ds ts d base.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_check_families e m r cap fs ps h /\
    lh_fits k w r c d /\ lh_track_params ps base c d /\
    lh_input_trace exp m r cap p (lh_derives e m r cap) fs ps h g c u a bs i js ds ts
    ==> lh_along k (lh_eval k w r) d ds
         (\z. lh_index_domain k w r base fs (lh_index_at (lh_eval k w r) z i ts))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_INPUT_TRACE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_ALONG] THENL
   [MATCH_MP_TAC LH_TRACE_LEGAL THEN ASM_MESON_TAC[LH_TRACK_PARAMS];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[LH_U4_PUSH; LH_TRACK_PUSH]]);;

let LH_BRANCH_BACK = prove
 (`!ds s r k:num->A->bool w v. lh_agrees s w v /\ ALL (lh_reads s r) ds ==>
    !d f. lh_branch_pi k (lh_eval k w r) d ds f = lh_branch_pi k (lh_eval k v r) d ds f`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; LH_BRANCH_PI] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`s:lh_symbol->bool`;`r:num->num`;`k:num->A->bool`;
    `w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN SUBGOAL_THEN `!d. lh_eval (k:num->A->bool) w r d h = lh_eval k v r d h`
  ASSUME_TAC THENL [ASM_MESON_TAC[LH_EVAL_AGREE]; ASM_REWRITE_TAC[]]);;

let LH_INPUT_DOMAIN = prove
 (`!bs k:num->A->bool v e exp m r cap fs ps h g c u a i js ds ts d base code.
    oc_sizes k /\ lh_realization k v e m r cap /\ lh_realization k v exp m r cap /\
    lh_check_families e m r cap fs ps h /\
    lh_fits k v r g d /\ lh_fits k v r c (d o u) /\
    lh_track_params ps base c (d o u) /\ lh_full_params ps base (LENGTH g) d /\
    lh_completes k v r m fs ps base code /\
    lh_input_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
                   fs ps h g c u a bs i js ds ts
    ==> lh_eval k v r d a = lh_branch_pi k (lh_eval k v r) (d o u) ds
         (\z. code (lh_index_at (lh_eval k v r) z i ts))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_INPUT_TRACE] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[LH_BRANCH_PI] THEN
    TRANS_TAC EQ_TRANS `lh_header_at (k:num->A->bool) v r m fs ps (LENGTH (g:lh_entry list)) i d (d o u) ts` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[LH_PATH_SOUND; LH_AT_VALUE; LH_ENDPOINT_VALUE]; ALL_TAC] THEN
    SUBGOAL_THEN `lh_index_domain (k:num->A->bool) v r base fs
                   (lh_index_at (lh_eval k v r) (d o (u:num->num)) i ts)` MP_TAC THENL
     [MATCH_MP_TAC LH_TRACE_LEGAL THEN ASM_MESON_TAC[LH_TRACK_PARAMS]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_FULL_PARAMS]) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[LH_HEADER_AT; LH_FORMAL_KEY; LH_INDEX_AT;
      MATCH_MP LH_SHIFTED_VARS th]) THEN
    ASM_MESON_TAC[LH_COMPLETES]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) v r d a = lh_eval k v r d (lh_pi_tm b c')`
    SUBST1_TAC THENL [ASM_MESON_TAC[LH_PATH_SOUND; LH_AT_VALUE]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) v r d b = lh_eval k v r (d o (u:num->num)) d'`
    ASSUME_TAC THENL [ASM_MESON_TAC[LH_DOMAIN_VALUE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_EVAL; LH_BRANCH_PI] THEN MATCH_MP_TAC LH_PI_CONG THEN
  REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;
    `fs:lh_family list`;`ps:lh_entry list`;`h':lh_level`;`lh_ext g b`;`lh_ext c d'`;
    `lh_rup u`;`c':lh_term`;`i:num`;`js:lh_term list`;`rest:lh_term list`;`ts:lh_term list`;
    `lh_push (x:A) d`;`base:num->A`;`code:num#A list->A`]) THEN
  ASM_REWRITE_TAC[LH_TRACE_PUSH; LH_FITS_EXT] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[LH_EXT; LENGTH_APPEND; LENGTH; ADD_CLAUSES] THEN
  ASM_MESON_TAC[LH_FULL_PUSH; REWRITE_RULE[LH_EXT] LH_TRACK_PUSH]);;
