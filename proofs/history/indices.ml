(* Return from the compact assignment to the common parameter tuple.
   Out-of-scope locals in the opened index spine may differ. *)
let LH_INDEX_FREE = prove
 (`!es k:num->A->bool w e m r cap g d u xs.
    lh_derives e m r cap (lh_ctx (APPEND g es)) /\
    (!i. i < LENGTH g ==> d i = u i) /\
    lh_index_spine k (lh_eval k w r) d es xs
    ==> lh_index_spine k (lh_eval k w r) u es xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_INDEX_SPINE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBST_ALL_TAC(ASSUME `h = lh_assume a`) THEN
  SUBGOAL_THEN `lh_derives e m r cap (lh_ctx (APPEND (lh_ext g a) t))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d a = lh_eval k w r u a` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LH_CTX_INIT) THEN
    REWRITE_TAC[LH_EXT] THEN DISCH_THEN(MP_TAC o MATCH_MP LH_CTX_LAST) THEN
    STRIP_TAC THEN
    MATCH_MP_TAC LH_EVAL_FREE THEN ASM_MESON_TAC[LH_EQ_SUPPORT; LH_SCOPED; ALL; LH_SCOPE_USES]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a:lh_term`;`x:A`;`rest:A list`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`lh_ext g a`;`lh_push (x:A) d`] THEN
  ASM_REWRITE_TAC[LH_EXT; LENGTH_APPEND; LENGTH; ADD_CLAUSES] THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[LH_PUSH; LT_SUC]);;

let LH_SPINE_LENGTH = prove
 (`!xs r cap p g ys. lh_align r cap p g xs ys ==> LENGTH xs = LENGTH ys`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_ALIGN] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LENGTH; SUC_INJ] THEN ASM_MESON_TAC[]);;

let LH_FEED_PARAMS = prove
 (`!k:num->A->bool w r d n u l. lh_shifted d n u ==>
   !i. i < l ==> (lh_eval k w r u o lh_feed lh_var (lh_vars l n)) i = d i`,
  REWRITE_TAC[LH_SHIFTED; FUN_EQ_THM; o_THM; LH_VARS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LH_FEED_AT; LENGTH_REVERSE; LENGTH_LIST_OF_SEQ; REVERSE_REVERSE; EL_LIST_OF_SEQ; LH_EVAL]);;

let LH_INDEX_DOMAIN = new_definition
 `lh_index_domain (k:num->A->bool) w r d fs (q:num#A list) <=>
    FST q < LENGTH fs /\
    lh_index_spine k (lh_eval k w r) d (lh_indices (EL (FST q) fs)) (SND q)`;;

let LH_TRACE_LEGAL = prove
 (`!k:num->A->bool w e exp m r cap p fs ps h g c u i js a ts d base.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_check_families e m r cap fs ps h /\
    lh_fits k w r c d /\ lh_shifted base (LENGTH c - LENGTH ps) d /\
    lh_endpoint_trace exp m r cap p (lh_derives e m r cap) fs ps g c u i js a ts
    ==> lh_index_domain k w r base fs (lh_index_at (lh_eval k w r) d i ts)`,
  REWRITE_TAC[LH_ENDPOINT_TRACE; LH_INDEX_DOMAIN; LH_INDEX_AT; FST; SND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < LENGTH (fs:lh_family list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_ENDPOINT]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `lh_header_ok e m r cap ps h (EL i fs)` MP_TAC THENL
   [ASM_MESON_TAC[LH_CHECK_FAMILIES; ALL_MEM; MEM_EL]; ALL_TAC] THEN
  REWRITE_TAC[LH_HEADER_OK; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_INDEX_FREE THEN MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;
    `lh_pars (EL i fs)`;
    `lh_eval (k:num->A->bool) w r d o lh_feed lh_var (lh_vars (LENGTH (ps:lh_entry list)) (LENGTH (c:lh_entry list) - LENGTH ps))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP LH_SPINE_LENGTH) THEN MATCH_MP_TAC LH_FEED_PARAMS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LH_ARG_SOUND THEN ASM_MESON_TAC[]]);;
