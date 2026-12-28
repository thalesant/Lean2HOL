let LH_COMPACT_COUNT = prove
 (`!es p q g c u xs ys js. lh_compact_args p q g c u xs ys es js
    ==> LENGTH js = LENGTH es`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_COMPACT_ARGS] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN ASM_MESON_TAC[]);;

let LH_GHOST_MARK = prove
 (`!k:num->A->bool w r N J G d h g tag n.
     G (lh_global g []) = lh_marker k N tag [] (w (lh_global g []) []) n
     ==> lh_notes k w r N J G d h (lh_const_tm g []) =
         lh_marker k N tag [] (lh_eval k w r d (lh_const_tm g [])) n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[LH_NOTES; LH_EVAL; MAP] THEN
  REWRITE_TAC[GSYM (CONJUNCT1 LH_HEADER_MARK); LH_HEADER_MARK_MASK]);;

(* The public prefix and the old indices must come from this endpoint.
   Only the addresses matter here. The earlier scan keeps its own
   written witnesses, valuation and head classification. *)
let LH_CUT_ADDRESSES = new_definition
 `lh_cut_addresses P m fs (ps:lh_entry list) W B <=>
    (!p. P p ==> ~lh_absent (MAP lh_name fs) p) /\
    (!p i n bs js. P p /\ i < LENGTH fs /\
       lh_call (lh_name (EL i fs)) (lh_formals m) bs = lh_weaken n p /\
       (?tail. APPEND (lh_vars (LENGTH ps) n) js = APPEND bs tail)
       ==> bs = lh_vars (LENGTH ps) n /\ (W:num->lh_term) i = B)`;;

let LH_READ_ENDPOINT = prove
 (`!k:num->A->bool w r N J G d h P g exp m cap p q fs ps ctx c u i js a t xs ds b is tag W B count.
    lh_endpoint exp m r cap p q fs ps ctx c u i js a /\
    lh_painted P g (LENGTH ctx - LENGTH ps) a t /\ lh_cut_addresses P m fs ps W B /\
    (!j. j < LENGTH fs /\ W j = B ==> count = LENGTH (lh_indices (EL j fs))) /\
    G (lh_global g []) = lh_marker k N tag [] (w (lh_global g []) []) count /\
    (!j. j < LENGTH fs ==> G (lh_global (lh_name (EL j fs)) (list_of_seq r m)) = {}) /\
    (!j. lh_admissible N (d j) (h j)) /\
    lh_follow k (lh_notes k w r N J G d h t) xs ds b is
    ==> W i = B /\ i < LENGTH fs /\ xs = [] /\ ds = [] /\ b = tag /\
        is = MAP (lh_eval k w r d) js`,
  REWRITE_TAC[LH_ENDPOINT; LET_DEF; LET_END_DEF; LH_CUT_ADDRESSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBST_ALL_TAC(ASSUME
    `a = lh_call (lh_name (EL i fs)) (lh_formals m)
          (APPEND (lh_vars (LENGTH (ps:lh_entry list)) (LENGTH (ctx:lh_entry list) - LENGTH ps)) js)`) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`N:A->bool`;
    `J:num->num`;`G:lh_symbol->A lh_note->bool`;`d:num->A`;`h:num->A lh_note->bool`;
    `P:lh_term->bool`;`g:num`;`LENGTH (ctx:lh_entry list) - LENGTH (ps:lh_entry list)`;
    `MAP lh_name fs`;`lh_name (EL i fs)`;`lh_formals m`;
    `lh_vars (LENGTH (ps:lh_entry list)) (LENGTH (ctx:lh_entry list) - LENGTH ps)`;
    `js:lh_term list`;`t:lh_term`;`xs:A list`;`ds:A list`;`b:num`;`is:A list`;`tag:num`;
    `\z:lh_term. (W:num->lh_term) i = B`] LH_PAINT_ENDPOINT) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MAP_EVERY X_GEN_TAC [`z:lh_term`;`bs:lh_term list`] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`z:lh_term`;`i:num`;
        `LENGTH (ctx:lh_entry list) - LENGTH (ps:lh_entry list)`;`bs:lh_term list`;
        `js:lh_term list`]) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LH_GHOST_MARK THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_COMPACT_COUNT) THEN
      ASM_MESON_TAC[];
      ASM_SIMP_TAC[LH_NOTES; LH_FORMAL_KEY; LH_MASK] THEN TRY(COND_CASES_TAC THEN REFL_TAC)];
    DISCH_THEN STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[]]);;

let LH_COMPACT_STOP = prove
 (`!k:num->A->bool w r N J G d h P g exp m cap q fs ps ctx c u i js a ts t xs ds b is tag W B count.
    oc_sizes k /\ lh_realization k w exp m r cap /\ lh_fits k w r ctx d /\
    lh_endpoint_trace exp m r cap (lh_derives exp m r cap) q fs ps ctx c u i js a ts /\
    lh_painted P g (LENGTH ctx - LENGTH ps) a t /\ lh_cut_addresses P m fs ps W B /\
    (!j. j < LENGTH fs /\ W j = B ==> count = LENGTH (lh_indices (EL j fs))) /\
    G (lh_global g []) = lh_marker k N tag [] (w (lh_global g []) []) count /\
    (!j. j < LENGTH fs ==> G (lh_global (lh_name (EL j fs)) (list_of_seq r m)) = {}) /\
    (!j. lh_admissible N (d j) (h j)) /\
    lh_follow k (lh_notes k w r N J G d h t) xs ds b is
    ==> W i = B /\ i < LENGTH fs /\ xs = [] /\ ds = [] /\ b = tag /\
        is = MAP (lh_eval k w r (d o u)) ts`,
  REWRITE_TAC[LH_ENDPOINT_TRACE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP (lh_eval (k:num->A->bool) w r d) js = MAP (lh_eval k w r (d o u)) ts`
    (fun th -> ONCE_REWRITE_TAC[GSYM th]) THENL
   [MATCH_MP_TAC LH_TRACE_INDICES THEN
    MAP_EVERY EXISTS_TAC [`lh_indices (EL i fs)`;`exp:lh_item list`;`m:num`;`cap:num`;
      `q:lh_goal->bool`;`ctx:lh_entry list`;`c:lh_entry list`;
      `lh_vars (LENGTH (ps:lh_entry list)) (LENGTH (ctx:lh_entry list) - LENGTH ps)`;
      `lh_vars (LENGTH (ps:lh_entry list)) (LENGTH (c:lh_entry list) - LENGTH ps)`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC LH_READ_ENDPOINT THEN
    MAP_EVERY EXISTS_TAC [`N:A->bool`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;
      `h:num->A lh_note->bool`;`P:lh_term->bool`;`g:num`;`exp:lh_item list`;`m:num`;`cap:num`;
      `lh_derives exp m r cap`;`q:lh_goal->bool`;`ps:lh_entry list`;`ctx:lh_entry list`;
      `c:lh_entry list`;`u:num->num`;`a:lh_term`;`t:lh_term`;`count:num`] THEN
    ASM_REWRITE_TAC[]]);;
