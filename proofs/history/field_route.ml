(* The later observation supplies n. Do not assume the earlier slot
   there is a child. Recover the two alternatives and the exact stack. *)
let LH_FIELD_ALTERNATIVES = prove
 (`!zs k:num->A->bool w exp m r cap q fs ps height ctx c u own js ss slots rs d ys endd
          shape n f N base notes.
    lh_paint_frame k w r N ps base ctx d notes /\ lh_walk_fields k w r d zs ys endd /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) q fs ps height ctx c u own js zs ss slots rs /\
    lh_match_given k slots shape ys /\ n < LENGTH zs /\ EL n zs = lh_assume f
    ==> ?ctx' c' u' bs.
       LENGTH ctx' - LENGTH ps = n + (LENGTH ctx - LENGTH ps) /\
       lh_paint_frame k w r N ps base ctx' (lh_before_field d ys n) (ITER n (lh_push {}) notes) /\
       (lh_expose exp m r cap (lh_derives exp m r cap) q fs ps height ctx' c' u' f bs lh_plain \/
        ?i us ds ts.
          lh_branch_at k (d o u) slots shape n (lh_before_field d ys n o u') i ds ts /\
          lh_input_trace exp m r cap (lh_derives exp m r cap) q fs ps height ctx' c' u' f bs i us ds ts)`,
  let head =
    SUBGOAL_THEN `f:lh_term = a'` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[LH_ENTRY_INJ]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`ctx:lh_entry list`;`c:lh_entry list`;`u:num->num`;`bs:lh_entry list`] THEN
    ASM_REWRITE_TAC[] in
  let next c u shape = FIRST_X_ASSUM(MP_TAC o SPECL
    [`k:num->A->bool`;`w:lh_symbol->A list->A`;`exp:lh_item list`;`m:num`;`r:num->num`;
     `cap:num`;`q:lh_goal->bool`;`fs:lh_family list`;`ps:lh_entry list`;`height:lh_level`;
     `lh_ext ctx a'`;c;u;`own:num`;`js:lh_term list`;`rest:lh_shape list`;`tail:lh_slot list`;
     `rs:lh_term list`;`lh_push (x:A) d`;`xs:A list`;`endd:num->A`;shape;
     `p:num`;`f:lh_term`;`N:A->bool`;`base:num->A`;`lh_push ({}:A lh_note->bool) notes`]) THEN
    ASM_REWRITE_TAC[LH_SKIP_CHILD; LH_TRACE_PUSH; LH_BRANCH_AT; LH_SLOT_CASE; SUC_INJ;
                    NOT_SUC; UNWIND_THM1; UNWIND_THM2; ADD_CLAUSES] in
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_FIELD_TRACE; LH_WALK_FIELDS; LENGTH; CONJUNCT1 LT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `a:lh_term = a'` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[LH_ENTRY_INJ]; ALL_TAC]) THEN
  (SUBGOAL_THEN `lh_paint_frame (k:num->A->bool) w r N ps base
    (lh_ext ctx a') (lh_push x d) (lh_push {} notes) /\
    LENGTH (lh_ext ctx a') - LENGTH ps = SUC (LENGTH ctx - LENGTH ps)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC LH_PAINT_EXTEND THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  UNDISCH_TAC `lh_match_given (k:num->A->bool) slots shape ys` THEN
  ASM_REWRITE_TAC[LH_MATCH_GIVEN; LH_SLOT_CASE; HD; TL; NOT_CONS_NIL] THEN STRIP_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `p:num` SUBST_ALL_TAC) (SPEC `n:num` num_CASES) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EL; HD; TL; LT_SUC; LH_ENTRY_INJ]) THEN
  ASM_REWRITE_TAC[LH_BEFORE_FIELD; HD; TL; ITER_ALT; ADD_CLAUSES] THENL
   [head THEN DISJ1_TAC THEN ASM_MESON_TAC[];
    next `lh_ext c b` `lh_rup u` `SND (lh_unpair (k:num->A->bool) shape)`;
    head THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`j:num`;`us:lh_term list`;`ds:lh_term list`;`vs:lh_term list`] THEN
    ASM_REWRITE_TAC[LH_BRANCH_AT; LH_SLOT_CASE];
    next `c:lh_entry list` `SUC o (u:num->num)` `shape:A`]);;

let LH_FIELD_ROUTE = prove
 (`!zs k:num->A->bool w exp m r cap q fs ps height ctx c u own js ss slots rs d ys endd
       shape n f N base notes J G P g W B tag count xs cs b is.
    lh_descent_data k w exp m r cap N J G fs ps base P g W B tag count /\
    lh_paint_frame k w r N ps base ctx d notes /\ lh_walk_fields k w r d zs ys endd /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) q fs ps height ctx c u own js zs ss slots rs /\
    lh_match_given k slots shape ys /\ n < LENGTH zs /\ EL n zs = lh_assume f /\
    (?t. lh_painted P g (n + (LENGTH ctx - LENGTH ps)) f t /\
      lh_follow k (lh_notes k w r N J G (lh_before_field d ys n) (ITER n (lh_push {}) notes) t) xs cs b is)
    ==> ?i z ds ts. W i = B /\ i < LENGTH fs /\
          lh_branch_at k (d o u) slots shape n z i ds ts /\
          lh_input_route k (lh_eval k w r) z ds ts tag xs cs b is /\
          (!e. lh_known e r q ==> ALL (lh_reads (lh_vocab e) r) ds /\ ALL (lh_reads (lh_vocab e) r) ts)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL LH_FIELD_ALTERNATIVES) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx':lh_entry list` (X_CHOOSE_THEN `c':lh_entry list`
    (X_CHOOSE_THEN `u':num->num` (X_CHOOSE_THEN `bs:lh_entry list`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
  SUBGOAL_THEN `lh_carries (k:num->A->bool) w r N J G ps P g ctx'
    (lh_before_field d ys n) (ITER n (lh_push {}) notes) f xs cs b is` ASSUME_TAC THENL
   [REWRITE_TAC[LH_CARRIES] THEN EXISTS_TAC `t:lh_term` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  let args = [`bs:lh_entry list`;`ctx':lh_entry list`;`c':lh_entry list`;`u':num->num`;`f:lh_term`]
  and tail = [`lh_before_field (d:num->A) ys n`;`ITER n (lh_push {}) (notes:num->A lh_note->bool)`;
     `xs:A list`;`cs:A list`;`b:num`;`is:A list`] in
  STRIP_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL (args @ tail) o MATCH_MP (SPEC_ALL LH_PLAIN_NO_SAMPLE)) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`i:num`;`lh_before_field (d:num->A) ys n o (u':num->num)`;
      `ds:lh_term list`;`ts:lh_term list`] THEN
    SUBGOAL_THEN `!e. lh_known e r q ==> ALL (lh_reads (lh_vocab e) r) ds /\
        ALL (lh_reads (lh_vocab e) r) ts` ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_INPUT_READS THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL (args @ [`i:num`;`us:lh_term list`;`ds:lh_term list`;
      `ts:lh_term list`] @ tail) o MATCH_MP (SPEC_ALL LH_DESCENT_ROUTE)) THEN
    ASM_REWRITE_TAC[]]);;
