let LH_WR_FIRST = prove
 (`!fs roots e s p q ren extra.
    ~(fs = []) /\ ALL2 (lh_expand_fam e s p q ren) fs roots
    ==> lh_pars (HD (APPEND roots extra)) = lh_pars (HD fs)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `fs:lh_family list` list_CASES) THEN
  STRUCT_CASES_TAC(ISPEC `roots:lh_family list` list_CASES) THEN
  REWRITE_TAC[ALL2; NOT_CONS_NIL; HD; APPEND] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_EXPAND_FRONT) THEN
  REWRITE_TAC[LH_FRONT; PAIR_EQ] THEN SIMP_TAC[]);;

let LH_WR_COMMON = prove
 (`!e m r cap fs ps h ks hits wide vs.
    ~(fs = []) /\ lh_expansion e m r cap fs ps h ks hits wide vs
    ==> lh_pars (HD wide) = lh_pars (HD fs)`,
  REWRITE_TAC[LH_EXPANSION; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LH_WR_FIRST THEN ASM_MESON_TAC[]);;

(* Record the proof or whole-index alternative at each field position.
   Every proof is a typing in the corresponding expanded scope. *)
let LH_WR_POSITIONS = new_definition
 `lh_wr_positions ds txs catalog m wide ps js fields <=>
    !xs z ys. fields = APPEND xs (CONS z ys) ==>
      ?a. z = lh_assume a /\
          (MEM (lh_var (LENGTH ys)) js \/
           !s. MAP FST (ds s) = txs /\
               ?b. lh_wr_validations catalog b [] (ds s) /\
                   lh_has (lh_derives
                    (APPEND (lh_wr_run [] (MAP lh_wr_node (ds s)))
                            (lh_permit s (lh_headers m wide))) m s b)
                    (APPEND ps xs) a (lh_sort_tm lh_zero))`;;

let LH_WR_POS_FIELD = prove
 (`!fields ds txs catalog m wide ps js.
    lh_wr_positions ds txs catalog m wide ps js fields ==>
    !r. lh_wr_fields
        (APPEND (lh_wr_run [] (MAP lh_wr_node (ds r))) (lh_permit r (lh_headers m wide)))
        m r ps js fields`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_WR_FIELDS] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN X_GEN_TAC `r:num->num` THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_WR_POSITIONS]) THEN
  DISCH_THEN(MP_TAC o SPECL [`[]:lh_entry list`; `h:lh_entry`; `t:lh_entry list`]) THEN
  REWRITE_TAC[APPEND; APPEND_NIL] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:lh_term` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  EXISTS_TAC `a:lh_term` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM DISJ_CASES_TAC THENL
     [ASM_REWRITE_TAC[]; DISJ2_TAC THEN
      FIRST_ASSUM(MATCH_ACCEPT_TAC o SPEC `r:num->num` o MATCH_MP LH_WR_FAMILY)];
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] th)) THEN
    MAP_EVERY EXISTS_TAC [`txs:lh_tx list`; `catalog:lh_item list->lh_role->num->lh_term->bool`] THEN
    REWRITE_TAC[LH_WR_POSITIONS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_WR_POSITIONS]) THEN
    DISCH_THEN(MP_TAC o SPECL
      [`CONS h (xs:lh_entry list)`; `z:lh_entry`; `ys:lh_entry list`]) THEN
    ASM_REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND]]);;

let LH_WR_SINGLE_CTOR = prove
 (`!ds txs catalog m r cap fs h ks hits f c vs v.
    let e = lh_wr_run [] (MAP lh_wr_node (ds r)) and ps = lh_pars (HD fs) in
    let exp = APPEND e (lh_permit r (lh_headers m [f])) in
    ~(fs = []) /\ lh_expansion e m r cap fs ps h ks hits [f] vs /\
    lh_ctors f = [c] /\ lh_leval r v < cap /\
    lh_wr_positions ds txs catalog m [f] ps (lh_results c) (lh_fields c)
    ==> lh_wr_elim exp m r cap [f] h v /\
        lh_wr_event (\n. cap <= n /\ lh_elim exp m r n [f] h v)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (TAUT `(p ==> q) /\ p ==> p /\ q`) THEN
  CONJ_TAC THENL [MATCH_ACCEPT_TAC LH_SOURCE_SINGLETON; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_WR_ELIM] THEN DISJ2_TAC THEN DISJ2_TAC THEN
  EXISTS_TAC `f:lh_family` THEN ASM_REWRITE_TAC[NOT_CONS_NIL] THEN
  EXISTS_TAC `c:lh_ctor` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun t -> FIRST_ASSUM(fun u -> MP_TAC(MATCH_MP LH_WR_COMMON (CONJ t u)))) THEN
  REWRITE_TAC[HD] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(MATCH_ACCEPT_TAC o SPEC `r:num->num` o MATCH_MP LH_WR_POS_FIELD));;

let LH_WR_ALIGNED_RECOVERY = prove
 (`!k:num->A->bool w e m r cap ps qs d p ds fields js xs ys u v.
    oc_sizes k /\ (!n. lh_realization k w e m r n) /\ lh_fits k w r [] d /\
    lh_align r cap (lh_derives e m r cap) [] ps qs /\
    lh_walk_fields k w r d ps p ds /\
    lh_wr_fields e m r qs js fields /\
    lh_walk_fields k w r ds fields xs u /\ lh_walk_fields k w r ds fields ys v /\
    MAP (lh_eval k w r u) js = MAP (lh_eval k w r v) js
    ==> xs = ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_fits (k:num->A->bool) w r qs ds` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ps:lh_entry list`; `k:num->A->bool`; `w:lh_symbol->A list->A`;
       `e:lh_item list`; `m:num`; `r:num->num`; `cap:num`; `[]:lh_entry list`;
       `qs:lh_entry list`; `d:num->A`; `p:A list`; `ds:num->A`] LH_ALIGN_WALK) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`qs:lh_entry list`; `k:num->A->bool`; `w:lh_symbol->A list->A`;
       `r:num->num`; `[]:lh_entry list`; `d:num->A`; `p:A list`; `ds:num->A`] LH_WALK_FITS) THEN
    ASM_REWRITE_TAC[APPEND]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_WR_FIELD_BOUND) THEN REWRITE_TAC[LH_WR_EVENT] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` (MP_TAC o SPEC `b:num`)) THEN
  REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_SINGLETON_RECOVER THEN
  MAP_EVERY EXISTS_TAC [`fields:lh_entry list`; `k:num->A->bool`; `w:lh_symbol->A list->A`;
    `e:lh_item list`; `m:num`; `r:num->num`; `b:num`; `qs:lh_entry list`;
    `js:lh_term list`; `ds:num->A`; `u:num->A`; `v:num->A`] THEN ASM_REWRITE_TAC[]);;
