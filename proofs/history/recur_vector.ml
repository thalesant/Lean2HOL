let LH_RECUR_FIELD = prove
 (`!zs k:num->A->bool w y e m r cap fs rho ps h g c u own js ss slots rs d ys endd
         x n z i es ts ls a peers us base pars vs.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    let v = lh_eval k w r in
    oc_sizes k /\ lh_live k exp w /\ lh_realization k w e m r cap /\
    lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_binders g /\ lh_fits k w r g d /\ lh_fits k w r c (d o u) /\
    lh_walk_fields k w r d zs ys endd /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
      fs ps h g c u own js zs ss slots rs /\
    lh_match_given k slots x ys /\ lh_branch_at k (d o u) slots x n z i es ts /\
    d = lh_row_values base pars /\ lh_pcount vs = LENGTH pars /\ lh_width vs = LENGTH ls /\
    (!t. t IN lh_ports k v (d o u) slots 0 x ==>
       a t = lh_peer_call_at k y rho peers us (APPEND pars ls)
               (lh_port_target k v (d o u) slots 0 x t) (lh_child_at k slots 0 ys t))
    ==> lh_eval k y rho (lh_row_values d (APPEND ls ys))
          (lh_recur_call us vs peers (LENGTH ss) n (EL n ss)) =
        lh_curry_inputs k v z es (a o lh_pair k (lh_nat k n))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let exp = `APPEND e (lh_permit r (lh_headers m fs))` in
  let input = [exp;`m:num`;`r:num->num`;`cap:num`;`lh_derives e m r cap`;
    `fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`g:lh_entry list`;
    `c:lh_entry list`;`u:num->num`;`own:num`;`js:lh_term list`;`ss:lh_shape list`;
    `slots:lh_slot list`;`rs:lh_term list`] in
  MP_TAC(ISPECL ([`zs:lh_entry list`;`k:num->A->bool`;`w:lh_symbol->A list->A`] @ input @
    [`d:num->A`;`ys:A list`;`endd:num->A`;`x:A`;`n:num`;`z:num->A`;`i:num`;
     `es:lh_term list`;`ts:lh_term list`]) LH_BRANCH_CONTEXT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_FIELD_COUNT) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LH_WALK_STACK) THEN
  SUBGOAL_THEN `lh_fits (k:num->A->bool) w r c' z /\ n < LENGTH (ys:A list)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_LIVE]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_bounded (k:num->A->bool) (lh_eval k w r) (SUC cap) z es` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_INPUT_CAP THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`bs:lh_entry list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;
    `fs:lh_family list`;`rho:num->num`;`lh_derives e m r cap`;`ps:lh_entry list`;
    `h:lh_level`;`g':lh_entry list`;`c':lh_entry list`;`u':num->num`;`f:lh_term`;
    `i:num`;`is:lh_term list`;`es:lh_term list`;`ts:lh_term list`;
    `lh_before_field (d:num->A) ys n`] LH_BRANCH_PARALLEL) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`(d:num->A) o (u:num->num)`;
    `slots:lh_slot list`;`x:A`;`n:num`;`z:num->A`;`es:lh_term list`;
    `ts:lh_term list`;`ys:A list`;`a:A->A`;`y:lh_symbol->A list->A`;`rho:num->num`;
    `peers:num list`;`us:lh_level list`;`SUC cap`;`base:num->A`;`pars:A list`;
    `ls:A list`;`lh_child i bs is`;`vs:lh_view list`] LH_RECUR_POSITION) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_TARGET; LH_INPUTS; LH_CHILD_ARGS] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[]]);;

let LH_RECUR_VECTOR = prove
 (`!zs k:num->A->bool w y e m r cap fs rho ps h g c u own js ss slots rs d ys endd
         x ls a peers us base pars vs.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    let v = lh_eval k w r in
    oc_sizes k /\ lh_live k exp w /\ lh_realization k w e m r cap /\
    lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_binders g /\ lh_fits k w r g d /\ lh_fits k w r c (d o u) /\
    lh_walk_fields k w r d zs ys endd /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
      fs ps h g c u own js zs ss slots rs /\
    lh_match_given k slots x ys /\
    d = lh_row_values base pars /\ lh_pcount vs = LENGTH pars /\ lh_width vs = LENGTH ls /\
    (!t. t IN lh_ports k v (d o u) slots 0 x ==>
       a t = lh_peer_call_at k y rho peers us (APPEND pars ls)
               (lh_port_target k v (d o u) slots 0 x t) (lh_child_at k slots 0 ys t))
    ==> lh_assemble k v (d o u) slots 0 x a T =
        MAP (\n. lh_eval k y rho (lh_row_values d (APPEND ls ys))
              (lh_recur_call us vs peers (LENGTH ss) n (EL n ss))) (lh_children ss)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let exp = `APPEND e (lh_permit r (lh_headers m fs))` in
  let input = [exp;`m:num`;`r:num->num`;`cap:num`;`lh_derives (APPEND e (lh_permit r (lh_headers m fs))) m r cap`;`lh_derives e m r cap`;
    `fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`g:lh_entry list`;
    `c:lh_entry list`;`u:num->num`;`own:num`;`js:lh_term list`;`ss:lh_shape list`;
    `slots:lh_slot list`;`rs:lh_term list`] in
  MP_TAC(ISPECL ([`zs:lh_entry list`;`k:num->A->bool`;`lh_eval (k:num->A->bool) w r`] @ input @
    [`(d:num->A) o (u:num->num)`;`x:A`;`0`;`a:A->A`]) LH_CHILD_ORDER) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; ADD_CLAUSES] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "length") (LABEL_TAC "order"))] THEN
  GEN_REWRITE_TAC I [LIST_EQ] THEN REMOVE_THEN "length" (fun th -> REWRITE_TAC[th; LENGTH_MAP]) THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  REMOVE_THEN "order" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`zs:lh_entry list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;
    `fs:lh_family list`;`rho:num->num`;`ps:lh_entry list`;`h:lh_level`;`g:lh_entry list`;
    `c:lh_entry list`;`u:num->num`;`own:num`;`js:lh_term list`;`ss:lh_shape list`;
    `slots:lh_slot list`;`rs:lh_term list`;`d:num->A`;`ys:A list`;`endd:num->A`;
    `x:A`;`EL l (lh_children ss)`;`z:num->A`;`i:num`;`ds:lh_term list`;`ts:lh_term list`;
    `ls:A list`;`a:A->A`;`peers:num list`;`us:lh_level list`;`base:num->A`;`pars:A list`;`vs:lh_view list`] LH_RECUR_FIELD) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    SIMP_TAC[EL_MAP; ASSUME `l < LENGTH (lh_children ss)`] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;
