let LH_FIELD_SECTION = prove
 (`!zs k:num->A->bool w y e m r cap fs rho ps h g c u own js ss slots rs d ys endd
         x n z i es ts ls ih f a j.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    let v = lh_eval k w r in
    oc_sizes k /\ lh_live k exp w /\ lh_realization k w e m r cap /\
    lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_binders g /\ lh_fits k w r g d /\ lh_fits k w r c (d o u) /\
    lh_walk_fields k w r d zs ys endd /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
      fs ps h g c u own js zs ss slots rs /\
    lh_match_given k slots x ys /\ lh_branch_at k (d o u) slots x n z i es ts /\
    LENGTH fs <= LENGTH ls /\
    (!p. p IN lh_ports k v (d o u) slots 0 x ==>
       lh_child_at k slots 0 ys p = f p /\
       lh_motive_code k ls (lh_port_target k v (d o u) slots 0 x p) (f p) IN lh_class k j /\
       a p IN lh_el k (lh_motive_code k ls (lh_port_target k v (d o u) slots 0 x p) (f p)))
    ==> lh_curry_inputs k v z es (a o lh_pair k (lh_nat k n)) IN
        lh_el k (lh_eval k y rho (lh_row_values d (APPEND (APPEND ls ys) ih))
          (lh_ih (LENGTH ls) (LENGTH ss + LENGTH ih) n (EL n ss)))`,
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
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`(d:num->A) o (u:num->num)`;
    `slots:lh_slot list`;`x:A`;`n:num`;`z:num->A`;`i:num`;`es:lh_term list`;`ts:lh_term list`;
    `ys:A list`;`ls:A list`;`f:A->A`;`a:A->A`;`SUC cap`;`j:num`] LH_BRANCH_ANSWERS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`y:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`rho:num->num`;
    `ps:lh_entry list`;`h:lh_level`;`g':lh_entry list`;`c':lh_entry list`;`u':num->num`;
    `f':lh_term`;`es:lh_term list`;`ts:lh_term list`;`d:num->A`;`ls:A list`;`ys:A list`;`n:num`;
    `ih:A list`;`lh_child i bs is`;`j:num`;`(a:A->A) o lh_pair k (lh_nat k n)`] LH_POSITION_SECTION) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_TARGET; LH_INPUTS; LH_CHILD_ARGS] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[]]);;

let LH_NUMBERED_WALK = prove
 (`!n k:num->A->bool y rho q ts hs.
    n <= LENGTH hs /\
    (!l ih. l < n /\ LENGTH ih = l ==>
       EL l hs IN lh_el k (lh_eval k y rho (lh_row_values q ih) (ts l)))
    ==> let xs = list_of_seq (\l. EL l hs) n in
        lh_walk_fields k y rho q (list_of_seq (\l. lh_assume (ts l)) n) xs
          (lh_row_values q xs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN INDUCT_TAC THENL
   [REWRITE_TAC[list_of_seq; LH_WALK_FIELDS; LH_ROW_VALUES; FUN_EQ_THM; LENGTH; LT; SUB_0];
    REPEAT GEN_TAC THEN STRIP_TAC] THEN
  REWRITE_TAC[list_of_seq; LH_STACK_APPEND] THEN
  MATCH_MP_TAC LH_WALK_JOIN THEN
  EXISTS_TAC `lh_row_values (q:num->A) (list_of_seq (\l. EL l hs) n)` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[ARITH_RULE `l < n ==> l < SUC n`]];
    REWRITE_TAC[LH_WALK_FIELDS; LH_STACK_CONS; LH_ENTRY_INJ; CONS_11] THEN
    MAP_EVERY EXISTS_TAC [`(ts:num->lh_term) n`;`EL n (hs:A list)`;`[]:A list`] THEN
    ASM_SIMP_TAC[LENGTH_LIST_OF_SEQ; LT; ARITH_RULE `n < SUC n`] THEN
    REWRITE_TAC[FUN_EQ_THM; LH_ROW_VALUES; LENGTH; LT; SUB_0]]);;

let LH_HYPOTHESIS_WALK = prove
 (`!zs k:num->A->bool w y e m r cap fs rho ps h g c u own js ss slots rs d ys endd
         x ls f a j.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    let v = lh_eval k w r in
    oc_sizes k /\ lh_live k exp w /\ lh_realization k w e m r cap /\
    lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_binders g /\ lh_fits k w r g d /\ lh_fits k w r c (d o u) /\
    lh_walk_fields k w r d zs ys endd /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
      fs ps h g c u own js zs ss slots rs /\
    lh_match_given k slots x ys /\
    LENGTH fs <= LENGTH ls /\
    (!p. p IN lh_ports k v (d o u) slots 0 x ==>
       lh_child_at k slots 0 ys p = f p /\
       lh_motive_code k ls (lh_port_target k v (d o u) slots 0 x p) (f p) IN lh_class k j /\
       a p IN lh_el k (lh_motive_code k ls (lh_port_target k v (d o u) slots 0 x p) (f p)))
    ==> let hs = lh_assemble k v (d o u) slots 0 x a T in
        let ts = lh_children ss in
        let q = lh_row_values d (APPEND ls ys) in
        LENGTH hs = LENGTH ts /\
        lh_walk_fields k y rho q
          (list_of_seq (\l. lh_assume
            (lh_ih (LENGTH ls) (LENGTH ss + l) (EL l ts) (EL (EL l ts) ss))) (LENGTH ts))
          hs (lh_row_values q hs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let exp = `APPEND e (lh_permit r (lh_headers m fs))` in
  let input = [exp;`m:num`;`r:num->num`;`cap:num`;`lh_derives (APPEND e (lh_permit r (lh_headers m fs))) m r cap`;`lh_derives e m r cap`;
    `fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`g:lh_entry list`;
    `c:lh_entry list`;`u:num->num`;`own:num`;`js:lh_term list`;`ss:lh_shape list`;
    `slots:lh_slot list`;`rs:lh_term list`] in
  MP_TAC(ISPECL ([`zs:lh_entry list`;`k:num->A->bool`;`lh_eval (k:num->A->bool) w r`] @ input @
    [`(d:num->A) o (u:num->num)`;`x:A`;`0`;`a:A->A`]) LH_CHILD_ORDER) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; ADD_CLAUSES] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "order"))] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `hs = lh_assemble (k:num->A->bool) (lh_eval k w r) ((d:num->A) o u) slots 0 x a T` THEN
  SUBGOAL_THEN `list_of_seq (\l. EL l (hs:A list)) (LENGTH (lh_children ss)) = hs` ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [LIST_EQ] THEN ASM_SIMP_TAC[LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`LENGTH (lh_children ss)`;`k:num->A->bool`;`y:lh_symbol->A list->A`;`rho:num->num`;
    `lh_row_values (d:num->A) (APPEND ls ys)`;
    `\l. lh_ih (LENGTH (ls:A list)) (LENGTH ss + l) (EL l (lh_children ss))
       (EL (EL l (lh_children ss)) ss)`;`hs:A list`] LH_NUMBERED_WALK) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`;`ih:A list`] THEN STRIP_TAC THEN
  REMOVE_THEN "order" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`zs:lh_entry list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;
    `fs:lh_family list`;`rho:num->num`;`ps:lh_entry list`;`h:lh_level`;`g:lh_entry list`;
    `c:lh_entry list`;`u:num->num`;`own:num`;`js:lh_term list`;`ss:lh_shape list`;
    `slots:lh_slot list`;`rs:lh_term list`;`d:num->A`;`ys:A list`;`endd:num->A`;
    `x:A`;`EL l (lh_children ss)`;`z:num->A`;`i:num`;`ds:lh_term list`;`ts:lh_term list`;
    `ls:A list`;`ih:A list`;`f:A->A`;`a:A->A`;`j:num`] LH_FIELD_SECTION) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[LH_STACK_APPEND]]);;
