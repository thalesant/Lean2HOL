let LH_FIELD_LEVEL = prove
 (`!zs k:num->A->bool w y e m r cap fs rho ps h g c u own js ss slots rs d ys endd
         x n z i es ts ls ih f j l.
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
    (!t. (!s. s IN lh_samples k v z es ==> t s IN lh_class k j)
         ==> lh_input_types k v z es t /\ lh_input_product k v z es t IN lh_class k l) /\
    (!p. p IN lh_ports k v (d o u) slots 0 x ==>
       lh_child_at k slots 0 ys p = f p /\
       lh_motive_code k ls (lh_port_target k v (d o u) slots 0 x p) (f p) IN lh_class k j)
    ==> lh_eval k y rho (lh_row_values d (APPEND (APPEND ls ys) ih))
          (lh_ih (LENGTH ls) (LENGTH ss + LENGTH ih) n (EL n ss)) IN lh_class k l`,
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
    `ys:A list`;`ls:A list`;`f:A->A`;`SUC cap`;`j:num`] LH_BRANCH_MOTIVE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th ->
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP th o SPEC
      `lh_child_code (k:num->A->bool) w r z es ts (EL i ls) (EL n ys)`))] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`y:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`rho:num->num`;
    `ps:lh_entry list`;`h:lh_level`;`g':lh_entry list`;`c':lh_entry list`;`u':num->num`;
    `f':lh_term`;`es:lh_term list`;`ts:lh_term list`;`d:num->A`;`ls:A list`;`ys:A list`;`n:num`;
    `ih:A list`;`lh_child i bs is`] LH_POSITION_PRODUCT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_TARGET; LH_INPUTS; LH_CHILD_ARGS] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ONCE_REWRITE_TAC[GSYM (ASSUME `z = lh_before_field (d:num->A) ys n o (u':num->num)`)] THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let LH_HYPOTHESIS_LEVELS = prove
 (`!zs k:num->A->bool w y e m r cap fs rho ps h g c u own js ss slots rs j.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) in
    let v = lh_eval k w r and cs = lh_children ss in
    oc_sizes k /\ lh_live k exp w /\ lh_realization k w e m r cap /\
    lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_binders g /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
      fs ps h g c u own js zs ss slots rs
    ==> ?level. !d ys endd x ls f b.
      lh_fits k w r g d /\ lh_fits k w r c (d o u) /\
      lh_walk_fields k w r d zs ys endd /\ lh_match_given k slots x ys /\
      lh_wired k v (d o u) slots 0 x b /\ LENGTH fs <= LENGTH ls /\
      (!p. p IN lh_ports k v (d o u) slots 0 x ==>
         lh_child_at k slots 0 ys p = f p /\
         lh_motive_code k ls (lh_port_target k v (d o u) slots 0 x p) (f p) IN lh_class k j)
      ==> !l ih. l < LENGTH cs /\ LENGTH ih = l ==>
            lh_eval k y rho (lh_row_values (lh_row_values d (APPEND ls ys)) ih)
              (lh_ih (LENGTH ls) (LENGTH ss + l) (EL l cs) (EL (EL l cs) ss)) IN
            lh_class k (level l)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let exp = `APPEND e (lh_permit r (lh_headers m fs))` in
  let input = [exp;`m:num`;`r:num->num`;`cap:num`;`lh_derives (APPEND e (lh_permit r (lh_headers m fs))) m r cap`;`lh_derives e m r cap`;
    `fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`g:lh_entry list`;
    `c:lh_entry list`;`u:num->num`;`own:num`;`js:lh_term list`;`ss:lh_shape list`;
    `slots:lh_slot list`;`rs:lh_term list`] in
  MP_TAC(ISPECL [`zs:lh_entry list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `e:lh_item list`;exp;`m:num`;`r:num->num`;`cap:num`;
    `lh_derives (APPEND e (lh_permit r (lh_headers m fs))) m r cap`;`fs:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`g:lh_entry list`;`c:lh_entry list`;`u:num->num`;
    `own:num`;`js:lh_term list`;`ss:lh_shape list`;`slots:lh_slot list`;`rs:lh_term list`;
    `j:num`] LH_BRANCH_LEVEL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_THEN `lev:num->num` (LABEL_TAC "lev")) THEN
  EXISTS_TAC `\l. lev (EL l (lh_children ss)):num` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL ([`zs:lh_entry list`;`k:num->A->bool`;`lh_eval (k:num->A->bool) w r`] @ input @
    [`(d:num->A) o (u:num->num)`;`x:A`;`0`;`b:A->A`]) LH_CHILD_ORDER) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; ADD_CLAUSES] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "order"))] THEN
  REMOVE_THEN "order" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`zs:lh_entry list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;
    `fs:lh_family list`;`rho:num->num`;`ps:lh_entry list`;`h:lh_level`;`g:lh_entry list`;
    `c:lh_entry list`;`u:num->num`;`own:num`;`js:lh_term list`;`ss:lh_shape list`;
    `slots:lh_slot list`;`rs:lh_term list`;`d:num->A`;`ys:A list`;`endd:num->A`;
    `x:A`;`EL l (lh_children ss)`;`z:num->A`;`i:num`;`ds:lh_term list`;`ts:lh_term list`;
    `ls:A list`;`ih:A list`;`f:A->A`;`j:num`;`lev (EL l (lh_children ss)):num`] LH_FIELD_LEVEL) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REMOVE_THEN "lev" (MP_TAC o SPECL [`EL l (lh_children ss)`;`(d:num->A) o (u:num->num)`;
      `x:A`;`0`;`b:A->A`;`z:num->A`;`i:num`;`ds:lh_term list`;`ts:lh_term list`]) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[LH_STACK_APPEND]]);;
