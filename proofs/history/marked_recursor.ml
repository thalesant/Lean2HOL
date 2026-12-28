let LH_MARKED_SITE = prove
 (`!k:num->A->bool w old e m r cap ctx N J G d h base P g depth p x y t
    n v vs peers rows i z j us ps ls js a view c subst levels qs xs a' carrier ra ca b out.
    lh_site_responses k w old e m r cap ctx N J G d /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\ (!i. lh_admissible N (d i) (h i)) /\
    lh_inert_cuts old P /\ lh_shifted base depth d /\
    (!q. P q ==> lh_eval k w r base q = w (lh_global g []) []) /\
    lh_site e m r cap p ctx x y t n v vs peers rows i z j us ps ls js a view c
      subst levels qs xs a' carrier ra ca b out
    ==> lh_marked_step k w r N J G d h P g depth x y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let k = `k:num->A->bool` and w = `w:lh_symbol->A list->A` and r = `r:num->num`
  and p = `p:lh_goal->bool` and old = `old:lh_item list` and e = `e:lh_item list`
  and ctx = [`m:num`;`r:num->num`;`cap:num`;`ctx:lh_entry list`]
  and bank = [`N:A->bool`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;`d:num->A`;`h:num->A lh_note->bool`]
  and group = [`n:num`;`v:lh_level`;`vs:lh_view list`;`peers:num list`;`rows:lh_term list`]
  and pos = [`i:num`;`z:num`;`j:num`] and major = [`a:lh_term`;`view:lh_view`;`c:lh_ctor`]
  and inst = [`us:lh_level list`;`ps:lh_term list`;`ls:lh_term list`;`js:lh_term list`]
  and fields = [`levels:lh_level list`;`qs:lh_term list`;`xs:lh_term list`;`a':lh_term`;`carrier:lh_term`] in
  let site = [p;`x:lh_term`;`y:lh_term`;`t:lh_term`] @ group @ pos @ inst @ major @ [`subst:num->lh_level`] @
    fields @ [`ra:lh_term list`;`ca:lh_term list`;`b:lh_term`;`out:lh_term`] in
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_RESPONSES]) THEN
  FIRST_ASSUM(MP_TAC o SPECL site) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_SITE]) THEN
  SUBST_ALL_TAC(ASSUME `ca = APPEND (qs:lh_term list) xs`) THEN
  SUBST_ALL_TAC(ASSUME `ra = lh_recur_args ps ls js a`) THEN
  let marks = [`base:num->A`;`P:lh_term->bool`;`g:num`;`depth:num`] in
  MATCH_MP_TAC LH_MARKED_LIFT THEN EXISTS_TAC `base:num->A` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN X_GEN_TAC `u:lh_term` THEN
  SUBST_ALL_TAC(ASSUME `x = lh_call (EL i peers) us (lh_recur_args ps ls js a)`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL ([old] @ tl marks @ [`EL i (peers:num list)`] @ inst @ [`a:lh_term`;`u:lh_term`])
    LH_PAINTED_SPINE) THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `args:lh_term list` (X_CHOOSE_THEN `ix:lh_term list`
      (X_CHOOSE_THEN `u':lh_term` STRIP_ASSUME_TAC)))] THEN
  MP_TAC(ISPECL ([k;w;old;e] @ ctx @ bank @ marks @ [p;`vs:lh_view list`;`view:lh_view`;`c:lh_ctor`;
    `lh_row_shapes vs z`;`levels:lh_level list`;`qs:lh_term list`;`xs:lh_term list`;`a:lh_term`;
    `a':lh_term`;`carrier:lh_term`;`b:lh_term`;`u':lh_term`])
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PAINT_MAJOR)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `ys:lh_term list` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL ([k;w;r] @ bank @ marks @
    [`n:num`;`vs:lh_view list`;`peers:num list`;`i:num`;`z:num`] @ inst @ major @
    [`xs:lh_term list`;`a':lh_term`;`args:lh_term list`;`ix:lh_term list`;`u':lh_term`;`ys:lh_term list`])
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_POSITION_RESPONSE)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[GSYM APPEND_ASSOC; GSYM (ASSUME `subst = lh_actuals us`);
      GSYM (ASSUME `EL z rows = lh_row_body (lh_formals n) vs peers z`);
      GSYM (ASSUME `y = lh_open_many (APPEND ps (APPEND ls xs)) (lh_inst subst (EL z rows))`)] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "response"))] THEN
  EXISTS_TAC `lh_open_many (APPEND args ys) (lh_inst subst (EL z rows))` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL ([k;w;e] @ ctx @ bank @ [p;`EL i (peers:num list)`;`us:lh_level list`;
    `lh_recur_args ps ls js a`;`out:lh_term`;`APPEND args (APPEND ix [u':lh_term])`] @ marks)
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PAINTED_PREFIX)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d (lh_open_many (APPEND args ys) (lh_inst subst (EL z rows))) =
      lh_eval k w r d y` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_PAINT_VALUE THEN MAP_EVERY EXISTS_TAC [`P:lh_term->bool`;`g:num`;
      `depth:num`;`base:num->A`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `u:lh_term`)) THEN
  USE_THEN "response" SUBST1_TAC THEN
  REWRITE_TAC[ASSUME `lh_eval (k:num->A->bool) w r d (lh_call (EL i peers) us (lh_recur_args ps ls js a)) =
    lh_eval k w r d y`] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> rhs(concl th) = `lh_eval (k:num->A->bool) w r d y`)) THEN
  MATCH_MP_TAC (CONJUNCT1 (CONJUNCT2 (SPEC_ALL LH_MASK_LAWS))) THEN
  MATCH_MP_TAC LH_NOTES_ADMISSIBLE THEN FIRST_ASSUM ACCEPT_TAC);;

let LH_MARKED_RECURSOR = prove
 (`!k:num->A->bool w old e m r cap ctx N J G d h base P g depth p x y t.
    lh_site_responses k w old e m r cap ctx N J G d /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\ (!i. lh_admissible N (d i) (h i)) /\
    lh_inert_cuts old P /\ lh_shifted base depth d /\
    (!q. P q ==> lh_eval k w r base q = w (lh_global g []) []) /\
    lh_iota e m r cap p ctx x y t
    ==> lh_marked_step k w r N J G d h P g depth x y`,
  REWRITE_TAC[LH_SITE_CASES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let _,args = strip_comb(concl th) in
    let tac = MP_TAC(ISPECL ([`k:num->A->bool`;`w:lh_symbol->A list->A`;`old:lh_item list`;
      `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`ctx:lh_entry list`;`N:A->bool`;`J:num->num`;
      `G:lh_symbol->A lh_note->bool`;`d:num->A`;`h:num->A lh_note->bool`;`base:num->A`;`P:lh_term->bool`;
      `g:num`;`depth:num`;`p:lh_goal->bool`;`x:lh_term`;`y:lh_term`;`t:lh_term`] @ snd(chop_list 9 args))
        LH_MARKED_SITE) in tac) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]]);;

let LH_PLAIN_RECURSOR = prove
 (`!k:num->A->bool w old e m r cap ctx N J G d h p x y t.
    lh_site_responses k w old e m r cap ctx N J G d /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\ (!i. lh_admissible N (d i) (h i)) /\
    lh_iota e m r cap p ctx x y t
    ==> lh_notes k w r N J G d h x = lh_notes k w r N J G d h y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`old:lh_item list`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`ctx:lh_entry list`;`N:A->bool`;`J:num->num`;
    `G:lh_symbol->A lh_note->bool`;`d:num->A`;`h:num->A lh_note->bool`;`d:num->A`;`\q:lh_term. F`;
    `0`;`0`;`p:lh_goal->bool`;`x:lh_term`;`y:lh_term`;`t:lh_term`] LH_MARKED_RECURSOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LH_INERT_CUTS; LH_SHIFTED; ADD; o_DEF; ETA_AX];
    DISCH_THEN(MP_TAC o SPEC `x:lh_term` o GEN_REWRITE_RULE I [LH_MARKED_STEP])] THEN
  REWRITE_TAC[LH_PAINT_ID; LH_DECORATED; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:lh_term` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`y:lh_term`;`\q:lh_term. F`;`0`;`0`;`u:lh_term`;`[]:num list`] LH_PAINT_ABSENT) THEN
  SUBGOAL_THEN `!t. lh_absent [] t` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_ABSENT; MEM] THEN MESON_TAC[];
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;
