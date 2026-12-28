let LH_RESPONSE_ACTION = prove
 (`!e m r cap p g vs view c shapes levels qs xs a a' carrier N:A->bool E R B out.
    lh_major_mode e m r cap p g vs view c shapes levels qs xs a a' carrier /\
    LENGTH xs = LENGTH (lh_fields c) /\
    R a' = lh_mask N (E a') (lh_build_notes (lh_cname c) (MAP E xs) (lh_vector_notes R xs)) /\
    (N (E a') ==> ALL N (MAP E xs)) /\ ALL2 (lh_admissible N) (MAP E xs) (MAP R xs) /\
    lh_flow (B (MAP E xs)) /\ out = B (MAP E xs) (lh_vector_notes R xs)
    ==> lh_action e m r cap p g vs view c shapes levels qs xs a a' carrier N E R B out`,
  REWRITE_TAC[LH_ACTION] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `a = (a':lh_term)` THENL
   [SUBST_ALL_TAC(ASSUME `a = (a':lh_term)`) THEN ASM_CASES_TAC `(N:A->bool) (E (a':lh_term))` THENL
     [DISJ2_TAC THEN DISJ1_TAC THEN
      SUBGOAL_THEN `ALL (N:A->bool) (MAP (E:lh_term->A) xs)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`N:A->bool`;`MAP (E:lh_term->A) xs`;`MAP (R:lh_term->A lh_note->bool) xs`]
        LH_EMPTY_SLOTS) THEN
      ASM_REWRITE_TAC[LH_SLOT_MAP; ALL_MAP; o_DEF] THEN ASM_MESON_TAC[ALL_MAP; o_DEF];
      DISJ1_TAC THEN ASM_SIMP_TAC[LH_MASK; LH_READ_BUILD]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_MAJOR_MODE]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THENL
   [DISJ1_TAC THEN
    SUBGOAL_THEN `xs = ([]:lh_term list)` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[LH_K_GUARD; LENGTH; LENGTH_EQ_NIL]; ALL_TAC] THEN
    SUBGOAL_THEN `lh_vector_notes (R:lh_term->A lh_note->bool) [] = {}` ASSUME_TAC THENL
     [REWRITE_TAC[LH_VECTOR_NOTES; EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; LENGTH; CONJUNCT1 LT];
      ASM_REWRITE_TAC[MAP]];
    DISJ2_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_REBUILD]) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> lhs(concl th) = `LENGTH (xs:lh_term list)`)) THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `xs:lh_term list`)) THEN
    ASM_REWRITE_TAC[LENGTH_LIST_OF_SEQ]]);;

let LH_RESPONSE_PEERS = prove
 (`!k:num->A->bool w old e m r cap ctx N J G d h.
    lh_site_responses k w old e m r cap ctx N J G d /\ (!i. lh_admissible N (d i) (h i))
    ==> lh_peer_installed k w e m r cap ctx N J G d h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_PEER_INSTALLED] THEN
  MAP_EVERY X_GEN_TAC [`p:lh_goal->bool`;`x:lh_term`;`y:lh_term`;`t:lh_term`;`n:num`;`v:lh_level`;
    `vs:lh_view list`;`peers:num list`;`rows:lh_term list`;`i:num`;`z:num`;`j:num`;`us:lh_level list`;
    `ps:lh_term list`;`ls:lh_term list`;`js:lh_term list`;`a:lh_term`;`view:lh_view`;`c:lh_ctor`;
    `subst:num->lh_level`;`levels:lh_level list`;`qs:lh_term list`;`xs:lh_term list`;`a':lh_term`;
    `carrier:lh_term`;`ra:lh_term list`;`ca:lh_term list`;`b:lh_term`;`out:lh_term`] THEN STRIP_TAC THEN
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
  MATCH_MP_TAC LH_RESPONSE_ACTION THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [SUBST1_TAC(ASSUME `a' = lh_call (lh_cname c) levels (APPEND qs xs)`) THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PREFIX_BUILD) THEN
    MAP_EVERY EXISTS_TAC [e;`m:num`;`cap:num`;`ctx:lh_entry list`;p;`b:lh_term`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> lhs(concl th) =
      `(G:lh_symbol->A lh_note->bool) (lh_global (lh_cname c) (MAP (lh_leval r) levels))`)) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; LH_CTOR_INSTRUCTION];
    ASM_SIMP_TAC[LH_SLOT_ADMISSIBLE];
    REWRITE_TAC[LH_PEER_PROGRAM; LH_ROW_FLOW];
    MP_TAC(ISPECL ([k;w;r] @ bank @ [`ps:lh_term list`;`ls:lh_term list`;`subst:num->lh_level`;
      `n:num`;`vs:lh_view list`;`peers:num list`;`z:num`;`rows:lh_term list`;`xs:lh_term list`]) LH_PEER_PROGRAM_EQ) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM (ASSUME `y = lh_open_many (APPEND ps (APPEND ls xs)) (lh_inst subst (EL z rows))`)] THEN
    MP_TAC(ISPECL ([k;w;old;e] @ ctx @ bank @ [p;`x:lh_term`;`y:lh_term`;`t:lh_term`]) LH_PLAIN_RECURSOR) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC); REWRITE_TAC[]] THEN
    REWRITE_TAC[LH_SITE_CASES] THEN MAP_EVERY EXISTS_TAC (group @ pos @ inst @ major @ [`subst:num->lh_level`] @ fields @
      [`lh_recur_args ps ls js a`;`APPEND (qs:lh_term list) xs`;`b:lh_term`;`out:lh_term`]) THEN
    FIRST_ASSUM ACCEPT_TAC]);;
