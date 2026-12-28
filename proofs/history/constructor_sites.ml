(* A single chosen instance and an agreeing caller. The caller need
   not realize the extension. Only the earlier root layer is used. *)
let LH_CTOR_SITE = new_definition
 `lh_ctor_site (k:num->A->bool) w v y e m b cap fs ps h f j c qs ds js <=>
    let env = APPEND e (lh_permit b (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e w /\ lh_agrees (lh_vocab e) w v /\
    lh_live k env v /\ lh_agrees (lh_vocab env) v y /\
    lh_check_families e m b cap fs ps h /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\ EL j (lh_ctors f) = lh_con c qs ds js /\
    lh_owner_laws k w v m b ps h f`;;

let LH_SITE_ACCESS = prove
 (`!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js.
    let env = APPEND e (lh_permit b (lh_headers m fs)) in
    let t = lh_close (APPEND qs ds) (lh_result_term m f ds js) in
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js ==>
      lh_scope 0 t /\ lh_uscope m t /\ lh_reads (lh_vocab env) b t /\
      lh_binders (APPEND qs ds) /\ lh_n2 env m b cap [] (APPEND qs ds) /\
      LENGTH (lh_pars f) = LENGTH ps /\ LENGTH qs = LENGTH ps /\
      LENGTH js = LENGTH (lh_indices f) /\
      lh_lscope m (lh_height f) /\ lh_leval b (lh_height f) = lh_leval b h`,
  REWRITE_TAC[LH_CTOR_SITE; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`b:num->num`;`cap:num`;`fs:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`f:lh_family`;`j:num`;`c:num`;
    `qs:lh_entry list`;`ds:lh_entry list`;`js:lh_term list`] LH_CTOR_FACTS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (lh_con c qs ds js) (lh_ctors f)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM_EL]; ALL_TAC] THEN
  MP_TAC(SPECL [`APPEND e (lh_permit b (lh_headers m fs))`;`m:num`;`b:num->num`;
    `cap:num`;`fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;
    `f:lh_family`;`c:num`;`qs:lh_entry list`;`ds:lh_entry list`;`js:lh_term list`] LH_CTOR_ACCESS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[GSYM ALL_MEM] LH_CHECK_FAMILIES]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_LIVE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_CON_TYPE; LH_CON_TAIL; LH_RESULT_TERM;
    LH_CLOSE; ITLIST_APPEND] THEN
  SUBGOAL_THEN `lh_header_ok e m b cap ps h f` MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_HEADER_OK; LET_DEF; LET_END_DEF; LH_LEQUIV] THEN MESON_TAC[]);;

let LH_SELECTED_HEIGHT = prove
 (`!u us r b. lh_lscope (LENGTH us) u /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us
    ==> lh_leval r (lh_lsub (lh_actuals us) u) = lh_leval b u`,
  REWRITE_TAC[LH_LSCOPE; LH_LEVAL_SUB] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_LEVAL_AGREE THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i < LENGTH (us:lh_level list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `list_of_seq b (LENGTH us) = MAP (lh_leval r) us` THEN
  DISCH_THEN(MP_TAC o AP_TERM `EL i:num list->num`) THEN
  ASM_SIMP_TAC[EL_MAP; EL_LIST_OF_SEQ; o_THM; LH_ACTUALS] THEN MESON_TAC[]);;

let LH_CTOR_SUPPLY = prove
 (`!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js r d us xs ys t.
    let E = lh_eval k y r d in
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH (lh_pars f) /\ LENGTH ys = LENGTH ds /\
    lh_supplied k y r d (lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js)))
      (APPEND xs ys) t
    ==> ALL (lh_valid k) (MAP E ys) /\
        lh_leval r (lh_lsub (lh_actuals us) (lh_height f)) = lh_leval b h /\
        ?u p. lh_walk_fields k v b (\i. lh_star k) qs (MAP E xs) u /\
              lh_walk_fields k v b u ds (MAP E ys) p /\
              E t = lh_eval k v b p (lh_result_term m f ds js)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_ACCESS)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_SITE]) THEN
  let env = `APPEND e (lh_permit b (lh_headers m fs))` in
  MP_TAC(ISPECL [`APPEND qs ds:lh_entry list`;`k:num->A->bool`;`y:lh_symbol->A list->A`;
    `v:lh_symbol->A list->A`;`r:num->num`;`b:num->num`;`d:num->A`;
    `\i:num. lh_star (k:num->A->bool)`;`us:lh_level list`;
    `lh_vocab (APPEND e (lh_permit b (lh_headers m fs)))`;`lh_result_term m f ds js`;
    `APPEND xs ys:lh_term list`;`t:lh_term`] LH_SUPPLY_CLOSED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND] THEN
    REWRITE_TAC[LH_CLOSE; ITLIST_APPEND; LH_RESULT_TERM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_CON_TYPE; LH_CON_TAIL; LH_CLOSE]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `p:num->A` STRIP_ASSUME_TAC))] THEN
  MP_TAC(ISPECL [`APPEND qs ds:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    env;`m:num`;`b:num->num`;`cap:num`;`[]:lh_entry list`;
    `\i:num. lh_star (k:num->A->bool)`;
    `MAP (lh_eval (k:num->A->bool) y r d) (APPEND xs ys)`;`p:num->A`] LH_WALK_VALID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LH_FITS_EMPTY] THEN ASM_MESON_TAC[LH_LIVE];
    REWRITE_TAC[MAP_APPEND; ALL_APPEND] THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`lh_height f`;`us:lh_level list`;`r:num->num`;`b:num->num`]
      LH_SELECTED_HEIGHT) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`qs:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `b:num->num`;`\i:num. lh_star (k:num->A->bool)`;
    `MAP (lh_eval (k:num->A->bool) y r d) xs`;`ds:lh_entry list`;
    `MAP (lh_eval (k:num->A->bool) y r d) ys`;`p:num->A`] LH_CUT_WALK) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAP_APPEND]) THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN MESON_TAC[]);;

let LH_SITE_SATURATION = prove
 (`!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js r d us xs ys t.
    let E = lh_eval k y r d and l = lh_leval b h in
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH (lh_pars f) /\ LENGTH ys = LENGTH ds /\
    y (lh_global c (list_of_seq b m)) [] =
      lh_constructor k v m b h f j (lh_con c qs ds js) /\
    lh_supplied k y r d (lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js)))
      (APPEND xs ys) t
    ==> ALL (lh_valid k) (MAP E ys) /\
        lh_leval r (lh_lsub (lh_actuals us) (lh_height f)) = l /\
        E (lh_call c us (APPEND xs ys)) = lh_make k l (E t) j (MAP E ys) /\
        lh_make k l (E t) j (MAP E ys) IN lh_el k (E t) /\
        ?u p. lh_walk_fields k v b (\i. lh_star k) qs (MAP E xs) u /\
              lh_walk_fields k v b u ds (MAP E ys) p /\
              E t = lh_eval k v b p (lh_result_term m f ds js) /\
              lh_restored_fibre k l (lh_name f) (list_of_seq b m)
                (MAP E xs) (MAP (lh_eval k v b p) js)
                (lh_ctor_meanings k v b u f) (E t)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let site = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`b:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;
    `h:lh_level`;`f:lh_family`;`j:num`;`c:num`;`qs:lh_entry list`;`ds:lh_entry list`;
    `js:lh_term list`] in
  let lookup = (fst(chop_list 3 site)) @ [`y:lh_symbol->A list->A`] @ (snd(chop_list 3 site)) @
    [`r:num->num`;`d:num->A`;`us:lh_level list`;`xs:lh_term list`;
     `ys:lh_term list`;`t:lh_term`] in
  MP_TAC(ISPECL lookup LH_CTOR_SUPPLY) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_ACCESS)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_SITE]) THEN
  SUBGOAL_THEN `lh_realization (k:num->A->bool) v
     (APPEND e (lh_permit b (lh_headers m fs))) m b cap` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LIVE]; ALL_TAC] THEN
  MP_TAC(ISPECL site LH_CONSTRUCTOR_TERMINAL) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(MP_TAC o SPECL [`MAP (lh_eval (k:num->A->bool) y r d) xs`;`u:num->A`;
    `MAP (lh_eval (k:num->A->bool) y r d) ys`;`p:num->A`] o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[LH_RUN_CALL; MAP_APPEND] THEN
  ONCE_REWRITE_TAC[GSYM (ASSUME `list_of_seq b m = MAP (lh_leval r) us`)] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`u:num->A`;`p:num->A`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL (site @ [`p:num->A`]) (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_END)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`APPEND qs ds:lh_entry list`;`k:num->A->bool`;
      `v:lh_symbol->A list->A`;`b:num->num`;`[]:lh_entry list`;
      `\i:num. lh_star (k:num->A->bool)`;
      `APPEND (MAP (lh_eval (k:num->A->bool) y r d) xs) (MAP (lh_eval k y r d) ys)`;
      `p:num->A`] LH_WALK_FITS) THEN
    REWRITE_TAC[LH_FITS_EMPTY; APPEND] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC LH_WALK_JOIN THEN EXISTS_TAC `u:num->A` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN `(\i. (p:num->A) (LENGTH (ds:lh_entry list) + i)) = u` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[LH_WALK_FIELDS_OFFSET]; ALL_TAC] THEN
  MP_TAC(MATCH_MP LH_READ_BELOW_FIELDS
    (ASSUME `lh_walk_fields (k:num->A->bool) v b u ds (MAP (lh_eval k y r d) ys) p`)) THEN
  MP_TAC(CONJUNCT1 (MATCH_MP LH_WALK_SEQUENCE
    (ASSUME `lh_walk_fields (k:num->A->bool) v b (\i. lh_star k) qs
      (MAP (lh_eval k y r d) xs) u`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let LH_SITE_PUBLIC = prove
 (`!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js r d us xs ys t.
    let E = lh_eval k y r d in
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH (lh_pars f) /\ LENGTH ys = LENGTH ds /\
    y (lh_global c (list_of_seq b m)) [] =
      lh_constructor k v m b h f j (lh_con c qs ds js) /\
    lh_supplied k y r d (lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js)))
      (APPEND xs ys) t
    ==> if lh_leval r (lh_lsub (lh_actuals us) (lh_height f)) = 0
        then E (lh_call c us (APPEND xs ys)) = lh_star k
        else lh_public_node k (E (lh_call c us (APPEND xs ys))) (lh_name f) j (MAP E ys)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`b:num->num`;`cap:num`;
    `fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`f:lh_family`;`j:num`;`c:num`;
    `qs:lh_entry list`;`ds:lh_entry list`;`js:lh_term list`;`r:num->num`;`d:num->A`;
    `us:lh_level list`;`xs:lh_term list`;`ys:lh_term list`;`t:lh_term`] LH_SITE_SATURATION) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[LH_MAKE]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_SITE]) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o MATCH_MP LH_RESTORED_CASES o
    CONJ (ASSUME `oc_sizes (k:num->A->bool)`)) THEN
  DISCH_THEN(MP_TAC o SPECL [`j:num`;`MAP (lh_eval (k:num->A->bool) y r d) ys`]) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(h = 0) ==> 0 < h`]);;

(* Recover the semantic field vector of a singleton subject and its
   walk, even when the subject is not given by constructor syntax. *)
let LH_SINGLE_SUBJECT = prove
 (`!k:num->A->bool w v y e m b cap fs ps h f c qs ds js xs u a ix z.
    lh_ctor_site k w v y e m b cap fs ps h f 0 c qs ds js /\
    lh_ctors f = [lh_con c qs ds js] /\
    lh_walk_fields k v b (\i. lh_star k) qs xs u /\
    lh_restored_fibre k (lh_leval b h) (lh_name f) (list_of_seq b m) xs ix
       (lh_ctor_meanings k v b u f) a /\ z IN lh_el k a
    ==> ?ys p. lh_walk_fields k v b u ds ys p /\
                MAP (lh_eval k v b p) js = ix /\
                ALL (lh_valid k) ys /\ LENGTH ys = LENGTH ds /\
                z = lh_make k (lh_leval b h) a 0 ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_ACCESS)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_SITE]) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP LH_RESTORED_CASES o
      CONJ (ASSUME `oc_sizes (k:num->A->bool)`)) THEN
  DISCH_THEN(MP_TAC o SPEC `z:A`) THEN
  ASM_REWRITE_TAC[LH_CTOR_MEANINGS; MAP; LENGTH; LT_SUC_LE; LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `ys:A list` STRIP_ASSUME_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `j = 0`; EL; HD; LH_CTOR_MEANING; SND;
    LH_FIELDS; LH_RESULTS]) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:num->A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`ys:A list`;`p:num->A`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ds:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `APPEND e (lh_permit b (lh_headers m fs))`;`m:num`;`b:num->num`;`cap:num`;
    `qs:lh_entry list`;`u:num->A`;`ys:A list`;`p:num->A`] LH_WALK_VALID) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_N2; APPEND; LH_BINDERS; ALL_APPEND; LH_LIVE]) THEN
  ASM_REWRITE_TAC[LH_N2; LH_BINDERS] THEN
  MP_TAC(ISPECL [`qs:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `b:num->num`;`[]:lh_entry list`;`\i:num. lh_star (k:num->A->bool)`;
    `xs:A list`;`u:num->A`] LH_WALK_FITS) THEN
  ASM_REWRITE_TAC[LH_FITS_EMPTY; APPEND]);;
