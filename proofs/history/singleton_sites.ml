(* A later caller sees the root header at precisely the issued tuple. *)
let LH_SITE_HEADER = prove
 (`!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js.
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js
    ==> lh_header_ok e m b cap ps h f /\ lh_agrees (lh_vocab e) w y /\
        y (lh_global (lh_name f) (list_of_seq b m)) =
        v (lh_global (lh_name f) (list_of_seq b m))`,
  REWRITE_TAC[LH_CTOR_SITE; LET_DEF; LET_END_DEF; LH_AGREES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [REWRITE_RULE[GSYM ALL_MEM] LH_CHECK_FAMILIES]) THEN ASM_SIMP_TAC[];
    GEN_TAC THEN DISCH_TAC THEN TRANS_TAC EQ_TRANS `(v:lh_symbol->A list->A) z` THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[SUBSET; LH_VOCAB_APPEND];
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[LH_VOCAB; IN_ELIM_THM] THEN DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`lh_name f`;`list_of_seq (b:num->num) m`] THEN
    REWRITE_TAC[LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM] THEN
    DISJ1_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`lh_name f`;`m:num`;`lh_header f`] THEN
    REWRITE_TAC[LH_HEADERS; MEM_MAP] THEN EXISTS_TAC `f:lh_family` THEN
    ASM_REWRITE_TAC[]]);;

(* The label is fixed by the result carrier, independently of the fields. *)
let LH_COMMON_LABEL = prove
 (`!k:num->A->bool h f ns xs js cs a j.
    oc_sizes k /\ lh_restored_fibre k h f ns xs js cs a /\ ~(h = 0)
    ==> ?l. lh_valid k l /\ !ys. lh_make k h a j ys = lh_node k l ys`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_RESTORED_FIBRE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_LOCAL_LAWS]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP LH_TRACK_MAKE o
    CONJ (ASSUME `oc_sizes (k:num->A->bool)`) o CONJ
               (MATCH_MP (ARITH_RULE `~(h = 0) ==> 0 < h`) (ASSUME `~(h = 0)`))) THEN STRIP_TAC THEN
  EXISTS_TAC `lh_tuple (k:num->A->bool) [lh_family k f ns 0 h;lh_series k t;lh_nat k j]` THEN
  ASM_SIMP_TAC[LH_TUPLE_VALID; LH_NAT_VALID; ALL]);;

let LH_SITE_UNINDEXED = prove
 (`!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js r d us xs ys u p.
    let E = lh_eval k y r d in
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    list_of_seq b m = MAP (lh_leval r) us /\ lh_indices f = [] /\
    lh_walk_fields k v b (\i. lh_star k) qs (MAP E xs) u /\
    lh_walk_fields k v b u ds ys p
    ==> E (lh_call (lh_name f) us xs) = lh_eval k v b p (lh_result_term m f ds js)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_ACCESS)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o MATCH_MP LH_SITE_HEADER) THEN
  SUBGOAL_THEN `js:lh_term list = []` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[LENGTH_EQ_NIL]; ALL_TAC] THEN
  MP_TAC(MATCH_MP LH_READ_BELOW_FIELDS
    (ASSUME `lh_walk_fields (k:num->A->bool) v b u ds ys p`)) THEN
  MP_TAC(CONJUNCT1 (MATCH_MP LH_WALK_SEQUENCE
    (ASSUME `lh_walk_fields (k:num->A->bool) v b (\i. lh_star k) qs
      (MAP (lh_eval k y r d) xs) u`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LH_RESULT_TERM; LH_RUN_CALL; LH_FORMAL_KEY; APPEND_NIL] THEN
  ONCE_REWRITE_TAC[GSYM (ASSUME `list_of_seq b m = MAP (lh_leval r) us`)] THEN
  ASM_REWRITE_TAC[]);;

let LH_SITE_BUILDS = prove
 (`!k:num->A->bool w v y e m b cap fs ps h f c qs ds js r d us xs ys t.
    let E = lh_eval k y r d in
    lh_ctor_site k w v y e m b cap fs ps h f 0 c qs ds js /\
    lh_ctors f = [lh_con c qs ds js] /\
    LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH (lh_pars f) /\ LENGTH ys = LENGTH ds /\
    y (lh_global c (list_of_seq b m)) [] =
      lh_constructor k v m b h f 0 (lh_con c qs ds js) /\
    lh_supplied k y r d (lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js)))
      (APPEND xs ys) t
    ==> let a = E (lh_call c us (APPEND xs ys)) in
        let S = lh_el k (E (lh_call (lh_name f) us xs)) in
        (a = lh_star k /\ (lh_indices f = [] ==> !z. z IN S ==> z = lh_star k)) \/
        (?l. lh_valid k l /\ ALL (lh_valid k) (MAP E ys) /\ a = lh_node k l (MAP E ys) /\
             (lh_indices f = [] ==> !z. z IN S ==>
                ?zs. ALL (lh_valid k) zs /\ LENGTH zs = LENGTH ds /\ z = lh_node k l zs))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`b:num->num`;`cap:num`;
    `fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`f:lh_family`;`0`;`c:num`;
    `qs:lh_entry list`;`ds:lh_entry list`;`js:lh_term list`;`r:num->num`;`d:num->A`;
    `us:lh_level list`;`xs:lh_term list`;`ys:lh_term list`;`t:lh_term`] in
  MP_TAC(ISPECL args LH_SITE_SATURATION) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_indices f = [] ==> !z.
     z IN lh_el (k:num->A->bool) (lh_eval k y r d (lh_call (lh_name f) us xs)) ==>
     ?zs. ALL (lh_valid k) zs /\ LENGTH zs = LENGTH (ds:lh_entry list) /\
          z = lh_make k (lh_leval b h) (lh_eval k y r d t) 0 zs` (LABEL_TAC "subjects") THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL (fst(chop_list 21 args) @ [`MAP (lh_eval (k:num->A->bool) y r d) ys`;
      `u:num->A`;`p:num->A`]) LH_SITE_UNINDEXED) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL (fst(chop_list 12 args) @ fst(chop_list 4 (snd(chop_list 13 args))) @ [`MAP (lh_eval (k:num->A->bool) y r d) xs`;
      `u:num->A`;`lh_eval (k:num->A->bool) y r d t`;`MAP (lh_eval (k:num->A->bool) v b p) js`;
      `z:A`]) LH_SINGLE_SUBJECT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `zs:A list`
      (X_CHOOSE_THEN `q:num->A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `zs:A list` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `lh_leval b h = 0` THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[LH_MAKE] THEN
    USE_THEN "subjects" (MP_TAC o REWRITE_RULE[LH_MAKE]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISJ2_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_SITE]) THEN
  FIRST_ASSUM(MP_TAC o SPEC `0` o MATCH_MP LH_COMMON_LABEL o
    CONJ (ASSUME `oc_sizes (k:num->A->bool)`) o
    C CONJ (ASSUME `~(lh_leval b h = 0)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `l:A` THEN REMOVE_THEN "subjects" MP_TAC THEN ASM_REWRITE_TAC[]);;

(* A constructor prefix fixes the parameter stack. Every semantic walk
   from that stack supplies values for the caller's residual telescope. *)
let LH_RESIDUAL_VALUES = prove
 (`!es k:num->A->bool w v r b d u us S ds f vs ts xs out.
    let t = lh_close ds (lh_call f vs ts) in
    lh_binders es /\ LENGTH xs = LENGTH es /\
    lh_scope 0 (lh_close es t) /\ lh_uscope (LENGTH us) (lh_close es t) /\
    lh_reads S b (lh_close es t) /\ lh_agrees S v w /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    lh_supplied k w r d (lh_inst (lh_actuals us) (lh_close es t)) xs out
    ==> ?y. lh_walk_fields k v b u es (MAP (lh_eval k w r d) xs) y /\
            (!ys p. lh_walk_fields k v b y ds ys p ==> lh_telescope_values k w r d out ys)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`es:lh_entry list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `v:lh_symbol->A list->A`;`r:num->num`;`b:num->num`;`d:num->A`;`u:num->A`;
    `us:lh_level list`;`S:lh_symbol->bool`;`lh_close ds (lh_call f vs ts)`;
    `xs:lh_term list`;`out:lh_term`] LH_SUPPLY_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `y:num->A` THEN
  ASM_REWRITE_TAC[LH_OPEN_MANY] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_WALK_TELESCOPE) THEN
  MAP_EVERY EXISTS_TAC [`v:lh_symbol->A list->A`;`b:num->num`;`y:num->A`;
    `S:lh_symbol->bool`;`LENGTH (es:lh_entry list)`;`p:num->A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_CLOSE_SCOPE; ADD_CLAUSES];
    RULE_ASSUM_TAC(REWRITE_RULE[LH_USCOPE; LH_CLOSE_PARAMS; IN_UNION]) THEN
    REWRITE_TAC[LH_USCOPE; LH_CLOSE_PARAMS; IN_UNION] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[LH_READ_TAIL];
    ASM_MESON_TAC[LH_WALK_COORDINATES]]);;

let LH_SITE_RESIDUAL = prove
 (`!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js r d us xs t.
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH (lh_pars f) /\
    lh_supplied k y r d (lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js))) xs t
    ==> ?u. lh_walk_fields k v b (\i. lh_star k) qs (MAP (lh_eval k y r d) xs) u /\
            (!ys p. lh_walk_fields k v b u ds ys p ==> lh_telescope_values k y r d t ys)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_ACCESS)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_SITE]) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RESIDUAL_VALUES) THEN
  MAP_EVERY EXISTS_TAC [`us:lh_level list`;`lh_vocab (APPEND e (lh_permit b (lh_headers m fs)))`;
    `lh_name f`;`lh_formals m`;`APPEND (lh_vars (LENGTH (lh_pars f)) (LENGTH (ds:lh_entry list))) js`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_CON_TYPE; LH_CON_TAIL; LH_BINDERS; ALL_APPEND;
    LH_CLOSE; ITLIST_APPEND; LH_RESULT_TERM]) THEN
  REWRITE_TAC[LH_BINDERS; LH_CLOSE] THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[]]);;

let LH_SITE_FIBRE = prove
 (`!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js r d us xs ix out u.
    let E = lh_eval k y r d in
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
    LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH (lh_pars f) /\ LENGTH ix = LENGTH (lh_indices f) /\
    lh_walk_fields k v b (\i. lh_star k) qs (MAP E xs) u /\
    lh_supplied k y r d (lh_inst (lh_actuals us) (lh_header f)) (APPEND xs ix) out
    ==> lh_restored_fibre k (lh_leval b h) (lh_name f) (list_of_seq b m)
          (MAP E xs) (MAP E ix) (lh_ctor_meanings k v b u f)
          (E (lh_call (lh_name f) us (APPEND xs ix)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_SITE_HEADER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_ACCESS)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_SITE]) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`y:lh_symbol->A list->A`;
    `e:lh_item list`;`r:num->num`;`b:num->num`;`cap:num`;`ps:lh_entry list`;
    `h:lh_level`;`f:lh_family`;`d:num->A`;`us:lh_level list`;`xs:lh_term list`;
    `ix:lh_term list`;`out:lh_term`] LH_OWNER_ARGUMENTS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(X_CHOOSE_THEN `p:num->A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `lh_ctor_meanings (k:num->A->bool) v b p f = lh_ctor_meanings k v b u f`
    ASSUME_TAC THENL
   [MATCH_MP_TAC LH_MEANINGS_AT THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`fs:lh_family list`;
      `ps:lh_entry list`;`h:lh_level`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(CONJUNCT1 (MATCH_MP LH_WALK_SEQUENCE
      (ASSUME `lh_walk_fields (k:num->A->bool) v b (\i. lh_star k) qs
       (MAP (lh_eval k y r d) xs) u`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN MATCH_MP_TAC LH_READ_SAME THEN
    MAP_EVERY EXISTS_TAC [`k:num->A->bool`;`w:lh_symbol->A list->A`;`b:num->num`;
       `\i:num. lh_star (k:num->A->bool)`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`MAP (lh_eval (k:num->A->bool) y r d) xs`;`p:num->A`;
     `MAP (lh_eval (k:num->A->bool) y r d) ix`] o GEN_REWRITE_RULE I [LH_OWNER_LAWS]) THEN
  REWRITE_TAC[LH_RUN_CALL; MAP_APPEND] THEN
  ONCE_REWRITE_TAC[GSYM (ASSUME `list_of_seq b m = MAP (lh_leval r) us`)] THEN
  ASM_REWRITE_TAC[]);;

let LH_SITE_RECORD_CASES = prove
 (`!k:num->A->bool w v y e m b cap fs ps h f c qs ds js r d us xs ix t out z.
    let E = lh_eval k y r d in
    lh_ctor_site k w v y e m b cap fs ps h f 0 c qs ds js /\
    lh_ctors f = [lh_con c qs ds js] /\
    LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
    LENGTH xs = LENGTH (lh_pars f) /\ LENGTH ix = LENGTH (lh_indices f) /\
    lh_supplied k y r d (lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js))) xs t /\
    lh_supplied k y r d (lh_inst (lh_actuals us) (lh_header f)) (APPEND xs ix) out /\
    z IN lh_el k (E (lh_call (lh_name f) us (APPEND xs ix)))
    ==> ?ys. lh_telescope_values k y r d t ys /\
           ((z = lh_star k /\ lh_leval r (lh_lsub (lh_actuals us) (lh_height f)) = 0) \/
            (?l. lh_valid k l /\ ALL (lh_valid k) ys /\ z = lh_node k l ys))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`b:num->num`;`cap:num`;
    `fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`f:lh_family`;`0`;`c:num`;
    `qs:lh_entry list`;`ds:lh_entry list`;`js:lh_term list`;`r:num->num`;`d:num->A`;
    `us:lh_level list`;`xs:lh_term list`] in
  MP_TAC(ISPECL (args @ [`t:lh_term`]) LH_SITE_RESIDUAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL (args @ [`ix:lh_term list`;`out:lh_term`;`u:num->A`]) LH_SITE_FIBRE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN
  MP_TAC(ISPECL (fst(chop_list 12 args) @ fst(chop_list 4 (snd(chop_list 13 args))) @
    [`MAP (lh_eval (k:num->A->bool) y r d) xs`;`u:num->A`;
     `lh_eval (k:num->A->bool) y r d (lh_call (lh_name f) us (APPEND xs ix))`;
     `MAP (lh_eval (k:num->A->bool) y r d) ix`;`z:A`]) LH_SINGLE_SUBJECT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `ys:A list` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `lh_leval b h = 0` THENL
   [DISJ1_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
      (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_ACCESS)) THEN
    MP_TAC(SPECL [`lh_height f`;`us:lh_level list`;`r:num->num`;`b:num->num`]
      LH_SELECTED_HEIGHT) THEN ASM_REWRITE_TAC[LH_MAKE]; DISJ2_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_SITE]) THEN
  FIRST_ASSUM(MP_TAC o SPEC `0` o MATCH_MP LH_COMMON_LABEL o
    CONJ (ASSUME `oc_sizes (k:num->A->bool)`) o
    C CONJ (ASSUME `~(lh_leval b h = 0)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `l:A` THEN ASM_REWRITE_TAC[]);;
