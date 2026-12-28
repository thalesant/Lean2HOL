let LH_LIST_MODEL = new_definition
 `lh_list_model (k:num->A->bool) i a c l z f <=>
    l IN lh_class k (SUC i) /\
    z IN lh_el k l /\ lh_public_node k z c 0 [] /\
    !x xs. x IN lh_el k a /\ xs IN lh_el k l ==>
      lh_twice k f x xs IN lh_el k l /\ lh_public_node k (lh_twice k f x xs) c 1 [x;xs]`;;

let LH_LIST_MODEL_AT = prove
 (`!k:num->A->bool y e c d g i a.
    let f = lh_list_family c d g in
    lh_ctor_data k y e /\ lh_listed e f /\ MEM (lh_checked d [i]) e /\
    MEM (lh_checked g [i]) e /\ a IN lh_class k (SUC i)
    ==> lh_list_model k i a c (lh_app k (y (lh_global c [i]) []) a)
          (lh_app k (y (lh_global d [i]) []) a) (lh_app k (y (lh_global g [i]) []) a)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`k:num->A->bool`;`y:lh_symbol->A list->A`;`e:lh_item list`;
      `c:num`;`d:num`;`g:num`;`i:num`;`a:A`] in
  MAP_EVERY (fun th -> MP_TAC(ISPECL args (REWRITE_RULE[LET_DEF;LET_END_DEF] th)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC) [LH_LIST_FIBRE;LH_LIST_NIL_AT] THEN
  SUBGOAL_THEN `oc_sizes (k:num->A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`e:lh_item list`;
       `lh_list_family c d g`;`0`;`i:num`] LH_ISSUED_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[LH_LIST_FAMILY;LET_DEF;LET_END_DEF;LH_CTORS;LENGTH;LT;EL;HD;LH_CNAME] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LH_LIST_MODEL;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL (args @ [`x:A`;`xs:A`]) (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_LIST_CONS_AT)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ALL] THEN ASM_MESON_TAC[LH_ELEMENT_VALID]);;

let LH_HISTORY_LIST = prove
 (`!k:num->A->bool y l limit i a.
    let e = lh_record_run [] l in
    let at_level = \op. lh_app k (y (lh_global (lh_id_of e op) [i]) []) a in
    lh_program lh_catalog limit [] l /\ lh_ctor_data k y e /\
    lh_present e [lh_r_list;lh_r_nil;lh_r_cons] /\
    MEM (lh_checked (lh_id_of e lh_r_list) [i]) e /\ a IN lh_class k (SUC i)
    ==> lh_list_model k i a (lh_id_of e lh_r_list)
          (at_level lh_r_list) (at_level lh_r_nil) (at_level lh_r_cons)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> CHOOSE_TAC(MATCH_MP
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_LIST_REGISTRATION) (CONJ p q)))) THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`i:num`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_LIST_GRANTS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_LIST_MODEL_AT) THEN
  EXISTS_TAC `lh_record_run [] l` THEN ASM_REWRITE_TAC[LH_LISTED] THEN ASM_MESON_TAC[MEM]);;

let LH_LIST_EMBED = new_definition
 `lh_list_embed (k:num->A->bool) z f xs = ITLIST (lh_twice k f) xs z`;;

let LH_LIST_EMBED_IN = prove
 (`!xs k:num->A->bool i a c l z f.
    lh_list_model k i a c l z f /\ ALL (\x. x IN lh_el k a) xs
    ==> lh_list_embed k z f xs IN lh_el k l`,
  REWRITE_TAC[LH_LIST_MODEL;LH_LIST_EMBED] THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;ITLIST] THEN ASM_MESON_TAC[]);;

let LH_LIST_DISJOINT = prove
 (`!k:num->A->bool i a c l z f x xs.
    oc_sizes k /\ lh_list_model k i a c l z f /\ x IN lh_el k a /\ xs IN lh_el k l
    ==> ~(lh_twice k f x xs = z)`,
  REWRITE_TAC[LH_LIST_MODEL] THEN MESON_TAC[LH_PUBLIC_NODE_UNIQUE; NOT_CONS_NIL]);;

let LH_LIST_INJECTION = prove
 (`!k:num->A->bool i a c l z f x xs y ys.
    oc_sizes k /\ lh_list_model k i a c l z f /\
    x IN lh_el k a /\ xs IN lh_el k l /\ y IN lh_el k a /\ ys IN lh_el k l
    ==> (lh_twice k f x xs = lh_twice k f y ys <=> x = y /\ xs = ys)`,
  REWRITE_TAC[LH_LIST_MODEL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EQ_TAC THENL [DISCH_TAC; MESON_TAC[]] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_twice (k:num->A->bool) f y ys`;`c:num`;`1`;`[x:A;xs]`;
    `c:num`;`1`;`[y:A;ys]`] LH_PUBLIC_NODE_UNIQUE) THEN
  REWRITE_TAC[CONS_11] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; MESON_TAC[]]);;

let LH_LIST_EMBED_CLAUSES = prove
 (`(!k:num->A->bool z f. lh_list_embed k z f [] = z) /\
   (!k:num->A->bool z f h t. lh_list_embed k z f (CONS h t) =
        lh_twice k f h (lh_list_embed k z f t))`,
  REWRITE_TAC[LH_LIST_EMBED;ITLIST]);;

let LH_LIST_EMBED_INJECTIVE = prove
 (`!xs ys k:num->A->bool i a c l z f.
    oc_sizes k /\ lh_list_model k i a c l z f /\
    ALL (\x. x IN lh_el k a) xs /\ ALL (\x. x IN lh_el k a) ys
    ==> (lh_list_embed k z f xs = lh_list_embed k z f ys <=> xs = ys)`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN STRUCT_CASES_TAC(SPEC `ys:A list` list_CASES) THEN
  REWRITE_TAC[ALL;LH_LIST_EMBED_CLAUSES;NOT_CONS_NIL;CONS_11] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[LH_LIST_DISJOINT;LH_LIST_EMBED_IN];
    ASM_MESON_TAC[LH_LIST_DISJOINT;LH_LIST_EMBED_IN];
    MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`a:A`;`c:num`;`l:A`;`z:A`;`f:A`;
      `h:A`;`lh_list_embed (k:num->A->bool) z f t`;
      `h':A`;`lh_list_embed (k:num->A->bool) z f t'`] LH_LIST_INJECTION) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[LH_LIST_EMBED_IN]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[]]);;
