(* Select the installation from the archived grant. *)
let LH_TWO_RECORD = new_definition
 `lh_two_record r = (lh_two_tx,lh_two_out,[lh_grants r lh_two_out])`;;

let LH_TWO_CHECK = prove
 (`!r. lh_step_check lh_catalog 3 [] (lh_two_record r) /\
        lh_record_out [] (lh_two_record r) = lh_permit r lh_two_out`,
  REWRITE_TAC[LH_STEP_CHECK; LH_TWO_RECORD; SND; FST; NOT_CONS_NIL; ALL;
    LH_PAYLOAD; LH_RECORD_OUT; APPEND; LH_CONCAT_MAP; ITLIST; I_THM;
    APPEND_NIL; LH_PERMIT] THEN
  GEN_TAC THEN EXISTS_TAC `r:num->num` THEN
  REWRITE_TAC[LH_TRANSACTION; LH_TWO_TX; LH_TWO_INSTALL]);;

let LH_TWO_GRANTS = prove
 (`!r. MEM (lh_checked 0 []) (lh_contribution (lh_two_record r)) /\
        MEM (lh_checked 1 []) (lh_contribution (lh_two_record r)) /\
        MEM (lh_checked 2 []) (lh_contribution (lh_two_record r))`,
  REWRITE_TAC ([LH_TWO_RECORD; LH_CONTRIBUTION; FST; SND; LH_TWO_OUT;
    LH_PUBLISH; LH_STORED_SIGS; MEM; I_THM] @ lh_two_generated));;

let LH_TWO_SELECTED = prove
 (`!r. let a = lh_two_record r in
       lh_install [] 0 (lh_select_levels [] a []) (lh_select_cap [] a)
         [lh_two_family] [] [] [lh_two_family] lh_two_views [lh_two_pack] lh_two_out`,
  GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MP_TAC(SPECL [`3`;`[]:lh_item list`;`lh_two_record r`;`0`;`[]:num list`]
    LH_HISTORY_SELECTION) THEN
  REWRITE_TAC[LH_PREPARED; LH_INDEXED; LH_REGISTER; LH_LISTED; LH_BOUND_NAMES;
    LH_ENV_SUPPORT; LH_EXPORT; MEM; LH_TWO_CHECK; LH_TWO_GRANTS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`[]:lh_item list`;`lh_two_record r`;
    `lh_select_levels [] (lh_two_record r) []`;`0`;`[lh_two_family]`;
    `[]:lh_instance list`;`[]:lh_hit list`;`[lh_two_family]`;
    `lh_two_views`;`[lh_two_pack]`] LH_BACKED_INSTALL) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LH_TWO_RECORD; FST; SND; LH_TWO_TX; APPEND]);;

let LH_TWO_ROOTS = new_definition
 `lh_two_roots (k:num->A->bool) r cap =
    lh_root_table k (lh_initial k) [] 0 r cap [lh_two_family] [lh_two_family]
                  [] (lh_succ lh_zero) lh_two_views`;;

let lh_two_header_rules =
  map (REWRITE_CONV lh_two_rules)
   [`lh_height lh_two_family`;`lh_pars lh_two_family`;
    `lh_indices lh_two_family`;`lh_name lh_two_family`];;

let LH_TWO_RESTORE = prove
 (`!k:num->A->bool r cap a b.
    let v = lh_two_roots k r cap in
    oc_sizes k /\
    lh_install [] 0 r cap [lh_two_family] [] [] [lh_two_family]
                  lh_two_views [lh_two_pack] lh_two_out /\
    a IN lh_class k 0 /\ b IN lh_class k 0
    ==> ?t. lh_local_laws k (SUC 0) (lh_family k 0 [] 0 (SUC 0)) [] [a;b]
       (lh_ctor_meanings k v r (\i. lh_star k) lh_two_family)
       (lh_run_args k (v (lh_global 0 []) []) [a;b]) t`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP LH_RENAMING_EXISTS (SPEC `r:num->num` LH_TWO_EXPANSION)) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`\z:lh_symbol. lh_star (k:num->A->bool)`;
    `\e:lh_item list w:lh_symbol->A list->A a:lh_tx#lh_item list#(lh_item list)list. w`;
    `3`;`[]:(lh_tx#lh_item list#(lh_item list)list)list`;`0`;`r:num->num`;`cap:num`;
    `[lh_two_family]`;`[]:lh_instance list`;`[]:lh_hit list`;`[lh_two_family]`;
    `lh_two_views`;`[lh_two_pack]`;`lh_two_out`;`q:lh_instance->num->num`;
    `roots:lh_family list`;`bundles:(lh_family list)list`;`[]:A list`;
    `\i:num. lh_star (k:num->A->bool)`] LH_POSITIVE_RESTORED) THEN
  ASM_REWRITE_TAC ([LET_DEF; LET_END_DEF; LH_PREFIX_READY; LH_PROGRAM;
    LH_REMAINING; LH_AX; LH_RECORD_RUN; LH_PREFIX_TABLE; LH_BUILD; LH_WALK_FIELDS;
    APPEND; HD; LH_LEVAL; LT_0; GSYM LH_TWO_ROOTS] @ lh_two_header_rules) THEN
  DISCH_THEN(MP_TAC o SPECL [`lh_two_family`;`[a;b]:A list`;
    `lh_two_roots (k:num->A->bool) r cap`] o CONJUNCT2) THEN
  ASM_SIMP_TAC ([LH_AGREES_REFL; MEM; list_of_seq; LH_INDEX_SPINE;
    LH_ENTRY_INJ; CONS_11; LH_EVAL; LH_LEVAL; LH_EL_POINTS; UNWIND_THM2;
    UNWIND_THM1; APPEND] @ lh_two_header_rules) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`lh_sort_tm lh_zero`;`a:A`;`[b]:A list`] THEN
  ASM_SIMP_TAC[LH_EVAL; LH_LEVAL; LH_EL_POINTS] THEN
  MAP_EVERY EXISTS_TAC [`lh_sort_tm lh_zero`;`b:A`;`[]:A list`] THEN
  ASM_SIMP_TAC[LH_EVAL; LH_LEVAL; LH_EL_POINTS]);;

let LH_TWO_CASE = prove
 (`!k:num->A->bool v r d a b j ys.
    let cs = lh_ctor_meanings k v r d lh_two_family in
    oc_sizes k /\ a IN lh_class k 0 /\ b IN lh_class k 0
    ==> (j < LENGTH cs /\ SND (EL j cs) [a;b] ys <=> j = 0 /\ ys = [a;b])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_CTOR_MEANINGS; LH_TWO_FAMILY;
    LH_CTORS; MAP; LENGTH; LT_SUC_LE; LE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[EL; HD; LH_CTOR_MEANING;
    SND; LH_FIELDS; LH_RESULTS; MAP; LH_TWO_FIELDS; LH_WALK_FIELDS;
    LH_ENTRY_INJ; CONS_11; ARITH_RULE `1 = SUC 0`] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
  ASM_SIMP_TAC[LH_EVAL; LH_LEVAL; LH_EL_POINTS; LH_PUSH] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN UNDISCH_TAC `u (SUC 0) = (a:A)` THEN
    UNDISCH_TAC `u 0 = (b:A)` THEN ASM_REWRITE_TAC[LH_PUSH; CONS_11] THEN
    MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `lh_push (b:A) (lh_push a d)` THEN
    ASM_REWRITE_TAC[LH_PUSH] THEN
    MAP_EVERY EXISTS_TAC [`a:A`;`[b]:A list`] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[]]);;

let LH_TWO_FIBRES = new_definition
 `lh_two_fibres (k:num->A->bool) D <=>
    !a b. a IN lh_class k 0 /\ b IN lh_class k 0 ==>
    let c = lh_run_args k D [a;b] in
    let z = lh_make k (SUC 0) c 0 [a;b] in
    c IN lh_class k (SUC 0) /\ lh_el k c = {z} /\
    lh_public_node k z 0 0 [a;b] /\
    lh_select_field k 0 z = a /\ lh_select_field k 1 z = b`;;

let LH_TWO_FIBRES_AT = prove
 (`!k:num->A->bool r cap.
    oc_sizes k /\
    lh_install [] 0 r cap [lh_two_family] [] [] [lh_two_family]
                  lh_two_views [lh_two_pack] lh_two_out
    ==> lh_two_fibres k (lh_two_roots k r cap (lh_global 0 []) [])`,
  REWRITE_TAC[LH_TWO_FIBRES; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->A->bool`;`r:num->num`;`cap:num`;`a:A`;`b:A`]
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_RESTORE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num->A`
   (MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
                     (REWRITE_RULE[CONJ_ASSOC] LH_LOCAL_MAKE)))) THEN
  ASM_REWRITE_TAC[LT_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (lh_valid (k:num->A->bool)) [a;b]` ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN ASM_MESON_TAC[LH_TYPE_VALID]; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 = SUC 0`; EL; HD; TL] THEN
  REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `x:A` THEN
  ASM_SIMP_TAC[CONJ_ASSOC; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_CASE] THEN
  MESON_TAC[]);;

let LH_TWO_ROOT = new_definition
 `lh_two_root (k:num->A->bool) r =
    let a = lh_two_record r in
    lh_two_roots k (lh_select_levels [] a []) (lh_select_cap [] a)
      (lh_global 0 []) []`;;

let LH_TWO_ROOT_FIBRES = prove
 (`!k:num->A->bool r. oc_sizes k ==> lh_two_fibres k (lh_two_root k r)`,
  REWRITE_TAC[LH_TWO_ROOT; LET_DEF; LET_END_DEF] THEN
  SIMP_TAC[LH_TWO_FIBRES_AT; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_SELECTED]);;

let LH_TWO_ADVANCE_ROOT = prove
 (`!k:num->A->bool raw next r.
    lh_advance k raw (lh_with_roots k next) [] (lh_initial k) (lh_two_record r)
      (lh_global 0 []) [] = lh_two_root k r`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
      lh_symbol->A list->A`;`[]:lh_item list`;`lh_initial (k:num->A->bool)`;
    `lh_two_record r`;`0`;`[lh_two_family]`;`[]:lh_instance list`;`[]:lh_hit list`;
    `[lh_two_family]`;`lh_two_views`;`[lh_two_pack]`;`lh_two_family`;`[]:num list`]
     LH_ADVANCE_ROOT) THEN
  REWRITE_TAC ([MEM; HD; LH_TWO_GRANTS; LH_TWO_ROOT; LET_DEF; LET_END_DEF;
    LH_TWO_ROOTS] @ lh_two_header_rules) THEN
  REWRITE_TAC[LH_TWO_RECORD; FST; LH_TWO_TX] THEN SIMP_TAC[]);;
