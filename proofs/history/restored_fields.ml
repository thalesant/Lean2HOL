(* Compare fields with the actual earlier constructor, including the
   result indices. The earlier declaration supplies its binder check. *)
let LH_SPECIALIZED_PARALLEL = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles
     xs d gs us qs f a g b.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let p = (lh_formals m,LENGTH ps) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    MEM (lh_nested gs us qs) ks /\ MEM f gs /\ MEM a (lh_ctors f) /\
    lh_binders (lh_fields a) /\ MEM g wide /\ MEM b (lh_ctors g) /\
    lh_expand_ctor e (MAP lh_name fs) p q (q (lh_nested gs us qs))
                   (lh_special_ctor ps us qs a) b
    ==> let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
        let s = lh_leval r o lh_actuals us and z = lh_eval k u r d o lh_feed lh_var qs in
        lh_parallel k u s z (lh_fields a) u r d (lh_fields b)
          (\v. MAP (lh_eval k u s v) (lh_results a))
          (\v. MAP (lh_eval k u r v) (lh_results b))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] LH_COMPARISON_INPUTS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RENAMING]) THEN
  MATCH_MP_TAC LH_REPLACE_SPECIAL THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`MAP lh_name fs`;`lh_formals m,LENGTH (lh_pars (HD fs))`;
    `q:lh_instance->num->num`;`(q:lh_instance->num->num) (lh_nested gs us qs)`;
    `lh_pars (HD fs)`] THEN
  ASM_SIMP_TAC[LH_SPECIAL_BINDERS] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_FIELD_BINDERS]; MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SPECIAL_HITS) THEN
    MAP_EVERY EXISTS_TAC [`ks:lh_instance list`;`hits:lh_hit list`;`gs:lh_family list`;`f:lh_family`] THEN
    ASM_REWRITE_TAC[]]);;

let LH_ROOT_FIELDS = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles
     xs d f a g b.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let p = (lh_formals m,LENGTH ps) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    MEM f fs /\ MEM a (lh_ctors f) /\ MEM g wide /\ MEM b (lh_ctors g) /\
    lh_expand_ctor e (MAP lh_name fs) p q I a b
    ==> let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
        lh_parallel k u r d (lh_fields a) u r d (lh_fields b)
          (\v. MAP (lh_eval k u r v) (lh_results a))
          (\v. MAP (lh_eval k u r v) (lh_results b))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] LH_COMPARISON_INPUTS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RENAMING]) THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  SUBGOAL_THEN `ALL (lh_hit_value (k:num->A->bool) u r d (lh_formals m,LENGTH (ps:lh_entry list)) q)
      (FST (lh_walk e (MAP lh_name fs) (lh_formals m,LENGTH (ps:lh_entry list)) q 0 [] []
             (lh_close (lh_fields a) (lh_sort_tm lh_zero))))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [GSYM ALL_MEM]) THEN
    MATCH_MP_TAC LH_CTOR_HITS THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`MAP lh_name fs`;`lh_formals m,LENGTH (ps:lh_entry list)`;
      `q:lh_instance->num->num`;`fs:lh_family list`;`ps:lh_entry list`;`ks:lh_instance list`;
      `f:lh_family`;`a:lh_ctor`] THEN ASM_REWRITE_TAC[MEM_APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_binders (lh_fields a) /\ lh_binders (lh_fields b)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_FIELD_BINDERS]; ALL_TAC] THEN
  MP_TAC(ISPEC `a:lh_ctor` (cases "lh_ctor")) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_FIELDS]) THEN REWRITE_TAC[LH_FIELDS; LH_RESULTS] THEN
  MATCH_MP_TAC LH_EXPANDED_DOMAINS THEN ASM_MESON_TAC[]);;
