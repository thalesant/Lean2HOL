let LH_FIELD_BINDERS = prove
 (`!e m r cap fs ps h a c.
    lh_check_families e m r cap fs ps h /\ MEM a fs /\ MEM c (lh_ctors a)
    ==> lh_binders (lh_fields c)`,
  SUBGOAL_THEN `!ds p r cap h g. lh_field_size p r cap h g ds ==> lh_binders ds`
  ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[LH_FIELD_SIZE; LH_BINDERS; ALL] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_BINDERS]) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LH_CHECK_FAMILIES; GSYM ALL_MEM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c e m r cap fs ps h a.
       lh_ctor_ok e m r cap fs ps h a c ==> lh_binders (lh_fields c)` MP_TAC THENL
   [MATCH_MP_TAC LH_CTOR_INDUCT THEN REWRITE_TAC[LH_CTOR_OK; LH_FIELDS; LET_DEF; LET_END_DEF] THEN
    ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;

let LH_SPECIAL_BINDERS = prove
 (`!a ps us qs. lh_binders (lh_fields a) ==>
    lh_binders (lh_fields (lh_special_ctor ps us qs a))`,
  SUBGOAL_THEN `!es l s. lh_binders es ==> lh_binders (lh_tsub s (lh_tinst l es))`
  ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[LH_TINST; LH_TMAP; MAP; LH_TSUB; LH_BINDERS; ALL] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LH_EMAP] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_TINST; LH_TMAP; LH_BINDERS]) THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[LH_SPECIAL_CTOR; LET_DEF; LET_END_DEF; LH_FIELDS; LH_TOPEN]]);;

let LH_SPECIAL_HITS = prove
 (`!k:num->A->bool u e m r fs ps ks hits q d gs us qs f a.
    let p = (lh_formals m,LENGTH ps) in
    lh_discovery e (MAP lh_name fs) p q fs ps ks hits /\
    ALL (lh_hit_value k u r d p q) hits /\
    MEM (lh_nested gs us qs) ks /\ MEM f gs /\ MEM a (lh_ctors f)
    ==> ALL (lh_hit_value k u r d p q)
          (FST (lh_walk e (MAP lh_name fs) p q 0 [] []
             (lh_close (lh_fields (lh_special_ctor ps us qs a)) (lh_sort_tm lh_zero))))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM ALL_MEM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC LH_CTOR_HITS THEN MAP_EVERY EXISTS_TAC [`e:lh_item list`;`MAP lh_name fs`;
    `lh_formals m,LENGTH (ps:lh_entry list)`;`q:lh_instance->num->num`;`fs:lh_family list`;
    `ps:lh_entry list`;`ks:lh_instance list`;`lh_special ps us qs f`;`lh_special_ctor ps us qs a`] THEN
  ASM_REWRITE_TAC[MEM_APPEND; LH_MEM_FLAT] THEN REPEAT CONJ_TAC THENL
   [DISJ2_TAC THEN EXISTS_TAC `lh_nested gs us qs` THEN
    ASM_REWRITE_TAC[LH_BUNDLE; MEM_MAP] THEN ASM_MESON_TAC[];
    REWRITE_TAC[LH_SPECIAL; LH_CTORS; MEM_MAP] THEN ASM_MESON_TAC[]]);;
