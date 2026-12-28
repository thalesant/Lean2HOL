let lh_two_rules =
 [LH_TWO_VIEWS; LH_TWO_FAMILY; LH_TWO_FIELDS; LH_SPEC; LH_SHAPES;
  LH_PARS; LH_INDICES; LH_HEIGHT; LH_CTORS; LH_FIELDS; LH_RESULTS;
  LH_NAME; LH_CNAME; LH_HEADERS; LH_HEADER; LH_PERMIT; LH_GRANTS; LH_GRANT;
  LH_FORMALS; LH_VARS; LH_CLOSE; LH_BIND; LH_APPS; LH_CALL; LH_ABSENT;
  LH_CONCAT_MAP; LH_HAS; list_of_seq; ITLIST; ALL; ALL2; LET_DEF; LET_END_DEF;
  I_THM; FST; SND] @ lh_example_steps;;

let LH_TWO_PREFIX = prove
 (`!r. let e = lh_permit r (lh_headers 0 [lh_two_family]) in
    lh_prefix e 0 r 3 (lh_derives e 0 r 3) lh_two_fields 0 []
      [lh_var 1;lh_var 0] (lh_sort_tm (lh_succ lh_zero))`,
  GEN_TAC THEN REWRITE_TAC[LH_PREFIX; LET_DEF; LET_END_DEF] THEN
  EXISTS_TAC `lh_header lh_two_family` THEN
  CONJ_TAC THENL
   [REWRITE_TAC lh_two_rules THEN
    W(fun (_,w) -> lh_example_decl(rand w));
    REWRITE_TAC ([LH_SPINE; LH_PI_PREM] @ lh_two_rules) THEN
    MAP_EVERY EXISTS_TAC [`lh_sort_tm lh_zero`;
      `lh_pi_tm (lh_sort_tm lh_zero) (lh_sort_tm (lh_succ lh_zero))`] THEN
    REWRITE_TAC lh_two_rules THEN REPEAT CONJ_TAC THEN
    TRY (MAP_EVERY EXISTS_TAC [`lh_sort_tm lh_zero`;`lh_sort_tm (lh_succ lh_zero)`] THEN
         REWRITE_TAC lh_two_rules) THEN lh_example_goals]);;

let LH_TWO_FAMILIES = prove
 (`!r. lh_check_families [] 0 r 3 [lh_two_family] [] (lh_succ lh_zero)`,
  GEN_TAC THEN
  REWRITE_TAC ([LH_CHECK_FAMILIES; LH_FRESH; LH_NAMES; LH_BINDERS;
    LH_HEADER_OK; LH_CTOR_OK; LH_CON_TAIL; LH_ALIGN; LH_FIELD_SIZE;
    LH_ENTRY_INJ; UNWIND_THM2; UNWIND_THM1; EXISTS_REFL; PAIRWISE; MEM; NOT_CONS_NIL;
    REWRITE_RULE lh_two_rules LH_TWO_PREFIX] @ lh_two_rules) THEN
  lh_example_side THEN REPEAT CONJ_TAC THEN
  REPEAT (FIRST [EXISTS_TAC `lh_sort_tm lh_zero`; EXISTS_TAC `lh_succ lh_zero`] THEN
    REWRITE_TAC[LH_TERM_INJ] THEN lh_example_side THEN REPEAT CONJ_TAC) THEN
  lh_example_goals);;

let LH_TWO_EXPANSION = prove
 (`!r. lh_expansion [] 0 r 3 [lh_two_family] [] (lh_succ lh_zero)
                       [] [] [lh_two_family] lh_two_views`,
  GEN_TAC THEN REWRITE_TAC[LH_EXPANSION] THEN
  MAP_EVERY EXISTS_TAC [`\k:lh_instance. (I:num->num)`; `lh_two_views`;
    `[]:(lh_view list)list`; `[lh_two_family]`; `[]:(lh_family list)list`] THEN
  REWRITE_TAC ([LH_DISCOVERY; LH_FIRSTS; LH_SCAN; LH_WALK; LH_PAIR_WALK;
    LH_ORIGINAL_VIEW; LH_EXPAND_FAM; LH_EXPAND_CTOR; LT] @ lh_two_rules) THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `[[lh_plain;lh_plain]]` THEN REFL_TAC;
    EXISTS_TAC `[lh_con 1 [] lh_two_fields [lh_var 1;lh_var 0]]` THEN
    REWRITE_TAC ([LH_EXPAND_CTOR] @ lh_two_rules) THEN
    EXISTS_TAC `lh_two_fields` THEN
    REWRITE_TAC ([LH_WALK; LH_PAIR_WALK] @ lh_two_rules)]);;

let LH_TWO_POSITIVE = prove
 (`!r. lh_positive [] (lh_permit r (lh_headers 0 [lh_two_family]))
    0 r 3 [lh_two_family] [] (lh_succ lh_zero) lh_two_views`,
  GEN_TAC THEN REWRITE_TAC ([LH_POSITIVE; LT; LT_0] @ lh_two_rules) THEN
  GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC lh_two_rules THEN
  let plain rest =
    GEN_REWRITE_TAC I [LH_POS_FIELDS] THEN
    MAP_EVERY EXISTS_TAC [`lh_sort_tm lh_zero`;`lh_plain`;rest;`[]:lh_entry list`] THEN
    REWRITE_TAC[LH_EXPOSE] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`lh_succ lh_zero`;`lh_sort_tm lh_zero`] THEN
      REWRITE_TAC ([LH_PATH_ZERO] @ lh_two_rules) THEN
      lh_example_side THEN lh_example_goals;
      EXISTS_TAC `lh_sort_tm lh_zero` THEN CONJ_TAC THENL
       [REWRITE_TAC[LH_COMPACT_DOMAIN] THEN EXISTS_TAC `lh_succ lh_zero` THEN
        REWRITE_TAC lh_two_rules THEN lh_example_side THEN lh_example_goals;
        REWRITE_TAC lh_two_rules]] in
  plain `[lh_plain]` THEN plain `[]:lh_shape list` THEN
  REWRITE_TAC[LH_POS_FIELDS] THEN
  EXISTS_TAC `lh_call 0 [] [lh_var 1;lh_var 0]` THEN
  REWRITE_TAC ([LH_ENDPOINT; REWRITE_RULE lh_two_rules LH_TWO_PREFIX;
    LH_RUP_ID; LH_OPEN_MANY] @ lh_two_rules) THEN
  lh_example_side THEN
  GEN_REWRITE_TAC I [LH_COMPACT_ARGS] THEN
  MAP_EVERY EXISTS_TAC [`lh_sort_tm lh_zero`;`lh_var 1`;`lh_var 1`;`[lh_var 0]`] THEN
  REWRITE_TAC ([LH_OPEN_MANY] @ lh_two_rules) THEN
  REPEAT CONJ_TAC THEN TRY (GEN_REWRITE_TAC I [LH_COMPACT_ARGS] THEN
    MAP_EVERY EXISTS_TAC [`lh_sort_tm lh_zero`;`lh_var 0`;`lh_var 0`;`[]:lh_term list`] THEN
    REWRITE_TAC ([LH_OPEN_MANY; LH_COMPACT_ARGS] @ lh_two_rules)) THEN
  lh_example_goals);;
