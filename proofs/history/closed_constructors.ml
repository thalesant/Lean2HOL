(* Empty universe tuples must be issued by the original record. *)
let LH_ZERO_ISSUE = prove
 (`!cap e a c t.
    lh_step_check lh_catalog cap e a /\ MEM (lh_sig c 0 t) (lh_contribution a)
    ==> MEM (lh_checked c []) (lh_contribution a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (lh_sig c 0 t) (FST(SND (a:lh_tx#lh_item list#(lh_item list)list)))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC LH_RECORD_ITEMS THEN MAP_EVERY EXISTS_TAC [`cap:num`;`e:lh_item list`] THEN
    ASM_REWRITE_TAC[distinctness "lh_item"]; ALL_TAC] THEN
  SUBGOAL_THEN `?gs. MEM gs (SND(SND (a:lh_tx#lh_item list#(lh_item list)list)))` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_STEP_CHECK]) THEN
    SPEC_TAC(`SND(SND (a:lh_tx#lh_item list#(lh_item list)list))`,`gs:(lh_item list)list`) THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THEN MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> STRIP_ASSUME_TAC(MATCH_MP LH_ROW_BACKING (CONJ p q)))) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> ACCEPT_TAC
    (REWRITE_RULE[list_of_seq] (MATCH_MP LH_BACKS_ISSUE (CONJ p q))))));;

let LH_ZERO_BLOCK_KEYS = prove
 (`!l cap fs nr f c.
    let e = lh_record_run [] l in
    lh_program lh_catalog cap [] l /\ MEM (lh_block 0 fs nr) e /\ MEM f fs /\ MEM c (lh_ctors f)
    ==> MEM (lh_sig (lh_name f) 0 (lh_header f)) e /\ MEM (lh_checked (lh_name f) []) e /\
        MEM (lh_checked (lh_cname c) []) e`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[MEM] o MATCH_MP LH_LOCATE_BLOCK) THEN
  DISCH_THEN(CHOOSE_THEN(CHOOSE_THEN(CHOOSE_THEN
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q ->
    STRIP_ASSUME_TAC(MATCH_MP LH_RECORD_BLOCK (CONJ p q)))) THEN
  let args = [`cap:num`;`lh_record_run [] xs`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `0`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `vs:lh_view list`;`packs:lh_pack list`;`f:lh_family`] in
  MP_TAC(SPECL args LH_ISSUED_HEADER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[] o SPECL [`0`;`lh_header f`] o CONJUNCT2) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> ASSUME_TAC(MATCH_MP LH_ZERO_ISSUE (CONJ p q)))) THEN
  MP_TAC(SPECL (args @ [`c:lh_ctor`;`[]:num list`;
    `lh_record_run [] (APPEND xs (CONS (a:lh_tx#lh_item list#(lh_item list)list) ys))`])
    LH_RECORD_CTOR_GRANT) THEN ASM_REWRITE_TAC[LENGTH] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `lh_name f` o GEN_REWRITE_RULE I [LH_SAME_KEYS]) THEN
  ASM_REWRITE_TAC[LH_OUT_CONTRIBUTION; LH_NAMED; MEM_APPEND] THEN ASM_MESON_TAC[]);;

let LH_SITE_HEADER_VALUE = prove
 (`!k:num->A->bool w v y e m b cap fs ps h f j c qs ds js.
    lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js
    ==> v (lh_global (lh_name f) (list_of_seq b m)) = y (lh_global (lh_name f) (list_of_seq b m)) /\
        lh_leval b h = lh_leval b (lh_height f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o last o CONJUNCTS o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SITE_ACCESS)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF;LET_END_DEF] LH_CTOR_SITE]) THEN
  ASM_REWRITE_TAC[] THEN FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [LH_AGREES] o
    check (fun th -> rand(concl th) = `y:lh_symbol->A list->A`)) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MEM_EXISTS_EL]) THEN
  DISCH_THEN(CHOOSE_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN ASM_SIMP_TAC[LH_ROOT_KEY]);;

let LH_BASE_CTOR_VALUE = prove
 (`!k:num->A->bool y l limit a cs nr j c ds.
    let e = lh_record_run [] l and f = lh_fam a [] [] (lh_succ lh_zero) cs in
    let value = y (lh_global a []) [] and op = y (lh_global c []) [] in
    lh_program lh_catalog limit [] l /\ MEM (lh_block 0 [f] nr) e /\
    lh_ctor_data k y e /\ j < LENGTH cs /\ EL j cs = lh_con c [] ds []
    ==> (ds = [] ==> op = lh_make k 1 value j []) /\
        (ds = [lh_assume (lh_const_tm a [])] ==>
          !x. x IN lh_el k value ==> lh_app k op x = lh_make k 1 value j [x])`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let fam = `lh_fam a [] [] (lh_succ lh_zero) cs` in
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;
    mk_list([fam],type_of fam);`nr:num list`;fam;`EL j (cs:lh_ctor list)`]
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ZERO_BLOCK_KEYS)) THEN
  ASM_SIMP_TAC[MEM; LH_CTORS; MEM_EL] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[MEM_EL]; REWRITE_TAC[LH_CNAME] THEN STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC fam o GEN_REWRITE_RULE I [LH_CTOR_DATA]) THEN
  ANTS_TAC THENL [REWRITE_TAC[LH_LISTED] THEN ASM_MESON_TAC[MEM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[LH_KEEPS_CTOR; LH_CTORS; LH_CNAME; LH_NAME] THEN
  DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
  ASM_REWRITE_TAC[injectivity "lh_ctor"] THEN STRIP_TAC THEN
  MAP_EVERY (fun tm -> SUBST_ALL_TAC(SYM(ASSUME tm)))
    [`c:num = c'`;`[]:lh_entry list = qs`;`ds:lh_entry list = ds'`;`[]:lh_term list = js`] THEN
  SUBGOAL_THEN `m = 0` SUBST_ALL_TAC THENL [ASM_MESON_TAC[LH_NAME]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_NAME; list_of_seq; LH_HEIGHT; LH_LEVAL;
    GSYM (num_CONV `1`)] o MATCH_MP LH_SITE_HEADER_VALUE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_SITE]) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`0`;`b:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;
    fam;`j:num`;`c:num`;`[]:lh_entry list`;`ds:lh_entry list`;`[]:lh_term list`]
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CONSTRUCTOR_TERMINAL)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY(ASM_REWRITE_TAC[LH_CTORS] THEN NO_TAC) THEN ASM_MESON_TAC[LH_LIVE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`[]:A list`;`\i:num. lh_star (k:num->A->bool)`] o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[LH_WALK_FIELDS; APPEND; LH_RESULT_TERM; LH_PARS; LH_NAME; LH_CALL; LH_FORMALS;
    list_of_seq; LH_VARS; LENGTH; REVERSE; LH_APPS; LH_EVAL; MAP] THEN
  DISCH_TAC THEN CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`[]:A list`;`\i:num. lh_star (k:num->A->bool)`]) THEN
    ASM_REWRITE_TAC[LH_RUN_ARGS; LH_WALK_FIELDS] THEN MESON_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`[x:A]`;`lh_push x (\i:num. lh_star (k:num->A->bool))`]) THEN
    ASM_REWRITE_TAC[LH_RUN_ARGS; LH_WALK_FIELDS; LH_ENTRY_INJ; CONS_11; UNWIND_THM1; UNWIND_THM2;
      LH_EVAL; MAP] THEN ANTS_TAC THENL
     [MAP_EVERY EXISTS_TAC [`lh_const_tm a []`;`x:A`;`[]:A list`] THEN
      ASM_REWRITE_TAC[LH_EVAL; MAP]; MESON_TAC[]]]);;

let LH_COUNTING_FUNCTION = prove
 (`!d:A->bool z f g.
    lh_counting d z f /\ (!x. x IN d ==> g x = f x) ==> lh_counting d z g`,
  REWRITE_TAC[LH_COUNTING] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[]; ASM_MESON_TAC[];
    GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

let LH_BASE_PAIR_VALUES = prove
 (`!k:num->A->bool raw next cap l a z s ds nr.
    let handler = lh_block_handler k next in
    let w = lh_prefix_table k raw handler l in
    let cs = [lh_con z [] [] []; lh_con s [] ds []] in
    let value = w (lh_global a []) [] and zero = w (lh_global z []) []
    and succ = w (lh_global s []) [] in
    lh_realized_prefix k raw handler cap l /\
    MEM (lh_block 0 [lh_fam a [] [] (lh_succ lh_zero) cs] nr) (lh_record_run [] l)
    ==> (ds = [lh_assume (lh_const_tm a [])] ==>
           value IN lh_class k 1 /\ lh_counting (lh_el k value) zero (lh_app k succ)) /\
        (ds = [] ==>
           value IN lh_class k 1 /\ lh_coords (lh_el k value) (\p. if p then succ else zero))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_REALIZED_HERE)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_REALIZED_PREFIX]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q ->
    STRIP_ASSUME_TAC(MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_BASE_CASES)
      (CONJ (REWRITE_RULE[LH_BLOCK_HANDLER] p) q)))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM LH_BLOCK_HANDLER]) THEN
  let args = [`k:num->A->bool`;`lh_prefix_table (k:num->A->bool) raw (lh_block_handler k next) l`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`cap:num`;`a:num`;
    `[lh_con z [] [] [];lh_con s [] ds []]`;`nr:num list`] in
  MAP_EVERY (fun tail -> MP_TAC(ISPECL (args @ tail)
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_BASE_CTOR_VALUE)))
    [[`0`;`z:num`;`[]:lh_entry list`];[`1`;`s:num`;`ds:lh_entry list`]] THEN
  ASM_REWRITE_TAC[LENGTH; num_CONV `1`; EL; HD; TL; NOT_CONS_NIL; MESON[NOT_CONS_NIL] `~([] = CONS h t)`;
    ARITH_RULE `0 < SUC (SUC 0)`; ARITH_RULE `SUC 0 < SUC (SUC 0)`] THEN
  REWRITE_TAC[GSYM (num_CONV `1`)] THEN STRIP_TAC THEN DISCH_TAC THEN
  CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
   [FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q ->
      STRIP_ASSUME_TAC(MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_MAKE_COUNTING)
        (CONJ p q)))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_COUNTING_FUNCTION THEN
    FIRST_ASSUM(fun th -> if is_const(fst(strip_comb(concl th))) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "lh_counting" then EXISTS_TAC(rand(concl th))
      else failwith "counting") THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q ->
      MP_TAC(MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_MAKE_BOOLEANS)
        (CONJ p q)))) THEN ASM_SIMP_TAC[]]);;
