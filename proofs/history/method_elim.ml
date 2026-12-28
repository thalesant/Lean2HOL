let LH_PATH_APPEND = prove
 (`!es k:num->A->bool y rho d is ts js.
    lh_class_path k y rho d es is /\
    (!xs u. lh_walk_fields k y rho d es xs u ==> lh_class_path k y rho u ts js)
    ==> lh_class_path k y rho d (APPEND es ts) (APPEND is js)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_CLASS_PATH; APPEND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[APPEND] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `[]:A list` THEN REWRITE_TAC[LH_WALK_FIELDS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_ENTRY_INJ; APPEND; CONS_11] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`CONS (x:A) xs`;`u:num->A`]) THEN
  ASM_REWRITE_TAC[LH_WALK_FIELDS; CONS_11; LH_ENTRY_INJ] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN ASM_REWRITE_TAC[]);;

let LH_NUMBERED_PATH = prove
 (`!n k:num->A->bool y rho d ts j.
    (!l xs. l < n /\ LENGTH xs = l ==>
       lh_eval k y rho (lh_row_values d xs) (ts l) IN lh_class k (j l))
    ==> lh_class_path k y rho d (list_of_seq (\l. lh_assume (ts l)) n)
                                (list_of_seq j n)`,
  INDUCT_TAC THENL [REWRITE_TAC[list_of_seq; LH_CLASS_PATH]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[list_of_seq] THEN
  MATCH_MP_TAC LH_PATH_APPEND THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[ARITH_RULE `l < n ==> l < SUC n`];
    REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP LH_WALK_STACK) THEN
    ASM_REWRITE_TAC[LH_CLASS_PATH_CONS; LH_CLASS_PATH] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LENGTH_LIST_OF_SEQ; LT]]);;

let LH_PATH_PAIR = prove
 (`!k:num->A->bool y rho d es is ts js z j.
    oc_sizes k /\ lh_class_path k y rho d es is /\
    (!xs u. lh_walk_fields k y rho d es xs u ==>
       lh_class_path k y rho u ts js /\
       (!ys p. lh_walk_fields k y rho u ts ys p ==> lh_eval k y rho p z IN lh_class k j))
    ==> !xs u ys p v. lh_walk_fields k y rho d es xs u /\
        lh_walk_fields k y rho u ts ys p /\
        v IN lh_el k (lh_eval k y rho d (lh_close es (lh_close ts z)))
        ==> lh_run_args k (lh_run_args k v xs) ys IN lh_el k (lh_eval k y rho p z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!xs u. lh_walk_fields k y rho d es xs u ==>
      lh_eval (k:num->A->bool) y rho u (lh_close ts z) IN lh_class k (ITLIST lh_imax js j) /\
      (!ys p v. lh_walk_fields k y rho u ts ys p /\
         v IN lh_el k (lh_eval k y rho u (lh_close ts z))
         ==> lh_run_args k v ys IN lh_el k (lh_eval k y rho p z))`
    (LABEL_TAC "tail") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_PATH_ELIM THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`es:lh_entry list`;`k:num->A->bool`;`y:lh_symbol->A list->A`;`rho:num->num`;
    `d:num->A`;`is:num list`;`lh_close ts z`;`ITLIST lh_imax js j`] LH_PATH_ELIM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(LABEL_TAC "head" o CONJUNCT2)] THEN
  REMOVE_THEN "tail" (MP_TAC o SPECL [`xs:A list`;`u:num->A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "head" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The method sees just the motives and the preceding methods.
   Neither the field nor the hypothesis vector must be unique. *)
let LH_METHOD_ELIM = prove
 (`!k:num->A->bool y rho d vs z ls is level j.
    let w = LENGTH ls and es = lh_fields (lh_row_ctor vs z) and ss = lh_row_shapes vs z in
    let cs = lh_children ss in
    let t = \l. lh_ih w (LENGTH ss + l) (EL l cs) (EL (EL l cs) ss) in
    let ts = list_of_seq (\l. lh_assume (t l)) (LENGTH cs) in
    let a = lh_method_result vs z w (LENGTH cs) in
    oc_sizes k /\ LENGTH vs + z = w /\ lh_class_path k y rho d es is /\
    (!ys. lh_walk_fields k y rho d es ys (lh_row_values d ys) ==>
       let q = lh_row_values d (APPEND ls ys) in
       (!l ih. l < LENGTH cs /\ LENGTH ih = l ==>
          lh_eval k y rho (lh_row_values q ih) (t l) IN lh_class k (level l)) /\
       (!ih. LENGTH ih = LENGTH cs ==>
          lh_eval k y rho (lh_row_values q ih) a IN lh_class k j))
    ==> !ys ih v.
        let q = lh_row_values d (APPEND ls ys) in
        lh_walk_fields k y rho d es ys (lh_row_values d ys) /\
        lh_walk_fields k y rho q ts ih (lh_row_values q ih) /\
        v IN lh_el k (lh_eval k y rho (lh_row_values d ls) (lh_method vs z))
        ==> lh_run_args k (lh_run_args k v ys) ih IN
            lh_el k (lh_eval k y rho (lh_row_values q ih) a)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let fields = `lh_tren (\i. LENGTH (ls:A list) + i) (lh_fields (lh_row_ctor vs z))` in
  let ts = `list_of_seq (\l. lh_assume
      (lh_ih (LENGTH (ls:A list)) (LENGTH (lh_row_shapes vs z) + l)
       (EL l (lh_children (lh_row_shapes vs z)))
       (EL (EL l (lh_children (lh_row_shapes vs z))) (lh_row_shapes vs z))))
      (LENGTH (lh_children (lh_row_shapes vs z)))` in
  let target = `lh_method_result vs z (LENGTH (ls:A list)) (LENGTH (lh_children (lh_row_shapes vs z)))` in
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`rho:num->num`;
    `lh_row_values (d:num->A) ls`;fields;`is:num list`;ts;
    `list_of_seq (level:num->num) (LENGTH (lh_children (lh_row_shapes vs z)))`;
    target;`j:num`] LH_PATH_PAIR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC LH_TREN_PATH THEN ASM_REWRITE_TAC[LH_STACK_SHIFT];
      REPEAT GEN_TAC THEN DISCH_TAC] THEN
    FIRST_ASSUM(SUBST_ALL_TAC o CONJUNCT2 o MATCH_MP LH_WALK_STACK) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `xs:A list`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_WALK_TREN; LH_STACK_SHIFT]) THEN
    ASM_REWRITE_TAC[LH_STACK_APPEND] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC LH_NUMBERED_PATH THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP LH_WALK_STACK) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_LIST_OF_SEQ]) THEN ASM_SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "apply")] THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[LH_METHOD; LET_DEF; LET_END_DEF; LH_STACK_APPEND] THEN
  STRIP_TAC THEN REMOVE_THEN "apply" MATCH_MP_TAC THEN
  EXISTS_TAC `lh_row_values (lh_row_values (d:num->A) ls) ys` THEN
  ASM_REWRITE_TAC[LH_WALK_TREN; LH_STACK_SHIFT]);;
