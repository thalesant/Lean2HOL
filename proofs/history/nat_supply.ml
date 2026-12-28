let LH_NAT_SIGNATURE = new_definition
 `lh_nat_signature (k:num->A->bool) w e a z s c <=>
    MEM (lh_checked c [1]) e /\
    (?rows. MEM (lh_group 1 (lh_param 0) [lh_nat_view a z s] [c] rows) e /\ LENGTH rows = 2) /\
    ?y old rho cap pair.
      lh_live k old y /\ lh_agrees (lh_vocab old) y w /\
      (!i. MEM i [a;z;s] ==> lh_global i [] IN lh_vocab old) /\
      rho 0 = 1 /\
      lh_stored_sig [] [lh_nat_view a z s] (lh_param 0) rho cap (lh_derives old 1 rho cap) 0 pair /\
      MEM (lh_sig c 1 (lh_close (FST pair) (SND pair))) e`;;

let LH_NAT_HEADER_AGREEMENT = prove
 (`!k:num->A->bool y w old rho a z s d xs.
    lh_agrees (lh_vocab old) y w /\
    (!i. MEM i [a;z;s] ==> lh_global i [] IN lh_vocab old) /\
    lh_walk_fields k w rho (\j. lh_star k) (lh_peer_tel [] [lh_nat_view a z s] (lh_param 0) 0) xs d
    ==> lh_walk_fields k y rho (\j. lh_star k) (lh_peer_tel [] [lh_nat_view a z s] (lh_param 0) 0) xs d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:lh_symbol->A list->A) (lh_global a []) = w (lh_global a []) /\
    y (lh_global z []) = w (lh_global z []) /\ y (lh_global s []) = w (lh_global s [])`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_AGREES;MEM]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) && rand(concl th) = `d:num->A`)) THEN
  REWRITE_TAC ([LH_WALK_FIELDS; LH_ENTRY_INJ] @ lh_nat_rules) THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN ASM_REWRITE_TAC[LH_EVAL; MAP]);;

let LH_NAT_SUPPLY = prove
 (`!k:num->A->bool w e r d a z s c b t.
    let D = w (lh_global a []) [] in
    oc_sizes k /\ lh_nat_signature k w e a z s c /\ D IN lh_class k 1 /\
    w (lh_global z []) [] IN lh_el k D /\
    (!x. x IN lh_el k D ==> lh_app k (w (lh_global s []) []) x IN lh_el k D) /\
    b IN lh_class k 1 /\ d 0 = lh_const k D b /\ d 1 IN lh_el k b /\
    d 2 IN lh_el k (lh_arrow k D (lh_arrow k b b)) /\ lh_eval k w r d t IN lh_el k D
    ==> ?u. lh_supplied_prefix k w e 0 r 2 d c [lh_succ lh_zero]
         [lh_var 0;lh_var 1;lh_var 2;t] u`,
  REWRITE_TAC[LET_DEF;LET_END_DEF; LH_NAT_SIGNATURE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`rho:num->num`;`a:num`;`z:num`;`s:num`;
    `b:A`;`(d:num->A) 1`;`(d:num->A) 2`;`lh_eval (k:num->A->bool) w r d t`]
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_NAT_METHOD_WALK)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(X_CHOOSE_TAC `p:num->A`)] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`old:lh_item list`;`rho:num->num`;
    `cap:num`;`[]:lh_entry list`;`[lh_nat_view a z s]`;`lh_param 0`;`0`;`pair:lh_entry list#lh_term`;
    `w:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;`[lh_succ lh_zero]`;
    `[lh_var 0;lh_var 1;lh_var 2;t]`;`p:num->A`] LH_SUPPLY_STORED) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[LENGTH; GSYM (num_CONV `1`)] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[LENGTH;list_of_seq;MAP;APPEND;LH_LEVAL] THEN ASM_REWRITE_TAC[GSYM (num_CONV `1`)];
      REWRITE_TAC lh_nat_rules;
      MATCH_MP_TAC LH_NAT_HEADER_AGREEMENT THEN
      MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`old:lh_item list`] THEN
      ASM_REWRITE_TAC[MAP;LH_EVAL]];
    DISCH_THEN(X_CHOOSE_TAC `u:lh_term`) THEN EXISTS_TAC `u:lh_term` THEN
    REWRITE_TAC[LH_SUPPLIED_PREFIX] THEN
    EXISTS_TAC `lh_inst (lh_actuals [lh_succ lh_zero])
      (lh_close (FST (pair:lh_entry list#lh_term)) (SND pair))` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    REWRITE_TAC[LH_DECL;LH_INSTANCE_OK] THEN CONJ_TAC THENL
     [DISJ2_TAC THEN REWRITE_TAC[MAP; LH_LEVAL; GSYM (num_CONV `1`)] THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY EXISTS_TAC [`1`;`lh_close (FST (pair:lh_entry list#lh_term)) (SND pair)`] THEN
      ASM_REWRITE_TAC[LH_ARGUMENTS;LENGTH;GSYM (num_CONV `1`);ALL;LH_LSCOPE;LH_LVARS;
       NOT_IN_EMPTY;LH_LEVAL;ARITH]]]);;

let LH_COORD_SUCCESSORS = prove
 (`!d:A->bool en z f.
    lh_coords d en /\ z = en 0 /\ (!i. f (en i) = en (SUC i))
    ==> z IN d /\ (!x. x IN d ==> f x IN d) /\ (!i. en i IN d)`,
  REWRITE_TAC[LH_COORDS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
  GEN_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM(MATCH_MP
    (SPEC `x:A` (ASSUME `!x:A. x IN d ==> (en:num->A) (lh_decode_num en x) = x`))
    (ASSUME `x:A IN d`))] THEN ASM_SIMP_TAC[]);;

let LH_CONSTANT_ROWS = prove
 (`!k:num->A->bool w e r d a z s c b.
    let D = w (lh_global a []) [] and Z = w (lh_global z []) [] and S = w (lh_global s []) [] in
    let R = lh_app k (lh_twice k (w (lh_global c [1]) []) (d 0) (d 1)) (d 2) in
    oc_sizes k /\ lh_installed_peers k w e 0 r 2 /\ lh_nat_signature k w e a z s c /\
    lh_decl e 0 r 2 z [] (lh_const_tm a []) /\
    lh_decl e 0 r 2 s [] (lh_pi_tm (lh_const_tm a []) (lh_const_tm a [])) /\
    D IN lh_class k 1 /\ Z IN lh_el k D /\
    (!x. x IN lh_el k D ==> lh_app k S x IN lh_el k D) /\
    b IN lh_class k 1 /\ d 0 = lh_const k D b /\ d 1 IN lh_el k b /\
    d 2 IN lh_el k (lh_arrow k D (lh_arrow k b b)) /\ d 3 IN lh_el k D
    ==> lh_app k R Z = d 1 /\
        lh_app k R (lh_app k S (d 3)) = lh_twice k (d 2) (d 3) (lh_app k R (d 3))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [LH_NAT_SIGNATURE]) THEN
  let args = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`r:num->num`;
    `d:num->A`;`a:num`;`z:num`;`s:num`;`c:num`] in
  let supply x th =
    MP_TAC(ISPECL (args @ [`b:A`;x]) (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_NAT_SUPPLY)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_SIMP_TAC[LH_EVAL; MAP]; DISCH_THEN(X_CHOOSE_TAC `t:lh_term`)] THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] th) THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`r:num->num`;`a:num`;
      (if th = LH_NAT_ZERO_CALL then `s:num` else `z:num`);`rows:lh_term list`;
      `lh_const_tm a []`;`t:lh_term`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
    REWRITE_TAC[LH_SUPPLIED_PREFIX] in
  CONJ_TAC THENL
   [supply `lh_const_tm z []` LH_NAT_ZERO_CALL THEN
    EXISTS_TAC `lh_const_tm a []` THEN ASM_REWRITE_TAC[LH_SUPPLIED];
    supply `lh_apply (lh_const_tm s []) (lh_var 3)` LH_NAT_SUCCESSOR_CALL THEN
    EXISTS_TAC `lh_pi_tm (lh_const_tm a []) (lh_const_tm a [])` THEN
    ASM_REWRITE_TAC[LH_SUPPLIED; LH_TERM_INJ; LH_PLUG; LH_SUB; LH_EVAL; MAP] THEN
    MAP_EVERY EXISTS_TAC [`lh_const_tm a []`;`lh_const_tm a []`] THEN
    ASM_REWRITE_TAC[LH_PLUG; LH_SUB; LH_EVAL; MAP]]);;

let LH_NAT_SIGNATURE_ROWS = prove
 (`!k:num->A->bool w e r a z s c en.
    let D = w (lh_global a []) [] in
    oc_sizes k /\ lh_installed_peers k w e 0 r 2 /\ lh_nat_signature k w e a z s c /\
    lh_decl e 0 r 2 z [] (lh_const_tm a []) /\
    lh_decl e 0 r 2 s [] (lh_pi_tm (lh_const_tm a []) (lh_const_tm a [])) /\
    D IN lh_class k 1 /\ lh_coords (lh_el k D) en /\
    w (lh_global z []) [] = en 0 /\
    (!i. lh_app k (w (lh_global s []) []) (en i) = en (SUC i))
    ==> lh_num_rows k D en ((w:lh_symbol->A list->A) (lh_global c [1]) []) /\
        lh_num_rec k D en ((w:lh_symbol->A list->A) (lh_global c [1]) [])`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_num_rows (k:num->A->bool) ((w:lh_symbol->A list->A) (lh_global a []) []) en ((w:lh_symbol->A list->A) (lh_global c [1]) [])`
    ASSUME_TAC THENL [ALL_TAC; ASM_MESON_TAC[LH_REC_FROM_ROWS]] THEN
  REWRITE_TAC[LH_NUM_ROWS] THEN MAP_EVERY X_GEN_TAC [`b:A`;`base:A`;`mth:A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> FIRST_ASSUM(fun r ->
    STRIP_ASSUME_TAC(MATCH_MP LH_COORD_SUCCESSORS (CONJ p (CONJ q r)))))) THEN
  let at_i = `lh_push (lh_const (k:num->A->bool) ((w:lh_symbol->A list->A) (lh_global a []) []) b)
    (lh_push base (lh_push mth (\j:num. (en:num->A) i)))` in
  let at = ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
    `r:num->num`;at_i;`a:num`;`z:num`;`s:num`;`c:num`;`b:A`]
      (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CONSTANT_ROWS) in
  MP_TAC(GEN `i:num` (REWRITE_RULE[GSYM(num_CONV `1`);GSYM(num_CONV `2`);GSYM(num_CONV `3`)]
    (REWRITE_RULE[LH_PUSH;num_CONV `1`;num_CONV `2`;num_CONV `3`] at))) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[FORALL_AND_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[LH_TWICE] THEN RULE_ASSUM_TAC(REWRITE_RULE[LH_TWICE]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`(w:lh_symbol->A list->A) (lh_global a []) []`;
      `en:num->A`;`(w:lh_symbol->A list->A) (lh_global c [1]) []`;`b:A`;`base:A`;`mth:A`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF;LH_TWICE] LH_NAT_METHOD_CLOSURE)) THEN
  ASM_REWRITE_TAC[]);;
