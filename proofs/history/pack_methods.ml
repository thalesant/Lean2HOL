let LH_PACK_METHOD_AT = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho l limit j ls.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_root_operations k w v y m r fs ps h /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (!z. D z ==> c z = public z) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m
    /\ (!z. D z ==> lh_el k (public z) = lh_fiber sys z /\
              !x. x IN lh_fiber sys z ==> lh_motive_code k ls z x IN lh_class k j) /\
    (!s. s IN lh_shape_set k ev d (lh_row_range vs) rows ==>
       D (lh_shape_index k ev d (lh_row_index vs) result s) /\
       (!b. b IN lh_shape_ports k ev d rows s ==> D (lh_shape_target k ev d rows s b)))
    ==> !z p. z IN lh_row_range vs /\ LENGTH p = LENGTH vs + z /\
        (!i. i < LENGTH vs ==> EL i p = EL i ls) /\
        EL (LENGTH vs + z) ls IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_method vs z))
        ==> !s f a. (lh_applicable sys (s,f) /\ lh_row_number k s = z) /\
            (!x. x IN lh_shape_ports k ev d rows s ==>
              a x IN lh_el k (lh_motive_code k ls (lh_shape_target k ev d rows s x) (f x)))
            ==> lh_run_args k (EL (LENGTH vs + z) ls)
                  (APPEND (lh_stored k ev d rows s f F) (lh_stored k ev d rows s a T)) IN
                lh_el k (lh_motive_code k ls (lh_shape_index k ev d (lh_row_index vs) result s)
                  (node s f))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let data = args @ [`y:lh_symbol->A list->A`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;
    `limit:num`;`rho:num->num`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  use (ISPECL data LH_PACK_OUTPUT) THEN DISCH_THEN(LABEL_TAC "out") THEN
  use (ISPECL (args @ [`y:lh_symbol->A list->A`;`rho:num->num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`]) LH_PACK_RECOVER) THEN
  DISCH_THEN(MP_TAC o SPEC `z:num`) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `is:num list` ASSUME_TAC) (LABEL_TAC "recover"))] THEN
  use (ISPECL (args @ [`y:lh_symbol->A list->A`;`rho:num->num`;`j:num`]) LH_PACK_SECTIONS) THEN
  DISCH_THEN(MP_TAC o SPEC `z:num`) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `level:num->num` (LABEL_TAC "sections"))] THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  ABBREV_TAC `exp = APPEND e (lh_permit r (lh_headers m wide))` THEN
  ABBREV_TAC `pick = lh_pick_row e exp m r cap wide ps h vs` THEN
  ABBREV_TAC `rows = FST o lh_at_row vs pick` THEN
  ABBREV_TAC `result = SND o lh_at_row vs pick` THEN
  ABBREV_TAC `c = lh_descriptor_code (k:num->A->bool) w v e m r cap wide ps h vs d` THEN
  ABBREV_TAC `node = lh_compiled_node (k:num->A->bool) w e m r cap wide ps h vs d` THEN
  ABBREV_TAC `ev = lh_eval (k:num->A->bool) w r` THEN
  ABBREV_TAC `D = lh_index_domain (k:num->A->bool) w r d wide` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`ev:(num->A)->lh_term->A`;`d:num->A`;`vs:lh_view list`;
    `rows:num->lh_slot list`;`result:num->lh_term list`;`node:A->(A->A)->A`;`D:num#A list->bool`;
    `j:num`;`ls:A list`;`p:A list`] LH_RULE_MOTIVES) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN `LENGTH (wide:lh_family list) = LENGTH (vs:lh_view list)` ASSUME_TAC THENL
       [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
          [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN ASM_MESON_TAC[LH_WIDE_ORDER; LENGTH_MAP];
        EXPAND_TAC "D" THEN ASM_MESON_TAC[LH_INDEX_DOMAIN]];
      ASM_MESON_TAC[]];
    DISCH_THEN(LABEL_TAC "motives")] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`rho:num->num`;`d:num->A`;
    `vs:lh_view list`;`z:num`;`p:A list`;`is:num list`;`level:num->num`;`j:num`;
    `ev:(num->A)->lh_term->A`;`rows:num->lh_slot list`;
    `\s:A f:A->A. lh_applicable (lh_compact_rules (k:num->A->bool) ev d (lh_row_range vs)
      rows (lh_row_index vs) result node) (s,f) /\ lh_row_number k s = z`;
    `\s:A f:A->A. lh_motive_code (k:num->A->bool) ls
      (lh_shape_index k ev d (lh_row_index vs) result s) (node s f)`;
    `\s:A f:A->A a:A->A. !x. x IN lh_shape_ports (k:num->A->bool) ev d rows s ==>
       a x IN lh_el k (lh_motive_code k ls (lh_shape_target k ev d rows s x) (f x))`;
    `EL (LENGTH (vs:lh_view list) + z) (ls:A list)`] LH_RULE_ELIM) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "recover" (MP_TAC o SPECL [`ys:A list`;`lh_row_values d (ys:A list)`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MAP_EVERY EXISTS_TAC [`s:A`;`f:A->A`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC] THEN
  let sf = [`s:A`;`f:A->A`] in
  REMOVE_THEN "motives" (MP_TAC o SPECL sf) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `LENGTH (vs:lh_view list) <= LENGTH (p:A list)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "sections" (MP_TAC o SPECL (sf @ [`p:A list`])) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
  REMOVE_THEN "out" (MP_TAC o SPECL sf) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[ASSUME `lh_row_number (k:num->A->bool) s = z`] THEN
  DISCH_THEN(fun th -> let facts = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 5 facts;el 6 facts;el 8 facts] THEN LABEL_TAC "target" (el 10 facts)) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "target" (MP_TAC o SPECL [`p:A list`;`ih:A list`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `LENGTH (ih:A list) = LENGTH (lh_children (lh_row_shapes vs z))`;
      LH_STACK_APPEND; LH_COMPACT_RULES; LH_SHAPE_RULES; LH_OUT] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[LH_MOTIVE_CODE];
    GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

let LH_PACK_METHODS = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho l limit j ls.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let c = lh_descriptor_code k w v e m r cap wide ps h vs d in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_root_operations k w v y m r fs ps h /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    (!z. D z ==> c z = public z) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m
    /\ (!z. D z ==> lh_el k (public z) = lh_fiber sys z /\
              !x. x IN lh_fiber sys z ==> lh_motive_code k ls z x IN lh_class k j) /\
    (!s. s IN lh_shape_set k ev d (lh_row_range vs) rows ==>
       D (lh_shape_index k ev d (lh_row_index vs) result s) /\
       (!b. b IN lh_shape_ports k ev d rows s ==> D (lh_shape_target k ev d rows s b))) /\
    (!z. z < LENGTH (lh_rows vs) ==>
       ?p. LENGTH p = LENGTH vs + z /\
           (!i. i < LENGTH vs + z ==> EL i p = EL i ls) /\
           EL (LENGTH vs + z) ls IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_method vs z)))
    ==> lh_methods sys (\w. lh_el k (lh_motive_code k ls (FST w) (SND w)))
          (lh_run_method k ev d rows (\z. EL (LENGTH vs + z) ls))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let data = args @ [`y:lh_symbol->A list->A`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;
    `limit:num`;`rho:num->num`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  use (ISPECL (args @ [`y:lh_symbol->A list->A`;`rho:num->num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`j:num`;`ls:A list`]) LH_PACK_METHOD_AT) THEN
  DISCH_THEN(LABEL_TAC "at") THEN
  use (ISPECL data LH_PACK_OUTPUT) THEN DISCH_THEN(LABEL_TAC "out") THEN
  MATCH_MP_TAC LH_COMPACT_METHODS THEN REWRITE_TAC[LH_RUN_METHOD] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "out" (MP_TAC o SPECL [`s:A`;`f:A->A`]) THEN ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS)] THEN
  ABBREV_TAC `z = lh_row_number (k:num->A->bool) s` THEN
  FIRST_ASSUM(fun th -> STRIP_ASSUME_TAC(MP (SPEC `z:num` th)
    (REWRITE_RULE[LH_ROW_RANGE; IN_ELIM_THM] (ASSUME `z IN lh_row_range vs`)))) THEN
  REMOVE_THEN "at" (MP_TAC o SPECL [`z:num`;`p:A list`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPECL [`s:A`;`f:A->A`;`a:A->A`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
