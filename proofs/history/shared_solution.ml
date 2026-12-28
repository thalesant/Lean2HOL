let LH_SAME_CUT = prove
 (`!xs ys ls ts:A list.
    APPEND xs ls = APPEND ys ts /\ LENGTH xs = LENGTH ys ==> xs = ys /\ ls = ts`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `xs:A list = ys` SUBST_ALL_TAC THENL
   [GEN_REWRITE_TAC I [LIST_EQ] THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(AP_TERM `EL n:A list->A` (ASSUME `APPEND (xs:A list) ls = APPEND ys ts`)) THEN
    ASM_REWRITE_TAC[EL_APPEND];
    ASM_MESON_TAC[APPEND_LCANCEL]]);;

let LH_SHARED_VALUES = prove
 (`!k:num->A->bool w y e m r rho cap fs h vs level xs ls.
    let ps = lh_pars (HD fs) and q = \j. lh_star k in
    let d = lh_row_values q xs in
    lh_prepared e /\ lh_agrees (lh_vocab e) w y /\ list_of_seq rho m = list_of_seq r m /\
    lh_check_families e m r cap fs ps h /\ LENGTH xs = LENGTH ps /\
    lh_walk_fields k y rho q (lh_shared ps vs level) (APPEND xs ls)
      (lh_row_values q (APPEND xs ls))
    ==> lh_walk_fields k w r q ps xs d /\ LENGTH ls = lh_width vs /\
    (!i. i < LENGTH vs ==>
       ?p. LENGTH p = i /\ (!h. h < i ==> EL h p = EL h ls) /\
           EL i ls IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_motive vs level i))) /\
    (!j. j < LENGTH (lh_rows vs) ==>
       ?p. LENGTH p = LENGTH vs + j /\
           (!h. h < LENGTH vs + j ==> EL h p = EL h ls) /\
           EL (LENGTH vs + j) ls IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_method vs j)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_SHARED_ARGUMENTS) THEN
  SUBGOAL_THEN `xs:A list = xs' /\ ls:A list = ls'`
    (CONJUNCTS_THEN SUBST_ALL_TAC) THENL [ASM_MESON_TAC[LH_SAME_CUT]; ALL_TAC] THEN
  SUBST_ALL_TAC(ASSUME `d = lh_row_values (\i:num. lh_star (k:num->A->bool)) xs'`) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`y:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`h:lh_level`;
    `rho:num->num`;`\i:num. lh_star (k:num->A->bool)`;`xs':A list`;
    `lh_row_values (\i:num. lh_star (k:num->A->bool)) xs'`] LH_PACK_PARAMETERS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF]);;

let LH_SHARED_SOLUTION = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles y rho l limit level xs ls.
    let start = \i. lh_star k in
    let d = lh_row_values start xs in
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
    let j = lh_leval rho level in
    let goal = \w. lh_el k (lh_motive_code k ls (FST w) (SND w)) in
    let act = lh_run_method k ev d rows (\z. EL (LENGTH vs + z) ls) in
    lh_elim (APPEND e (lh_permit rho (lh_headers m wide))) m rho cap wide h level /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_root_operations k w v y m r fs ps h /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m /\
    (!xs d z. lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_index_domain k w r d wide z ==>
       lh_descriptor_code k w v e m r cap wide ps h vs d z = lh_public_code k u r d vs z) /\
    LENGTH xs = LENGTH ps /\
    lh_walk_fields k y rho start (lh_shared ps vs level) (APPEND xs ls)
      (lh_row_values start (APPEND xs ls))
    ==> lh_walk_fields k w r start ps xs d /\ LENGTH ls = lh_width vs /\
        (!z. D z ==> lh_el k (public z) = lh_fiber sys z /\
              !x. x IN lh_fiber sys z ==> lh_motive_code k ls z x IN lh_class k j) /\
        lh_methods sys goal act /\ lh_compatible sys goal act /\
        lh_solves sys goal act (lh_common_answer k w e m r cap wide ps h vs xs ls)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  MP_TAC(ISPECL base LH_ROOT_LIVE) THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`y:lh_symbol->A list->A`;
    `e:lh_item list`;`m:num`;`r:num->num`;`rho:num->num`;`cap:num`;`fs:lh_family list`;
    `lh_height (HD fs)`;`vs:lh_view list`;`level:lh_level`;`xs:A list`;`ls:A list`] LH_SHARED_VALUES) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_MESON_TAC[LH_LIVE]; ASM_MESON_TAC[LH_AGREES; LH_VOCAB_APPEND; SUBSET]];
    STRIP_TAC] THEN
  ABBREV_TAC `d = lh_row_values (\j:num. lh_star (k:num->A->bool)) xs` THEN
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `xs:A list` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  use (ISPECL (args @ [`y:lh_symbol->A list->A`;`rho:num->num`;`ls:A list`;`level:lh_level`])
    LH_RESTORED_MOTIVES) THEN
  use (ISPECL (args @ [`y:lh_symbol->A list->A`;`rho:num->num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`level:lh_level`;`ls:A list`])
    LH_PACK_SOLUTION) THEN
  REWRITE_TAC[LH_COMMON_ANSWER; LET_DEF; LET_END_DEF;
    ASSUME `lh_row_values (\j:num. lh_star (k:num->A->bool)) xs = d`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let LH_PACK_ANSWER = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles y rho l limit level i.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    lh_elim (APPEND e (lh_permit rho (lh_headers m wide))) m rho cap wide h level /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_root_operations k w v y m r fs ps h /\
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m /\
    (!xs d z. lh_walk_fields k w r (\j. lh_star k) ps xs d /\ lh_index_domain k w r d wide z ==>
       lh_descriptor_code k w v e m r cap wide ps h vs d z = lh_public_code k u r d vs z) /\
    i < LENGTH vs
    ==> lh_answer_law k y rho ps vs level i
          (lh_common_answer k w e m r cap wide ps h vs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_ANSWER_LAW] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  use (ISPECL (ren @ [`y:lh_symbol->A list->A`;`rho:num->num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`level:lh_level`;`xs:A list`;`ls:A list`])
     LH_SHARED_SOLUTION) THEN
  DISCH_THEN(fun th -> let facts = CONJUNCTS th in
    ASSUME_TAC(hd facts) THEN LABEL_TAC "fibres" (el 2 facts) THEN
    LABEL_TAC "solves" (CONJUNCT1(REWRITE_RULE[LH_SOLVES] (el 5 facts)))) THEN
  ABBREV_TAC `d = lh_row_values (\j:num. lh_star (k:num->A->bool)) xs` THEN
  use (ISPECL (args @ [`y:lh_symbol->A list->A`;`rho:num->num`]) LH_PACK_FIBRES) THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ANTS_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN ASM_MESON_TAC[LH_WIDE_ORDER; LENGTH_MAP];
    DISCH_THEN(fun th -> let facts = CONJUNCTS th in
      MP_TAC(SPEC `ix:A list` (el 3 facts)) THEN ASSUME_TAC(SPEC `ix:A list` (el 2 facts)))] THEN
  SUBGOAL_THEN `lh_index_domain (k:num->A->bool) w r d wide (i,ix)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  REMOVE_THEN "fibres" (MP_TAC o SPEC `i:num,ix:A list`) THEN ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `x:A`))] THEN
  REMOVE_THEN "solves" (MP_TAC o SPEC `((i:num,ix:A list),x:A)`) THEN
  REWRITE_TAC[] THEN
  UNDISCH_TAC `(x:A) IN lh_el k (lh_public_code k y rho d vs (i,ix))` THEN
  RULE_ASSUM_TAC(fun th -> if is_eq(concl th) && lhand(concl th) = `e:lh_item list`
    then TRUTH else th) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LH_FIBER; IN_ELIM_THM] THEN MESON_TAC[]);;
