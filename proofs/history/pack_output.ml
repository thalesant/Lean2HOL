(* The pack assignment is used on the method, including its motives.
   The major is the exact node computed at the selected base. *)
let LH_PACK_METHOD_TARGET = prove
 (`!k:num->A->bool y rho r d vs z ix ys ls ih a.
    let i = lh_row_index vs z and c = lh_row_ctor vs z in
    let v = EL i vs in
    i < LENGTH ls /\
    MAP (lh_leval rho) (lh_levels v) = MAP (lh_leval r) (lh_levels v) /\
    MAP (lh_eval k y rho d) (lh_fixed_args v) = MAP (lh_eval k y r d) (lh_fixed_args v) /\
    SND (lh_ctor_meaning k y rho d c) ix ys /\
    lh_run_args k (lh_eval k y r d
      (lh_call (lh_cname c) (lh_levels v) (lh_fixed_args v))) ys = a
    ==> lh_eval k y rho (lh_row_values d (APPEND (APPEND ls ys) ih))
          (lh_method_result vs z (LENGTH ls) (LENGTH ih)) =
        lh_app k (lh_run_args k (EL i ls) ix) a`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_CTOR_MEANING; SND; LH_RUN_CALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_WALK_STACK) THEN
  SUBST_ALL_TAC(ASSUME `u = lh_row_values d (ys:A list)`) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`rho:num->num`;`d:num->A`;
    `ls:A list`;`ys:A list`;`ih:A list`;`vs:lh_view list`;`z:num`] LH_METHOD_TARGET) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM LH_ROW_INDEX; LH_RUN_APPEND]);;

let LH_MEANING_STACK = prove
 (`!k:num->A->bool y r d c ix ys.
    SND (lh_ctor_meaning k y r d c) ix ys ==>
    LENGTH ys = LENGTH (lh_fields c) /\
    lh_walk_fields k y r d (lh_fields c) ys (lh_row_values d ys) /\
    MAP (lh_eval k y r (lh_row_values d ys)) (lh_results c) = ix`,
  REWRITE_TAC[LH_CTOR_MEANING; SND] THEN MESON_TAC[LH_WALK_STACK]);;

let LH_PACK_WRITTEN = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y l limit rho.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_ctor_data k w e /\
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps xs d /\
    lh_agrees (lh_vocab sigs) v y /\ lh_root_operations k w v y m r fs ps h /\
    list_of_seq rho m = list_of_seq r m
    ==> !z p ys. z IN lh_row_range vs /\ lh_written_at k u r d wide vs p z ys ==>
        let i = lh_row_index vs z and c = lh_row_ctor vs z in
        let a = lh_make k (lh_leval r h) (lh_public_code k u r d vs p) (lh_row_tag vs z) ys in
        FST p = i /\ i < LENGTH vs /\ LENGTH ys = LENGTH (lh_fields c) /\
        lh_walk_fields k y rho d (lh_fields c) ys (lh_row_values d ys) /\
        MAP (lh_eval k y rho (lh_row_values d ys)) (lh_results c) = SND p /\
        (!ls ih. LENGTH vs <= LENGTH ls ==>
          lh_eval k y rho (lh_row_values d (APPEND (APPEND ls ys) ih))
             (lh_method_result vs z (LENGTH ls) (LENGTH ih)) =
          lh_app k (lh_run_args k (EL i ls) (SND p)) a)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let data = args @ [`y:lh_symbol->A list->A`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;
    `limit:num`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`z:num`;`p:num#A list`;`ys:A list`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  use (ISPECL (data @ [`rho:num->num`]) LH_PACK_ROW) THEN
  use (ISPECL data LH_WRITTEN_CALL) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LH_ROW_BOUNDS o MATCH_MP LH_ROW_RANGE_AT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_MEANING_STACK) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LH_WRITTEN_CASE; LH_INDEX_AT] LH_WRITTEN_AT]) THEN
    MESON_TAC[FST];
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PACK_METHOD_TARGET) THEN
    EXISTS_TAC `r:num->num` THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_ARITH_TAC]);;

let LH_PACK_OUTPUT = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y l limit rho.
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
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\
    lh_ctor_data k w e /\ lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    lh_root_operations k w v y m r fs ps h /\
    list_of_seq rho m = list_of_seq r m /\
    (!z. D z ==> c z = public z)
    ==> !s f. lh_applicable sys (s,f) ==>
          let z = lh_shape_index k ev d (lh_row_index vs) result s in
          let j = lh_row_number k s and ys = lh_stored k ev d rows s f F in
          let i = lh_row_index vs j and c = lh_row_ctor vs j in
          let a = SND (lh_out sys (s,f)) in
          D z /\ j IN lh_row_range vs /\ lh_written_at k u r d wide vs z j ys /\
          lh_out sys (s,f) = (z,a) /\ a IN lh_el k (public z) /\
          FST z = i /\ i < LENGTH vs /\ LENGTH ys = LENGTH (lh_fields c) /\
          lh_walk_fields k y rho d (lh_fields c) ys (lh_row_values d ys) /\
          MAP (lh_eval k y rho (lh_row_values d ys)) (lh_results c) = SND z /\
          (!ls ih. LENGTH vs <= LENGTH ls ==>
            lh_eval k y rho (lh_row_values d (APPEND (APPEND ls ys) ih))
              (lh_method_result vs j (LENGTH ls) (LENGTH ih)) =
            lh_app k (lh_run_args k (EL i ls) (SND z)) a)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let data = args @ [`y:lh_symbol->A list->A`;`l:(lh_tx#lh_item list#(lh_item list)list)list`;
    `limit:num`] in
  MP_TAC(ISPECL (data @ [`rho:num->num`]) LH_PACK_WRITTEN) THEN
  MP_TAC(ISPECL args LH_RESTORED_OUTPUT) THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "out")] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "target")] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REMOVE_THEN "out" (MP_TAC o SPECL [`s:A`;`f:A->A`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let facts = CONJUNCTS th in
    let row = CONJ (el 1 facts) (el 2 facts) in
    REMOVE_THEN "target" (fun target ->
      MAP_EVERY ASSUME_TAC (facts @ CONJUNCTS (MATCH_MP target row))) THEN
    REWRITE_TAC[el 3 facts; SND]) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
