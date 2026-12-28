let LH_WRITTEN_LENGTH = prove
 (`!k:num->A->bool u e exp m r cap wide ps h vs d p z ys.
    lh_positive e exp m r cap wide ps h vs /\
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\
    z IN lh_row_range vs /\ lh_written_at k u r d wide vs p z ys
    ==> LENGTH (lh_row_shapes vs z) = LENGTH ys`,
  REWRITE_TAC[LH_WRITTEN_AT; LH_WRITTEN_CASE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;
    `wide:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`z:num`] LH_CHOSEN_TRACE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o MATCH_MP LH_FIELD_COUNT) THEN ASM_MESON_TAC[LH_WALK_STACK]]);;

let LH_COMPACT_ROW_ACTION = prove
 (`!k:num->A->bool ev d vs rows result node ls goal ans pub rho us peers s f.
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let act = lh_run_method k ev d rows (\z. EL (LENGTH vs + z) ls) in
    let z = lh_row_number k s and ys = lh_stored k ev d rows s f F in
    let ss = lh_row_shapes vs z and E = lh_eval k pub rho (lh_row_values d (APPEND ls ys)) in
    LENGTH ls = lh_width vs /\ z IN lh_row_range vs /\ LENGTH ss = LENGTH ys /\
    lh_solves sys goal act ans /\ lh_applicable sys (s,f) /\
    lh_stored k ev d rows s (ans o lh_input_at sys (s,f)) T =
       MAP (\n. E (lh_recur_call us vs peers (LENGTH ss) n (EL n ss))) (lh_children ss)
    ==> ans (lh_out sys (s,f)) = E (lh_row_body us vs peers z)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_SOLVES; LH_ROW_RANGE; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`pub:lh_symbol->A list->A`;`rho:num->num`;`d:num->A`;`ls:A list`;
    `lh_stored (k:num->A->bool) ev d rows s f F`;`us:lh_level list`;`vs:lh_view list`;
    `peers:num list`;`lh_row_number (k:num->A->bool) s`] LH_ROW_ACTION) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun p -> MP_TAC(MP (SPEC `(s:A,f:A->A)` th) p))) THEN
  REWRITE_TAC[LH_RUN_METHOD; LH_RUN_APPEND] THEN ASM_REWRITE_TAC[]);;

let LH_COMPACT_ROWS = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles y rho l limit level xs ls pub peers us.
    let start = \i. lh_star k in
    let d = lh_row_values start xs in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pick = lh_pick_row e exp m r cap wide ps h vs and ev = lh_eval k w r in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let node = lh_compiled_node k w e m r cap wide ps h vs d in
    let sys = lh_compact_rules k ev d (lh_row_range vs) rows (lh_row_index vs) result node in
    let D = lh_index_domain k w r d wide and public = lh_public_code k u r d vs in
    let goal = \w. lh_el k (lh_motive_code k ls (FST w) (SND w)) in
    let act = lh_run_method k ev d rows (\z. EL (LENGTH vs + z) ls) in
    let ans = lh_common_answer k w e m r cap wide ps h vs in
    lh_legal_peer_calls k y pub rho ps vs level peers us ans /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v pub /\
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
    ==> lh_methods sys goal act /\ lh_compatible sys goal act /\
        lh_solves sys goal act (ans xs ls) /\
        (!q x. D q /\ x IN lh_fiber sys q ==>
          lh_peer_call_at k pub rho peers us (APPEND xs ls) q x = ans xs ls (q,x)) /\
        (!s f. lh_applicable sys (s,f) ==>
          let z = lh_row_number k s and ys = lh_stored k ev d rows s f F in
          let ss = lh_row_shapes vs z and E = lh_eval k pub rho (lh_row_values d (APPEND ls ys)) in
          let q = FST (lh_out sys (s,f)) and x = SND (lh_out sys (s,f)) in
          z IN lh_row_range vs /\ LENGTH ss = LENGTH ys /\ D q /\ x IN lh_fiber sys q /\
          lh_written_at k u r d wide vs q z ys /\
          lh_stored k ev d rows s (ans xs ls o lh_input_at sys (s,f)) T =
            MAP (\n. E (lh_recur_call us vs peers (LENGTH ss) n (EL n ss))) (lh_children ss) /\
          lh_peer_call_at k pub rho peers us (APPEND xs ls) q x =
            E (lh_row_body us vs peers z))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let pack = ren @ [`y:lh_symbol->A list->A`;`rho:num->num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`level:lh_level`;`xs:A list`;`ls:A list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  let extra = pack @ [`pub:lh_symbol->A list->A`;`peers:num list`;`us:lh_level list`] in
  use (ISPECL extra LH_COMPACT_RECURSION) THEN DISCH_THEN(LABEL_TAC "sections") THEN
  use (ISPECL extra LH_COMPACT_CALLS) THEN DISCH_THEN(LABEL_TAC "calls") THEN
  use (ISPECL pack LH_SHARED_SOLUTION) THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `d = lh_row_values (\j:num. lh_star (k:num->A->bool)) xs` THEN
  MP_TAC(ISPECL args LH_RESTORED_OUTPUT) THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `xs:A list` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MP_TAC o SPECL [`s:A`;`f:A->A`])] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "out")] THEN
  REMOVE_THEN "sections" (MP_TAC o SPECL [`s:A`;`f:A->A`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_WIDE_ORDER) THEN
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
  ABBREV_TAC `sys = lh_compact_rules (k:num->A->bool) ev d (lh_row_range vs) rows
    (lh_row_index vs) result node` THEN
  ABBREV_TAC `z = lh_row_number (k:num->A->bool) s` THEN
  ABBREV_TAC `ys = lh_stored (k:num->A->bool) ev d rows s f F` THEN
  REMOVE_THEN "out" (fun th -> let facts = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [hd facts;el 1 facts;el 2 facts;
      REWRITE_RULE[] (AP_TERM `FST:(num#A list)#A->num#A list` (el 3 facts))]) THEN
  SUBGOAL_THEN `LENGTH (lh_row_shapes vs z) = LENGTH (ys:A list)` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_WRITTEN_LENGTH THEN MAP_EVERY EXISTS_TAC
      [`k:num->A->bool`;`u:lh_symbol->A list->A`;`e:lh_item list`;`exp:lh_item list`;
       `m:num`;`r:num->num`;`cap:num`;`wide:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`d:num->A`;
       `lh_shape_index (k:num->A->bool) ev d (lh_row_index vs) result s`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `SND (lh_out sys (s:A,f:A->A)) IN lh_fiber
    (sys:(num#A list,A,A,A#(A->A))lh_system) (FST (lh_out sys (s,f)))` ASSUME_TAC THENL
   [REWRITE_TAC[LH_FIBER; IN_ELIM_THM] THEN ASM_MESON_TAC[LH_GENERATED_INTRO]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "calls" (MP_TAC o SPECL
    [`FST (lh_out (sys:(num#A list,A,A,A#(A->A))lh_system) (s,f))`;
     `SND (lh_out (sys:(num#A list,A,A,A#(A->A))lh_system) (s,f))`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  MAP_EVERY EXPAND_TAC ["ys";"z";"sys"] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_COMPACT_ROW_ACTION) THEN
  EXISTS_TAC `\w:(num#A list)#A. lh_el (k:num->A->bool) (lh_motive_code k ls (FST w) (SND w))` THEN
  REWRITE_TAC[ASSUME `lh_compact_rules (k:num->A->bool) ev d (lh_row_range vs) rows
    (lh_row_index vs) result node = sys`; ASSUME `lh_row_number (k:num->A->bool) s = z`;
    ASSUME `lh_stored (k:num->A->bool) ev d rows s f F = ys`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
