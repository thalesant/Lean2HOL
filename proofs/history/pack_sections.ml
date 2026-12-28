let LH_ROW_SECTIONS = prove
 (`!k:num->A->bool w u y e m r rho cap fs ps h d own js zs ss rs
      cs rows owner result n c z j.
    let exp = APPEND e (lh_permit r (lh_headers m fs)) and ev = lh_eval k w r in
    let sys = lh_compact_rules k ev d cs rows owner result n and ts = lh_children ss in
    oc_sizes k /\ lh_prepared e /\ lh_agrees (lh_vocab e) u w /\
    lh_live k exp u /\ lh_realization k u e m r cap /\
    lh_agrees (lh_vocab e) u y /\ list_of_seq rho m = list_of_seq r m /\
    lh_binders ps /\ lh_fits k u r ps d /\
    lh_connected k ev d cs rows owner result n c /\
    lh_field_trace exp m r cap (lh_derives exp m r cap) (lh_derives e m r cap)
      fs ps h ps ps I own js zs ss (rows z) rs
    ==> ?level. !s f ls.
      let ys = lh_stored k ev d rows s f F and t = lh_shape_target k ev d rows s in
      let q = lh_row_values d (APPEND ls ys) in
      let hyp = \l. lh_ih (LENGTH ls) (LENGTH ss + l) (EL l ts) (EL (EL l ts) ss) in
      lh_applicable sys (s,f) /\ lh_row_number k s = z /\
      (?endd. lh_walk_fields k u r d zs ys endd) /\ LENGTH fs <= LENGTH ls /\
      (!p. p IN lh_shape_ports k ev d rows s ==>
        lh_motive_code k ls (t p) (f p) IN lh_class k j)
      ==> (!l ih. l < LENGTH ts /\ LENGTH ih = l ==>
            lh_eval k y rho (lh_row_values q ih) (hyp l) IN lh_class k (level l)) /\
          (!a. (!p. p IN lh_shape_ports k ev d rows s ==>
                  a p IN lh_el k (lh_motive_code k ls (t p) (f p))) ==>
             let hs = lh_stored k ev d rows s a T in
             LENGTH hs = LENGTH ts /\
             lh_walk_fields k y rho q
               (list_of_seq (\l. lh_assume (hyp l)) (LENGTH ts))
               hs (lh_row_values q hs))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (lh_slot_reads (lh_vocab e) r) ((rows:num->lh_slot list) z) /\
                ALL (lh_reads (lh_vocab e) r) rs` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC LH_TRACE_READS THEN ASM_MESON_TAC[LH_DERIVATION_SUPPORT; LH_PREPARED;
      LH_REGISTER_LAWS; LH_REGISTER]; ALL_TAC] THEN
  let args = [`zs:lh_entry list`;`k:num->A->bool`;`u:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;
    `fs:lh_family list`;`rho:num->num`;`ps:lh_entry list`;`h:lh_level`;`ps:lh_entry list`;
    `ps:lh_entry list`;`I:num->num`;`own:num`;`js:lh_term list`;`ss:lh_shape list`;
    `(rows:num->lh_slot list) z`;`rs:lh_term list`] in
  MP_TAC(ISPECL (args @ [`j:num`]) LH_HYPOTHESIS_LEVELS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; I_O_ID] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `level:num->num` (LABEL_TAC "levels"))] THEN
  EXISTS_TAC `level:num->num` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
    `cs:num->bool`;`rows:num->lh_slot list`;`owner:num->num`;`result:num->lh_term list`;
    `n:A->(A->A)->A`;`c:num#A list->A`;`s:A`;`f:A->A`;`lh_vocab e`;`u:lh_symbol->A list->A`]
    LH_PORT_DATA) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; ASSUME `lh_row_number (k:num->A->bool) s = z`] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  let fields = [`d:num->A`;`lh_stored (k:num->A->bool) (lh_eval k w r) d rows s f F`;
    `endd:num->A`;`SND (lh_unpair (k:num->A->bool) s)`;`ls:A list`;`f:A->A`] in
  CONJ_TAC THENL
   [REMOVE_THEN "levels" (MP_TAC o SPECL (fields @
      [`(c:num#A list->A) o lh_shape_target k (lh_eval (k:num->A->bool) w r) d rows s`]));
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL (args @ fields @ [`a:A->A`;`j:num`]) LH_HYPOTHESIS_WALK) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF; I_O_ID]] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

let LH_PACK_SECTIONS = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho j.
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
    (!z. D z ==> c z = public z) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y /\
    list_of_seq rho m = list_of_seq r m
    ==> !z. z IN lh_row_range vs ==>
      let ss = lh_row_shapes vs z in
      let ts = lh_children ss in
      ?level. !s f ls.
      let ys = lh_stored k ev d rows s f F and t = lh_shape_target k ev d rows s in
      let q = lh_row_values d (APPEND ls ys) in
      let hyp = \l. lh_ih (LENGTH ls) (LENGTH ss + l) (EL l ts) (EL (EL l ts) ss) in
      lh_applicable sys (s,f) /\ lh_row_number k s = z /\
      LENGTH vs <= LENGTH ls /\
      (!p. p IN lh_shape_ports k ev d rows s ==>
        lh_motive_code k ls (t p) (f p) IN lh_class k j)
      ==> (!l ih. l < LENGTH ts /\ LENGTH ih = l ==>
            lh_eval k y rho (lh_row_values q ih) (hyp l) IN lh_class k (level l)) /\
          (!a. (!p. p IN lh_shape_ports k ev d rows s ==>
                  a p IN lh_el k (lh_motive_code k ls (t p) (f p))) ==>
             let hs = lh_stored k ev d rows s a T in
             LENGTH hs = LENGTH ts /\
             lh_walk_fields k y rho q
               (list_of_seq (\l. lh_assume (hyp l)) (LENGTH ts))
               hs (lh_row_values q hs))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let base = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] in
  let ren = base @ [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let args = ren @ [`xs:A list`;`d:num->A`] in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] in
  use (ISPECL args LH_RESTORED_CONNECTED) THEN DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS) THEN
  use (ISPECL args LH_RESTORED_OUTPUT) THEN DISCH_THEN(LABEL_TAC "output") THEN
  use (ISPECL args LH_COMPARISON_INPUTS) THEN DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (map (fun i -> el i (CONJUNCTS th)) [0;1;3])) THEN
  use (ISPECL ren LH_COMPARISON_LIVE) THEN DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC [CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]) THEN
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
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`exp:lh_item list`;`m:num`;`r:num->num`;`cap:num`;
    `wide:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`;`z:num`] LH_CHOSEN_TRACE) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`u:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`r:num->num`;`rho:num->num`;`cap:num`;
    `wide:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`d:num->A`;`lh_row_index vs z`;
    `lh_results (lh_row_ctor vs z)`;
    `lh_fields (EL (lh_row_tag vs z) (lh_ctors (EL (lh_row_index vs z) wide)))`;
    `lh_row_shapes vs z`;`(result:num->lh_term list) z`;`lh_row_range vs`;
    `rows:num->lh_slot list`;`lh_row_index vs`;`result:num->lh_term list`;`node:A->(A->A)->A`;
    `c:num#A list->A`;`z:num`;`j:num`] LH_ROW_SECTIONS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; ASSUME `APPEND e (lh_permit r (lh_headers m wide)) = exp`] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_MESON_TAC[LH_LIVE]; ASM_MESON_TAC[LH_AGREES]; ASM_MESON_TAC[LH_AGREES; LH_VOCAB_APPEND; SUBSET];
      ASM_MESON_TAC[LH_CHECK_FAMILIES];
      EXPAND_TAC "rows" THEN EXPAND_TAC "result" THEN EXPAND_TAC "pick" THEN
      REWRITE_TAC[o_THM] THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(X_CHOOSE_THEN `level:num->num` (LABEL_TAC "lev"))] THEN
  EXISTS_TAC `level:num->num` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "lev" (MP_TAC o SPECL [`s:A`;`f:A->A`;`ls:A list`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REMOVE_THEN "output" (MP_TAC o SPECL [`s:A`;`f:A->A`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN ASM_REWRITE_TAC[LH_WRITTEN_AT; LH_WRITTEN_CASE] THEN
    MESON_TAC[];
    ASM_MESON_TAC[LENGTH_MAP]]);;
