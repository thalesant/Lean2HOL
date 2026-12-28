let LH_RESTORED_MOTIVES = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d y rho ls level.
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
    list_of_seq rho m = list_of_seq r m /\
    (!i. i < LENGTH vs ==>
       ?p. LENGTH p = i /\ (!h. h < i ==> EL h p = EL h ls) /\
           EL i ls IN lh_el k (lh_eval k y rho (lh_row_values d p) (lh_motive vs level i)))
    ==> (!z. D z ==> lh_el k (public z) = lh_fiber sys z /\
              !x. x IN lh_fiber sys z ==> lh_motive_code k ls z x IN lh_class k (lh_leval rho level)) /\
        (!s. s IN lh_shape_set k ev d (lh_row_range vs) rows ==>
             let z = lh_shape_index k ev d (lh_row_index vs) result s in
             D z /\ (!p. p IN lh_shape_ports k ev d rows s ==>
                          D (lh_shape_target k ev d rows s p)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let params = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] in
  MP_TAC(ISPECL (params @ [`y:lh_symbol->A list->A`;`rho:num->num`;`ls:A list`;
    `level:lh_level`]) LH_PACK_MOTIVES) THEN
  MP_TAC(ISPECL params LH_RESTORED_CONNECTED) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(fun th ->
      let eq = MATCH_MP (SPEC `z:num#A list` th)
        (ASSUME `lh_index_domain (k:num->A->bool) w r d wide z`) in
      SUBST1_TAC (SYM eq)) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_MESON_TAC[]];
    GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `s:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC THEN ASM_SIMP_TAC[]]]);;

let LH_SELECTED_SHARED = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs s n l peers tys rows q roots bundles i.
    let r = lh_select_levels e a (list_of_seq s n) in
    let b = lh_select_levels e a (list_of_seq r m) and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    let out = APPEND e (lh_permit r (lh_skeleton m fs vs)) in
    let tab = lh_comparison_table k w e m b cap fs wide ps h vs ks q in
    let sh = lh_shared ps vs l and p = lh_derives out n r cap in
    let maj = lh_major_tel (EL i vs) (lh_width vs) and pair = EL i tys in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_backs e a s /\
    lh_ctor_data k w e /\ lh_prior_uses k w e /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_agrees (lh_vocab e) w (next e w a) /\
    MEM (lh_peers n l peers tys rows) packs /\
    (!f. MEM f fs ==> lh_owner_laws k w v m b ps h f) /\
    i < LENGTH vs /\ lh_renaming e m fs ps ks hits wide q roots bundles /\
    (!xs d z. lh_walk_fields k w b (\j. lh_star k) ps xs d /\ lh_index_domain k w b d wide z ==>
       lh_descriptor_code k w v e m b cap wide ps h vs d z = lh_public_code k tab b d vs z)
    ==> ?ds ts. FST pair = APPEND ds ts /\ lh_align r cap p [] sh ds /\
      lh_align r cap p sh maj ts /\ LENGTH ds = LENGTH sh /\
      !u. lh_fits k y r ds u ==>
      let args = REVERSE (list_of_seq u (LENGTH ds)) and start = \j. lh_star k in
      ?xs ls d. args = APPEND xs ls /\ LENGTH xs = LENGTH ps /\
        lh_walk_fields k w b start ps xs d /\ d = lh_row_values start xs /\
        lh_fits k y r sh (lh_row_values d ls) /\
        (!j. j < LENGTH sh ==> lh_row_values d ls j = u j) /\ LENGTH ls = lh_width vs /\
        (!i. i < LENGTH vs ==>
           ?p. LENGTH p = i /\ (!h. h < i ==> EL h p = EL h ls) /\
               EL i ls IN lh_el k (lh_eval k y r (lh_row_values d p) (lh_motive vs l i))) /\
        (!j. j < LENGTH (lh_rows vs) ==>
           ?p. LENGTH p = LENGTH vs + j /\
               (!h. h < LENGTH vs + j ==> EL h p = EL h ls) /\
               EL (LENGTH vs + j) ls IN lh_el k (lh_eval k y r (lh_row_values d p) (lh_method vs j))) /\
        let exp = APPEND e (lh_permit b (lh_headers m wide)) in
        let pick = lh_pick_row e exp m b cap wide ps h vs and ev = lh_eval k w b in
        let fields = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
        let node = lh_compiled_node k w e m b cap wide ps h vs d in
        let sys = lh_compact_rules k ev d (lh_row_range vs) fields (lh_row_index vs) result node in
        let D = lh_index_domain k w b d wide and public = lh_public_code k tab b d vs in
        (!z. D z ==> lh_el k (public z) = lh_fiber sys z /\
              !x. x IN lh_fiber sys z ==> lh_motive_code k ls z x IN lh_class k (lh_leval r l)) /\
        (!s. s IN lh_shape_set k ev d (lh_row_range vs) fields ==>
             let z = lh_shape_index k ev d (lh_row_index vs) result s in
             D z /\ (!p. p IN lh_shape_ports k ev d fields s ==>
                          D (lh_shape_target k ev d fields s p)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let e = `e:lh_item list` and a = `a:lh_tx#lh_item list#(lh_item list)list` in
  let tx = [`m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] in
  let pack = [`n:num`;`l:lh_level`;`peers:num list`;`tys:((lh_entry list)#lh_term)list`;
    `rows:(num#num#num#lh_shape list#lh_term)list`] in
  let inputs = [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    e;`w:lh_symbol->A list->A`;a] @ tx in
  let use th = MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  use (ISPECL (inputs @ [`s:num->num`] @ pack) LH_PACK_SKELETON) THEN
  use (SPECL [e;a;`s:num->num`;`m:num`;`n:num`] LH_SELECT_RESTRICT) THEN
  use (ISPECL (inputs @ [`lh_select_levels e a (list_of_seq s n)`]) LH_BASE_TABLE) THEN
  ABBREV_TAC `r = lh_select_levels e a (list_of_seq s n)` THEN
  ABBREV_TAC `b = lh_select_levels e a (list_of_seq r m)` THEN
  ABBREV_TAC `cap = lh_select_cap e a` THEN
  ABBREV_TAC `y = lh_advance (k:num->A->bool) raw (lh_with_roots k (lh_with_ctors k next)) e w a` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[LH_LIVE] (ASSUME `lh_live (k:num->A->bool) e w`))) THEN
  ASSUME_TAC(SYM(ASSUME `list_of_seq (b:num->num) m = list_of_seq r m`)) THEN
  MP_TAC(ISPECL ([`k:num->A->bool`;`w:lh_symbol->A list->A`;`y:lh_symbol->A list->A`;e;
    `APPEND e (lh_permit r (lh_skeleton m fs vs))`;`APPEND e (lh_permit r (lh_headers m wide))`;
    `m:num`;`n:num`;`b:num->num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`lh_height (HD fs)`;
    `wide:lh_family list`;`vs:lh_view list`] @ tl pack @ [`i:num`]) LH_PACK_SHARED) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC [`ds:lh_entry list`;`ts:lh_entry list`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `lh_fits (k:num->A->bool) y r ds u`) o SPEC `u:num->A`) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;e;`m:num`;`b:num->num`;`cap:num`;
    `fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `vs:lh_view list`;`packs:lh_pack list`;`APPEND e (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`;`q:lh_instance->num->num`;
    `roots:lh_family list`;`bundles:(lh_family list)list`;`xs:A list`;`d:num->A`;
    `y:lh_symbol->A list->A`;`r:num->num`;`ls:A list`;`l:lh_level`] LH_RESTORED_MOTIVES) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `xs:A list` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`xs:A list`;`ls:A list`;`d:num->A`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
