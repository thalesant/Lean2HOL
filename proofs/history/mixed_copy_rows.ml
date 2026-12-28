(* The same earlier field list provides a rule enabled at the mixed
   truth set. Later generated truth on the copies is not a hypothesis. *)
let LH_MIXED_PAIR = prove
 (`!k:num->A->bool v0 x vs0 rows0 result0 C0 l0 v d vs rows result C l
     fs ps X P e wide qs us.
    let cs0 = lh_row_range vs0 and cs = lh_row_range vs in
    let old = lh_truth_rules k v0 x cs0 rows0 (lh_row_index vs0) result0 in
    let sys = lh_truth_rules k v d cs rows (lh_row_index vs) result in
    let copy = \i. ~(i < LENGTH (fs:lh_family list)) in
    let Z = lh_mix copy X P in
    oc_sizes k /\ 0 < l0 /\ (!j. j IN cs0 ==> lh_layout k v0 l0 x (rows0 j)) /\
    lh_predicate_presentation k v0 x cs0 rows0 (lh_row_index vs0) result0 (lh_generated old) C0 /\
    0 < l /\ (!j. j IN cs ==> lh_layout k v l d (rows j)) /\
    lh_predicate_presentation k v d cs rows (lh_row_index vs) result Z C /\
    (!p z fields b.
        z IN cs0 /\ C0 p z fields /\ copy b /\
        lh_catalogue_prefix e wide vs b = lh_sub (lh_feed lh_var qs)
          (lh_inst (lh_actuals us) (lh_catalogue_call vs0 (FST p)))
        ==> b < LENGTH wide /\ lh_row_at vs0 (FST p) z (lh_row_tag vs0 z) /\
            ?z'. z' IN cs /\ lh_row_at vs b z' (lh_row_tag vs0 z) /\
               lh_row_ctor vs z' = lh_special_ctor ps us qs (lh_row_ctor vs0 z) /\
               C (b,SND p) z' fields)
    ==> !w b.
        let p = lh_out old w and z = lh_row_number k w in
        lh_applicable old w /\ copy b /\
        lh_catalogue_prefix e wide vs b = lh_sub (lh_feed lh_var qs)
          (lh_inst (lh_actuals us) (lh_catalogue_call vs0 (FST p)))
        ==> b < LENGTH wide /\ z IN cs0 /\ lh_row_at vs0 (FST p) z (lh_row_tag vs0 z) /\
          ?fields z'.
            let t = lh_field_tuple k (rows z') fields in
            let w' = lh_pair k (lh_nat k z') t in
            C0 p z fields /\ lh_match_given k (rows0 z) (SND (lh_unpair k w)) fields /\
            lh_field_tuple k (rows0 z) fields = SND (lh_unpair k w) /\
            z' IN cs /\ lh_row_at vs b z' (lh_row_tag vs0 z) /\
            lh_row_ctor vs z' = lh_special_ctor ps us qs (lh_row_ctor vs0 z) /\
            C (b,SND p) z' fields /\ lh_row_number k w' = z' /\ SND (lh_unpair k w') = t /\
            t IN lh_choices k v d (rows z') /\ lh_enabled sys w' /\
            lh_out sys w' = (b,SND p) /\ lh_needs sys w' Z`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let k = `k:num->A->bool` in
  let old = [k;`v0:(num->A)->lh_term->A`;`x:num->A`;`lh_row_range vs0`;
    `rows0:num->lh_slot list`;`lh_row_index vs0`;`result0:num->lh_term list`] in
  let fresh = [k;`v:(num->A)->lh_term->A`;`d:num->A`;`lh_row_range vs`;
    `rows:num->lh_slot list`;`lh_row_index vs`;`result:num->lh_term list`] in
  MP_TAC(ISPECL (old @ [`C0:num#A list->num->A list->bool`;`l0:num`;`w:A`])
     LH_APPLIED_FIELDS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  let p = `lh_out (lh_truth_rules (k:num->A->bool) v0 x (lh_row_range vs0)
                         rows0 (lh_row_index vs0) result0) w` in
  FIRST_ASSUM(MP_TAC o ISPECL [p;`lh_row_number (k:num->A->bool) w`;`ys:A list`;`b:num`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY EXISTS_TAC [`ys:A list`;`z':num`] THEN
  MP_TAC(ISPECL (fresh @ [`lh_mix (\i. ~(i < LENGTH (fs:lh_family list))) X (P:num#A list->bool)`;
    `C:num#A list->num->A list->bool`;`l:num`;`z':num`;mk_pair(`b:num`,mk_comb(`SND:num#A list->A list`,p));`ys:A list`])
    LH_FIELDS_APPLY) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let LH_MIXED_COPY_ROWS = prove
 (`!k:num->A->bool raw next limit xs a ys m r cap fs ks hits wide vs packs out q roots bundles zs d
       gs us qs ks0 hits0 wide0 vs0 packs0 q0 roots0 bundles0 x.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let r0 = lh_select_levels old a (MAP (lh_leval r) us) and n = LENGTH us in
    let c = lh_select_cap old a and pars = lh_pars (HD gs) in
    let u0 = lh_comparison_table k y old n r0 c gs wide0 pars (lh_height (HD gs)) vs0 ks0 q0 in
    let exp0 = APPEND old (lh_permit r0 (lh_headers n wide0)) and ev0 = lh_eval k y r0 in
    let pick0 = lh_pick_row old exp0 n r0 c wide0 pars (lh_height (HD gs)) vs0 in
    let rows0 = FST o lh_at_row vs0 pick0 and result0 = SND o lh_at_row vs0 pick0 in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) and ev = lh_eval k w r in
    let pick = lh_pick_row e exp m r cap wide ps h vs in
    let rows = FST o lh_at_row vs pick and result = SND o lh_at_row vs pick in
    let cs0 = lh_row_range vs0 and cs = lh_row_range vs in
    let prev = lh_truth_rules k ev0 x cs0 rows0 (lh_row_index vs0) result0 in
    let sys = lh_truth_rules k ev d cs rows (lh_row_index vs) result in
    let C0 = lh_written_at k u0 r0 x wide0 vs0 and C = lh_written_at k u r d wide vs in
    let copy = \i. ~(i < LENGTH fs) and pub = lh_public_code k u r d vs in
    let X = lh_generated sys DIFF lh_copy_mask copy in
    let P = {z | lh_index_domain k w r d wide z /\ copy (FST z) /\ lh_star k IN lh_el k (pub z)} in
    let Z = lh_mix copy X P in
    lh_prefix_ready k raw handler limit l /\ lh_ctor_data k w e /\ lh_ctor_data k y old /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\t. lh_star k) ps zs d /\ MEM (lh_nested gs us qs) ks /\
    FST a = lh_inductives n gs ks0 hits0 wide0 vs0 packs0 /\
    list_of_seq r0 n = MAP (lh_leval r) us /\
    lh_install old n r0 c gs ks0 hits0 wide0 vs0 packs0 (APPEND old (FST (SND a))) /\
    lh_renaming old n gs pars ks0 hits0 wide0 q0 roots0 bundles0 /\
    lh_walk_fields k y r0 (\t. lh_star k) pars (MAP (lh_eval k v r d) qs) x /\
    (!i. i < LENGTH qs ==> lh_eval k v r d (lh_feed lh_var qs i) = x i) /\
    lh_leval r h = 0 /\ (!j. j IN cs0 ==> lh_layout k ev0 (SUC c) x (rows0 j)) /\
    lh_predicate_presentation k ev0 x cs0 rows0 (lh_row_index vs0) result0 (lh_generated prev) C0
    ==> !witness b.
        let p = lh_out prev witness and z = lh_row_number k witness in
        lh_applicable prev witness /\ copy b /\
        lh_catalogue_prefix e wide vs b = lh_sub (lh_feed lh_var qs)
          (lh_inst (lh_actuals us) (lh_catalogue_call vs0 (FST p)))
        ==> b < LENGTH wide /\ z IN cs0 /\ lh_row_at vs0 (FST p) z (lh_row_tag vs0 z) /\
          ?fields z'.
            let t = lh_field_tuple k (rows z') fields in
            let w' = lh_pair k (lh_nat k z') t in
            C0 p z fields /\ lh_match_given k (rows0 z) (SND (lh_unpair k witness)) fields /\
            lh_field_tuple k (rows0 z) fields = SND (lh_unpair k witness) /\
            z' IN cs /\ lh_row_at vs b z' (lh_row_tag vs0 z) /\
            lh_row_ctor vs z' = lh_special_ctor ps us qs (lh_row_ctor vs0 z) /\
            C (b,SND p) z' fields /\ lh_row_number k w' = z' /\ SND (lh_unpair k w') = t /\
            t IN lh_choices k ev d (rows z') /\ lh_enabled sys w' /\
            lh_out sys w' = (b,SND p) /\ lh_needs sys w' Z`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_WRITTEN)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;
    `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) (APPEND xs (CONS a ys))`;
    `lh_record_run [] (APPEND xs (CONS a ys))`;`m:num`;`r:num->num`;`cap:num`;
    `fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;
    `packs:lh_pack list`;`out:lh_item list`;`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`;`zs:A list`;`d:num->A`] LH_INSTALLED_PRESENTATION) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_MIXED_PAIR) THEN
  MAP_EVERY EXISTS_TAC [`SUC (lh_select_cap (lh_record_run [] xs) a)`;`SUC cap`] THEN
  REWRITE_TAC[ETA_AX; LT_0] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
