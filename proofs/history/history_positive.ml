let LH_DATA_RESTORE = prove
 (`!k:num->A->bool raw next limit history m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let handler = lh_with_roots k next and e = lh_record_run [] history in
    let w = lh_prefix_table k raw handler history in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let pub = lh_public_code k u r d vs in
    lh_prefix_ready k raw handler limit history /\
    (!j. LENGTH j < LENGTH history /\ lh_prefix_ready k raw handler limit j
         ==> lh_data_complete k (lh_prefix_table k raw handler j) (lh_record_run [] j)) /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ 0 < l
    ==> (!z. D z ==> lh_descriptor_code k w v e m r cap wide ps h vs d z = pub z) /\
    (!f js y. MEM f fs /\ lh_index_spine k (lh_eval k w r) d (lh_indices f) js /\
      lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
       ==> ?a. lh_local_laws k l (lh_family k (lh_name f) (list_of_seq r m) 0 l)
            xs js (lh_ctor_meanings k y r d f)
            (lh_run_args k (y (lh_global (lh_name f) (list_of_seq r m)) []) (APPEND xs js)) a)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE) THEN
  SUBGOAL_THEN `oc_sizes (k:num->A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PREFIX_READY]; ALL_TAC] THEN
  let more = [`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;
    `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] in
  MP_TAC(ISPECL ([`k:num->A->bool`;
    `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) history`;
    `lh_record_run [] history`] @ more) LH_FAMILY_TRANSFER) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL ([`k:num->A->bool`;`raw:lh_symbol->A`;
      `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
       lh_symbol->A list->A`;`limit:num`;`history:(lh_tx#lh_item list#(lh_item list)list)list`] @ more)
       LH_HISTORY_COPY_LAWS) THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MEM_EXISTS_EL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`;`js:A list`;`y:lh_symbol->A list->A`]) THEN
  ASM_REWRITE_TAC[LH_INDEX_DOMAIN; FST; SND] THEN ASM_MESON_TAC[]);;

(* Induct on the number of preceding records. The call to a strictly
   shorter prefix is instantiated only after recovering its owner. *)
let LH_DATA_STEP = prove
 (`!k:num->A->bool raw next limit history.
    let handler = lh_with_roots k next in
    lh_prefix_ready k raw handler limit history /\
    (!j. LENGTH j < LENGTH history /\ lh_prefix_ready k raw handler limit j
         ==> lh_data_complete k (lh_prefix_table k raw handler j) (lh_record_run [] j))
    ==> lh_data_complete k (lh_prefix_table k raw handler history) (lh_record_run [] history)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [LH_DATA_COMPLETE] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_RENAMING_EXISTS o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  REWRITE_TAC[LH_DATA_AT; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
     `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
       lh_symbol->A list->A`;`limit:num`;`history:(lh_tx#lh_item list#(lh_item list)list)list`;
     `n:num`;`b:num->num`;`cap:num`;`fs:lh_family list`;`keys:lh_instance list`;
     `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
     `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
     `xs:A list`;`d:num->A`] LH_DATA_RESTORE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:lh_family`;`js:A list`;`w:lh_symbol->A list->A`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

let LH_HISTORY_POSITIVE = prove
 (`!k:num->A->bool raw next cap l.
    let handler = lh_with_roots k next in
    lh_prefix_ready k raw handler cap l
    ==> lh_data_complete k (lh_prefix_table k raw handler l) (lh_record_run [] l)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MAP_EVERY X_GEN_TAC [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
       lh_symbol->A list->A`;`cap:num`] THEN
  MATCH_MP_TAC(REWRITE_RULE[WF_IND; MEASURE]
    (ISPEC `LENGTH:(lh_tx#lh_item list#(lh_item list)list)list->num` WF_MEASURE)) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_DATA_STEP) THEN
  EXISTS_TAC `cap:num` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let LH_POSITIVE_RESTORED = prove
 (`!k:num->A->bool raw next limit history m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let handler = lh_with_roots k next and e = lh_record_run [] history in
    let w = lh_prefix_table k raw handler history in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let pub = lh_public_code k u r d vs in
    lh_prefix_ready k raw handler limit history /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ 0 < l
    ==> (!z. D z ==> lh_descriptor_code k w v e m r cap wide ps h vs d z = pub z) /\
    (!f js y. MEM f fs /\ lh_index_spine k (lh_eval k w r) d (lh_indices f) js /\
      lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
       ==> ?a. lh_local_laws k l (lh_family k (lh_name f) (list_of_seq r m) 0 l)
            xs js (lh_ctor_meanings k y r d f)
            (lh_run_args k (y (lh_global (lh_name f) (list_of_seq r m)) []) (APPEND xs js)) a)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
       lh_symbol->A list->A`;`limit:num`;`history:(lh_tx#lh_item list#(lh_item list)list)list`;
    `m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;
    `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] LH_DATA_RESTORE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL [MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_POSITIVE]; SIMP_TAC[]]);;
