(* Export the earlier block's laws on its original syntax. Future
   tables need only agree on the scope of the public headers. *)
let LH_PUBLISHED_LAWS = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d t.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let b = lh_original_label k l r vs and pub = lh_public_code k u r d vs in
    let args = \i. MAP (lh_eval k v r d) (lh_fixed_args (EL i vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ 0 < l /\
    (!z. D z ==>
         lh_track k l (b (FST z)) (lh_original_desc k l b args z) (\n. t n z) (pub z) /\
         lh_written_steps k u r d wide l b t z /\
         lh_written_cases k u r d wide vs b pub t z)
    ==> (!i js y.
    i < LENGTH fs /\ lh_index_domain k w r d fs (i,js) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
       ==> ?a. lh_local_laws k l (lh_family k (lh_name (EL i fs)) (list_of_seq r m) 0 l)
            xs js (lh_ctor_meanings k y r d (EL i fs))
            (lh_run_args k (y (lh_global (lh_name (EL i fs)) (list_of_seq r m)) []) (APPEND xs js)) a)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`;`js:A list`;`y:lh_symbol->A list->A`] THEN STRIP_TAC THEN
  let params = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] in
  MP_TAC(ISPECL (params @ [`i:num`;`js:A list`;`y:lh_symbol->A list->A`]) LH_LATER_AT) THEN
  MP_TAC(ISPECL (params @ [`i:num`;`y:lh_symbol->A list->A`]) LH_LATER_MEANINGS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_WIDE_ORDER) THEN
  FIRST_ASSUM(fun a -> FIRST_ASSUM(fun b ->
    STRIP_ASSUME_TAC(MATCH_MP LH_ROOT_FRONT (CONJ a b)))) THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `u = lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q` THEN
  ABBREV_TAC `l = lh_leval r h` THEN
  ABBREV_TAC `b = lh_original_label (k:num->A->bool) l r vs` THEN
  ABBREV_TAC `pub = lh_public_code (k:num->A->bool) u r d vs` THEN
  ABBREV_TAC `args = \i. MAP (lh_eval (k:num->A->bool) v r d) (lh_fixed_args (EL i vs))` THEN
  EXISTS_TAC `\n. (t:num->num#A list->A) n (i,js)` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`u:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
    `wide:lh_family list`;`vs:lh_view list`;`l:num`;`b:num->A`;`args:num->A list`;
    `(i:num,js:A list)`;`pub:num#A list->A`;`t:num->num#A list->A`] LH_LOCAL_LAWS_EQ) THEN
  FIRST_X_ASSUM(fun th -> let z = SPEC `(i:num,js:A list)` th in
    if is_imp(concl z) then MP_TAC z else failwith "laws") THEN
  EXPAND_TAC "args" THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN ITAUT_TAC);;

let LH_FAMILY_TRANSFER = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let b = lh_original_label k l r vs and pub = lh_public_code k u r d vs in
    let args = \i. MAP (lh_eval k v r d) (lh_fixed_args (EL i vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_block_sources e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ 0 < l /\
    (!z. D z /\ LENGTH fs <= FST z ==>
         ?a. lh_local_laws k l (b (FST z)) (args (FST z)) (SND z)
           (lh_owner_meanings k u r d (EL (FST z) vs)) (pub z) a)
    ==> (!z. D z ==> lh_descriptor_code k w v e m r cap wide ps h vs d z = pub z) /\
    (!i js y.
    i < LENGTH fs /\ lh_index_domain k w r d fs (i,js) /\
    lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v y
       ==> ?a. lh_local_laws k l (lh_family k (lh_name (EL i fs)) (list_of_seq r m) 0 l)
            xs js (lh_ctor_meanings k y r d (EL i fs))
            (lh_run_args k (y (lh_global (lh_name (EL i fs)) (list_of_seq r m)) []) (APPEND xs js)) a)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let params = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`] in
  MP_TAC(ISPECL params LH_TRANSFER_COPIES) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN(X_CHOOSE_TAC `t:num->num#A list->A`) THEN
  MP_TAC(ISPECL (params @ [`t:num->num#A list->A`]) LH_RESTORE_PUBLIC) THEN
  MP_TAC(ISPECL (params @ [`t:num->num#A list->A`]) LH_RETAIN_PUBLIC) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN(X_CHOOSE_TAC `a:num->num#A list->A`) THEN
  DISCH_TAC THEN CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL (params @ [`a:num->num#A list->A`]) LH_PUBLISHED_LAWS) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF]);;
