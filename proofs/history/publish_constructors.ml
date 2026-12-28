(* Continue after the headers. Supply the constructor at its selected
   base tuple, and the field reader at every index of a new family. *)
let LH_CTOR_ENTRY = new_definition
 `lh_ctor_entry (k:num->A->bool) e w a z t <=>
    ?m fs ks hits wide vs packs f j ns.
      FST a = lh_inductives m fs ks hits wide vs packs /\
      MEM f fs /\ j < LENGTH (lh_ctors f) /\
      z = lh_global (lh_cname (EL j (lh_ctors f))) ns /\
      MEM (lh_checked (lh_cname (EL j (lh_ctors f))) ns) (lh_contribution a) /\
      (let b = lh_select_levels e a ns and h = lh_height (HD fs) in
       let v = lh_root_table k w e m b (lh_select_cap e a) fs wide (lh_pars (HD fs)) h vs in
       t = (\xs:A list. lh_constructor k v m b h f j (EL j (lh_ctors f))))`;;

let LH_FIELD_ENTRY = new_definition
 `lh_field_entry (a:lh_tx#lh_item list#(lh_item list)list) z i <=>
    ?m fs ks hits wide vs packs f.
      FST a = lh_inductives m fs ks hits wide vs packs /\ MEM f fs /\
      z = lh_projection (lh_name f) i`;;

let LH_WITH_CTORS = new_definition
 `lh_with_ctors (k:num->A->bool) next e w a z =
    if ?t. lh_ctor_entry k e w a z t then @t. lh_ctor_entry k e w a z t
    else if ?i. lh_field_entry a z i then
      (\xs. lh_select_field k (@i. lh_field_entry a z i) (HD xs))
    else next e w a z`;;

let LH_ADVANCE_FIELD = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs f i x.
    FST a = lh_inductives m fs ks hits wide vs packs /\ MEM f fs
    ==> lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a
          (lh_projection (lh_name f) i) [x] = lh_select_field k i x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_ADVANCE; LH_DECIDE; LH_WITH_ROOTS; LH_ROOT_ENTRY; LH_WITH_CTORS;
    LH_CTOR_ENTRY; LH_FIELD_ENTRY; distinctness "lh_symbol"; injectivity "lh_tx";
    injectivity "lh_symbol"] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN ASM_REWRITE_TAC[HD; SELECT_REFL] THEN
  SUBGOAL_THEN `?g. MEM g fs /\ lh_name f = lh_name g` ASSUME_TAC THENL
   [EXISTS_TAC `f:lh_family` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!j:num. (?g. MEM g fs /\ lh_name f = lh_name g /\ i = j) <=> j = i`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[SELECT_REFL; HD]]);;

let LH_ADVANCE_CTOR = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs f j ns.
    let b = lh_select_levels e a ns and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b (lh_select_cap e a) fs wide (lh_pars (HD fs)) h vs in
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_fresh e (lh_names fs) /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\
    MEM (lh_checked (lh_cname (EL j (lh_ctors f))) ns) (lh_contribution a)
    ==> lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a
          (lh_global (lh_cname (EL j (lh_ctors f))) ns) [] =
        lh_constructor k v m b h f j (EL j (lh_ctors f))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~MEM (lh_cname (EL j (lh_ctors f))) (MAP lh_name fs)` ASSUME_TAC THENL
   [REWRITE_TAC[MEM_MAP] THEN ASM_MESON_TAC[LH_NO_CTOR_ALIAS; MEM_EL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_ADVANCE; LH_DECIDE; LH_WITH_ROOTS; LH_ROOT_ENTRY; LH_WITH_CTORS;
    LH_CTOR_ENTRY; LET_DEF; LET_END_DEF; injectivity "lh_tx"; injectivity "lh_symbol"] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [W(fun (_,g) -> SUBGOAL_THEN (mk_exists(dest_abs(rand(find_term is_select g))))
       (MP_TAC o SELECT_RULE)) THENL
     [EXISTS_TAC `\xs:A list. lh_constructor (k:num->A->bool)
         (lh_root_table k w e m (lh_select_levels e a ns) (lh_select_cap e a)
           fs wide (lh_pars (HD fs)) (lh_height (HD fs)) vs)
         m (lh_select_levels e a ns) (lh_height (HD fs)) f j (EL j (lh_ctors f))` THEN
      MAP_EVERY EXISTS_TAC [`f:lh_family`;`j:num`] THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `g:lh_family` (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)) THEN
      MP_TAC(SPECL [`e:lh_item list`;`fs:lh_family list`;`f:lh_family`;`j:num`;
        `g:lh_family`;`i:num`] LH_CTOR_POSITION) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
    DISCH_THEN(MP_TAC o SPEC `f:lh_family`) THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[]]);;

let LH_ADVANCE_CTOR_OLD = prove
 (`!k:num->A->bool raw next e w a m fs ks hits wide vs packs.
    FST a = lh_inductives m fs ks hits wide vs packs /\ lh_prepared e /\
    lh_fresh e (lh_names fs) /\ lh_agrees (lh_vocab e) w (next e w a)
    ==> lh_agrees (lh_vocab e) w
         (lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c. MEM c (lh_names fs) ==>
      (!ns. ~(lh_global c ns IN lh_vocab e)) /\
      (!j. ~(lh_projection c j IN lh_vocab e))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_VOCAB_NAMED; LH_NAMED; LH_FRESH]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_ADVANCE; LH_DECIDE; LH_WITH_ROOTS; LH_WITH_CTORS;
    LH_ROOT_ENTRY; LH_FIELD_ENTRY; LH_CTOR_ENTRY; injectivity "lh_tx"; LH_AGREES] THEN
  GEN_TAC THEN DISCH_TAC THEN CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
  REPEAT COND_CASES_TAC THENL
   [FIRST_X_ASSUM STRIP_ASSUME_TAC THEN ASM_MESON_TAC[LH_NAMES; MEM_APPEND];
    FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN `MEM (lh_cname (EL j (lh_ctors f))) (lh_names fs)` ASSUME_TAC THENL
     [REWRITE_TAC[LH_NAMES; MEM_APPEND; LH_MEM_FLAT; MEM_MAP] THEN
      DISJ2_TAC THEN EXISTS_TAC `f:lh_family` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `EL j (lh_ctors f)` THEN ASM_SIMP_TAC[MEM_EL];
      ASM_MESON_TAC[]];
    FIRST_X_ASSUM STRIP_ASSUME_TAC THEN ASM_MESON_TAC[LH_NAMES; MEM_APPEND; MEM_MAP];
    ASM_MESON_TAC[LH_AGREES]]);;

let LH_ISSUED_SUPPORT = prove
 (`!e a b m fs.
    (!f. MEM f fs ==> MEM (lh_checked (lh_name f) (list_of_seq b m)) (lh_contribution a))
    ==> lh_vocab (APPEND e (lh_permit b (lh_headers m fs))) SUBSET
        lh_vocab (lh_record_out e a)`,
  REWRITE_TAC[SUBSET; LH_OUT_CONTRIBUTION] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LH_HEADER_VOCAB) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[LH_VOCAB_APPEND; SUBSET];
    REWRITE_TAC[LH_VOCAB; IN_ELIM_THM; MEM_APPEND] THEN DISJ1_TAC THEN ASM_MESON_TAC[]]);;

let LH_PUBLISHED_SITE = prove
 (`!k:num->A->bool raw next limit e w a m fs ks hits wide vs packs f j c qs ds js ns.
    let b = lh_select_levels e a ns and cap = lh_select_cap e a in
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m b cap fs wide ps h vs in
    let y = lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\ EL j (lh_ctors f) = lh_con c qs ds js /\
    MEM (lh_checked c ns) (lh_record_out e a) /\
    lh_owner_laws k w v m b ps h f
    ==> lh_ctor_site k w v y e m b cap fs ps h f j c qs ds js /\
        lh_vocab (APPEND e (lh_permit b (lh_headers m fs))) SUBSET lh_vocab (lh_record_out e a) /\
        list_of_seq b m = ns /\
        y (lh_global c ns) [] = lh_constructor k v m b h f j (lh_con c qs ds js) /\
        (!i t. MEM (lh_sig c i t) (lh_record_out e a) ==> i = m /\ t = lh_con_type m f (lh_con c qs ds js)) /\
        (!i t. MEM (lh_sig (lh_name f) i t) (lh_record_out e a) ==> i = m /\ t = lh_header f)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_LIVE]) THEN
  let core = [`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `vs:lh_view list`;`packs:lh_pack list`] in
  let block = [`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    `e:lh_item list`;`w:lh_symbol->A list->A`] @ tl core in
  MP_TAC(SPECL (`limit:num`::core @ [`f:lh_family`;`EL j (lh_ctors f)`;`ns:num list`])
    LH_RECORD_CTOR_KEY) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MEM_EL; LH_CNAME]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_CNAME] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_INSTALL_SPLIT) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [LH_CHECK_FAMILIES]) THEN
  MP_TAC(ISPECL block LH_ADVANCE_CTOR_OLD) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL (block @ [`f:lh_family`;`j:num`;`ns:num list`]) LH_ADVANCE_CTOR) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_CNAME] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LH_CTOR_SITE; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ROOT_LIVE];
      ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ROOT_LIVE];
      MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RECORDED_ROOT) THEN
      MAP_EVERY EXISTS_TAC [`raw:lh_symbol->A`;`lh_with_ctors (k:num->A->bool) next`;
        `ks:lh_instance list`;`hits:lh_hit list`;`packs:lh_pack list`] THEN
      ASM_REWRITE_TAC[LH_AGREES]];
    MATCH_MP_TAC LH_ISSUED_SUPPORT THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]]);;

let LH_PUBLISH_CTOR = prove
 (`!k:num->A->bool raw next limit e w a m fs ks hits wide vs packs f j.
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\
    (!ns. MEM (lh_checked (lh_cname (EL j (lh_ctors f))) ns) (lh_record_out e a) ==>
      let b = lh_select_levels e a ns and cap = lh_select_cap e a in
      let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
      let v = lh_root_table k w e m b cap fs wide ps h vs in
      lh_owner_laws k w v m b ps h f)
    ==> lh_keeps_ctor k (lh_advance k raw (lh_with_roots k (lh_with_ctors k next)) e w a)
          (lh_record_out e a) f j`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_KEEPS_CTOR] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `ns:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ns:num list`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `EL j (lh_ctors f)` (cases "lh_ctor")) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (X_CHOOSE_THEN `qs:lh_entry list`
    (X_CHOOSE_THEN `ds:lh_entry list` (X_CHOOSE_THEN `js:lh_term list` ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;
    `lh_root_table (k:num->A->bool) w e m (lh_select_levels e a ns) (lh_select_cap e a)
      fs wide (lh_pars (HD fs)) (lh_height (HD fs)) vs`;`e:lh_item list`;`m:num`;
    `lh_select_levels e a ns`;`lh_select_cap e a`;`fs:lh_family list`;
    `lh_pars (HD fs)`;`lh_height (HD fs)`;`c:num`;`qs:lh_entry list`;
    `ds:lh_entry list`;`js:lh_term list`] THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PUBLISHED_SITE) THEN
  MAP_EVERY EXISTS_TAC [`limit:num`;`ks:lh_instance list`;`hits:lh_hit list`;`packs:lh_pack list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_CNAME]);;

(* Discharge the owner premise separately at every granted tuple.
   A single record can have both zero and positive instances. *)
let LH_SIMPLE_PUBLISH_CTOR = prove
 (`!k:num->A->bool raw next limit history a m fs ks hits wide vs packs f j.
    let handler = lh_with_roots k (lh_with_ctors k next) in
    let e = lh_record_run [] history and w = lh_prefix_table k raw handler history in
    lh_prefix_ready k raw handler limit history /\ lh_step_check lh_catalog limit e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\
    lh_agrees (lh_vocab e) w (next e w a) /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\
    (!ns. MEM (lh_checked (lh_cname (EL j (lh_ctors f))) ns) (lh_record_out e a) /\
          lh_leval (lh_select_levels e a ns) (lh_height (HD fs)) = 0 ==> ks = [])
    ==> lh_keeps_ctor k (lh_advance k raw handler e w a) (lh_record_out e a) f j`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_LIVE]) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PUBLISH_CTOR) THEN
  MAP_EVERY EXISTS_TAC [`limit:num`;`m:num`;`fs:lh_family list`;`ks:lh_instance list`;
    `hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `ns:num list` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`limit:num`;`lh_record_run [] history`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `m:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `vs:lh_view list`;`packs:lh_pack list`;`f:lh_family`;`EL j (lh_ctors f)`;`ns:num list`]
    LH_RECORD_CTOR_KEY) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [ASM_SIMP_TAC[MEM_EL]; STRIP_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SIMPLE_OWNER_LAWS) THEN
  MAP_EVERY EXISTS_TAC [`limit:num`;`lh_select_cap (lh_record_run [] history) a`;
    `ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;
    `packs:lh_pack list`;`APPEND (lh_record_run [] history) (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`] THEN
  ASM_REWRITE_TAC[LH_AGREES] THEN ASM_MESON_TAC[]);;
