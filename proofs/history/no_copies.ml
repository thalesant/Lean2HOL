(* With an empty private key list the induction starts without any
   assumption about earlier families or a supplied renaming. *)
let LH_NO_COPIES = prove
 (`!e m fs ps hits wide q roots bundles.
    lh_renaming e m fs ps [] hits wide q roots bundles ==> LENGTH wide = LENGTH fs`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `LENGTH:(num#lh_entry list#lh_entry list#lh_level)list->num`
     o MATCH_MP LH_RENAMING_ORDER) THEN
  REWRITE_TAC[LH_CONCAT_MAP; ITLIST; MAP; APPEND_NIL; LENGTH_MAP]);;

let LH_RETAIN_UNNESTED = prove
 (`!k:num->A->bool w e m r cap fs hits wide vs packs out xs d.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let v = lh_root_table k w e m r cap fs wide ps h vs in
    let l = lh_leval r h and D = lh_index_domain k w r d wide in
    let b = lh_original_label k l r vs in
    let args = \i. MAP (lh_eval k v r d) (lh_fixed_args (EL i vs)) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs [] hits wide vs packs out /\
    lh_walk_fields k w r (\j. lh_star k) ps xs d /\ 0 < l
    ==> ?q roots bundles a.
         let u = lh_comparison_table k w e m r cap fs wide ps h vs [] q in
         let pub = lh_public_code k u r d vs in
         lh_renaming e m fs ps [] hits wide q roots bundles /\
         (!z. D z ==>
            lh_track k l (b (FST z)) (lh_original_desc k l b args z) (\n. a n z) (pub z) /\
            lh_written_steps k u r d wide l b a z /\
            lh_written_cases k u r d wide vs b pub a z)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_RENAMING_EXISTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_NO_COPIES) THEN
  MAP_EVERY EXISTS_TAC [`q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`[]:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`;
    `q:lh_instance->num->num`;`roots:lh_family list`;`bundles:(lh_family list)list`;
    `xs:A list`;`d:num->A`;`\n:num z:num#A list. lh_star (k:num->A->bool)`] LH_RETAIN_PUBLIC) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[LH_INDEX_DOMAIN] THEN ASM_MESON_TAC[NOT_LE]);;
