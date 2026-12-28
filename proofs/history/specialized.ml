(* Use the same renaming as the discovery and the constructor expansion.
   Keep roots and bundles so later field comparisons use that very witness. *)
let LH_RENAMING = new_definition
 `lh_renaming e m fs ps keys hits wide q roots bundles <=>
    let s = MAP lh_name fs and p = (lh_formals m,LENGTH ps) in
    lh_discovery e s p q fs ps keys hits /\
    ALL2 (lh_expand_fam e s p q I) fs roots /\
    ALL2 (\key bs. ALL2 (lh_expand_fam e s p q (q key)) (lh_bundle ps key) bs)
          keys bundles /\
    wide = APPEND roots (lh_concat_map I bundles)`;;

let LH_RENAMING_EXISTS = prove
 (`!e m r cap fs ps h keys hits wide vs.
    lh_expansion e m r cap fs ps h keys hits wide vs
    ==> ?q roots bundles. lh_renaming e m fs ps keys hits wide q roots bundles`,
  REWRITE_TAC[LH_EXPANSION; LH_RENAMING; LET_DEF; LET_END_DEF] THEN MESON_TAC[]);;

let LH_RENAMING_ORDER = prove
 (`!e m fs ps keys hits wide q roots bundles.
    lh_renaming e m fs ps keys hits wide q roots bundles
    ==> MAP lh_front wide = APPEND (MAP lh_front fs)
          (MAP (lh_private_front ps) (lh_concat_map (lh_sibling_list q) keys))`,
  REWRITE_TAC[LH_RENAMING; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_FRONT_ORDER THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`MAP lh_name fs`;`lh_formals m,LENGTH (ps:lh_entry list)`] THEN
  ASM_REWRITE_TAC[]);;

let LH_PRIVATE_VALUE = prove
 (`!k:num->A->bool v e m r cap fs ps h ks hits wide vs q links c us qs f.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    oc_sizes k /\ lh_live k e v /\ lh_live k sigs v /\
    lh_check_families e m r cap wide ps h /\ lh_derives e m r cap (lh_ctx ps) /\
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    MAP lh_front wide = APPEND (MAP lh_front fs) (MAP (lh_private_front ps) links) /\
    links = lh_concat_map (lh_sibling_list q) ks /\ MEM (c,us,qs,f) links
    ==> lh_k52 sigs m r cap ps us qs f /\
        lh_special_value k v r ps us qs f IN
          lh_el k (lh_eval k v r (\j. lh_star k) (lh_header (lh_special ps us qs f))) /\
        (!xs d. lh_walk_fields k v r (\j. lh_star k) ps xs d ==>
          lh_run_args k (lh_special_value k v r ps us qs f) xs =
          lh_eval k v r d (lh_call (lh_name f) us qs))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (c,us,qs,f) (lh_concat_map (lh_sibling_list q) ks)` MP_TAC THENL
   [ASM_MESON_TAC[]; REWRITE_TAC[LH_PRIVATE_AT] THEN STRIP_TAC] THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`gs:lh_family list`;`us:lh_level list`;
    `qs:lh_term list`;`f:lh_family`] LH_EXPANSION_GUARDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SPECIAL_PREFIX) THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`APPEND e (lh_permit r (lh_headers m fs))`;`m:num`;`cap:num`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_LIVE]; ASM_MESON_TAC[LH_LIVE];
    ASM_MESON_TAC[LH_CHECK_FAMILIES]; ASM_MESON_TAC[LH_PRIVATE_BINDERS]]);;
