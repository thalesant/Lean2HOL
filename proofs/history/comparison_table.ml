let LH_ALIAS_HITS = prove
 (`!k:num->A->bool u e m r ps fs q ks hits d.
    let p = (lh_formals m,LENGTH ps) in
    lh_discovery e (MAP lh_name fs) p q fs ps ks hits /\
    (!gs us qs f. MEM (lh_nested gs us qs) ks /\ MEM f gs ==>
      lh_eval k u r d
        (lh_call (q (lh_nested gs us qs) (lh_name f)) (lh_formals m) (lh_vars (LENGTH ps) 0)) =
      lh_eval k u r d (lh_call (lh_name f) us qs))
    ==> ALL (lh_hit_value k u r d p q) hits`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_HIT_VALUE_AT THEN EXISTS_TAC `ps:lh_entry list` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_DISCOVERED]; ALL_TAC] THEN
  REWRITE_TAC[FST; SND] THEN REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_DISCOVERED o
     CONJ (ASSUME `lh_discovery e (MAP lh_name fs) (lh_formals m,LENGTH ps) q fs ps ks hits`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_HIT_KEY]) THEN
  MP_TAC(SPECL [`e:lh_item list`;`MAP lh_name fs`;`lh_formals m,LENGTH (ps:lh_entry list)`;
    `q:lh_instance->num->num`;`fs:lh_family list`;`ps:lh_entry list`;`ks:lh_instance list`;
    `hits:lh_hit list`;`fs':lh_family list`;`us:lh_level list`;`qs:lh_term list`;
    `f:num`;`n:num`;`xs:lh_term list`] LH_HIT_OWNER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let LH_COMPARISON_TABLE = new_definition
 `lh_comparison_table (k:num->A->bool) w e m r cap fs wide ps h vs ks q =
    lh_alias_table k (lh_root_table k w e m r cap fs wide ps h vs)
                   m r ps (lh_concat_map (lh_sibling_list q) ks)`;;

let LH_COMPARISON_LIVE = prove
 (`!k:num->A->bool w e m r cap fs ks hits wide vs packs out q roots bundles.
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    oc_sizes k /\ lh_live k e w /\ lh_indexed e /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs ps ks hits wide q roots bundles
    ==> let v = lh_root_table k w e m r cap fs wide ps h vs in
        let u = lh_comparison_table k w e m r cap fs wide ps h vs ks q in
        lh_agrees (lh_vocab (APPEND e (lh_permit r (lh_headers m fs)))) v u /\
        lh_live k (APPEND e (lh_permit r (lh_headers m wide))) u /\
        (!xs d. lh_walk_fields k w r (\j. lh_star k) ps xs d ==>
          ALL (lh_hit_value k u r d (lh_formals m,LENGTH ps) q) hits /\
          (!gs us qs f. MEM (lh_nested gs us qs) ks /\ MEM f gs ==>
            lh_eval k u r d (lh_call (q (lh_nested gs us qs) (lh_name f))
              (lh_formals m) (lh_vars (LENGTH ps) 0)) =
            lh_eval k u r d (lh_call (lh_name f) us qs)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_COMPARISON_TABLE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_BLOCK_CONTEXT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_RENAMING_ORDER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] LH_ROOT_LIVE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ABBREV_TAC `ps = lh_pars (HD fs)` THEN ABBREV_TAC `h = lh_height (HD fs)` THEN
  ABBREV_TAC `v = lh_root_table (k:num->A->bool) w e m r cap fs wide ps h vs` THEN
  ABBREV_TAC `links = lh_concat_map (lh_sibling_list q) ks` THEN
  ABBREV_TAC `sigs = APPEND e (lh_permit r (lh_headers m fs))` THEN
  SUBGOAL_THEN `lh_live (k:num->A->bool) e v /\ lh_prepared sigs /\
    lh_fresh e (lh_names wide)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL [ASM_MESON_TAC[LH_LIVE_AGREE]; ASM_MESON_TAC[LH_LIVE]; ASM_MESON_TAC[LH_CHECK_FAMILIES]]; ALL_TAC] THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`wide:lh_family list`;
    `fs:lh_family list`;`ps:lh_entry list`;`links:(num#lh_level list#lh_term list#lh_family)list`]
    LH_PRIVATE_FRESH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_agrees (lh_vocab sigs) v (lh_alias_table (k:num->A->bool) v m r ps links)`
  ASSUME_TAC THENL [MATCH_MP_TAC LH_ALIAS_AGREES THEN ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;
    `ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;`vs:lh_view list`;
    `q:lh_instance->num->num`;`links:(num#lh_level list#lh_term list#lh_family)list`] LH_PRIVATE_VALUE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN(LABEL_TAC "prefix") THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ALIAS_LIVE) THEN
    MAP_EVERY EXISTS_TAC [`v:lh_symbol->A list->A`;`cap:num`;`fs:lh_family list`;
      `ps:lh_entry list`;`h:lh_level`;`links:(num#lh_level list#lh_term list#lh_family)list`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "prefix" (MP_TAC o SPECL [`c:num`;`us:lh_level list`;`qs:lh_term list`;`f:lh_family`]) THEN
    ASM_SIMP_TAC[LH_ALIAS_KEY] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (TAUT `(b ==> a) /\ b ==> a /\ b`) THEN CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ALIAS_HITS) THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`fs:lh_family list`;`ks:lh_instance list`] THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RENAMING]); ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM ((q:lh_instance->num->num) (lh_nested gs us qs) (lh_name f),us,qs,f) links` ASSUME_TAC THENL
   [EXPAND_TAC "links" THEN REWRITE_TAC[LH_PRIVATE_AT] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ALIAS_CALL) THEN
  MAP_EVERY EXISTS_TAC [`sigs:lh_item list`;`cap:num`;`xs:A list`] THEN
  SUBGOAL_THEN `lh_walk_fields (k:num->A->bool) v r (\j. lh_star k) ps xs d` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_WALK_AGREE THEN
    MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;`cap:num`;`[]:lh_entry list`] THEN
    ASM_REWRITE_TAC[APPEND] THEN ASM_MESON_TAC[LH_LIVE];
    ASM_MESON_TAC[]]);;
