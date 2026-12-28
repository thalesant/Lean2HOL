let LH_FRONT_NAMES = prove
 (`!wide fs ps links.
    MAP lh_front wide = APPEND (MAP lh_front fs) (MAP (lh_private_front ps) links)
    ==> MAP lh_name wide = APPEND (MAP lh_name fs) (MAP FST links)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM
    `MAP FST:(num#lh_entry list#lh_entry list#lh_level)list->num list`) THEN
  REWRITE_TAC[MAP_APPEND; GSYM MAP_o; o_DEF; LH_FRONT; LH_PRIVATE_FRONT;
    LET_DEF; LET_END_DEF; FST; ETA_AX]);;

let LH_PRIVATE_AT = prove
 (`!q keys c us qs f.
    MEM (c,us,qs,f) (lh_concat_map (lh_sibling_list q) keys) <=>
    ?gs. MEM (lh_nested gs us qs) keys /\ MEM f gs /\
         c = q (lh_nested gs us qs) (lh_name f)`,
  SUBGOAL_THEN `!key q c us qs f. MEM (c,us,qs,f) (lh_sibling_list q key) <=>
    ?gs. key = lh_nested gs us qs /\ MEM f gs /\ c = q (lh_nested gs us qs) (lh_name f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LH_KEY5_INDUCT THEN
    REWRITE_TAC[LH_PRIVATE_LIST; MEM_MAP; PAIR_EQ; injectivity "lh_instance"] THEN MESON_TAC[];
    ASM_REWRITE_TAC[LH_MEM_FLAT] THEN MESON_TAC[]]);;

let LH_PRIVATE_FRESH = prove
 (`!e m r wide fs ps links.
    lh_fresh e (lh_names wide) /\
    MAP lh_front wide = APPEND (MAP lh_front fs) (MAP (lh_private_front ps) links)
    ==> PAIRWISE (\i j. ~(i = j)) (MAP FST links) /\
        (!x. MEM x links ==> lh_fresh (APPEND e (lh_permit r (lh_headers m fs))) [FST x])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_FRONT_NAMES) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_FRESH]) THEN
  ASM_REWRITE_TAC[LH_NAMES; PAIRWISE_APPEND; MEM_APPEND; GSYM ALL_MEM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LH_FRESH_ONE; LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM;
    LH_HEADERS; MEM_MAP; injectivity "lh_item"; distinctness "lh_item"] THEN
  ASM_MESON_TAC[MEM_MAP]);;

let LH_PRIVATE_BINDERS = prove
 (`!e m r cap wide fs ps h links c us qs f.
    lh_check_families e m r cap wide ps h /\
    MAP lh_front wide = APPEND (MAP lh_front fs) (MAP (lh_private_front ps) links) /\
    MEM (c,us,qs,f) links
    ==> lh_binders (lh_indices (lh_special ps us qs f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (lh_private_front ps (c,us,qs,f)) (MAP lh_front wide)` MP_TAC THENL
   [ASM_REWRITE_TAC[MEM_APPEND] THEN DISJ2_TAC THEN REWRITE_TAC[MEM_MAP] THEN ASM_MESON_TAC[];
    REWRITE_TAC[MEM_MAP; LH_PRIVATE_FRONT; LET_DEF; LET_END_DEF; FST; SND; LH_FRONT; PAIR_EQ] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_CHECK_FAMILIES; GSYM ALL_MEM; LH_HEADER_OK; LET_DEF; LET_END_DEF]) THEN
    ASM_MESON_TAC[]]);;

let LH_FRONT_SIGNATURES = prove
 (`!wide fs ps links m c n a.
    MAP lh_front wide = APPEND (MAP lh_front fs) (MAP (lh_private_front ps) links) /\
    MEM (lh_sig c n a) (lh_headers m wide)
    ==> n = m /\ (MEM (lh_sig c m a) (lh_headers m fs) \/
        ?us qs f. MEM (c,us,qs,f) links /\ a = lh_header (lh_special ps us qs f))`,
  REWRITE_TAC[LH_HEADERS; MEM_MAP; injectivity "lh_item"] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `MEM (lh_front (x:lh_family))
       (APPEND (MAP lh_front fs) (MAP (lh_private_front ps) links))` MP_TAC THENL
   [ASM_MESON_TAC[MEM_MAP]; ALL_TAC] THEN
  REWRITE_TAC[MEM_APPEND; MEM_MAP; EXISTS_PAIR_THM; LH_PRIVATE_FRONT; LET_DEF; LET_END_DEF;
    LH_FRONT; FST; SND; PAIR_EQ; LH_HEADER] THEN
  SUBGOAL_THEN `!us qs f. lh_pars (lh_special ps us qs f) = ps` ASSUME_TAC THENL
   [REWRITE_TAC[LH_SPECIAL; LH_PARS]; ASM_MESON_TAC[]]);;
