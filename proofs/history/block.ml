let LH_BLOCK_ITEMS = new_definition
 `lh_block_items m fs vs packs =
   APPEND (lh_skeleton m fs vs) (lh_concat_map (lh_publish vs) packs)`;;

let LH_INSTALL_SPLIT = prove
 (`!e m r cap fs ks hits wide vs packs items.
    lh_install e m r cap fs ks hits wide vs packs (APPEND e items) ==>
    items = lh_block_items m fs vs packs /\
    lh_check_families e m r cap fs (lh_pars (HD fs)) (lh_height (HD fs)) /\
    lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs) /\
    ALL (lh_pack_ok (APPEND e (lh_permit r (lh_skeleton m fs vs)))
        (APPEND e (lh_permit r (lh_headers m wide))) m r cap
        (lh_pars (HD fs)) (lh_height (HD fs)) wide vs) packs`,
  REWRITE_TAC[LH_INSTALL; LET_DEF; LET_END_DEF; GSYM LH_SKELETON; LH_SKELETON_PERMIT] THEN
  REWRITE_TAC[LH_BLOCK_ITEMS; GSYM APPEND_ASSOC; APPEND_LCANCEL] THEN MESON_TAC[]);;

let LH_FRESH_BLOCK = prove
 (`!e m fs vs packs. lh_fresh e (lh_names fs) /\
    lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs)
    ==> lh_fresh_batch e (lh_block_items m fs vs packs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (SPECL [`e:lh_item list`;`m:num`;`fs:lh_family list`;
       `vs:lh_view list`] LH_SKELETON_FRESH)) THEN
  REWRITE_TAC[LH_FRESH_BATCH; LH_BLOCK_ITEMS; MEM_APPEND; LH_MEM_FLAT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_FRESH; MEM_APPEND; LH_MEM_FLAT]) THEN
  REWRITE_TAC[LH_FRESH_ONE] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_PACK_NAME];
    ASM_MESON_TAC[LH_PUBLISH_SHAPE; distinctness "lh_item"];
    ASM_MESON_TAC[LH_PUBLISH_SHAPE; distinctness "lh_item"];
    ASM_MESON_TAC[LH_PUBLISH_SHAPE; distinctness "lh_item"]]);;

let LH_READ_BLOCK = prove
 (`!e m r cap fs ps h vs packs exp wide.
    lh_prepared e /\ lh_check_families e m r cap fs ps h /\
    ALL (lh_pack_ok (APPEND e (lh_permit r (lh_skeleton m fs vs)))
       exp m r cap ps h wide vs) packs
    ==> lh_read_batch e (lh_block_items m fs vs packs) r`,
  REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `ps:lh_entry list`;`h:lh_level`;`vs:lh_view list`] LH_SKELETON_READ) THEN
  ASM_REWRITE_TAC[LH_READ_BATCH] THEN STRIP_TAC THEN
  REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_MEM_FLAT] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_LAYER_READ THEN
    EXISTS_TAC `lh_skeleton m fs vs` THEN CONJ_TAC THENL
     [REWRITE_TAC[LH_INCLUDES; MEM_APPEND] THEN MESON_TAC[];
      ASM_MESON_TAC[LH_SKELETON_SCOPE; LH_PACK_KEY]];
    REWRITE_TAC[LH_SKELETON_ITEMS; distinctness "lh_item"] THEN
    MESON_TAC[LH_PUBLISH_SHAPE; distinctness "lh_item"]]);;

let LH_BLOCK_SUPPORT = prove
 (`!e m r cap fs ks hits wide vs packs items.
     lh_prepared e /\ lh_install e m r cap fs ks hits wide vs packs (APPEND e items)
     ==> lh_fresh_batch e items /\ lh_read_batch e items r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP LH_INSTALL_SPLIT) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_FRESH_BLOCK THEN ASM_MESON_TAC[LH_CHECK_FAMILIES];
    MATCH_MP_TAC LH_READ_BLOCK THEN
    MAP_EVERY EXISTS_TAC [`cap:num`;`lh_pars (HD fs)`;`lh_height (HD fs)`;
      `APPEND e (lh_permit r (lh_headers m wide))`;`wide:lh_family list`] THEN
    ASM_REWRITE_TAC[]]);;
