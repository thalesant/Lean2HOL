let LH_NAMED = new_definition
 `lh_named e c <=> ?n t. MEM (lh_sig c n t) e`;;

let LH_INDEXED = new_definition
 `lh_indexed e <=>
    (!n fs nr c. MEM (lh_block n fs nr) e /\ MEM c (lh_names fs) ==> lh_named e c) /\
    (!n v vs peers rs c. MEM (lh_group n v vs peers rs) e /\ MEM c peers ==> lh_named e c)`;;

let LH_SKELETON_INDEX = prove
 (`!m fs vs. lh_indexed (lh_skeleton m fs vs)`,
  REWRITE_TAC[LH_INDEXED; LH_NAMED; LH_SKELETON_ITEMS; LH_NAMES; MEM_MAP; MEM_APPEND;
    LH_MEM_FLAT; distinctness "lh_item"; injectivity "lh_item"] THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let LH_PUBLISH_INDEX = prove
 (`!p vs. lh_indexed (lh_publish vs p)`,
  MATCH_MP_TAC LH_PACK_INDUCT THEN REWRITE_TAC[LH_INDEXED; LH_NAMED; LH_PUBLISH;
   LH_STORED_SIGS; MEM_APPEND; MEM_MAP; LH_MEM_ENUM; MEM; distinctness "lh_item";
   injectivity "lh_item"] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_MESON_TAC[MEM_EXISTS_EL]);;

let LH_INDEX_APPEND = prove
 (`!xs ys. lh_indexed xs /\ lh_indexed ys ==> lh_indexed (APPEND xs ys)`,
  REWRITE_TAC[LH_INDEXED; LH_NAMED; MEM_APPEND] THEN MESON_TAC[]);;

let LH_INDEX_FLAT = prove
 (`!xs f:A->lh_item list. (!x. lh_indexed (f x)) ==> lh_indexed (lh_concat_map f xs)`,
  REWRITE_TAC[LH_INDEXED; LH_NAMED; LH_MEM_FLAT] THEN MESON_TAC[]);;

let LH_INDEX_BLOCK = prove
 (`!m fs vs packs. lh_indexed (lh_block_items m fs vs packs)`,
  REWRITE_TAC[LH_BLOCK_ITEMS] THEN
  SIMP_TAC[LH_INDEX_APPEND; LH_SKELETON_INDEX; LH_INDEX_FLAT; LH_PUBLISH_INDEX]);;

let LH_DESIGNATION_NAMES = prove
 (`!e ks cs items. lh_indexed e /\ lh_designate e ks cs (APPEND e items)
    ==> (!k c. MEM (lh_roleof k c) items ==> lh_named e c) /\
        (!t. MEM t items ==> ?k c. t = lh_roleof k c)`,
  REWRITE_TAC[LH_DESIGNATE; APPEND_LCANCEL] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `!c. MEM c (lh_names fs) ==> lh_named e c` MP_TAC THENL
     [ASM_MESON_TAC[LH_INDEXED]; ALL_TAC] THEN
    UNDISCH_TAC `lh_base_data n fs ks cs` THEN
    REWRITE_TAC[LH_BASE_DATA] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[LH_NAMES; LH_CONCAT_MAP; ITLIST; MAP; LH_CTORS; LH_NAME; LH_CNAME;
      LH_NAT_ROLES; LH_BOOL_ROLES; APPEND; MEM; MAP2; injectivity "lh_item"] THEN MESON_TAC[];
    MESON_TAC[LH_ROLE_ITEMS]]);;

let LH_INDEX_MORE = prove
 (`!e items ss. lh_indexed e /\ lh_indexed items ==> lh_indexed (lh_batch_out e items ss)`,
  REWRITE_TAC[LH_INDEXED; LH_NAMED; LH_BATCH_MEM; distinctness "lh_item"] THEN
  MESON_TAC[]);;
