(* The temporary public scope for comparing peers has the checked
   constructors, the block record, and no current peers. *)
let LH_SKELETON = new_definition
 `lh_skeleton m fs vs = APPEND (lh_headers m fs)
      (APPEND (lh_con_sigs m fs) [lh_block m fs (lh_nonrec fs vs)])`;;

let LH_SKELETON_PERMIT = prove
 (`!e r m fs vs.
    APPEND (APPEND e (lh_skeleton m fs vs))
        (lh_grants r (APPEND (lh_headers m fs) (lh_con_sigs m fs))) =
    APPEND e (lh_permit r (lh_skeleton m fs vs))`,
  REWRITE_TAC[LH_PERMIT; LH_SKELETON; APPEND_ASSOC; LH_GRANTS; ITLIST_APPEND; ITLIST;
      LH_GRANT; APPEND]);;

let LH_SKELETON_ITEMS = prove
 (`!m fs vs t. MEM t (lh_skeleton m fs vs) <=>
    (?f. MEM f fs /\ t = lh_sig (lh_name f) m (lh_header f)) \/
    (?f c. MEM f fs /\ MEM c (lh_ctors f) /\ t = lh_sig (lh_cname c) m (lh_con_type m f c)) \/
    t = lh_block m fs (lh_nonrec fs vs)`,
  REWRITE_TAC[LH_SKELETON; LH_HEADERS; LH_CON_SIGS; MEM_APPEND; MEM_MAP; LH_MEM_FLAT; MEM]
  THEN MESON_TAC[]);;

let LH_SKELETON_FRESH = prove
 (`!e m fs vs. lh_fresh e (lh_names fs) ==> lh_fresh_batch e (lh_skeleton m fs vs)`,
  REWRITE_TAC[LH_FRESH_BATCH; LH_SKELETON_ITEMS; LH_FRESH_ONE; LH_FRESH;
    LH_NAMES; MEM_APPEND; MEM_MAP; LH_MEM_FLAT; distinctness "lh_item"; injectivity "lh_item"] THEN
  MESON_TAC[]);;

let LH_SKELETON_REGISTER = prove
 (`!e m r fs vs. lh_register e /\ lh_fresh e (lh_names fs)
    ==> lh_register (APPEND e (lh_permit r (lh_skeleton m fs vs)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP LH_FRESH_LISTED th)) THEN
  SUBGOAL_THEN `!f. lh_listed (APPEND e (lh_permit r (lh_skeleton m fs vs))) f <=>
                     lh_listed e f \/ MEM f fs` ASSUME_TAC THENL
   [REWRITE_TAC[LH_LISTED; LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM; LH_SKELETON_ITEMS;
      distinctness "lh_item"; injectivity "lh_item"] THEN MESON_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[LH_REGISTER; GSYM ALL_MEM; LH_NOMINAL]) THEN
    ASM_REWRITE_TAC[LH_REGISTER; LH_NOMINAL; GSYM ALL_MEM] THEN
    REWRITE_TAC[LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM; LH_SKELETON_ITEMS;
      distinctness "lh_item"; injectivity "lh_item"] THEN
    REPEAT CONJ_TAC THEN ASM_MESON_TAC[]]);;

let LH_SKELETON_READ = prove
 (`!e m r cap fs ps h vs. lh_prepared e /\ lh_check_families e m r cap fs ps h
     ==> lh_read_batch e (lh_skeleton m fs vs) r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_CHECK_FAMILIES]) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_includes (lh_headers m fs) (lh_skeleton m fs vs)` ASSUME_TAC THENL
   [REWRITE_TAC[LH_INCLUDES; LH_SKELETON; MEM_APPEND] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_READ_BATCH; LH_SKELETON_ITEMS; distinctness "lh_item"; injectivity "lh_item"] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_LAYER_READ THEN
  EXISTS_TAC `lh_headers m fs` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
     `ps:lh_entry list`;`h:lh_level`] LH_HEADER_KEYS) THEN
    ASM_REWRITE_TAC[LH_READ_BATCH; LH_HEADERS; MEM_MAP; injectivity "lh_item"] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC LH_CTOR_KEYS THEN
    MAP_EVERY EXISTS_TAC [`cap:num`;`fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`] THEN
    ASM_MESON_TAC[LH_HEADER_SCOPE]]);;

let LH_SKELETON_SCOPE = prove
 (`!e m r cap fs ps h vs. lh_prepared e /\ lh_check_families e m r cap fs ps h
     ==> lh_prepared (APPEND e (lh_permit r (lh_skeleton m fs vs)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_PREPARE_LAYER THEN
  ASM_MESON_TAC[LH_SKELETON_FRESH; LH_SKELETON_READ; LH_SKELETON_REGISTER;
    LH_PREPARED; LH_CHECK_FAMILIES]);;
