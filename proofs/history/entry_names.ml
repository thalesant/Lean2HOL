(* Collect the public names reserving an observation instruction.
   Headers are reserved along with constructors. An arithmetic builtin
   may publish a body, but its non-quotient role is not a second writer. *)
let LH_ENTRY_NAMES = new_recursive_definition LH_ITEM_RECURSION
 `(!c m t. lh_entry_names (lh_sig c m t) = []) /\
  (!c m t. lh_entry_names (lh_delta c m t) = [c]) /\
  (!m fs nr. lh_entry_names (lh_block m fs nr) = lh_names fs) /\
  (!n v vs peers rows. lh_entry_names (lh_group n v vs peers rows) = peers) /\
  (!op c. lh_entry_names (lh_roleof op c) =
     if op = lh_r_mk \/ op = lh_r_qind \/ op = lh_r_qlift then [c] else []) /\
  (!c ns. lh_entry_names (lh_checked c ns) = []) /\
  (lh_entry_names lh_templates = [])`;;

let LH_FLAT_APPEND = prove
 (`!xs:A list ys f:A->B list. lh_concat_map f (APPEND xs ys) =
    APPEND (lh_concat_map f xs) (lh_concat_map f ys)`,
  REWRITE_TAC[LH_CONCAT_MAP] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; ITLIST; APPEND_ASSOC]);;

let LH_FLAT_VOID = prove
 (`!xs:A list f:A->B list.
    (!x. MEM x xs ==> f x = []) ==> lh_concat_map f xs = []`,
  REWRITE_TAC[LH_CONCAT_MAP] THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; ITLIST] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN `(f:A->B list) h = []` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ASM_REWRITE_TAC[APPEND] THEN ASM_MESON_TAC[]]);;

let LH_FLAT_CONS = prove
 (`!h:A t f:A->B list.
    lh_concat_map f (CONS h t) = APPEND (f h) (lh_concat_map f t)`,
  REWRITE_TAC[LH_CONCAT_MAP; ITLIST]);;

let LH_FLAT_UNIQUE = prove
 (`!xs:A list f:A->B list.
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map f xs)
    ==> !a b c. MEM a xs /\ MEM b xs /\ MEM c (f a) /\ MEM c (f b) ==> a = b`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THEN GEN_TAC THEN
  ONCE_REWRITE_TAC[LH_FLAT_CONS] THEN
  REWRITE_TAC[PAIRWISE_APPEND; LH_MEM_FLAT] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[]);;

let LH_FLAT_PIECE = prove
 (`!xs:A list f:A->B list.
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map f xs)
    ==> !a. MEM a xs ==> PAIRWISE (\x y. ~(x = y)) (f a)`,
  REWRITE_TAC[LH_CONCAT_MAP] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MEM; ITLIST; PAIRWISE_APPEND] THEN ASM_MESON_TAC[]);;

let LH_FLAT_PUBLISH = prove
 (`!vs packs.
    lh_concat_map lh_entry_names (lh_concat_map (lh_publish vs) packs) =
    lh_concat_map lh_peer_names packs`,
  SUBGOAL_THEN `!p vs. lh_concat_map lh_entry_names (lh_publish vs p) = lh_peer_names p`
    ASSUME_TAC THENL
   [MATCH_MP_TAC LH_PACK_INDUCT THEN REWRITE_TAC[LH_PUBLISH; LH_FLAT_APPEND; LH_PEER_NAMES] THEN
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `!n peers tys. lh_concat_map lh_entry_names (lh_stored_sigs n peers tys) = []` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC LH_FLAT_VOID THEN REWRITE_TAC[LH_STORED_SIGS; MEM_MAP] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_ENTRY_NAMES];
      ASM_REWRITE_TAC[APPEND; LH_FLAT_CONS; LH_ENTRY_NAMES] THEN
      REWRITE_TAC[APPEND; LH_CONCAT_MAP; ITLIST; LH_ENTRY_NAMES; APPEND_NIL]];
    GEN_TAC THEN LIST_INDUCT_TAC THEN
    ASM_REWRITE_TAC[LH_FLAT_CONS; LH_FLAT_APPEND] THEN
    REWRITE_TAC[LH_CONCAT_MAP; ITLIST]]);;

let LH_FLAT_SKELETON = prove
 (`!m fs vs. lh_concat_map lh_entry_names (lh_skeleton m fs vs) = lh_names fs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_SKELETON; LH_FLAT_APPEND] THEN
  SUBGOAL_THEN `lh_concat_map lh_entry_names (lh_headers m fs) = [] /\
                lh_concat_map lh_entry_names (lh_con_sigs m fs) = []`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LH_FLAT_VOID THEN
    REWRITE_TAC[LH_HEADERS; LH_CON_SIGS; LH_MEM_FLAT; MEM_MAP] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_ENTRY_NAMES];
    ASM_REWRITE_TAC[APPEND; LH_FLAT_CONS; LH_ENTRY_NAMES] THEN
    REWRITE_TAC[LH_CONCAT_MAP; ITLIST; APPEND_NIL]]);;

let LH_BLOCK_ENTRY_NAMES = prove
 (`!e m r cap fs ks hits wide vs packs items.
    lh_install e m r cap fs ks hits wide vs packs (APPEND e items) ==>
    lh_fresh e (lh_concat_map lh_entry_names items)`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP LH_INSTALL_SPLIT) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [LH_CHECK_FAMILIES]) THEN
  ASM_REWRITE_TAC[LH_BLOCK_ITEMS; LH_FLAT_APPEND; LH_FLAT_PUBLISH; LH_FLAT_SKELETON] THEN
  SUBGOAL_THEN `!c. MEM c (lh_names fs) ==>
     ?n t. MEM (lh_sig c n t) (lh_skeleton m fs vs)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`m:num`; `fs:lh_family list`; `vs:lh_view list`] LH_SKELETON_INDEX) THEN
    REWRITE_TAC[LH_INDEXED; LH_NAMED] THEN
    DISCH_THEN(MP_TAC o SPECL [`m:num`; `fs:lh_family list`; `lh_nonrec fs vs`] o CONJUNCT1) THEN
    REWRITE_TAC[LH_SKELETON; MEM_APPEND; MEM] THEN MESON_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[LH_FRESH; MEM_APPEND]) THEN
    REWRITE_TAC[LH_FRESH; PAIRWISE_APPEND; MEM_APPEND] THEN ASM_MESON_TAC[]]);;
