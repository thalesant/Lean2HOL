(* Retain the original comparison separately. Use the canonical row in
   the executable pack, with the original signature left untouched. *)
let LH_CANONICAL_ROW_DATA = new_definition
 `lh_generated_row n vs peers k =
    (FST (EL k (lh_rows vs)),lh_cname (lh_row_ctor vs k),k,lh_row_shapes vs k,
     lh_row_body (lh_formals n) vs peers k)`;;

let LH_CHILD_CONTEXTS = new_definition
 `lh_child_contexts r cap p g vs peers k <=>
    let ss = lh_row_shapes vs k in
    !j. MEM j (lh_children ss) ==>
      let es = lh_tren (lh_insert_prefix (lh_width vs) (LENGTH ss) j) (lh_inputs (EL j ss)) in
      lh_align r cap p g es es /\ p (lh_ctx (APPEND g es)) /\
      lh_absent peers (lh_close es (lh_sort_tm lh_zero))`;;

let LH_CHILD_SPINE = prove
 (`!r cap p g vs peers k n.
    let ss = lh_row_shapes vs k in
    lh_child_contexts r cap p g vs peers k
    ==> ALL2 (lh_answer_match r cap p g (lh_formals n) vs peers ss)
          (lh_children ss)
          (MAP (\j. lh_recur_call (lh_formals n) vs peers (LENGTH ss) j (EL j ss))
               (lh_children ss))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_CHILD_CONTEXTS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  POP_ASSUM MP_TAC THEN
  SPEC_TAC(`lh_children (lh_row_shapes vs k)`,`js:num list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;MAP;ALL2] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LH_ANSWER_MATCH;LH_RECUR_CALL;LET_DEF;LET_END_DEF] THEN
    EXISTS_TAC `lh_tren (lh_insert_prefix (lh_width vs) (LENGTH (lh_row_shapes vs k)) h)
                (lh_inputs (EL h (lh_row_shapes vs k)))` THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let LH_GENERATED_MATCH = prove
 (`!r cap p g vs peers k n.
    lh_child_contexts r cap p g vs peers k
    ==> lh_row_match r cap p g (lh_formals n) vs peers k
          (lh_generated_row n vs peers k) (lh_row_body (lh_formals n) vs peers k)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_CANONICAL_ROW_DATA;LH_ROW_MATCH;LH_ROW_BODY] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `MAP (\j. lh_recur_call (lh_formals n) vs peers (LENGTH (lh_row_shapes vs k))
                      j (EL j (lh_row_shapes vs k))) (lh_children (lh_row_shapes vs k))` THEN
  ASM_SIMP_TAC[REWRITE_RULE[LET_DEF;LET_END_DEF] LH_CHILD_SPINE]);;

let LH_COMPARE_ORIGINAL_ROW = new_definition
 `lh_compare_original_row e n r cap ps vs v peers k row <=>
    let p = lh_derives e n r cap in
    let g = APPEND (lh_shared ps vs v)
              (lh_tren (\i. lh_width vs + i) (lh_fields (lh_row_ctor vs k))) in
    lh_child_contexts r cap p g vs peers k /\
    ?rhs. row = (FST (EL k (lh_rows vs)),lh_cname (lh_row_ctor vs k),k,lh_row_shapes vs k,rhs) /\
          p (lh_eq g (lh_row_body (lh_formals n) vs peers k) rhs
               (lh_method_result vs k (lh_width vs) 0))`;;

let LH_PROJECT_CHECKED_ROW = prove
 (`!e n r cap ps vs v peers k row.
    lh_compare_original_row e n r cap ps vs v peers k row
    ==> lh_row_check e n r cap ps vs v peers k (lh_generated_row n vs peers k)`,
  REWRITE_TAC[LH_COMPARE_ORIGINAL_ROW;LH_ROW_CHECK;LET_DEF;LET_END_DEF;LH_HAS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun p ->
    ASSUME_TAC(CONJUNCT1(MATCH_MP LH_EQ_SUPPORT p)) THEN
    ASSUME_TAC(MATCH_MP LH_EQ_TRANS (CONJ p (MATCH_MP LH_EQ_SYM p)))) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `lh_row_body (lh_formals n) vs peers k` THEN
  ASM_SIMP_TAC[LH_GENERATED_MATCH]);;

let LH_PROJECT_ROWS = prove
 (`!js rows e n r cap ps vs v peers.
    ALL2 (lh_compare_original_row e n r cap ps vs v peers) js rows
    ==> ALL2 (lh_row_check e n r cap ps vs v peers) js (MAP (lh_generated_row n vs peers) js)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP;ALL2] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `rows:(num#num#num#lh_shape list#lh_term)list` list_CASES) THEN
  REWRITE_TAC[ALL2] THEN ASM_MESON_TAC[LH_PROJECT_CHECKED_ROW]);;

let LH_PROJECT_PACK = prove
 (`!e exp m r cap ps h wide vs n v peers tys originals.
    let normalized = MAP (lh_generated_row n vs peers) (lh_enum (lh_rows vs)) in
    m <= n /\ lh_lscope n v /\ lh_elim exp m r cap wide h v /\
    LENGTH peers = LENGTH vs /\ lh_fresh e peers /\
    ALL2 (lh_stored_sig ps vs v r cap (lh_derives e n r cap)) (lh_enum vs) tys /\
    ALL2 (lh_compare_original_row (APPEND e (lh_permit r (lh_generated_sigs n ps vs v peers)))
              n r cap ps vs v peers) (lh_enum (lh_rows vs)) originals
    ==> lh_pack_ok e exp m r cap ps h wide vs (lh_peers n v peers tys normalized) /\
        lh_publish vs (lh_peers n v peers tys normalized) =
        lh_publish vs (lh_peers n v peers tys originals) /\
        lh_peer_names (lh_peers n v peers tys normalized) =
        lh_peer_names (lh_peers n v peers tys originals)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;LH_PACK_OK;LH_PUBLISH;LH_PEER_NAMES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP LH_PROJECT_ROWS));;

let LH_GENERATED_TUPLE = prove
 (`!r s n ps vs l peers. list_of_seq r n = list_of_seq s n
    ==> lh_permit r (lh_generated_sigs n ps vs l peers) =
        lh_permit s (lh_generated_sigs n ps vs l peers)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_EQUAL_GRANTS THEN
  REWRITE_TAC[LH_GENERATED_SIGS;MEM_MAP] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_GRANT;LH_FORMAL_KEY]);;
