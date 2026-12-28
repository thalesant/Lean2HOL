let LH_WR_ROW = new_definition
 `lh_wr_row e n r cap ps vs v peers k row <=>
    let p = lh_derives e n r cap and ss = lh_row_shapes vs k in
    let g = APPEND (lh_shared ps vs v)
              (lh_tren (\i. lh_width vs + i) (lh_fields (lh_row_ctor vs k))) in
    (!j. MEM j (lh_children ss) ==>
       let bs = lh_inputs (EL j ss) in
       ALL (\z. ?a. z = lh_assume a /\ lh_absent peers a) bs /\
       lh_wr_domains r cap p g (lh_tren (lh_insert_prefix (lh_width vs) (LENGTH ss) j) bs)) /\
    ?rhs. row = (FST (EL k (lh_rows vs)),lh_cname (lh_row_ctor vs k),k,ss,rhs) /\
          p (lh_eq g (lh_row_body (lh_formals n) vs peers k) rhs
               (lh_method_result vs k (lh_width vs) 0))`;;

let LH_WR_INPUTS = prove
 (`!es peers. ALL (\z. ?a. z = lh_assume a /\ lh_absent peers a) es
     ==> lh_absent peers (lh_close es (lh_sort_tm lh_zero))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; LH_CLOSE; ITLIST; LH_ABSENT] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_BIND; LH_ABSENT] THEN
  ASM_MESON_TAC[LH_CLOSE]);;

let LH_WR_ROW_CHECK = prove
 (`!e n r cap ps vs v peers k row. lh_wr_row e n r cap ps vs v peers k row
    ==> lh_compare_original_row e n r cap ps vs v peers k row`,
  REWRITE_TAC[LH_WR_ROW; LH_COMPARE_ORIGINAL_ROW; LH_CHILD_CONTEXTS;
              LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[LH_WR_UNDER] THEN
  STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP LH_EQ_SUPPORT) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_MESON_TAC[LH_WR_CONTEXT; LH_WR_INPUTS]);;

(* This is a one-way projection of source evidence. In particular no
   converse licensing arbitrary bodies on the basis of type alone. *)
let LH_WR_PACK = new_recursive_definition (let _,_,th = assoc "lh_pack" (!inductive_type_store) in th)
 `!e exp m r cap ps h wide vs n v peers tys rows.
    lh_submitted_pack e exp m r cap ps h wide vs (lh_peers n v peers tys rows) <=>
      m <= n /\ lh_lscope n v /\ lh_wr_elim exp m r cap wide h v /\
      LENGTH peers = LENGTH vs /\ lh_fresh e peers /\
      ALL2 (lh_wr_sig ps vs v r cap (lh_derives e n r cap)) (lh_enum vs) tys /\
      ALL2 (lh_wr_row (APPEND e (lh_permit r (lh_generated_sigs n ps vs v peers)))
              n r cap ps vs v peers) (lh_enum (lh_rows vs)) rows`;;

let LH_EXEC_PACK = new_recursive_definition (let _,_,th = assoc "lh_pack" (!inductive_type_store) in th)
 `!vs n v peers tys rows. lh_canonical_pack vs (lh_peers n v peers tys rows) =
    lh_peers n v peers tys (MAP (lh_generated_row n vs peers) (lh_enum (lh_rows vs)))`;;

let LH_WR_PUBLIC = prove
 (`!a vs. lh_publish vs (lh_canonical_pack vs a) = lh_publish vs a /\
           lh_peer_names (lh_canonical_pack vs a) = lh_peer_names a`,
  MATCH_MP_TAC LH_PACK_INDUCT THEN REWRITE_TAC[LH_EXEC_PACK; LH_PUBLISH; LH_PEER_NAMES]);;

let LH_WR_COMPARISONS = prove
 (`!cap top. cap <= top ==>
    !e n r ps vs v peers tys rows.
     ALL2 (lh_wr_sig ps vs v r cap (lh_derives e n r cap)) (lh_enum vs) tys /\
     ALL2 (lh_wr_row (APPEND e (lh_permit r (lh_generated_sigs n ps vs v peers)))
              n r cap ps vs v peers) (lh_enum (lh_rows vs)) rows
     ==> ALL2 (lh_stored_sig ps vs v r top (lh_derives e n r top)) (lh_enum vs) tys /\
         ALL2 (lh_compare_original_row (APPEND e (lh_permit r (lh_generated_sigs n ps vs v peers)))
              n r top ps vs v peers) (lh_enum (lh_rows vs)) rows`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC MONO_AND THEN
  CONJ_TAC THEN MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM] LH_WR_ALL2) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP LH_WR_STORED_SIG);
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP LH_WR_COMPARE_ORIGINAL_ROW)] THEN
  ASM_SIMP_TAC[LH_WR_SIG_CHECK; LH_WR_ROW_CHECK]);;

let LH_SOURCE_STORED = prove
 (`!a e exp m r cap ps h wide vs.
    lh_submitted_pack e exp m r cap ps h wide vs a
    ==> lh_publish vs (lh_canonical_pack vs a) = lh_publish vs a /\
        lh_peer_names (lh_canonical_pack vs a) = lh_peer_names a /\
        lh_wr_event (\top. lh_pack_ok e exp m r top ps h wide vs (lh_canonical_pack vs a))`,
  MATCH_MP_TAC LH_PACK_INDUCT THEN REWRITE_TAC[LH_WR_PUBLIC; LH_WR_PACK; LH_EXEC_PACK] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `v:lh_level`; `peers:num list`;
    `tys:(lh_entry list#lh_term)list`; `rows:(num#num#num#lh_shape list#lh_term)list`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_SOURCE_SINGLETON) THEN
  REWRITE_TAC[LH_WR_EVENT] THEN STRIP_TAC THEN EXISTS_TAC `b:num` THEN
  X_GEN_TAC `top:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `top:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`cap:num`; `top:num`] LH_WR_COMPARISONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL
    [`e:lh_item list`; `n:num`; `r:num->num`; `ps:lh_entry list`; `vs:lh_view list`;
     `v:lh_level`; `peers:num list`; `tys:(lh_entry list#lh_term)list`;
     `rows:(num#num#num#lh_shape list#lh_term)list`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF; LH_PUBLISH; LH_PEER_NAMES]
    LH_PROJECT_PACK) THEN
  EXISTS_TAC `rows:(num#num#num#lh_shape list#lh_term)list` THEN ASM_REWRITE_TAC[]);;
