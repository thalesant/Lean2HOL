let LH_WR_PACKS = prove
 (`!packs vs. lh_concat_map (lh_publish vs) (MAP (lh_canonical_pack vs) packs) =
                lh_concat_map (lh_publish vs) packs /\
              lh_concat_map lh_peer_names (MAP (lh_canonical_pack vs) packs) =
                lh_concat_map lh_peer_names packs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_CONCAT_MAP; ITLIST; MAP; LH_WR_PUBLIC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_CONCAT_MAP]) THEN ASM_REWRITE_TAC[]);;

let LH_WR_PACK_BOUND = prove
 (`!packs e exp m r cap ps h wide vs.
     ALL (lh_submitted_pack e exp m r cap ps h wide vs) packs ==>
     lh_wr_event (\top. ALL (lh_pack_ok e exp m r top ps h wide vs)
                           (MAP (lh_canonical_pack vs) packs))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; ALL] THENL
   [REWRITE_TAC[LH_WR_EVENT]; REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC LH_WR_BOTH THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP LH_SOURCE_STORED) THEN SIMP_TAC[]]);;

let LH_WR_INSTALL = new_definition
 `lh_submitted_install e m r cap fs keys hits wide vs packs out <=>
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pub = APPEND e (APPEND (lh_headers m fs)
                 (APPEND (lh_con_sigs m fs) [lh_block m fs (lh_nonrec fs vs)])) in
    lh_check_families e m r cap fs ps h /\
    lh_expansion e m r cap fs ps h keys hits wide vs /\
    lh_check_families e m r cap wide ps h /\
    lh_positive e exp m r cap wide ps h vs /\
    ~(packs = []) /\ lh_fresh pub (lh_concat_map lh_peer_names packs) /\
    ALL (lh_submitted_pack (APPEND pub (lh_grants r (APPEND (lh_headers m fs) (lh_con_sigs m fs))))
                    exp m r cap ps h wide vs) packs /\
    out = APPEND pub (lh_concat_map (lh_publish vs) packs)`;;

let LH_WR_INSTALL_BOUND = prove
 (`!e m r cap fs keys hits wide vs packs out.
    lh_submitted_install e m r cap fs keys hits wide vs packs out ==>
    lh_wr_event (\top. lh_install e m r top fs keys hits wide vs
                                  (MAP (lh_canonical_pack vs) packs) out)`,
  REWRITE_TAC[LH_WR_INSTALL; LH_INSTALL; LET_DEF; LET_END_DEF; LH_WR_PACKS; MAP_EQ_NIL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_WR_PACK_BOUND) THEN
  REWRITE_TAC[LH_WR_EVENT] THEN STRIP_TAC THEN EXISTS_TAC `MAX cap b` THEN
  X_GEN_TAC `top:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `cap <= top /\ b <= top` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST (map (fun th -> MATCH_MP_TAC (MATCH_MP th (ASSUME `cap <= top`)))
    [LH_WR_CHECK_FAMILIES; LH_WR_EXPANSION; LH_WR_POSITIVE]) THEN
  FIRST_ASSUM ACCEPT_TAC);;

let LH_WR_TRANSACTION = new_recursive_definition LH_TX_RECURSION
 `(!catalog e r cap c n a b out.
    lh_submitted_tx catalog e r cap (lh_ordinary c n a b) out <=>
      lh_ordinary_ok e r cap c n a b /\
      out = APPEND e (CONS (lh_sig c n a) (lh_public_body c n b))) /\
  (!catalog e r cap n fs ks hits wide vs packs out.
    lh_submitted_tx catalog e r cap (lh_inductives n fs ks hits wide vs packs) out <=>
      lh_submitted_install e n r cap fs ks hits wide vs packs out) /\
  (!catalog e r cap ks cs out.
    lh_submitted_tx catalog e r cap (lh_designation ks cs) out <=>
      lh_designate e ks cs out) /\
  (!catalog e r cap k c n a b out.
    lh_submitted_tx catalog e r cap (lh_builtin k c n a b) out <=>
      lh_ordinary_ok e r cap c n a b /\ lh_prim_scheme e k n a /\
      (!i. ~MEM (lh_roleof k i) e) /\
      (b = lh_postulate \/ ?t. b = lh_open_def t /\ MEM k lh_ops /\ catalog e k c t) /\
      out = APPEND e (CONS (lh_sig c n a) (CONS (lh_roleof k c) (lh_public_body c n b))))`;;

let LH_EXEC_TX = new_recursive_definition LH_TX_RECURSION
 `(!c n a b. lh_canonical_tx (lh_ordinary c n a b) = lh_ordinary c n a b) /\
  (!m fs ks hits wide vs packs.
    lh_canonical_tx (lh_inductives m fs ks hits wide vs packs) =
      lh_inductives m fs ks hits wide vs (MAP (lh_canonical_pack vs) packs)) /\
  (!ks cs. lh_canonical_tx (lh_designation ks cs) = lh_designation ks cs) /\
  (!k c n a b. lh_canonical_tx (lh_builtin k c n a b) = lh_builtin k c n a b)`;;

let LH_WR_TRANSACTION_BOUND = prove
 (`!tx catalog e r cap out. lh_submitted_tx catalog e r cap tx out ==>
     lh_wr_event (\top. lh_transaction catalog e r top (lh_canonical_tx tx) out)`,
  MATCH_MP_TAC LH_TX_INDUCT THEN
  REWRITE_TAC[LH_WR_TRANSACTION; LH_EXEC_TX; LH_TRANSACTION] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [ALL_TAC; MATCH_ACCEPT_TAC LH_WR_INSTALL_BOUND;
    REWRITE_TAC[LH_WR_EVENT] THEN MESON_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[LH_WR_EVENT] THEN EXISTS_TAC `cap:num` THEN
  GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP LH_WR_ORDINARY_OK) THEN
  ASM_MESON_TAC[]);;
