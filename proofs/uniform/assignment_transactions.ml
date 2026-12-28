let LH_BELOW_COMPARISONS = prove
 (`!n r s. lh_agree_below n r s ==> !e cap ps vs v peers.
     lh_wr_sig ps vs v r cap (lh_derives e n r cap) =
     lh_wr_sig ps vs v s cap (lh_derives e n s cap) /\
     lh_wr_row e n r cap ps vs v peers = lh_wr_row e n s cap ps vs v peers`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(fun t ->
    REWRITE_TAC ([FUN_EQ_THM; LH_WR_SIG; LH_WR_PAIRS; LH_WR_DOMAINS; LH_WR_ROW] @
        lh_at_arity t)));;

let LH_ARITY_OF_PEERS = new_definition
 `lh_peer_arity a = @n. ?v ps ts rs. a = lh_peers n v ps ts rs`;;

let LH_PACK_LEVEL_COUNT = prove
 (`!n v ps ts rs. lh_peer_arity (lh_peers n v ps ts rs) = n`,
  REWRITE_TAC[LH_ARITY_OF_PEERS; injectivity "lh_pack"] THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN MESON_TAC[]);;

let LH_BELOW_PACK = prove
 (`!a m r s. lh_agree_below m r s /\ lh_agree_below (lh_peer_arity a) r s ==>
    !e exp cap ps h wide vs.
    (lh_submitted_pack e exp m r cap ps h wide vs a <=>
     lh_submitted_pack e exp m s cap ps h wide vs a)`,
  MATCH_MP_TAC LH_PACK_INDUCT THEN REWRITE_TAC[LH_PACK_LEVEL_COUNT] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "base") (LABEL_TAC "peer")) THEN
  REPEAT GEN_TAC THEN
  USE_THEN "base" (fun b -> USE_THEN "peer" (fun t ->
    REWRITE_TAC[LH_WR_PACK; LH_WR_ELIM; MATCH_MP LH_BELOW_FIELDS b;
                MATCH_MP LH_BELOW_LAYERS t; MATCH_MP LH_BELOW_COMPARISONS t])) THEN
  ASM_CASES_TAC `lh_lscope a0 a1` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "peer" (fun t -> ASM_SIMP_TAC[MATCH_MP LH_BELOW_LEVEL t]));;

let LH_BELOW_PACKS = prove
 (`!packs m r s. lh_agree_below m r s /\
    ALL (\a. lh_agree_below (lh_peer_arity a) r s) packs ==>
    !e exp cap ps h wide vs.
    (ALL (lh_submitted_pack e exp m r cap ps h wide vs) packs <=>
     ALL (lh_submitted_pack e exp m s cap ps h wide vs) packs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(fun ih -> REWRITE_TAC[MATCH_MP LH_BELOW_PACK (CONJ (CONJUNCT1 th) (CONJUNCT1 (CONJUNCT2 th)));
        MATCH_MP ih (CONJ (CONJUNCT1 th) (CONJUNCT2 (CONJUNCT2 th)))])));;

let LH_BELOW_INSTALL = prove
 (`!m r s packs. lh_agree_below m r s /\
    ALL (\a. lh_agree_below (lh_peer_arity a) r s) packs ==>
    !e cap fs keys hits wide vs out.
    lh_submitted_install e m r cap fs keys hits wide vs packs out ==>
    lh_submitted_install e m s cap fs keys hits wide vs packs out`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    let both = MATCH_MP LH_BELOW_PACKS th and t = CONJUNCT1 th in
    let eqs = [both; MATCH_MP LH_BELOW_EXPANSION t; MATCH_MP LH_BELOW_CHECK_FAMILIES t;
      MATCH_MP LH_BELOW_LAYERS t] in
    REWRITE_TAC[LH_WR_INSTALL; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(fun p ->
      let height = MATCH_MP (MATCH_MP LH_BELOW_HEIGHT t) (CONJUNCT1 p) in
      MP_TAC p THEN SIMP_TAC (height :: MATCH_MP LH_BELOW_POSITIVE t :: eqs))));;

let LH_BELOW_ORDINARY = prove
 (`!n r s. lh_agree_below n r s ==> !e cap c a b.
    lh_ordinary_ok e r cap c n a b <=> lh_ordinary_ok e s cap c n a b`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun t -> REWRITE_TAC(LH_ORDINARY_OK :: lh_at_arity t)));;

let LH_BELOW_RESTRICT = prove
 (`!n b r s. n <= b /\ lh_agree_below b r s ==> lh_agree_below n r s`,
  REWRITE_TAC[LH_AGREE_BELOW] THEN MESON_TAC[LTE_TRANS]);;

let LH_ARITIES = prove
 (`!xs:A list f:A->num. ?b. !r s. lh_agree_below b r s ==>
                          ALL (\x. lh_agree_below (f x) r s) xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:A->num`) THEN STRIP_TAC THEN
  EXISTS_TAC `MAX ((f:A->num) h) b` THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC LH_BELOW_RESTRICT THEN EXISTS_TAC `MAX ((f:A->num) h) b`;
    FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC LH_BELOW_RESTRICT THEN
    EXISTS_TAC `MAX ((f:A->num) h) b`] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let LH_VALIDATION_SUPPORT = prove
 (`!tx. ?b. !r s. lh_agree_below b r s ==> !catalog e cap out.
    lh_submitted_tx catalog e r cap tx out ==> lh_submitted_tx catalog e s cap tx out`,
  MATCH_MP_TAC LH_TX_INDUCT THEN REWRITE_TAC[LH_WR_TRANSACTION] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN EXISTS_TAC `a1:num` THEN MESON_TAC[LH_BELOW_ORDINARY];
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`a6:lh_pack list`; `lh_peer_arity`] LH_ARITIES) THEN
    DISCH_THEN(X_CHOOSE_TAC `b:num`) THEN EXISTS_TAC `MAX (a0:num) b` THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC
      (REWRITE_RULE[RIGHT_IMP_FORALL_THM] LH_BELOW_INSTALL) THEN
    ASM_MESON_TAC[LH_BELOW_RESTRICT; ARITH_RULE `!m n. m <= MAX m n /\ n <= MAX m n`];
    REPEAT GEN_TAC THEN EXISTS_TAC `a2:num` THEN MESON_TAC[LH_BELOW_ORDINARY]]);;
