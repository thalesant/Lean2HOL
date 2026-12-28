(* A registered family can only be called at its own header.
   Neither constructors nor peers can shadow that signature. *)
let LH_NO_CTOR_ALIAS = prove
 (`!e fs f g c.
    lh_fresh e (lh_names fs) /\ MEM f fs /\ MEM g fs /\ MEM c (lh_ctors g)
    ==> ~(lh_name f = lh_cname c)`,
  REWRITE_TAC[LH_FRESH; LH_NAMES; PAIRWISE_APPEND; MEM_MAP; LH_MEM_FLAT] THEN
  MESON_TAC[]);;

let LH_BLOCK_SIGNATURE = prove
 (`!e m fs vs packs f j t.
    lh_fresh e (lh_names fs) /\
    lh_fresh (APPEND e (lh_skeleton m fs vs)) (lh_concat_map lh_peer_names packs) /\
    MEM f fs
    ==> (MEM (lh_sig (lh_name f) j t) (lh_block_items m fs vs packs) <=>
         j = m /\ t = lh_header f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (lh_sig (lh_name f) m (lh_header f)) (lh_skeleton m fs vs)`
  ASSUME_TAC THENL [REWRITE_TAC[LH_SKELETON_ITEMS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LH_BLOCK_ITEMS; MEM_APPEND; LH_MEM_FLAT] THEN EQ_TAC THENL
   [DISCH_THEN DISJ_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_SKELETON_ITEMS]) THEN
      REWRITE_TAC[injectivity "lh_item"; distinctness "lh_item"] THEN
      ASM_MESON_TAC[LH_FAMILY_BY_NAME; LH_NO_CTOR_ALIAS];
      FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [LH_FRESH]) THEN
      REWRITE_TAC[MEM_APPEND; LH_MEM_FLAT] THEN ASM_MESON_TAC[LH_PACK_NAME]];
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let LH_ISSUED_HEADER = prove
 (`!cap e a m fs ks hits wide vs packs f.
    lh_step_check lh_catalog cap e a /\
    FST a = lh_inductives m fs ks hits wide vs packs /\ MEM f fs
    ==> lh_fresh e [lh_name f] /\
        (!j t. MEM (lh_sig (lh_name f) j t) (lh_contribution a) <=>
               j = m /\ t = lh_header f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q ->
    STRIP_ASSUME_TAC(MATCH_MP LH_INSTALL_SPLIT (MATCH_MP LH_BACKED_INSTALL (CONJ p q))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_CHECK_FAMILIES]) THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[LH_FRESH_HEADER_AT; MEM_EXISTS_EL];
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `MEM (lh_sig (lh_name f) j t) (lh_contribution a) <=>
                  MEM (lh_sig (lh_name f) j t) (FST (SND a))` SUBST1_TAC THENL
     [EQ_TAC THENL [ASM_MESON_TAC[LH_RECORD_ITEMS; distinctness "lh_item"];
       REWRITE_TAC[LH_CONTRIBUTION; MEM_APPEND] THEN MESON_TAC[]];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_BLOCK_SIGNATURE THEN
      EXISTS_TAC `e:lh_item list` THEN ASM_REWRITE_TAC[]]]);;

let LH_HEADER_PERSISTENCE = prove
 (`!e fs m r. lh_fresh e (lh_names fs)
    ==> lh_same_keys e (APPEND e (lh_permit r (lh_headers m fs)))`,
  REWRITE_TAC[LH_SAME_KEYS; LH_NAMED; LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM;
    LH_HEADERS; MEM_MAP; distinctness "lh_item"; injectivity "lh_item";
    LH_FRESH; LH_NAMES] THEN MESON_TAC[MEM_APPEND; MEM_MAP]);;

let LH_HEADER_LOOKUP = prove
 (`!e a sigs f n m r cap us.
    lh_prepared e /\ lh_same_keys (lh_record_out e a) sigs /\ ~MEM lh_templates sigs /\
    lh_fresh e [lh_name f] /\
    (!j t. MEM (lh_sig (lh_name f) j t) (lh_contribution a) <=> j = n /\ t = lh_header f) /\
    (?x. lh_decl sigs m r cap (lh_name f) us x)
    ==> MEM (lh_checked (lh_name f) (MAP (lh_leval r) us)) (lh_contribution a) /\
        (!x. lh_decl sigs m r cap (lh_name f) us x ==> x = lh_inst (lh_actuals us) (lh_header f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_named (lh_record_out e a) (lh_name f)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LH_NAMED; LH_OUT_CONTRIBUTION; MEM_APPEND] THEN MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `lh_name f` o GEN_REWRITE_RULE I [LH_SAME_KEYS]) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LH_OUT_CONTRIBUTION; MEM_APPEND] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!ns. ~MEM (lh_checked (lh_name f) ns) e` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PREPARED; LH_REGISTER; LH_FRESH_KEY]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_DECL; LH_INSTANCE_OK; LH_FRESH_ONE]) THEN
  ASM_REWRITE_TAC[LH_DECL; LH_INSTANCE_OK] THEN ASM_MESON_TAC[]);;
