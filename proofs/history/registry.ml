let LH_REGISTER_APPEND = prove
 (`!e items. lh_register e /\ ~MEM lh_templates items /\
     (!n fs nr. ~MEM (lh_block n fs nr) items) /\
     (!n h vs cs rs. ~MEM (lh_group n h vs cs rs) items)
     ==> lh_register (APPEND e items)`,
  REWRITE_TAC[LH_REGISTER; LH_LISTED; LH_NOMINAL; GSYM ALL_MEM; MEM_APPEND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let LH_ROLE_ITEMS = prove
 (`!ks cs t. MEM t (MAP2 lh_roleof ks cs) ==> ?k c. t = lh_roleof k c`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP2_DEF; MEM] THEN ASM_MESON_TAC[]);;

let LH_BODY_ITEMS = prove
 (`!b c n t. MEM t (lh_public_body c n b) ==> ?a. t = lh_delta c n a`,
  MATCH_MP_TAC LH_BODY_INDUCT THEN REWRITE_TAC[LH_PUBLIC_BODY; MEM] THEN MESON_TAC[]);;

let LH_REGISTER_TX = prove
 (`!tx catalog e r cap out. lh_register e /\ lh_transaction catalog e r cap tx out
      ==> lh_register out`,
  MATCH_MP_TAC LH_TX_INDUCT THEN REWRITE_TAC[LH_TRANSACTION; LH_DESIGNATE] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THENL
   [DISCH_THEN SUBST1_TAC;
    DISCH_TAC THEN ASM_MESON_TAC[LH_REGISTER_BLOCK];
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC LH_REGISTER_APPEND THEN ASM_REWRITE_TAC[MEM; distinctness "lh_item"] THEN
  MESON_TAC[LH_BODY_ITEMS; LH_ROLE_ITEMS; distinctness "lh_item"]);;

let LH_REGISTER_EXTEND = prove
 (`!catalog r cap e tx more out. lh_register e /\ lh_extend catalog r cap e tx more out
   ==> lh_register out`,
  REWRITE_TAC[LH_EXTEND; ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[APPEND_ASSOC] THEN MATCH_MP_TAC LH_REGISTER_APPEND THEN
  REWRITE_TAC[LH_ISSUED; distinctness "lh_item"] THEN ASM_MESON_TAC[LH_REGISTER_TX]);;

let LH_REGISTER_HISTORY = prove
 (`!ds catalog r cap e out. lh_register e /\ lh_history catalog r cap e ds out
    ==> lh_register out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_HISTORY] THEN ASM_MESON_TAC[LH_REGISTER_EXTEND]);;

let LH_ADMITTED_NAMES = prove
 (`!catalog r cap ds e m s b. lh_admitted catalog r cap ds e
    ==> ~MEM lh_templates e /\ lh_unique_single e m s b /\ lh_row_owner e m s b`,
  REWRITE_TAC[LH_ADMITTED] THEN
  SUBGOAL_THEN `lh_register []` ASSUME_TAC THENL
   [REWRITE_TAC[LH_REGISTER; LH_LISTED; MEM];
    ASM_MESON_TAC[LH_REGISTER_HISTORY; LH_REGISTER_LAWS; LH_REGISTER]]);;

let LH_ADMITTED_LOOKUP = prove
 (`!catalog r cap ds e m s b c us a.
    lh_admitted catalog r cap ds e /\ lh_decl e m s b c us a
    ==> MEM (lh_checked c (MAP (lh_leval s) us)) e /\
        MEM (lh_sig c (LENGTH us) (lh_ground s a)) (lh_resolve e c (MAP (lh_leval s) us))`,
  MESON_TAC[LH_ADMITTED_NAMES; LH_GROUND_REQUEST]);;
