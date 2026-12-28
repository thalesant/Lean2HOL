(* Recover the checking witnesses of every earlier public family.
   All four forms of transaction and additional level grants are covered. *)
let LH_BLOCK_SOURCES = new_definition
 `lh_block_sources e <=>
   !f. lh_listed e f ==>
       ?old n r cap fs ks hits wide vs packs out.
         MEM f fs /\ lh_install old n r cap fs ks hits wide vs packs out`;;

let LH_SOURCES_APPEND = prove
 (`!e items. lh_block_sources e /\ (!m fs nr. ~MEM (lh_block m fs nr) items)
    ==> lh_block_sources (APPEND e items)`,
  REWRITE_TAC[LH_BLOCK_SOURCES; LH_LISTED; MEM_APPEND] THEN MESON_TAC[]);;

let LH_SOURCES_INSTALL = prove
 (`!e m r cap fs keys hits wide vs packs out.
    lh_block_sources e /\ lh_install e m r cap fs keys hits wide vs packs out
    ==> lh_block_sources out`,
  REWRITE_TAC[LH_BLOCK_SOURCES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_INSTALL_SHAPE) THEN ASM_MESON_TAC[]);;

let LH_SOURCES_TX = prove
 (`!tx catalog e r cap out.
    lh_block_sources e /\ lh_transaction catalog e r cap tx out ==> lh_block_sources out`,
  MATCH_MP_TAC LH_TX_INDUCT THEN REWRITE_TAC[LH_TRANSACTION; LH_DESIGNATE] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THENL
   [DISCH_THEN SUBST1_TAC;
    DISCH_TAC THEN ASM_MESON_TAC[LH_SOURCES_INSTALL];
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC LH_SOURCES_APPEND THEN ASM_REWRITE_TAC[MEM; distinctness "lh_item"] THEN
  MESON_TAC[LH_BODY_ITEMS; LH_ROLE_ITEMS; distinctness "lh_item"]);;

let LH_SOURCES_EXTEND = prove
 (`!catalog r cap e tx more out. lh_block_sources e /\ lh_extend catalog r cap e tx more out
   ==> lh_block_sources out`,
  REWRITE_TAC[LH_EXTEND; ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[APPEND_ASSOC] THEN MATCH_MP_TAC LH_SOURCES_APPEND THEN
  REWRITE_TAC[LH_ISSUED; distinctness "lh_item"] THEN ASM_MESON_TAC[LH_SOURCES_TX]);;

let LH_SOURCES_HISTORY = prove
 (`!ds catalog r cap e out. lh_block_sources e /\ lh_history catalog r cap e ds out
    ==> lh_block_sources out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_HISTORY] THEN ASM_MESON_TAC[LH_SOURCES_EXTEND]);;

let LH_SOURCES_EMPTY = prove
 (`lh_block_sources []`,
  REWRITE_TAC[LH_BLOCK_SOURCES; LH_LISTED; MEM]);;
