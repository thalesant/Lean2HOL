(* All byte strings have a separate key. For globals, the item and
   public name determine the instruction at each numerical tuple. *)
let LH_TABLE_ROUTES = new_definition
 `lh_table_routes e B bytes z (b:(lh_symbol->A lh_note->bool)->A lh_note->bool) <=>
    (?t c ns. MEM t e /\ MEM c (lh_entry_names t) /\
              z = lh_global c ns /\ b = B t c ns) \/
    (?bs. z = lh_bytes bs /\ b = bytes bs)`;;

let LH_ROUTES_UNIQUE = prove
 (`!e B bytes z a b:(lh_symbol->A lh_note->bool)->A lh_note->bool.
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_entry_names e) /\
    lh_table_routes e B bytes z a /\ lh_table_routes e B bytes z b ==> a = b`,
  REWRITE_TAC[LH_TABLE_ROUTES] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP LH_FLAT_UNIQUE)
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[LH_SYMBOL_INJ; LH_SYMBOL_DISTINCT] THEN ASM_MESON_TAC[]);;

let LH_HISTORY_TABLE = prove
 (`!l cap B bytes:num list->(lh_symbol->A lh_note->bool)->A lh_note->bool.
    let e = lh_record_run [] l in
    lh_program lh_catalog cap [] l /\
    (!t c ns. MEM t e /\ MEM c (lh_entry_names t) ==> lh_instruction (B t c ns)) /\
    (!bs. lh_instruction (bytes bs))
    ==> ?G. (!z. lh_pure (G z)) /\
            (!t c ns. MEM t e /\ MEM c (lh_entry_names t)
                  ==> G (lh_global c ns) = B t c ns G) /\
            (!bs. G (lh_bytes bs) = bytes bs G)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_HISTORY_ENTRY_NAMES) THEN
  MP_TAC(ISPEC `lh_table_routes (lh_record_run [] l) B
     (bytes:num list->(lh_symbol->A lh_note->bool)->A lh_note->bool)` LH_MIXED_BANK) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[LH_TABLE_ROUTES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_ROUTES_UNIQUE THEN
      MAP_EVERY EXISTS_TAC [`lh_record_run [] l`; `B:lh_item->num->num list->(lh_symbol->A lh_note->bool)->A lh_note->bool`;
        `bytes:num list->(lh_symbol->A lh_note->bool)->A lh_note->bool`; `z:lh_symbol`] THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `G:lh_symbol->A lh_note->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `G:lh_symbol->A lh_note->bool` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LH_TABLE_ROUTES] THENL
     [DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`t:lh_item`; `c:num`; `ns:num list`] THEN ASM_REWRITE_TAC[ETA_AX];
      DISJ2_TAC THEN EXISTS_TAC `bs:num list` THEN ASM_REWRITE_TAC[ETA_AX]]]);;
