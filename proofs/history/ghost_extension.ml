(* Neither the ghost nor its application value is a declaration. *)
let LH_GHOST_VALUE = new_definition
 `lh_ghost_value (v:lh_symbol->A list->A) g a z =
    if z = lh_global g [] then (\xs. a) else v z`;;

let LH_GHOST_EXTENSION = prove
 (`!v:lh_symbol->A list->A e a.
    let g = lh_spare e in
    let z = lh_ghost_value v g a in
    lh_prepared e ==> ~lh_named e g /\ lh_agrees (lh_vocab e) v z /\ z (lh_global g []) [] = a`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_GHOST_VALUE; LH_AGREES] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~lh_named e (lh_spare e)` ASSUME_TAC THENL
   [MESON_TAC[LH_SPARE_BOUND; LT_REFL];
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [ASM_MESON_TAC[LH_VOCAB_NAMED]; REFL_TAC]]);;

let LH_MUTE_HEADERS = new_definition
 `lh_mute_headers (P:lh_symbol->A lh_note->bool) wide z =
     if ?c ns. z = lh_global c ns /\ MEM c (MAP lh_name wide) then {} else P z`;;

let LH_OVERLAY = new_definition
 `lh_overlay (P:lh_symbol->A lh_note->bool) wide key note z =
    if z = key then note else lh_mute_headers P wide z`;;

let LH_OVERLAY_PUBLIC = prove
 (`!P:lh_symbol->A lh_note->bool wide c ns note e.
    let G = lh_overlay P wide (lh_global c ns) note in
    lh_prepared e /\ lh_fresh e (lh_names wide) /\ ~lh_named e c
    ==> (!z. z IN lh_vocab e ==> G z = P z) /\
        (!f ms. lh_named e f ==> G (lh_global f ms) = P (lh_global f ms))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_OVERLAY; LH_MUTE_HEADERS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!f. MEM f (MAP lh_name wide) ==> ~lh_named e f` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_FRESH; LH_NAMES; MEM_APPEND; LH_NAMED]; ALL_TAC] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[LH_VOCAB_NAMED; LH_SYMBOL_INJ]);;

let LH_OVERLAY_PURE = prove
 (`!P:lh_symbol->A lh_note->bool wide c ns note.
    let G = lh_overlay P wide (lh_global c ns) note in
    (!z. lh_pure (P z)) ==>
       (!j ms. ~(j = c) ==> lh_pure (G (lh_global j ms))) /\
       (!bs. lh_pure (G (lh_bytes bs)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_OVERLAY; LH_MUTE_HEADERS;
    LH_SYMBOL_INJ; distinctness "lh_symbol"] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LH_PURE_EMPTY]);;

let LH_OVERLAY_QUIET = prove
 (`!P:lh_symbol->A lh_note->bool wide c ns note f ms.
    MEM f (MAP lh_name wide) /\ ~(f = c)
    ==> lh_overlay P wide (lh_global c ns) note (lh_global f ms) = {}`,
  REWRITE_TAC[LH_OVERLAY; LH_MUTE_HEADERS; LH_SYMBOL_INJ] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let LH_OVERLAY_EARLIER = prove
 (`!P:lh_symbol->A lh_note->bool old n r wide g note.
    let exp = APPEND old (lh_permit r (lh_headers n wide)) in
    let G = lh_overlay P wide (lh_global g []) note in
    ~lh_named exp g ==>
    !f ns. MEM f (MAP lh_name wide) ==> G (lh_global f ns) = {}`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LH_OVERLAY_QUIET THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_NAMED; LH_PERMIT; LH_HEADERS; MEM_MAP; MEM_APPEND;
    injectivity "lh_item"]) THEN ASM_MESON_TAC[]);;

let LH_OVERLAY_LATER = prove
 (`!P:lh_symbol->A lh_note->bool e wide i ns note.
    let H = lh_overlay P wide (lh_global (lh_name (EL i wide)) ns) note in
    lh_fresh e (lh_names wide) /\ i < LENGTH wide ==>
    !j ms. j < LENGTH wide /\ ~(j = i) ==> H (lh_global (lh_name (EL j wide)) ms) = {}`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_FRESH; LH_NAMES; PAIRWISE_APPEND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_OVERLAY_QUIET THEN CONJ_TAC THENL
   [REWRITE_TAC[MEM_MAP] THEN ASM_MESON_TAC[MEM_EL]; DISCH_TAC] THEN
  MP_TAC(ISPEC `MAP lh_name wide` LH_DISTINCT_EL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`j:num`;`i:num`]) THEN ASM_SIMP_TAC[LENGTH_MAP; EL_MAP]);;
