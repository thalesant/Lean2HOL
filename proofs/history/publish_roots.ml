(* The block branch owns the meanings of the issued public headers.
   Other symbols are left to the remaining operations of the handler. *)
let LH_ROOT_ENTRY = new_definition
 `lh_root_entry (k:num->A->bool) e y a z t <=>
    ?n fs keys hits wide vs packs c ns.
      FST a = lh_inductives n fs keys hits wide vs packs /\
      z = lh_global c ns /\ MEM c (MAP lh_name fs) /\
      MEM (lh_checked c ns) (lh_contribution a) /\
      t = lh_root_table k y e n (lh_select_levels e a ns) (lh_select_cap e a)
           fs wide (lh_pars (HD fs)) (lh_height (HD fs)) vs z`;;

let LH_WITH_ROOTS = new_definition
 `lh_with_roots (k:num->A->bool) next e y a z =
    if ?t. lh_root_entry k e y a z t then @t. lh_root_entry k e y a z t
    else next e y a z`;;

let LH_ADVANCE_ROOT = prove
 (`!k:num->A->bool raw next e y a n fs keys hits wide vs packs f ns.
    FST a = lh_inductives n fs keys hits wide vs packs /\ MEM f fs /\
    MEM (lh_checked (lh_name f) ns) (lh_contribution a)
    ==> lh_advance k raw (lh_with_roots k next) e y a (lh_global (lh_name f) ns) =
        lh_root_table k y e n (lh_select_levels e a ns) (lh_select_cap e a) fs wide
           (lh_pars (HD fs)) (lh_height (HD fs)) vs (lh_global (lh_name f) ns)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_ADVANCE; LH_DECIDE; LH_WITH_ROOTS; LH_ROOT_ENTRY;
      injectivity "lh_tx"; injectivity "lh_symbol"] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
  ASM_REWRITE_TAC[MEM_MAP; SELECT_REFL] THEN ASM_MESON_TAC[SELECT_REFL]);;

let LH_HEADER_VOCAB = prove
 (`!e b n fs z. z IN lh_vocab (APPEND e (lh_permit b (lh_headers n fs)))
    ==> z IN lh_vocab e \/ ?f. MEM f fs /\ z = lh_global (lh_name f) (list_of_seq b n)`,
  REWRITE_TAC[LH_VOCAB; IN_ELIM_THM; LH_PRESENT_EXISTS; LH_PERMIT; MEM_APPEND;
    LH_GRANT_ITEM; LH_HEADERS; MEM_MAP; injectivity "lh_item"; distinctness "lh_item"] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[]);;

let LH_ISSUED_ROOT = prove
 (`!k:num->A->bool raw next old y a n fs keys hits wide vs packs ns w.
    let b = lh_select_levels old a ns in
    let v = lh_root_table k y old n b (lh_select_cap old a) fs wide
              (lh_pars (HD fs)) (lh_height (HD fs)) vs in
    FST a = lh_inductives n fs keys hits wide vs packs /\ list_of_seq b n = ns /\
    (!f. MEM f fs ==> MEM (lh_checked (lh_name f) ns) (lh_contribution a)) /\
    lh_agrees (lh_vocab old) y v /\ lh_agrees (lh_vocab old) y w /\
    lh_agrees (lh_vocab (lh_record_out old a))
      (lh_advance k raw (lh_with_roots k next) old y a) w
    ==> lh_agrees (lh_vocab (APPEND old (lh_permit b (lh_headers n fs)))) v w`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_AGREES] THEN GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LH_HEADER_VOCAB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[LH_AGREES]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_global (lh_name f) ns IN lh_vocab (lh_record_out old a)` ASSUME_TAC THENL
   [REWRITE_TAC[LH_VOCAB; IN_ELIM_THM; LH_OUT_CONTRIBUTION; MEM_APPEND] THEN
    DISJ1_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `lh_advance (k:num->A->bool) raw (lh_with_roots k next) old y a
                        (lh_global (lh_name f) ns)` THEN
  CONJ_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC LH_ADVANCE_ROOT THEN
      MAP_EVERY EXISTS_TAC [`keys:lh_instance list`;`hits:lh_hit list`;`packs:lh_pack list`] THEN
      ASM_SIMP_TAC[]; ASM_MESON_TAC[LH_AGREES]]);;

let LH_RECORDED_ROOT = prove
 (`!k:num->A->bool raw next old y a n fs keys hits wide vs packs ns w.
    let b = lh_select_levels old a ns in
    lh_live k old y /\ lh_indexed old /\ oc_sizes k /\
    FST a = lh_inductives n fs keys hits wide vs packs /\ list_of_seq b n = ns /\
    lh_install old n b (lh_select_cap old a) fs keys hits wide vs packs (APPEND old (FST (SND a))) /\
    (!f. MEM f fs ==> MEM (lh_checked (lh_name f) ns) (lh_contribution a)) /\
    lh_agrees (lh_vocab old) y w /\
    lh_agrees (lh_vocab (lh_record_out old a))
      (lh_advance k raw (lh_with_roots k next) old y a) w
    ==> lh_agrees (lh_vocab (APPEND old (lh_permit b (lh_headers n fs))))
          (lh_root_table k y old n b (lh_select_cap old a) fs wide
            (lh_pars (HD fs)) (lh_height (HD fs)) vs) w`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ISSUED_ROOT) THEN
  MAP_EVERY EXISTS_TAC [`raw:lh_symbol->A`;`next:lh_item list->(lh_symbol->A list->A)->
     lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
     `keys:lh_instance list`;`hits:lh_hit list`;`packs:lh_pack list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_ROOT_LIVE]);;

let LH_HISTORY_ROOT = prove
 (`!k:num->A->bool raw next cap xs a ys fs keys hits wide vs packs w sigs m r bound ps us qs.
    let handler = lh_with_roots k next and l = APPEND xs (CONS a ys) in
    let old = lh_record_run [] xs and y = lh_prefix_table k raw handler xs in
    let b = lh_select_levels old a (MAP (lh_leval r) us) in
    lh_prefix_ready k raw handler cap l /\
    lh_agrees (lh_vocab (lh_record_run [] l)) (lh_prefix_table k raw handler l) w /\
    lh_same_keys (lh_record_run [] l) sigs /\ ~MEM lh_templates sigs /\
    (!f. MEM f fs ==> lh_k52 sigs m r bound ps us qs f) /\
    FST a = lh_inductives (LENGTH us) fs keys hits wide vs packs /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    lh_install old (LENGTH us) b (lh_select_cap old a) fs keys hits wide vs packs
               (APPEND old (FST (SND a)))
    ==> lh_agrees (lh_vocab (APPEND old (lh_permit b (lh_headers (LENGTH us) fs))))
          (lh_root_table k y old (LENGTH us) b (lh_select_cap old a) fs wide
              (lh_pars (HD fs)) (lh_height (HD fs)) vs) w`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_PREFIX) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX o
    CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RECORDED_ROOT) THEN
  MAP_EVERY EXISTS_TAC [`raw:lh_symbol->A`;`next:lh_item list->(lh_symbol->A list->A)->
     lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
     `keys:lh_instance list`;`hits:lh_hit list`;`packs:lh_pack list`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `lh_same_keys (lh_record_out (lh_record_run [] xs) a) sigs` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_KEYS_TRANS]; ASM_MESON_TAC[LH_RECORD_REQUESTS]];
    MATCH_MP_TAC LH_AGREES_TRANS THEN EXISTS_TAC
     `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) (APPEND xs (CONS a ys))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_RUN_RESTRICT THEN
    EXISTS_TAC `CONS (a:lh_tx#lh_item list#(lh_item list)list) ys` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1(SPEC_ALL LH_PROGRAM_APPEND)]) THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_AFTER_RECORD]]);;
