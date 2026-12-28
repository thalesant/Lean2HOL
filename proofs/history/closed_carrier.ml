(* Empty level tuple. Every checked block has a backing row and every
   backing row issues the monomorphic header grant. *)
let LH_CLOSED_INSTALL = prove
 (`!cap e a fs keys hits wide vs packs.
    let b = lh_select_levels e a [] in
    lh_step_check lh_catalog cap e a /\
    FST a = lh_inductives 0 fs keys hits wide vs packs
    ==> lh_install e 0 b (lh_select_cap e a) fs keys hits wide vs packs
           (APPEND e (FST (SND a))) /\
        (!f. MEM f fs ==> MEM (lh_checked (lh_name f) []) (lh_contribution a))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  MP_TAC(SPECL [`e:lh_item list`; `a:lh_tx#lh_item list#(lh_item list)list`;
                `[]:num list`] LH_SELECT_SUPPORTED) THEN
  REWRITE_TAC[LENGTH; list_of_seq] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `lh_install e 0 (lh_select_levels e a []) (lh_select_cap e a)
      fs keys hits wide vs packs (APPEND e (FST (SND a)))` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_BACKED_INSTALL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`; `a:lh_tx#lh_item list#(lh_item list)list`;
    `lh_select_levels e a []`; `lh_name f`; `0`; `lh_header f`] LH_BACKS_ISSUE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LH_INSTALL_SPLIT) THEN
  ASM_REWRITE_TAC[list_of_seq; LH_BLOCK_ITEMS; MEM_APPEND; LH_SKELETON_ITEMS] THEN
  DISCH_THEN MATCH_MP_TAC THEN DISJ1_TAC THEN DISJ1_TAC THEN
  EXISTS_TAC `f:lh_family` THEN ASM_REWRITE_TAC[]);;

let LH_CLOSED_DATA = prove
 (`!k:num->A->bool y e b cap c cs wide vs w.
    let f = lh_fam c [] [] (lh_succ lh_zero) cs in
    lh_data_at k y e 0 b cap [f] wide vs /\
    lh_agrees (lh_vocab (APPEND e (lh_permit b (lh_headers 0 [f]))))
      (lh_root_table k y e 0 b cap [f] wide (lh_pars (HD [f])) (lh_height (HD [f])) vs) w
    ==> ?a. lh_local_laws k 1 (lh_family k c [] 0 1) [] []
          (lh_ctor_meanings k w b (\j. lh_star k) f) (w (lh_global c []) []) a`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_DATA_AT] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; HD; LH_PARS; LH_HEIGHT; LH_LEVAL; GSYM ONE] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o SPECL [`[]:A list`; `\j:num. lh_star (k:num->A->bool)`;
      `w:lh_symbol->A list->A`; `lh_fam c [] [] (lh_succ lh_zero) cs`; `[]:A list`])
    ASSUME_TAC) THEN
  ASM_REWRITE_TAC[ARITH; LH_WALK_FIELDS; MEM; LH_INDICES; LH_INDEX_SPINE;
    LH_NAME; list_of_seq; LH_RUN_ARGS; APPEND]);;

let LH_CLOSED_RECORD = prove
 (`!k:num->A->bool raw next cap xs a ys c cs keys hits wide vs packs.
    let f = lh_fam c [] [] (lh_succ lh_zero) cs and handler = lh_with_roots k next in
    let l = APPEND xs (CONS a ys) and old = lh_record_run [] xs in
    let b = lh_select_levels old a [] and w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler cap l /\
    FST a = lh_inductives 0 [f] keys hits wide vs packs
    ==> ?t. lh_local_laws k 1 (lh_family k c [] 0 1) [] []
          (lh_ctor_meanings k w b (\j. lh_star k) f) (w (lh_global c []) []) t`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX o
    CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_PREFIX) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_READY_LIVE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  MP_TAC(SPECL [`cap:num`; `lh_record_run [] xs`; `a:lh_tx#lh_item list#(lh_item list)list`;
    `[lh_fam c [] [] (lh_succ lh_zero) cs]`; `keys:lh_instance list`; `hits:lh_hit list`;
    `wide:lh_family list`; `vs:lh_view list`; `packs:lh_pack list`]
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CLOSED_INSTALL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CLOSED_DATA) THEN
  MAP_EVERY EXISTS_TAC [`lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) xs`;
    `lh_record_run [] xs`; `lh_select_cap (lh_record_run [] xs) a`;
    `wide:lh_family list`; `vs:lh_view list`] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[LH_DATA_COMPLETE] o MATCH_MP
       (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_POSITIVE)) THEN
    DISCH_THEN(MATCH_MP_TAC o SPECL [`0`; `lh_select_levels (lh_record_run [] xs) a []`;
      `lh_select_cap (lh_record_run [] xs) a`; `[lh_fam c [] [] (lh_succ lh_zero) cs]`;
      `keys:lh_instance list`; `hits:lh_hit list`; `wide:lh_family list`; `vs:lh_view list`;
      `packs:lh_pack list`; `APPEND (lh_record_run [] xs) (FST (SND (a:lh_tx#lh_item list#(lh_item list)list)))`]) THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RECORDED_ROOT) THEN
  MAP_EVERY EXISTS_TAC [`raw:lh_symbol->A`;`next:lh_item list->(lh_symbol->A list->A)->
    lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`;
    `keys:lh_instance list`;`hits:lh_hit list`;`packs:lh_pack list`] THEN
  ASM_REWRITE_TAC[list_of_seq] THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_AFTER_RECORD) THEN
  MAP_EVERY EXISTS_TAC [`cap:num`; `ys:(lh_tx#lh_item list#(lh_item list)list)list`] THEN
  ASM_REWRITE_TAC[LH_AGREES_REFL]);;

(* Recover the original closed installation before using its carrier or its cases. *)
let lh_closed_laws_tac =
  STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP LH_LOCATE_BLOCK) THEN
  REWRITE_TAC[MEM] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX o
    CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  MP_TAC(SPECL [`cap:num`; `lh_record_run [] xs`; `a:lh_tx#lh_item list#(lh_item list)list`;
    `0`; `[lh_fam c [] [] (lh_succ lh_zero) cs]`; `nr:num list`] LH_RECORD_BLOCK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `raw:lh_symbol->A`; `next:lh_item list->(lh_symbol->A list->A)->
    lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`; `cap:num`;
    `xs:(lh_tx#lh_item list#(lh_item list)list)list`; `a:lh_tx#lh_item list#(lh_item list)list`;
    `ys:(lh_tx#lh_item list#(lh_item list)list)list`; `c:num`; `cs:lh_ctor list`;
    `ks:lh_instance list`; `hits:lh_hit list`; `wide:lh_family list`; `vs:lh_view list`;
    `packs:lh_pack list`] (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CLOSED_RECORD)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC];;

let LH_CLOSED_CARRIER = prove
 (`!k:num->A->bool raw next cap l c.
    let handler = lh_with_roots k next in
    let w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler cap l /\ lh_numeral_source (lh_record_run [] l) c
    ==> ?p s. lh_ind_carrier k (lh_family k c [] 0 1) p s /\
              lh_el k (w (lh_global c []) []) = lh_elts k s`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_NUMERAL_SOURCE] THEN REPEAT GEN_TAC THEN
  lh_closed_laws_tac THEN
  REWRITE_TAC[LH_LOCAL_LAWS; LET_DEF; LET_END_DEF; LH_TRACK] THEN
  DISCH_THEN(CHOOSE_THEN (STRIP_ASSUME_TAC o CONJUNCT1)) THEN
  MAP_EVERY EXISTS_TAC [`lh_series (k:num->A->bool) t`; `lh_code (k:num->A->bool) X`] THEN
  ASM_SIMP_TAC[LH_DATA_EL]);;
