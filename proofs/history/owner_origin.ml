(* Retain the whole record, including the expanded system behind the
   published components. The selected levels are common to all siblings. *)
let LH_RECORD_NONEMPTY = prove
 (`!cap e a m fs ks hits wide vs packs.
    lh_step_check lh_catalog cap e a /\
    FST a = lh_inductives m fs ks hits wide vs packs
    ==> ?f. MEM f fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_BACKING_EXISTS) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> MP_TAC (MATCH_MP LH_INSTALL_SPLIT
      (MATCH_MP LH_BACKED_INSTALL (CONJ p q))))) THEN
  REWRITE_TAC[LH_CHECK_FAMILIES] THEN
  MP_TAC(ISPEC `fs:lh_family list` list_CASES) THEN MESON_TAC[MEM]);;

let LH_RECORD_REQUESTS = prove
 (`!cap e a n fs ks hits wide vs packs sigs m r bound ps us qs.
    lh_prepared e /\ lh_step_check lh_catalog cap e a /\
    FST a = lh_inductives n fs ks hits wide vs packs /\
    lh_same_keys (lh_record_out e a) sigs /\ ~MEM lh_templates sigs /\
    (!f. MEM f fs ==> lh_k52 sigs m r bound ps us qs f)
    ==> !f. MEM f fs ==>
        MEM (lh_checked (lh_name f) (MAP (lh_leval r) us)) (lh_contribution a) /\
        (!x. lh_decl sigs m r bound (lh_name f) us x ==> x = lh_inst (lh_actuals us) (lh_header f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_HEADER_LOOKUP THEN MAP_EVERY EXISTS_TAC [`e:lh_item list`; `n:num`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_ISSUED_HEADER]; ASM_MESON_TAC[LH_ISSUED_HEADER];
    ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF; LH_PREFIX] LH_K52]]);;

let LH_SELECTED_RECORD = prove
 (`!e a cap n fs nr sigs m r bound ps us qs.
    lh_prepared e /\ lh_indexed e /\ lh_step_check lh_catalog cap e a /\
    MEM (lh_block n fs nr) (lh_contribution a) /\ LENGTH us = n /\
    lh_same_keys (lh_record_out e a) sigs /\ ~MEM lh_templates sigs /\
    (!f. MEM f fs ==> lh_k52 sigs m r bound ps us qs f)
    ==> let b = lh_select_levels e a (MAP (lh_leval r) us) in
        list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
        (?ks hits wide vs packs.
          FST a = lh_inductives (LENGTH us) fs ks hits wide vs packs /\
          lh_install e (LENGTH us) b (lh_select_cap e a) fs ks hits wide vs packs
              (APPEND e (FST (SND a)))) /\
        (!f x. MEM f fs /\ lh_decl sigs m r bound (lh_name f) us x ==>
                 x = lh_inst (lh_actuals us) (lh_header f))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q ->
     STRIP_ASSUME_TAC(MATCH_MP LH_RECORD_BLOCK (CONJ p q)))) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q ->
     STRIP_ASSUME_TAC(MATCH_MP LH_RECORD_NONEMPTY (CONJ p q)))) THEN
  MP_TAC(SPECL [`cap:num`;`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
    `n:num`;`fs:lh_family list`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `vs:lh_view list`;`packs:lh_pack list`;`sigs:lh_item list`;`m:num`;`r:num->num`;
    `bound:num`;`ps:lh_entry list`;`us:lh_level list`;`qs:lh_term list`] LH_RECORD_REQUESTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    ASSUME_TAC th THEN ASSUME_TAC(CONJUNCT1(MATCH_MP (SPEC `f:lh_family` th)
      (ASSUME `MEM (f:lh_family) fs`)))) THEN
  MP_TAC(SPECL [`cap:num`;`e:lh_item list`;`a:lh_tx#lh_item list#(lh_item list)list`;
      `lh_name f`;`MAP (lh_leval r) us`] LH_HISTORY_SELECTION) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LENGTH_MAP] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
     `vs:lh_view list`;`packs:lh_pack list`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[LH_BACKED_INSTALL]; ASM_MESON_TAC[]]);;

let LH_OWNER_ORIGIN = prove
 (`!l cap sigs m r bound ps h fs us qs.
    lh_program lh_catalog cap [] l /\
    lh_same_keys (lh_record_run [] l) sigs /\ ~MEM lh_templates sigs /\
    lh_copy_guards (lh_record_run [] l) sigs m r bound ps h (lh_nested fs us qs)
    ==> ?xs a ys. l = APPEND xs (CONS a ys) /\
        let e = lh_record_run [] xs in
        let b = lh_select_levels e a (MAP (lh_leval r) us) in
        list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
        (?ks hits wide vs packs.
          FST a = lh_inductives (LENGTH us) fs ks hits wide vs packs /\
          lh_install e (LENGTH us) b (lh_select_cap e a) fs ks hits wide vs packs
              (APPEND e (FST (SND a)))) /\
        (!f x. MEM f fs /\ lh_decl sigs m r bound (lh_name f) us x ==>
                 x = lh_inst (lh_actuals us) (lh_header f))`,
  REWRITE_TAC[LH_COPY_GUARDS; LH_ARGUMENTS; GSYM ALL_MEM; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[MEM] o MATCH_MP LH_LOCATE_BLOCK) THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC
    [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;`a:lh_tx#lh_item list#(lh_item list)list`;
     `ys:(lh_tx#lh_item list#(lh_item list)list)list`] THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBST_ALL_TAC(ASSUME `l = APPEND xs (CONS (a:lh_tx#lh_item list#(lh_item list)list) ys)`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX) THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SELECTED_RECORD) THEN
  MAP_EVERY EXISTS_TAC [`cap:num`;`n:num`;`nr:num list`;`ps:lh_entry list`;`qs:lh_term list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_KEYS_TRANS]);;
