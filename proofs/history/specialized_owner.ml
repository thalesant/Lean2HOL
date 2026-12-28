(* At an earlier record the common parameters are available to every
   private component. Only public siblings require a K.52 comparison. *)
let LH_OWNER_AT = new_definition
 `lh_owner_at (k:num->A->bool) w r g d fs us qs old v a <=>
    let b = lh_select_levels old a (MAP (lh_leval r) us) in
    let xs = MAP (lh_eval k w r d) qs in
    lh_live k old v /\ lh_agrees (lh_vocab old) v w /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    ?ks hits wide vs packs u.
      FST a = lh_inductives (LENGTH us) fs ks hits wide vs packs /\
      lh_install old (LENGTH us) b (lh_select_cap old a) fs ks hits wide vs packs
              (APPEND old (FST (SND a))) /\
      lh_walk_fields k v b (\j. lh_star k) (lh_pars (HD fs)) xs u /\
      (!f. MEM f (APPEND fs wide) ==>
           lh_walk_fields k v b (\j. lh_star k) (lh_pars f) xs u) /\
      (!i. i < LENGTH qs ==> lh_eval k w r d (lh_feed lh_var qs i) = u i) /\
      (!f js. MEM f fs ==>
         (lh_index_spine k (lh_eval k w r) d (lh_indices (lh_special g us qs f)) js <=>
          lh_index_spine k (lh_eval k v b) u (lh_indices f) js))`;;

let LH_REALIZE_OWNER = prove
 (`!k:num->A->bool w v e old m r cap g us qs d fs a.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!f. MEM f fs ==> lh_k52 e m r cap g us qs f) /\
    (!f x. MEM f fs /\ lh_decl e m r cap (lh_name f) us x ==>
           x = lh_inst (lh_actuals us) (lh_header f)) /\
    lh_live k old v /\ lh_agrees (lh_vocab old) v w /\
    (let b = lh_select_levels old a (MAP (lh_leval r) us) in
     list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
     ?ks hits wide vs packs.
       FST a = lh_inductives (LENGTH us) fs ks hits wide vs packs /\
       lh_install old (LENGTH us) b (lh_select_cap old a) fs ks hits wide vs packs
              (APPEND old (FST (SND a))))
    ==> lh_owner_at k w r g d fs us qs old v a`,
  REWRITE_TAC[LH_OWNER_AT; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `b = lh_select_levels old a (MAP (lh_leval r) us)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
    `e:lh_item list`;`old:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`g:lh_entry list`;
    `us:lh_level list`;`qs:lh_term list`;`d:num->A`;`b:num->num`;`lh_select_cap old a`;
    `fs:lh_family list`;`lh_pars (HD fs)`;`lh_height (HD fs)`] LH_OWNER_WALKS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `vs:lh_view list`;`packs:lh_pack list`;`u:num->A`] THEN
  ASM_REWRITE_TAC[MEM_APPEND] THEN ASM_MESON_TAC[LH_CHECKED_WALK]);;

let LH_RUN_RESTRICT = prove
 (`!l e w:lh_symbol->A list->A v.
    lh_agrees (lh_vocab (lh_record_run e l)) w v ==> lh_agrees (lh_vocab e) w v`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_RECORD_RUN] THEN ASM_MESON_TAC[LH_AGREES_SMALLER]);;

let LH_SPECIALIZED_OWNER = prove
 (`!k:num->A->bool raw handler l cap w sigs m r bound ps h fs us qs d.
    let e = lh_record_run [] l and y = lh_build k raw handler [] (lh_initial k) l in
    oc_sizes k /\ lh_program lh_catalog cap [] l /\
    lh_ax k raw handler [] (lh_initial k) l /\ lh_remaining k raw handler [] (lh_initial k) l /\
    lh_same_keys e sigs /\ lh_live k sigs w /\ lh_agrees (lh_vocab e) y w /\
    lh_fits k w r ps d /\ lh_copy_guards e sigs m r bound ps h (lh_nested fs us qs)
    ==> ?xs a ys. l = APPEND xs (CONS a ys) /\
          lh_owner_at k w r ps d fs us qs (lh_record_run [] xs)
            (lh_build k raw handler [] (lh_initial k) xs) a`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`cap:num`;`sigs:lh_item list`;
    `m:num`;`r:num->num`;`bound:num`;`ps:lh_entry list`;`h:lh_level`;`fs:lh_family list`;
    `us:lh_level list`;`qs:lh_term list`] LH_OWNER_ORIGIN) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_LIVE; LH_PREPARED; LH_REGISTER]; ALL_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `a:lh_tx#lh_item list#(lh_item list)list`;`ys:(lh_tx#lh_item list#(lh_item list)list)list`] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBST_ALL_TAC(ASSUME `l = APPEND xs (CONS (a:lh_tx#lh_item list#(lh_item list)list) ys)`) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`lh_catalog`;`cap:num`;
    `xs:(lh_tx#lh_item list#(lh_item list)list)list`;
    `CONS (a:lh_tx#lh_item list#(lh_item list)list) ys`] LH_MIXED_PREFIX) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_REALIZE_OWNER) THEN
  MAP_EVERY EXISTS_TAC [`sigs:lh_item list`;`m:num`;`bound:num`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_LIVE];
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_COPY_GUARDS]) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM ALL_MEM] THEN MESON_TAC[];
    MATCH_MP_TAC LH_AGREES_TRANS THEN EXISTS_TAC
     `lh_build (k:num->A->bool) raw handler [] (lh_initial k) (APPEND xs (CONS a ys))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LH_RUN_RESTRICT THEN
    EXISTS_TAC `CONS (a:lh_tx#lh_item list#(lh_item list)list) ys` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1(SPEC_ALL LH_PROGRAM_APPEND)]) THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;

(* Use the actual temporary public table of a later block. Its checking
   ceiling may differ from the ceiling for the history of its prefix. *)
let LH_INSTALLED_OWNER = prove
 (`!k:num->A->bool raw handler l cap m r bound gs keys hits wide vs packs out fs us qs zs d.
    let e = lh_record_run [] l and y = lh_build k raw handler [] (lh_initial k) l in
    let ps = lh_pars (HD gs) and h = lh_height (HD gs) in
    let w = lh_root_table k y e m r bound gs wide ps h vs in
    oc_sizes k /\ lh_program lh_catalog cap [] l /\
    lh_ax k raw handler [] (lh_initial k) l /\ lh_remaining k raw handler [] (lh_initial k) l /\
    lh_install e m r bound gs keys hits wide vs packs out /\
    MEM (lh_nested fs us qs) keys /\ lh_walk_fields k y r (\j. lh_star k) ps zs d
    ==> ?xs a ys. l = APPEND xs (CONS a ys) /\
          lh_owner_at k w r ps d fs us qs (lh_record_run [] xs)
            (lh_build k raw handler [] (lh_initial k) xs) a`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`k:num->A->bool`;`raw:lh_symbol->A`;
    `handler:lh_item list->(lh_symbol->A list->A)->lh_tx#lh_item list#(lh_item list)list->
             lh_symbol->A list->A`;`lh_catalog`;`cap:num`;`[]:lh_item list`;
    `lh_initial (k:num->A->bool)`] LH_MIXED_RUN) THEN
  ASM_REWRITE_TAC[LH_LIVE_EMPTY; LH_INDEXED; MEM] THEN STRIP_TAC THEN
  ABBREV_TAC `y = lh_build (k:num->A->bool) raw handler [] (lh_initial k) l` THEN
  ABBREV_TAC `e = lh_record_run [] l` THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`e:lh_item list`;
    `m:num`;`r:num->num`;`bound:num`;`gs:lh_family list`;`keys:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] LH_ROOT_LIVE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LH_INDEXED] THEN STRIP_TAC THEN
  ABBREV_TAC `w = lh_root_table (k:num->A->bool) y e m r bound gs wide (lh_pars (HD gs))
                  (lh_height (HD gs)) vs` THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SPECIALIZED_OWNER) THEN
  MAP_EVERY EXISTS_TAC [`cap:num`;`APPEND e (lh_permit r (lh_headers m gs))`;
    `m:num`;`bound:num`;`lh_height (HD gs)`] THEN
  EXPAND_TAC "e" THEN EXPAND_TAC "y" THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LH_HEADER_PERSISTENCE THEN ASM_MESON_TAC[LH_CHECK_FAMILIES];
    ASM_MESON_TAC[LH_PARAMS_AGREE; LH_BLOCK_CONTEXT; LH_LIVE];
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_EXPANSION]) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM ALL_MEM] THEN ASM_MESON_TAC[]]);;
