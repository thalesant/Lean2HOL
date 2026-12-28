(* A typed path to a proposition, including every intermediate section. *)
let LH_TELESCOPE_TO_PROP = prove
 (`!es k:num->A->bool w e m r cap g z j.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders es /\
    lh_n2 e m r cap g es /\
    (!d. lh_fits k w r (APPEND g es) d ==> lh_el k (lh_eval k w r d z) = lh_class k 0) /\
    (!d. lh_fits k w r (APPEND g es) d ==> lh_eval k w r d z IN lh_class k j)
    ==> !d xs u y. lh_fits k w r g d /\ lh_walk_fields k w r d es xs u /\
       y IN lh_el k (lh_eval k w r d (lh_close es z))
       ==> lh_to_prop k y xs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LH_WALK_FIELDS; LH_CLOSE; ITLIST; APPEND_NIL] THEN MESON_TAC[LH_TO_PROP]; ALL_TAC] THEN
  REWRITE_TAC[LH_BINDERS; ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`g:lh_entry list`;`a:lh_term`;`t:lh_entry list`] LH_N2_HEAD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `l:num`)) THEN
  let args = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`lh_ext g a`;`z:lh_term`;`j:num`] in
  FIRST_X_ASSUM(MP_TAC o SPECL args) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_BINDERS] THEN REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND] THEN
    ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "tail")] THEN
  MP_TAC(ISPECL (`t:lh_entry list`::args) LH_FORM_CLOSE) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_BINDERS] THEN REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND] THEN
    ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `i:num`)] THEN
  REWRITE_TAC[LH_WALK_FIELDS; LH_ENTRY_INJ; LH_CLOSE; ITLIST; LH_BIND; LH_EVAL] THEN
  REWRITE_TAC[GSYM LH_CLOSE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_TO_PROP] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`l:num`;`i:num`;`lh_eval (k:num->A->bool) w r d a`;
      `\x:A. lh_eval (k:num->A->bool) w r (lh_push x d) (lh_close t z)`] THEN
    ASM_REWRITE_TAC[LH_TYPED] THEN ASM_MESON_TAC[LH_FITS_EXT]; ALL_TAC] THEN
  USE_THEN "tail" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`lh_push (x:A) d`;`u:num->A`] THEN ASM_REWRITE_TAC[LH_FITS_EXT] THEN
  MATCH_MP_TAC LH_APP_IN THEN MAP_EVERY EXISTS_TAC
   [`l:num`;`i:num`;`lh_eval (k:num->A->bool) w r d a`] THEN
  ASM_REWRITE_TAC[LH_TYPED] THEN ASM_MESON_TAC[LH_FITS_EXT]);;

let LH_HEADER_TO_PROP = prove
 (`!k:num->A->bool y old m b cap fs ps h f xs d js z.
    oc_sizes k /\ lh_live k old y /\ lh_check_families old m b cap fs ps h /\
    MEM f fs /\ lh_leval b h = 0 /\
    lh_walk_fields k y b (\j. lh_star k) (lh_pars f) xs d /\
    lh_index_spine k (lh_eval k y b) d (lh_indices f) js /\
    z IN lh_el k (lh_eval k y b (\j. lh_star k) (lh_header f))
    ==> lh_to_prop k z (APPEND xs js)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(CHOOSE_TAC o MATCH_MP LH_WALK_INDEX) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[GSYM ALL_MEM] LH_CHECK_FAMILIES]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF; LH_LEQUIV] o
    GEN_REWRITE_RULE I [LH_HEADER_OK] o C MATCH_MP (ASSUME `MEM (f:lh_family) fs`)) THEN
  MP_TAC(ISPECL [`APPEND (lh_pars f) (lh_indices f)`;`k:num->A->bool`;`y:lh_symbol->A list->A`;
    `old:lh_item list`;`m:num`;`b:num->num`;`cap:num`;`[]:lh_entry list`;
    `lh_sort_tm (lh_height f)`;`SUC 0`] LH_TELESCOPE_TO_PROP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LH_EVAL; LH_EL_POINTS; LH_SORT_CLASS; LH_N2; APPEND] THEN
    ASM_MESON_TAC[LH_LIVE; LH_ALIGN_BINDERS; LH_BINDERS; ALL_APPEND];
    DISCH_THEN MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`\i:num. lh_star (k:num->A->bool)`;`u:num->A`] THEN
    ASM_REWRITE_TAC[LH_FITS_EMPTY] THEN CONJ_TAC THENL [ASM_MESON_TAC[LH_WALK_JOIN]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_HEADER; LH_CLOSE]) THEN ASM_REWRITE_TAC[LH_CLOSE; ITLIST_APPEND]]);;

let LH_ROOT_TO_PROP = prove
 (`!k:num->A->bool y old m b cap fs keys hits wide vs packs out w f xs d js.
    let v = lh_root_table k y old m b cap fs wide (lh_pars (HD fs)) (lh_height (HD fs)) vs in
    oc_sizes k /\ lh_live k old y /\ lh_indexed old /\
    lh_install old m b cap fs keys hits wide vs packs out /\
    lh_agrees (lh_vocab (APPEND old (lh_permit b (lh_headers m fs)))) v w /\
    MEM f fs /\ lh_leval b (lh_height (HD fs)) = 0 /\
    lh_walk_fields k y b (\j. lh_star k) (lh_pars f) xs d /\
    lh_index_spine k (lh_eval k y b) d (lh_indices f) js
    ==> lh_to_prop k (w (lh_global (lh_name f) (list_of_seq b m)) []) (APPEND xs js)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`old:lh_item list`;
    `m:num`;`b:num->num`;`cap:num`;`fs:lh_family list`;`keys:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`packs:lh_pack list`;`out:lh_item list`] LH_ROOT_LIVE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_HEADER_TO_PROP THEN MAP_EVERY EXISTS_TAC
    [`y:lh_symbol->A list->A`;`old:lh_item list`;`m:num`;`b:num->num`;`cap:num`;`fs:lh_family list`;
     `lh_pars (HD fs)`;`lh_height (HD fs)`;`f:lh_family`;`d:num->A`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `lh_agrees (lh_vocab old) (y:lh_symbol->A list->A) w` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_AGREES_TRANS THEN EXISTS_TAC
      `lh_root_table (k:num->A->bool) y old m b cap fs wide (lh_pars (HD fs)) (lh_height (HD fs)) vs` THEN
    ASM_MESON_TAC[LH_AGREES; LH_VOCAB_APPEND; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_reads (lh_vocab old) b (lh_header f)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_OWNER_SCOPE; LH_LIVE; REWRITE_RULE[GSYM ALL_MEM] LH_CHECK_FAMILIES]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MEM_EXISTS_EL]) THEN
  ASM_MESON_TAC[LH_HEADER_MEMBER; LH_LIVE_AGREE; LH_EVAL_AGREE]);;
