(* Index domains are compared one binder at a time. Equality of
   interpreted products alone need not give this equivalence. *)
let LH_SUPPLY_INDICES = prove
 (`!es k:num->A->bool w v r b d u us S l s t js.
    lh_binders es /\ lh_scope l (lh_close es t) /\
    lh_uscope (LENGTH us) (lh_close es t) /\ lh_reads S b (lh_close es t) /\
    lh_agrees S v w /\ list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    (!i. i < l ==> lh_eval k w r d (s i) = u i)
    ==> (lh_index_spine k (lh_eval k w r) d (lh_tsub s (lh_tinst (lh_actuals us) es)) js <=>
         lh_index_spine k (lh_eval k v b) u es js)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LH_TINST; LH_TMAP; MAP; LH_TSUB; LH_INDEX_SPINE]; ALL_TAC] THEN
  REWRITE_TAC[LH_BINDERS; ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBST_ALL_TAC(ASSUME `h = lh_assume a`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_CLOSE; ITLIST; LH_BIND; GSYM LH_BINDERS]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM LH_CLOSE; LH_SCOPE; LH_READS; LH_USCOPE; LH_PARAMS;
    IN_UNION; FORALL_AND_THM; TAUT `(p \/ q ==> a) <=> (p ==> a) /\ (q ==> a)`]) THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d (lh_sub s (lh_inst (lh_actuals us) a)) =
      lh_eval k v b u a` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_SUPPLY_EVAL THEN MAP_EVERY EXISTS_TAC [`S:lh_symbol->bool`;`l:num`] THEN
    ASM_REWRITE_TAC[LH_USCOPE]; ALL_TAC] THEN
  REWRITE_TAC[LH_TINST; LH_TMAP; MAP; LH_TSUB; LH_EMAP; LH_INDEX_SPINE; LH_ENTRY_INJ;
    UNWIND_THM1] THEN
  CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
  ASM_REWRITE_TAC[GSYM LH_INST; GSYM LH_TMAP; GSYM LH_TINST] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`S:lh_symbol->bool`;`SUC l`;`t':lh_term`] THEN
  ASM_REWRITE_TAC[] THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[LH_LIFT_CLAUSES; LH_PUSH; LT_SUC; LH_EVAL; LH_EVAL_RENAME; LH_PUSH_SUC]);;

let LH_K52_SUPPLIES = prove
 (`!k:num->A->bool w e m r cap ps us qs f d.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r ps d /\
    lh_k52 e m r cap ps us qs f
    ==> ?a t. lh_decl e m r cap (lh_name f) us a /\ LENGTH qs = LENGTH (lh_pars f) /\
              lh_supplied k w r d a qs t`,
  REWRITE_TAC[LH_K52; LET_DEF; LET_END_DEF; LH_PREFIX;
    LH_REALIZATION; LH_MEETS; LH_STABLE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:lh_symbol->A list->A`) THEN
  REWRITE_TAC[LH_AGREES_REFL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?q. lh_premises (k:num->A->bool) w r q (lh_derives e m r cap)`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LH_PREMISES] THEN
    ASM_MESON_TAC[REWRITE_RULE[SUBSET; IN] LH_DERIVATION_SOUND];
    ASM_MESON_TAC[LH_SPINE_VALUES]]);;

let LH_OWNER_SCOPE = prove
 (`!e n b cap ps h f.
    lh_prepared e /\ lh_header_ok e n b cap ps h f
    ==> lh_binders (lh_pars f) /\ lh_binders (lh_indices f) /\
        lh_scope 0 (lh_header f) /\ lh_uscope n (lh_header f) /\
        lh_reads (lh_vocab e) b (lh_header f)`,
  REWRITE_TAC[LH_HEADER_OK; LET_DEF; LET_END_DEF; LH_FORM; LH_TYPE_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_SCOPED; ALL; LENGTH] o MATCH_MP LH_EQ_SUPPORT) THEN
  SUBGOAL_THEN `lh_known e b (lh_derives e n b cap)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_DERIVATION_SUPPORT; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS];
    ASM_MESON_TAC[LH_ALIGN_BINDERS; LH_KNOWN_EQ]]);;

(* Bring K.52 back to the shared parameters of the earlier group.
   The walk is obtained before asking for any legal index list. *)
let LH_K52_WALK = prove
 (`!k:num->A->bool w v e old m r cap g us qs f d b bound ps h.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    lh_k52 e m r cap g us qs f /\
    (!a. lh_decl e m r cap (lh_name f) us a ==> a = lh_inst (lh_actuals us) (lh_header f)) /\
    lh_live k old v /\ lh_agrees (lh_vocab old) v w /\
    list_of_seq b (LENGTH us) = MAP (lh_leval r) us /\
    lh_header_ok old (LENGTH us) b bound ps h f
    ==> ?u. lh_walk_fields k v b (\j. lh_star k) ps (MAP (lh_eval k w r d) qs) u /\
          (!i. i < LENGTH qs ==> lh_eval k w r d (lh_feed lh_var qs i) = u i) /\
          (!js. lh_index_spine k (lh_eval k w r) d (lh_indices (lh_special g us qs f)) js <=>
                lh_index_spine k (lh_eval k v b) u (lh_indices f) js)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;
     `m:num`;`r:num->num`;`cap:num`;`g:lh_entry list`;`us:lh_level list`;
     `qs:lh_term list`;`f:lh_family`;`d:num->A`] LH_K52_SUPPLIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_prepared old /\
    lh_realization (k:num->A->bool) v old (LENGTH (us:lh_level list)) b bound` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_LIVE]; ALL_TAC] THEN
  FIRST_ASSUM(fun a -> FIRST_ASSUM(fun b ->
    STRIP_ASSUME_TAC(MATCH_MP LH_OWNER_SCOPE (CONJ a b)))) THEN
  SUBGOAL_THEN `a = lh_inst (lh_actuals us) (lh_header f)` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_HEADER]) THEN
  MP_TAC(ISPECL [`lh_pars f`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
    `v:lh_symbol->A list->A`;`r:num->num`;`b:num->num`;`d:num->A`;
    `\j:num. lh_star (k:num->A->bool)`;`us:lh_level list`;`lh_vocab old`;
    `lh_close (lh_indices f) (lh_sort_tm (lh_height f))`;`qs:lh_term list`;`t:lh_term`] LH_SUPPLIED_WALK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `y:num->A` THEN
  SUBGOAL_THEN `!i. i < LENGTH (lh_pars f) ==>
       lh_eval (k:num->A->bool) w r d (lh_feed lh_var qs i) = y i` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_WALK_COORDINATES]; ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ps:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
       `old:lh_item list`;`LENGTH (us:lh_level list)`;`b:num->num`;`bound:num`;
       `[]:lh_entry list`;`lh_pars f`;`\j:num. lh_star (k:num->A->bool)`;
       `MAP (lh_eval (k:num->A->bool) w r d) qs`;`y:num->A`] LH_ALIGN_WALK) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HEADER_OK]) THEN
    ASM_REWRITE_TAC[LH_FITS_EMPTY];
    GEN_TAC THEN REWRITE_TAC[LH_SPECIAL; LH_INDICES; LH_TOPEN] THEN
    MATCH_MP_TAC LH_SUPPLY_INDICES THEN MAP_EVERY EXISTS_TAC
     [`lh_vocab old`;`LENGTH (lh_pars f)`;`lh_sort_tm (lh_height f)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[LH_CLOSE_SCOPE; ADD_CLAUSES];
      RULE_ASSUM_TAC(REWRITE_RULE[LH_USCOPE; LH_CLOSE_PARAMS; IN_UNION]) THEN
      REWRITE_TAC[LH_USCOPE; LH_CLOSE_PARAMS; IN_UNION] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[LH_READ_TAIL]]]);;
