(* Application counterpart of LH_PREFIX_EXT, using the same suffix formation proof. *)
let LH_RUN_TELESCOPE = prove
 (`!es k:num->A->bool w e m r cap g f z j.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_binders es /\
    lh_n2 e m r cap g es /\
    (!d. lh_fits k w r (APPEND g es) d ==>
         lh_eval k w r d z IN lh_class k j /\ f d IN lh_el k (lh_eval k w r d z))
    ==> !d xs u. lh_fits k w r g d /\ lh_walk_fields k w r d es xs u
      ==> lh_run_args k (lh_curry_telescope k w r d es f) xs = f u`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LH_WALK_FIELDS; LH_CURRY_TELESCOPE] THEN MESON_TAC[LH_RUN_ARGS]; ALL_TAC] THEN
  REWRITE_TAC[LH_BINDERS; ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`g:lh_entry list`;`a:lh_term`;`t:lh_entry list`] LH_N2_HEAD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `l:num`)) THEN
  let args = [`k:num->A->bool`;`w:lh_symbol->A list->A`;`e:lh_item list`;`m:num`;
    `r:num->num`;`cap:num`;`lh_ext g a`;`f:(num->A)->A`;`z:lh_term`;`j:num`] in
  FIRST_X_ASSUM(MP_TAC o SPECL args) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_BINDERS] THEN REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND] THEN
    ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (`t:lh_entry list`::args) LH_TYPED_ABSTRACT) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_BINDERS] THEN REWRITE_TAC[LH_EXT; GSYM APPEND_ASSOC; APPEND] THEN
    ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `i:num`)] THEN
  REWRITE_TAC[LH_CURRY_TELESCOPE_STEP; LH_WALK_FIELDS; LH_ENTRY_INJ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`l:num`;`i:num`;`lh_eval (k:num->A->bool) w r d a`;
      `\x:A. lh_eval k w r (lh_push x d) (lh_close t z)`;
      `\x:A. lh_curry_telescope k w r (lh_push x d) t f`] LH_BETA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_TYPED; LH_SECTION] THEN ASM_MESON_TAC[LH_FITS_EXT];
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[LH_RUN_ARGS] THEN ASM_MESON_TAC[LH_FITS_EXT]]);;

let LH_WALK_SEQUENCE = prove
 (`!zs k:num->A->bool w r d ys u. lh_walk_fields k w r d zs ys u ==>
      REVERSE (list_of_seq u (LENGTH zs)) = ys /\
      lh_index_spine k (lh_eval k w r) d zs ys`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_WALK_FIELDS; LENGTH; list_of_seq;
    REVERSE_APPEND; REVERSE; APPEND; LH_INDEX_SPINE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[CONS_11] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`t:lh_entry list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
       `lh_push (x:A) d`;`xs:A list`;`u:num->A`;`0`] LH_WALK_FIELDS_OFFSET) THEN
      ASM_REWRITE_TAC[ADD_CLAUSES; LH_PUSH];
    ASM_MESON_TAC[];
    MAP_EVERY EXISTS_TAC [`a:lh_term`;`x:A`;`xs:A list`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

let LH_FITS_READ = prove
 (`!zs k:num->A->bool w r g u. lh_binders zs /\ lh_fits k w r (APPEND g zs) u ==>
     ?d ys. lh_fits k w r g d /\ lh_walk_fields k w r d zs ys u`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_BINDERS; ALL; APPEND_NIL; LH_WALK_FIELDS] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
    `lh_ext g a`;`u:num->A`]) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `h = lh_assume a`]) THEN ASM_REWRITE_TAC[LH_BINDERS; LH_EXT; GSYM APPEND_ASSOC; APPEND]; STRIP_TAC] THEN
  SUBGOAL_THEN `d = lh_push (d 0:A) (d o SUC)` MP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN INDUCT_TAC THEN REWRITE_TAC[o_THM; LH_PUSH]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(GEN_REWRITE_RULE RAND_CONV [th] (ASSUME `lh_fits (k:num->A->bool) w r (lh_ext g a) d`))) THEN
  REWRITE_TAC[LH_FITS_EXT] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`(d:num->A) o SUC`;`CONS (d 0:A) ys`] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`a:lh_term`;`d 0:A`;`ys:A list`] THEN
  SUBGOAL_THEN `lh_push (d 0:A) (d o SUC) = d` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN INDUCT_TAC THEN REWRITE_TAC[o_THM; LH_PUSH]; ASM_REWRITE_TAC[]]);;
