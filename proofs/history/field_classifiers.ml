(* Use the constructor's own checked context. Domain classifiers are
   needed even at prefixes which cannot extend to a complete vector. *)
let LH_CTOR_PATH = prove
 (`!a k:num->A->bool v y e m b cap fs ps h f xs d rho u.
    let env = APPEND e (lh_permit b (lh_headers m fs)) in
    oc_sizes k /\ lh_live k env v /\ lh_agrees (lh_vocab env) v y /\
    lh_check_families e m b cap fs ps h /\ MEM f fs /\ MEM a (lh_ctors f) /\
    lh_walk_fields k v b (\j. lh_star k) ps xs d /\ list_of_seq rho m = list_of_seq b m /\
    (!i. i < LENGTH (lh_pars f) ==> d i = u i)
    ==> lh_binders (lh_fields a) /\ ?is. lh_class_path k y rho u (lh_fields a) is`,
  MATCH_MP_TAC LH_CTOR_INDUCT THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_binders (lh_fields (lh_con a0 a1 a2 a3))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_FIELD_BINDERS]; ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[GSYM ALL_MEM] LH_CHECK_FAMILIES]) THEN
  SUBGOAL_THEN `lh_ctor_ok (APPEND e (lh_permit b (lh_headers m fs))) m b cap fs ps h f
                     (lh_con a0 a1 a2 a3)` MP_TAC THENL
   [ASM_MESON_TAC[]; REWRITE_TAC[LH_CTOR_OK; LET_DEF; LET_END_DEF] THEN STRIP_TAC] THEN
  let env = `APPEND e (lh_permit b (lh_headers m fs))` in
  SUBGOAL_THEN `lh_fits (k:num->A->bool) v b a1 d` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a1:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;`b:num->num`;
      `[]:lh_entry list`;`\j:num. lh_star (k:num->A->bool)`;`xs:A list`;`d:num->A`] LH_WALK_FITS) THEN
    REWRITE_TAC[APPEND; LH_FITS_EMPTY] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[LH_ALIGN_WALK; LH_LIVE; LH_FITS_EMPTY]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_FIELDS]) THEN REWRITE_TAC[LH_FIELDS] THEN
  MP_TAC(ISPECL [`a2:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;env;
    `m:num`;`b:num->num`;`cap:num`;`a1:lh_entry list`] LH_N2_PATH) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_N2; LH_LIVE]; DISCH_THEN(X_CHOOSE_TAC `is:num list`)] THEN
  EXISTS_TAC `is:num list` THEN
  MP_TAC(ISPECL [`a2:lh_entry list`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;env;`m:num`;`b:num->num`;`cap:num`;`a1:lh_entry list`;
    `rho:num->num`;`d:num->A`;`u:num->A`] LH_N2_PARALLEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LH_N2] THEN CONJ_TAC THENL [ASM_MESON_TAC[LH_LIVE]; ALL_TAC] THEN
    SUBGOAL_THEN `lh_header_ok e m b cap ps h f` MP_TAC THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[LH_HEADER_OK; LET_DEF; LET_END_DEF] THEN STRIP_TAC] THEN
    SUBGOAL_THEN `LENGTH (a1:lh_entry list) = LENGTH (lh_pars f)` SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `LENGTH (ps:lh_entry list)` THEN ASM_MESON_TAC[LH_ALIGN_ARITY];
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(fun th -> MATCH_MP_TAC (MATCH_MP (REWRITE_RULE[IMP_CONJ] LH_PARALLEL_PATH) th)) THEN
    ASM_SIMP_TAC[]]);;

let LH_KEPT_FIELD_PATH = prove
 (`!k:num->A->bool y sigs n r bound g d f j us args t rho.
    ~MEM lh_templates sigs /\ lh_keeps_ctor k y sigs f j /\
    lh_decl sigs n r bound (lh_cname (EL j (lh_ctors f))) us t /\
    lh_k52 sigs n r bound g us args f /\
    lh_realization k y sigs n r bound /\ lh_fits k y r g d /\
    lh_prepared sigs /\ list_of_seq rho n = list_of_seq r n
    ==> ?is. lh_class_path k y rho d
      (lh_fields (lh_special_ctor g us args (EL j (lh_ctors f)))) is`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`sigs:lh_item list`;
    `f:lh_family`;`j:num`;`n:num`;`r:num->num`;`bound:num`;`us:lh_level list`;`t:lh_term`]
      LH_KEPT_CALL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBST_ALL_TAC(GSYM (ASSUME `LENGTH (us:lh_level list) = m`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_SITE_HEADER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_CTOR_SITE]) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`w:lh_symbol->A list->A`;
    `sigs:lh_item list`;`e:lh_item list`;`n:num`;`r:num->num`;`bound:num`;`g:lh_entry list`;
    `us:lh_level list`;`args:lh_term list`;`f:lh_family`;`d:num->A`;`b:num->num`;
    `cap:num`;`ps:lh_entry list`;`h:lh_level`] LH_K52_WALK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`y:lh_symbol->A list->A`;`y:lh_symbol->A list->A`;
    `sigs:lh_item list`;`n:num`;`r:num->num`;`bound:num`;`g:lh_entry list`;`us:lh_level list`;
    `args:lh_term list`;`f:lh_family`;`rho:num->num`;`d:num->A`] LH_PACK_FIXED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LH_AGREES]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`EL j (lh_ctors f)`;`k:num->A->bool`;`v:lh_symbol->A list->A`;
    `y:lh_symbol->A list->A`;`e:lh_item list`;`LENGTH (us:lh_level list)`;`b:num->num`;
    `cap:num`;`fs:lh_family list`;`ps:lh_entry list`;`h:lh_level`;`f:lh_family`;
    `MAP (lh_eval (k:num->A->bool) y r d) args`;`u:num->A`;
    `lh_leval rho o lh_actuals us`;
    `lh_eval (k:num->A->bool) y rho d o lh_feed lh_var args`] LH_CTOR_PATH) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_SIMP_TAC[MEM_EL];
      MATCH_MP_TAC LH_ALIGN_REBASE THEN
      MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`e:lh_item list`;`LENGTH (us:lh_level list)`;
        `cap:num`;`[]:lh_entry list`;`lh_pars f`] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_LIVE; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HEADER_OK];
      ASM_REWRITE_TAC[LH_ARGUMENT_KEY];
      GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `i < LENGTH (args:lh_term list)` ASSUME_TAC THENL
       [ASM_MESON_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] LH_K52]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(lh_eval (k:num->A->bool) y r d o lh_feed lh_var args) i` THEN
      CONJ_TAC THENL [ASM_MESON_TAC[o_THM]; CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] LH_PACK_FEED) THEN ASM_REWRITE_TAC[]]];
    STRIP_TAC] THEN
  EXISTS_TAC `is:num list` THEN
  MP_TAC(ISPECL [`lh_fields (EL j (lh_ctors f))`;`k:num->A->bool`;`y:lh_symbol->A list->A`;
    `rho:num->num`;`d:num->A`;`lh_feed lh_var args`;`lh_actuals us`;`[]:lh_term list`]
    LH_SPECIAL_DOMAINS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  REWRITE_TAC[LH_SPECIAL_CTOR; LET_DEF; LET_END_DEF; LH_FIELDS; LH_TOPEN] THEN
  ASM_MESON_TAC[LH_PARALLEL_PATH]);;

let LH_SPECIAL_FIELD_PATH = prove
 (`!k:num->A->bool y l cap sigs m r bound ps h fs us qs f j d rho.
    lh_program lh_catalog cap [] l /\
    lh_same_keys (lh_record_run [] l) sigs /\ ~MEM lh_templates sigs /\
    lh_copy_guards (lh_record_run [] l) sigs m r bound ps h (lh_nested fs us qs) /\
    MEM f fs /\ j < LENGTH (lh_ctors f) /\
    lh_keeps_ctor k y sigs f j /\ lh_realization k y sigs m r bound /\
    lh_fits k y r ps d /\ lh_prepared sigs /\ list_of_seq rho m = list_of_seq r m
    ==> ?is. lh_class_path k y rho d
        (lh_fields (lh_special_ctor ps us qs (EL j (lh_ctors f)))) is`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_KEPT_FIELD_PATH THEN
  MAP_EVERY EXISTS_TAC [`sigs:lh_item list`;`m:num`;`r:num->num`;`bound:num`;
    `lh_inst (lh_actuals us) (lh_con_type (LENGTH us) f (EL j (lh_ctors f)))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_COPY_CTOR_DECL THEN MAP_EVERY EXISTS_TAC
      [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`cap:num`;`ps:lh_entry list`;
       `h:lh_level`;`fs:lh_family list`;`qs:lh_term list`] THEN ASM_SIMP_TAC[MEM_EL];
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [REWRITE_RULE[GSYM ALL_MEM; LET_DEF; LET_END_DEF] LH_COPY_GUARDS]) THEN ASM_MESON_TAC[]]);;

let LH_COPY_FIELD_PATH = prove
 (`!k:num->A->bool w y e l limit sigs m r cap ps h gs us qs f j d rho.
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_prepared e /\ lh_indexed e /\ lh_same_keys e sigs /\ lh_vocab e SUBSET lh_vocab sigs /\
    lh_agrees (lh_vocab e) w y /\ lh_ctor_data k w e /\ lh_live k sigs y /\
    lh_copy_guards e sigs m r cap ps h (lh_nested gs us qs) /\
    MEM f gs /\ j < LENGTH (lh_ctors f) /\ lh_fits k y r ps d /\
    list_of_seq rho m = list_of_seq r m
    ==> ?is. lh_class_path k y rho d
        (lh_fields (lh_special_ctor ps us qs (EL j (lh_ctors f)))) is`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`y:lh_symbol->A list->A`;
    `e:lh_item list`;`sigs:lh_item list`;`f:lh_family`] LH_EARLIER_CTOR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_COPY_GUARDS]) THEN
    ASM_MESON_TAC[LH_LISTED]; STRIP_TAC] THEN
  MATCH_MP_TAC LH_SPECIAL_FIELD_PATH THEN MAP_EVERY EXISTS_TAC
   [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`sigs:lh_item list`;
    `m:num`;`r:num->num`;`cap:num`;`h:lh_level`;`gs:lh_family list`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_LIVE; LH_PREPARED; LH_REGISTER]);;
