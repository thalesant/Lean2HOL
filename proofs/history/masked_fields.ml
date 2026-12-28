let LH_BASE_NODE = prove
 (`!k:num->A->bool w b c cs t z.
    let value = w (lh_global c []) [] in
    oc_sizes k /\
    lh_local_laws k 1 (lh_family k c [] 0 1) [] []
      (lh_ctor_meanings k w b (\j. lh_star k) (lh_fam c [] [] (lh_succ lh_zero) cs))
      value t /\
    ALL (\a. lh_fields a = [] \/ lh_fields a = [lh_assume (lh_const_tm c [])]) cs /\
    z IN lh_el k value ==>
    ?i ys. lh_public_node k z c i ys /\ ALL (\y. y IN lh_el k value) ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_LOCAL_LAWS; LH_CTOR_MEANINGS; LH_CTORS] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LENGTH_MAP] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:A` o check (is_iff o snd o dest_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\y. y IN lh_el (k:num->A->bool) ((w:lh_symbol->A list->A) (lh_global c []) [])) ys`
    ASSUME_TAC THENL
   [MATCH_MP_TAC LH_BASE_FIELDS THEN MAP_EVERY EXISTS_TAC
      [`b:num->num`; `EL j (cs:lh_ctor list)`] THEN
    CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN ASM_MESON_TAC[MEM_EL];
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) && rand(concl th) = `ys:A list` &&
          fst(dest_const(fst(strip_comb(concl th)))) = "SND")) THEN
      ASM_SIMP_TAC[EL_MAP]]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_TRACK]) THEN
  MAP_EVERY EXISTS_TAC [`j:num`; `ys:A list`] THEN CONJ_TAC THENL
   [REWRITE_TAC[LH_PUBLIC_NODE] THEN
    MAP_EVERY EXISTS_TAC [`[]:num list`; `0`; `1`; `lh_series (k:num->A->bool) t`] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[LH_IND_CARRIER]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC (ISPECL [`\x. x IN lh_el (k:num->A->bool) ((w:lh_symbol->A list->A) (lh_global c []) [])`;
         `lh_valid (k:num->A->bool)`] ALL_IMP) THEN
      CONJ_TAC THENL [ASM_MESON_TAC[LH_DATA_CLASS; LH_ELEMENT_VALID]; FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC];
    FIRST_ASSUM ACCEPT_TAC]);;

let LH_HISTORY_BASE_SHAPE = prove
 (`!l cap c. lh_program lh_catalog cap [] l /\ lh_numeric_owner (lh_record_run [] l) c
    ==> lh_base_shape (lh_record_run [] l) c`,
  REWRITE_TAC[LH_NUMERIC_OWNER; LH_NAT_ROLES; LH_BOOL_ROLES; LH_PRESENT; ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`; `cap:num`;
                `[]:lh_item list`] LH_BASE_SHAPE_PROGRAM) THEN
  ASM_REWRITE_TAC[MEM] THEN ASM_MESON_TAC[]);;

let LH_MASKED_NODE = prove
 (`!k:num->A->bool raw next cap l z.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler cap l /\ lh_role_mask k w e z ==>
    ?c i ys. lh_public_node k z c i ys /\ ALL (lh_role_mask k w e) ys`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  SUBGOAL_THEN
   `?c. lh_numeric_owner (lh_record_run [] l) c /\
        z IN lh_el (k:num->A->bool)
          (lh_prefix_table k raw (lh_with_roots k next) l (lh_global c []) [])` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LH_NUMERIC_OWNER] THEN FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_ROLE_MASK]) THEN
    REWRITE_TAC[LH_VAL] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_base_shape (lh_record_run [] l) c`
    (STRIP_ASSUME_TAC o REWRITE_RULE[LH_BASE_SHAPE]) THENL
   [ASM_MESON_TAC[LH_HISTORY_BASE_SHAPE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `raw:lh_symbol->A`; `next:lh_item list->(lh_symbol->A list->A)->
    lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`; `cap:num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`; `c:num`; `cs:lh_ctor list`; `nr:num list`]
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_BASE_CASES)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `lh_prefix_table (k:num->A->bool) raw (lh_with_roots k next) l`;
    `b:num->num`; `c:num`; `cs:lh_ctor list`; `t:num->A`; `z:A`]
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_BASE_NODE)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC [`c:num`; `i:num`; `ys:A list`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_NUMERIC_OWNER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
  REWRITE_TAC[GSYM ALL_MEM; LH_ROLE_MASK; LH_VAL] THEN ASM_MESON_TAC[]);;

let LH_MASKED_FIELDS = prove
 (`!k:num->A->bool raw next cap l z c i xs.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let N = lh_role_mask k (lh_prefix_table k raw handler l) e in
    lh_prefix_ready k raw handler cap l /\ N z /\ lh_public_node k z c i xs ==> ALL N xs`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_MASKED_NODE) o CONJ th)) THEN
  ASM_MESON_TAC[LH_PUBLIC_NODE_UNIQUE]);;

let LH_NUMERIC_VIEW = prove
 (`!l cap a.
    let e = lh_record_run [] l in
    lh_program lh_catalog cap [] l /\ lh_nominal e a /\
    lh_numeric_owner e (lh_name (lh_owner a)) ==>
    LENGTH (lh_ctors (lh_spec a)) = 2 /\ lh_pars (lh_owner a) = [] /\
    lh_indices (lh_owner a) = []`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_base_shape (lh_record_run [] l) (lh_name (lh_owner a))`
    (STRIP_ASSUME_TAC o REWRITE_RULE[LH_BASE_SHAPE]) THENL
   [ASM_MESON_TAC[LH_HISTORY_BASE_SHAPE]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_register (lh_record_run [] l)` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_PROGRAM_REGISTER THEN MAP_EVERY EXISTS_TAC [`lh_catalog`; `cap:num`] THEN
    ASM_REWRITE_TAC[LH_REGISTER; LH_LISTED; MEM]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_NOMINAL]) THEN
  SUBGOAL_THEN `lh_listed (lh_record_run [] l)
     (lh_fam (lh_name (lh_owner a)) [] [] (lh_succ lh_zero) cs)` ASSUME_TAC THENL
   [REWRITE_TAC[LH_LISTED] THEN MAP_EVERY EXISTS_TAC [`0`;
      `[lh_fam (lh_name (lh_owner a)) [] [] (lh_succ lh_zero) cs]`; `nr:num list`] THEN
    ASM_REWRITE_TAC[MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_owner a = lh_fam (lh_name (lh_owner a)) [] [] (lh_succ lh_zero) cs`
    ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`lh_owner a`;
       `lh_fam (lh_name (lh_owner a)) [] [] (lh_succ lh_zero) cs`] o
       CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [LH_REGISTER]) THEN
    ASM_REWRITE_TAC[LH_NAME]; ALL_TAC] THEN
  MP_TAC(AP_TERM `LENGTH:num list->num`
    (ASSUME `MAP lh_cname (lh_ctors (lh_spec a)) = MAP lh_cname (lh_ctors (lh_owner a))`)) THEN
  REWRITE_TAC[LENGTH_MAP] THEN
  GEN_REWRITE_TAC ONCE_DEPTH_CONV [ASSUME
    `lh_owner a = lh_fam (lh_name (lh_owner a)) [] [] (lh_succ lh_zero) cs`] THEN
  REWRITE_TAC[LH_CTORS; LH_PARS; LH_INDICES] THEN ASM_MESON_TAC[]);;
