let LH_QUOTIENT_ROLES = new_definition
 `lh_quotient_roles = [lh_r_quot;lh_r_mk;lh_r_qlift;lh_r_qind]`;;

let LH_QUOTIENT_SCHEME_AT = prove
 (`!e out op n t. lh_stable_roles e out /\ MEM op lh_quotient_roles /\ lh_prim_scheme e op n t
    ==> lh_quot_scheme out op n t`,
  REWRITE_TAC[LH_QUOTIENT_ROLES;LH_PRIM_SCHEME;LH_OPS;MEM;LH_STABLE_ROLES] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[LH_QUOT_SCHEME;distinctness "lh_role";LH_QAT;LH_RESPECT] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q ->
    let th = MATCH_MP (REWRITE_RULE[IMP_CONJ] p) q in
    if is_forall(concl th) || is_imp(concl th) then ASM_SIMP_TAC[th;MEM]
    else failwith "role")));;

let LH_PROGRAM_READS_KEY = prove
 (`!l limit c ns t. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ MEM (lh_sig c (LENGTH ns) t) e /\
    MEM (lh_checked c ns) e
    ==> lh_reads (lh_vocab e) (lh_from_list ns) t`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_prepared [] /\ lh_indexed []` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LH_INDEXED; MEM; LH_PREPARED; LH_REGISTER; LH_LISTED; LH_BOUND_NAMES;
      LH_ENV_SUPPORT; LH_EXPORT]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_env_support (lh_record_run [] l)` MP_TAC THENL
   [ASM_MESON_TAC[LH_ALL_KEYS;LH_PREPARED]; ALL_TAC] THEN
  REWRITE_TAC[LH_ENV_SUPPORT] THEN DISCH_THEN(MP_TAC o SPECL
    [`lh_value_req c ns t`;`lh_from_list ns`]) THEN
  REWRITE_TAC[LH_SUPPORTED; LH_EXPORT] THEN ASM_MESON_TAC[]);;

let LH_QUOTIENT_SIGNATURE = prove
 (`!l limit op c ns. let e = lh_record_run [] l in
    lh_program lh_catalog limit [] l /\ MEM op lh_quotient_roles /\
    MEM (lh_roleof op c) e /\ MEM (lh_checked c ns) e
    ==> ?t. (!j u. MEM (lh_sig c j u) e <=> j = LENGTH ns /\ u = t) /\
            lh_quot_scheme e op (LENGTH ns) t /\ lh_reads (lh_vocab e) (lh_from_list ns) t`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;
    `op:lh_role`;`c:num`;`ns:num list`] (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_BUILTIN_WITNESS)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `MEM op lh_quotient_roles` THEN
    REWRITE_TAC[LH_QUOTIENT_ROLES;LH_BASE_ROLE;APPEND;LH_NAT_ROLES;LH_BOOL_ROLES;MEM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[distinctness "lh_role"]; ALL_TAC] THEN
  STRIP_TAC THEN EXISTS_TAC `t:lh_term` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_QUOTIENT_SCHEME_AT THEN EXISTS_TAC `lh_record_run [] xs` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_PREFIX_ROLES THEN ASM_MESON_TAC[];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_PROGRAM_READS_KEY) THEN
    MAP_EVERY EXISTS_TAC [`limit:num`;`c:num`] THEN ASM_MESON_TAC[]]);;

let LH_HISTORY_QUOTIENT_KEYS = prove
 (`!l limit op c ns. let e = lh_record_run [] l and s = lh_from_list ns in
    lh_program lh_catalog limit [] l /\ MEM op lh_quotient_roles /\
    MEM (lh_roleof op c) e /\ MEM (lh_checked c ns) e
    ==> (~(op = lh_r_quot) ==> MEM (lh_checked (lh_id_of e lh_r_quot) [s 0]) e) /\
        (op = lh_r_qind ==> MEM (lh_checked (lh_id_of e lh_r_mk) [s 0]) e) /\
        (op = lh_r_qlift ==>
            MEM (lh_checked (lh_id_of e lh_r_identity) [s 1]) e /\
            MEM (lh_checked (lh_id_of e lh_r_refl) [s 1]) e)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    STRIP_ASSUME_TAC(MATCH_MP (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_QUOTIENT_SIGNATURE) th)) THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_QUOTIENT_KEYS) THEN
  MAP_EVERY EXISTS_TAC [`limit:num`;`LENGTH (ns:num list)`;`t:lh_term`] THEN
  ASM_REWRITE_TAC[ETA_AX]);;
