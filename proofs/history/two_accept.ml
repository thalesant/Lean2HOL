(* Keep the stored types and row body visible until their own proofs. *)
let LH_TWO_CON = new_definition
 `lh_two_con = lh_con 1 [] lh_two_fields [lh_var 1;lh_var 0]`;;

let LH_TWO_ENV = prove
 (`!r. lh_permit r lh_two_out =
    [lh_sig 0 0 (lh_header lh_two_family);
     lh_sig 1 0 (lh_con_type 0 lh_two_family lh_two_con);
     lh_block 0 [lh_two_family] [0];
     lh_sig 2 0 (lh_peer_type [] lh_two_views (lh_succ lh_zero) 0);
     lh_group 0 (lh_succ lh_zero) lh_two_views [2] [lh_row_body [] lh_two_views [2] 0];
     lh_checked 0 [];lh_checked 1 [];lh_checked 2 []]`,
  REWRITE_TAC ([LH_TWO_OUT; LH_PUBLISH; LH_STORED_SIGS; LH_TWO_CON]
    @ lh_two_generated));;

let LH_TWO_NO_ROLES = prove
 (`!r. ~lh_present (lh_permit r lh_two_out) lh_nat_roles /\
        ~lh_present (lh_permit r lh_two_out) lh_bool_roles /\
        ~lh_present (lh_permit r lh_two_out) [lh_r_quot;lh_r_mk]`,
  REWRITE_TAC[LH_TWO_ENV; LH_NAT_ROLES; LH_BOOL_ROLES; LH_PRESENT; ALL;
    MEM; distinctness "lh_item"]);;

let LH_TWO_POLICY = prove
 (`!k:num->A->bool w r J.
    ~FST (lh_public_policy k w (lh_permit r lh_two_out) J
            0 (lh_succ lh_zero) lh_two_views [2] 0 [])`,
  REWRITE_TAC[LH_PUBLIC_POLICY; LH_STRUCTURE_MODE; LH_K_GUARD; LH_NUMERIC_OWNER;
    LH_TWO_NO_ROLES; LET_DEF; LET_END_DEF; LH_TWO_VIEWS; EL; HD; LH_SPEC;
    LH_OWNER; LH_TWO_FAMILY; LH_CTORS; LH_INDICES; LH_TWO_FIELDS; NOT_CONS_NIL;
    LH_HEIGHT; LH_LEQUIV; LH_LEVAL; NOT_SUC; FST]);;

let LH_TWO_FULL_BANK = prove
 (`!k:num->A->bool w r J d tag.
    let e = lh_permit r lh_two_out in
    let D = lh_group_instruction k w (\x. F) J d (lh_public_policy k w e J) in
    ?G. lh_issued_notes k w e (\x. F) J d tag D G /\
        G (lh_global 0 []) = {} /\
        G (lh_global 1 []) =
         lh_curry_notes (\x. F) (lh_slot_build 1 0) [] (\i. {}) 2 /\
        G (lh_global 2 []) =
         lh_ordinary_entry k w (\x. F) J G d 0 lh_two_views [2] 0 []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`[lh_two_record r]`;
    `3`;`\x:A. F`;`J:num->num`;`d:num->A`;`tag:num`;
    `lh_public_policy (k:num->A->bool) w (lh_permit r lh_two_out) J`]
    LH_HISTORY_NOTE_BANK) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PROGRAM; LH_TWO_CHECK; LH_RECORD_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:lh_symbol->A lh_note->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `G:lh_symbol->A lh_note->bool` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`0`;`[lh_two_family]`;`[0]`;`lh_two_family`;`[]:num list`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`0`;`lh_succ lh_zero`;`lh_two_views`;`[2]`;
     `[lh_row_body [] lh_two_views [2] 0]`;`0`;`[]:num list`]) THEN
  REWRITE_TAC[LH_GROUP_INSTRUCTION; LET_DEF; LET_END_DEF; LH_TWO_POLICY] THEN
  REWRITE_TAC[LH_TWO_ENV; MEM; LENGTH; EL; HD; LT_0] THEN DISCH_TAC THEN
  REWRITE_TAC[LH_TWO_FAMILY; LH_NAME; LH_CTORS; MEM; FORALL_UNWIND_THM2;
    LH_CTOR_INSTRUCTION; LH_PARS; LH_CNAME; LH_FIELDS; LH_TWO_FIELDS;
    LENGTH; ARITH] THEN ASM_REWRITE_TAC[]);;

let LH_TWO_PUBLIC_CALL = prove
 (`!k:num->A->bool w J d G m f u v a b x y z s t.
    G (lh_global 1 []) =
       lh_curry_notes (\x. F) (lh_slot_build 1 0) [] (\i. {}) 2 /\
    G (lh_global 2 []) =
       lh_ordinary_entry k w (\x. F) J G d 0 lh_two_views [2] 0 []
    ==> lh_asks [m;f;a;b;z] [u;v;x;y;lh_asks [a;b] [s;t] (G (lh_global 1 []))]
          (G (lh_global 2 [])) = lh_ask (lh_ask v a s) b t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:A. F`;`1`;`[]:A list`;`[a:A;b]`;
    `[]:(A lh_note->bool)list`;`[s:A lh_note->bool;t]`] LH_SLOT_BUILD_CALL) THEN
  REWRITE_TAC[APPEND; LENGTH; ALL2; LH_ADMISSIBLE; ARITH] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`\i:num. 0`;`\x:A. F`;
    `J:num->num`;`G:lh_symbol->A lh_note->bool`;`d:num->A`;
    `[lh_two_record (\i. 0)]`;`3`;`0`;`lh_succ lh_zero`;`lh_two_views`;`[2]`;
    `[lh_row_body [] lh_two_views [2] 0]`;`0`;`0`;`0`;`[]:lh_level list`;
    `[m:A;f]`;`[u:A lh_note->bool;v]`;`[a:A;b]`;`[x:A lh_note->bool;y]`;
    `z:A`;`[a:A;b]`;`lh_slot_vector [s:A lh_note->bool;t]`] LH_HISTORY_ROW_STACK) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_PROGRAM; LH_TWO_CHECK; LH_RECORD_RUN;
    LH_TWO_ENV; MEM; LH_ROW_AT; LH_TWO_LAYOUT; LENGTH; ALL2; LH_ADMISSIBLE;
    APPEND; MAP; LT_0; EL; HD; LH_TWO_FIELDS; ARITH; LH_FORMALS; list_of_seq] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LH_TWO_BODY; LH_INST; LH_MAP_LEVELS; LH_ROW_NOTES; LH_NOTES; LH_FIELD_NOTES;
    LH_ROW_VALUES; LH_EVAL; LH_MASK; LENGTH; ARITH_RULE `2 = SUC(SUC 0)`;
    ARITH_RULE `1 = SUC 0`; SUB_SUC; SUB_0; LT_0; LT_SUC; LT_REFL; CONJUNCT1 LT;
    EL; HD; TL] THEN
  SIMP_TAC[LH_SLOT_SLICE; LENGTH; LT_SUC; LT_0; EL; HD; TL]);;

(* Exercise the issued entries at the actual constructor, keeping both
   index records empty. The observer's initial stack u is independent
   of the stack at the call. *)
let LH_TWO_ACCEPT = prove
 (`!k:num->A->bool raw s r J d h u tag.
    let w = lh_two_table k raw s and e = lh_permit s lh_two_out in
    let D = lh_group_instruction k w (\x. F) J u (lh_public_policy k w e J)
    and E = lh_eval k w r d and a = lh_top k and b = lh_bot k in
    let C = w (lh_global 1 []) [] and P = w (lh_global 2 []) [] in
    let z = lh_run_args k C [a;a] and z' = lh_run_args k C [a;b] in
    oc_sizes k ==>
      ~(b = a) /\
      lh_run_args k P [E lh_two_motive;E lh_two_method;a;b;z'] = b /\
      lh_run_args k P [E lh_two_motive;E lh_two_method;a;a;z] = a /\
      ?G. lh_issued_notes k w e (\x. F) J u tag D G /\
          let R = lh_notes k w r (\x. F) J G d h in
          lh_asks [E lh_two_motive;E lh_two_method;a;a;z]
            [R lh_two_motive;R lh_two_method;{};{};
             lh_asks [a;a] [{};{lh_stop 7 []}] (G (lh_global 1 []))]
            (G (lh_global 2 [])) = {lh_stop 7 []}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_top (k:num->A->bool) IN lh_class k 0 /\ lh_bot k IN lh_class k 0`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_POINTS_DISTINCT; REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_EVALUATE] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`lh_two_table (k:num->A->bool) raw s`;`s:num->num`;
    `J:num->num`;`u:num->A`;`tag:num`] (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_TWO_FULL_BANK)) THEN
  DISCH_THEN(X_CHOOSE_THEN `G:lh_symbol->A lh_note->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `G:lh_symbol->A lh_note->bool` THEN
  ASM_SIMP_TAC[REWRITE_RULE[IMP_CONJ] (ISPECL [`k:num->A->bool`;
    `lh_two_table (k:num->A->bool) raw s`;`J:num->num`;`u:num->A`] LH_TWO_PUBLIC_CALL)] THEN
  SIMP_TAC[LH_TWO_METHOD; LH_NOTES; LH_EVAL; LH_LEVAL; LH_MASK; LH_PUSH;
    LH_ASK_TABULATE; LH_FLOW_BASE; LH_ADMISSIBLE;
    MATCH_MP LH_TWO_POINT (ASSUME `oc_sizes (k:num->A->bool)`)]);;
