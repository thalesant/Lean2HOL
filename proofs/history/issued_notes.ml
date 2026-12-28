(* The history assigns every non-peer instruction. The peer policy
   receives the actual group, component ordinal and numerical tuple. *)
let LH_ITEM_INSTRUCTION = new_recursive_definition LH_ITEM_RECURSION
 `(!c m t k:num->A->bool w N J d tag D name ns.
     lh_item_instruction (lh_sig c m t) k w N J d tag D name ns =
       (\G:lh_symbol->A lh_note->bool. {}:A lh_note->bool)) /\
  (!c m t k:num->A->bool w N J d tag D name ns.
     lh_item_instruction (lh_delta c m t) k w N J d tag D name ns =
       (\G. lh_notes k w (lh_from_list ns) N J G d (\i. {}) t)) /\
  (!m fs nr k:num->A->bool w N J d tag D name ns.
     lh_item_instruction (lh_block m fs nr) k w N J d tag D name ns =
       lh_block_instruction N fs name) /\
  (!n v vs peers rows k:num->A->bool w N J d tag D name ns.
     lh_item_instruction (lh_group n v vs peers rows) k w N J d tag D name ns =
       D n v vs peers (lh_public_index peers name) ns) /\
  (!op c k:num->A->bool w N J d tag D name ns.
     lh_item_instruction (lh_roleof op c) k w N J d tag D name ns =
       (\G. lh_q_bank N tag (if op = lh_r_mk then 0 else if op = lh_r_qind then 1 else 2))) /\
  (!c us k:num->A->bool w N J d tag D name ns.
     lh_item_instruction (lh_checked c us) k w N J d tag D name ns = (\G. {})) /\
  (!k:num->A->bool w N J d tag D name ns.
     lh_item_instruction lh_templates k w N J d tag D name ns = (\G. {}))`;;

let LH_ITEM_RULES = prove
 (`!t k:num->A->bool w N J d tag D c ns.
    (!n v vs peers i us. lh_instruction (D n v vs peers i us))
    ==> lh_instruction (lh_item_instruction t k w N J d tag D c ns)`,
  MATCH_MP_TAC LH_ITEM_INDUCT THEN
  SIMP_TAC[LH_ITEM_INSTRUCTION; LH_CONSTANT_INSTRUCTION; LH_PURE_EMPTY;
    LH_TERM_INSTRUCTION; LH_QUOT_INSTRUCTION; LH_BLOCK_INSTRUCTION_AT]);;

let LH_ISSUED_NOTES = new_definition
 `lh_issued_notes (k:num->A->bool) w e N J d tag D G <=>
   (!z. lh_pure (G z)) /\
   (!t c ns. MEM t e /\ MEM c (lh_entry_names t) ==>
        G (lh_global c ns) = lh_item_instruction t k w N J d tag D c ns G) /\
   (lh_present e lh_text_roles ==>
        lh_string_notes k w e (\i. 0) N J G d (\i. {})) /\
   (~lh_present e lh_text_roles ==> !bs. G (lh_bytes bs) = {})`;;

let LH_ISSUED_NOTES_EXISTS = prove
 (`!k:num->A->bool w l cap N J d tag D.
    lh_program lh_catalog cap [] l /\
    (!n v vs peers i ns. lh_instruction (D n v vs peers i ns))
    ==> ?G. lh_issued_notes k w (lh_record_run [] l) N J d tag D G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`; `cap:num`;
    `\t c ns. lh_item_instruction t (k:num->A->bool) w N J d tag D c ns`;
    `\bs. if lh_present (lh_record_run [] l) lh_text_roles then
           (\G. lh_notes (k:num->A->bool) w (\i. 0) N J G d (\i. {})
             (lh_apply (lh_sym (lh_record_run [] l) lh_r_oflist)
                       (lh_chars (lh_record_run [] l) (lh_scalars bs))))
          else (\G. {})`] (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_TABLE)) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[LH_ITEM_RULES] THEN GEN_TAC THEN COND_CASES_TAC THEN
    SIMP_TAC[LH_CONSTANT_INSTRUCTION; LH_PURE_EMPTY; LH_TERM_INSTRUCTION];
    DISCH_THEN(X_CHOOSE_THEN `G:lh_symbol->A lh_note->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `G:lh_symbol->A lh_note->bool` THEN
    ASM_REWRITE_TAC[LH_ISSUED_NOTES; LH_STRING_NOTES] THEN
    ASM_CASES_TAC `lh_present (lh_record_run [] l) lh_text_roles` THEN ASM_REWRITE_TAC[]]);;

let LH_ISSUED_Q = prove
 (`!k:num->A->bool w e N J d tag D G.
    lh_issued_notes k w e N J d tag D G ==> lh_q_entries e N G tag`,
  REWRITE_TAC[LH_ISSUED_NOTES; LH_Q_ENTRIES; LH_PRESENT; ALL] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`lh_roleof op (lh_id_of e op)`;
      `lh_id_of e op`; `ns:num list`]) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl))) THEN
  ASM_REWRITE_TAC[LH_ENTRY_NAMES; LH_ITEM_INSTRUCTION; MEM; distinctness "lh_role"]);;

let LH_ISSUED_GROUP = prove
 (`!k:num->A->bool w e N J d tag D G n v vs peers rows i ns.
    lh_issued_notes k w e N J d tag D G /\
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_entry_names e) /\
    MEM (lh_group n v vs peers rows) e /\ i < LENGTH peers ==>
    G (lh_global (EL i peers) ns) = D n v vs peers i ns G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_public_index peers (EL i peers) = i` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PUBLIC_INDEX_AT]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`lh_group n v vs peers rows`; `EL i (peers:num list)`;
      `ns:num list`] o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [LH_ISSUED_NOTES]) THEN
  ASM_SIMP_TAC[LH_ENTRY_NAMES; LH_ITEM_INSTRUCTION; MEM_EL]);;

let LH_ISSUED_BLOCK = prove
 (`!k:num->A->bool w e N J d tag D G n fs nr f ns.
    lh_issued_notes k w e N J d tag D G /\
    PAIRWISE (\x y. ~(x = y)) (lh_concat_map lh_entry_names e) /\
    MEM (lh_block n fs nr) e /\ MEM f fs ==>
    G (lh_global (lh_name f) ns) = {} /\
    (!t. MEM t (lh_ctors f) ==>
       G (lh_global (lh_cname t) ns) = lh_ctor_instruction N (lh_cname t) f t G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `PAIRWISE (\x y. ~(x = y)) (lh_names fs)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `lh_block n fs nr` o MATCH_MP LH_FLAT_PIECE) THEN
    ASM_REWRITE_TAC[LH_ENTRY_NAMES]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. MEM c (lh_names fs) ==>
    G (lh_global c ns) = lh_block_instruction (N:A->bool) fs c G` ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM(MP_TAC o SPECL [`lh_block n fs nr`; `c:num`; `ns:num list`] o
      CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [LH_ISSUED_NOTES]) THEN
    ASM_REWRITE_TAC[LH_ENTRY_NAMES; LH_ITEM_INSTRUCTION]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (lh_name f) (lh_names fs) /\
     (!t. MEM t (lh_ctors f) ==> MEM (lh_cname t) (lh_names fs))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LH_NAMES; MEM_APPEND; MEM_MAP; LH_MEM_FLAT] THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[LH_BLOCK_HEADER_EMPTY] THEN REPEAT STRIP_TAC THEN
    MP_TAC(CONJUNCT2 (ISPECL [`N:A->bool`; `fs:lh_family list`; `lh_cname t`]
      LH_BLOCK_INSTRUCTION_AT)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`f:lh_family`; `t:lh_ctor`]) THEN
    ASM_SIMP_TAC[LH_CONSTRUCTOR_AT]]);;
