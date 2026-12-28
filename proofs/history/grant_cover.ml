(* A requested list describes membership, so repetitions and the order
   of checks may differ. A declaration that grants no key still needs
   a check producing an empty vector. *)
let LH_SAFE_VECTOR = new_definition
 `lh_safe_vector (P:A list->bool) wanted gs <=>
    P gs /\ (!x. MEM x gs ==> MEM x wanted)`;;

let LH_EXACT_COVER = new_definition
 `lh_exact_cover (P:A list->bool) wanted <=>
    (?gs. lh_safe_vector P wanted gs) /\
    (!x. MEM x wanted ==> ?gs. lh_safe_vector P wanted gs /\ MEM x gs)`;;

let LH_COVER_NECESSARY = prove
 (`!P:A list->bool wanted rows.
    ~(rows = []) /\ ALL P rows /\
    (!x. MEM x (lh_concat_map I rows) <=> MEM x wanted)
    ==> lh_exact_cover P wanted`,
  REWRITE_TAC[GSYM ALL_MEM;LH_MEM_FLAT;I_THM;LH_EXACT_COVER] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!gs:A list. MEM gs rows ==> lh_safe_vector P wanted gs` ASSUME_TAC THENL
   [REWRITE_TAC[LH_SAFE_VECTOR] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[list_CASES;MEM];ASM_MESON_TAC[]]);;

let LH_COVER_SUFFICIENT = prove
 (`!P:A list->bool wanted. lh_exact_cover P wanted
    ==> ?rows. ~(rows = []) /\ ALL P rows /\
              (!x. MEM x (lh_concat_map I rows) <=> MEM x wanted)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `row:A list`)
    (X_CHOOSE_TAC `f:A->A list` o REWRITE_RULE[RIGHT_IMP_EXISTS_THM;SKOLEM_THM]) o
    GEN_REWRITE_RULE I [LH_EXACT_COVER]) THEN
  EXISTS_TAC `CONS (row:A list) (MAP (f:A->A list) wanted)` THEN
  REWRITE_TAC[NOT_CONS_NIL;GSYM ALL_MEM;LH_MEM_FLAT;MEM;MEM_MAP;I_THM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_SAFE_VECTOR]) THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];GEN_TAC THEN EQ_TAC THENL
     [ASM_MESON_TAC[]; DISCH_TAC THEN EXISTS_TAC `(f:A->A list) x` THEN ASM_MESON_TAC[]]]);;

let LH_GRANT_CRITERION = prove
 (`!catalog cap e tx items wanted.
    (?rows. lh_step_check catalog cap e (tx,items,rows) /\
            (!x. MEM x (lh_concat_map I rows) <=> MEM x wanted)) <=>
    lh_exact_cover (\gs. ?s. lh_payload catalog cap e tx items s gs) wanted`,
  REWRITE_TAC[LH_STEP_CHECK;FST;SND;GSYM CONJ_ASSOC] THEN
  MESON_TAC[LH_COVER_NECESSARY;LH_COVER_SUFFICIENT]);;

let LH_SIBLING_GRANTS = prove
 (`!catalog cap e tx items wanted c d n u v ns.
    lh_exact_cover (\gs. ?s. lh_payload catalog cap e tx items s gs) wanted /\
    MEM (lh_sig c n u) items /\ MEM (lh_sig d n v) items /\
    (!m t. MEM (lh_sig c m t) items ==> m = n) /\ MEM (lh_checked c ns) wanted
    ==> MEM (lh_checked d ns) wanted`,
  REWRITE_TAC[LH_EXACT_COVER;LH_SAFE_VECTOR;LH_PAYLOAD] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lh_checked c ns`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_GRANT_ITEM;injectivity "lh_item"]) THEN
  ASM_MESON_TAC[]);;

(* The obstruction applies to two peer signatures even in the presence
   of all the other entries of their block. No source admissibility of
   the asymmetric request is asserted. *)
let LH_SPLIT_GRANT_OBSTRUCTION = prove
 (`!catalog cap e tx items wanted c d u v.
    MEM (lh_sig c 1 u) items /\ MEM (lh_sig d 1 v) items /\
    (!m t. MEM (lh_sig c m t) items ==> m = 1) /\
    MEM (lh_checked c [0]) wanted /\ MEM (lh_checked d [1]) wanted /\
    ~MEM (lh_checked d [0]) wanted
    ==> ~(?rows. lh_step_check catalog cap e (tx,items,rows) /\
                 (!x. MEM x (lh_concat_map I rows) <=> MEM x wanted))`,
  REWRITE_TAC[LH_GRANT_CRITERION] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (TAUT `~p ==> p ==> F`)) THEN
  MATCH_MP_TAC LH_SIBLING_GRANTS THEN
  MAP_EVERY EXISTS_TAC [`catalog:lh_item list->lh_role->num->lh_term->bool`;`cap:num`;`e:lh_item list`;
     `tx:lh_tx`;`items:lh_item list`;`c:num`;`1`;`u:lh_term`;`v:lh_term`] THEN ASM_REWRITE_TAC[]);;

let LH_GRANT_RAW_TEST = prove
 (`!k:num->A->bool w raw items wanted rows tx.
    (!x. MEM x (lh_concat_map I rows) <=> MEM x wanted)
    ==> (lh_raw_test k w raw (lh_contribution (tx,items,rows)) tx <=>
         lh_raw_test k w raw (APPEND items wanted) tx)`,
  REWRITE_TAC[LH_RAW_TEST;LH_CONTRIBUTION;FST;SND;MEM_APPEND] THEN SIMP_TAC[]);;

let LH_COVER_ADVANCE = prove
 (`!k:num->A->bool cap xs tx items wanted.
    let e = lh_record_run [] xs and h = lh_concrete_handler k in
    lh_program lh_catalog cap [] xs /\
    lh_exact_cover (\gs. ?s. lh_payload lh_catalog cap e tx items s gs) wanted
    ==> ?rows. let l = APPEND xs [(tx,items,rows)] in
        lh_program lh_catalog cap [] l /\
        (!x. MEM x (lh_concat_map I rows) <=> MEM x wanted) /\
        (!raw. let w = lh_prefix_table k raw h xs in
          (lh_ax k raw h [] (lh_initial k) l <=>
           lh_ax k raw h [] (lh_initial k) xs /\ lh_raw_test k w raw (APPEND items wanted) tx) /\
          (oc_sizes k /\ lh_ax k raw h [] (lh_initial k) xs /\
           lh_raw_test k w raw (APPEND items wanted) tx
           ==> lh_interpretation k (lh_record_run [] l) (lh_prefix_table k raw h l)))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;GSYM LH_GRANT_CRITERION] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `rows:(lh_item list)list` THEN
  ASM_REWRITE_TAC[CONJUNCT2(SPEC_ALL LH_PROGRAM_APPEND);LH_PROGRAM] THEN GEN_TAC THEN
  SUBGOAL_THEN `lh_ax (k:num->A->bool) raw (lh_concrete_handler k) [] (lh_initial k)
                  (APPEND xs [(tx,items,rows)]) <=>
                lh_ax k raw (lh_concrete_handler k) [] (lh_initial k) xs /\
                lh_raw_test k (lh_prefix_table k raw (lh_concrete_handler k) xs)
                  raw (APPEND items wanted) tx` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LH_PREFIX_TABLE;LH_FOLD_APPEND;LH_AX;FST;LH_GRANT_RAW_TEST]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MATCH_MP_TAC LH_HISTORY_COROLLARIES THEN
  MAP_EVERY EXISTS_TAC [`raw:lh_symbol->A`;`cap:num`;
    `APPEND xs [(tx,items,rows):lh_tx#lh_item list#(lh_item list)list]`] THEN
  MATCH_MP_TAC LH_INV_AT_END THEN ASM_REWRITE_TAC[CONJUNCT2(SPEC_ALL LH_PROGRAM_APPEND);LH_PROGRAM]);;
