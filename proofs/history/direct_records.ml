(* K and numerical rows supply no field evidence. Structures extract
   the individual fields of slot zero, masking each projection at
   its own ordinary value. *)
let LH_DIRECT_RECORDS = new_definition
 `lh_direct_records (N:A->bool) project j xs s =
    {q | FST q < LENGTH xs /\ project /\
         SND q IN lh_mask N (EL (FST q) xs) (lh_select_notes j (FST q) s)}`;;

let LH_DIRECT_EMPTY = prove
 (`!N:A->bool j xs s. lh_direct_records N F j xs s = {}`,
  REWRITE_TAC[LH_DIRECT_RECORDS; EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]);;

let LH_DIRECT_FLOW = prove
 (`!N:A->bool project j xs s:(X->bool)->A lh_note->bool i.
    lh_flow s ==> lh_flow (\v. lh_slice (lh_direct_records N project j xs (s v)) i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_flow (\v:X->bool. lh_mask (N:A->bool) (EL i xs) (lh_select_notes j i (s v)))` MP_TAC THENL
   [MATCH_MP_TAC LH_FLOW_MASK THEN MATCH_MP_TAC LH_FLOW_SELECT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LH_FLOW; LH_DIRECT_RECORDS; LH_SLICE; IN_ELIM_THM] THEN
    DISCH_TAC THEN GEN_TAC THEN MATCH_MP_TAC LH_NEED_GUARD THEN DISCH_TAC THEN
    MATCH_MP_TAC LH_NEED_GUARD THEN ASM_REWRITE_TAC[]]);;

let LH_DIRECT_PURE = prove
 (`!N:A->bool project j xs s i.
    lh_pure s ==> lh_pure (lh_slice (lh_direct_records N project j xs s) i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_pure (lh_mask (N:A->bool) (EL i xs) (lh_select_notes j i s))` MP_TAC THENL
   [ASM_SIMP_TAC[LH_MASK_LAWS; LH_CLEAN_SELECT];
    REWRITE_TAC[LH_PURE; LH_SLICE; LH_DIRECT_RECORDS; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* The mask on each projection is essential on a reconstructed
   major. On an explicit constructor it preserves each supplied slot. *)
let LH_SLOT_AT = prove
 (`!xs:A list us N. ALL2 (lh_admissible N) xs us ==>
    !i. i < LENGTH xs ==> lh_admissible N (EL i xs) (EL i us)`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL2; LENGTH; CONJUNCT1 LT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[EL; HD; TL; LT_SUC; LT_0] THEN ASM_MESON_TAC[]);;

let LH_DIRECT_RESTORE = prove
 (`!N:A->bool j xs us.
    ALL2 (lh_admissible N) xs us ==>
    lh_direct_records N T j xs (lh_build_notes j xs (lh_slot_vector us)) =
    lh_slot_vector us`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_SLOT_LENGTH) THEN
  REWRITE_TAC[LH_DIRECT_RECORDS; LH_SELECT_BUILD; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `q:num#A lh_note` THEN ASM_CASES_TAC `FST (q:num#A lh_note) < LENGTH (xs:A list)` THENL
   [SUBGOAL_THEN `lh_admissible (N:A->bool) (EL (FST (q:num#A lh_note)) xs)
                            (EL (FST q) us)` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_SLOT_AT]; ALL_TAC] THEN
    SUBGOAL_THEN `FST (q:num#A lh_note) < LENGTH (us:(A lh_note->bool)list)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[LH_SLOT_SLICE; LH_MASK_LAWS] THEN ASM_REWRITE_TAC[LH_SLOT_VECTOR; IN_ELIM_THM];
    REWRITE_TAC[LH_SLOT_VECTOR; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;
