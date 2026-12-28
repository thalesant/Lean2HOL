let LH_IN_TABULATE = prove
 (`!N:A->bool d b x f t. FINITE f ==>
    (lh_request x (lh_input_notes f) t IN lh_tabulate N d b <=>
     x IN d /\ lh_admissible N x f /\ t IN b x f)`,
  REWRITE_TAC[LH_TABULATE; IN_ELIM_THM; injectivity "lh_note"] THEN
  MESON_TAC[LH_INPUT_NOTES_EQ]);;

let LH_ASK_TABULATE = prove
 (`!N:A->bool d b x s.
    x IN d /\ lh_admissible N x s /\ lh_flow (b x) ==>
    lh_ask (lh_tabulate N d b) x s = b x s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[EXTENSION; LH_ASK; IN_ELIM_THM] THEN
  X_GEN_TAC `t:A lh_note` THEN
  GEN_REWRITE_TAC RAND_CONV [MATCH_MP (ISPECL [`(b:A->(A lh_note->bool)->A lh_note->bool) x`;
     `s:A lh_note->bool`;`t:A lh_note`] LH_FLOW_FINITE)
     (ASSUME `lh_flow ((b:A->(A lh_note->bool)->A lh_note->bool) x)`)] THEN
  AP_TERM_TAC THEN ABS_TAC THEN ASM_CASES_TAC `FINITE (f:A lh_note->bool)` THEN
  ASM_SIMP_TAC[LH_IN_TABULATE] THEN ASM_MESON_TAC[LH_ADMISSIBLE; SUBSET_EMPTY]);;

let LH_IN_BUILD = prove
 (`!j i xs ys:A list u s.
    FINITE u ==> (lh_built i ys (lh_pack_notes u) IN lh_build_notes j xs s <=>
                  i = j /\ ys = xs /\ u SUBSET s)`,
  REWRITE_TAC[LH_BUILD_NOTES; IN_ELIM_THM; injectivity "lh_note"] THEN
  MESON_TAC[LH_PACK_NOTES_EQ]);;

let LH_SELECT_BUILD = prove
 (`!j i xs:A list s. lh_select_notes j i (lh_build_notes j xs s) = lh_slice s i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; LH_SELECT_NOTES; LH_SLICE; IN_ELIM_THM] THEN
  X_GEN_TAC `t:A lh_note` THEN EQ_TAC THENL
   [MESON_TAC[LH_IN_BUILD; SUBSET];
    DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`xs:A list`;`{(i:num,t:A lh_note)}`] THEN
    ASM_SIMP_TAC[FINITE_SING; LH_IN_BUILD; SING_SUBSET; IN_SING]]);;

let LH_READ_BUILD = prove
 (`!j xs:A list s b.
    lh_flow (b xs) ==> lh_read_notes j (lh_build_notes j xs s) b = b xs s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[EXTENSION; LH_READ_NOTES; IN_ELIM_THM] THEN
  X_GEN_TAC `t:A lh_note` THEN
  MP_TAC(ISPECL [`(b:A list->(num#A lh_note->bool)->A lh_note->bool) xs`;
                  `s:num#A lh_note->bool`;`t:A lh_note`] LH_FLOW_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN MESON_TAC[LH_IN_BUILD]);;

let LH_CLEAN_ASK = prove
 (`!s:A lh_note->bool x u. lh_pure s /\ lh_pure u ==> lh_pure (lh_ask s x u)`,
  REWRITE_TAC[LH_PURE; LH_ASK; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lh_pure (f:A lh_note->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_PURE; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPEC `lh_request (x:A) (lh_input_notes f) t` (ASSUME `!t:A lh_note. t IN s ==> lh_clean t`)) THEN
  ASM_SIMP_TAC[LH_CLEAN; LH_INPUT_CLEAN]);;

let LH_CLEAN_TABULATE = prove
 (`!N:A->bool d b.
    (!x f. x IN d /\ FINITE f /\ lh_admissible N x f /\ lh_pure f ==> lh_pure (b x f))
    ==> lh_pure (lh_tabulate N d b)`,
  REWRITE_TAC[LH_TABULATE; LH_PURE; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_CLEAN; LH_INPUT_CLEAN] THEN REWRITE_TAC[LH_PURE] THEN ASM_MESON_TAC[]);;

let LH_CLEAN_PRODUCT = prove
 (`!a:A d b. (!x. x IN d ==> lh_pure (b x)) ==> lh_pure (lh_product_notes a d b)`,
  REWRITE_TAC[LH_PRODUCT_NOTES; LH_PURE; IN_INSERT; IN_ELIM_THM] THEN MESON_TAC[LH_CLEAN]);;

let LH_CLEAN_BUILD = prove
 (`!j xs:A list s. (!p. p IN s ==> lh_clean (SND p)) ==> lh_pure (lh_build_notes j xs s)`,
  REWRITE_TAC[LH_PURE; LH_BUILD_NOTES; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_CLEAN; LH_NOTES_FINITE] THEN ASM_MESON_TAC[SUBSET]);;

let LH_CLEAN_READ = prove
 (`!j s:A lh_note->bool b. lh_pure s /\
    (!xs u. FINITE u /\ (!p. p IN u ==> lh_clean (SND p)) ==> lh_pure (b xs u))
    ==> lh_pure (lh_read_notes j s b)`,
  REWRITE_TAC[LH_PURE; LH_READ_NOTES; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lh_built j (xs:A list) (lh_pack_notes u)`) THEN
  ASM_SIMP_TAC[LH_CLEAN; LH_NOTES_FINITE] THEN ASM_MESON_TAC[]);;

let LH_CLEAN_SELECT = prove
 (`!j i s:A lh_note->bool. lh_pure s ==> lh_pure (lh_select_notes j i s)`,
  REWRITE_TAC[LH_PURE; LH_SELECT_NOTES; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lh_built j (xs:A list) (lh_pack_notes u)`) THEN
  ASM_SIMP_TAC[LH_CLEAN; LH_NOTES_FINITE] THEN
  DISCH_THEN(MP_TAC o SPEC `(i:num,t:A lh_note)`) THEN ASM_REWRITE_TAC[]);;
