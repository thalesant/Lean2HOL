(* The assumptions below belong to a particular predecessor and
   assignment. E and P abbreviate the two coordinates. The quotient
   and projection clauses specify the records present at the redex. *)
let LH_PROJ_TABLE = new_definition
 `lh_proj_table (J:num->num) (E:lh_term->A) P x y <=>
    ?f i z xs. x = lh_proj_tm f i z /\ y = EL i xs /\ i < LENGTH xs /\
      P z = lh_build_notes (J f) (MAP E xs) (lh_vector_notes P xs)`;;

let LH_QUOT_TABLE = new_definition
 `lh_quot_table (E:lh_term->A) P x y <=>
    ?j f z l u. x = lh_apply f z /\ y = lh_apply l u /\
      P z = lh_build_notes j [E u] (IMAGE (\t. 0,t) (P u)) /\
      lh_ask (P f) (E z) (P z) =
        lh_read_notes j (P z) (\xs s. lh_ask (P l) (HD xs) (lh_slice s 0))`;;

let LH_WATCH = new_definition
 `lh_watch (k:num->A->bool) w e m r cap g N J G d h <=>
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!i. lh_admissible N (d i) (h i)) /\
    (!z. N z ==> ~(z = lh_star k) /\ lh_label k z = 7) /\
    (!i a y. lh_local g i (lh_define a y) ==> h i = lh_notes k w r N J G d h y) /\
    (!c n us b a. lh_decl e m r cap c us a /\ MEM (lh_delta c n b) e
        ==> G (lh_global c (MAP (lh_leval r) us)) =
            lh_notes k w r N J G d h (lh_inst (lh_actuals us) b)) /\
    lh_peer_installed k w e m r cap g N J G d h /\
    (!p x y t. (!goal. p goal ==> lh_derives e m r cap goal)
      ==> (lh_proj_beta e m r cap p g x y t
           ==> lh_proj_table J (lh_eval k w r d) (lh_notes k w r N J G d h) x y) /\
          (lh_quot_beta e m r cap p g x y t
           ==> lh_quot_table (lh_eval k w r d) (lh_notes k w r N J G d h) x y) /\
          (lh_numeric e p g x y t ==> N (lh_eval k w r d x))) /\
    (!x y t. lh_literal e x y t ==>
       N (lh_eval k w r d x) \/
       ?bs. x = lh_string bs /\ G (lh_bytes bs) = lh_notes k w r N J G d h y)`;;

let LH_WATCH_VALUE = prove
 (`!k:num->A->bool w e m r cap g N J G d h p x y t.
    lh_watch k w e m r cap g N J G d h /\ (!z. p z ==> lh_derives e m r cap z) /\
    p (lh_eq g x y t)
    ==> lh_eval k w r d x = lh_eval k w r d y /\
        lh_eval k w r d x IN lh_el k (lh_eval k w r d t)`,
  REWRITE_TAC[LH_WATCH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_AT_VALUE THEN EXISTS_TAC `g:lh_entry list` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_RELATIVE THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`] THEN ASM_SIMP_TAC[]);;

let LH_UNFOLD_NOTES = prove
 (`!k:num->A->bool w e m r cap g N J G d h p x y t.
    lh_watch k w e m r cap g N J G d h /\ (!z. p z ==> lh_derives e m r cap z) /\
    p (lh_eq g x y t) /\ lh_unfold e m r cap p g x y t
    ==> lh_notes k w r N J G d h x = lh_notes k w r N J G d h y`,
  REWRITE_TAC[LH_UNFOLD; LH_HAS] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun pre ->
    let ready,rest = CONJ_PAIR pre in
    let support,rest = CONJ_PAIR rest in
    let eq,unfold = CONJ_PAIR rest in
    let sound = MATCH_MP LH_WATCH_VALUE
       (CONJ ready (CONJ support eq)) in
    let typed = MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] LH_WATCH_VALUE) ready in
    STRIP_ASSUME_TAC(REWRITE_RULE[LH_WATCH] ready) THEN
    STRIP_ASSUME_TAC unfold THEN MP_TAC(CONJUNCT1 sound) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
     [REWRITE_TAC[LH_NOTES; LH_NOTES_PLUG];
      MATCH_MP_TAC LH_NOTES_BETA THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC LH_BETA_UNMASKED THEN
        MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`g:lh_entry list`;
          `p:lh_goal->bool`;`d':lh_term`] THEN ASM_REWRITE_TAC[] THEN ACCEPT_TAC support;
        FIRST_ASSUM(fun th -> ACCEPT_TAC(CONJUNCT2(MATCH_MP typed (CONJ support th))))];
      REWRITE_TAC[LH_NOTES] THEN ASM_MESON_TAC[];
      REWRITE_TAC[LH_NOTES] THEN
      SUBGOAL_THEN `G (lh_global c (MAP (lh_leval r) us)) =
         lh_notes (k:num->A->bool) w r N J G d h (lh_inst (lh_actuals us) b)`
        SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
        ASM_SIMP_TAC[LH_MASK_LAWS; LH_NOTES_ADMISSIBLE]]]));;

let LH_PROJECT_TABLE_EQ = prove
 (`!k:num->A->bool w r N J G d h x y.
    (!i. lh_admissible N (d i) (h i)) /\
    lh_proj_table J (lh_eval k w r d) (lh_notes k w r N J G d h) x y /\
    lh_eval k w r d x = lh_eval k w r d y
    ==> lh_notes k w r N J G d h x = lh_notes k w r N J G d h y`,
  REWRITE_TAC[LH_PROJ_TABLE] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let adm,rest = CONJ_PAIR th in
     ASSUME_TAC adm THEN STRIP_ASSUME_TAC(CONJUNCT1 rest) THEN
     MP_TAC(CONJUNCT2 rest)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LH_NOTES; LH_PROJECTION_RECORDS; LH_MASK_LAWS; LH_NOTES_ADMISSIBLE]);;

let LH_QUOT_TABLE_EQ = prove
 (`!k:num->A->bool w r N J G d h x y.
    lh_quot_table (lh_eval k w r d) (lh_notes k w r N J G d h) x y /\
    lh_eval k w r d x = lh_eval k w r d y
    ==> lh_notes k w r N J G d h x = lh_notes k w r N J G d h y`,
  REWRITE_TAC[LH_QUOT_TABLE] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[LH_NOTES] THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) &&
     fst(dest_const(fst(strip_comb(lhs(concl th))))) = "lh_ask"
     then REWRITE_TAC[th] else failwith "major") THEN
  ASM_REWRITE_TAC[LH_QUOTIENT_ROW]);;

let LH_NUMERIC_NOTES = prove
 (`!k:num->A->bool w r N J G d h x y.
    (!i. lh_admissible N (d i) (h i)) /\ N (lh_eval k w r d x) /\
    lh_eval k w r d x = lh_eval k w r d y
    ==> lh_notes k w r N J G d h x = lh_notes k w r N J G d h y`,
  MESON_TAC[LH_ADMISSIBLE; LH_NOTES_ADMISSIBLE]);;

let LH_PRINCIPAL_NOTES = prove
 (`!k:num->A->bool w e m r cap g N J G d h p x y t.
    lh_watch k w e m r cap g N J G d h /\ (!z. p z ==> lh_derives e m r cap z) /\
    p (lh_eq g x y t) /\ lh_principal e m r cap p g x y t
    ==> lh_notes k w r N J G d h x = lh_notes k w r N J G d h y`,
  REWRITE_TAC[LH_PRINCIPAL] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun pre ->
    let watch,rest = CONJ_PAIR pre in
    let support,rest = CONJ_PAIR rest in
    let eq,steps = CONJ_PAIR rest in
    let base = CONJ watch (CONJ support eq) in
    let sound = CONJUNCT1(MATCH_MP LH_WATCH_VALUE base) in
    let laws = CONJUNCTS(REWRITE_RULE[LH_WATCH] watch) in
    let adm = el 3 laws and peer = el 7 laws in
    let tables = MATCH_MP (el 8 laws) support in
    let cases = CONJUNCTS (SPECL [`x:lh_term`;`y:lh_term`;`t:lh_term`] tables) in
    let numeric th = MATCH_ACCEPT_TAC(MATCH_MP LH_NUMERIC_NOTES (CONJ adm (CONJ th sound))) in
    STRIP_ASSUME_TAC steps THENL
     [FIRST_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP LH_UNFOLD_NOTES
        (CONJ watch (CONJ support (CONJ eq th)))));
      FIRST_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP LH_PROJECT_TABLE_EQ
        (CONJ adm (CONJ (MATCH_MP (hd cases) th) sound))));
      FIRST_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP LH_IOTA_NOTES
        (CONJ peer (CONJ adm (CONJ support th)))));
      FIRST_ASSUM(fun th -> DISJ_CASES_THEN2 numeric
        (CHOOSE_THEN STRIP_ASSUME_TAC) (MATCH_MP (last laws) th)) THEN
      ASSUME_TAC adm THEN MP_TAC sound THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN ASM_SIMP_TAC[LH_NOTES; LH_MASK_LAWS; LH_NOTES_ADMISSIBLE];
      FIRST_ASSUM(fun th -> numeric (MATCH_MP (last cases) th));
      FIRST_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP LH_QUOT_TABLE_EQ
        (CONJ (MATCH_MP (el 1 cases) th) sound)))]));;

let LH_SUCC_NOTES = prove
 (`!k:num->A->bool w r N J G d h e u v n.
    lh_decorated k w r N J G d h u = lh_decorated k w r N J G d h v ==>
    lh_decorated k w r N J G d h (lh_succs e n u) =
    lh_decorated k w r N J G d h (lh_succs e n v)`,
  REWRITE_TAC[LH_DECORATED; PAIR_EQ; LH_SUCCS] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITER; LH_NOTES; LH_EVAL]);;

let LH_FRAME_NOTES = prove
 (`!k:num->A->bool w e m r cap g N J G d h p u v a x y t.
    lh_decorated k w r N J G d h u = lh_decorated k w r N J G d h v /\
    lh_frame e m r cap p g u v a x y t
    ==> lh_decorated k w r N J G d h x = lh_decorated k w r N J G d h y`,
  REWRITE_TAC[LH_FRAME] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let same = CONJUNCT1 th in
    let succ = MATCH_MP LH_SUCC_NOTES same in
    STRIP_ASSUME_TAC(REWRITE_RULE[LH_DECORATED; PAIR_EQ] same) THEN
    ASSUME_TAC(REWRITE_RULE[LH_DECORATED; PAIR_EQ] succ) THEN
    STRIP_ASSUME_TAC(CONJUNCT2 th)) THEN
  ASM_REWRITE_TAC[LH_DECORATED; LH_BINARY; LH_APPS; LH_NOTES; LH_EVAL]);;

let LH_DIRECTED_NOTES = prove
 (`!k:num->A->bool w e m r cap g N J G d h p x y t.
    lh_watch k w e m r cap g N J G d h /\ (!z. p z ==> lh_derives e m r cap z) /\
    (!u v a. p (lh_wh g u v a) ==>
      lh_decorated k w r N J G d h u = lh_decorated k w r N J G d h v) /\
    lh_directed e m r cap p g x y t
    ==> lh_decorated k w r N J G d h x = lh_decorated k w r N J G d h y`,
  REWRITE_TAC[LH_DIRECTED] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[LH_DECORATED; PAIR_EQ] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[LH_WATCH_VALUE]; ASM_MESON_TAC[LH_PRINCIPAL_NOTES]];
    ASM_MESON_TAC[];
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ_ALT] LH_FRAME_NOTES) th)) THEN
    ASM_MESON_TAC[]]);;

let LH_WH_NOTES = prove
 (`!k:num->A->bool w e m r cap g N J G d h x y t.
    lh_watch k w e m r cap g N J G d h /\ lh_derives e m r cap (lh_wh g x y t)
    ==> lh_decorated k w r N J G d h x = lh_decorated k w r N J G d h y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;
     `\z. !u v a. z = lh_wh g u v a ==>
       lh_decorated (k:num->A->bool) w r N J G d h u = lh_decorated k w r N J G d h v`]
    LH_DERIVES_INDUCT) THEN
  REWRITE_TAC[SUBSET; IN] THEN BETA_TAC THEN ANTS_TAC THENL
   [REWRITE_TAC[LH_INFER; GSYM ALL_MEM; INTER; IN_ELIM_THM; IN] THEN
    GEN_TAC THEN DISCH_THEN(CHOOSE_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_TAC THEN REPEAT GEN_TAC THEN
    DISCH_THEN SUBST_ALL_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th ->
      fst(dest_const(fst(strip_comb(concl th)))) = "lh_rule")) THEN
    REWRITE_TAC[LH_RULE; LH_CONTEXT_RULE; LH_GOAL_INJ; LH_GOAL_DISTINCT] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LH_DIRECTED_NOTES THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`g:lh_entry list`;
      `\z:lh_goal. MEM z ps`;`t':lh_term`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[IN_INTER; IN];
    ASM_MESON_TAC[]]);;

let LH_PATH_NOTES = prove
 (`!k:num->A->bool w e m r cap g N J G d h x y t.
    lh_watch k w e m r cap g N J G d h /\
    lh_path (lh_derives e m r cap) g x y t
    ==> lh_decorated k w r N J G d h x = lh_decorated k w r N J G d h y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_PATH] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\u v. lh_derives e m r cap (lh_wh g u v t)`;
    `\u v. lh_decorated (k:num->A->bool) w r N J G d h u =
           lh_decorated k w r N J G d h v`] RTC_INDUCT_L) THEN
  BETA_TAC THEN ANTS_TAC THENL [ASM_MESON_TAC[LH_WH_NOTES]; ASM_MESON_TAC[]]);;
