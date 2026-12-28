(* The general induction needs the actual earlier input at the same
   indices, or the binder-aware argument case. No observation table or
   arbitrary marking function occurs in this interface. *)
let LH_CHILD_ORIGIN = new_definition
 `lh_child_origin names s W (R:num#A list->bool) z js <=>
    lh_from_args names s z \/ ?i. z = lh_sub s (W i) /\ (i,js) IN R`;;

let LH_REPLAY_ORIGINS = new_definition
 `lh_replay_origins (sys:(num,A,A list,A)lh_system) c X P prefix
     names s W (old:(num,A,A list,A)lh_system) <=>
    !w b. lh_applicable old w /\ c b /\ prefix b = lh_sub s (W (FST (lh_out old w))) ==>
      ?u. lh_enabled sys u /\ lh_out sys u = (b,SND (lh_out old w)) /\
          lh_needs sys u (lh_mix c X P) /\
          (!p. p IN lh_positions sys u /\ c (FST (lh_input_at sys u p)) ==>
              lh_child_origin names s W (lh_prior_inputs old w)
                 (prefix (FST (lh_input_at sys u p))) (SND (lh_input_at sys u p)))`;;

let LH_TRACED_ORIGINS = prove
 (`!k:num->A->bool sys c X P prefix names s W old.
    lh_replay_rules k sys c X P prefix names s W old
    ==> lh_replay_origins sys c X P prefix names s W old`,
  REWRITE_TAC[LH_REPLAY_RULES; LH_REPLAY_ORIGINS] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`w:A`;`b:num`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`w:A`;`b:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[LH_CHILD_ORIGIN] THEN ASM_MESON_TAC[LH_TRACE_SOURCE]);;

let LH_ORIGIN_INCLUSION = prove
 (`!c (D:num->A list->bool) prefix P L names s W R.
    (!q. q IN P ==> SND q IN D (FST q)) /\
    (!b. c b /\ lh_from_args names s (prefix b) ==> lh_member_good D P L b) /\
    (!i js b. (i,js) IN R /\ c b /\ prefix b = lh_sub s (W i) ==> (b,js) IN L)
    ==> !q. c (FST q) /\ q IN P /\
            lh_child_origin names s W R (prefix (FST q)) (SND q) ==> q IN L`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun pre ->
    let domain,rest = CONJ_PAIR pre in let external_case,prior = CONJ_PAIR rest in
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`a:num`;`js:A list`] THEN STRIP_TAC THEN
    FIRST_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC
      (CHOOSE_THEN STRIP_ASSUME_TAC) o GEN_REWRITE_RULE I [LH_CHILD_ORIGIN]) THENL
     [MP_TAC(SPEC `a:num` external_case) THEN
      MP_TAC(SPEC `a:num,js:A list` domain) THEN
      ASM_REWRITE_TAC[FST; SND; LH_MEMBER_GOOD] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC prior THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]]));;

let LH_ORIGIN_INDUCTION = prove
 (`!(sys:(num,A,A list,A)lh_system) c D X P prefix names s W old.
    (!q. q IN P ==> SND q IN D (FST q)) /\
    (!b. c b /\ lh_from_args names s (prefix b)
         ==> lh_member_good D P (lh_lfp (lh_pred_g sys c X)) b) /\
    lh_replay_origins sys c X P prefix names s W old
    ==> !q. q IN lh_generated old ==> lh_matches c prefix s W (lh_lfp (lh_pred_g sys c X)) q`,
  REWRITE_TAC[LH_REPLAY_ORIGINS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_GENERATED_INDUCT THEN X_GEN_TAC `w:A` THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [LH_MATCHES] THEN X_GEN_TAC `b:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`w:A`;`b:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!q. c (FST q) /\ q IN P /\
             lh_child_origin names s W (lh_prior_inputs old (w:A))
                (prefix (FST q)) (SND q) ==> q IN lh_lfp (lh_pred_g sys c X)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC LH_ORIGIN_INCLUSION THEN EXISTS_TAC `D:num->A list->bool` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_ALL_MATCHES THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && is_pair(rhs(concl th))
    then SUBST1_TAC(SYM th) else failwith "conclusion") THEN
  MATCH_MP_TAC LH_RULE_TRANSFER THEN EXISTS_TAC `P:num#A list->bool` THEN
  ASM_REWRITE_TAC[FST] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN UNDISCH_TAC
    `lh_needs (sys:(num,A,A list,A)lh_system) u (lh_mix c X P)` THEN
  REWRITE_TAC[LH_NEEDS; LH_MIX_AT] THEN DISCH_THEN(MP_TAC o SPEC `p:A`) THEN
  ASM_REWRITE_TAC[]);;

(* Adapters for existing trace-based callers. *)
let LH_CHILD_INCLUSION = prove
 (`!k:num->A->bool c D prefix P L names s W R.
    (!q. q IN P ==> SND q IN D (FST q)) /\
    (!b. c b /\ lh_from_args names s (prefix b) ==> lh_member_good D P L b) /\
    (!i js b. (i,js) IN R /\ c b /\ prefix b = lh_sub s (W i) ==> (b,js) IN L)
    ==> !q. c (FST q) /\ q IN P /\
            lh_child_trace k names s W R (prefix (FST q)) (SND q) ==> q IN L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `q:num#A list` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:num->bool`;`D:num->A list->bool`;`prefix:num->lh_term`;
    `P:num#A list->bool`;`L:num#A list->bool`;`names:num list`;`s:num->lh_term`;
    `W:num->lh_term`;`R:num#A list->bool`] LH_ORIGIN_INCLUSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[LH_CHILD_ORIGIN] THEN
  ASM_MESON_TAC[LH_TRACE_SOURCE]);;

let LH_EARLIER_INDUCTION = prove
 (`!k:num->A->bool sys c D X P prefix names s W old.
    (!q. q IN P ==> SND q IN D (FST q)) /\
    (!b. c b /\ lh_from_args names s (prefix b)
         ==> lh_member_good D P (lh_lfp (lh_pred_g sys c X)) b) /\
    lh_replay_rules k sys c X P prefix names s W old
    ==> !q. q IN lh_generated old ==> lh_matches c prefix s W (lh_lfp (lh_pred_g sys c X)) q`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun pre ->
    let dom,more = CONJ_PAIR pre in let args,replay = CONJ_PAIR more in
    MATCH_ACCEPT_TAC (MATCH_MP LH_ORIGIN_INDUCTION
      (CONJ dom (CONJ args (MATCH_MP LH_TRACED_ORIGINS replay))))));;
