(* Compare the actual residual domains to the semantic telescope. ev denotes
   evaluation at the current assignment. No beta result is assumed. *)
let LH_Q_DOMAINS = new_definition
 `lh_q_domains (k:num->A->bool) w e m r cap <=>
    !d u a rel x q f. lh_qmajor e f /\
      lh_supplied_prefix k w e m r cap d (lh_id_of e lh_r_mk)
                       [u] [a;rel;x] q ==>
      let ev = lh_eval k w r d in
      let i = lh_leval r u in
      ev a IN lh_class k i /\ ev rel IN lh_el k (lh_reltype k (ev a)) /\
      ev x IN lh_el k (ev a) /\
      w (lh_global (lh_id_of e lh_r_mk) [i]) [] = lh_mk_value k i /\
      (!b h z t. f = lh_call (lh_id_of e lh_r_qind) [u] [a;rel;b;h] /\
         lh_supplied_prefix k w e m r cap d (lh_id_of e lh_r_qind)
                     [u] [a;rel;b;h;z] t ==>
         w (lh_global (lh_id_of e lh_r_qind) [i]) [] = lh_qind_value k i /\
         ev b IN lh_el k (lh_arrow k (lh_quot k i (ev a) (ev rel)) (lh_sort k 0)) /\
         ev h IN lh_el k (lh_ind_method k i (ev a) (ev rel) (ev b))) /\
      (!v b l h z t. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;l;h] /\
         lh_supplied_prefix k w e m r cap d (lh_id_of e lh_r_qlift)
                     [u;v] [a;rel;b;l;h;z] t ==>
         w (lh_global (lh_id_of e lh_r_qlift) [i;lh_leval r v]) [] = lh_qlift_value k i (lh_leval r v) /\
         ev b IN lh_class k (lh_leval r v) /\ ev l IN lh_el k (lh_arrow k (ev a) (ev b)) /\
         ev h IN lh_el k (lh_respect_code k (ev a) (ev rel) (ev l)))`;;

let LH_Q_REDUCE = prove
 (`!k:num->A->bool w e m r cap p g q0 x y t d.
    oc_sizes k /\ lh_q_domains k w e m r cap /\ lh_premises k w r q0 p /\
    lh_fits k w r g d /\ lh_quot_beta e m r cap p g x y t
    ==> lh_eval k w r d x = lh_eval k w r d y`,
  REWRITE_TAC[LH_Q_DOMAINS; LET_DEF; LET_END_DEF; LH_QUOT_BETA] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th -> if fst(dest_const(fst(strip_comb(concl th)))) = "lh_prefix"
    then ASSUME_TAC(MATCH_MP LH_PREFIX_VALUES (CONJ
       (ASSUME `lh_premises (k:num->A->bool) w r q0 p`)
       (CONJ (ASSUME `lh_fits (k:num->A->bool) w r g d`) th)))
    else failwith "prefix")) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`d:num->A`;`u:lh_level`;`a:lh_term`;`d':lh_term`;
    `w':lh_term`;`q:lh_term`;`f:lh_term`] o REWRITE_RULE[IMP_CONJ]) THEN
  DISCH_THEN(MP_TAC o C MATCH_MP (ASSUME `lh_qmajor e f`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`b:lh_term`;`h:lh_term`;`z:lh_term`;`t:lh_term`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`v:lh_level`;`b:lh_term`;`l:lh_term`;`h:lh_term`;`z:lh_term`;`t:lh_term`])] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_EVAL; LH_CALL; LH_APPS; MAP] THEN
  (MATCH_MP_TAC (REWRITE_RULE[LH_TWICE] LH_IND_AT) ORELSE
   MATCH_MP_TAC (REWRITE_RULE[LH_TWICE] LH_LIFT_AT)) THEN ASM_REWRITE_TAC[]);;

let LH_PRIMITIVES_READY = new_definition
 `lh_primitives_ready (k:num->A->bool) w e m r cap <=>
    lh_q_domains k w e m r cap /\
    (lh_present e lh_nat_roles ==> ?en bt. lh_operations k w e en bt /\
       (lh_present e lh_text_roles ==> lh_strings k w e en))`;;

let LH_REALIZE_PRIMITIVES = prove
 (`!k:num->A->bool w e m r cap q.
    oc_sizes k /\ lh_primitives_ready k w e m r cap
    ==> lh_primitive_laws k w e m r cap q`,
  REWRITE_TAC[LH_PRIMITIVES_READY; LH_PRIMITIVE_LAWS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `lh_present e lh_nat_roles` ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_LITERAL]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (TAUT `(p ==> q) ==> p ==> q`)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MATCH_MP_TAC LH_LITERAL_VALUE THEN
    EXISTS_TAC `e:lh_item list` THEN EXISTS_TAC `en:num->A` THEN ASM_MESON_TAC[LH_OPERATIONS];
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    SUBGOAL_THEN `lh_holds (k:num->A->bool) w r g x x a` MP_TAC THENL
     [ASM_MESON_TAC[LH_PREM_HAS]; ALL_TAC] THEN
    REWRITE_TAC[LH_HOLDS; LH_SAT] THEN DISCH_TAC THEN DISCH_TAC THEN
    GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    FIRST_X_ASSUM DISJ_CASES_TAC THENL
     [SUBGOAL_THEN `lh_present e lh_nat_roles` ASSUME_TAC THENL
       [UNDISCH_TAC `lh_numeric e p g x y a` THEN REWRITE_TAC[LH_NUMERIC; LH_PRESENT; ALL] THEN MESON_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> if is_imp(concl th) then
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `lh_present e lh_nat_roles`)) else failwith "roles") THEN
      MATCH_MP_TAC LH_NUMERIC_VALUE THEN
      MAP_EVERY EXISTS_TAC [`e:lh_item list`;`en:num->A`;`bt:bool->A`;`p:lh_goal->bool`;`g:lh_entry list`;
        `q:lh_entry list->num->lh_term->lh_level->num->lh_term->bool`;`a:lh_term`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC LH_Q_REDUCE THEN
      MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`p:lh_goal->bool`;`g:lh_entry list`;
        `q:lh_entry list->num->lh_term->lh_level->num->lh_term->bool`;`a:lh_term`] THEN ASM_REWRITE_TAC[]]]);;

let LH_PRIMITIVES_STABLE = prove
 (`!k:num->A->bool w s e m r cap.
    oc_sizes k /\ (!v. lh_agrees s w v ==> lh_primitives_ready k v e m r cap)
    ==> !v q. lh_agrees s w v ==> lh_primitive_laws k v e m r cap q`,
  MESON_TAC[LH_REALIZE_PRIMITIVES]);;
