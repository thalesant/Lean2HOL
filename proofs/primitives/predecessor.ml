(* Only demand a table at a legal occurrence. In particular a prefix
   before the first quotient declaration has no quotient obligations. *)
let LH_QUOT_OBSERVERS = new_definition
 `lh_quot_observers (k:num->A->bool) w e m r cap g N G d <=>
    !p u a rel x q f t.
      (!goal. p goal ==> lh_derives e m r cap goal) /\
      lh_qmajor e f /\
      lh_prefix e m r cap p g (lh_id_of e lh_r_mk) [u] [a;rel;x] q /\
      (let z = lh_call (lh_id_of e lh_r_mk) [u] [a;rel;x] in
       (?b h. f = lh_call (lh_id_of e lh_r_qind) [u] [a;rel;b;h] /\
              lh_prefix e m r cap p g (lh_id_of e lh_r_qind) [u] [a;rel;b;h;z] t) \/
       (?v b l h. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;l;h] /\
              lh_prefix e m r cap p g (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;l;h;z] t))
      ==> ?j. lh_q_context N (lh_eval k w r d) G e r j u a rel x f`;;

let LH_QUOT_WATCH = prove
 (`!k:num->A->bool w e m r cap g N J G d h p x y t.
    (!i. lh_admissible N (d i) (h i)) /\ lh_quot_observers k w e m r cap g N G d /\
    (!goal. p goal ==> lh_derives e m r cap goal) /\ lh_quot_beta e m r cap p g x y t
    ==> lh_quot_table (lh_eval k w r d) (lh_notes k w r N J G d h) x y`,
  REWRITE_TAC[LH_QUOT_OBSERVERS; LET_DEF; LET_END_DEF; LH_QUOT_BETA] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN `z = lh_call (lh_id_of e lh_r_mk) [u] [a;d';w']` SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:lh_goal->bool`;`u:lh_level`;`a:lh_term`;
     `d':lh_term`;`w':lh_term`;`q:lh_term`;`f:lh_term`;`t:lh_term`]) THEN
  (ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
     DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
     UNDISCH_THEN `x = lh_apply f (lh_call (lh_id_of e lh_r_mk) [u] [a;d';w'])` SUBST1_TAC THEN
     MATCH_MP_TAC LH_Q_RECORDS THEN EXISTS_TAC `j:num` THEN ASM_MESON_TAC[]]));;

let LH_PRIMITIVE_WATCH = prove
 (`!k:num->A->bool w e m r cap g N J G d h.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    lh_primitives_ready k w e m r cap /\ (lh_present e lh_nat_roles ==> lh_num_mask k w e N) /\
    lh_quot_observers k w e m r cap g N G d /\
    (lh_present e lh_text_roles ==> lh_string_notes k w e r N J G d h) /\
    (!i. lh_admissible N (d i) (h i)) /\
    (!z. N z ==> ~(z = lh_star k) /\ lh_label k z = 7) /\
    (!i a y. lh_local g i (lh_define a y) ==> h i = lh_notes k w r N J G d h y) /\
    (!c n us b a. lh_decl e m r cap c us a /\ MEM (lh_delta c n b) e
        ==> G (lh_global c (MAP (lh_leval r) us)) =
            lh_notes k w r N J G d h (lh_inst (lh_actuals us) b)) /\
    lh_peer_installed k w e m r cap g N J G d h /\
    (!p x y t. (!goal. p goal ==> lh_derives e m r cap goal) /\
       lh_proj_beta e m r cap p g x y t
       ==> lh_proj_table J (lh_eval k w r d) (lh_notes k w r N J G d h) x y)
    ==> lh_watch k w e m r cap g N J G d h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_WATCH] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`p:lh_goal->bool`;`t:lh_term`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC LH_QUOT_WATCH THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`g:lh_entry list`;
                          `p:lh_goal->bool`;`t:lh_term`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LH_NUMERIC_WATCH THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`g:lh_entry list`;
                          `p:lh_goal->bool`;`y:lh_term`;`t:lh_term`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[LH_NUMERIC; LH_PRESENT; ALL];
    MATCH_MP_TAC LH_LITERAL_WATCH THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`t:lh_term`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[LH_LITERAL]]);;
