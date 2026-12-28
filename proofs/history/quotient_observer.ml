let LH_Q_SITES = prove
 (`!e m r cap p g u a rel z f t.
    lh_qmajor e f /\
    ((?b h. f = lh_call (lh_id_of e lh_r_qind) [u] [a;rel;b;h] /\
       lh_prefix e m r cap p g (lh_id_of e lh_r_qind) [u] [a;rel;b;h;z] t) \/
     (?v b l h. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;l;h] /\
       lh_prefix e m r cap p g (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;l;h;z] t))
    ==> lh_present e [lh_r_mk] /\
        (!b h. f = lh_call (lh_id_of e lh_r_qind) [u] [a;rel;b;h] ==>
          lh_present e [lh_r_qind] /\
          lh_prefix e m r cap p g (lh_id_of e lh_r_qind) [u] [a;rel;b;h;z] t) /\
        (!v b l h. f = lh_call (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;l;h] ==>
          lh_present e [lh_r_qlift] /\
          lh_prefix e m r cap p g (lh_id_of e lh_r_qlift) [u;v] [a;rel;b;l;h;z] t)`,
  REWRITE_TAC[LH_QMAJOR; LH_PRESENT; ALL; LH_CALL; LH_APPS] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[LH_TERM_INJ; LH_TERM_DISTINCT; CONS_11] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let LH_Q_ENTRIES = new_definition
 `lh_q_entries e (N:A->bool) G j <=>
   !op ns slot.
     ((op = lh_r_mk /\ slot = 0) \/ (op = lh_r_qind /\ slot = 1) \/
      (op = lh_r_qlift /\ slot = 2)) /\
     lh_present e [op] /\ MEM (lh_checked (lh_id_of e op) ns) e
     ==> G (lh_global (lh_id_of e op) ns) = lh_q_bank N j slot`;;

let LH_Q_ENTRY = prove
 (`!e m r cap p g N:A->bool G j op us xs t slot.
    ~MEM lh_templates e /\ lh_q_entries e N G j /\
    ((op = lh_r_mk /\ slot = 0) \/ (op = lh_r_qind /\ slot = 1) \/
      (op = lh_r_qlift /\ slot = 2)) /\
    lh_present e [op] /\ lh_prefix e m r cap p g (lh_id_of e op) us xs t
    ==> G (lh_global (lh_id_of e op) (MAP (lh_leval r) us)) = lh_q_bank N j slot`,
  REWRITE_TAC[LH_Q_ENTRIES; LH_PREFIX; LH_DECL; LH_INSTANCE_OK] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MATCH_MP_TAC MP_TAC)) THEN ASM_MESON_TAC[]);;

let LH_Q_BEFORE = prove
 (`!k:num->A->bool w e m r cap p g d N G j op us xs z t slot.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    (!x. p x ==> lh_derives e m r cap x) /\
    ~MEM lh_templates e /\ lh_q_entries e N G j /\
    ((op = lh_r_qind /\ slot = 1) \/ (op = lh_r_qlift /\ slot = 2)) /\
    lh_present e [op] /\
    lh_prefix e m r cap p g (lh_id_of e op) us (APPEND xs [z]) t
    ==> G (lh_global (lh_id_of e op) (MAP (lh_leval r) us)) = lh_q_bank N j slot /\
        lh_clear N (lh_eval k w r d) (lh_const_tm (lh_id_of e op) us) xs`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LH_Q_ENTRY THEN MAP_EVERY EXISTS_TAC
     [`m:num`;`cap:num`;`p:lh_goal->bool`;`g:lh_entry list`;
      `APPEND (xs:lh_term list) [z]`; `t:lh_term`] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_PREFIX]) THEN
    MATCH_MP_TAC LH_SPINE_BEFORE_LAST THEN MAP_EVERY EXISTS_TAC
     [`e:lh_item list`;`m:num`;`cap:num`;`g:lh_entry list`;`p:lh_goal->bool`;
      `a:lh_term`; `t:lh_term`; `z:lh_term`] THEN ASM_REWRITE_TAC[]]);;

let LH_Q_BANK_OBSERVERS = prove
 (`!k:num->A->bool w e m r cap g d N G j.
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!x. N x ==> ~(x = lh_star k) /\ lh_label k x = 7) /\
    lh_q_domains k w e m r cap /\ ~MEM lh_templates e /\ lh_q_entries e N G j
    ==> lh_quot_observers k w e m r cap g N G d`,
  let specialize op us xs slot =
    REWRITE_RULE[MAP; APPEND] (ISPECL
      [`k:num->A->bool`; `w:lh_symbol->A list->A`; `e:lh_item list`; `m:num`;
       `r:num->num`; `cap:num`; `p:lh_goal->bool`; `g:lh_entry list`;
       `d:num->A`; `N:A->bool`; `G:lh_symbol->A lh_note->bool`; `j:num`;
       op; us; xs; `lh_call (lh_id_of e lh_r_mk) [u] [a;rel;x]`; `t:lh_term`;
       slot] LH_Q_BEFORE) in
  REWRITE_TAC[LH_QUOT_OBSERVERS; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`e:lh_item list`; `m:num`; `r:num->num`; `cap:num`; `p:lh_goal->bool`;
    `g:lh_entry list`; `u:lh_level`; `a:lh_term`; `rel:lh_term`;
    `lh_call (lh_id_of e lh_r_mk) [u] [a;rel;x]`; `f:lh_term`; `t:lh_term`] LH_Q_SITES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  EXISTS_TAC `j:num` THEN REWRITE_TAC[LH_Q_CONTEXT] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[MAP] (ISPECL [`e:lh_item list`; `m:num`; `r:num->num`;
      `cap:num`; `p:lh_goal->bool`; `g:lh_entry list`; `N:A->bool`;
      `G:lh_symbol->A lh_note->bool`; `j:num`; `lh_r_mk`; `[u:lh_level]`;
      `[a;rel;x]:lh_term list`; `q:lh_term`; `0`] LH_Q_ENTRY)) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LH_Q_MAJOR_CLEAR THEN MAP_EVERY EXISTS_TAC
     [`m:num`;`cap:num`;`p:lh_goal->bool`;`g:lh_entry list`;`q:lh_term`;`f:lh_term`] THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_THEN(fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    MATCH_MP_TAC(specialize `lh_r_qind` `[u:lh_level]` `[a;rel;p';g']:lh_term list` `1`) THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_THEN(fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    MATCH_MP_TAC(specialize `lh_r_qlift` `[u;v]:lh_level list` `[a;rel;b;l;h]:lh_term list` `2`) THEN
    ASM_REWRITE_TAC[]]);;
