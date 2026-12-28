(* rank orders declarations, not uses of a supplied parameter.
   Members of one earlier mutual group are handled together by old. *)
let LH_PRIOR_BLOCKS = new_definition
 `lh_prior_blocks (sys:(num,A,A list,A)lh_system) c (D:num->A list->bool) X P prefix (rank:num->num) <=>
    !j us xs a. c a /\ lh_call j us xs = prefix a /\ ~(D a = {}) ==>
      ?names W old i.
        (!f. ~MEM f names ==> rank f < rank j) /\
        prefix a = lh_sub (lh_feed lh_var xs) (W i) /\
        (!js. js IN D a /\ (a,js) IN P ==> (i,js) IN lh_generated old) /\
        lh_replay_origins sys c X P prefix names (lh_feed lh_var xs) W old`;;

let LH_NO_BARE_COPY = prove
 (`!k:num->A->bool E c prefix D a f us.
    lh_catalogue k E c prefix D /\ c a ==> ~(lh_const_tm f us = prefix a)`,
  REWRITE_TAC[LH_CATALOGUE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(c:num->bool) a`)) THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `lh_const_tm f us = (prefix:num->lh_term) a` THEN
  ASM_REWRITE_TAC[LH_CALL] THEN DISCH_THEN(MP_TAC o AP_TERM `\t. lh_tip t []`) THEN
  REWRITE_TAC[LH_TIP_APPS; LH_TIP; APPEND_NIL; PAIR_EQ; NOT_CONS_NIL]);;

let LH_TEST_SYMBOL = prove
 (`!k:num->A->bool E c prefix D M g j us.
    lh_catalogue k E c prefix D /\ lh_good_args c prefix D M g /\
    (!xs a. c a /\ lh_call j us xs = prefix a /\ ~(D a = {}) /\ ALL g xs ==> M a)
    ==> g (lh_const_tm j us)`,
  REWRITE_TAC[LH_GOOD_ARGS; LH_CALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC I [th]) THEN
  REWRITE_TAC[LH_TEST_ARG; LH_UNDER; LH_WEAKEN_ZERO] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LH_NO_BARE_COPY]; ASM_MESON_TAC[]]);;

let LH_FEED_GOOD = prove
 (`!xs g s. ALL g xs /\ (!i. g (s i)) ==> !i. g (lh_feed s xs i)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_FEED; ALL] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[LH_PUSH]);;

let LH_VARIABLES_GOOD = prove
 (`!k:num->A->bool E c prefix D M g.
    lh_catalogue k E c prefix D /\ lh_good_args c prefix D M g
    ==> !i. g (lh_var i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_GOOD_ARGS] THEN STRIP_TAC THEN GEN_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC I [th]) THEN
  MATCH_MP_TAC LH_TEST_OTHER THEN MAP_EVERY EXISTS_TAC [`k:num->A->bool`;`E:lh_term->A`] THEN
  ASM_REWRITE_TAC[LH_TIP; FST; LH_UNDER; distinctness "lh_term"] THEN MESON_TAC[]);;

let LH_MEMBER_PRIOR = prove
 (`!(sys:(num,A,A list,A)lh_system) c D X P prefix names s W old i a.
    (!q. q IN P ==> SND q IN D (FST q)) /\
    (!b. c b /\ lh_from_args names s (prefix b)
         ==> lh_member_good D P (lh_lfp (lh_pred_g sys c X)) b) /\
    lh_replay_origins sys c X P prefix names s W old /\
    c a /\ prefix a = lh_sub s (W i) /\
    (!js. js IN D a /\ (a,js) IN P ==> (i,js) IN lh_generated old)
    ==> lh_member_good D P (lh_lfp (lh_pred_g sys c X)) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_MEMBER_GOOD] THEN
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`sys:(num,A,A list,A)lh_system`;`c:num->bool`;
    `D:num->A list->bool`;`X:num#A list->bool`;`P:num#A list->bool`;`prefix:num->lh_term`;
    `names:num list`;`s:num->lh_term`;`W:num->lh_term`;`old:(num,A,A list,A)lh_system`]
    LH_ORIGIN_INDUCTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o SPEC `i:num,js:A list`)] THEN
  ASM_SIMP_TAC[LH_MATCHES; FST; SND] THEN DISCH_THEN(MP_TAC o SPEC `a:num`) THEN
  ASM_REWRITE_TAC[]);;

let LH_DECLARATION_STEP = prove
 (`!k:num->A->bool E sys c D X P prefix rank g j.
    lh_catalogue k E c prefix D /\ (!q. q IN P ==> SND q IN D (FST q)) /\
    lh_prior_blocks sys c D X P prefix rank /\
    lh_good_args c prefix D (lh_member_good D P (lh_lfp (lh_pred_g sys c X))) g /\
    (!f. rank f < rank j ==> !us. g (lh_const_tm f us))
    ==> !us. g (lh_const_tm j us)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC LH_TEST_SYMBOL THEN MAP_EVERY EXISTS_TAC
    [`k:num->A->bool`;`E:lh_term->A`;`c:num->bool`;`prefix:num->lh_term`;`D:num->A list->bool`;
     `lh_member_good D P (lh_lfp (lh_pred_g (sys:(num,A,A list,A)lh_system) c X))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`j:num`;`us:lh_level list`;`xs:lh_term list`;`a:num`] o
    REWRITE_RULE[LH_PRIOR_BLOCKS]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC LH_MEMBER_PRIOR THEN MAP_EVERY EXISTS_TAC
    [`prefix:num->lh_term`;`names:num list`;`lh_feed lh_var xs`;
     `W:num->lh_term`;`old:(num,A,A list,A)lh_system`;`i:num`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_SUPPLIED_GOOD THEN
  MAP_EVERY EXISTS_TAC [`k:num->A->bool`;`E:lh_term->A`;`c:num->bool`;`prefix:num->lh_term`;
     `D:num->A list->bool`;`g:lh_term->bool`;`names:num list`;`lh_feed lh_var xs`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MESON_TAC[LH_MEMBER_EMPTY];
    MATCH_MP_TAC LH_FEED_GOOD THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[LH_VARIABLES_GOOD];
    ASM_MESON_TAC[]]);;

let LH_DECLARATIONS_GOOD = prove
 (`!k:num->A->bool E sys c D X P prefix rank g.
    lh_catalogue k E c prefix D /\ (!q. q IN P ==> SND q IN D (FST q)) /\
    lh_prior_blocks sys c D X P prefix rank /\
    lh_good_args c prefix D (lh_member_good D P (lh_lfp (lh_pred_g sys c X))) g
    ==> !j us. g (lh_const_tm j us)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[WF_IND]
    (ISPEC `rank:num->num` WF_MEASURE)) THEN
  REWRITE_TAC[MEASURE] THEN GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_DECLARATION_STEP THEN MAP_EVERY EXISTS_TAC
   [`k:num->A->bool`;`E:lh_term->A`;`sys:(num,A,A list,A)lh_system`;`c:num->bool`;
    `D:num->A list->bool`;`X:num#A list->bool`;`P:num#A list->bool`;
    `prefix:num->lh_term`;`rank:num->num`] THEN ASM_MESON_TAC[]);;
