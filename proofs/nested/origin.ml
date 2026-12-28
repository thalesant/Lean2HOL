(* Apply the recorded inverse at each actual use, including shared
   hits. Depth counts intervening binders. *)
let LH_RETRACED = new_definition
 `lh_retraced t u <=>
    ?e s p q names old d.
      lh_absent names t /\
      ALL (lh_hit_undo q (lh_back names old (SND p)) p)
          (FST (lh_walk e s p q d [] [] t)) /\
      u = lh_unwrite (lh_back names old (SND p)) d []
           (SND (lh_walk e s p q d [] [] t))`;;

let LH_RETRACED_EQ = prove
 (`!t u. lh_retraced t u ==> u = t`,
  REWRITE_TAC[LH_RETRACED] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`t:lh_term`;`e:lh_item list`;`s:num list`;
    `p:lh_level list#num`;`q:lh_instance->num->num`;`names:num list`;
    `old:num->num#lh_level list#lh_term list`;`d:num`;
    `[]:lh_term list`;`[]:lh_term list`] LH_UNWALK) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; MAP; LH_APPS]);;

let LH_RESTORED_PAIR = prove
 (`!t u v r q a b.
    lh_retraced (lh_sub u (lh_inst r t)) a /\
    lh_retraced (lh_sub (lh_sub v o (lh_inst q o u)) (lh_inst (lh_lsub q o r) t)) b
    ==> lh_sub v (lh_inst q a) = b`,
  MESON_TAC[LH_RETRACED_EQ; LH_SPECIAL_COMPOSE]);;

(* The earlier path has its own component numbers i, with written
   public prefixes W i. C relates them to marks b on those complete
   prefixes. P i is the earlier premise at a tuple, domains and indices.
   No branch is required when the next input has empty domain. *)
let LH_PAST = new_recursive_definition num_RECURSION
 `(!k:num->A->bool w r N J G d h t C:num->num->bool P:num->A list->A list->A list->bool.
    lh_past k w r N J G d h t C P 0 <=>
      (?u. lh_trail k w r N J G d h t u /\ lh_pure (lh_notes k w r N J G d h u)) \/
      (?i b f args. lh_trail k w r N J G d h t (lh_apps f args) /\
          (!j. lh_admissible N (d j) (h j)) /\ lh_clear N (lh_eval k w r d) f args /\
          lh_notes k w r N J G d h f =
            lh_marker k N b [] (lh_eval k w r d f) (LENGTH args) /\
          C i b /\ P i [] [] (MAP (lh_eval k w r d) args))) /\
  (!k w r N J G d h t C P n.
    lh_past k w r N J G d h t C P (SUC n) <=>
      ?a u. lh_trail k w r N J G d h t (lh_pi_tm a u) /\
         ~N (lh_eval k w r d (lh_pi_tm a u)) /\
         (!x. x IN lh_el k (lh_eval k w r d a)
           ==> lh_past k w r N J G (lh_push x d) (lh_push {} h) u C
                (\i xs ds. P i (CONS x xs) (CONS (lh_eval k w r d a) ds)) n))`;;

let LH_PAST_END = prove
 (`!k:num->A->bool w r N J G d h t C P.
    lh_past k w r N J G d h t C P 0 ==>
    !xs ds b js. lh_follow k (lh_notes k w r N J G d h t) xs ds b js
      ==> ?i. C i b /\ P i xs ds js`,
  REWRITE_TAC[LH_PAST] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> SUBST1_TAC(CONJUNCT2(MATCH_MP LH_TRAIL_SOUND th))) THENL
   [ASM_SIMP_TAC[LH_PURE_NO_END];
    MP_TAC(ISPECL [`args:lh_term list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
      `r:num->num`;`N:A->bool`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;
      `d:num->A`;`h:num->A lh_note->bool`;`f:lh_term`;`b:num`;`[]:A list`] LH_SATURATE) THEN
    ASM_REWRITE_TAC[APPEND] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[LH_FOLLOW_END] THEN REPEAT STRIP_TAC THEN EXISTS_TAC `i:num` THEN
    ASM_REWRITE_TAC[]]);;

let LH_PAST_PREMISE = prove
 (`!n k:num->A->bool w r N J G d h t C P.
    lh_past k w r N J G d h t C P n ==>
    !xs ds b js. lh_follow k (lh_notes k w r N J G d h t) xs ds b js
      ==> ?i. C i b /\ P i xs ds js`,
  INDUCT_TAC THENL [MATCH_ACCEPT_TAC LH_PAST_END; ALL_TAC] THEN
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[LH_PAST] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> SUBST1_TAC(CONJUNCT2(MATCH_MP LH_TRAIL_SOUND th))) THEN
  ASM_REWRITE_TAC[LH_NOTES; LH_MASK] THEN X_GEN_TAC `xs:A list` THEN
  DISJ_CASES_THEN2 SUBST1_TAC (CHOOSE_THEN(CHOOSE_THEN SUBST1_TAC))
    (SPEC `xs:A list` list_CASES) THENL
   [REWRITE_TAC[LH_FOLLOW; LH_PRODUCT_READ];
    REWRITE_TAC[LH_FOLLOW_PRODUCT] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> let step = MATCH_MP th
       (ASSUME `h':A IN lh_el k (lh_eval k w r d a)`) in
       FIRST_ASSUM(fun ih -> MP_TAC(SPECL [`t':A list`;`rest:A list`;`b:num`;`js:A list`]
         (MATCH_MP ih step)))) THEN ASM_REWRITE_TAC[]]);;

(* The two paths are read after the same placement of marks on the
   whole restored writing. The two inverses may use different maps. *)
let LH_ORIGIN = prove
 (`!k:num->A->bool w r N J G d h names t s earlier later paint
      C P n Q m public W X f us args xs ds b js.
    lh_retraced t earlier /\ lh_retraced (lh_sub s t) later /\
    lh_past k w r N J G d h (paint (lh_sub s earlier)) C P n /\
    lh_exposure k w r N J G d h (paint later) Q m /\
    (!i j. C i j ==> public j = lh_sub s (W i)) /\
    (X (public b) js \/
      (public b = lh_call f us args /\ lh_piece (lh_call f us args) (lh_sub s t) /\
       (lh_inherited names s t f us args ==> Q xs ds b js)))
    ==> X (public b) js \/ lh_external names s (public b) \/
        ?i. public b = lh_sub s (W i) /\ P i xs ds js`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun pre ->
    let old,rest = CONJ_PAIR pre in
    let fresh,rest = CONJ_PAIR rest in
    let past,rest = CONJ_PAIR rest in
    let exposure,rest = CONJ_PAIR rest in
    let undo = [MATCH_MP LH_RETRACED_EQ old; MATCH_MP LH_RETRACED_EQ fresh] in
    let earlier = MATCH_MP LH_PAST_PREMISE (REWRITE_RULE undo past) in
    let later = MATCH_MP LH_OBSERVATION_STABILITY (REWRITE_RULE undo exposure) in
    let read = REWRITE_RULE[later] earlier in
    STRIP_ASSUME_TAC rest THENL
     [ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th -> DISJ_CASES_TAC
        (MATCH_MP (ISPEC `names:num list` LH_CLASSIFY_PIECE) th)) THENL
       [ASM_REWRITE_TAC[];
        MP_TAC(SPECL [`xs:A list`;`ds:A list`;`b:num`;`js:A list`] read) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC) THEN
        DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC `i:num` THEN
        ASM_MESON_TAC[]]]));;
