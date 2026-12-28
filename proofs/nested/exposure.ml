(* The derivation belongs to the original expression. The specialized
   syntax on either side need not have a typing derivation of its own. *)
let LH_TRAIL = new_definition
 `lh_trail (k:num->A->bool) w r N J G d h t u <=>
    t = u \/
    ?e m cap g x y a q s.
      t = lh_sub s (lh_inst q x) /\ u = lh_sub s (lh_inst q y) /\
      lh_watch k w e m (lh_leval r o q) cap g N J G
        (lh_eval k w r d o s) (lh_notes k w r N J G d h o s) /\
      lh_path (lh_derives e m (lh_leval r o q) cap) g x y a`;;

let LH_TRAIL_PATH = prove
 (`!k:num->A->bool w e m r cap g N J G d h x y a.
     lh_watch k w e m r cap g N J G d h /\
     lh_path (lh_derives e m r cap) g x y a
     ==> lh_trail k w r N J G d h x y`,
  REWRITE_TAC[LH_TRAIL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`g:lh_entry list`;
    `x:lh_term`;`y:lh_term`;`a:lh_term`;`lh_param`;`lh_var`] THEN
  ASM_REWRITE_TAC[LH_SUB_ID; LH_INST_ID; o_DEF; LH_NOTES; LH_EVAL; LH_LEVAL; ETA_AX]);;

let LH_TRAIL_SOUND = prove
 (`!k:num->A->bool w r N J G d h t u.
    lh_trail k w r N J G d h t u ==>
    lh_eval k w r d t = lh_eval k w r d u /\
    lh_notes k w r N J G d h t = lh_notes k w r N J G d h u`,
  REWRITE_TAC[LH_TRAIL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_NOTES_SUB; LH_NOTES_INST; LH_EVAL_SUB; LH_EVAL_INST] THEN
  REWRITE_TAC[GSYM PAIR_EQ; GSYM LH_DECORATED] THEN
  MATCH_MP_TAC LH_PATH_NOTES THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`g:lh_entry list`;
    `a:lh_term`] THEN ASM_REWRITE_TAC[]);;

(* R lists exactly the marked endpoints selected by a written exposure.
   Arguments of R are the actual tuple, successive domain codes,
   occurrence number and terminal indices. A clean suffix can stop early. *)
let LH_EXPOSURE = new_recursive_definition num_RECURSION
 `(!k:num->A->bool w r N J G d h t R:A list->A list->num->A list->bool.
    lh_exposure k w r N J G d h t R 0 <=>
      (?u. lh_trail k w r N J G d h t u /\ lh_pure (lh_notes k w r N J G d h u) /\
           R = (\xs ds b js. F)) \/
      (?f args i. lh_trail k w r N J G d h t (lh_apps f args) /\
        (!j. lh_admissible N (d j) (h j)) /\ lh_clear N (lh_eval k w r d) f args /\
        lh_notes k w r N J G d h f =
          lh_marker k N i [] (lh_eval k w r d f) (LENGTH args) /\
        R = (\xs ds b js. xs = [] /\ ds = [] /\ b = i /\
                           js = MAP (lh_eval k w r d) args))) /\
  (!k w r N J G d h t R n.
    lh_exposure k w r N J G d h t R (SUC n) <=>
      ?a u B. lh_trail k w r N J G d h t (lh_pi_tm a u) /\
         ~N (lh_eval k w r d (lh_pi_tm a u)) /\
         (!x. x IN lh_el k (lh_eval k w r d a)
            ==> lh_exposure k w r N J G (lh_push x d) (lh_push {} h) u (B x) n) /\
         R = (\xs ds b js. ?x ys cs.
            xs = CONS x ys /\ ds = CONS (lh_eval k w r d a) cs /\
            x IN lh_el k (lh_eval k w r d a) /\ B x ys cs b js))`;;

let LH_EXPOSE_END = prove
 (`!k:num->A->bool w r N J G d h t R.
    lh_exposure k w r N J G d h t R 0 ==>
    !xs ds b js. lh_follow k (lh_notes k w r N J G d h t) xs ds b js <=> R xs ds b js`,
  REWRITE_TAC[LH_EXPOSURE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> SUBST1_TAC(CONJUNCT2(MATCH_MP LH_TRAIL_SOUND th))) THENL
   [ASM_SIMP_TAC[LH_PURE_NO_END];
    MP_TAC(ISPECL [`args:lh_term list`;`k:num->A->bool`;`w:lh_symbol->A list->A`;
      `r:num->num`;`N:A->bool`;`J:num->num`;`G:lh_symbol->A lh_note->bool`;
      `d:num->A`;`h:num->A lh_note->bool`;`f:lh_term`;`i:num`;`[]:A list`] LH_SATURATE) THEN
    ASM_REWRITE_TAC[APPEND] THEN SIMP_TAC[LH_FOLLOW_END]]);;

let LH_OBSERVATION_STABILITY = prove
 (`!n k:num->A->bool w r N J G d h t R.
    lh_exposure k w r N J G d h t R n ==>
    !xs ds b js. lh_follow k (lh_notes k w r N J G d h t) xs ds b js <=> R xs ds b js`,
  INDUCT_TAC THENL [MATCH_ACCEPT_TAC LH_EXPOSE_END; ALL_TAC] THEN
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[LH_EXPOSURE] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> SUBST1_TAC(CONJUNCT2(MATCH_MP LH_TRAIL_SOUND th))) THEN
  ASM_REWRITE_TAC[LH_NOTES; LH_MASK] THEN X_GEN_TAC `xs:A list` THEN
  DISJ_CASES_THEN2 SUBST1_TAC (CHOOSE_THEN(CHOOSE_THEN SUBST1_TAC))
    (SPEC `xs:A list` list_CASES) THENL
   [REWRITE_TAC[LH_FOLLOW; LH_PRODUCT_READ; NOT_CONS_NIL];
    REWRITE_TAC[LH_FOLLOW_PRODUCT; CONS_11] THEN
    ASM_CASES_TAC `h':A IN lh_el k (lh_eval k w r d a)` THENL
     [FIRST_X_ASSUM(fun th -> let rec_step = MATCH_MP th
        (ASSUME `h':A IN lh_el k (lh_eval k w r d a)`) in
        FIRST_ASSUM(fun ih -> REWRITE_TAC[MATCH_MP ih rec_step])) THEN
      ASM_MESON_TAC[];
      ASM_MESON_TAC[]]]);;

let LH_COMPARE_EXPOSURES = prove
 (`!k:num->A->bool w r N J G d h t R n w' r' N' J' G' d' h' t' Q m.
    lh_exposure k w r N J G d h t R n /\
    lh_exposure k w' r' N' J' G' d' h' t' Q m /\
    lh_notes k w r N J G d h t = lh_notes k w' r' N' J' G' d' h' t'
    ==> R = Q`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun pre ->
    let left,rest = CONJ_PAIR pre in
    let right,same = CONJ_PAIR rest in
    REWRITE_TAC[FUN_EQ_THM] THEN
    REWRITE_TAC[GSYM(MATCH_MP LH_OBSERVATION_STABILITY left);
      GSYM(MATCH_MP LH_OBSERVATION_STABILITY right); same]));;

(* A supplied term can contain the same spelling as an inherited
   one. Purity of its evaluated evidence suffices. *)
let LH_CLEAN_SPECIAL = prove
 (`!k:num->A->bool w r N J G d h names s q t y.
    lh_absent names t /\
    (!i ns. ~MEM i names ==> lh_pure (G (lh_global i ns))) /\
    (!bs. lh_pure (G (lh_bytes bs))) /\
    (!i. lh_pure (lh_notes k w r N J G d h (s i))) /\
    lh_trail k w r N J G d h (lh_sub s (lh_inst q t)) y
    ==> lh_pure (lh_notes k w r N J G d h y) /\
        !xs ds b js. ~lh_follow k (lh_notes k w r N J G d h y) xs ds b js`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> SUBST1_TAC(SYM(CONJUNCT2(MATCH_MP LH_TRAIL_SOUND th)))) THEN
  REWRITE_TAC[LH_NOTES_SUB; LH_NOTES_INST] THEN
  CONJ_TAC THENL [ALL_TAC; REPEAT GEN_TAC THEN MATCH_MP_TAC LH_PURE_NO_END] THEN
  MATCH_MP_TAC LH_CLEAN_NOTES THEN EXISTS_TAC `names:num list` THEN
  ASM_REWRITE_TAC[o_THM]);;
