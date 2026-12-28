(* Cut an alignment at the end of the shared arguments even if the
   major telescope has no legal inhabitants. *)
let LH_ALIGN_CUT = prove
 (`!es r cap p g ts ds.
    lh_align r cap p g (APPEND es ts) ds ==>
    ?xs ys. ds = APPEND xs ys /\ lh_align r cap p g es xs /\
            lh_align r cap p (APPEND g es) ts ys`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; LH_ALIGN; APPEND_NIL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`[]:lh_entry list`;`ds:lh_entry list`] THEN ASM_REWRITE_TAC[APPEND];
    FIRST_X_ASSUM(MP_TAC o SPECL [`r:num->num`;`cap:num`;`p:lh_goal->bool`;
      `lh_ext g a`;`ts:lh_entry list`;`bs:lh_entry list`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MAP_EVERY EXISTS_TAC [`CONS (lh_assume b) xs`;`ys:lh_entry list`] THEN
    ASM_REWRITE_TAC[APPEND; LH_ENTRY_INJ; CONS_11] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_EXT; GSYM APPEND_ASSOC; APPEND]) THEN
    ASM_REWRITE_TAC[LH_EXT]]);;

let LH_WALK_CUT = prove
 (`!es k:num->A->bool w r d ts xs u.
    lh_walk_fields k w r d (APPEND es ts) xs u
    ==> ?ys zs p. xs = APPEND ys zs /\ lh_walk_fields k w r d es ys p /\
                    lh_walk_fields k w r p ts zs u`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; LH_WALK_FIELDS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`[]:A list`;`xs:A list`;`d:num->A`] THEN ASM_REWRITE_TAC[APPEND];
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
      `lh_push (x:A) d`;`ts:lh_entry list`;`xs':A list`;`u:num->A`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MAP_EVERY EXISTS_TAC [`CONS (x:A) ys`;`zs:A list`;`p:num->A`] THEN
    ASM_REWRITE_TAC[APPEND; LH_ENTRY_INJ; CONS_11] THEN
    CONV_TAC(DEPTH_CONV UNWIND_CONV) THEN ASM_REWRITE_TAC[]]);;

let LH_WALK_POSITION = prove
 (`!es k:num->A->bool w r d xs u i a.
    lh_walk_fields k w r d es xs u /\ i < LENGTH es /\ EL i es = lh_assume a
    ==> ?ls. LENGTH ls = i /\ (!j. j < i ==> EL j ls = EL j xs) /\
             EL i xs IN lh_el k (lh_eval k w r (lh_row_values d ls) a)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_WALK_FIELDS; LENGTH; CONJUNCT1 LT] THEN
  MAP_EVERY X_GEN_TAC [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
    `xs:A list`;`u:num->A`] THEN GEN_REWRITE_TAC I [LH_FORALL_INDEX] THEN CONJ_TAC THEN
  REWRITE_TAC[EL; TL; HD; LT_SUC] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `[]:A list` THEN ASM_REWRITE_TAC[LENGTH; LT; EL; HD] THEN
    SUBGOAL_THEN `lh_row_values (d:num->A) [] = d` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; LH_ROW_VALUES; LENGTH; LT; SUB_0]; ASM_MESON_TAC[LH_ENTRY_INJ]];
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;
      `lh_push (x:A) d`;`xs':A list`;`u:num->A`;`i:num`;`a:lh_term`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    EXISTS_TAC `CONS (x:A) ls` THEN ASM_REWRITE_TAC[LENGTH; EL; TL; LH_STACK_CONS] THEN
    GEN_REWRITE_TAC I [LH_FORALL_INDEX] THEN ASM_SIMP_TAC[EL; HD; TL; LT_SUC]]);;

let LH_SHARED_ENTRIES = prove
 (`!k:num->A->bool y r d vs v ls u.
    let es = APPEND (MAP (lh_assume o lh_motive vs v) (lh_enum vs))
                    (MAP (lh_assume o lh_method vs) (lh_enum (lh_rows vs))) in
    lh_walk_fields k y r d es ls u ==>
    LENGTH ls = lh_width vs /\ u = lh_row_values d ls /\
    (!i. i < LENGTH vs ==>
       ?p. LENGTH p = i /\ (!h. h < i ==> EL h p = EL h ls) /\
           EL i ls IN lh_el k (lh_eval k y r (lh_row_values d p) (lh_motive vs v i))) /\
    (!j. j < LENGTH (lh_rows vs) ==>
       ?p. LENGTH p = LENGTH vs + j /\
           (!h. h < LENGTH vs + j ==> EL h p = EL h ls) /\
           EL (LENGTH vs + j) ls IN lh_el k (lh_eval k y r (lh_row_values d p) (lh_method vs j)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    ASSUME_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP LH_WALK_STACK th)) THEN
  let es = `APPEND (MAP (lh_assume o lh_motive vs v) (lh_enum vs))
                   (MAP (lh_assume o lh_method vs) (lh_enum (lh_rows vs)))` in
  ASM_REWRITE_TAC[LH_WIDTH; LENGTH_APPEND; LENGTH_MAP; LH_ENUM; LENGTH_LIST_OF_SEQ] THEN
  CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_WALK_POSITION THEN
  MAP_EVERY EXISTS_TAC [es;`u:num->A`] THEN
  (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH_MAP; EL_APPEND; LH_ENUM; LENGTH_LIST_OF_SEQ] THEN
  ASM_SIMP_TAC[EL_MAP; EL_LIST_OF_SEQ; LENGTH_LIST_OF_SEQ; o_THM; I_THM; LT_ADD_LCANCEL;
    ARITH_RULE `~(m + j < m)`; ADD_SUB2; ARITH_RULE `(m + j) - m = j`] THEN
  ASM_ARITH_TAC);;

let LH_SHARED_ARGUMENTS = prove
 (`!k:num->A->bool y r q ps vs v args u.
    lh_walk_fields k y r q (lh_shared ps vs v) args u ==>
    ?xs ls d. args = APPEND xs ls /\ LENGTH xs = LENGTH ps /\
      lh_walk_fields k y r q ps xs d /\ d = lh_row_values q xs /\
      u = lh_row_values d ls /\ LENGTH ls = lh_width vs /\
    (!i. i < LENGTH vs ==>
       ?p. LENGTH p = i /\ (!h. h < i ==> EL h p = EL h ls) /\
           EL i ls IN lh_el k (lh_eval k y r (lh_row_values d p) (lh_motive vs v i))) /\
    (!j. j < LENGTH (lh_rows vs) ==>
       ?p. LENGTH p = LENGTH vs + j /\
           (!h. h < LENGTH vs + j ==> EL h p = EL h ls) /\
           EL (LENGTH vs + j) ls IN lh_el k (lh_eval k y r (lh_row_values d p) (lh_method vs j)))`,
  REWRITE_TAC[LH_SHARED] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP LH_WALK_CUT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_SHARED_ENTRIES)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_WALK_STACK o
    check (fun th -> vfree_in `ys:A list` (concl th))) THEN
  MAP_EVERY EXISTS_TAC [`ys:A list`;`zs:A list`;`p:num->A`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
