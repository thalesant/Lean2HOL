(* Caller agreement does not identify the caller with any declaration's
   validation witness. Formal arguments are evaluated in the caller. *)
let LH_AGREE_BELOW = new_definition
 `lh_agree_below m (r:num->num) s <=> !i. i < m ==> r i = s i`;;

let LH_BELOW_LEVEL = prove
 (`!m r s. lh_agree_below m r s
    ==> !u. lh_lscope m u ==> lh_leval r u = lh_leval s u`,
  REWRITE_TAC[LH_AGREE_BELOW; LH_LSCOPE] THEN MESON_TAC[LH_LEVAL_AGREE]);;

let LH_BELOW_LEVELS = prove
 (`!m r s. lh_agree_below m r s ==> !us. ALL (lh_lscope m) us ==>
    MAP (lh_leval r) us = MAP (lh_leval s) us`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; MAP; CONS_11] THEN ASM_MESON_TAC[LH_BELOW_LEVEL]);;

let LH_BELOW_ARGUMENTS = prove
 (`!m r s. lh_agree_below m r s ==>
    !n cap us. lh_arguments n m r cap us <=> lh_arguments n m s cap us`,
  REWRITE_TAC[LH_ARGUMENTS; GSYM ALL_MEM] THEN MESON_TAC[LH_BELOW_LEVEL]);;

let LH_BELOW_DECL = prove
 (`!m r s. lh_agree_below m r s ==>
    !e cap c us a. lh_decl e m r cap c us a <=> lh_decl e m s cap c us a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `ALL (lh_lscope m) us` THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[LH_DECL; LH_INSTANCE_OK;
        MATCH_MP LH_BELOW_ARGUMENTS th; MATCH_MP LH_BELOW_LEVELS th |> SPEC `us:lh_level list`
        |> fun q -> MATCH_MP q (ASSUME `ALL (lh_lscope m) us`)]);
    ASM_REWRITE_TAC[LH_DECL; LH_ARGUMENTS]]);;

let LH_BELOW_SUBSTITUTED = prove
 (`!m r s us. lh_agree_below m r s /\ ALL (lh_lscope m) us
    ==> !v. lh_leval r (lh_lsub (lh_actuals us) v) =
            lh_leval s (lh_lsub (lh_actuals us) v)`,
  REWRITE_TAC[LH_LEVAL_SUB] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_leval r o lh_actuals us = lh_leval s o lh_actuals us`
    (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; LH_ACTUALS] THEN GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[LH_LEVAL] THEN ASM_MESON_TAC[LH_BELOW_LEVEL; ALL_EL]);;

let LH_SCOPED_PREMISES = new_definition
 `lh_scoped_premises m p <=>
    (!g a b u. p (lh_eq g a b (lh_sort_tm u)) ==> lh_lscope m u) /\
    (!g f x h i a. p (lh_field g f x h i a) ==> lh_lscope m h)`;;

let LH_DERIVED_PREMISES = prove
 (`!e m r cap p. (!z. p z ==> lh_derives e m r cap z)
                  ==> lh_scoped_premises m p`,
  REWRITE_TAC[LH_SCOPED_PREMISES] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o C MATCH_MP th)) THENL
   [DISCH_THEN(MP_TAC o MATCH_MP LH_EQ_SUPPORT) THEN
    SIMP_TAC[ALL; LH_SCOPED; LH_USCOPE; LH_PARAMS; LH_LSCOPE];
    GEN_REWRITE_TAC LAND_CONV [LH_DERIVES_CASES] THEN
    REWRITE_TAC[LH_RULE; LH_CONTEXT_RULE; LH_GOAL_DISTINCT; LH_GOAL_INJ] THEN MESON_TAC[]]);;

let LH_BELOW_TYPE_EQ = prove
 (`!m p r s. lh_agree_below m r s /\ lh_scoped_premises m p ==>
    !cap g a b. lh_type_eq r cap p g a b <=> lh_type_eq s cap p g a b`,
  REWRITE_TAC[LH_TYPE_EQ; LH_SCOPED_PREMISES] THEN MESON_TAC[LH_BELOW_LEVEL]);;

let LH_BELOW_LEGAL = prove
 (`!m p r s. lh_agree_below m r s /\ lh_scoped_premises m p ==>
    !cap g f x h i a. lh_legal r cap p g f x h i a <=> lh_legal s cap p g f x h i a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[LH_LEGAL; LH_FORM; MATCH_MP LH_BELOW_TYPE_EQ th]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_SCOPED_PREMISES]) THEN
  SUBGOAL_THEN `!g a. (?u. lh_leval r u = 0 /\ lh_has p g a (lh_sort_tm u)) <=>
                       (?u. lh_leval s u = 0 /\ lh_has p g a (lh_sort_tm u))`
    (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[LH_HAS] THEN ASM_MESON_TAC[LH_BELOW_LEVEL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `lh_lscope m h` THENL
   [SUBGOAL_THEN `lh_leval r h = lh_leval s h` (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[LH_BELOW_LEVEL]; ASM_MESON_TAC[]]);;

let LH_BELOW_SPINE = prove
 (`!m p r s. lh_agree_below m r s /\ lh_scoped_premises m p ==>
    !xs cap g f a b. lh_spine r cap p g f a xs b <=> lh_spine s cap p g f a xs b`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  FIRST_ASSUM(fun th -> ASM_REWRITE_TAC
    [LH_SPINE; LH_PI_PREM; LH_FORM; MATCH_MP LH_BELOW_TYPE_EQ th]));;

let LH_BELOW_PEER = prove
 (`!m r s. lh_agree_below m r s ==>
    !e cap n v vs peers rows i us ps ls js.
     lh_peer_at e m r cap n v vs peers rows i us ps ls js <=>
     lh_peer_at e m s cap n v vs peers rows i us ps ls js`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `ALL (lh_lscope m) us` THENL
   [FIRST_ASSUM(fun t -> FIRST_ASSUM(fun u ->
      REWRITE_TAC[LH_PEER_AT; MATCH_MP LH_BELOW_ARGUMENTS t;
                  MATCH_MP LH_BELOW_SUBSTITUTED (CONJ t u)]));
    ASM_REWRITE_TAC[LH_PEER_AT; LH_ARGUMENTS]]);;

let lh_below_rewrites th =
  map (fun t -> MATCH_MP t th) [LH_BELOW_TYPE_EQ; LH_BELOW_LEGAL; LH_BELOW_SPINE] @
  map (fun t -> MATCH_MP t (CONJUNCT1 th)) [LH_BELOW_DECL; LH_BELOW_ARGUMENTS; LH_BELOW_PEER] @
  [LH_PI_PREM; LH_LET_PREM; LH_FORM; LH_PREFIX; LH_SINGLE; LH_REBUILD];;

let LH_BELOW_MAJOR = prove
 (`!m p r s. lh_agree_below m r s /\ lh_scoped_premises m p ==>
    !e cap g vs a c ss us qs xs z zz ty.
     lh_major_mode e m r cap p g vs a c ss us qs xs z zz ty <=>
     lh_major_mode e m s cap p g vs a c ss us qs xs z zz ty`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `ALL (lh_lscope m) us` THENL
   [FIRST_ASSUM(fun t -> FIRST_ASSUM(fun u ->
      REWRITE_TAC (LH_MAJOR_MODE::
        MATCH_MP LH_BELOW_SUBSTITUTED (CONJ (CONJUNCT1 t) u)::lh_below_rewrites t)));
    ASM_REWRITE_TAC[LH_MAJOR_MODE; LH_REBUILD; LH_SINGLE; LH_ARGUMENTS]]);;

let LH_BELOW_CORE_GUARDS = prove
 (`!m p r s. lh_agree_below m r s /\ lh_scoped_premises m p ==>
    !cap g x. lh_scoped m g x ==>
     (!u v q. (lh_sort_guard r cap u v /\ x = lh_sort_tm u /\ q <=>
                lh_sort_guard s cap u v /\ x = lh_sort_tm u /\ q)) /\
     (!a b c d u v q. (lh_leval r u <= cap /\ lh_leval r v <= cap /\
       p (lh_eq g a b (lh_sort_tm u)) /\
       p (lh_eq (lh_ext g a) c d (lh_sort_tm v)) /\ q <=>
       lh_leval s u <= cap /\ lh_leval s v <= cap /\
       p (lh_eq g a b (lh_sort_tm u)) /\
       p (lh_eq (lh_ext g a) c d (lh_sort_tm v)) /\ q))`,
  REWRITE_TAC[LH_SCOPED_PREMISES; LH_SORT_GUARD] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `!u. x = lh_sort_tm u ==> lh_lscope m u` ASSUME_TAC THENL
     [UNDISCH_TAC `lh_scoped m g x` THEN REWRITE_TAC[LH_SCOPED; LH_USCOPE; LH_LSCOPE] THEN
      MESON_TAC[LH_PARAMS]; ASM_MESON_TAC[LH_BELOW_LEVEL]];
    ASM_MESON_TAC[LH_BELOW_LEVEL]]);;

let LH_BELOW_EQUATION = prove
 (`!m p r s. lh_agree_below m r s /\ lh_scoped_premises m p ==>
    !e cap g x y t. lh_scoped m g x ==>
    (lh_equation e m r cap p g x y t <=> lh_equation e m s cap p g x y t) /\
    (lh_directed e m r cap p g x y t <=> lh_directed e m s cap p g x y t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    let guard = MATCH_MP (SPECL [`cap:num`; `g:lh_entry list`; `x:lh_term`]
        (MATCH_MP LH_BELOW_CORE_GUARDS th)) (ASSUME `lh_scoped m g x`) in
    REWRITE_TAC ([LH_EQUATION; LH_DIRECTED; LH_FRAME; LH_CORE; LH_PROJECT; LH_STRUCT_ETA;
       LH_PRINCIPAL; LH_UNFOLD; LH_PROJ_BETA; LH_IOTA; LH_QUOT_BETA; LH_MAJOR_PREFIX;
       guard; MATCH_MP LH_BELOW_MAJOR th] @ lh_below_rewrites th)));;

let LH_BELOW_RULE = prove
 (`!m p r s. lh_agree_below m r s /\ lh_scoped_premises m p ==>
    !e cap z. lh_rule e m r cap p z <=> lh_rule e m s cap p z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC ([LH_RULE; LH_CONTEXT_RULE; LH_TRAVERSE; ALL] @ lh_below_rewrites th) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REPEAT (AP_TERM_TAC THEN ABS_TAC) THEN
    ASM_CASES_TAC `lh_scoped m g x` THEN ASM_SIMP_TAC[MATCH_MP LH_BELOW_EQUATION th]));;

let LH_BELOW_DERIVES = prove
 (`!m r s. lh_agree_below m r s ==>
    !e cap z. lh_derives e m r cap z ==> lh_derives e m s cap z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`z:lh_goal`,`z:lh_goal`) THEN
  GEN_REWRITE_TAC I [GSYM (REWRITE_RULE[IN] (ISPECL
     [`lh_derives e m r cap`; `lh_derives e m s cap`] SUBSET))] THEN
  MATCH_MP_TAC LH_DERIVES_INDUCT THEN
  REWRITE_TAC[SUBSET; LH_INFER; GSYM ALL_MEM; REWRITE_RULE[IN] IN_INTER; IN] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_INTRO THEN
  EXISTS_TAC `ps:lh_goal list` THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_scoped_premises m (\z. MEM z ps)` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_DERIVED_PREMISES THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`; `r:num->num`; `cap:num`] THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[LH_BELOW_RULE]]);;

let LH_BELOW_EQUAL = prove
 (`!m r s. lh_agree_below m r s ==> !e cap. lh_derives e m r cap = lh_derives e m s cap`,
  REWRITE_TAC[FUN_EQ_THM; LH_AGREE_BELOW] THEN
  MESON_TAC[REWRITE_RULE[LH_AGREE_BELOW] LH_BELOW_DERIVES]);;

let LH_BELOW_FINITE = prove
 (`!m r. ?s. lh_fs s /\ lh_agree_below m r s`,
  REWRITE_TAC[LH_FS; LH_AGREE_BELOW] THEN REPEAT GEN_TAC THEN
  EXISTS_TAC `\i. if i < m then (r:num->num) i else 0` THEN
  CONJ_TAC THENL [EXISTS_TAC `m:num` THEN SIMP_TAC[GSYM NOT_LE]; SIMP_TAC[]]);;
