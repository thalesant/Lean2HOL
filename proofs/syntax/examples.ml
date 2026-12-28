(* The written levels differ even at an identical occurrence path. The
   equality under every assignment is strictly stronger than coincidence
   under a chosen assignment. *)
let LH_MAX_ORIGINS = prove
 (`!r path c u v. ~(u = v)
     ==> lh_lequiv (lh_max u v) (lh_max v u) /\
         ~(lh_const_tm c [lh_max u v] = lh_const_tm c [lh_max v u]) /\
         lh_ground r (lh_const_tm c [lh_max u v]) =
         lh_ground r (lh_const_tm c [lh_max v u]) /\
         ~(lh_occurrence r path c [lh_max u v] = lh_occurrence r path c [lh_max v u]) /\
         lh_key r c [lh_max u v] = lh_key r c [lh_max v u]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[LH_LEQUIV; LH_LEVAL; LH_GROUND; LH_MAP_LEVELS; LH_OCCURRENCE;
                  LH_KEY; PAIR_EQ; LH_TERM_INJ; LH_LEVEL_INJ; CONS_11; MAP; o_THM] THEN
  MESON_TAC[ARITH_RULE `MAX i j = MAX j i`]);;

let LH_EQUAL_ONCE = prove
 (`lh_leval (\i. 0) (lh_param 0) = lh_leval (\i. 0) lh_zero /\
   ~lh_lequiv (lh_param 0) lh_zero`,
  REWRITE_TAC[LH_LEVAL; LH_LEQUIV; NOT_FORALL_THM] THEN
  EXISTS_TAC `\i:num. 1` THEN ARITH_TAC);;

(* Open a body in a caller context of length three, replacing the
   innermost variable by index 2. Under the let its copy must become 3.
   The let variable at index 0 must stay bound. *)
let LH_LET_SECOND = prove
 (`!c. lh_plug (lh_var 2)
          (lh_let (lh_apply (lh_var 2) (lh_var 0))
                  (lh_apply (lh_var 1) (lh_var 0))
                  (lh_proj_tm c 1 (lh_apply (lh_var 1) (lh_var 0)))) =
       lh_let (lh_apply (lh_var 1) (lh_var 2))
              (lh_apply (lh_var 0) (lh_var 2))
              (lh_proj_tm c 1 (lh_apply (lh_var 3) (lh_var 0)))`,
  REWRITE_TAC[LH_PLUG; LH_SUB; num_CONV `3`; num_CONV `2`; num_CONV `1`;
              LH_PUSH; LH_LIFT_CLAUSES; LH_RENAME]);;

let LH_LET_SECOND_FREE = prove
 (`!c. lh_scope 4
          (lh_let (lh_apply (lh_var 2) (lh_var 0))
                  (lh_apply (lh_var 1) (lh_var 0))
                  (lh_proj_tm c 1 (lh_apply (lh_var 1) (lh_var 0)))) /\
        lh_scope 3
          (lh_let (lh_apply (lh_var 1) (lh_var 2))
                  (lh_apply (lh_var 0) (lh_var 2))
                  (lh_proj_tm c 1 (lh_apply (lh_var 3) (lh_var 0)))) /\
        (!i. lh_uses i (lh_proj_tm c 1 (lh_apply (lh_var 3) (lh_var 0))) <=>
             i = 3 \/ i = 0)`,
  REWRITE_TAC[LH_SCOPE; LH_USES] THEN ARITH_TAC);;

(* The remaining field telescope is [b : B a] with a at index 0.
   After the first projection it is [b : B (t.0)] in the caller. *)
let LH_SECOND_FIELD = prove
 (`!c t. lh_topen [lh_proj_tm c 0 t] [lh_assume (lh_apply (lh_var 1) (lh_var 0))] =
          [lh_assume (lh_apply (lh_var 0) (lh_proj_tm c 0 t))]`,
  REWRITE_TAC[LH_TOPEN; LH_FEED; LH_TSUB; LH_EMAP; LH_SUB; LH_PUSH; ONE]);;

let LH_FIELD_SUB = prove
 (`!b c t s. lh_sub s (lh_plug (lh_proj_tm c 0 t) b) =
             lh_plug (lh_proj_tm c 0 (lh_sub s t)) (lh_sub (lh_lift s) b)`,
  REWRITE_TAC[LH_SUB_PLUG; LH_SUB]);;

let LH_ARGUMENT_ORDER = prove
 (`!f x y. lh_apps f [x;y] = lh_apply (lh_apply f x) y /\
           lh_open_many [x;y] (lh_apply (lh_var 1) (lh_var 0)) = lh_apply x y`,
  REWRITE_TAC[LH_APPS; LH_OPEN_MANY; LH_FEED; LH_SUB; LH_PUSH; ONE]);;

let LH_LOCAL_DEFINITION = prove
 (`!a v b. lh_local [lh_define a v; lh_assume b] 1
             (lh_define (lh_weaken 2 a) (lh_weaken 2 v))`,
  REWRITE_TAC[LH_LOCAL; LENGTH; REVERSE; APPEND; ONE; EL; HD; TL; LH_EMAP;
              num_CONV `2`] THEN ARITH_TAC);;
