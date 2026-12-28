(* Audit the three datatypes as well as every definition and proved lemma.
   Pin the main substitution and dependency interfaces after all loads. *)
let () =
  let results =
    [LH_LEVEL_INDUCT; LH_LEVEL_RECURSION; LH_LEVEL_INJ; LH_LEVEL_DISTINCT;
     LH_LEVAL; LH_LSUB; LH_LVARS; LH_LEVAL_UNIQUE; LH_LEVAL_SUB;
     LH_LSUB_ID; LH_LSUB_COMPOSE; LH_LVARS_FINITE; LH_LVARS_SUB;
     LH_LEVAL_AGREE; LH_LSUB_AGREE; LH_LEQUIV; LH_LLE;
     LH_LEQUIV_EQUIVALENCE; LH_LEQUIV_CONG; LH_LLE_ORDER;
     LH_LCOMPARE_SUB; LH_LSUB_CONG; LH_IMAX_NEST;
     LH_COLLECT; LH_IN_COLLECT; LH_COLLECT_FINITE; LH_COLLECT_CLAUSES;
     LH_LSCOPE; LH_LSCOPE_SUB; LH_ACTUALS; LH_ARGUMENTS; LH_ARGUMENT_AT;
     LH_LEVEL_INSTANCE; LH_LEVELS_AGREE; LH_LEVELS_EQ; LH_LEVELS_SUB;
     LH_KEY; LH_OCCURRENCE; LH_KEY_EQ; LH_KEY_SUB; LH_FS;
     LH_FINITE_AGREEMENT; LH_FINITE_CLAIM;
     LH_TERM_INDUCT; LH_TERM_RECURSION; LH_TERM_INJ; LH_TERM_DISTINCT;
     LH_SCOPE; LH_USES; LH_PARAMS; LH_PARAMS_FINITE; LH_SCOPE_SUC;
     LH_SCOPE_USES; LH_SCOPE_MONO; LH_MAP_LEVELS; LH_MAP_LEVELS_ID;
     LH_MAP_LEVELS_COMPOSE; LH_MAP_LEVELS_SCOPE; LH_MAP_LEVELS_USES;
     LH_INST; LH_INST_ID; LH_INST_COMPOSE;
     LH_NUMLEVEL; LH_NUMLEVEL_EVAL; LH_NUMLEVEL_VARS; LH_GROUND;
     LH_GROUND_INST; LH_GROUND_IDEMPOTENT; LH_GROUND_CLOSED;
     LH_GROUND_AGREE; LH_INST_PARAMS; LH_USCOPE; LH_INST_SCOPE;
     LH_CONSTANT_INSTANCE; LH_GROUND_LIST_AGREE; LH_FINITE_TERMS;
     LH_RUP; LH_NUM_EXT; LH_RUP_ID; LH_RUP_COMPOSE; LH_RENAME; LH_RENAME_ID;
     LH_RENAME_COMPOSE; LH_RENAME_MAP; LH_RENAME_PARAMS; LH_RUP_USED;
     LH_RENAME_USES; LH_REN_OK; LH_RUP_OK; LH_RENAME_SCOPE; LH_WEAKEN;
     LH_WEAKEN_ZERO; LH_WEAKEN_ONE; LH_WEAKEN_ADD; LH_WEAKEN_SCOPE;
     LH_WEAKEN_USES;
     LH_PUSH; LH_LIFT; LH_LIFT_CLAUSES; LH_SUB; LH_LIFT_ID; LH_SUB_ID;
     LH_LIFT_REN; LH_RENAME_AS_SUB; LH_LIFT_PRE; LH_SUB_RENAME;
     LH_RUP_SUC; LH_LIFT_POST; LH_RENAME_SUB; LH_LIFT_SUC; LH_LIFT_SHIFT;
     LH_LIFT_COMPOSE; LH_SUB_COMPOSE; LH_LIFT_MAP; LH_SUB_MAP;
     LH_SUB_INST; LH_SUB_GROUND; LH_PLUG; LH_PUSH_SUC; LH_PLUG_SHIFT;
     LH_SUB_PUSH; LH_SUB_PLUG; LH_MAP_PLUG;
     LH_LIFT_USES; LH_SUB_USES; LH_LIFT_PARAMS; LH_SUB_PARAMS; LH_LIFT_AGREE;
     LH_SUB_AGREE; LH_RENAME_AGREE; LH_SUB_OK; LH_LIFT_OK; LH_SUB_SCOPE;
     LH_SUB_USCOPE; LH_SUB_OK_COMPOSE; LH_PLUG_OK; LH_PLUG_SCOPE;
     LH_PLUG_UNUSED; LH_SKIP_SCOPE;
     LH_ENTRY_INDUCT; LH_ENTRY_RECURSION; LH_ENTRY_INJ; LH_ENTRY_DISTINCT;
     LH_EMAP; LH_ENTRY_SCOPE; LH_ENTRY_PARAMS; LH_BIND;
     LH_ENTRY_PARAMS_FINITE; LH_ENTRY_SUB_ID; LH_ENTRY_SUB_COMPOSE;
     LH_ENTRY_MAP_SUB; LH_ENTRY_SUB_SCOPE; LH_ENTRY_MAP_SCOPE;
     LH_ENTRY_WEAKEN; LH_ENTRY_WEAKEN_ADD; LH_BIND_SCOPE; LH_BIND_SUB;
     LH_BIND_MAP; LH_LOCAL; LH_LOCAL_LAST; LH_LOCAL_PREV;
     LH_TSCOPE; LH_TSUB; LH_TREN; LH_TMAP; LH_CLOSE; LH_TSCOPE_APPEND;
     LH_TSCOPE_SNOC; LH_ENTRY_AT; LH_LOCAL_SCOPE; LH_TSUB_LENGTH;
     LH_TSUB_ID; LH_TSUB_COMPOSE; LH_TSUB_APPEND; LH_TSUB_SCOPE;
     LH_TREN_SCOPE; LH_TREN_COMPOSE; LH_TWEAKEN; LH_TMAP_SCOPE;
     LH_TMAP_SUB; LH_CLOSE_SCOPE; LH_CLOSE_SUB; LH_CLOSE_MAP; LH_TSUB_AT;
     LH_ITER_LIFT_BOUND; LH_ITER_LIFT_FREE; LH_LIFT_WEAKEN;
     LH_ENTRY_MAP_ID; LH_ENTRY_MAP_COMPOSE; LH_TMAP_ID; LH_TMAP_COMPOSE;
     LH_TINST; LH_TGROUND; LH_TINST_COMPOSE; LH_TGROUND_INST;
     LH_TINST_SUB; LH_TGROUND_SUB; LH_ENTRY_GROUND_AGREE;
     LH_TGROUND_AGREE; LH_BIND_PARAMS; LH_CLOSE_PARAMS; LH_TINST_PARAMS;
     LH_TINST_SCOPE; LH_TGROUND_CLOSED;
     LH_APPS; LH_APPS_APPEND; LH_APPS_SCOPE; LH_APPS_SUB; LH_APPS_MAP;
     LH_FEED; LH_FEED_APPEND; LH_FEED_TAIL; LH_FEED_AT; LH_FEED_OK;
     LH_FEED_MAP; LH_PUSH_LIFT; LH_FEED_LIFT; LH_OPEN_MANY;
     LH_OPEN_SINGLE; LH_OPEN_SCOPE; LH_OPEN_SUB; LH_OPEN_MAP; LH_TOPEN;
     LH_TOPEN_SCOPE; LH_TOPEN_SUB; LH_TOPEN_MAP; LH_LOCAL_SPLIT;
     LH_ENTRY_LIFT_WEAKEN; LH_LOCAL_SUB;
     LH_DEPENDENCIES; LH_DEPENDENCIES_FINITE; LH_DEPENDENCIES_AGREE;
     LH_CLAIM_AGREEMENT; LH_CLAIM_CEILING; LH_LEVEL_BOUND;
     LH_UNBOUNDED_PARAM;
     LH_MAX_ORIGINS; LH_EQUAL_ONCE; LH_LET_SECOND; LH_LET_SECOND_FREE;
     LH_SECOND_FIELD; LH_FIELD_SUB; LH_ARGUMENT_ORDER;
     LH_LOCAL_DEFINITION] in
  if List.length results <> 244 || List.length (List.sort_uniq compare results) <> 244
  then failwith "Stage 4 inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 4 result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_LEVAL_SUB" LH_LEVAL_SUB
    `!u s r. lh_leval r (lh_lsub s u) = lh_leval (lh_leval r o s) u`;
  lh_check "LH_LSUB_COMPOSE" LH_LSUB_COMPOSE
    `!u s t. lh_lsub t (lh_lsub s u) = lh_lsub (lh_lsub t o s) u`;
  lh_check "LH_LEQUIV_CONG" LH_LEQUIV_CONG
    `!u v a b. lh_lequiv u v /\ lh_lequiv a b
       ==> lh_lequiv (lh_succ u) (lh_succ v) /\
           lh_lequiv (lh_max u a) (lh_max v b) /\
           lh_lequiv (lh_imax_expr u a) (lh_imax_expr v b)`;
  lh_check "LH_LCOMPARE_SUB" LH_LCOMPARE_SUB
    `!u v s. (lh_lequiv u v ==> lh_lequiv (lh_lsub s u) (lh_lsub s v)) /\
             (lh_lle u v ==> lh_lle (lh_lsub s u) (lh_lsub s v))`;
  lh_check "LH_LEVEL_INSTANCE" LH_LEVEL_INSTANCE
    `!n m r cap us u.
       lh_arguments n m r cap us /\ lh_lscope n u
       ==> lh_lscope m (lh_lsub (lh_actuals us) u) /\
           lh_leval r (lh_lsub (lh_actuals us) u) =
           lh_leval (\i. EL i (MAP (lh_leval r) us)) u`;
  lh_check "LH_LEVELS_EQ" LH_LEVELS_EQ
    `!us vs. ALL2 lh_lequiv us vs <=>
             !r. MAP (lh_leval r) us = MAP (lh_leval r) vs`;
  lh_check "LH_KEY_SUB" LH_KEY_SUB
    `!r c us s. lh_key r c (MAP (lh_lsub s) us) = lh_key (lh_leval r o s) c us`;
  lh_check "LH_FINITE_CLAIM" LH_FINITE_CLAIM
    `!s:num->bool j:(num->num)->num->bool.
       FINITE s /\ (!r q. (!i. i IN s ==> q i = r i) ==> j q = j r)
       ==> ((!r. lh_fs r ==> ?b. !n. b <= n ==> j r n) <=>
            (!r. ?b. !n. b <= n ==> j r n))`;
  lh_check "LH_SCOPE_USES" LH_SCOPE_USES
    `!t n. lh_scope n t <=> !i. lh_uses i t ==> i < n`;
  lh_check "LH_INST_COMPOSE" LH_INST_COMPOSE
    `!t s q. lh_inst q (lh_inst s t) = lh_inst (lh_lsub q o s) t`;
  lh_check "LH_GROUND_INST" LH_GROUND_INST
    `!t s r. lh_ground r (lh_inst s t) = lh_ground (lh_leval r o s) t`;
  lh_check "LH_GROUND_AGREE" LH_GROUND_AGREE
    `!t r q. (!i. i IN lh_params t ==> r i = q i) ==> lh_ground r t = lh_ground q t`;
  lh_check "LH_CONSTANT_INSTANCE" LH_CONSTANT_INSTANCE
    `!n m r cap us t.
       lh_arguments n m r cap us /\ lh_uscope n t
       ==> lh_uscope m (lh_inst (lh_actuals us) t) /\
           lh_ground r (lh_inst (lh_actuals us) t) =
           lh_ground (\i. EL i (MAP (lh_leval r) us)) t`;
  lh_check "LH_RENAME_COMPOSE" LH_RENAME_COMPOSE
    `!t r q. lh_rename q (lh_rename r t) = lh_rename (q o r) t`;
  lh_check "LH_WEAKEN_SCOPE" LH_WEAKEN_SCOPE
    `!t n d. lh_scope n t ==> lh_scope (d+n) (lh_weaken d t)`;
  lh_check "LH_LIFT_CLAUSES" LH_LIFT_CLAUSES
    `(!s. lh_lift s 0 = lh_var 0) /\
     (!s i. lh_lift s (SUC i) = lh_rename SUC (s i))`;
  lh_check "LH_LIFT_COMPOSE" LH_LIFT_COMPOSE
    `!s q. lh_lift (lh_sub q o s) = lh_sub (lh_lift q) o lh_lift s`;
  lh_check "LH_SUB_COMPOSE" LH_SUB_COMPOSE
    `!t s q. lh_sub q (lh_sub s t) = lh_sub (lh_sub q o s) t`;
  lh_check "LH_SUB_INST" LH_SUB_INST
    `!t s p. lh_inst p (lh_sub s t) = lh_sub (lh_inst p o s) (lh_inst p t)`;
  lh_check "LH_SUB_GROUND" LH_SUB_GROUND
    `!t s r. lh_ground r (lh_sub s t) = lh_sub (lh_ground r o s) (lh_ground r t)`;
  lh_check "LH_SUB_PLUG" LH_SUB_PLUG
    `!t s x. lh_sub s (lh_plug x t) = lh_plug (lh_sub s x) (lh_sub (lh_lift s) t)`;
  lh_check "LH_SUB_USES" LH_SUB_USES
    `!t s i. lh_uses i (lh_sub s t) <=> ?j. lh_uses j t /\ lh_uses i (s j)`;
  lh_check "LH_SUB_PARAMS" LH_SUB_PARAMS
    `!t s i. i IN lh_params (lh_sub s t) <=>
              i IN lh_params t \/ ?j. lh_uses j t /\ i IN lh_params (s j)`;
  lh_check "LH_SUB_AGREE" LH_SUB_AGREE
    `!t s q. (!i. lh_uses i t ==> s i = q i) ==> lh_sub s t = lh_sub q t`;
  lh_check "LH_SUB_SCOPE" LH_SUB_SCOPE
    `!t n m s. lh_scope n t /\ lh_sub_ok n m s ==> lh_scope m (lh_sub s t)`;
  lh_check "LH_PLUG_UNUSED" LH_PLUG_UNUSED
    `!b x. ~lh_uses 0 b ==> lh_plug x b = lh_rename PRE b`;
  lh_check "LH_SKIP_SCOPE" LH_SKIP_SCOPE
    `!n b. lh_scope (SUC n) b /\ ~lh_uses 0 b
           ==> lh_scope n (lh_rename PRE b) /\ lh_rename SUC (lh_rename PRE b) = b`;
  lh_check "LH_LOCAL_PREV" LH_LOCAL_PREV
    `!es e i a. lh_local (APPEND es [e]) (SUC i) a <=>
                 ?b. lh_local es i b /\ a = lh_emap (lh_weaken 1) b`;
  lh_check "LH_ENTRY_AT" LH_ENTRY_AT
    `!es n i. lh_tscope n es /\ i < LENGTH es ==> lh_entry_scope (i+n) (EL i es)`;
  lh_check "LH_TSUB_COMPOSE" LH_TSUB_COMPOSE
    `!es s q. lh_tsub q (lh_tsub s es) = lh_tsub (lh_sub q o s) es`;
  lh_check "LH_TSUB_APPEND" LH_TSUB_APPEND
    `!es fs s. lh_tsub s (APPEND es fs) =
               APPEND (lh_tsub s es) (lh_tsub (ITER (LENGTH es) lh_lift s) fs)`;
  lh_check "LH_TSUB_SCOPE" LH_TSUB_SCOPE
    `!es n m s. lh_tscope n es /\ lh_sub_ok n m s ==> lh_tscope m (lh_tsub s es)`;
  lh_check "LH_CLOSE_SUB" LH_CLOSE_SUB
    `!es b s. lh_sub s (lh_close es b) =
              lh_close (lh_tsub s es) (lh_sub (ITER (LENGTH es) lh_lift s) b)`;
  lh_check "LH_TSUB_AT" LH_TSUB_AT
    `!es i s. i < LENGTH es ==>
       EL i (lh_tsub s es) = lh_emap (lh_sub (ITER i lh_lift s)) (EL i es)`;
  lh_check "LH_TGROUND_INST" LH_TGROUND_INST
    `!es s r. lh_tground r (lh_tinst s es) = lh_tground (lh_leval r o s) es`;
  lh_check "LH_TGROUND_SUB" LH_TGROUND_SUB
    `!es s r. lh_tground r (lh_tsub s es) = lh_tsub (lh_ground r o s) (lh_tground r es)`;
  lh_check "LH_APPS_SUB" LH_APPS_SUB
    `!xs f s. lh_sub s (lh_apps f xs) = lh_apps (lh_sub s f) (MAP (lh_sub s) xs)`;
  lh_check "LH_FEED_AT" LH_FEED_AT
    `!xs s i. i < LENGTH xs ==> lh_feed s xs i = EL i (REVERSE xs)`;
  lh_check "LH_OPEN_SUB" LH_OPEN_SUB
    `!xs t s. lh_sub s (lh_open_many xs t) =
              lh_open_many (MAP (lh_sub s) xs) (lh_sub (ITER (LENGTH xs) lh_lift s) t)`;
  lh_check "LH_TOPEN_SUB" LH_TOPEN_SUB
    `!xs es s. lh_tsub s (lh_topen xs es) =
               lh_topen (MAP (lh_sub s) xs) (lh_tsub (ITER (LENGTH xs) lh_lift s) es)`;
  lh_check "LH_LOCAL_SUB" LH_LOCAL_SUB
    `!es e fs s. lh_local (lh_tsub s (APPEND es (CONS e fs))) (LENGTH fs)
       (lh_emap (lh_sub (ITER (LENGTH (APPEND es (CONS e fs))) lh_lift s))
                (lh_emap (lh_weaken (SUC (LENGTH fs))) e))`;
  lh_check "LH_CLAIM_AGREEMENT" LH_CLAIM_AGREEMENT
    `!us es ts r. ?q. lh_fs q /\
         (!i. i IN lh_dependencies us es ts ==> q i = r i) /\
         MAP (lh_leval q) us = MAP (lh_leval r) us /\
         lh_tground q es = lh_tground r es /\
         MAP (lh_ground q) ts = MAP (lh_ground r) ts`;
  lh_check "LH_CLAIM_CEILING" LH_CLAIM_CEILING
    `!us es ts j:num list->lh_entry list->lh_term list->num->bool.
       (!r. lh_fs r ==> ?b. !n. b <= n ==>
         j (MAP (lh_leval r) us) (lh_tground r es) (MAP (lh_ground r) ts) n) <=>
       (!r. ?b. !n. b <= n ==>
         j (MAP (lh_leval r) us) (lh_tground r es) (MAP (lh_ground r) ts) n)`;
  lh_check "LH_MAX_ORIGINS" LH_MAX_ORIGINS
    `!r path c u v. ~(u = v)
       ==> lh_lequiv (lh_max u v) (lh_max v u) /\
           ~(lh_const_tm c [lh_max u v] = lh_const_tm c [lh_max v u]) /\
           lh_ground r (lh_const_tm c [lh_max u v]) =
           lh_ground r (lh_const_tm c [lh_max v u]) /\
           ~(lh_occurrence r path c [lh_max u v] = lh_occurrence r path c [lh_max v u]) /\
           lh_key r c [lh_max u v] = lh_key r c [lh_max v u]`;
  lh_check "LH_LET_SECOND" LH_LET_SECOND
    `!c. lh_plug (lh_var 2)
            (lh_let (lh_apply (lh_var 2) (lh_var 0))
                    (lh_apply (lh_var 1) (lh_var 0))
                    (lh_proj_tm c 1 (lh_apply (lh_var 1) (lh_var 0)))) =
         lh_let (lh_apply (lh_var 1) (lh_var 2))
                (lh_apply (lh_var 0) (lh_var 2))
                (lh_proj_tm c 1 (lh_apply (lh_var 3) (lh_var 0)))`;
  lh_check "LH_SECOND_FIELD" LH_SECOND_FIELD
    `!c t. lh_topen [lh_proj_tm c 0 t] [lh_assume (lh_apply (lh_var 1) (lh_var 0))] =
            [lh_assume (lh_apply (lh_var 0) (lh_proj_tm c 0 t))]`;;

(* Check projection payload, excluded name capture and the zero branch
   independently of the longer examples. *)
let () =
  ignore(prove
   (`!c d i j t u. lh_proj_tm c i t = lh_proj_tm d j u <=>
                   c = d /\ i = j /\ t = u`,
    REWRITE_TAC[LH_TERM_INJ]));
  ignore(prove
   (`!c. ~(lh_plug (lh_var 0) (lh_lam_tm (lh_sort_tm lh_zero) (lh_proj_tm c 1 (lh_var 1))) =
           lh_lam_tm (lh_sort_tm lh_zero) (lh_proj_tm c 1 (lh_var 0)))`,
    REWRITE_TAC[LH_PLUG; LH_SUB; LH_LIFT_CLAUSES; LH_RENAME; LH_PUSH; LH_TERM_INJ;
                ONE; NOT_SUC]));
  ignore(prove
   (`!r u. lh_leval r (lh_imax_expr u lh_zero) = 0`,
    REWRITE_TAC[LH_LEVAL; LH_IMAX]));;
