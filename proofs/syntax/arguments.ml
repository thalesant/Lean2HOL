(* The application spine consumes arguments left to right. The same list
   supplies the outermost binder first in a simultaneous substitution. *)
let LH_APPS = new_recursive_definition list_RECURSION
 `(!f. lh_apps f [] = f) /\
  (!f x xs. lh_apps f (CONS x xs) = lh_apps (lh_apply f x) xs)`;;

let LH_APPS_APPEND = prove
 (`!xs ys f. lh_apps f (APPEND xs ys) = lh_apps (lh_apps f xs) ys`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; LH_APPS]);;

let LH_APPS_SCOPE = prove
 (`!xs f n. lh_scope n (lh_apps f xs) <=> lh_scope n f /\ ALL (lh_scope n) xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_APPS; LH_SCOPE; ALL] THEN MESON_TAC[]);;

let LH_APPS_SUB = prove
 (`!xs f s. lh_sub s (lh_apps f xs) = lh_apps (lh_sub s f) (MAP (lh_sub s) xs)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_APPS; LH_SUB; MAP]);;

let LH_APPS_MAP = prove
 (`!xs f p. lh_map_levels p (lh_apps f xs) =
            lh_apps (lh_map_levels p f) (MAP (lh_map_levels p) xs)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_APPS; LH_MAP_LEVELS; MAP]);;

let LH_FEED = new_recursive_definition list_RECURSION
 `(!s:num->lh_term. lh_feed s [] = s) /\
  (!s:num->lh_term x xs. lh_feed s (CONS x xs) = lh_feed (lh_push x s) xs)`;;

let LH_FEED_APPEND = prove
 (`!xs ys s. lh_feed s (APPEND xs ys) = lh_feed (lh_feed s xs) ys`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_FEED; APPEND]);;

let LH_FEED_TAIL = prove
 (`!xs s i. lh_feed s xs (LENGTH xs+i) = s i`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_FEED; LENGTH; ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
    [`lh_push h (s:num->lh_term)`; `SUC i`]) THEN
  REWRITE_TAC[ADD_CLAUSES; LH_PUSH]);;

let LH_FEED_AT = prove
 (`!xs s i. i < LENGTH xs ==> lh_feed s xs i = EL i (REVERSE xs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT; LH_FEED; REVERSE] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[EL_APPEND; LENGTH_REVERSE] THEN
  COND_CASES_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  SUBGOAL_THEN `i = LENGTH (t:lh_term list)` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t:lh_term list`; `lh_push h (s:num->lh_term)`; `0`] LH_FEED_TAIL) THEN
  REWRITE_TAC[SUB_REFL; EL; HD; ADD_CLAUSES; LH_PUSH]);;

let LH_FEED_OK = prove
 (`!xs s n m. lh_sub_ok n m s /\ ALL (lh_scope m) xs
              ==> lh_sub_ok (LENGTH xs + n) m (lh_feed s xs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_FEED; LENGTH; ALL; ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`lh_push h (s:num->lh_term)`; `SUC n`; `m:num`]) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[LH_SUB_OK] THEN INDUCT_TAC THEN ASM_REWRITE_TAC[LH_PUSH; LT_SUC] THEN
  ASM_MESON_TAC[LH_SUB_OK]);;

let LH_FEED_MAP = prove
 (`!xs s f:lh_term->lh_term. f o lh_feed s xs = lh_feed (f o s) (MAP f xs)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_FEED; MAP] THEN
  REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[LH_NUM_EXT; LH_PUSH; o_THM]);;

let LH_PUSH_LIFT = prove
 (`!x s q. lh_sub (lh_push x s) o lh_lift q = lh_push x (lh_sub s o q)`,
  REWRITE_TAC[LH_NUM_EXT; LH_LIFT_CLAUSES; o_THM; LH_SUB; LH_PUSH;
              LH_SUB_RENAME; LH_PUSH_SUC]);;

let LH_FEED_LIFT = prove
 (`!xs s q. lh_sub (lh_feed s xs) o ITER (LENGTH xs) lh_lift q =
            lh_feed (lh_sub s o q) xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_FEED; LENGTH; ITER_ALT; LH_PUSH_LIFT]);;

let LH_OPEN_MANY = new_definition
 `lh_open_many xs = lh_sub (lh_feed lh_var xs)`;;

let LH_OPEN_SINGLE = prove
 (`!x. lh_open_many [x] = lh_plug x`,
  REWRITE_TAC[LH_OPEN_MANY; LH_FEED; LH_PLUG]);;

let LH_OPEN_SCOPE = prove
 (`!xs n t. ALL (lh_scope n) xs /\ lh_scope (LENGTH xs+n) t
            ==> lh_scope n (lh_open_many xs t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_OPEN_MANY] THEN
  MATCH_MP_TAC LH_SUB_SCOPE THEN EXISTS_TAC `LENGTH (xs:lh_term list)+n` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_FEED_OK THEN ASM_SIMP_TAC[LH_SUB_OK; LH_SCOPE]);;

let LH_OPEN_SUB = prove
 (`!xs t s. lh_sub s (lh_open_many xs t) =
            lh_open_many (MAP (lh_sub s) xs) (lh_sub (ITER (LENGTH xs) lh_lift s) t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_OPEN_MANY; LH_SUB_COMPOSE; LH_FEED_MAP] THEN
  MP_TAC(SPECL [`MAP (lh_sub s) xs`; `lh_var`; `s:num->lh_term`] LH_FEED_LIFT) THEN
  REWRITE_TAC[LENGTH_MAP] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[o_DEF; LH_SUB; LH_SUB_ID]);;

let LH_OPEN_MAP = prove
 (`!xs t p. lh_map_levels p (lh_open_many xs t) =
            lh_open_many (MAP (lh_map_levels p) xs) (lh_map_levels p t)`,
  REWRITE_TAC[LH_OPEN_MANY; LH_SUB_MAP; LH_FEED_MAP] THEN
  REWRITE_TAC[o_DEF; LH_MAP_LEVELS; ETA_AX]);;

(* Substituting an ordered prefix into a remaining dependent telescope. *)
let LH_TOPEN = new_definition
 `lh_topen xs = lh_tsub (lh_feed lh_var xs)`;;

let LH_TOPEN_SCOPE = prove
 (`!xs es n. ALL (lh_scope n) xs /\ lh_tscope (LENGTH xs+n) es
             ==> lh_tscope n (lh_topen xs es)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_TOPEN] THEN
  MATCH_MP_TAC LH_TSUB_SCOPE THEN EXISTS_TAC `LENGTH (xs:lh_term list)+n` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_FEED_OK THEN ASM_SIMP_TAC[LH_SUB_OK; LH_SCOPE]);;

let LH_TOPEN_SUB = prove
 (`!xs es s. lh_tsub s (lh_topen xs es) =
             lh_topen (MAP (lh_sub s) xs) (lh_tsub (ITER (LENGTH xs) lh_lift s) es)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_TOPEN; LH_TSUB_COMPOSE; LH_FEED_MAP] THEN
  MP_TAC(SPECL [`MAP (lh_sub s) xs`; `lh_var`; `s:num->lh_term`] LH_FEED_LIFT) THEN
  REWRITE_TAC[LENGTH_MAP] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[o_DEF; LH_SUB; LH_SUB_ID]);;

let LH_TOPEN_MAP = prove
 (`!xs es p. lh_tmap p (lh_topen xs es) =
             lh_topen (MAP (lh_map_levels p) xs) (lh_tmap p es)`,
  REWRITE_TAC[LH_TOPEN; LH_TMAP_SUB; LH_FEED_MAP] THEN
  REWRITE_TAC[o_DEF; LH_MAP_LEVELS; ETA_AX]);;

let LH_LOCAL_SPLIT = prove
 (`!es e fs. lh_local (APPEND es (CONS e fs)) (LENGTH fs)
                         (lh_emap (lh_weaken (SUC (LENGTH fs))) e)`,
  REWRITE_TAC[LH_LOCAL; LENGTH_APPEND; LENGTH; REVERSE_APPEND; REVERSE; EL_APPEND;
              LENGTH_REVERSE; LENGTH; SUB_REFL; LT_REFL; EL; HD] THEN
  REPEAT GEN_TAC THEN
  SIMP_TAC[ARITH_RULE `n < n + SUC 0`] THEN ARITH_TAC);;

let LH_ENTRY_LIFT_WEAKEN = prove
 (`!e d s. lh_emap (lh_sub (ITER d lh_lift s)) (lh_emap (lh_weaken d) e) =
           lh_emap (lh_weaken d) (lh_emap (lh_sub s) e)`,
  MATCH_MP_TAC LH_ENTRY_INDUCT THEN REWRITE_TAC[LH_EMAP; LH_LIFT_WEAKEN]);;

let LH_LOCAL_SUB = prove
 (`!es e fs s. lh_local (lh_tsub s (APPEND es (CONS e fs))) (LENGTH fs)
     (lh_emap (lh_sub (ITER (LENGTH (APPEND es (CONS e fs))) lh_lift s))
              (lh_emap (lh_weaken (SUC (LENGTH fs))) e))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_TSUB_APPEND; LH_TSUB; LENGTH_APPEND; LENGTH] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[GSYM ITER_ADD; LH_ENTRY_LIFT_WEAKEN] THEN
  MP_TAC(SPECL [`lh_tsub s es`; `lh_emap (lh_sub (ITER (LENGTH (es:lh_entry list)) lh_lift s)) e`;
                `lh_tsub (lh_lift (ITER (LENGTH (es:lh_entry list)) lh_lift s)) fs`]
               LH_LOCAL_SPLIT) THEN
  REWRITE_TAC[LH_TSUB_LENGTH]);;
