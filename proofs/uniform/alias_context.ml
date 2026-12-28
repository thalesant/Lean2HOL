let LH_REBASE_LOCAL = prove
 (`!g ds a b i z. lh_local (APPEND (lh_ext g a) ds) i z ==>
     lh_local (APPEND (lh_ext g b) ds) i z \/
     i = LENGTH ds /\ z = lh_assume (lh_weaken (SUC i) a) /\
     lh_local (APPEND (lh_ext g b) ds) i (lh_assume (lh_weaken (SUC i) b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_LOCAL; LH_EXT; LENGTH_APPEND; LENGTH;
    REVERSE_APPEND; REVERSE; APPEND; EL_APPEND] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL [MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LENGTH_REVERSE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_REVERSE]) THEN
  ASM_CASES_TAC `i = LENGTH (ds:lh_entry list)` THENL
   [ASM_REWRITE_TAC[SUB_REFL; EL; HD; LH_EMAP] THEN MESON_TAC[];
    SUBGOAL_THEN `?j. i - LENGTH (ds:lh_entry list) = SUC j`
      (X_CHOOSE_THEN `j:num` SUBST1_TAC) THENL
     [EXISTS_TAC `i - LENGTH (ds:lh_entry list) - 1` THEN ASM_ARITH_TAC; REWRITE_TAC[EL; TL] THEN MESON_TAC[]]]);;

let LH_REBASE_VAR = prove
 (`!e m r cap j i t.
    lh_local j i (lh_assume t) /\ lh_scoped m j t /\ lh_derives e m r cap (lh_ctx j)
    ==> lh_has (lh_derives e m r cap) j (lh_var i) t`,
  REWRITE_TAC[LH_HAS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC `[lh_ctx j]` THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_LOCAL]) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ALL; MEM; LH_SCOPED; LH_SCOPE; LH_USCOPE; LH_PARAMS;
                   LH_COLLECT_CLAUSES; NOT_IN_EMPTY; LH_EQUATION] THEN
  DISJ1_TAC THEN REWRITE_TAC[LH_CORE] THEN DISJ1_TAC THEN EXISTS_TAC `i:num` THEN
  ASM_REWRITE_TAC[]);;

let LH_REBASE_BINDER = prove
 (`!e m r cap g a b.
    lh_derives e m r cap (lh_ctx (lh_ext g b)) /\
    (!ds. lh_derives e m r cap (lh_ctx (APPEND (lh_ext g b) ds)) ==>
            lh_type_eq r cap (lh_derives e m r cap) (APPEND (lh_ext g b) ds)
                  (lh_weaken (SUC (LENGTH ds)) b) (lh_weaken (SUC (LENGTH ds)) a))
    ==> lh_context_change e m r cap (lh_ext g a) (lh_ext g b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_CONTEXT_CHANGE; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LH_EXT; LENGTH_APPEND; LENGTH]; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  GEN_TAC THEN CONJ_TAC THENL
   [MESON_TAC[LH_REBASE_LOCAL; LH_ENTRY_DISTINCT]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (SPECL [`g:lh_entry list`; `ds:lh_entry list`;
    `a:lh_term`; `b:lh_term`; `i:num`; `lh_assume t`] LH_REBASE_LOCAL)) THEN
  REWRITE_TAC[LH_ENTRY_INJ] THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC LH_REBASE_VAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_THEN `i = LENGTH (ds:lh_entry list)` SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ds:lh_entry list`) THEN
  ASM_REWRITE_TAC[LH_TYPE_EQ] THEN DISCH_THEN(X_CHOOSE_THEN `u:lh_level` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_EQ_SUPPORT) THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REWRITE_TAC[LH_HAS] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_CHANGE_TYPE THEN
  MAP_EVERY EXISTS_TAC [`lh_weaken (SUC (LENGTH (ds:lh_entry list))) b`; `u:lh_level`] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM LH_HAS] THEN MATCH_MP_TAC LH_REBASE_VAR THEN ASM_REWRITE_TAC[]);;

let LH_REBASE_CLOSED = prove
 (`!a d. lh_scope 0 a ==> lh_weaken d a = a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_SCOPE_USES; LH_WEAKEN] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM LH_RENAME_ID] THEN
  MATCH_MP_TAC LH_RENAME_AGREE THEN ASM_MESON_TAC[CONJUNCT1 LT]);;

let LH_REBASE_FORM = prove
 (`!e m r cap g a b.
    lh_type_eq r cap (lh_derives e m r cap) g a b
    ==> lh_derives e m r cap (lh_ctx (lh_ext g a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_TYPE_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:lh_level` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_EQ_SUPPORT) THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_derives e m r cap (lh_eq g a a (lh_sort_tm u))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_EQ_SYM; LH_EQ_TRANS]; ALL_TAC] THEN
  MATCH_MP_TAC LH_INTRO THEN EXISTS_TAC `[lh_ctx g;lh_eq g a a (lh_sort_tm u)]` THEN
  ASM_REWRITE_TAC[ALL; LH_RULE] THEN DISJ1_TAC THEN REWRITE_TAC[LH_CONTEXT_RULE] THEN
  DISJ2_TAC THEN DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`g:lh_entry list`; `a:lh_term`] THEN
  REWRITE_TAC[MEM; LH_FORM; LH_TYPE_EQ] THEN EXISTS_TAC `u:lh_level` THEN
  ASM_REWRITE_TAC[]);;

let LH_DELTA_ANY_CONTEXT = prove
 (`!e m r cap c us u n d a.
    lh_decl e m r cap c us (lh_sort_tm u) /\ MEM (lh_delta c n d) e /\
    a = lh_inst (lh_actuals us) d /\ lh_leval r u <= cap /\
    lh_scoped m [] (lh_const_tm c us) /\ lh_scoped m [] a /\
    lh_scoped m [] (lh_sort_tm u)
    ==> !g. lh_derives e m r cap (lh_ctx g) ==>
      lh_type_eq r cap (lh_derives e m r cap) g (lh_const_tm c us) a /\
      lh_type_eq r cap (lh_derives e m r cap) g a (lh_const_tm c us)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_derives e m r cap (lh_eq g (lh_const_tm c us) a (lh_sort_tm u))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC LH_EQ_INTRO THEN EXISTS_TAC `[lh_ctx g]` THEN
    ASM_REWRITE_TAC[ALL; MEM; LH_EQUATION] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_SCOPED; LENGTH]) THEN
    REWRITE_TAC[LH_SCOPED] THEN REPEAT CONJ_TAC THEN
    TRY(ASM_MESON_TAC[LH_SCOPE_MONO; LE_0]) THEN
    REPLICATE_TAC 3 DISJ2_TAC THEN DISJ1_TAC THEN REWRITE_TAC[LH_PRINCIPAL] THEN
    DISJ1_TAC THEN REWRITE_TAC[LH_UNFOLD] THEN REPLICATE_TAC 3 DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`c:num`; `n:num`; `us:lh_level list`; `d:lh_term`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[LH_TYPE_EQ] THEN CONJ_TAC THEN EXISTS_TAC `u:lh_level` THEN
    ASM_MESON_TAC[LH_EQ_SYM]]);;

let LH_CLOSED_BINDER = prove
 (`!e m r cap g a b.
    lh_derives e m r cap (lh_ctx g) /\ lh_scope 0 a /\ lh_scope 0 b /\
    (!j. lh_derives e m r cap (lh_ctx j) ==>
         lh_type_eq r cap (lh_derives e m r cap) j b a)
    ==> !z. lh_derives e m r cap z ==>
         lh_derives e m r cap (lh_retag (lh_rebase (lh_ext g a) (lh_ext g b)) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_CONTEXT_CONVERSION THEN
  MATCH_MP_TAC LH_REBASE_BINDER THEN ASM_SIMP_TAC[LH_REBASE_CLOSED] THEN
  MATCH_MP_TAC LH_REBASE_FORM THEN EXISTS_TAC `a:lh_term` THEN ASM_SIMP_TAC[]);;

let LH_TRANSPARENT_CONTEXT = prove
 (`!e m r cap c us u n d a g.
    lh_decl e m r cap c us (lh_sort_tm u) /\ MEM (lh_delta c n d) e /\
    a = lh_inst (lh_actuals us) d /\ lh_leval r u <= cap /\
    lh_scoped m [] (lh_const_tm c us) /\ lh_scoped m [] a /\
    lh_scoped m [] (lh_sort_tm u) /\ lh_derives e m r cap (lh_ctx g)
    ==> !ds. let q = APPEND (lh_ext g (lh_const_tm c us)) ds
             and p = APPEND (lh_ext g a) ds
             and check = lh_derives e m r cap in
       (check (lh_ctx q) <=> check (lh_ctx p)) /\
       (!x y t. check (lh_eq q x y t) <=> check (lh_eq p x y t)) /\
       (!x y t. check (lh_wh q x y t) <=> check (lh_wh p x y t)) /\
       (!f x h i t. check (lh_field q f x h i t) <=> check (lh_field p f x h i t))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun t ->
    let ths = CONJUNCTS t in
    let both = MATCH_MP LH_DELTA_ANY_CONTEXT (end_itlist CONJ (butlast ths)) in
    let scope i = CONJUNCT1(REWRITE_RULE[LH_SCOPED; LENGTH] (el i ths)) in
    let move i j pr = MATCH_MP LH_CLOSED_BINDER (end_itlist CONJ
      [last ths; scope i; scope j; GEN `j:lh_entry list` (DISCH
        `lh_derives e m r cap (lh_ctx j)` (pr(UNDISCH(SPEC `j:lh_entry list` both))))]) in
    ASSUME_TAC(move 4 5 CONJUNCT2) THEN ASSUME_TAC(move 5 4 CONJUNCT1)) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_THEN(fun th ->
    FIRST_ASSUM(fun t -> ACCEPT_TAC(REWRITE_RULE[LH_RETAG; LH_REBASE_AT] (MATCH_MP t th)))));;
