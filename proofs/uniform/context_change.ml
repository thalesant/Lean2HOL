(* Only change the specified prefix. A premise outside it stays put. *)
let LH_REBASE = new_definition
 `lh_rebase (qs:lh_entry list) ps g =
    if ?ds. g = APPEND qs ds then APPEND ps (@ds. g = APPEND qs ds) else g`;;

let LH_REBASE_AT = prove
 (`!qs ps ds. lh_rebase qs ps (APPEND qs ds) = APPEND ps ds`,
  REWRITE_TAC[LH_REBASE; APPEND_LCANCEL; MESON[] `(?x:A. a = x) <=> T`;
              prove(`(@x:A. a = x) = a`, MATCH_MP_TAC SELECT_UNIQUE THEN MESON_TAC[])]);;

let LH_RETAG = new_recursive_definition LH_GOAL_RECURSION
 `(!f g. lh_retag f (lh_ctx g) = lh_ctx (f g)) /\
  (!f g x y a. lh_retag f (lh_eq g x y a) = lh_eq (f g) x y a) /\
  (!f g c x h i a. lh_retag f (lh_field g c x h i a) = lh_field (f g) c x h i a) /\
  (!f g x y a. lh_retag f (lh_wh g x y a) = lh_wh (f g) x y a)`;;

let LH_REBASE_MAP = prove
 (`!qs ps l g.
    (?ds. g = APPEND qs ds) ==>
    let j = lh_rebase qs ps g and l' = MAP (lh_retag (lh_rebase qs ps)) l in
    (!x y a. MEM (lh_eq g x y a) l ==> MEM (lh_eq j x y a) l') /\
    (!x y a. MEM (lh_wh g x y a) l ==> MEM (lh_wh j x y a) l') /\
    (!c x h i a. MEM (lh_field g c x h i a) l ==> MEM (lh_field j c x h i a) l') /\
    (!b x y a. MEM (lh_eq (APPEND g [b]) x y a) l ==>
               MEM (lh_eq (APPEND j [b]) x y a) l') /\
    (MEM (lh_ctx g) l ==> MEM (lh_ctx j) l')`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `ds:lh_entry list` SUBST1_TAC) THEN
  REWRITE_TAC[LH_REBASE_AT; GSYM APPEND_ASSOC; MEM_MAP] THEN
  REPEAT STRIP_TAC THEN FIRST_ASSUM(fun t ->
    EXISTS_TAC (lhand(concl t))) THEN
  ASM_REWRITE_TAC[LH_RETAG; LH_REBASE_AT]);;

let LH_REBASE_SPINE = prove
 (`!p q g j.
    (!x y a. p (lh_eq g x y a) ==> q (lh_eq j x y a)) /\
    (!b x y a. p (lh_eq (APPEND g [b]) x y a) ==> q (lh_eq (APPEND j [b]) x y a))
    ==> !xs r cap f a t. lh_spine r cap p g f a xs t ==> lh_spine r cap q j f a xs t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LH_SPINE; LH_HAS; LH_PI_PREM; LH_EXT; LH_FORM; LH_TYPE_EQ] THEN
  lh_wr_mono []);;

let LH_REBASE_ARG_EQ = prove
 (`!p q g j. (!x y a. p (lh_eq g x y a) ==> q (lh_eq j x y a))
    ==> !ds acc xs ys. lh_arg_eq p g acc ds xs ys ==> lh_arg_eq q j acc ds xs ys`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LH_ARG_EQ] THEN lh_wr_mono []);;

let LH_REBASE_RULES = prove
 (`!p q g j.
    (!x y a. p (lh_eq g x y a) ==> q (lh_eq j x y a)) /\
    (!x y a. p (lh_wh g x y a) ==> q (lh_wh j x y a)) /\
    (!c x h i a. p (lh_field g c x h i a) ==> q (lh_field j c x h i a)) /\
    (!b x y a. p (lh_eq (APPEND g [b]) x y a) ==> q (lh_eq (APPEND j [b]) x y a)) /\
    (!i t v. lh_local g i (lh_define t v) ==> lh_local j i (lh_define t v))
    ==> !e m r cap x y t.
        (lh_directed e m r cap p g x y t ==> lh_directed e m r cap q j x y t) /\
        (!f h i. lh_traverse e m r cap p g f x h i t ==>
                 lh_traverse e m r cap q j f x h i t) /\
        (~(?i. x = lh_var i /\ y = x /\ lh_local g i (lh_assume t)) ==>
         lh_equation e m r cap p g x y t ==> lh_equation e m r cap q j x y t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_REBASE_ARG_EQ) THEN
  FIRST_ASSUM(fun t -> FIRST_ASSUM(fun u -> ASSUME_TAC(MATCH_MP LH_REBASE_SPINE (CONJ t u)))) THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_TRAVERSE; LH_EQUATION; LH_DIRECTED; LH_CORE; LH_STRUCT_ETA;
    LH_PRINCIPAL; LH_FRAME; LH_PROJECT; LH_UNFOLD; LH_PROJ_BETA; LH_IOTA;
    LH_MAJOR_MODE; LH_REBUILD; LH_LEGAL; LH_QUOT_BETA; LH_NUMERIC; LH_OPEN_EQ;
    LH_SUC_PAT; LH_LET_PREM; LH_PI_PREM; LH_FORM; LH_TYPE_EQ; LH_HAS;
    LH_PREFIX; LH_EXT; LET_DEF; LET_END_DEF] THEN
  CONJ_TAC THENL [lh_wr_mono []; ALL_TAC] THEN
  CONJ_TAC THENL [lh_wr_mono []; ALL_TAC] THEN DISCH_TAC THEN
  MATCH_MP_TAC MONO_OR THEN CONJ_TAC THENL [ALL_TAC; lh_wr_mono []] THEN
  MATCH_MP_TAC MONO_OR THEN CONJ_TAC THENL [ASM_MESON_TAC[]; lh_wr_mono []]);;

let LH_REBASE_SNOC = prove
 (`!qs ps g b. lh_rebase qs ps (APPEND g [b]) = ps \/
               lh_rebase qs ps (APPEND g [b]) = APPEND (lh_rebase qs ps g) [b]`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `?ds. g = APPEND (qs:lh_entry list) ds` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `ds:lh_entry list` SUBST1_TAC) THEN
    REWRITE_TAC[GSYM APPEND_ASSOC; LH_REBASE_AT]; ALL_TAC] THEN
  ASM_CASES_TAC `?ds. APPEND g [b] = APPEND (qs:lh_entry list) ds` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `ds:lh_entry list`) THEN
    MP_TAC(ISPEC `REVERSE (ds:lh_entry list)` list_CASES) THEN
    DISCH_THEN(DISJ_CASES_THEN2 MP_TAC (X_CHOOSE_THEN `x:lh_entry`
      (X_CHOOSE_THEN `ys:lh_entry list` MP_TAC))) THEN
    DISCH_THEN(MP_TAC o AP_TERM `REVERSE:lh_entry list->lh_entry list`) THEN
    REWRITE_TAC[REVERSE_REVERSE; REVERSE] THEN DISCH_THEN SUBST_ALL_TAC THENL
     [FIRST_ASSUM(fun t -> ONCE_REWRITE_TAC[t]) THEN REWRITE_TAC[LH_REBASE_AT; APPEND_NIL];
      RULE_ASSUM_TAC(REWRITE_RULE[APPEND_ASSOC; LH_SNOC]) THEN ASM_MESON_TAC[]];
    ASM_REWRITE_TAC[LH_REBASE]]);;

let LH_REBASE_IMAGES = prove
 (`!qs ps l.
    let j = lh_rebase qs ps and l' = MAP (lh_retag (lh_rebase qs ps)) l in
    (!g x y a. MEM (lh_eq g x y a) l ==> MEM (lh_eq (j g) x y a) l') /\
    (!g. MEM (lh_ctx g) l ==> MEM (lh_ctx (j g)) l')`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; MEM_MAP] THEN
  REPEAT STRIP_TAC THEN FIRST_ASSUM(fun t -> EXISTS_TAC(lhand(concl t))) THEN
  ASM_REWRITE_TAC[LH_RETAG]);;

let LH_REBASE_CONTEXT = prove
 (`!qs ps e m r cap l z.
    LENGTH qs = LENGTH ps /\ lh_derives e m r cap (lh_ctx ps) /\
    ALL (lh_derives e m r cap) (MAP (lh_retag (lh_rebase qs ps)) l) /\
    lh_context_rule r cap (\u. MEM u l) z
    ==> lh_derives e m r cap (lh_retag (lh_rebase qs ps) z)`,
  REPEAT GEN_TAC THEN
  MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] (SPECL
    [`qs:lh_entry list`; `ps:lh_entry list`; `l:lh_goal list`] LH_REBASE_IMAGES)) THEN
  STRIP_TAC THEN REWRITE_TAC[LH_CONTEXT_RULE; LH_EXT; LH_FORM; LH_TYPE_EQ; LH_HAS] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_RETAG] THENL
   [MATCH_MP_TAC LH_INTRO THEN EXISTS_TAC `MAP (lh_retag (lh_rebase qs ps)) l` THEN
    ASM_REWRITE_TAC[LH_RULE; LH_CONTEXT_RULE] THEN
    SUBGOAL_THEN `lh_rebase qs ps [] = []` (fun t -> REWRITE_TAC[t]) THEN
    ASM_CASES_TAC `qs:lh_entry list = []` THENL
     [SUBGOAL_THEN `ps:lh_entry list = []` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[LENGTH_EQ_NIL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[LH_REBASE; APPEND; SELECT_REFL; EXISTS_REFL; EQ_SYM_EQ];
      REWRITE_TAC[LH_REBASE] THEN ASM_MESON_TAC[APPEND_EQ_NIL]];
    MP_TAC(ISPECL [`qs:lh_entry list`; `ps:lh_entry list`; `g:lh_entry list`;
                   `lh_assume a`] LH_REBASE_SNOC);
    MP_TAC(ISPECL [`qs:lh_entry list`; `ps:lh_entry list`; `g:lh_entry list`;
                   `lh_define a v`] LH_REBASE_SNOC)] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LH_INTRO THEN EXISTS_TAC `MAP (lh_retag (lh_rebase qs ps)) l` THEN
  ASM_REWRITE_TAC[LH_RULE] THEN DISJ1_TAC THEN
  REWRITE_TAC[LH_CONTEXT_RULE; LH_EXT; LH_FORM; LH_TYPE_EQ; LH_HAS] THEN
  ASM_MESON_TAC[]);;

(* A sufficient criterion for syntactic transport. It only concerns
   variable lookup and the validity of the target prefix. *)
let LH_CONTEXT_CHANGE = new_definition
 `lh_context_change e m r cap qs ps <=>
    LENGTH qs = LENGTH ps /\ lh_derives e m r cap (lh_ctx ps) /\
    !ds. let g = APPEND qs ds and j = APPEND ps ds in
      (!i t v. lh_local g i (lh_define t v) ==> lh_local j i (lh_define t v)) /\
      (!i t. lh_local g i (lh_assume t) /\ lh_scoped m j t /\
             lh_derives e m r cap (lh_ctx j)
             ==> lh_has (lh_derives e m r cap) j (lh_var i) t)`;;

let LH_REBASE_STEP = prove
 (`!e m r cap qs ps l z.
    lh_context_change e m r cap qs ps /\
    ALL (lh_derives e m r cap) (MAP (lh_retag (lh_rebase qs ps)) l) /\
    lh_derives e m r cap z /\ lh_rule e m r cap (\u. MEM u l) z
    ==> lh_derives e m r cap (lh_retag (lh_rebase qs ps) z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_CONTEXT_CHANGE; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  GEN_REWRITE_TAC LAND_CONV [LH_RULE] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC MP_TAC) THENL
   [MATCH_MP_TAC LH_REBASE_CONTEXT THEN EXISTS_TAC `l:lh_goal list` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LH_RETAG] THEN
  ASM_CASES_TAC `?ds. g = APPEND (qs:lh_entry list) ds` THEN
  TRY(FIRST_ASSUM(fun th -> if is_neg(concl th) then ASM_REWRITE_TAC[LH_REBASE] THEN
       ASM_MESON_TAC[] else failwith "pos")) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (SPECL [`qs:lh_entry list`; `ps:lh_entry list`;
    `l:lh_goal list`; `g:lh_entry list`] LH_REBASE_MAP)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `ds:lh_entry list` SUBST_ALL_TAC) THEN
  REWRITE_TAC[LH_REBASE_AT; LET_DEF; LET_END_DEF] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `ds:lh_entry list`) THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in ASSUME_TAC(last l) THEN
    FIRST_ASSUM(fun t -> ASSUME_TAC(MATCH_MP (BETA_RULE(SPECL
      [`\u. MEM u (l:lh_goal list)`;
       `\u. MEM u (MAP (lh_retag (lh_rebase qs ps)) l)`;
       `APPEND qs (ds:lh_entry list)`; `APPEND ps (ds:lh_entry list)`]
       LH_REBASE_RULES)) (end_itlist CONJ ((butlast l) @ [t]))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL; LH_SCOPED; LENGTH_APPEND]) THEN
  (SUBGOAL_THEN `MEM (lh_ctx (APPEND ps ds)) (MAP (lh_retag (lh_rebase qs ps)) l)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THENL
   [ALL_TAC;
    ASM_CASES_TAC `?i. x = lh_var i /\ y = x /\ lh_local (APPEND qs ds) i (lh_assume t)` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[GSYM LH_HAS] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN ASM_MESON_TAC[];
      ALL_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC LH_INTRO THEN EXISTS_TAC `MAP (lh_retag (lh_rebase qs ps)) l` THEN
  ASM_REWRITE_TAC[LH_RULE; LH_CONTEXT_RULE; LH_GOAL_DISTINCT; LH_GOAL_INJ;
    LH_SCOPED; LENGTH_APPEND; ALL] THEN
  EXISTS_TAC `APPEND ps (ds:lh_entry list)` THEN
  (FIRST [MAP_EVERY EXISTS_TAC [`f:num`; `x:lh_term`; `h:lh_level`; `i:num`; `a:lh_term`];
          MAP_EVERY EXISTS_TAC [`x:lh_term`; `y:lh_term`; `t:lh_term`]]) THEN
  UNDISCH_THEN `LENGTH(qs:lh_entry list) = LENGTH(ps:lh_entry list)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND] THEN ASM_MESON_TAC[]);;

let LH_CONTEXT_CONVERSION = prove
 (`!e m r cap qs ps. lh_context_change e m r cap qs ps ==>
      !z. lh_derives e m r cap z ==>
          lh_derives e m r cap (lh_retag (lh_rebase qs ps) z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`e:lh_item list`; `m:num`; `r:num->num`; `cap:num`;
    `\z. lh_derives e m r cap (lh_retag (lh_rebase qs ps) z)`] LH_DERIVES_INDUCT) THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN] THEN DISCH_THEN MATCH_MP_TAC THEN
  GEN_TAC THEN REWRITE_TAC[LH_INFER; GSYM ALL_MEM; REWRITE_RULE[IN] IN_INTER] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:lh_goal list` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC LH_REBASE_STEP THEN EXISTS_TAC `l:lh_goal list` THEN
  ASM_REWRITE_TAC[ALL_MAP; o_DEF; GSYM ALL_MEM] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; MATCH_MP_TAC LH_INTRO THEN EXISTS_TAC `l:lh_goal list` THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]]);;
