(* Before or after the fixed boundary the new argument survives.
   At equality a hit can replace the entire current application. *)
let LH_AFTER_MORE = prove
 (`!n xs ys:A list. n <= LENGTH xs ==>
    lh_after n (APPEND xs ys) = APPEND (lh_after n xs) ys`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`APPEND (xs:A list) ys`;`n:num`] LH_PREFIX_SPLIT) THEN
  ASM_SIMP_TAC[LENGTH_APPEND; ARITH_RULE `a <= b ==> a <= b + c`; LH_TAKE_MORE] THEN
  DISCH_TAC THEN
  GEN_REWRITE_TAC I [GSYM (ISPEC `lh_first_n n (xs:A list)` APPEND_LCANCEL)] THEN
  ASM_SIMP_TAC[APPEND_ASSOC; LH_PREFIX_SPLIT]);;

let LH_VISIT_PUSH = prove
 (`!e s p q n f us xs ys x y.
    LENGTH ys = LENGTH xs
    ==> SND (lh_visit e s p q n f us (APPEND xs [x]) (APPEND ys [y])) =
          lh_apply (SND (lh_visit e s p q n f us xs ys)) y \/
        ?gs qs.
          MEM (lh_found (lh_nested gs us qs) f n (APPEND xs [x]))
             (FST (lh_visit e s p q n f us (APPEND xs [x]) (APPEND ys [y]))) /\
          SND (lh_visit e s p q n f us (APPEND xs [x]) (APPEND ys [y])) =
            lh_call (q (lh_nested gs us qs) f) (FST p) (lh_vars (SND p) n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LH_VISIT; LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `gs = @gs. lh_older e f gs` THEN ABBREV_TAC `l = LENGTH (lh_pars (HD gs))` THEN
  ASM_CASES_TAC `l <= LENGTH (xs:lh_term list)` THENL
   [DISJ1_TAC THEN SUBGOAL_THEN `l <= LENGTH (ys:lh_term list)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LH_TAKE_MORE; LH_AFTER_MORE; LENGTH_APPEND;
      ARITH_RULE `a <= b ==> a <= b + c`] THEN
    COND_CASES_TAC THEN REWRITE_TAC[SND; LH_CALL; APPEND_ASSOC; LH_APPS_APPEND; LH_APPS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[SND] THEN COND_CASES_TAC THENL
   [DISJ2_TAC THEN FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN `l = LENGTH (APPEND (xs:lh_term list) [x]) /\
                  l = LENGTH (APPEND (ys:lh_term list) [y])` STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_APPEND; LENGTH]) THEN
      REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `lh_first_n l (APPEND (xs:lh_term list) [x]) = APPEND xs [x] /\
                  lh_after l (APPEND (ys:lh_term list) [y]) = []` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_TAKE_PREFIX; LH_AFTER_APPEND; APPEND_NIL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[FST; MEM; SND; APPEND_NIL] THEN MESON_TAC[];
    REWRITE_TAC[LH_CALL; LH_APPS_APPEND; LH_APPS; SND]]);;

let LH_WALK_PUSH = prove
 (`!t e s p q n xs ys x y.
    LENGTH ys = LENGTH xs
    ==> SND (lh_walk e s p q n (APPEND xs [x]) (APPEND ys [y]) t) =
          lh_apply (SND (lh_walk e s p q n xs ys t)) y \/
        ?gs us qs f zs.
          lh_apps t (APPEND xs [x]) = lh_call f us zs /\
          MEM (lh_found (lh_nested gs us qs) f n zs)
             (FST (lh_walk e s p q n (APPEND xs [x]) (APPEND ys [y]) t)) /\
          SND (lh_walk e s p q n (APPEND xs [x]) (APPEND ys [y]) t) =
            lh_call (q (lh_nested gs us qs) f) (FST p) (lh_vars (SND p) n)`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  REWRITE_TAC[LH_WALK; LH_PAIR_WALK; LET_DEF; LET_END_DEF; FST; SND; LH_APPS_APPEND;
    LH_APPS; MEM_APPEND] THEN CONJ_TAC THEN REPEAT GEN_TAC THENL
   [DISCH_TAC THEN MP_TAC(SPECL [`e:lh_item list`;`s:num list`;`p:lh_level list#num`;
      `q:lh_instance->num->num`;`n:num`;`a0:num`;`a1:lh_level list`;
      `xs:lh_term list`;`ys:lh_term list`;`x:lh_term`;`y:lh_term`] LH_VISIT_PUSH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN ACCEPT_TAC th)
      STRIP_ASSUME_TAC) THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`gs:lh_family list`;`a1:lh_level list`;`qs:lh_term list`;
      `a0:num`;`APPEND (xs:lh_term list) [x]`] THEN ASM_REWRITE_TAC[LH_CALL; LH_APPS_APPEND; LH_APPS];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`e:lh_item list`;`s:num list`;`p:lh_level list#num`;
      `q:lh_instance->num->num`;`n:num`;`CONS (a1:lh_term) xs`;
      `CONS (SND (lh_walk e s p q n [] [] a1)) ys`;`x:lh_term`;`y:lh_term`]) THEN
    ASM_REWRITE_TAC[LENGTH; LH_APPS; APPEND] THEN MESON_TAC[]]);;

let LH_WALK_APPLY_CASES = prove
 (`!e s p q n a x.
    let scan = \t. lh_walk e s p q n [] [] t in
    let t = lh_apply a x in
    (!h. MEM h (FST (scan a)) \/ MEM h (FST (scan x)) ==> MEM h (FST (scan t))) /\
    (SND (scan t) = lh_apply (SND (scan a)) (SND (scan x)) \/
     ?gs us qs f zs. t = lh_call f us zs /\
       MEM (lh_found (lh_nested gs us qs) f n zs) (FST (scan t)) /\
       SND (scan t) = lh_call (q (lh_nested gs us qs) f) (FST p) (lh_vars (SND p) n))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_THEN DISJ_CASES_TAC THENL
     [MP_TAC(SPECL [`[x:lh_term]`;`e:lh_item list`;`s:num list`;`p:lh_level list#num`;
       `q:lh_instance->num->num`;`n:num`;`a:lh_term`;`h:lh_hit`] LH_WALK_PREFIX_HITS) THEN
      ASM_REWRITE_TAC[LH_APPS];
      ASM_REWRITE_TAC[LH_WALK; LET_DEF; LET_END_DEF; FST; MEM_APPEND]];
    MP_TAC(SPECL [`a:lh_term`;`e:lh_item list`;`s:num list`;`p:lh_level list#num`;
      `q:lh_instance->num->num`;`n:num`;`[]:lh_term list`;`[]:lh_term list`;
      `x:lh_term`;`SND (lh_walk e s p q n [] [] x)`] LH_WALK_PUSH) THEN
    REWRITE_TAC[LH_WALK; LET_DEF; LET_END_DEF; APPEND; LH_APPS; FST; SND; MEM_APPEND] THEN
    MESON_TAC[]]);;

let LH_EXACT_HIT = new_definition
 `lh_exact_hit s p q n t gs us qs f <=>
    let h = lh_found (lh_nested gs us qs) f n (MAP (lh_weaken n) qs) in
    t = lh_weaken n (lh_call f us qs) /\ MEM h (FST (s t)) /\
    SND (s t) = lh_call (q (lh_nested gs us qs) f) (FST p) (lh_vars (SND p) n)`;;

let LH_SCAN_APPLY = prove
 (`!e s p q n a x fs ps keys hits.
    let scan = \t. lh_walk e s p q n [] [] t in
    let t = lh_apply a x in
    lh_discovery e s p q fs ps keys hits /\ (!h. MEM h (FST (scan t)) ==> MEM h hits)
    ==> SND (scan t) = lh_apply (SND (scan a)) (SND (scan x)) \/
        ?gs us qs f. lh_exact_hit scan p q n t gs us qs f`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(CONJUNCT2 (SPEC_ALL (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_WALK_APPLY_CASES))) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN ACCEPT_TAC th) STRIP_ASSUME_TAC) THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`gs:lh_family list`;`us:lh_level list`;`qs:lh_term list`;`f:num`] THEN
  SUBGOAL_THEN `lh_good_hit ps (lh_found (lh_nested gs us qs) f n zs)` MP_TAC THENL
   [ASM_MESON_TAC[LH_DISCOVERED]; ALL_TAC] THEN
  REWRITE_TAC[LH_GOOD_HIT; injectivity "lh_hit"; injectivity "lh_instance"] THEN
  STRIP_TAC THEN REWRITE_TAC[LH_EXACT_HIT; LET_DEF; LET_END_DEF; LH_WEAKEN_CALL] THEN
  SUBGOAL_THEN `MAP (lh_weaken n) qs = zs` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let LH_NO_SUPPLIED_HIT = prove
 (`!names s B n t scan p q gs us qs f.
    ~lh_from_args names s B /\ lh_absent names t /\
    lh_exact_hit scan p q n (lh_sub (ITER n lh_lift s) t) gs us qs f
    ==> ~(lh_call f us qs = B)`,
  REWRITE_TAC[LH_EXACT_HIT; LET_DEF; LET_END_DEF; LH_FROM_ARGS] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  ONCE_REWRITE_TAC[TAUT `(~p ==> ~q) <=> (q ==> p)`] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`n:num`;`t:lh_term`] THEN
  ASM_REWRITE_TAC[LH_UNDER_WEAKEN; LH_UNDER_ROOT]);;
