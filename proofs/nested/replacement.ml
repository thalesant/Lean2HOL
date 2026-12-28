(* Written prefixes are replaced, not normalized. The inverse consumes
   an entire application spine before deciding how to restore its head. *)
let LH_PREFIX_SPLIT = prove
 (`!xs:A list n. n <= LENGTH xs ==> APPEND (lh_first_n n xs) (lh_after n xs) = xs`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_FIRST_N; LH_AFTER] THEN
  GEN_REWRITE_TAC I [LIST_EQ] THEN REWRITE_TAC[LENGTH_APPEND; LENGTH_LIST_OF_SEQ] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[EL_APPEND; LENGTH_LIST_OF_SEQ] THEN
  COND_CASES_TAC THENL [ASM_SIMP_TAC[EL_LIST_OF_SEQ]; ALL_TAC] THEN
  SUBGOAL_THEN `n' - n < LENGTH (xs:A list) - n /\ n + (n' - n) = n'`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[EL_LIST_OF_SEQ]]);;

let LH_AFTER_APPEND = prove
 (`!xs ys:A list. lh_after (LENGTH xs) (APPEND xs ys) = ys`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_AFTER; LENGTH_APPEND; ADD_SUB2] THEN
  GEN_REWRITE_TAC I [LIST_EQ] THEN REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN
  SIMP_TAC[EL_LIST_OF_SEQ; EL_APPEND; ADD_SUB2; ARITH_RULE `~(x+y < x)`]);;

let LH_AFTER_MAP = prove
 (`!xs:A list f:A->B n. MAP f (lh_after n xs) = lh_after n (MAP f xs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_AFTER; LENGTH_MAP] THEN GEN_REWRITE_TAC I [LIST_EQ] THEN
  REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `n + n' < LENGTH (xs:A list)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EL_MAP; EL_LIST_OF_SEQ; LENGTH_LIST_OF_SEQ]);;

let LH_SPECIAL_COMPOSE = prove
 (`(!t s q u v.
      lh_sub v (lh_inst q (lh_sub u (lh_inst s t))) =
      lh_sub (lh_sub v o (lh_inst q o u)) (lh_inst (lh_lsub q o s) t)) /\
   (!es s q u v.
      lh_tsub v (lh_tinst q (lh_tsub u (lh_tinst s es))) =
      lh_tsub (lh_sub v o (lh_inst q o u)) (lh_tinst (lh_lsub q o s) es))`,
  CONJ_TAC THENL
   [REWRITE_TAC[LH_INST; LH_SUB_MAP; LH_SUB_COMPOSE; LH_MAP_LEVELS_COMPOSE;
                o_DEF; LH_LSUB_COMPOSE; ETA_AX];
    REWRITE_TAC[LH_TINST_SUB; LH_TSUB_COMPOSE; LH_TINST_COMPOSE]]);;

let LH_FIRSTS_MEM = prove
 (`!ks:A list x. MEM x (lh_firsts ks) <=> MEM x ks`,
  REWRITE_TAC[LH_FIRSTS] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; MEM; MEM_FILTER] THEN MESON_TAC[]);;

let LH_DISCOVERED = prove
 (`!e s p q fs ps keys hits t.
    lh_discovery e s p q fs ps keys hits /\ MEM t hits ==>
    lh_good_hit ps t /\ MEM (lh_hit_key t) keys`,
  REWRITE_TAC[LH_DISCOVERY; LET_DEF; LET_END_DEF; GSYM ALL_MEM] THEN
  MESON_TAC[LH_FIRSTS_MEM; MEM_MAP]);;

let LH_KEY_EARLIER = prove
 (`!keys:A list i x. i <= LENGTH keys /\ MEM x (lh_first_n i keys) ==>
      ?j. j < i /\ x = EL j keys`,
  REWRITE_TAC[LH_FIRST_N; MEM_EXISTS_EL; LENGTH_LIST_OF_SEQ] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[EL_LIST_OF_SEQ]);;

(* No recursive call on a specialization already stored. *)
let LH_DISCOVERY_INDUCT = prove
 (`!e s p q fs ps keys hits P.
    lh_discovery e s p q fs ps keys hits /\
    (!ks key. ALL P ks /\
      MEM key (MAP lh_hit_key (lh_scan e s p q (APPEND fs (lh_concat_map (lh_bundle ps) ks))))
      ==> P key)
    ==> ALL P keys`,
  REWRITE_TAC[LH_DISCOVERY; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN POP_ASSUM_LIST (fun ths -> MAP_EVERY ASSUME_TAC
    (filter (is_forall o concl) ths)) THEN REWRITE_TAC[GSYM ALL_EL] THEN MATCH_MP_TAC num_WF THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `lh_first_n n (keys:lh_instance list)` THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_EL; LH_FIRST_N; LENGTH_LIST_OF_SEQ] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM(fun th -> MATCH_ACCEPT_TAC(MP (SPEC `n:num` th)
      (ASSUME `n < LENGTH (keys:lh_instance list)`)))]);;

let LH_UNWRITE = new_recursive_definition LH_TERM_RECURSION
 `(!r:num->num->lh_level list->lh_term list->lh_term d ys i.
      lh_unwrite r d ys (lh_var i) = lh_apps (lh_var i) ys) /\
  (!r d ys u. lh_unwrite r d ys (lh_sort_tm u) = lh_apps (lh_sort_tm u) ys) /\
  (!r d ys f us. lh_unwrite r d ys (lh_const_tm f us) = r d f us ys) /\
  (!r d ys f x. lh_unwrite r d ys (lh_apply f x) =
     lh_unwrite r d (CONS (lh_unwrite r d [] x) ys) f) /\
  (!r d ys a b. lh_unwrite r d ys (lh_lam_tm a b) =
     lh_apps (lh_lam_tm (lh_unwrite r d [] a) (lh_unwrite r (SUC d) [] b)) ys) /\
  (!r d ys a b. lh_unwrite r d ys (lh_pi_tm a b) =
     lh_apps (lh_pi_tm (lh_unwrite r d [] a) (lh_unwrite r (SUC d) [] b)) ys) /\
  (!r d ys a v b. lh_unwrite r d ys (lh_let a v b) =
     lh_apps (lh_let (lh_unwrite r d [] a) (lh_unwrite r d [] v)
               (lh_unwrite r (SUC d) [] b)) ys) /\
  (!r d ys f i x. lh_unwrite r d ys (lh_proj_tm f i x) =
     lh_apps (lh_proj_tm f i (lh_unwrite r d [] x)) ys) /\
  (!r d ys n. lh_unwrite r d ys (lh_numeral n) = lh_apps (lh_numeral n) ys) /\
  (!r d ys bs. lh_unwrite r d ys (lh_string bs) = lh_apps (lh_string bs) ys)`;;

let LH_UNWRITE_APPS = prove
 (`!xs r d ys f. lh_unwrite r d ys (lh_apps f xs) =
    lh_unwrite r d (APPEND (MAP (lh_unwrite r d []) xs) ys) f`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_APPS; LH_UNWRITE; MAP; APPEND]);;

let LH_UNWRITE_VARS = prove
 (`!r d n. MAP (lh_unwrite r d []) (lh_vars n d) = lh_vars n d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_VARS; GSYM MAP_REVERSE] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MAP_EQ_DEGEN THEN REWRITE_TAC[GSYM ALL_EL; LENGTH_LIST_OF_SEQ] THEN
  SIMP_TAC[EL_LIST_OF_SEQ; LH_UNWRITE; LH_APPS]);;

let LH_HIT_UNDO = new_definition
 `lh_hit_undo (q:lh_instance->num->num) (r:num->num->lh_level list->lh_term list->lh_term) (p:lh_level list#num) t <=>
    !fs us qs f d xs. t = lh_found (lh_nested fs us qs) f d xs ==>
      !tail. r d (q (lh_nested fs us qs) f) (FST p) (APPEND (lh_vars (SND p) d) tail) =
             lh_call f us (APPEND xs tail)`;;

let LH_BACK = new_definition
 `lh_back names (old:num->num#(lh_level list)#(lh_term list)) n d f us xs =
    if MEM f names then
      lh_call (FST (old f)) (FST (SND (old f)))
        (APPEND (MAP (lh_weaken d) (SND (SND (old f)))) (lh_after n xs))
    else lh_call f us xs`;;

let LH_UNDO_FOUND = prove
 (`!q r p fs us qs f d xs.
    lh_hit_undo q r p (lh_found (lh_nested fs us qs) f d xs) <=>
    (!tail. r d (q (lh_nested fs us qs) f) (FST p) (APPEND (lh_vars (SND p) d) tail) =
            lh_call f us (APPEND xs tail))`,
  REWRITE_TAC[LH_HIT_UNDO; injectivity "lh_hit"; injectivity "lh_instance"] THEN
  MESON_TAC[]);;

let LH_REGISTERED_HIT = prove
 (`!q names old p ps t.
    SND p = LENGTH (ps:lh_entry list) /\ lh_good_hit ps t /\
    (!fs us qs f d xs. t = lh_found (lh_nested fs us qs) f d xs ==>
       MEM (q (lh_nested fs us qs) f) names /\
       old (q (lh_nested fs us qs) f) = (f,us,qs))
    ==> lh_hit_undo q (lh_back names old (SND p)) p t`,
  REWRITE_TAC[LH_GOOD_HIT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (q (lh_nested fs us qs) f) (names:num list) /\
               old (q (lh_nested fs us qs) f) = (f:num,us,qs)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_UNDO_FOUND] THEN GEN_TAC THEN
  REWRITE_TAC[LH_BACK] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`lh_vars (LENGTH (ps:lh_entry list)) d`;`tail:lh_term list`] LH_AFTER_APPEND) THEN
  REWRITE_TAC[LH_VARS; LENGTH_REVERSE; LENGTH_LIST_OF_SEQ] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

let LH_VISIT_INVERSE = prove
 (`!e s p q d f us xs ys r.
    ALL (lh_hit_undo q r p) (FST (lh_visit e s p q d f us xs ys)) /\
    (!zs. r d f us zs = lh_call f us zs) /\
    MAP (lh_unwrite r d []) ys = xs ==>
    lh_unwrite r d [] (SND (lh_visit e s p q d f us xs ys)) = lh_call f us xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_VISIT; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[ALL; LH_CALL; LH_UNWRITE_APPS; LH_UNWRITE;
    APPEND_NIL; MAP_APPEND; LH_AFTER_MAP; LH_UNWRITE_VARS] THEN
  REWRITE_TAC[GSYM LH_CALL] THEN STRIP_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_UNDO_FOUND]) THEN
    FIRST_X_ASSUM STRIP_ASSUME_TAC THEN ASM_SIMP_TAC[LH_PREFIX_SPLIT];
    ASM_REWRITE_TAC[]]);;

let LH_UNWALK = prove
 (`!t e s p q names old d xs ys.
    let r = lh_back names old (SND p) in
    lh_absent names t /\
    ALL (lh_hit_undo q r p) (FST (lh_walk e s p q d xs ys t)) /\
    MAP (lh_unwrite r d []) ys = xs
    ==> lh_unwrite r d [] (SND (lh_walk e s p q d xs ys t)) = lh_apps t xs`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_WALK; LH_ABSENT; LH_PAIR_WALK;
    ALL_APPEND; ALL; LH_UNWRITE_APPS; LH_UNWRITE; APPEND_NIL] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[GSYM LH_CALL] THEN MATCH_MP_TAC LH_VISIT_INVERSE THEN
    ASM_REWRITE_TAC[LH_BACK];
    ONCE_REWRITE_TAC[GSYM (CONJUNCT2 LH_APPS)] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[MAP; CONS_11] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM (CONJUNCT1 LH_APPS)] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[MAP];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MAP; LH_APPS]);;

let LH_UNDO_DISCOVERED = prove
 (`!e s p q fs ps keys hits names old t.
    lh_discovery e s p q fs ps keys hits /\ SND p = LENGTH ps /\
    (!gs us qs f d xs. MEM (lh_nested gs us qs) keys /\
       MEM (lh_found (lh_nested gs us qs) f d xs) hits ==>
       MEM (q (lh_nested gs us qs) f) names /\
       old (q (lh_nested gs us qs) f) = (f,us,qs)) /\
    lh_absent names t /\
    (!u. MEM u (FST (lh_walk e s p q 0 [] [] t)) ==> MEM u hits)
    ==> lh_unwrite (lh_back names old (SND p)) 0 [] (SND (lh_walk e s p q 0 [] [] t)) = t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`t:lh_term`;`e:lh_item list`;`s:num list`;`p:lh_level list#num`;
    `q:lh_instance->num->num`;`names:num list`;`old:num->num#lh_level list#lh_term list`;
    `0`;`[]:lh_term list`;`[]:lh_term list`] LH_UNWALK) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; MAP; LH_APPS; GSYM ALL_MEM] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_REGISTERED_HIT THEN EXISTS_TAC `ps:lh_entry list` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_DISCOVERED; LH_HIT_KEY]);;

let LH_IN_SCAN = prove
 (`!xs:A list f:A->B list x y. MEM x xs /\ MEM y (f x) ==> MEM y (lh_concat_map f xs)`,
  REWRITE_TAC[LH_CONCAT_MAP] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MEM; ITLIST; MEM_APPEND] THEN ASM_MESON_TAC[]);;

let LH_CTOR_HITS = prove
 (`!e s p q fs ps keys hits a c u.
    lh_discovery e s p q fs ps keys hits /\
    MEM a (APPEND fs (lh_concat_map (lh_bundle ps) keys)) /\ MEM c (lh_ctors a) /\
    MEM u (FST (lh_walk e s p q 0 [] [] (lh_close (lh_fields c) (lh_sort_tm lh_zero))))
    ==> MEM u hits`,
  REWRITE_TAC[LH_DISCOVERY; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC)) STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[LH_SCAN] THEN MATCH_MP_TAC LH_IN_SCAN THEN EXISTS_TAC `a:lh_family` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_IN_SCAN THEN EXISTS_TAC `c:lh_ctor` THEN
  ASM_REWRITE_TAC[]);;

(* An inverse is required only on names actually encountered. Private
   numbering may be arbitrary away from the recorded hits. *)
let LH_DECODER_EXISTS = prove
 (`!q:lh_instance->num->num hits.
    (!a f n xs b g m ys.
       MEM (lh_found a f n xs) hits /\ MEM (lh_found b g m ys) hits /\
       q a f = q b g ==> a = b /\ f = g)
    ==> ?old. !fs us qs f n xs. MEM (lh_found (lh_nested fs us qs) f n xs) hits
        ==> old (q (lh_nested fs us qs) f) = (f,us,qs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i:num. ?v:num#lh_level list#lh_term list.
     !fs us qs f n xs. MEM (lh_found (lh_nested fs us qs) f n xs) hits /\
       (q:lh_instance->num->num) (lh_nested fs us qs) f = i ==> v = (f,us,qs)` MP_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC
      `?fs us qs f n xs. MEM (lh_found (lh_nested fs us qs) f n xs) hits /\
         (q:lh_instance->num->num) (lh_nested fs us qs) f = i` THENL
     [FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
      EXISTS_TAC `(f:num,us:lh_level list,qs:lh_term list)` THEN
      ASM_MESON_TAC[injectivity "lh_instance"];
      ASM_MESON_TAC[]];
    REWRITE_TAC[SKOLEM_THM] THEN MESON_TAC[]]);;

let LH_INVERSE_BLOCK = prove
 (`!e s p q fs ps keys hits names.
    lh_discovery e s p q fs ps keys hits /\ SND p = LENGTH ps /\
    (!a f n xs. MEM (lh_found a f n xs) hits ==> MEM (q a f) names) /\
    (!a f n xs b g m ys.
       MEM (lh_found a f n xs) hits /\ MEM (lh_found b g m ys) hits /\
       q a f = q b g ==> a = b /\ f = g)
    ==> ?old. !a c.
      MEM a (APPEND fs (lh_concat_map (lh_bundle ps) keys)) /\ MEM c (lh_ctors a) /\
      lh_absent names (lh_close (lh_fields c) (lh_sort_tm lh_zero))
      ==> lh_unwrite (lh_back names old (SND p)) 0 []
             (SND (lh_walk e s p q 0 [] [] (lh_close (lh_fields c) (lh_sort_tm lh_zero)))) =
          lh_close (lh_fields c) (lh_sort_tm lh_zero)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:lh_instance->num->num`;`hits:lh_hit list`] LH_DECODER_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN MATCH_MP_TAC MONO_EXISTS THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_UNDO_DISCOVERED THEN
  MAP_EVERY EXISTS_TAC [`fs:lh_family list`;`ps:lh_entry list`;`keys:lh_instance list`;
    `hits:lh_hit list`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_CTOR_HITS]);;
