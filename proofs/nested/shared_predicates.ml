(* Example 7.7. A vector is a predicate on six distinct positions.
   Unused positions in smaller blocks have no introduction rule. *)
let LH_PLACE_INDUCT,LH_PLACE_RECURSION = define_type
 "lh_place = lh_pos_t | lh_pos_c | lh_pos_d | lh_pos_a | lh_pos_e | lh_pos_z";;

let LH_SIX = new_recursive_definition LH_PLACE_RECURSION
 `(!t c d a e z:bool. lh_six t c d a e z lh_pos_t = t) /\
  (!t c d a e z. lh_six t c d a e z lh_pos_c = c) /\
  (!t c d a e z. lh_six t c d a e z lh_pos_d = d) /\
  (!t c d a e z. lh_six t c d a e z lh_pos_a = a) /\
  (!t c d a e z. lh_six t c d a e z lh_pos_e = e) /\
  (!t c d a e z. lh_six t c d a e z lh_pos_z = z)`;;

let LH_SIX_SUBSET = prove
 (`!p q:lh_place->bool. p SUBSET q <=>
     (p lh_pos_t ==> q lh_pos_t) /\ (p lh_pos_c ==> q lh_pos_c) /\
     (p lh_pos_d ==> q lh_pos_d) /\ (p lh_pos_a ==> q lh_pos_a) /\
     (p lh_pos_e ==> q lh_pos_e) /\ (p lh_pos_z ==> q lh_pos_z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET; IN] THEN EQ_TAC THENL
   [SIMP_TAC[]; DISCH_TAC THEN MATCH_MP_TAC LH_PLACE_INDUCT THEN ASM_REWRITE_TAC[]]);;

let LH_FIRST_MUTUAL = new_definition
 `lh_first_mutual u p y =
    lh_six F F F (p \/ y lh_pos_e) (u /\ y lh_pos_a) F`;;

let lh_six_least_tac ths =
  REPEAT GEN_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC LH_LFP_LEAST; REWRITE_TAC[LH_LFP_LE] THEN GEN_TAC] THEN
  REWRITE_TAC(LH_SIX_SUBSET::LH_SIX::ths) THEN CONV_TAC TAUT;;

let LH_FIRST_LEAST = prove
 (`!u p. lh_lfp (lh_first_mutual u p) = lh_six F F F p (u /\ p) F`,
  lh_six_least_tac [LH_FIRST_MUTUAL]);;

(* Compute the second public pair using the first pair at its actual
   D argument. Evaluate the two auxiliary positions again there. *)
let LH_SECOND_MUTUAL = new_definition
 `lh_second_mutual u t y =
    let earlier = lh_lfp (lh_first_mutual u (y lh_pos_d)) in
    lh_six F (earlier lh_pos_a) (t \/ y lh_pos_c \/ earlier lh_pos_e) F F F`;;

let LH_SECOND_LEAST = prove
 (`!u t. lh_lfp (lh_second_mutual u t) = lh_six F t t F F F`,
  lh_six_least_tac [LH_SECOND_MUTUAL; LH_FIRST_LEAST; LET_DEF; LET_END_DEF]);;

let LH_WRAP_RULE = new_definition
 `lh_wrap_rule (f:bool->bool) p (y:lh_place->bool) =
    lh_six F F F F F (f p)`;;

let LH_WRAP_LEAST = prove
 (`!f p. lh_lfp (lh_wrap_rule f p) = lh_six F F F F F (f p)`,
  lh_six_least_tac [LH_WRAP_RULE]);;

let LH_SEPARATE = new_definition
 `lh_separate u t =
    let cd = lh_lfp (lh_second_mutual u t) in
    let ae = lh_lfp (lh_first_mutual u (cd lh_pos_d)) in
    let zz = lh_lfp (lh_wrap_rule (\p. lh_lfp (lh_first_mutual u p) lh_pos_e)
                                (cd lh_pos_d)) in
    lh_six F (cd lh_pos_c) (cd lh_pos_d) (ae lh_pos_a) (ae lh_pos_e) (zz lh_pos_z)`;;

let LH_FIVE = new_definition
 `lh_five wrong u t y =
    lh_six F (y lh_pos_a) (t \/ y lh_pos_c \/ y lh_pos_e)
      (y lh_pos_d \/ y lh_pos_e) (u /\ y lh_pos_a)
      (if wrong then y lh_pos_a else y lh_pos_e)`;;

let LH_FIVE_LEAST = prove
 (`!wrong u t. lh_lfp (lh_five wrong u t) =
    lh_six F t t t (u /\ t) (if wrong then t else u /\ t)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `wrong:bool` THEN REWRITE_TAC[] THEN
  lh_six_least_tac [LH_FIVE]);;

let LH_WRAP_SHARED = prove
 (`!u t. lh_lfp (lh_five F u t) = lh_separate u t /\
    lh_separate u t = lh_six F t t t (u /\ t) (u /\ t)`,
  REWRITE_TAC[LH_FIVE_LEAST; LH_SEPARATE; LH_SECOND_LEAST; LH_FIRST_LEAST;
    LH_WRAP_LEAST; LET_DEF; LET_END_DEF; LH_SIX]);;

let LH_WRAP_WRONG = prove
 (`lh_lfp (lh_five T F T) lh_pos_z /\ ~lh_separate F T lh_pos_z /\
    ~(lh_lfp (lh_five T F T) = lh_lfp (lh_five F F T))`,
  REWRITE_TAC[LH_WRAP_SHARED; LH_FIVE_LEAST; LH_SEPARATE; LH_SECOND_LEAST;
    LH_FIRST_LEAST; LH_WRAP_LEAST; LET_DEF; LET_END_DEF; LH_SIX] THEN
  DISCH_THEN(MP_TAC o C AP_THM `lh_pos_z`) THEN REWRITE_TAC[LH_SIX]);;

let LH_FULL_SIX = new_definition
 `lh_full_six u b y =
    lh_six (b \/ y lh_pos_c \/ y lh_pos_a \/ y lh_pos_z)
      (y lh_pos_a) (y lh_pos_t \/ y lh_pos_c \/ y lh_pos_e)
      (y lh_pos_d \/ y lh_pos_e) (u /\ y lh_pos_a) (y lh_pos_e)`;;

let LH_SIX_LEAST = prove
 (`!u b. lh_lfp (lh_full_six u b) = lh_six b b b b (u /\ b) (u /\ b)`,
  lh_six_least_tac [LH_FULL_SIX]);;

let LH_SHARED_PREDICATE = prove
 (`!u b. (lh_lfp (lh_full_six u b) lh_pos_t <=> b) /\
    (!i. ~(i = lh_pos_t) ==> (lh_lfp (lh_full_six u b) i <=> lh_separate u b i))`,
  REWRITE_TAC[LH_SIX_LEAST; LH_SEPARATE; LH_SECOND_LEAST; LH_FIRST_LEAST;
    LH_WRAP_LEAST; LET_DEF; LET_END_DEF; LH_SIX] THEN
  REPEAT GEN_TAC THEN SPEC_TAC(`i:lh_place`,`i:lh_place`) THEN
  MATCH_MP_TAC LH_PLACE_INDUCT THEN REWRITE_TAC[LH_SIX]);;

let LH_NONLEAST_SIX = prove
 (`!u. let y = lh_six T T T T u u in
    lh_full_six u F y = y /\ ~(lh_lfp (lh_full_six u F) = y)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_SIX_LEAST; LH_FULL_SIX; LH_SIX] THEN
  GEN_TAC THEN DISCH_THEN(MP_TAC o C AP_THM `lh_pos_t`) THEN REWRITE_TAC[LH_SIX]);;
