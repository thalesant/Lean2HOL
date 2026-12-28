let LH_MEMBER_GOOD = new_definition
 `lh_member_good (D:num->A list->bool) P L a <=>
     !js. js IN D a /\ (a,js) IN P ==> (a,js) IN L`;;

let LH_MEMBER_EMPTY = prove
 (`!D:num->A list->bool P L a. D a = {} ==> lh_member_good D P L a`,
  SIMP_TAC[LH_MEMBER_GOOD; NOT_IN_EMPTY]);;

let LH_PRIOR_INPUTS = new_definition
 `lh_prior_inputs (old:(num,A,A list,A)lh_system) w =
    {q | ?p. p IN lh_positions old w /\ lh_input_at old w p = q}`;;

(* The universal quantifier is the conjunction over all matching
   positions, including distinct occurrences with equal denotations. *)
let LH_MATCHES = new_definition
 `lh_matches (c:num->bool) prefix s W L (q:num#A list) <=>
    !b. c b /\ prefix b = lh_sub s (W (FST q)) ==> (b,SND q) IN L`;;

let LH_ALL_MATCHES = prove
 (`!old:(num,A,A list,A)lh_system w c prefix s W L.
    (!p. p IN lh_positions old w ==> lh_matches c prefix s W L (lh_input_at old w p))
    ==> !i js b. (i,js) IN lh_prior_inputs old w /\ c b /\ prefix b = lh_sub s (W i)
                 ==> (b,js) IN L`,
  REWRITE_TAC[LH_PRIOR_INPUTS; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:A`) THEN ASM_REWRITE_TAC[LH_MATCHES; FST; SND] THEN
  ASM_MESON_TAC[]);;

(* For every earlier witness and every matching position take the
   corresponding new compact witness at the public interpretation.
   This condition refers only to X and P, never to the least solution. *)
let LH_REPLAY_RULES = new_definition
 `lh_replay_rules (k:num->A->bool) (sys:(num,A,A list,A)lh_system) c X P prefix
     names s W (old:(num,A,A list,A)lh_system) <=>
    !w b. lh_applicable old w /\ c b /\ prefix b = lh_sub s (W (FST (lh_out old w))) ==>
      ?u. lh_enabled sys u /\ lh_out sys u = (b,SND (lh_out old w)) /\
          lh_needs sys u (lh_mix c X P) /\
          (!p. p IN lh_positions sys u /\ c (FST (lh_input_at sys u p)) ==>
              lh_child_trace k names s W (lh_prior_inputs old w)
                 (prefix (FST (lh_input_at sys u p))) (SND (lh_input_at sys u p)))`;;
