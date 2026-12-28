(* A completed branch ends in a data node. Thus none of the intervening
   abstractions on that path can be the all-star abstraction. *)
let LH_LAM_DESCENT = prove
 (`!k:num->A->bool i a f x.
    oc_sizes k /\ 0 < i /\ lh_visible k i a /\
    (!y. y IN lh_el k a ==> f y IN lh_stage k i) /\
    x IN lh_el k a /\ ~(f x = lh_star k)
    ==> ~(lh_lam k a f = lh_star k) /\ TC (lh_mem k) (f x) (lh_lam k a f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_valid (k:num->A->bool) a /\ lh_valid k (lh_graph k (lh_el k a) f)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LH_STAGE_VALID THEN EXISTS_TAC `i:num` THEN
    ASM_SIMP_TAC[LH_GRAPH_STAGE; LH_VISIBLE_SIZE]; ALL_TAC] THEN
  REWRITE_TAC[LH_LAM] THEN COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[LH_FN_NOT_STAR] THEN MATCH_MP_TAC TC_TRANS THEN
  EXISTS_TAC `lh_graph (k:num->A->bool) (lh_el k a) f` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`lh_el (k:num->A->bool) a`;
      `f:A->A`;`x:A`] LH_GRAPH_BELOW) THEN ASM_SIMP_TAC[LH_VISIBLE_SIZE];
    REWRITE_TAC[LH_FN] THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`6`;`[a;lh_graph (k:num->A->bool) (lh_el k a) f]`]
      LH_TAG_BELOW) THEN ASM_REWRITE_TAC[ALL; MEM] THEN MESON_TAC[]]);;

let LH_CURRY_DESCENT = prove
 (`!es k:num->A->bool v i d f u.
    oc_sizes k /\ 0 < i /\ lh_bounded k v i d es /\
    (!t. t IN lh_samples k v d es ==> f t IN lh_stage k i) /\
    u IN lh_samples k v d es /\ ~(f u = lh_star k)
    ==> ~(lh_curry_inputs k v d es f = lh_star k) /\
        (f u = lh_curry_inputs k v d es f \/
         TC (lh_mem k) (f u) (lh_curry_inputs k v d es f))`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[LH_CURRY_INPUTS; LH_BOUNDED; LH_SAMPLES; IN_SING; LH_IN_SIGMA] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN lh_el k (v d h) ==>
     (!t'. t' IN lh_samples k v (lh_push x d) t ==>
           (f o lh_pair k x) t' IN lh_stage k i)` ASSUME_TAC THENL
   [REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `g = \x:A. lh_curry_inputs k v (lh_push x d) t (f o lh_pair k x)` THEN
  SUBGOAL_THEN `~(g x = lh_star k) /\ ((f:A->A) u = (g:A->A) x \/ TC (lh_mem k) (f u) (g x))`
    MP_TAC THENL
   [EXPAND_TAC "g" THEN FIRST_X_ASSUM(MP_TAC o SPECL
      [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`i:num`;`lh_push (x:A) d`;
       `(f:A->A) o lh_pair k x`;`y:A`]) THEN ASM_SIMP_TAC[o_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`i:num`;`(v:(num->A)->lh_term->A) d h`;`g:A->A`;`x:A`]
    LH_LAM_DESCENT) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "g" THEN ASM_SIMP_TAC[LH_CURRY_STAGE];
    MESON_TAC[TC_TRANS]]);;

let LH_ASSEMBLE_DESCENT = prove
 (`!zs k:num->A->bool v i d j x f u.
    oc_sizes k /\ 0 < i /\ lh_layout k v i d zs /\ x IN lh_choices k v d zs /\
    (!y. y IN lh_ports k v d zs j x ==> f y IN lh_stage k i) /\
    u IN lh_ports k v d zs j x /\ ~(f u = lh_star k)
    ==> ?z. MEM z (lh_assemble k v d zs j x f F) /\
            (f u = z \/ TC (lh_mem k) (f u) z)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LH_PORTS; NOT_IN_EMPTY]; ALL_TAC] THEN
  SPEC_TAC(`h:lh_slot`,`z:lh_slot`) THEN MATCH_MP_TAC LH_SLOT_INDUCT THEN
  REWRITE_TAC[LH_ASSEMBLE; LH_PORTS; LH_LAYOUT; LH_CHOICES; LH_IN_SIGMA;
    LH_SLOT_CASE; LET_DEF; LET_END_DEF; MEM; IN_UNION; IN_IMAGE] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `lh_valid (k:num->A->bool) x' /\ lh_valid k y` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[LH_VISIBLE_SIZE; LH_CHOICES_SMALL; LH_SMALL_IN; LH_STAGE_VALID];
      SUBGOAL_THEN `lh_unpair (k:num->A->bool) x = (x',y)`
        (fun eq -> RULE_ASSUM_TAC(REWRITE_RULE[eq]) THEN REWRITE_TAC[eq]) THENL
       [ASM_SIMP_TAC[LH_UNPAIR_PAIR]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`i:num`;
        `lh_push (x':A) d`;`SUC j`;`y:A`;`f:A->A`;`u:A`]) THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[]];
    EXISTS_TAC `lh_curry_inputs k v d a1 ((f:A->A) o lh_pair k (lh_nat k j))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`a1:lh_term list`;`k:num->A->bool`;`v:(num->A)->lh_term->A`;
      `i:num`;`d:num->A`;`(f:A->A) o lh_pair k (lh_nat k j)`;`x':A`] LH_CURRY_DESCENT) THEN
    REWRITE_TAC[o_THM] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; MESON_TAC[]];
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num->A->bool`;`v:(num->A)->lh_term->A`;`i:num`;
      `d:num->A`;`SUC j`;`x:A`;`f:A->A`;`u:A`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; MESON_TAC[]]]);;

let LH_NODE_PATH = prove
 (`!k:num->A->bool l ys x.
    oc_sizes k /\ lh_valid k l /\ ALL (lh_valid k) ys /\
    (?z. MEM z ys /\ (x = z \/ TC (lh_mem k) x z))
    ==> TC (lh_mem k) x (lh_node k l ys)`,
  MESON_TAC[LH_NODE_BELOW; TC_TRANS]);;

let LH_DIRECT_DESCENT = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag s f u.
    lh_direct_ready k h v d b tab cs rows /\ s IN lh_shape_set k v d cs rows /\
    (!x. x IN lh_shape_ports k v d rows s ==> f x IN lh_stage k h) /\
    u IN lh_shape_ports k v d rows s /\ ~(f u = lh_star k)
    ==> TC (lh_mem k) (f u) (lh_direct_node k h v d b tab rows owner result tag s f)`,
  REWRITE_TAC[LH_DIRECT_READY; LH_DIRECT_NODE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_NODE_PATH THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC (MATCH_MP LH_TUPLE_VALID (ASSUME `oc_sizes (k:num->A->bool)`)) THEN ASM_SIMP_TAC[ALL_APPEND; ALL; LH_NAT_VALID] THEN
    MATCH_MP_TAC (ISPECL [`\x:A. x IN lh_stage k h`; `lh_valid (k:num->A->bool)`] ALL_IMP) THEN
    ASM_SIMP_TAC[LH_KIND_STAGE] THEN MESON_TAC[LH_STAGE_VALID];
    MATCH_MP_TAC (ISPECL [`\x:A. x IN lh_stage k h`; `lh_valid (k:num->A->bool)`] ALL_IMP) THEN
    CONJ_TAC THENL [MESON_TAC[LH_STAGE_VALID]; ALL_TAC] THEN
    MATCH_MP_TAC LH_STORED_STAGE THEN EXISTS_TAC `cs:num->bool` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LH_STORED] THEN MATCH_MP_TAC LH_ASSEMBLE_DESCENT THEN EXISTS_TAC `h:num` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LH_SHAPE_PORTS]) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[LH_SHAPE_LAYOUT]]);;

let LH_TARGETS = new_definition
 `lh_targets (k:num->A->bool) v d cs rows owner result D <=>
    !s. s IN lh_shape_set k v d cs rows /\ D (lh_shape_index k v d owner result s)
        ==> !x. x IN lh_shape_ports k v d rows s ==> D (lh_shape_target k v d rows s x)`;;

let LH_DIRECT_FALLS = prove
 (`!k:num->A->bool h v d b tab cs rows owner result tag D X.
    lh_direct_ready k h v d b tab cs rows /\ lh_targets k v d cs rows owner result D /\
    (!q z. D q /\ (q,z) IN X ==> z IN lh_stage k h /\ ~(z = lh_star k))
    ==> lh_falls k (lh_direct_rules k h v d b tab cs rows owner result tag) D X`,
  REWRITE_TAC[LH_TARGETS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_FALLS; LH_DIRECT_RULES; LH_COMPACT_RULES;
    LH_SHAPE_RULES; LH_ENABLED; LH_POSITIONS; LH_INPUT_AT; LH_OUT; FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LH_DIRECT_DESCENT THEN EXISTS_TAC `cs:num->bool` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let LH_CARRIER_VALUES = prove
 (`!k:num->A->bool h r p s z.
    oc_sizes k /\ lh_ind_carrier k r p s /\ s IN lh_stage k h /\ z IN lh_elts k s
    ==> z IN lh_stage k h /\ ~(z = lh_star k)`,
  REWRITE_TAC[LH_IND_CARRIER] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_ELTS_SMALL; LH_SMALL_IN];
    FIRST_X_ASSUM(MP_TAC o SPEC `z:A`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LH_NODE_NOT_STAR; LH_TUPLE_VALID; ALL; LH_NAT_VALID]]);;
