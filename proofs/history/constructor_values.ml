(* Read the nominal label from the installed result type. *)
let LH_MAKE = new_definition
 `lh_make (k:num->A->bool) h a j ys =
    if h = 0 then lh_star k else
    lh_node k (lh_tuple k (APPEND (SND (lh_view k (EL 1 (SND (lh_view k a)))))
                                  [lh_nat k j])) ys`;;

let LH_TRACK_MAKE = prove
 (`!k:num->A->bool h r d t a.
    oc_sizes k /\ 0 < h /\ lh_track k h r d t a
    ==> a IN lh_class k h /\ lh_valid k r /\ lh_valid k (lh_series k t) /\
        (!j ys. lh_make k h a j ys =
                lh_node k (lh_tuple k [r;lh_series k t;lh_nat k j]) ys)`,
  REWRITE_TAC[LH_TRACK] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_DATA_CLASS; LH_READ_HEADER_LABEL; LH_MAKE; APPEND;
               ARITH_RULE `0 < h ==> ~(h = 0)`] THEN
  ASM_MESON_TAC[LH_IND_CARRIER]);;

let LH_LOCAL_MAKE = prove
 (`!k:num->A->bool h f us m args js cs a t.
    oc_sizes k /\ 0 < h /\ lh_local_laws k h (lh_family k f us m h) args js cs a t
    ==> a IN lh_class k h /\
        (!x. x IN lh_el k a <=>
             ?j ys. j < LENGTH cs /\ SND (EL j cs) js ys /\ x = lh_make k h a j ys) /\
        (!j ys. ALL (lh_valid k) ys
          ==> lh_public_node k (lh_make k h a j ys) f j ys /\
              (!i. lh_select_field k i (lh_make k h a j ys) = EL i ys))`,
  REWRITE_TAC[LH_LOCAL_LAWS; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ_ALT] (REWRITE_RULE[CONJ_ASSOC] LH_TRACK_MAKE)) th)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_PROJECT_NODE; LH_TUPLE_VALID; ALL; LH_NAT_VALID] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[LH_PUBLIC_NODE] THEN
  MAP_EVERY EXISTS_TAC [`us:num list`;`m:num`;`h:num`;`lh_series (k:num->A->bool) t`] THEN
  ASM_REWRITE_TAC[]);;
