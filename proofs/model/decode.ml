(* Section 2.2. Choose the unique valid parsing of a tagged tuple.
   Malformed inputs get the fixed view of the false code. *)
let LH_VIEW = new_definition
 `lh_view (k:num->A->bool) a =
    if ?p:num#(A list). ALL (lh_valid k) (SND p) /\
                        a = lh_tag k (FST p) (SND p)
    then @p. ALL (lh_valid k) (SND p) /\ a = lh_tag k (FST p) (SND p)
    else (0,[])`;;

let LH_VIEW_TAG = prove
 (`!k:num->A->bool j xs.
     oc_sizes k /\ ALL (lh_valid k) xs ==> lh_view k (lh_tag k j xs) = (j,xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_VIEW] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
    ASM_MESON_TAC[LH_TAG_EQ];
    FIRST_X_ASSUM(MP_TAC o SPEC `(j:num,xs:A list)` o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    ASM_REWRITE_TAC[]]);;

let LH_LABEL = new_definition
 `lh_label (k:num->A->bool) a = FST (lh_view k a)`;;

let LH_LABEL_TAG = prove
 (`!k:num->A->bool j xs.
     oc_sizes k /\ ALL (lh_valid k) xs ==> lh_label k (lh_tag k j xs) = j`,
  SIMP_TAC[LH_LABEL; LH_VIEW_TAG]);;

let LH_SORT_EQ = prove
 (`!k:num->A->bool. oc_sizes k ==> !i j. lh_sort k i = lh_sort k j <=> i = j`,
  SIMP_TAC[LH_SORT; LH_TAG_EQ; ALL; LH_NAT_VALID; CONS_11; LH_NAT_EQ]);;

(* The only table lookup is the sort case. The last fields of data
   and product codes are sets, represented by codes in the model. *)
let LH_DECODE = new_definition
 `lh_decode (k:num->A->bool) (t:num->A->bool) a =
    {x | (a = lh_top k /\ x = lh_star k) \/
         (?i. a = lh_sort k i /\ x IN t i) \/
         (?i b d s. lh_view k a = (3,[lh_nat k i;b;d;s]) /\ lh_mem k x s) \/
         (?u g s. lh_view k a = (5,[u;g;s]) /\ lh_mem k x s)}`;;

let LH_DECODE_POINTS = prove
 (`!k:num->A->bool t. oc_sizes k
     ==> lh_decode k t (lh_bot k) = {} /\
         lh_decode k t (lh_top k) = {lh_star k} /\
         (!i. lh_decode k t (lh_sort k i) = t i)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EXTENSION; LH_DECODE; IN_ELIM_THM; LH_BOT; LH_TOP; LH_SORT;
               LH_VIEW_TAG; LH_TAG_EQ; ALL; LH_NAT_VALID; PAIR_EQ;
               CONS_11; LH_NAT_EQ; IN_SING; NOT_IN_EMPTY] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

let LH_DECODE_TY = prove
 (`!k:num->A->bool t i b d s.
     oc_sizes k /\ lh_valid k b /\ lh_valid k d /\ lh_valid k s
     ==> lh_decode k t (lh_ty k i b d s) = lh_elts k s`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EXTENSION; LH_DECODE; IN_ELIM_THM; LH_TY; LH_TOP; LH_SORT;
               LH_VIEW_TAG; LH_TAG_EQ; ALL; LH_NAT_VALID; PAIR_EQ;
               CONS_11; LH_NAT_EQ; LH_IN_ELTS] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

let LH_DECODE_PROD = prove
 (`!k:num->A->bool t a g s.
     oc_sizes k /\ lh_valid k a /\ lh_valid k g /\ lh_valid k s
     ==> lh_decode k t (lh_prod k a g s) = lh_elts k s`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EXTENSION; LH_DECODE; IN_ELIM_THM; LH_PROD; LH_TOP; LH_SORT;
               LH_VIEW_TAG; LH_TAG_EQ; ALL; LH_NAT_VALID; PAIR_EQ;
               CONS_11; LH_IN_ELTS] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

let LH_DECODE_AGREE = prove
 (`!k:num->A->bool t u a.
     (!i. a = lh_sort k i ==> t i = u i) ==> lh_decode k t a = lh_decode k u a`,
  REWRITE_TAC[LH_DECODE; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

let LH_VIEW_RECOVER = prove
 (`!k:num->A->bool a j xs.
     lh_view k a = (j,xs) /\ ~(j = 0) ==> a = lh_tag k j xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_VIEW] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
    SPEC_TAC(`@p:num#(A list). ALL (lh_valid k) (SND p) /\
              a = lh_tag (k:num->A->bool) (FST p) (SND p)`,`p:num#(A list)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; FST; SND] THEN MESON_TAC[];
    REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]]);;

let LH_DECODE_OFF = prove
 (`!k:num->A->bool t a.
     ~(a = lh_top k) /\ (!i. ~(a = lh_sort k i)) /\
     (!i b d s. ~(a = lh_ty k i b d s)) /\ (!u g s. ~(a = lh_prod k u g s))
     ==> lh_decode k t a = {}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_TY; LH_PROD] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_DECODE; EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
  ASM_MESON_TAC[LH_VIEW_RECOVER; ARITH_RULE `~(3=0) /\ ~(5=0)`]);;
