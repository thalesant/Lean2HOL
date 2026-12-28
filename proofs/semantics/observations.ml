(* Early test for the observation argument of section 7. Only one
   constructor field is needed for Tag.mk P : Tag P. A mark consists of
   the occurrence number and the index tuple. Each constructor record
   carries a finite subset of the field's marks. *)
let LH_TAG_EVIDENCE = new_definition
 `lh_tag_evidence (c:num) (a:A) (s:num#(A list)->bool) =
    {(c,a,f) | f | FINITE f /\ f SUBSET s}`;;

let LH_TAG_READ = new_definition
 `lh_tag_read (k:num->A->bool) (c:num) a
    (z:A#(num#A#(num#(A list)->bool)->bool)) =
    (lh_app k (lh_lam k (lh_top k) (\p. a)) (FST z),
     {m | ?f. (c,a,f) IN SND z /\ m IN f})`;;

let LH_TAG_VALUE = prove
 (`!k:num->A->bool a. oc_sizes k /\ a IN lh_class k 0
    ==> lh_app k (lh_lam k (lh_top k) (\p. a)) (lh_star k) = a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`0`;`SUC 0`;`lh_top (k:num->A->bool)`;
    `\p:A. lh_sort (k:num->A->bool) 0`;`\p:A. a:A`] LH_BETA) THEN
  ASM_SIMP_TAC[LH_TYPED; LH_TOP_CLASS; LH_SORT_CLASS; LH_SECTION;
               LH_EL_POINTS; IN_SING] THEN MESON_TAC[]);;

let LH_TAG_UNPACK = prove
 (`!c a:A s. {m | ?f. (c,a,f) IN lh_tag_evidence c a s /\ m IN f} = s`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; LH_TAG_EVIDENCE; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [MESON_TAC[SUBSET];
    DISCH_TAC THEN EXISTS_TAC `{x:num#A list}` THEN
    REWRITE_TAC[IN_SING] THEN EXISTS_TAC `{x:num#A list}` THEN
    ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_SING]]);;

let LH_MARKED_PROOF = prove
 (`!k:num->A->bool c a s. oc_sizes k /\ a IN lh_class k 0
    ==> lh_tag_read k c a (lh_star k,lh_tag_evidence c a s) = (a,s)`,
  SIMP_TAC[LH_TAG_READ; FST; SND; LH_TAG_VALUE; LH_TAG_UNPACK]);;

let LH_BLOCKED_PROOF = prove
 (`!k:num->A->bool c a i js. oc_sizes k /\ a IN lh_class k 0
    ==> lh_tag_read k c a (lh_star k,{}) = (a,{}) /\
        ~(lh_tag_read k c a (lh_star k,lh_tag_evidence c a {(i,js)}) =
          lh_tag_read k c a (lh_star k,{}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[LH_MARKED_PROOF] THEN
  ASM_SIMP_TAC[LH_TAG_READ; FST; SND; LH_TAG_VALUE; NOT_IN_EMPTY; EMPTY_GSPEC;
               PAIR_EQ; NOT_INSERT_EMPTY]);;

let LH_FIELD_BLOCKS_K = prove
 (`!vs a c ps d ds js. ~lh_k_guard vs a (lh_con c ps (CONS d ds) js)`,
  REWRITE_TAC[LH_K_GUARD; LH_FIELDS; NOT_CONS_NIL]);;
