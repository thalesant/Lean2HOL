(* A public law carries no block or global row numbers. The list is
   indexed by the owner's local constructor tags. *)
let LH_LOCAL_LAWS = new_definition
 `lh_local_laws (k:num->A->bool) h b args js
     (cs:((num->A)#(A list->A list->bool))list) value (t:num->A) <=>
    let seed = lh_tuple k [b;lh_tuple k (MAP (lh_retain k h) js)] in
    let desc = lh_tuple k [b;lh_tuple k (MAP (lh_retain k h) (APPEND args js))] in
    lh_track k h b desc t value /\
    t 0 = seed /\
    (!n. t (SUC n) = lh_tuple k [seed;lh_tuple k (MAP (\a. FST a n) cs)]) /\
    (!x. x IN lh_el k value <=>
         ?j ys. j < LENGTH cs /\ SND (EL j cs) js ys /\
                x = lh_node k (lh_tuple k [b;lh_series k t;lh_nat k j]) ys)`;;

let LH_LOCAL_LAWS_EQ = prove
 (`!k:num->A->bool v r d wide vs h b args q code t.
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ FST q < LENGTH wide
    ==> (lh_local_laws k h (b (FST q)) (args (FST q)) (SND q)
           (lh_ctor_meanings k v r d (EL (FST q) wide)) (code q) (\n. t n q) <=>
         lh_track k h (b (FST q)) (lh_original_desc k h b args q) (\n. t n q) (code q) /\
         lh_written_steps k v r d wide h b t q /\
         lh_written_cases k v r d wide vs b code t q)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_LOCAL_LAWS; LET_DEF; LET_END_DEF; LH_ORIGINAL_DESC; LH_SEED;
     LH_WRITTEN_STEPS; LH_WRITTEN_CASES; FST; SND] THEN
  MATCH_MP_TAC(TAUT `(r <=> s) /\ (p <=> q) ==> (a /\ b /\ r /\ p <=> a /\ (b /\ s) /\ q)`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LH_CTOR_MEANINGS; GSYM MAP_o; o_DEF; LH_CTOR_MEANING; FST];
    ASM_MESON_TAC[LH_LOCAL_CASES]]);;

let LH_LOCAL_TRANSFER = prove
 (`!k:num->A->bool v r d wide vs i js u s z old views j h b args code t B other result p.
    MAP lh_outline wide = MAP (lh_outline o lh_spec) vs /\ i < LENGTH wide /\
    MAP lh_outline old = MAP (lh_outline o lh_spec) views /\ j < LENGTH old /\
    lh_ctor_meanings k u s z (EL j old) = lh_ctor_meanings k v r d (EL i wide) /\
    B j = b i /\ other j = args i /\ result (j,js) = code (i,js) /\
    (!n. p n (j,js) = t n (i,js)) /\
    lh_track k h (B j) (lh_original_desc k h B other (j,js)) (\n. p n (j,js)) (result (j,js)) /\
    lh_written_steps k u s z old h B p (j,js) /\
    lh_written_cases k u s z old views B result p (j,js)
    ==> lh_track k h (b i) (lh_original_desc k h b args (i,js)) (\n. t n (i,js)) (code (i,js)) /\
        lh_written_steps k v r d wide h b t (i,js) /\
        lh_written_cases k v r d wide vs b code t (i,js)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`u:lh_symbol->A list->A`;`s:num->num`;`z:num->A`;
    `old:lh_family list`;`views:lh_view list`;`h:num`;`B:num->A`;`other:num->A list`;
    `(j:num,js:A list)`;`result:num#A list->A`;`p:num->num#A list->A`] LH_LOCAL_LAWS_EQ) THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`v:lh_symbol->A list->A`;`r:num->num`;`d:num->A`;
    `wide:lh_family list`;`vs:lh_view list`;`h:num`;`b:num->A`;`args:num->A list`;
    `(i:num,js:A list)`;`code:num#A list->A`;`t:num->num#A list->A`] LH_LOCAL_LAWS_EQ) THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
