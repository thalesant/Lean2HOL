(* A public node contains a family name and a constructor ordinal.
   The level tuple, height and profile need not be known to the reader. *)
let LH_PUBLIC_NODE = new_definition
 `lh_public_node (k:num->A->bool) z f j xs <=>
    ?us m h p. lh_valid k p /\ ALL (lh_valid k) xs /\
      z = lh_node k (lh_tuple k [lh_family k f us m h;p;lh_nat k j]) xs`;;

let LH_PUBLIC_NODE_UNIQUE = prove
 (`!k:num->A->bool z f j xs g i ys.
    oc_sizes k /\ lh_public_node k z f j xs /\ lh_public_node k z g i ys
    ==> f = g /\ j = i /\ xs = ys`,
  REWRITE_TAC[LH_PUBLIC_NODE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `z = lh_node (k:num->A->bool)
    (lh_tuple k [lh_family k g us' m' h';p';lh_nat k i]) ys` THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
    [ASSUME `z = lh_node (k:num->A->bool)
      (lh_tuple k [lh_family k f us m h;p;lh_nat k j]) xs`] THEN
  ASM_SIMP_TAC[LH_NODE_EQ; LH_TUPLE_VALID; LH_FAMILY_VALID; LH_NAT_VALID; ALL;
     LH_TUPLE_EQ; CONS_11; LH_NAT_EQ; LH_FAMILY_EQ] THEN MESON_TAC[]);;

let LH_NODE_CONTENTS = new_definition
 `lh_node_contents (k:num->A->bool) f z =
    @u:num#A list. lh_public_node k z f (FST u) (SND u)`;;

let LH_NODE_CONTENTS_AT = prove
 (`!k:num->A->bool z f j xs. oc_sizes k /\ lh_public_node k z f j xs ==>
    lh_node_contents k f z = (j,xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?u:num#A list. lh_public_node (k:num->A->bool) z f (FST u) (SND u)`
   (ASSUME_TAC o SELECT_RULE) THENL
   [EXISTS_TAC `j:num,xs:A list` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM LH_NODE_CONTENTS]) THEN
    DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN
    ASM_MESON_TAC[LH_PUBLIC_NODE_UNIQUE]]);;

let LH_CARRIER_NODE = prove
 (`!k:num->A->bool f us m h p s x.
    lh_ind_carrier k (lh_family k f us m h) p s /\ x IN lh_elts k s ==>
    ?j xs. lh_public_node k x f j xs`,
  REWRITE_TAC[LH_IND_CARRIER; LH_PUBLIC_NODE] THEN MESON_TAC[]);;

let LH_PUBLIC_NODE_PROJECT = prove
 (`!k:num->A->bool z f j xs i.
    oc_sizes k /\ lh_public_node k z f j xs ==>
    ~(z = lh_star k) /\ lh_select_field k i z = EL i xs`,
  REWRITE_TAC[LH_PUBLIC_NODE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LH_PROJECT_NODE; LH_NODE_NOT_STAR; LH_TUPLE_VALID; ALL;
    LH_NAT_VALID; LH_FAMILY_VALID]);;

let LH_HISTORY_MASK_OWNER = prove
 (`!k:num->A->bool raw next cap l z f j xs.
    let handler = lh_with_roots k next and e = lh_record_run [] l in
    let w = lh_prefix_table k raw handler l in
    lh_prefix_ready k raw handler cap l /\ lh_role_mask k w e z /\ lh_public_node k z f j xs
    ==> (lh_present e lh_nat_roles /\ f = lh_id_of e lh_r_nat) \/
        (lh_present e lh_bool_roles /\ f = lh_id_of e lh_r_bool)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [LH_PREFIX_READY]) THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `raw:lh_symbol->A`; `next:lh_item list->(lh_symbol->A list->A)->
    lh_tx#lh_item list#(lh_item list)list->lh_symbol->A list->A`; `cap:num`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`; `z:A`]
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_MASKED_CARRIER)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_CARRIER_NODE o CONJ th)) THEN
  ASM_MESON_TAC[LH_PUBLIC_NODE_UNIQUE]);;

(* The ordinal is local to this peer. The method number is global. *)
let LH_ORDINAL_ROW = new_definition
 `lh_ordinal_row n vs peers i j =
    lh_row_body (lh_formals n) vs peers (@z. lh_row_at vs i z j)`;;

let LH_ORDINAL_AT = prove
 (`!n vs peers i j z. lh_row_at vs i z j ==>
   lh_ordinal_row n vs peers i j = lh_row_body (lh_formals n) vs peers z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_ORDINAL_ROW] THEN
  SUBGOAL_THEN `?u. lh_row_at vs i u j` (ASSUME_TAC o SELECT_RULE) THENL
   [ASM_MESON_TAC[]; ASM_MESON_TAC[LH_ROW_UNIQUE]]);;

let LH_NODE_ROW = new_definition
 `lh_node_row (k:num->A->bool) f n vs peers i a =
    lh_ordinal_row n vs peers i (FST (lh_node_contents k f a))`;;

let LH_NODE_FIELDS = new_definition
 `lh_node_fields (k:num->A->bool) f a = SND (lh_node_contents k f a)`;;

let LH_NODE_ROW_AT = prove
 (`!k:num->A->bool f n vs peers i a j xs z.
    oc_sizes k /\ lh_row_at vs i z j /\ lh_public_node k a f j xs ==>
    lh_node_fields k f a = xs /\
    lh_node_row k f n vs peers i a = lh_row_body (lh_formals n) vs peers z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_node_contents (k:num->A->bool) f a = (j,xs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_NODE_CONTENTS_AT];
    ASM_REWRITE_TAC[LH_NODE_FIELDS; LH_NODE_ROW] THEN
    MATCH_MP_TAC LH_ORDINAL_AT THEN FIRST_ASSUM ACCEPT_TAC]);;
