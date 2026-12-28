(* A directed redex in a temporary signature cannot be headed by
   an assumption. Any constant at its head belongs to the predecessor. *)
let LH_MOVING = new_definition
 `lh_moving e x <=>
    (!i. ~(FST (lh_tip x []) = lh_var i)) /\
    (!f us. FST (lh_tip x []) = lh_const_tm f us ==> lh_named e f)`;;

let LH_MOVING_APPLY = prove
 (`!e t x. lh_moving e (lh_apply t x) <=> lh_moving e t`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`t:lh_term`;`[]:lh_term list`;`[x:lh_term]`] LH_TIP_APPEND) THEN
  REWRITE_TAC[APPEND; LH_MOVING; LH_TIP] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let LH_MOVING_CALL = prove
 (`!e c us xs. lh_moving e (lh_call c us xs) <=> lh_named e c`,
  REWRITE_TAC[LH_MOVING; LH_CALL; LH_TIP_APPS; LH_TIP; distinctness "lh_term";
    injectivity "lh_term"] THEN MESON_TAC[]);;

let LH_NO_LOCAL_DEFINITION = prove
 (`!ctx i t y. lh_binders ctx ==> ~lh_local ctx i (lh_define t y)`,
  REWRITE_TAC[LH_BINDERS; LH_LOCAL; GSYM ALL_MEM] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `EL i (REVERSE (ctx:lh_entry list))`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM (ISPECL [`ctx:lh_entry list`;`EL i (REVERSE (ctx:lh_entry list))`]
     LH_MEM_REVERSE)] THEN MATCH_MP_TAC MEM_EL THEN ASM_REWRITE_TAC[LENGTH_REVERSE];
    ASM_MESON_TAC[LH_EMAP; distinctness "lh_entry"]]);;

let LH_ACTIVE_NAMES = new_definition
 `lh_active_names e exp <=>
    (!c n b. MEM (lh_delta c n b) exp ==> lh_named e c) /\
    (!k c. MEM (lh_roleof k c) exp ==> lh_named e c) /\
    (!n v vs peers rows c. MEM (lh_group n v vs peers rows) exp /\ MEM c peers
                           ==> lh_named e c)`;;

let LH_TEMPORARY_NAMES = prove
 (`!e m r fs. lh_prepared e /\ lh_indexed e
    ==> lh_active_names e (APPEND e (lh_permit r (lh_headers m fs)))`,
  REWRITE_TAC[LH_ACTIVE_NAMES; LH_PERMIT; LH_HEADERS; MEM_APPEND; LH_GRANT_ITEM;
    MEM_MAP; distinctness "lh_item"] THEN
  REWRITE_TAC[LH_PREPARED; LH_BOUND_NAMES; LH_INDEXED; LH_NAMED] THEN MESON_TAC[]);;

let LH_ACTIVE_PEER = prove
 (`!e exp m r cap n v vs peers rows i us ps ls js.
    lh_active_names e exp /\ lh_peer_at exp m r cap n v vs peers rows i us ps ls js
    ==> lh_named e (EL i peers)`,
  REWRITE_TAC[LH_ACTIVE_NAMES; LH_PEER_AT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`n:num`;`v:lh_level`;`vs:lh_view list`;`peers:num list`;`rows:lh_term list`] THEN
  ASM_SIMP_TAC[MEM_EL]);;

let LH_ACTIVE_ROLE = prove
 (`!e exp k ks. lh_active_names e exp /\ lh_present exp (CONS k ks)
    ==> lh_named e (lh_id_of exp k)`,
  REWRITE_TAC[LH_ACTIVE_NAMES; LH_PRESENT; ALL] THEN MESON_TAC[]);;

let LH_MOVING_MAJOR = prove
 (`!e exp m r cap f. lh_active_names e exp /\
     (lh_major_prefix exp m r cap f \/ lh_qmajor exp f)
    ==> lh_moving e f`,
  REWRITE_TAC[LH_MAJOR_PREFIX; LH_QMAJOR] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_MOVING_CALL] THEN ASM_MESON_TAC[LH_ACTIVE_ROLE; LH_ACTIVE_PEER]);;

let LH_MOVING_BINARY = prove
 (`!e exp k a b. lh_active_names e exp /\ lh_present exp (CONS k lh_nat_roles)
    ==> lh_moving e (lh_binary exp k a b)`,
  REWRITE_TAC[LH_BINARY; LH_SYM; GSYM LH_CALL; LH_MOVING_CALL] THEN MESON_TAC[LH_ACTIVE_ROLE]);;
