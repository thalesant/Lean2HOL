(* Finite records of the directed comparison, separate from the source
   universe. The last two constructors encode finite indexed forests.
   Only canonical encodings of finite sets are used as payloads. *)
let LH_NOTE_INDUCT,LH_NOTE_RECURSION = define_type
 "lh_note = lh_request A lh_note lh_note
          | lh_domain A
          | lh_response A lh_note
          | lh_stop num (A list)
          | lh_built num (A list) lh_note
          | lh_blank
          | lh_more num lh_note lh_note";;

let LH_CLEAN = new_recursive_definition LH_NOTE_RECURSION
 `(!x:A b t. lh_clean (lh_request x b t) <=> (lh_clean b ==> lh_clean t)) /\
  (!a:A. lh_clean (lh_domain a) <=> T) /\
  (!a:A t. lh_clean (lh_response a t) <=> lh_clean t) /\
  (!i xs:A list. lh_clean (lh_stop i xs) <=> F) /\
  (!i xs:A list b. lh_clean (lh_built i xs b) <=> lh_clean b) /\
  (lh_clean (lh_blank:A lh_note) <=> T) /\
  (!i x b:A lh_note. lh_clean (lh_more i x b) <=> lh_clean x /\ lh_clean b)`;;

let LH_UNPACK_NOTES = new_recursive_definition LH_NOTE_RECURSION
 `(lh_unpack_notes (lh_blank:A lh_note) = {}) /\
  (!i x b:A lh_note. lh_unpack_notes (lh_more i x b) = (i,x) INSERT lh_unpack_notes b)`;;

let LH_LIST_NOTES = new_recursive_definition list_RECURSION
 `(lh_list_notes [] = (lh_blank:A lh_note)) /\
  (!p ps. lh_list_notes (CONS p ps) = lh_more (FST p) (SND p) (lh_list_notes ps))`;;

let LH_PACK_NOTES = new_definition
 `lh_pack_notes (u:num#A lh_note->bool) = lh_list_notes (list_of_set u)`;;

let LH_NOTES_LIST = prove
 (`!xs:(num#A lh_note)list.
     lh_unpack_notes (lh_list_notes xs) = set_of_list xs /\
     (lh_clean (lh_list_notes xs) <=> !p. p IN set_of_list xs ==> lh_clean (SND p))`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_LIST_NOTES; LH_UNPACK_NOTES; LH_CLEAN;
    set_of_list; PAIR; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[]);;

let LH_NOTES_FINITE = prove
 (`!u:num#A lh_note->bool. FINITE u ==>
    lh_unpack_notes (lh_pack_notes u) = u /\
    (lh_clean (lh_pack_notes u) <=> !p. p IN u ==> lh_clean (SND p))`,
  SIMP_TAC[LH_PACK_NOTES; LH_NOTES_LIST; SET_OF_LIST_OF_SET]);;

let LH_PACK_NOTES_EQ = prove
 (`!u v:num#A lh_note->bool.
    FINITE u /\ FINITE v ==> (lh_pack_notes u = lh_pack_notes v <=> u = v)`,
  MESON_TAC[LH_NOTES_FINITE]);;

let LH_PURE = new_definition
 `lh_pure (s:A lh_note->bool) <=> !t. t IN s ==> lh_clean t`;;

let LH_INPUT_NOTES = new_definition
 `lh_input_notes (s:A lh_note->bool) = lh_pack_notes (IMAGE (\t. 0,t) s)`;;

let LH_INPUT_CLEAN = prove
 (`!u:A lh_note->bool. FINITE u ==> (lh_clean (lh_input_notes u) <=> lh_pure u)`,
  SIMP_TAC[LH_INPUT_NOTES; LH_NOTES_FINITE; FINITE_IMAGE; FORALL_IN_IMAGE; LH_PURE]);;

let LH_INPUT_NOTES_EQ = prove
 (`!u v:A lh_note->bool.
    FINITE u /\ FINITE v ==> (lh_input_notes u = lh_input_notes v <=> u = v)`,
  SIMP_TAC[LH_INPUT_NOTES; LH_PACK_NOTES_EQ; FINITE_IMAGE] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_IMAGE; PAIR_EQ] THEN
  MESON_TAC[]);;

(* N is the predicate selecting just numerical and Boolean values. *)
let LH_MASK = new_definition
 `lh_mask (N:A->bool) x (s:A lh_note->bool) = if N x then {} else s`;;

let LH_ADMISSIBLE = new_definition
 `lh_admissible (N:A->bool) x (s:A lh_note->bool) <=> (N x ==> s = {})`;;

let LH_MASK_LAWS = prove
 (`!N:A->bool x s. lh_admissible N x (lh_mask N x s) /\
    (lh_admissible N x s ==> lh_mask N x s = s) /\
    (lh_pure s ==> lh_pure (lh_mask N x s))`,
  REWRITE_TAC[LH_MASK; LH_ADMISSIBLE; LH_PURE] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[NOT_IN_EMPTY]);;

let LH_ASK = new_definition
 `lh_ask (s:A lh_note->bool) x u =
    {t | ?f. FINITE f /\ f SUBSET u /\ lh_request x (lh_input_notes f) t IN s}`;;

let LH_TABULATE = new_definition
 `lh_tabulate (N:A->bool) d b =
    {z | ?x f t. x IN d /\ FINITE f /\ lh_admissible N x f /\ t IN b x f /\
                 z = lh_request x (lh_input_notes f) t}`;;

let LH_PRODUCT_NOTES = new_definition
 `lh_product_notes (a:A) d b =
    lh_domain a INSERT {z | ?x t. x IN d /\ t IN b x /\ z = lh_response x t}`;;

let LH_SLICE = new_definition
 `lh_slice (s:num#B->bool) i = {t | (i,t) IN s}`;;

let LH_BUILD_NOTES = new_definition
 `lh_build_notes j (xs:A list) s =
    {z | ?u. FINITE u /\ u SUBSET s /\ z = lh_built j xs (lh_pack_notes u)}`;;

let LH_SELECT_NOTES = new_definition
 `lh_select_notes j i (s:A lh_note->bool) =
    {t | ?xs u. FINITE u /\ lh_built j xs (lh_pack_notes u) IN s /\ (i,t) IN u}`;;

let LH_READ_NOTES = new_definition
 `lh_read_notes j (s:A lh_note->bool) (b:A list->(num#A lh_note->bool)->A lh_note->bool) =
    {t | ?xs u. FINITE u /\ lh_built j xs (lh_pack_notes u) IN s /\ t IN b xs u}`;;
