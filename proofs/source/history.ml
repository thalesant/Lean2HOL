(* A history retains sealed proofs and bodies, the expansion trace,
   classifications, and the submitted signatures and rows. Only the
   public transaction result is visible to the next step. *)
let LH_BODY_INDUCT,LH_BODY_RECURSION = define_type
 "lh_body = lh_postulate | lh_open_def lh_term | lh_opaque_def lh_term | lh_theorem lh_term";;

let LH_TX_INDUCT,LH_TX_RECURSION = define_type
 "lh_tx = lh_ordinary num num lh_term lh_body | lh_inductives num (lh_family list) (lh_instance list) (lh_hit list) (lh_family list) (lh_view list) (lh_pack list) | lh_designation (lh_role list) (num list) | lh_builtin lh_role num num lh_term lh_body";;

let LH_BODY_OK = new_recursive_definition LH_BODY_RECURSION
 `(!p a. lh_body_ok p a lh_postulate <=> T) /\
  (!p a b. lh_body_ok p a (lh_open_def b) <=> lh_has p [] b a) /\
  (!p a b. lh_body_ok p a (lh_opaque_def b) <=> lh_has p [] b a) /\
  (!p a b. lh_body_ok p a (lh_theorem b) <=>
      lh_has p [] a (lh_sort_tm lh_zero) /\ lh_has p [] b a)`;;

let LH_PUBLIC_BODY = new_recursive_definition LH_BODY_RECURSION
 `(!c n. lh_public_body c n lh_postulate = []) /\
  (!c n b. lh_public_body c n (lh_open_def b) = [lh_delta c n b]) /\
  (!c n b. lh_public_body c n (lh_opaque_def b) = []) /\
  (!c n b. lh_public_body c n (lh_theorem b) = [])`;;

let LH_ORDINARY_OK = new_definition
 `lh_ordinary_ok e r cap c n a b <=>
    lh_fresh e [c] /\ lh_form r cap (lh_derives e n r cap) [] a /\
    lh_body_ok (lh_derives e n r cap) a b`;;

(* catalog identifies the designated transparent arithmetic bodies and
   their predecessors. It cannot add an equation or a primitive role.
   The compatibility theorem for the pinned catalog belongs to stage 13. *)
let LH_TRANSACTION = new_recursive_definition LH_TX_RECURSION
 `(!catalog e r cap c n a b out.
    lh_transaction catalog e r cap (lh_ordinary c n a b) out <=>
      lh_ordinary_ok e r cap c n a b /\
      out = APPEND e (CONS (lh_sig c n a) (lh_public_body c n b))) /\
  (!catalog e r cap n fs ks hits wide vs packs out.
    lh_transaction catalog e r cap (lh_inductives n fs ks hits wide vs packs) out <=>
      lh_install e n r cap fs ks hits wide vs packs out) /\
  (!catalog e r cap ks cs out.
    lh_transaction catalog e r cap (lh_designation ks cs) out <=>
      lh_designate e ks cs out) /\
  (!catalog e r cap k c n a b out.
    lh_transaction catalog e r cap (lh_builtin k c n a b) out <=>
      lh_ordinary_ok e r cap c n a b /\ lh_prim_scheme e k n a /\
      (!i. ~MEM (lh_roleof k i) e) /\
      (b = lh_postulate \/ ?t. b = lh_open_def t /\ MEM k lh_ops /\ catalog e k c t) /\
      out = APPEND e (CONS (lh_sig c n a) (CONS (lh_roleof k c) (lh_public_body c n b))))`;;

(* Each declaration has its own formal parameters. The finite assignment
   list supplies further instances demanded by this claim. All checks
   see the very same predecessor. Only successful instances get keys. *)
let LH_EXTEND = new_definition
 `lh_extend catalog r cap e tx more out <=>
    ?items. ALL (\s. lh_transaction catalog e s cap tx (APPEND e items))
                (CONS r more) /\
            out = APPEND e (APPEND items
                    (lh_concat_map (\s. lh_grants s items) (CONS r more)))`;;

let LH_HISTORY = new_recursive_definition list_RECURSION
 `(!catalog r cap e out. lh_history catalog r cap e [] out <=> out = e) /\
  (!catalog r cap e d ds out. lh_history catalog r cap e (CONS d ds) out <=>
    ?mid. lh_extend catalog r cap e (FST d) (SND d) mid /\
          lh_history catalog r cap mid ds out)`;;

let LH_ADMITTED = new_definition
 `lh_admitted catalog r cap ds e <=> lh_history catalog r cap [] ds e`;;

let LH_SOURCE = new_definition
 `lh_source catalog ds e m r cap z <=>
    lh_admitted catalog r cap ds e /\ lh_derives e m r cap z`;;

let LH_HISTORY_APPEND = prove
 (`!xs ys catalog r cap e out.
      lh_history catalog r cap e (APPEND xs ys) out <=>
      ?mid. lh_history catalog r cap e xs mid /\ lh_history catalog r cap mid ys out`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; LH_HISTORY] THEN MESON_TAC[]);;

let LH_HISTORY_PREFIX = prove
 (`!ds catalog r cap e out. lh_history catalog r cap e ds out
      ==> ?rest. out = APPEND e rest`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_HISTORY] THENL
   [MESON_TAC[APPEND_NIL];
    REWRITE_TAC[LH_EXTEND] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC_ALL) THEN ASM_MESON_TAC[APPEND_ASSOC]]);;

let LH_SEALED = prove
 (`!c n b. lh_public_body c n (lh_opaque_def b) = [] /\
           lh_public_body c n (lh_theorem b) = []`,
  REWRITE_TAC[LH_PUBLIC_BODY]);;
