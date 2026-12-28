(* One history, in declaration order:
     axiom P : Prop
     def Q : Prop := P
     opaque R : Prop := Q
     theorem idProof : (forall P : Prop, P -> P) := fun P p => p
   P is chosen false in the example realization. No proof of P is
   postulated. All declarations here have empty universe argument lists. *)
let LH_DEMO_HISTORY = new_definition
 `lh_demo_history =
    [(lh_ordinary 0 0 (lh_sort_tm lh_zero) lh_postulate,[]:(num->num)list);
     (lh_ordinary 1 0 (lh_sort_tm lh_zero) (lh_open_def (lh_const_tm 0 [])),[]);
     (lh_ordinary 2 0 (lh_sort_tm lh_zero) (lh_opaque_def (lh_const_tm 1 [])),[]);
     (lh_ordinary 3 0 lh_identity_ty (lh_theorem lh_identity_tm),[])]`;;

let LH_DEMO_ENV = new_definition
 `lh_demo_env =
    [lh_sig 0 0 (lh_sort_tm lh_zero); lh_checked 0 [];
     lh_sig 1 0 (lh_sort_tm lh_zero); lh_delta 1 0 (lh_const_tm 0 []); lh_checked 1 [];
     lh_sig 2 0 (lh_sort_tm lh_zero); lh_checked 2 [];
     lh_sig 3 0 lh_identity_ty; lh_checked 3 []]`;;

let LH_ORDINARY_CONS = prove
 (`!catalog r cap e c n a b ds out.
    lh_ordinary_ok e r cap c n a b /\
    lh_history catalog r cap
      (APPEND e (lh_permit r (CONS (lh_sig c n a) (lh_public_body c n b)))) ds out
    ==> lh_history catalog r cap e (CONS (lh_ordinary c n a b,[]) ds) out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_HISTORY; FST; SND] THEN
  EXISTS_TAC `APPEND e (lh_permit r (CONS (lh_sig c n a) (lh_public_body c n b)))` THEN
  ASM_REWRITE_TAC[LH_EXTEND] THEN EXISTS_TAC `CONS (lh_sig c n a) (lh_public_body c n b)` THEN
  ASM_REWRITE_TAC[LH_TRANSACTION; ALL; LH_PERMIT; LH_CONCAT_MAP; ITLIST; APPEND_NIL]);;

let LH_FRESH_ONE = prove
 (`!e c. lh_fresh e [c] <=> !n a. ~MEM (lh_sig c n a) e`,
  REWRITE_TAC[LH_FRESH; PAIRWISE; ALL; MEM] THEN MESON_TAC[]);;

let lh_demo_simp () =
  [LH_PUBLIC_BODY; LH_BODY_OK; LH_HAS; LH_FRESH_ONE; PAIRWISE; MEM; ALL;
   LH_PERMIT; LH_GRANTS; LH_GRANT; LH_FORMALS; list_of_seq; ITLIST;
   APPEND; MAP; injectivity "lh_item"; distinctness "lh_item"; ARITH];;

let LH_DEMO_ADMITTED = prove
 (`!catalog r. lh_admitted catalog r 1 lh_demo_history lh_demo_env`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_ADMITTED; LH_DEMO_HISTORY] THEN
  REPLICATE_TAC 3
    (MATCH_MP_TAC LH_ORDINARY_CONS THEN CONJ_TAC THENL
      [REWRITE_TAC (LH_ORDINARY_OK::lh_demo_simp ()) THEN
       REPEAT CONJ_TAC THEN
       (MATCH_MP_TAC LH_PROP_CONST THEN REWRITE_TAC[MEM] ORELSE
        (REWRITE_TAC[LH_FORM; LH_TYPE_EQ] THEN EXISTS_TAC `lh_succ lh_zero` THEN
         REWRITE_TAC[LH_LEVAL; ARITH; LH_PROP_EMPTY]));
       REWRITE_TAC (lh_demo_simp ())]) THEN
  MATCH_MP_TAC LH_ORDINARY_CONS THEN
  REWRITE_TAC (LH_HISTORY::LH_DEMO_ENV::LH_ORDINARY_OK::LH_IDENTITY_PROP::
               LH_IDENTITY_ONE::lh_demo_simp ()) THEN
  REWRITE_TAC[LH_FORM; LH_TYPE_EQ] THEN EXISTS_TAC `lh_zero` THEN
  REWRITE_TAC[LH_LEVAL; ARITH; LH_IDENTITY_PROP]);;

let LH_DEMO_TABLE = new_definition
 `lh_demo_table (k:num->A->bool) z (xs:A list) =
    if z = lh_global 3 [] then lh_star k else lh_bot k`;;

let LH_IDENTITY_STAR = prove
 (`!k:num->A->bool w r d. oc_sizes k ==>
    lh_eval k w r d lh_identity_tm = lh_star k /\
    lh_star k IN lh_el k (lh_eval k w r d lh_identity_ty)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `lh_eval (k:num->A->bool) w r d lh_identity_ty IN lh_class k 0` MP_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`[]:lh_item list`;
      `0`;`r:num->num`;`1`;`[]:lh_entry list`;`lh_identity_ty`;`lh_identity_ty`;
      `lh_sort_tm lh_zero`] LH_RELATIVE) THEN
    ASM_SIMP_TAC[LH_EMPTY_REALIZATION; LH_IDENTITY_PROP; LH_HOLDS; LH_FITS_EMPTY;
                 LH_SAT; LH_EVAL; LH_LEVAL; LH_EL_POINTS];
    REWRITE_TAC[LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT; NOT_IN_EMPTY] THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r:num->num`;`d:num->A`]
                   LH_IDENTITY_VALUE) THEN
    ASM_MESON_TAC[LH_EL_POINTS; NOT_IN_EMPTY; IN_SING]]);;

let LH_DEMO_REALIZATION = prove
 (`!k:num->A->bool r. oc_sizes k ==> lh_realization k (lh_demo_table k) lh_demo_env 0 r 1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_ORDINARY_REALIZATION THEN
  REWRITE_TAC[LH_ORDINARY_ENV; LH_VALUES; LH_DEMO_ENV; MEM;
              distinctness "lh_item"; injectivity "lh_item"] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_MEETS; LH_DEMO_TABLE; LH_EVAL; LH_SYMBOL_INJ; MAP;
                  ARITH; LH_LEVAL] THEN
  ASM_SIMP_TAC[LH_EL_POINTS; LH_CLASS_ZERO; LH_TRUTHS; IN_INSERT; LH_IDENTITY_STAR] THEN ASM_MESON_TAC[ARITH_RULE `~(3 = 1)`]);;

let LH_DEMO_PUBLISHED = prove
 (`(!c n b. MEM (lh_delta c n b) lh_demo_env <=>
       c = 1 /\ n = 0 /\ b = lh_const_tm 0 []) /\
    MEM (lh_sig 2 0 (lh_sort_tm lh_zero)) lh_demo_env /\
    MEM (lh_sig 3 0 lh_identity_ty) lh_demo_env`,
  REWRITE_TAC[LH_DEMO_ENV; MEM; distinctness "lh_item"; injectivity "lh_item"]);;

let LH_DEMO_CONTEXT = prove
 (`!catalog r. lh_source catalog lh_demo_history lh_demo_env 0 r 1
                   (lh_ctx [lh_assume (lh_const_tm 0 [])])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_SOURCE; LH_DEMO_ADMITTED] THEN
  SUBGOAL_THEN `[lh_assume (lh_const_tm 0 [])] = lh_ext [] (lh_const_tm 0 [])`
    SUBST1_TAC THENL [REWRITE_TAC[LH_EXT; APPEND]; ALL_TAC] THEN
  MATCH_MP_TAC LH_ADD_ASSUMPTION THEN EXISTS_TAC `lh_zero` THEN
  REWRITE_TAC[LH_LEVAL; ARITH] THEN MATCH_MP_TAC LH_PROP_CONST THEN
  REWRITE_TAC[LH_DEMO_ENV; MEM]);;

let LH_DEMO_UNINHABITED = prove
 (`!k:num->A->bool r. oc_sizes k
    ==> ~(?d. lh_fits k (lh_demo_table k) r [lh_assume (lh_const_tm 0 [])] d)`,
  REWRITE_TAC[LH_FITS; NOT_EXISTS_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`0`;`lh_assume (lh_const_tm 0 [])`]) THEN
  ASM_SIMP_TAC[LH_LOCAL; LENGTH; REVERSE; APPEND; EL; HD; LH_EMAP; LH_WEAKEN; LH_RENAME;
               LH_ENTRY_SAT; LH_EVAL; LH_DEMO_TABLE; LH_SYMBOL_INJ; MAP; ARITH;
               LH_EL_POINTS; NOT_IN_EMPTY]);;

let LH_DEMO_DELTA = prove
 (`!catalog r. lh_source catalog lh_demo_history lh_demo_env 0 r 1
      (lh_eq [] (lh_const_tm 1 []) (lh_const_tm 0 []) (lh_sort_tm lh_zero))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_SOURCE; LH_DEMO_ADMITTED] THEN
  lh_example_rule_tac `[lh_ctx []]` THEN REPLICATE_TAC 3 DISJ2_TAC THEN DISJ1_TAC THEN
  REWRITE_TAC[LH_PRINCIPAL] THEN DISJ1_TAC THEN
  REWRITE_TAC[LH_UNFOLD] THEN REPLICATE_TAC 3 DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`1`;`0`;`[]:lh_level list`;`lh_const_tm 0 []`] THEN
  REWRITE_TAC[LH_DEMO_ENV; MEM; LH_DECL; LH_INSTANCE_OK; LH_INST; LH_MAP_LEVELS; MAP] THEN
  MAP_EVERY EXISTS_TAC [`0`;`lh_sort_tm lh_zero`] THEN
  REWRITE_TAC[MEM; LH_ARGUMENTS; ALL; LENGTH; LH_LSUB; LH_MAP_LEVELS]);;

let LH_DEMO_SEALED = prove
 (`!m r cap p g c us y a. c = 2 \/ c = 3
    ==> ~lh_unfold lh_demo_env m r cap p g (lh_const_tm c us) y a`,
  REWRITE_TAC[LH_UNFOLD; LH_TERM_DISTINCT; LH_TERM_INJ; LH_DEMO_PUBLISHED] THEN
  MESON_TAC[ARITH_RULE `~(1 = 2) /\ ~(1 = 3)`]);;

let LH_DEMO_APPLICATION = prove
 (`!k:num->A->bool r d. oc_sizes k ==>
     lh_eval k (lh_demo_table k) r d (lh_const_tm 1 []) =
     lh_eval k (lh_demo_table k) r d (lh_const_tm 0 []) /\
     lh_eval k (lh_demo_table k) r d (lh_const_tm 1 []) IN
       lh_el k (lh_eval k (lh_demo_table k) r d (lh_sort_tm lh_zero))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_SOURCE_SOUND THEN
  MAP_EVERY EXISTS_TAC [`\e:lh_item list k:lh_role c:num t:lh_term. F`;
    `lh_demo_history`;`lh_demo_env`;`0`;`1`;`[]:lh_entry list`] THEN
  ASM_SIMP_TAC[LH_DEMO_REALIZATION; LH_DEMO_DELTA; LH_FITS_EMPTY]);;
