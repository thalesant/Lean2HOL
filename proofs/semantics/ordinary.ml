(* No use-specific contract remains when the public vocabulary only
   contains ordinary signatures, optional bodies and checked keys. *)
let LH_ORDINARY_ENV = new_definition
 `lh_ordinary_env e <=>
     (!n fs nr. ~MEM (lh_block n fs nr) e) /\
     (!n v vs peers rows. ~MEM (lh_group n v vs peers rows) e) /\
     (!k c. ~MEM (lh_roleof k c) e)`;;

let LH_NO_FIELD_PREMISE = prove
 (`!k:num->A->bool w r p. lh_premises k w r (\g f x h i a. F) p
    ==> !g f x h i a. ~p (lh_field g f x h i a)`,
  REWRITE_TAC[LH_PREMISES] THEN MESON_TAC[LH_MEANING]);;

let LH_NO_FIELDS = prove
 (`!k:num->A->bool w e m r cap. lh_ordinary_env e
    ==> lh_field_contract k w e m r cap (\g f x h i a. F)`,
  REWRITE_TAC[LH_ORDINARY_ENV; LH_FIELD_CONTRACT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP LH_NO_FIELD_PREMISE) MP_TAC) THEN
  ASM_REWRITE_TAC[LH_TRAVERSE; LH_LEGAL; LH_SINGLE]);;

let LH_NO_ROWS = prove
 (`!k:num->A->bool w e m r cap q. lh_ordinary_env e
    ==> lh_block_laws k w e m r cap q`,
  REWRITE_TAC[LH_ORDINARY_ENV; LH_BLOCK_LAWS; LH_PROJ_BETA; LH_STRUCT_ETA;
              LH_SINGLE; LH_IOTA; LH_PEER_AT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let LH_NO_PRIMITIVES = prove
 (`!k:num->A->bool w e m r cap q. lh_ordinary_env e
    ==> lh_primitive_laws k w e m r cap q`,
  REWRITE_TAC[LH_ORDINARY_ENV; LH_PRIMITIVE_LAWS; LH_LITERAL; LH_NUMERIC;
              LH_QUOT_BETA; LH_QMAJOR; LH_PRESENT; LH_NAT_ROLES; ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let LH_ORDINARY_REALIZATION = prove
 (`!k:num->A->bool w e m r cap.
    lh_ordinary_env e /\ lh_values k w r e ==> lh_realization k w e m r cap`,
  REWRITE_TAC[LH_REALIZATION; LH_MEETS; LH_STABLE; LH_SCHEMES] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `\g:lh_entry list f:num x:lh_term h:lh_level i:num a:lh_term. F` THEN
  ASM_SIMP_TAC[LH_NO_FIELDS; LH_NO_ROWS; LH_NO_PRIMITIVES]);;

let LH_EMPTY_REALIZATION = prove
 (`!k:num->A->bool w m r cap. lh_realization k w [] m r cap`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC LH_ORDINARY_REALIZATION THEN
  REWRITE_TAC[LH_ORDINARY_ENV; LH_VALUES; MEM]);;

let LH_OPAQUE_NO_DELTA = prove
 (`!catalog e r cap c n a b more out i j u.
    lh_extend catalog r cap e (lh_ordinary c n a (lh_opaque_def b)) more out
    ==> (MEM (lh_delta i j u) out <=> MEM (lh_delta i j u) e)`,
  REWRITE_TAC[LH_EXTEND; ALL; LH_TRANSACTION; LH_PUBLIC_BODY; APPEND_LCANCEL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MEM_APPEND; MEM; LH_CONCAT_MAP; ITLIST; LH_GRANTS; LH_GRANT;
                  distinctness "lh_item"; APPEND] THEN
  SPEC_TAC(`more:(num->num)list`,`more:(num->num)list`) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST; APPEND; MEM; distinctness "lh_item"]);;

(* Instantiate a new key without changing earlier choices. The axiom
   case needs an explicit inhabitant. For definitions relative soundness
   supplies it by evaluating the closed body in the predecessor. *)
let LH_PUT = new_definition
 `lh_put (w:lh_symbol->A list->A) z x y = if y = z then (\args. x:A) else w y`;;

let LH_PUT_AGREES = prove
 (`!w:lh_symbol->A list->A s z x. ~(z IN s) ==> lh_agrees s w (lh_put w z x)`,
  REWRITE_TAC[LH_AGREES; LH_PUT] THEN MESON_TAC[]);;

let LH_INSTALL_VALUE = prove
 (`!k:num->A->bool w r s js c ns a x.
    lh_signature k w r js /\ ALL (lh_supported s r) js /\
    ~(lh_global c ns IN s) /\ lh_reads s (lh_from_list ns) a /\
    (!d. x IN lh_el k (lh_eval k w (lh_from_list ns) d a))
    ==> lh_signature k (lh_put w (lh_global c ns) x) r
                     (APPEND js [lh_value_req c ns a])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;
     `lh_put (w:lh_symbol->A list->A) (lh_global c ns) x`;`s:lh_symbol->bool`;
     `r:num->num`;`js:lh_request list`;`[lh_value_req c ns a]`] LH_EXTENSION) THEN
  ASM_SIMP_TAC[LH_PUT_AGREES] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LH_SIGNATURE; ALL; LH_MEETS] THEN
  SUBGOAL_THEN `lh_put (w:lh_symbol->A list->A) (lh_global c ns) x
                       (lh_global c ns) [] = x` SUBST1_TAC THENL
   [REWRITE_TAC[LH_PUT]; ASM_MESON_TAC[LH_EVAL_AGREE; LH_PUT_AGREES]]);;

let LH_BODY_VALUE = prove
 (`!k:num->A->bool w e m r cap b a d.
     oc_sizes k /\ lh_realization k w e m r cap /\
     lh_derives e m r cap (lh_eq [] b b a)
     ==> !u. lh_eval k w r d b = lh_eval k w r u b /\
             lh_eval k w r d b IN lh_el k (lh_eval k w r u a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_scope 0 b` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LH_EQ_SUPPORT) THEN
    SIMP_TAC[ALL; LH_SCOPED; LENGTH]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_holds (k:num->A->bool) w r [] b b a` MP_TAC THENL
   [ASM_MESON_TAC[LH_RELATIVE];
    REWRITE_TAC[LH_HOLDS; LH_SAT; LH_FITS_EMPTY] THEN ASM_MESON_TAC[LH_EVAL_CLOSED]]);;

let LH_BODY_ENTRIES = new_definition
 `lh_body_entries publish c ns a b =
    CONS (lh_value_req c ns a) (if publish then [lh_delta_req c ns a b] else [])`;;

let LH_INSTALL_BODY = prove
 (`!k:num->A->bool w e m cap s js c ns a b d publish.
    oc_sizes k /\ lh_realization k w e m (lh_from_list ns) cap /\
    lh_derives e m (lh_from_list ns) cap (lh_eq [] b b a) /\
    lh_signature k w (lh_from_list ns) js /\ ALL (lh_supported s (lh_from_list ns)) js /\
    ~(lh_global c ns IN s) /\ lh_reads s (lh_from_list ns) a /\
    lh_reads s (lh_from_list ns) b
    ==> lh_signature k (lh_put w (lh_global c ns) (lh_eval k w (lh_from_list ns) d b))
          (lh_from_list ns) (APPEND js (lh_body_entries publish c ns a b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `r = lh_from_list ns` THEN
  ABBREV_TAC `x = lh_eval (k:num->A->bool) w r d b` THEN
  ABBREV_TAC `v = lh_put (w:lh_symbol->A list->A) (lh_global c ns) x` THEN
  SUBGOAL_THEN `lh_agrees s (w:lh_symbol->A list->A) v` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN ASM_SIMP_TAC[LH_PUT_AGREES]; ALL_TAC] THEN
  SUBGOAL_THEN `(v:lh_symbol->A list->A) (lh_global c ns) [] = x` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[LH_PUT]; ALL_TAC] THEN
  SUBGOAL_THEN `!u. x = lh_eval (k:num->A->bool) w r u b /\
                      x IN lh_el k (lh_eval k w r u a)` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_MESON_TAC[LH_BODY_VALUE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`v:lh_symbol->A list->A`;
     `s:lh_symbol->bool`;`r:num->num`;`js:lh_request list`;
     `lh_body_entries publish c ns a b`] LH_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LH_SIGNATURE; LH_BODY_ENTRIES; ALL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL; LH_MEETS] THEN
  ASM_MESON_TAC[LH_EVAL_AGREE]);;
