(* Retain the equation before hiding the node function under the
   existential quantifiers of lh_installed_peers. *)
let LH_DIRECT_PUBLIC_NODE = prove
 (`!k:num->A->bool h v d r vs tab cs rows result s f i z j js a xs.
    let b = lh_original_label k h r vs in
    let sys = lh_direct_rules k h v d b tab cs rows (lh_row_index vs) result (lh_row_tag vs) in
    lh_direct_ready k h v d b tab cs rows /\ lh_applicable sys (s,f) /\
    lh_row_at vs i z j /\ lh_row_number k s = z /\
    lh_out sys (s,f) = ((i,js),a) /\ lh_stored k v d rows s f F = xs
    ==> lh_public_node k a (lh_name (lh_owner (EL i vs))) j xs`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_DIRECT_FIELDS o CONJ th)) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE (LAND_CONV o RATOR_CONV) [LH_OUT] o
    REWRITE_RULE[LH_DIRECT_RULES; LH_COMPACT_RULES; LH_SHAPE_RULES]) THEN
  REWRITE_TAC[PAIR_EQ; LH_DIRECT_NODE; LH_KIND_PAIR; APPEND] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_DIRECT_READY]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_ROW_AT]) THEN
  REWRITE_TAC[LH_PUBLIC_NODE] THEN
  MAP_EVERY EXISTS_TAC [`MAP (lh_leval r) (lh_levels (EL i vs))`; `0`; `h:num`;
    `lh_sequence (k:num->A->bool) h v d (lh_original_label k h r vs) tab (i,js)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LH_STAGE_VALID THEN EXISTS_TAC `h:num` THEN ASM_SIMP_TAC[LH_SEQUENCE_PACK];
    ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) && rhs(concl th) = `a:A`)) THEN
    ASM_REWRITE_TAC[LH_ROW_TAG; LH_ORIGINAL_LABEL] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

let LH_PRED_PUBLIC_STAR = prove
 (`!k:num->A->bool v d cs rows owner result s f i js a.
    lh_out (lh_pred_rules k v d cs rows owner result) (s,f) = ((i,js),a)
    ==> a = lh_star k`,
  REWRITE_TAC[LH_PRED_RULES; LH_COMPACT_RULES; LH_SHAPE_RULES; LH_OUT; PAIR_EQ] THEN MESON_TAC[]);;

(* Keep the public owner list separate from the signature and table
   used to evaluate a later call. The fields may use fresh symbols. *)
let LH_INSTALLED_NODES = new_definition
 `lh_installed_nodes (k:num->A->bool) w public e m r cap <=>
    !f j us qs xs d b.
      let c = EL j (lh_ctors f) in
      let E = lh_eval k w r d in
      let a = E (lh_call (lh_cname c) us (APPEND qs xs)) in
      lh_listed public f /\ j < LENGTH (lh_ctors f) /\
      LENGTH qs = LENGTH (lh_pars f) /\ LENGTH xs = LENGTH (lh_fields c) /\
      lh_supplied_prefix k w e m r cap d (lh_cname c) us (APPEND qs xs) b
      ==> if lh_leval r (lh_lsub (lh_actuals us) (lh_height f)) = 0
          then a = lh_star k
          else lh_public_node k a (lh_name f) j (MAP E xs)`;;

let LH_ARGUMENT_COUNT = prove
 (`!es p g acc xs ys. lh_arg_eq p g acc es xs ys ==> LENGTH xs = LENGTH es`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_ARG_EQ] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[LENGTH] THEN ASM_MESON_TAC[]);;

let LH_REGISTERED_VIEW = prove
 (`!l cap n v vs peers rows i.
    lh_program lh_catalog cap [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\ i < LENGTH vs
    ==> lh_nominal (lh_record_run [] l) (EL i vs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_register (lh_record_run [] l)` MP_TAC THENL
   [MATCH_MP_TAC LH_PROGRAM_REGISTER THEN MAP_EVERY EXISTS_TAC [`lh_catalog`; `cap:num`] THEN
    REWRITE_TAC[LH_REGISTER; LH_LISTED; MEM] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LH_REGISTER; GSYM ALL_MEM] THEN ASM_MESON_TAC[MEM_EL]]);;

let LH_INSTALLED_ROW = prove
 (`!k:num->A->bool w l bound e m r cap n v vs peers rows i z j us qs xs d b.
    let E = lh_eval k w r d and f = lh_owner (EL i vs) and c = lh_row_ctor vs z in
    let a = E (lh_call (lh_cname c) us (APPEND qs xs)) in
    lh_program lh_catalog bound [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\ lh_row_at vs i z j /\
    lh_installed_nodes k w (lh_record_run [] l) e m r cap /\
    LENGTH qs = LENGTH (lh_pars f) /\ LENGTH xs = LENGTH (lh_fields c) /\
    lh_supplied_prefix k w e m r cap d (lh_cname c) us (APPEND qs xs) b
    ==> if lh_leval r (lh_lsub (lh_actuals us) (lh_height f)) = 0
        then a = lh_star k
        else lh_public_node k a (lh_name f) j (MAP E xs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_nominal (lh_record_run [] l) (EL i vs)`
    (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[LH_NOMINAL]) THENL
   [ASM_MESON_TAC[LH_REGISTERED_VIEW; LH_ROW_BOUNDS]; ALL_TAC] THEN
  MP_TAC(SPECL [`l:(lh_tx#lh_item list#(lh_item list)list)list`; `bound:num`;
    `n:num`; `v:lh_level`; `vs:lh_view list`; `peers:num list`; `rows:lh_term list`;
    `i:num`; `z:num`; `j:num`] (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_HISTORY_DIMENSIONS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`lh_owner (EL i vs)`; `j:num`; `us:lh_level list`;
    `qs:lh_term list`; `xs:lh_term list`; `d:num->A`; `b:lh_term`] o
    REWRITE_RULE[LET_DEF; LET_END_DEF] o GEN_REWRITE_RULE I [LH_INSTALLED_NODES]) THEN
  REWRITE_TAC[GSYM (ASSUME `lh_cname (lh_row_ctor vs z) =
    lh_cname (EL j (lh_ctors (lh_owner (EL i vs))))`);
    GSYM (ASSUME `LENGTH (lh_fields (lh_row_ctor vs z)) =
      LENGTH (lh_fields (EL j (lh_ctors (lh_owner (EL i vs)))))`)] THEN
  ASM_REWRITE_TAC[]);;

(* The conclusion concerns the constructor major a', even when a is
   reconstructed. The source permits the two to differ. *)
let LH_SITE_NODE = prove
 (`!k:num->A->bool w e m r cap g d p l bound x y t n v vs peers rows
    i z j us ps ls js a view c subst levels qs xs a' carrier ra ca b out.
    let E = lh_eval k w r d in
    oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
    (!z. p z ==> lh_derives e m r cap z) /\
    lh_program lh_catalog bound [] l /\
    MEM (lh_group n v vs peers rows) (lh_record_run [] l) /\
    lh_installed_nodes k w (lh_record_run [] l) e m r cap /\
    lh_site e m r cap p g x y t n v vs peers rows i z j us ps ls js a view c
      subst levels qs xs a' carrier ra ca b out
    ==> if lh_dispatch_height (MAP (lh_leval r) us) view = 0
        then E a' = lh_star k
        else lh_public_node k (E a') (lh_name (lh_owner view)) j (MAP E xs)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [LH_SITE]) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[LH_TINST; LH_TMAP; LENGTH_MAP] o
    check (fun th -> lhs(concl th) = `LENGTH (qs:lh_term list)`) o MATCH_MP LH_ARGUMENT_COUNT) THEN
  SUBGOAL_THEN `lh_supplied_prefix (k:num->A->bool) w e m r cap d (lh_cname c) levels ca b`
    ASSUME_TAC THENL
   [MATCH_MP_TAC LH_TYPED_PREFIX_VALUES THEN
    MAP_EVERY EXISTS_TAC [`p:lh_goal->bool`; `g:lh_entry list`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (SPEC `r:num->num` LH_DISPATCH_HEIGHT_AT) o
    REWRITE_RULE[ASSUME `subst = lh_actuals us`]) THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:num->A->bool`; `w:lh_symbol->A list->A`;
    `l:(lh_tx#lh_item list#(lh_item list)list)list`; `bound:num`; `e:lh_item list`;
    `m:num`; `r:num->num`; `cap:num`; `n:num`; `v:lh_level`; `vs:lh_view list`;
    `peers:num list`; `rows:lh_term list`; `i:num`; `z:num`; `j:num`; `levels:lh_level list`;
    `qs:lh_term list`; `xs:lh_term list`; `d:num->A`; `b:lh_term`]
    (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALLED_ROW)) THEN
  REWRITE_TAC[ASSUME `a' = lh_call (lh_cname c) levels ca`;
    GSYM (ASSUME `view = EL i (vs:lh_view list)`); GSYM (ASSUME `c = lh_row_ctor vs z`);
    GSYM (ASSUME `ca = APPEND (qs:lh_term list) xs`)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]]);;
