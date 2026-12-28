(* An observer may use an older transparent definition in a later caller. *)
let LH_RETAINED_DEFINITIONS = prove
 (`!k:num->A->bool raw limit xs e w u m r cap g c us a j b.
    lh_history_inv k raw limit xs e w /\ lh_agrees (lh_vocab e) w u /\
    lh_decl e m r cap c us a /\ MEM (lh_delta c j b) e
    ==> lh_scope 0 b /\ lh_uscope j b /\
        lh_reads (lh_vocab e) (lh_from_list (MAP (lh_leval r) us)) b /\
        lh_holds k u r g (lh_const_tm c us) (lh_inst (lh_actuals us) b) a`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o MATCH_MP LH_HISTORY_INV_ELIM) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `lh_live (k:num->A->bool) e u` MP_TAC THENL
   [ASM_MESON_TAC[LH_LIVE_AGREE];REWRITE_TAC[LH_LIVE;LH_REALIZATION] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `lh_holds (k:num->A->bool) u r g (lh_const_tm c us)
                       (lh_inst (lh_actuals us) b) a` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_DELTA_SOUND THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`cap:num`;`j:num`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];ASM_REWRITE_TAC[]] THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_NOTE_SUPPORT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_MESON_TAC[]);;

let LH_HISTORY_SCHEMES = prove
 (`!k:num->A->bool raw cap xs e w u m r b.
    lh_history_inv k raw cap xs e w /\ lh_agrees (lh_vocab e) w u
    ==> lh_live k e u /\ ?q. lh_schemes k u e m r b q`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o el 5 o CONJUNCTS o MATCH_MP LH_HISTORY_INV_ELIM) ASSUME_TAC) THEN
  DISCH_THEN(fun p -> CONJ_TAC THENL [ASM_MESON_TAC[p;LH_LIVE_AGREE]; MP_TAC p]) THEN
  REWRITE_TAC[LH_LIVE;LH_REALIZATION;LH_MEETS;LH_STABLE] THEN ASM_MESON_TAC[]);;

let LH_INSTALLED_BUILTINS = prove
 (`!k:num->A->bool raw cap xs e w u m r b.
    lh_history_inv k raw cap xs e w /\ lh_agrees (lh_vocab e) w u
    ==> lh_q_domains k u e m r b /\ lh_has_arithmetic k w e /\
        ?q. lh_schemes k u e m r b q /\ lh_primitive_laws k u e m r b q`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun p ->
    MP_TAC(MATCH_MP LH_HISTORY_SCHEMES p) THEN
    let facts = CONJUNCTS(MATCH_MP LH_HISTORY_INV_ELIM (CONJUNCT1 p)) in
    ASSUME_TAC(CONJUNCT2 p) THEN ASSUME_TAC(el 8 facts) THEN ASSUME_TAC(el 9 facts)) THEN
  ASM_MESON_TAC[LH_PRIOR_USES;LH_SCHEMES]);;

let LH_PRIOR_USE_TRANSPORT = prove
 (`!k:num->A->bool raw cap xs e w u m r b.
    lh_history_inv k raw cap xs e w /\ lh_agrees (lh_vocab e) w u
    ==> lh_installed_nodes k u e e m r b /\ lh_installed_peers k u e m r b /\
        lh_q_domains k u e m r b /\ lh_live k e u /\
        (!z. (lh_static e z \/ (lh_same_keys e z /\ ~MEM lh_templates z))
              ==> lh_installed_nodes k u e z m r b)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun p ->
    let facts = CONJUNCTS(MATCH_MP LH_HISTORY_INV_ELIM (CONJUNCT1 p)) in
    ASSUME_TAC(CONJUNCT2 p) THEN MAP_EVERY (fun i -> ASSUME_TAC(el i facts)) [5;6;8;11]) THEN
  ASM_MESON_TAC[LH_PRIOR_USES;LH_LIVE_AGREE;LH_TRANSPORT_NODES]);;

let LH_HISTORY_TERMINAL = prove
 (`!k:num->A->bool raw cap xs e w u out f.
    lh_history_inv k raw cap xs e w /\ lh_same_keys e out /\ lh_vocab e SUBSET lh_vocab out /\
    lh_agrees (lh_vocab e) w u /\ lh_listed e f
    ==> (!j. j < LENGTH (lh_ctors f) ==> lh_keeps_ctor k u out f j) /\
        (!i x. u (lh_projection (lh_name f) i) [x] = lh_select_field k i x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (fun p ->
    let facts = CONJUNCTS(MATCH_MP LH_HISTORY_INV_ELIM p) in
    MAP_EVERY (fun i -> ASSUME_TAC(el i facts)) [5;6;7]) STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC LH_EARLIER_CTOR THEN MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`e:lh_item list`] THEN
  ASM_MESON_TAC[LH_LIVE]);;

let LH_HISTORY_CONSTRUCTORS = prove
 (`!k:num->A->bool raw cap xs e w u m r b.
    lh_history_inv k raw cap xs e w /\ lh_agrees (lh_vocab e) w u
    ==> lh_ctor_data k u e /\ lh_record_cases k u e m r b /\ lh_projection_table k u e m r b /\
        lh_builds k u e m r b /\ lh_unique_single e m r b /\ lh_installed_nodes k u e e m r b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[LH_CTOR_DATA] THEN GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:num->A->bool`;`raw:lh_symbol->A`;`cap:num`;
      `xs:(lh_tx#lh_item list#(lh_item list)list)list`;`e:lh_item list`;
      `w:lh_symbol->A list->A`;`u:lh_symbol->A list->A`;`e:lh_item list`;`f:lh_family`]
       LH_HISTORY_TERMINAL) THEN ASM_REWRITE_TAC[LH_SAME_KEYS;SUBSET_REFL];
    MATCH_MP_TAC LH_CTOR_USES THEN EXISTS_TAC `w:lh_symbol->A list->A` THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP LH_HISTORY_INV_ELIM) THEN ASM_MESON_TAC[LH_LIVE]]);;

let LH_HISTORY_INSTALLED_NODES = prove
 (`!k:num->A->bool raw cap xs public y u f j n r l us a.
    lh_history_inv k raw cap xs public y /\ lh_agrees (lh_vocab public) y u /\
    lh_listed public f /\ j < LENGTH (lh_ctors f) /\
    lh_decl public n r l (lh_cname (EL j (lh_ctors f))) us a
    ==> lh_installed_nodes k u public public n r l /\
        ?w v e m b bound fs ps h c qs ds js.
        EL j (lh_ctors f) = lh_con c qs ds js /\
        lh_ctor_site k w v u e m b bound fs ps h f j c qs ds js /\
        LENGTH us = m /\ list_of_seq b m = MAP (lh_leval r) us /\
        a = lh_inst (lh_actuals us) (lh_con_type m f (lh_con c qs ds js)) /\
        u (lh_global c (list_of_seq b m)) [] =
          lh_constructor k v m b h f j (lh_con c qs ds js) /\
        (!t. lh_decl public n r l (lh_name f) us t ==>
             t = lh_inst (lh_actuals us) (lh_header f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q ->
    STRIP_ASSUME_TAC(SPECL [`n:num`;`r:num->num`;`l:num`]
       (MATCH_MP LH_HISTORY_CONSTRUCTORS (CONJ q p))))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_KEPT_CALL THEN
  FIRST_ASSUM(MP_TAC o el 5 o CONJUNCTS o MATCH_MP LH_HISTORY_INV_ELIM) THEN
  ASM_MESON_TAC[LH_LIVE;LH_PREPARED;LH_REGISTER;LH_CTOR_DATA]);;

let LH_HISTORY_DESIGNATION = prove
 (`!k:num->A->bool raw cap xs e w u i.
    let eqv = u (lh_global (lh_id_of e lh_r_identity) [i]) [] in
    let at_level = \a op. lh_app k (u (lh_global (lh_id_of e op) [i]) []) a in
    lh_history_inv k raw cap xs e w /\ lh_agrees (lh_vocab e) w u
    ==> lh_has_arithmetic k w e /\
        (lh_present e [lh_r_identity;lh_r_refl] /\
         MEM (lh_checked (lh_id_of e lh_r_identity) [i]) e
         ==> !a x z. a IN lh_class k i /\ x IN lh_el k a /\ z IN lh_el k a
             ==> lh_app k (lh_app k (lh_app k eqv a) x) z = lh_prp k (x = z)) /\
        (!a. lh_present e [lh_r_list;lh_r_nil;lh_r_cons] /\
         MEM (lh_checked (lh_id_of e lh_r_list) [i]) e /\ a IN lh_class k (SUC i)
         ==> lh_list_model k i a (lh_id_of e lh_r_list)
            (at_level a lh_r_list) (at_level a lh_r_nil) (at_level a lh_r_cons))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun p ->
    let facts = CONJUNCTS(MATCH_MP LH_HISTORY_INV_ELIM (CONJUNCT1 p)) in
    ASSUME_TAC(el 1 facts) THEN ASSUME_TAC(el 9 facts) THEN
    ASSUME_TAC(CONJUNCT1(SPECL [`0`;`\n:num. 0`;`0`] (MATCH_MP LH_HISTORY_CONSTRUCTORS p))) THEN
    SUBST_ALL_TAC(el 2 facts)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_IDENTITY);
    GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_HISTORY_LIST)] THEN
  EXISTS_TAC `cap:num` THEN ASM_REWRITE_TAC[]);;
