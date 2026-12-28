(* The three nonordinary branches are explicit parameters of this fold.
   They receive the previous environment and table and this record only.
   A postulate is always served from raw, never by a handler. *)
let LH_DECIDE = new_recursive_definition LH_TX_RECURSION
 `(!k:num->A->bool w raw items other c n a b.
      lh_decide k w raw items other (lh_ordinary c n a b) =
        lh_update k w raw c b items) /\
  (!k:num->A->bool w raw items other n fs ks hits wide vs packs.
      lh_decide k w raw items other (lh_inductives n fs ks hits wide vs packs) = other) /\
  (!k:num->A->bool w raw items other ks cs.
      lh_decide k w raw items other (lh_designation ks cs) = other) /\
  (!k:num->A->bool w raw items other op c n a b.
      lh_decide k w raw items other (lh_builtin op c n a b) = other)`;;

let LH_ADVANCE = new_definition
 `lh_advance (k:num->A->bool) raw handler e w a =
    lh_decide k w raw (lh_contribution a) (handler (e:lh_item list) w a) (FST a)`;;

let LH_BUILD = new_recursive_definition list_RECURSION
 `(!k:num->A->bool raw handler e w. lh_build k raw handler e w [] = w) /\
  (!k:num->A->bool raw handler e w a l.
    lh_build k raw handler e w (CONS a l) =
      lh_build k raw handler (lh_record_out e a) (lh_advance k raw handler e w a) l)`;;

let LH_AX = new_recursive_definition list_RECURSION
 `(!k:num->A->bool raw handler e w. lh_ax k raw handler e w [] <=> T) /\
  (!k:num->A->bool raw handler e w a l. lh_ax k raw handler e w (CONS a l) <=>
    lh_raw_test k w raw (lh_contribution a) (FST a) /\
    lh_ax k raw handler (lh_record_out e a) (lh_advance k raw handler e w a) l)`;;

let LH_FOLD_APPEND = prove
 (`!xs ys k:num->A->bool raw handler e w.
    lh_build k raw handler e w (APPEND xs ys) =
      lh_build k raw handler (lh_record_run e xs) (lh_build k raw handler e w xs) ys /\
    (lh_ax k raw handler e w (APPEND xs ys) <=>
      lh_ax k raw handler e w xs /\
      lh_ax k raw handler (lh_record_run e xs) (lh_build k raw handler e w xs) ys)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; LH_RECORD_RUN; LH_BUILD; LH_AX; CONJ_ASSOC]);;

let LH_INITIAL = new_definition
 `lh_initial (k:num->A->bool) (z:lh_symbol) (xs:A list) = lh_bot k`;;

let LH_PLAIN = new_definition
 `lh_plain_record (a:lh_tx#lh_item list#(lh_item list)list) <=>
    ?c n t b. FST a = lh_ordinary c n t b`;;

let LH_LIVE = new_definition
 `lh_live (k:num->A->bool) e w <=>
   lh_prepared e /\ (!m r cap. lh_realization k w e m r cap)`;;

let LH_LIVE_EMPTY = prove
 (`!k:num->A->bool w. lh_live k [] w /\ lh_ordinary_env []`,
  REWRITE_TAC[LH_LIVE; LH_PREPARED; LH_REGISTER; LH_LISTED; LH_ENV_SUPPORT;
    LH_EXPORT; LH_BOUND_NAMES; LH_EMPTY_REALIZATION; LH_ORDINARY_ENV; MEM]);;

let LH_PLAIN_STEP = prove
 (`!k:num->A->bool raw handler e w a catalog cap.
    oc_sizes k /\ lh_live k e w /\ lh_step_check catalog cap e a /\
    lh_raw_test k w raw (lh_contribution a) (FST a) /\ lh_plain_record a ==>
    lh_agrees (lh_vocab e) w (lh_advance k raw handler e w a) /\
    lh_prepared (lh_record_out e a) /\
    (!r. lh_values k (lh_advance k raw handler e w a) r (lh_record_out e a)) /\
    (lh_ordinary_env e ==> lh_ordinary_env (lh_record_out e a))`,
  REWRITE_TAC[LH_PLAIN; LH_LIVE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_RECORD_STEP) THEN
  ASM_REWRITE_TAC[LH_ORDINARY_EXTEND; LH_OUT_CONTRIBUTION; APPEND_LCANCEL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `lh_fresh e [c]` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_ORDINARY_OK; ALL]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_register (lh_record_out e a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_RECORD_STEP; LH_REGISTER_EXTEND; LH_PREPARED]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_OUT_CONTRIBUTION]) THEN
  ASM_REWRITE_TAC[LH_ADVANCE; LH_DECIDE; LH_OUT_CONTRIBUTION] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LH_UPDATE_OLD THEN ASM_MESON_TAC[LH_PREPARED; LH_REGISTER];
    REWRITE_TAC[LH_PREPARED] THEN ASM_MESON_TAC[LH_PAGES_BOUND; LH_PREPARED; LH_PAGES_SUPPORT];
    GEN_TAC THEN MATCH_MP_TAC LH_PAGES_VALUES THEN
    MAP_EVERY EXISTS_TAC [`w:lh_symbol->A list->A`;`raw:lh_symbol->A`;`cap:num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MP_TAC(SPECL [`c:num`;`n:num`;`t:lh_term`;`b:lh_body`;
        `CONS (r:num->num) more`] LH_PAGES_INFO) THEN
    REWRITE_TAC[LH_ORDINARY_ENV; MEM_APPEND] THEN MESON_TAC[]]);;
