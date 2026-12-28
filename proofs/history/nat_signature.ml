let LH_NAT_VOCAB = prove
 (`!e rho a z s i. MEM i [a;z;s]
    ==> lh_global i [] IN lh_vocab
      (APPEND e (lh_permit rho (lh_skeleton 0 [lh_nat_family a z s] [lh_nat_view a z s])))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_VOCAB;IN_ELIM_THM] THEN
  DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`i:num`;`[]:num list`] THEN
  REWRITE_TAC[LH_PERMIT; MEM_APPEND] THEN DISJ1_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  REWRITE_TAC[LH_GRANT_ITEM] THEN EXISTS_TAC `i:num` THEN EXISTS_TAC `0` THEN
  REWRITE_TAC[list_of_seq;LH_SKELETON;LH_NAT_FAMILY; LH_HEADERS; LH_CON_SIGS; LH_CONCAT_MAP;
     ITLIST; LH_CTORS; MAP; APPEND; MEM; LH_NAME; LH_CNAME; injectivity "lh_item";
     distinctness "lh_item"] THEN ASM_MESON_TAC[MEM]);;

let LH_NAT_SIGNATURE_AT = prove
 (`!k:num->A->bool raw next limit xs t ys ks hits wide packs tys rs rows c a z s.
    let handler = lh_block_handler k next and e = lh_record_run [] xs in
    let history = APPEND xs (CONS t ys) in
    let out = lh_record_run [] history and final = lh_prefix_table k raw handler history in
    lh_realized_prefix k raw handler limit history /\
    (!old w t. lh_inductive_record t ==> next old w t = w) /\
    lh_program lh_catalog limit [] history /\
    FST t = lh_inductives 0 [lh_nat_family a z s] ks hits wide [lh_nat_view a z s] packs /\
    MEM (lh_peers 1 (lh_param 0) [c] tys rs) packs /\
    MEM (lh_group 1 (lh_param 0) [lh_nat_view a z s] [c] rows) (lh_contribution t) /\
    MEM (lh_group 1 (lh_param 0) [lh_nat_view a z s] [c] rows) out /\ MEM (lh_checked c [1]) out
    ==> lh_nat_signature k final out a z s c`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX) THEN
  let e = `lh_record_run [] xs` and t = `t:lh_tx#lh_item list#(lh_item list)list` and
    out = `lh_record_run [] (APPEND xs (CONS (t:lh_tx#lh_item list#(lh_item list)list) ys))` and
    fs = `[lh_nat_family a z s]` and vs = `[lh_nat_view a z s]` in
  let tx = [`0`;fs;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`]
    and peer = [`1`;`lh_param 0`;`[c:num]`;`tys:(lh_entry list#lh_term)list`;
      `rs:(num#num#num#lh_shape list#lh_term)list`] in
  MP_TAC(SPECL ([`limit:num`;e;t] @ tx @ [`lh_nat_view a z s`;`packs:lh_pack list`] @
    [`1`;`lh_param 0`;`c:num`] @ tl(tl(tl peer)) @ [`[1]`;out]) LH_SINGLE_PEER_KEY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH; GSYM (num_CONV `1`)]; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `r:num->num` STRIP_ASSUME_TAC))] THEN
  MP_TAC(ISPECL ([`k:num->A->bool`;`raw:lh_symbol->A`;
    `next:lh_item list->(lh_symbol->A list->A)->(lh_tx#lh_item list#(lh_item list)list)->lh_symbol->A list->A`;
    `limit:num`;`xs:(lh_tx#lh_item list#(lh_item list)list)list`;t;
    `ys:(lh_tx#lh_item list#(lh_item list)list)list`] @ tx @ [vs;`packs:lh_pack list`;`r:num->num`] @
    peer) (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RETAIN_PEER_SKELETON)) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `lh_inductive_record t` ASSUME_TAC THENL
     [REWRITE_TAC[LH_INDUCTIVE_RECORD] THEN ASM_MESON_TAC[]; ASM_SIMP_TAC[LH_AGREES_REFL]];
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME `list_of_seq (r:num->num) 1 = [1]`] th))] THEN
  REWRITE_TAC[LH_NAT_SIGNATURE] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC `rows:lh_term list` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> MP_TAC(MATCH_MP LH_RECORD_GROUP_SIZE (CONJ p q)))) THEN
    REWRITE_TAC lh_nat_rules;
    MAP_EVERY EXISTS_TAC [`lh_prefix_table (k:num->A->bool) raw (lh_block_handler k next) (APPEND xs [t])`;
      `APPEND (lh_record_run [] xs) (lh_permit (lh_select_levels (lh_record_run [] xs) t [1])
         (lh_skeleton 0 [lh_nat_family a z s] [lh_nat_view a z s]))`;
      `lh_select_levels (lh_record_run [] xs) t [1]`;`lh_select_cap (lh_record_run [] xs) t`;
      `EL 0 (tys:(lh_entry list#lh_term)list)`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[LH_NAT_VOCAB] THEN MESON_TAC[LH_NAT_VOCAB];
      FIRST_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) && rhs(concl th) = `[1]` &&
        not (lhs(concl th) = `list_of_seq (r:num->num) 1`))) THEN
      REWRITE_TAC[num_CONV `1`;list_of_seq;APPEND;CONS_11];
      FIRST_ASSUM(MP_TAC o SPEC `0` o el 4 o CONJUNCTS o MATCH_MP LH_PACK_ORDER) THEN
      REWRITE_TAC[LENGTH; LT_0; HD; LH_NAT_FAMILY;LH_PARS;LH_NAT_VIEW]]]);;

let LH_HISTORY_NAT_SIGNATURE = prove
 (`!k:num->A->bool raw next limit l c.
    let handler = lh_block_handler k next in
    let e = lh_record_run [] l and w = lh_prefix_table k raw handler l in
    lh_realized_prefix k raw handler limit l /\
    (!old w t. lh_inductive_record t ==> next old w t = w) /\
    lh_present e lh_nat_roles /\ lh_nat_peer e c
    ==> lh_nat_signature k w e (lh_id_of e lh_r_nat) (lh_id_of e lh_r_z) (lh_id_of e lh_r_s) c`,
  REWRITE_TAC[LET_DEF;LET_END_DEF; LH_NAT_PEER] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[LH_PREFIX_READY] o
    CONJUNCT1 o GEN_REWRITE_RULE I [LH_REALIZED_PREFIX]) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> CHOOSE_TAC(MATCH_MP
    (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_NAT_REGISTRATION) (CONJ p q)))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_LOCATE_CONTRIBUTION o check (fun th ->
    is_comb(concl th) && is_comb(rator(concl th)) &&
    fst(strip_comb(lhand(concl th))) = `lh_group`)) THEN
  REWRITE_TAC[MEM] THEN DISCH_THEN(X_CHOOSE_THEN `xs:(lh_tx#lh_item list#(lh_item list)list)list`
    (X_CHOOSE_THEN `t:lh_tx#lh_item list#(lh_item list)list`
    (X_CHOOSE_THEN `ys:(lh_tx#lh_item list#(lh_item list)list)list`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o MATCH_MP LH_REQUEST_PREFIX) THEN
  FIRST_ASSUM(fun p -> FIRST_ASSUM(fun q -> STRIP_ASSUME_TAC(MATCH_MP LH_RECORD_GROUP (CONJ p q)))) THEN
  let out = `lh_record_run [] (APPEND xs (CONS (t:lh_tx#lh_item list#(lh_item list)list) ys))` in
  MP_TAC(SPECL [`xs:(lh_tx#lh_item list#(lh_item list)list)list`;`t:lh_tx#lh_item list#(lh_item list)list`;
    `ys:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`m:num`;`fs:lh_family list`;
    `ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;`v:lh_view`;`packs:lh_pack list`;
    mk_comb(mk_comb(`lh_id_of`,out),`lh_r_nat`);mk_comb(mk_comb(`lh_id_of`,out),`lh_r_z`);
    mk_comb(mk_comb(`lh_id_of`,out),`lh_r_s`);`nr:num list`] LH_NAT_RECORD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC)] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] LH_NAT_SIGNATURE_AT) THEN
  MAP_EVERY EXISTS_TAC [`limit:num`;`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;
    `packs:lh_pack list`;`tys:(lh_entry list#lh_term)list`;`rs:(num#num#num#lh_shape list#lh_term)list`;
    `rows:lh_term list`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
