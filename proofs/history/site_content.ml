let LH_FRESH_ABSENT = prove
 (`!t e names r.
    lh_prepared e /\ lh_reads (lh_vocab e) r t /\
    (!c. lh_named e c ==> ~MEM c names)
    ==> lh_absent names t`,
  MATCH_MP_TAC LH_TERM_INDUCT THEN REWRITE_TAC[LH_READS; LH_ABSENT] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[LH_VOCAB_NAMED]);;

let LH_PRIVATE_ABSENT = prove
 (`!e m r fs ps ks hits wide q roots bundles t.
    let sigs = APPEND e (lh_permit r (lh_headers m fs)) in
    lh_prepared sigs /\ lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_fresh e (lh_names wide) /\ lh_reads (lh_vocab sigs) r t
    ==> lh_absent (MAP FST (lh_concat_map (lh_sibling_list q) ks)) t`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_RENAMING_ORDER) THEN
  MATCH_MP_TAC LH_FRESH_ABSENT THEN
  MAP_EVERY EXISTS_TAC [`APPEND e (lh_permit r (lh_headers m fs))`;`r:num->num`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`wide:lh_family list`;`fs:lh_family list`;
    `ps:lh_entry list`;`lh_concat_map (lh_sibling_list q) ks`] LH_PRIVATE_FRESH) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[MEM_MAP; LH_NAMED; LH_FRESH_ONE] THEN MESON_TAC[]]);;

let LH_INSTALLED_CUT_VALUE = prove
 (`!k:num->A->bool w v r0 x r d s rho m l keys e names p q n a u.
    let site = lh_walk e names p q n [] [] (lh_weaken n a) in
    lh_scope l a /\ lh_uscope m a /\ lh_reads keys r0 a /\ lh_agrees keys w v /\
    list_of_seq r0 m = list_of_seq (lh_leval r o rho) m /\
    (!i. i < l ==> lh_eval k v r d (s i) = x i) /\
    ALL (lh_hit_value k w r0 x p q) (FST site) /\ SND site = lh_weaken n u
    ==> lh_eval k w r0 x u = lh_eval k v r d (lh_sub s (lh_inst rho a))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `lh_eval (k:num->A->bool) w r0 x a` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:num->A->bool`;`w:lh_symbol->A list->A`;`r0:num->num`;`x:num->A`;
      `e:lh_item list`;`names:num list`;`p:lh_level list#num`;`q:lh_instance->num->num`;
      `n:num`;`lh_weaken n a`;`[]:lh_term list`;`a:lh_term`;`u:lh_term`] LH_CUT_EVAL) THEN
    ASM_REWRITE_TAC[LH_APPS]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `lh_eval (k:num->A->bool) v r0 x a` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_EVAL_AGREE]; REWRITE_TAC[LH_EVAL_SUB; LH_EVAL_INST] THEN
    MATCH_MP_TAC LH_SCOPE_EVAL_AT THEN MAP_EVERY EXISTS_TAC [`m:num`;`l:num`] THEN
    ASM_MESON_TAC[o_THM]]);;

let LH_SITE_CONTENT = prove
 (`!e m r fs ps ks hits wide q roots bundles n a p.
    let keys = lh_vocab (APPEND e (lh_permit r (lh_headers m fs))) in
    let names = MAP lh_name fs and args = (lh_formals m,LENGTH ps) in
    let site = lh_walk e names args q n [] [] (lh_weaken n a) in
    let priv = MAP FST (lh_concat_map (lh_sibling_list q) ks) in
    lh_prepared e /\ lh_prepared (APPEND e (lh_permit r (lh_headers m fs))) /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\ lh_fresh e (lh_names wide) /\
    lh_fresh e (lh_names fs) /\ lh_reads keys r (lh_weaken n a) /\
    ~lh_absent names (lh_weaken n a) /\
    (!u. MEM u (FST site) ==> MEM u hits) /\ SND site = lh_weaken n p
    ==> lh_absent priv (lh_weaken n a) /\ ~lh_absent (APPEND names priv) p`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let e = `e:lh_item list` and m = `m:num` and r = `r:num->num` and fs = `fs:lh_family list`
  and ps = `ps:lh_entry list` and n = `n:num` and q = `q:lh_instance->num->num` in
  let ren = [`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;q;
             `roots:lh_family list`;`bundles:(lh_family list)list`] in
  MP_TAC(SPECL ([e;m;r;fs;ps] @ ren @ [`lh_weaken n a`]) LH_PRIVATE_ABSENT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [e;r;m;fs;r;`MAP lh_name fs`;`lh_weaken n a`;`[]:lh_term list`;
    `MAP FST (lh_concat_map (lh_sibling_list q) ks)`;
    `lh_back_address (lh_concat_map (lh_sibling_list q) ks)`;`lh_formals m,LENGTH (ps:lh_entry list)`;
    q;n;`lh_param`;`p:lh_term`] LH_CUT_CONTENT) THEN
  REWRITE_TAC[LH_INST_ABSENT; LH_APPS; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_MESON_TAC[LH_NAMED; LH_FRESH; LH_NAMES; MEM_APPEND];
    MP_TAC(SPECL ([e;m;fs;ps] @ ren) LH_BACK_ALL) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM ALL_MEM] THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[]]]);;
