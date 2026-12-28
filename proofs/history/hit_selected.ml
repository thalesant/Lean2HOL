(* In one catalogue a private name identifies a single public call.
   The converse uses registration at the actual history. *)
let LH_PRIVATE_CALL_UNIQUE = prove
 (`!q ks gs us qs f hs ts args a.
    let links = lh_concat_map (lh_sibling_list q) ks in
    PAIRWISE (\i j. ~(i = j)) (MAP FST links) /\
    MEM (lh_nested gs us qs) ks /\ MEM f gs /\
    MEM (lh_nested hs ts args) ks /\ MEM a hs /\
    q (lh_nested gs us qs) (lh_name f) = q (lh_nested hs ts args) (lh_name a)
    ==> lh_call (lh_name f) us qs = lh_call (lh_name a) ts args`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let invert c us qs f =
    MP_TAC(SPECL [`lh_concat_map (lh_sibling_list q) ks`;c;us;qs;f] LH_BACK_ADDRESS_AT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LH_PRIVATE_AT] THEN ASM_MESON_TAC[];
      DISCH_THEN(ASSUME_TAC o CONJUNCT2)] in
  invert `(q:lh_instance->num->num) (lh_nested gs us qs) (lh_name f)` `us:lh_level list` `qs:lh_term list` `f:lh_family` THEN
  invert `(q:lh_instance->num->num) (lh_nested hs ts args) (lh_name a)` `ts:lh_level list` `args:lh_term list` `a:lh_family` THEN
  REWRITE_TAC[LH_CALL_INJECTIVE] THEN ASM_MESON_TAC[PAIR_EQ]);;

let LH_KEY_OLDER = prove
 (`!e m r cap fs ps h ks hits wide vs gs us qs f.
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    MEM (lh_nested gs us qs) ks /\ MEM f gs ==> lh_older e (lh_name f) gs`,
  REWRITE_TAC[LH_EXPANSION; LET_DEF; LET_END_DEF; GSYM ALL_MEM; LH_OLDER] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `MEM (lh_nested gs us qs) ks`) o
    SPEC `lh_nested gs us qs`) THEN REWRITE_TAC[LH_COPY_GUARDS; MEM_MAP] THEN ASM_MESON_TAC[]);;

let LH_HIT_LINK = prove
 (`!l limit e m r cap fs ps h ks hits wide vs q roots bundles gs us qs f hs ts args c n zs.
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\ lh_fresh e (lh_names wide) /\
    MEM (lh_nested gs us qs) ks /\ MEM f gs /\
    MEM (lh_found (lh_nested hs ts args) c n zs) hits
    ==> (q (lh_nested hs ts args) c = q (lh_nested gs us qs) (lh_name f) <=>
          lh_call c ts args = lh_call (lh_name f) us qs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_RENAMING_ORDER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RENAMING]) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun a ->
    STRIP_ASSUME_TAC(MATCH_MP LH_HIT_OWNER (CONJ th a)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[LH_HIT_KEY] (MATCH_MP LH_DISCOVERED (CONJ th a))) THEN
    STRIP_ASSUME_TAC(MATCH_MP LH_HIT_ARITY (CONJ th a)))) THEN
  EQ_TAC THENL
   [SUBST_ALL_TAC(ASSUME `c = lh_name f'`) THEN DISCH_TAC THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] LH_PRIVATE_CALL_UNIQUE) THEN
    MAP_EVERY EXISTS_TAC [`q:lh_instance->num->num`;`ks:lh_instance list`;`hs:lh_family list`;
      `gs:lh_family list`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`wide:lh_family list`;`fs:lh_family list`;
      `ps:lh_entry list`;`lh_concat_map (lh_sibling_list q) ks`] LH_PRIVATE_FRESH) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    REWRITE_TAC[LH_CALL_INJECTIVE] THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL LH_KEY_OLDER) THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `hs:lh_family list = gs` SUBST1_TAC THENL
     [MATCH_MP_TAC LH_OLDER_UNIQUE THEN
      MAP_EVERY EXISTS_TAC [`l:(lh_tx#lh_item list#(lh_item list)list)list`;`limit:num`;`lh_name f`] THEN
      ASM_MESON_TAC[]; ASM_MESON_TAC[]]]);;

let LH_HIT_SELECTED = prove
 (`!l limit e m r cap fs ks hits wide vs packs out q roots bundles i.
    lh_program lh_catalog limit [] l /\ e = lh_record_run [] l /\
    lh_install e m r cap fs ks hits wide vs packs out /\
    lh_renaming e m fs (lh_pars (HD fs)) ks hits wide q roots bundles /\
    i < LENGTH wide /\ ~(i < LENGTH fs)
    ==> !hs ts args c n zs. MEM (lh_found (lh_nested hs ts args) c n zs) hits
         ==> (q (lh_nested hs ts args) c = lh_name (EL i wide) <=>
              lh_call c ts args = lh_catalogue_prefix e wide vs i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_INSTALL]) THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
    `lh_pars (HD fs)`;`lh_height (HD fs)`;`ks:lh_instance list`;`hits:lh_hit list`;
    `wide:lh_family list`;`vs:lh_view list`;`q:lh_instance->num->num`;`roots:lh_family list`;
    `bundles:(lh_family list)list`;`i:num`] LH_COPY_MATCH) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LH_CHECK_FAMILIES; NOT_LT]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_FRONT; PAIR_EQ] o MATCH_MP LH_EXPAND_FRONT) THEN
  UNDISCH_TAC `lh_address (EL i vs) = (us,qs,f)` THEN
  REWRITE_TAC[LH_ADDRESS; PAIR_EQ] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LH_CATALOGUE_PREFIX; LH_CATALOGUE_CALL] THEN
  MP_TAC(INST [`lh_pars (HD fs)`,`ps:lh_entry list`;`lh_height (HD fs)`,`h:lh_level`]
    (SPEC_ALL LH_HIT_LINK)) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[LH_CHECK_FAMILIES];
    ASM_REWRITE_TAC[LH_SPECIAL; LH_NAME]]);;

(* The head seen at a selected visit is the actual marked temporary
   header. Only its parameter prefix needs to be clear here. *)
let LH_SELECTED_HITS = prove
 (`!k:num->A->bool v r N K H m cap fs ps e q hits d B label i.
    let c = lh_name (EL i fs) and p = (lh_formals m,LENGTH ps) in
    i < LENGTH fs /\ lh_selected_scope k v e m r cap fs ps N K H label i /\
    (!hs ts args a n zs. MEM (lh_found (lh_nested hs ts args) a n zs) hits
        ==> (q (lh_nested hs ts args) a = c <=> lh_call a ts args = B)) /\
    lh_clear N (lh_eval k v r d) (lh_const_tm c (lh_formals m)) (lh_vars (LENGTH ps) 0)
    ==> lh_selected_heads k v r N K H p q hits d B (label i) (LENGTH (lh_indices (EL i fs)))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; LH_SELECTED_HEADS; FST; SND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o CONJUNCT1 o GEN_REWRITE_RULE I [LH_SELECTED_SCOPE]) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~N (lh_eval (k:num->A->bool) v r d (lh_const_tm (lh_name (EL i fs)) (lh_formals m)))`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`[]:lh_term list`;`N:A->bool`;`lh_eval (k:num->A->bool) v r d`;
      `lh_const_tm (lh_name (EL i fs)) (lh_formals m)`;`lh_vars (LENGTH (ps:lh_entry list)) 0`]
      LH_CLEAR_APPEND) THEN ASM_REWRITE_TAC[APPEND; LH_CLEAR; LH_APPS]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`gs:lh_family list`;`us:lh_level list`;`qs:lh_term list`;
    `f:num`;`n:num`;`zs:lh_term list`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th ->
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP (snd(EQ_IMP_RULE th))))] THEN ASM_REWRITE_TAC[LH_NOTES; LH_FORMAL_KEY; LH_MASK] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_EVAL; LH_FORMAL_KEY]) THEN ASM_REWRITE_TAC[LH_EVAL; LH_FORMAL_KEY]);;
