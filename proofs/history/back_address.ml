(* The inverse uses the certified private names of one expansion only. *)
let LH_BACK_ADDRESS = new_definition
 `lh_back_address (links:(num#lh_level list#lh_term list#lh_family)list) c =
    let x = @x. MEM x links /\ c = FST x in
    (lh_name (SND (SND (SND x))),FST (SND x),FST (SND (SND x)))`;;

let LH_BACK_ADDRESS_AT = prove
 (`!links c us qs f.
    PAIRWISE (\i j. ~(i = j)) (MAP FST links) /\ MEM (c,us,qs,f) links
    ==> MEM c (MAP FST links) /\ lh_back_address links c = (lh_name f,us,qs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_BACK_ADDRESS; LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `(@x. MEM x links /\ c = FST x) = (c:num,us:lh_level list,qs:lh_term list,f:lh_family)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SELECT_UNIQUE THEN BETA_TAC THEN GEN_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN MATCH_MP_TAC (INST_TYPE [`:num`,`:B`] LH_SINGLETON_MAP) THEN
      MAP_EVERY EXISTS_TAC [`links:(num#lh_level list#lh_term list#lh_family)list`;
        `FST:num#lh_level list#lh_term list#lh_family->num`] THEN ASM_REWRITE_TAC[FST];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[FST]];
    REWRITE_TAC[FST; SND; MEM_MAP] THEN ASM_MESON_TAC[FST]]);;

let LH_BACK_ALL = prove
 (`!e m fs ps ks hits wide q roots bundles.
    let links = lh_concat_map (lh_sibling_list q) ks in
    let p = (lh_formals m,LENGTH ps) in
    lh_renaming e m fs ps ks hits wide q roots bundles /\ lh_fresh e (lh_names wide)
    ==> ALL (lh_hit_undo q (lh_back (MAP FST links) (lh_back_address links) (LENGTH ps)) p) hits`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_RENAMING_ORDER) THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`\i:num. 0`;`wide:lh_family list`;`fs:lh_family list`;
    `ps:lh_entry list`;`lh_concat_map (lh_sibling_list q) ks`] LH_PRIVATE_FRESH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REWRITE_RULE[LET_DEF; LET_END_DEF] LH_RENAMING]) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `t:lh_hit` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`q:lh_instance->num->num`;`MAP FST (lh_concat_map (lh_sibling_list q) ks)`;
    `lh_back_address (lh_concat_map (lh_sibling_list q) ks)`;`lh_formals m,LENGTH (ps:lh_entry list)`;
    `ps:lh_entry list`;`t:lh_hit`] LH_REGISTERED_HIT) THEN REWRITE_TAC[SND] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_DISCOVERED]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun a ->
    STRIP_ASSUME_TAC(MATCH_MP LH_HIT_OWNER (CONJ th a)))) THEN
  SUBST_ALL_TAC(ASSUME `f = lh_name f'`) THEN MATCH_MP_TAC LH_BACK_ADDRESS_AT THEN
  ASM_REWRITE_TAC[LH_PRIVATE_AT] THEN ASM_MESON_TAC[LH_DISCOVERED; LH_HIT_KEY]);;

let LH_WEAKEN_CALL = prove
 (`!n c us xs. lh_weaken n (lh_call c us xs) = lh_call c us (MAP (lh_weaken n) xs)`,
  REWRITE_TAC[LH_WEAKEN; LH_CALL; LH_APPS_RENAME; LH_RENAME]);;

let LH_WEAKEN_VARS = prove
 (`!n l. MAP (lh_weaken n) (lh_vars l 0) = lh_vars l n`,
  REWRITE_TAC[LH_VARS; GSYM MAP_REVERSE] THEN REPEAT GEN_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [LIST_EQ] THEN REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN
  SIMP_TAC[EL_MAP; EL_LIST_OF_SEQ; LENGTH_LIST_OF_SEQ; LH_WEAKEN; LH_RENAME; ADD_CLAUSES]);;

let LH_BACK_VARS = prove
 (`!links n l c us qs f.
    PAIRWISE (\i j. ~(i = j)) (MAP FST links) /\ MEM (c,us,qs,f) links
    ==> !ls. lh_back (MAP FST links) (lh_back_address links) l n c ls (lh_vars l n) =
             lh_weaken n (lh_call (lh_name f) us qs)`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP LH_BACK_ADDRESS_AT) THEN
  SUBGOAL_THEN `lh_after l (lh_vars l n) = []` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LENGTH_EQ_NIL; LH_AFTER; LENGTH_LIST_OF_SEQ; LH_VARS;
      LENGTH_REVERSE; SUB_REFL];
    ASM_REWRITE_TAC[LH_BACK; FST; SND; APPEND_NIL; LH_WEAKEN_CALL]]);;

let LH_BACK_COORDINATE = prove
 (`!e m r cap fs ps h ks hits wide vs q roots bundles i.
    let links = lh_concat_map (lh_sibling_list q) ks in
    let back = lh_back (MAP FST links) (lh_back_address links) (LENGTH ps) in
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_fresh e (lh_names wide) /\ i < LENGTH wide
    ==> !n. lh_unwrite back n [] (lh_call (lh_name (EL i wide)) (lh_formals m) (lh_vars (LENGTH ps) n)) =
              lh_weaken n (lh_catalogue_call vs i)`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LH_RENAMING_ORDER) THEN
  ABBREV_TAC `links = lh_concat_map (lh_sibling_list q) ks` THEN
  MP_TAC(SPECL [`e:lh_item list`;`m:num`;`r:num->num`;`wide:lh_family list`;
    `fs:lh_family list`;`ps:lh_entry list`;`links:(num#lh_level list#lh_term list#lh_family)list`]
    LH_PRIVATE_FRESH) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`fs:lh_family list`;`m:num`;`ps:lh_entry list`;
    `links:(num#lh_level list#lh_term list#lh_family)list`;`wide:lh_family list`;
    `vs:lh_view list`;`i:num`] LH_ORIGIN_AT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL [ASM_MESON_TAC[LH_FRONT_NAMES];
      EXPAND_TAC "links" THEN ASM_MESON_TAC[LH_ADDRESS_ORDER]; FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
  REWRITE_TAC[LH_ADDRESS; PAIR_EQ] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LH_CATALOGUE_CALL] THEN
  REWRITE_TAC[prove (`!back n c ls l. lh_unwrite back n [] (lh_call c ls (lh_vars l n)) =
             back n c ls (lh_vars l n)`,
      REWRITE_TAC[LH_CALL; LH_UNWRITE_APPS; LH_UNWRITE_VARS; APPEND_NIL; LH_UNWRITE])] THEN
  COND_CASES_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `~MEM (lh_name (EL i fs)) (MAP FST (links:(num#lh_level list#lh_term list#lh_family)list))` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP LH_FRONT_NAMES) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LH_FRESH]) THEN
      REWRITE_TAC[LH_NAMES; PAIRWISE_APPEND] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      DISCH_THEN(fun th -> DISCH_THEN(fun eq -> MP_TAC(REWRITE_RULE[eq; PAIRWISE_APPEND; GSYM ALL_MEM] th))) THEN
      DISCH_THEN(MP_TAC o SPECL [`lh_name (EL i fs)`;`lh_name (EL i fs)`] o CONJUNCT2 o CONJUNCT2) THEN
      REWRITE_TAC[] THEN ASM_MESON_TAC[MEM_MAP; MEM_EL];
      ASM_REWRITE_TAC[LH_BACK; LH_WEAKEN_CALL; LH_WEAKEN_VARS]];
    ASM_MESON_TAC[LH_BACK_VARS]]);;
