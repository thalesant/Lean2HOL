let LH_PAIR_LEFT = prove
 (`!xs:A list ys:B list p x.
    ALL2 p xs ys /\ MEM x xs ==> ?y. MEM y ys /\ p x y`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ALL2; MEM] THEN ASM_MESON_TAC[]);;

let LH_FAMILY_BY_NAME = prove
 (`!e wide a b. lh_fresh e (lh_names wide) /\ MEM a wide /\ MEM b wide /\
     lh_name a = lh_name b ==> a = b`,
  REWRITE_TAC[LH_FRESH; LH_NAMES; PAIRWISE_APPEND; MEM_EXISTS_EL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i:num = i'` ASSUME_TAC THENL
   [MP_TAC(ISPEC `MAP lh_name wide` LH_DISTINCT_EL) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`i:num`;`i':num`]) THEN ASM_SIMP_TAC[LENGTH_MAP; EL_MAP] THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let LH_COPY_MEMBER = prove
 (`!e m fs ps ks hits wide q roots bundles gs us qs f.
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    MEM (lh_nested gs us qs) ks /\ MEM f gs
    ==> ?g. MEM g wide /\
         lh_expand_fam e (MAP lh_name fs) (lh_formals m,LENGTH ps) q (q (lh_nested gs us qs))
          (lh_special ps us qs f) g`,
  REWRITE_TAC[LH_RENAMING; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun a -> FIRST_ASSUM(fun b ->
    STRIP_ASSUME_TAC(BETA_RULE(MATCH_MP LH_PAIR_LEFT (CONJ a b))))) THEN
  SUBGOAL_THEN `MEM (lh_special ps us qs f) (lh_bundle ps (lh_nested gs us qs))`
    ASSUME_TAC THENL [REWRITE_TAC[LH_BUNDLE; MEM_MAP] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun a -> FIRST_ASSUM(fun b ->
    STRIP_ASSUME_TAC(MATCH_MP LH_PAIR_LEFT (CONJ a b)))) THEN
  ASM_REWRITE_TAC[MEM_APPEND; LH_MEM_FLAT; I_THM] THEN ASM_MESON_TAC[]);;

let LH_COPY_MATCH = prove
 (`!e m r cap fs ps h ks hits wide vs q roots bundles i.
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_fresh e (lh_names wide) /\ i < LENGTH wide /\ LENGTH fs <= i
    ==> ?gs us qs f.
         lh_address (EL i vs) = (us,qs,f) /\ MEM (lh_nested gs us qs) ks /\ MEM f gs /\
         lh_expand_fam e (MAP lh_name fs) (lh_formals m,LENGTH ps) q (q (lh_nested gs us qs))
          (lh_special ps us qs f) (EL i wide)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`fs:lh_family list`;`m:num`;`ps:lh_entry list`;
    `lh_concat_map (lh_sibling_list q) ks`;`wide:lh_family list`;`vs:lh_view list`;`i:num`]
    LH_ORIGIN_AT) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[LH_ADDRESS_ORDER; LH_FRONT_NAMES; LH_RENAMING_ORDER]; ALL_TAC] THEN
  ABBREV_TAC `a = EL i (vs:lh_view list)` THEN
  ASM_REWRITE_TAC[GSYM NOT_LE; LH_ADDRESS; LH_PRIVATE_AT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`e:lh_item list`;`m:num`;`fs:lh_family list`;`ps:lh_entry list`;
     `ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`;`q:lh_instance->num->num`;
     `roots:lh_family list`;`bundles:(lh_family list)list`;`gs:lh_family list`;
     `lh_levels a`;`lh_fixed_args a`;`lh_owner a`] LH_COPY_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_name g = lh_name (EL i wide)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LH_EXPAND_FRONT) THEN
    ASM_REWRITE_TAC[LH_FRONT; PAIR_EQ; LH_SPECIAL; LH_NAME] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `g = EL i (wide:lh_family list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LH_FAMILY_BY_NAME; MEM_EL]; ASM_MESON_TAC[]]);;
