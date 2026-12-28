let LH_PUBLISH_SHAPE = prove
 (`!p vs t. MEM t (lh_publish vs p) ==>
     (?c n a. t = lh_sig c n a) \/ (?n h cs rs. t = lh_group n h vs cs rs)`,
  MATCH_MP_TAC LH_PACK_INDUCT THEN REWRITE_TAC[LH_PUBLISH; LH_STORED_SIGS;
    MEM_APPEND; MEM_MAP; MEM] THEN MESON_TAC[]);;

let LH_INSTALL_SHAPE = prove
 (`!e m r cap fs keys hits wide vs packs out.
    lh_install e m r cap fs keys hits wide vs packs out ==>
    (!t. MEM t e ==> MEM t out) /\
    (!f. MEM f fs ==> MEM (lh_sig (lh_name f) m (lh_header f)) out) /\
    (!f. lh_listed out f <=> lh_listed e f \/ MEM f fs) /\
    (!n h ws cs rs. MEM (lh_group n h ws cs rs) out ==>
        MEM (lh_group n h ws cs rs) e \/ ws = vs) /\
    (MEM lh_templates out <=> MEM lh_templates e)`,
  REWRITE_TAC[LH_INSTALL; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> SUBST1_TAC(last(CONJUNCTS th))) THEN
  REWRITE_TAC[LH_LISTED; LH_HEADERS; LH_CON_SIGS; MEM_APPEND; MEM; LH_MEM_FLAT; MEM_MAP;
              distinctness "lh_item"; injectivity "lh_item"] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[]; MESON_TAC[];
    SUBGOAL_THEN `!n gs nr p. ~MEM (lh_block n gs nr) (lh_publish vs p)` MP_TAC THENL
     [MESON_TAC[LH_PUBLISH_SHAPE; distinctness "lh_item"]; SIMP_TAC[] THEN MESON_TAC[]];
    MESON_TAC[LH_PUBLISH_SHAPE; distinctness "lh_item"; injectivity "lh_item"];
    MESON_TAC[LH_PUBLISH_SHAPE; distinctness "lh_item"]]);;

let LH_FRESH_LISTED = prove
 (`!e fs. lh_register e /\ lh_fresh e (lh_names fs)
   ==> (!a b. MEM a fs /\ MEM b fs /\ lh_name a = lh_name b ==> a = b) /\
       (!a b. lh_listed e a /\ MEM b fs ==> ~(lh_name a = lh_name b))`,
  REWRITE_TAC[LH_REGISTER; LH_FRESH; LH_NAMES; MEM_APPEND; MEM_MAP; PAIRWISE_APPEND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC (INST_TYPE [`:num`,`:B`] LH_SINGLETON_MAP) THEN
    MAP_EVERY EXISTS_TAC [`fs:lh_family list`;`lh_name`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;

let LH_REGISTER_BLOCK = prove
 (`!e m r cap fs keys hits wide vs packs out.
     lh_register e /\ lh_install e m r cap fs keys hits wide vs packs out
     ==> lh_register out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LH_INSTALL_SHAPE) THEN
  UNDISCH_TAC `lh_install e m r cap fs keys hits wide vs packs out` THEN
  REWRITE_TAC[LH_INSTALL; LET_DEF; LET_END_DEF; LH_CHECK_FAMILIES] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in MAP_EVERY ASSUME_TAC [el 1 cs;el 5 cs]) THEN
  SUBGOAL_THEN `ALL (lh_nominal out) vs` ASSUME_TAC THENL
   [MATCH_MP_TAC LH_EXPANSION_NAMES THEN
    MAP_EVERY EXISTS_TAC [`e:lh_item list`;`m:num`;`r:num->num`;`cap:num`;`fs:lh_family list`;
      `lh_pars (HD fs)`;`lh_height (HD fs)`;`keys:lh_instance list`;
      `hits:lh_hit list`;`wide:lh_family list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_fresh e (lh_names fs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`e:lh_item list`;`fs:lh_family list`] LH_FRESH_LISTED) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LH_REGISTER] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_REGISTER; GSYM ALL_MEM; LH_NOMINAL]) THEN
  REWRITE_TAC[GSYM ALL_MEM; LH_NOMINAL] THEN ASM_MESON_TAC[]);;
