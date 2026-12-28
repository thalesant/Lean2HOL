let LH_PREPARE_LAYER = prove
 (`!e items r. lh_prepared e /\ lh_fresh_batch e items /\ lh_read_batch e items r /\
     lh_register (APPEND e (lh_permit r items))
    ==> lh_prepared (APPEND e (lh_permit r items))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_PREPARED] THEN
  MP_TAC(SPECL [`e:lh_item list`;`items:lh_item list`;`[r:num->num]`] LH_BATCH_SUPPORT) THEN
  MP_TAC(SPECL [`e:lh_item list`;`items:lh_item list`;`[r:num->num]`] LH_BATCH_BOUND) THEN
  ASM_REWRITE_TAC[LH_BATCH_ONE; ALL] THEN ASM_MESON_TAC[LH_PREPARED]);;

let LH_LAYER_INCLUDES = prove
 (`!e items items' r. lh_includes items items' ==>
   lh_includes (APPEND e (lh_permit r items)) (APPEND e (lh_permit r items'))`,
  REWRITE_TAC[LH_INCLUDES; LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM] THEN MESON_TAC[]);;

let LH_LAYER_READ = prove
 (`!e items items' r a n. lh_includes items items' /\
     lh_reads (lh_vocab (APPEND e (lh_permit r items))) (lh_from_list (list_of_seq r n)) a ==>
     lh_reads (lh_vocab (APPEND e (lh_permit r items'))) (lh_from_list (list_of_seq r n)) a`,
  MESON_TAC[LH_LAYER_INCLUDES; LH_VOCAB_INCLUDES; LH_READS_MONO]);;

let LH_FRESH_HEADERS = prove
 (`!e m fs. lh_fresh e (lh_names fs) ==> lh_fresh_batch e (lh_headers m fs)`,
  REWRITE_TAC[LH_FRESH_BATCH; LH_HEADERS; MEM_MAP; distinctness "lh_item";
     injectivity "lh_item"; LH_FRESH_ONE; LH_FRESH; LH_NAMES; MEM_APPEND] THEN
  MESON_TAC[]);;

let LH_HEADER_KEYS = prove
 (`!e m r cap fs ps h. lh_prepared e /\ lh_check_families e m r cap fs ps h
      ==> lh_read_batch e (lh_headers m fs) r`,
  REWRITE_TAC[LH_CHECK_FAMILIES; LH_HEADER_OK; LET_DEF; LET_END_DEF; GSYM ALL_MEM;
     LH_READ_BATCH; LH_HEADERS; MEM_MAP; injectivity "lh_item"; distinctness "lh_item"] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_READS_MONO THEN EXISTS_TAC `lh_vocab e` THEN
  REWRITE_TAC[LH_VOCAB_APPEND] THEN ASM_MESON_TAC[LH_FORM; LH_TYPE_EQ; LH_EQUATION_KEYS]);;

let LH_HEADER_SCOPE = prove
 (`!e m r cap fs ps h. lh_prepared e /\ lh_check_families e m r cap fs ps h
   ==> lh_prepared (APPEND e (lh_permit r (lh_headers m fs)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_PREPARE_LAYER THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LH_FRESH_HEADERS; LH_CHECK_FAMILIES];
    ASM_MESON_TAC[LH_HEADER_KEYS];
    MATCH_MP_TAC LH_REGISTER_APPEND THEN
    REWRITE_TAC[LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM; LH_HEADERS; MEM_MAP;
      distinctness "lh_item"] THEN ASM_MESON_TAC[LH_PREPARED]]);;

let LH_ALIGN_KEYS = prove
 (`!xs ys e m r cap g t. lh_prepared e /\
    lh_align r cap (lh_derives e m r cap) g xs ys /\
    lh_reads (lh_vocab e) (lh_from_list (list_of_seq r m)) t ==>
    lh_reads (lh_vocab e) (lh_from_list (list_of_seq r m)) (lh_close ys t)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_ALIGN; LH_TYPE_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_CLOSE; ITLIST; LH_BIND; LH_READS] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_CLOSE]) THEN
  SUBGOAL_THEN `lh_reads (lh_vocab e) (lh_from_list (list_of_seq r m)) b` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[LH_SCOPED; ALL] o MATCH_MP LH_EQ_SUPPORT) THEN
    MATCH_MP_TAC LH_KEY_READS THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[LH_DERIVATION_SUPPORT; LH_KNOWN_EQ; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS];
    ASM_MESON_TAC[]]);;

let LH_CTOR_KEYS = prove
 (`!c e m r cap fs ps h f. lh_prepared e /\ lh_ctor_ok e m r cap fs ps h f c
    ==> lh_reads (lh_vocab e) (lh_from_list (list_of_seq r m)) (lh_con_type m f c)`,
  MATCH_MP_TAC LH_CTOR_INDUCT THEN REWRITE_TAC[LH_CTOR_OK; LH_CON_TYPE;
     LET_DEF; LET_END_DEF; LH_HAS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_ALIGN_KEYS THEN
  MAP_EVERY EXISTS_TAC [`ps:lh_entry list`;`cap:num`;`[]:lh_entry list`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LH_KEY_READS THEN
  ASM_MESON_TAC[LH_DERIVATION_SUPPORT; LH_KNOWN_EQ; LH_PREPARED; LH_REGISTER; LH_REGISTER_LAWS;
     LH_EQ_SUPPORT; ALL; LH_SCOPED]);;
