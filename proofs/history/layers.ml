(* A temporary scope may publish just headers. A final scope may
   issue many instances at once. In both cases only signatures issue
   keys and each key is justified at its own validating assignment. *)
let LH_INCLUDES = new_definition
 `lh_includes (e:A list) out <=> !x. MEM x e ==> MEM x out`;;

let LH_VOCAB_INCLUDES = prove
 (`!e out. lh_includes e out ==> lh_vocab e SUBSET lh_vocab out`,
  SUBGOAL_THEN `!e out ks. lh_includes e out /\ lh_present e ks ==> lh_present out ks`
  ASSUME_TAC THENL
   [REWRITE_TAC[LH_PRESENT_EXISTS; LH_INCLUDES] THEN MESON_TAC[];
    REWRITE_TAC[SUBSET; LH_VOCAB; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_MESON_TAC[LH_INCLUDES]]);;

let LH_FRESH_BATCH = new_definition
 `lh_fresh_batch e items <=>
    (!c n a. MEM (lh_sig c n a) items ==> lh_fresh e [c]) /\
    (!c n b. MEM (lh_delta c n b) items ==> ?a. MEM (lh_sig c n a) items) /\
    (!c ns. ~MEM (lh_checked c ns) items) /\
    (!op c. MEM (lh_roleof op c) items ==> ?n a. MEM (lh_sig c n a) (APPEND e items))`;;

let LH_READ_BATCH = new_definition
 `lh_read_batch e items s <=>
    (!c n a. MEM (lh_sig c n a) items ==>
       lh_reads (lh_vocab (APPEND e (lh_permit s items))) (lh_from_list (list_of_seq s n)) a) /\
    (!c n b j a. MEM (lh_delta c n b) items /\ MEM (lh_sig c j a) items ==>
       lh_reads (lh_vocab (APPEND e (lh_permit s items))) (lh_from_list (list_of_seq s j)) b)`;;

let LH_BATCH_OUT = new_definition
 `lh_batch_out e items ss =
    APPEND e (APPEND items (lh_concat_map (\s. lh_grants s items) ss))`;;

let LH_BATCH_MEM = prove
 (`!e items ss t. MEM t (lh_batch_out e items ss) <=>
    MEM t e \/ MEM t items \/
    ?s c n a. MEM s ss /\ MEM (lh_sig c n a) items /\ t = lh_checked c (list_of_seq s n)`,
  REWRITE_TAC[LH_BATCH_OUT; MEM_APPEND; LH_ISSUED]);;

let LH_BATCH_ONE = prove
 (`!e items r. lh_batch_out e items [r] = APPEND e (lh_permit r items)`,
  REWRITE_TAC[LH_BATCH_OUT; LH_CONCAT_MAP; ITLIST; APPEND_NIL; LH_PERMIT]);;

let LH_BATCH_WEAKEN = prove
 (`!e items ss s. MEM s ss ==>
      lh_vocab (APPEND e (lh_permit s items)) SUBSET lh_vocab (lh_batch_out e items ss)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LH_VOCAB_INCLUDES THEN
  REWRITE_TAC[LH_INCLUDES; LH_PERMIT; MEM_APPEND; LH_BATCH_MEM; LH_GRANT_ITEM] THEN
  ASM_MESON_TAC[]);;

let LH_BATCH_BOUND = prove
 (`!e items ss. lh_bound_names e /\ lh_fresh_batch e items ==>
    lh_bound_names (lh_batch_out e items ss)`,
  REWRITE_TAC[LH_BOUND_NAMES; LH_FRESH_BATCH; LH_BATCH_MEM;
     MEM_APPEND; distinctness "lh_item"; injectivity "lh_item"] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[]);;

let LH_BATCH_SPLIT = prove
 (`!e items ss c n a ns. lh_prepared e /\ lh_fresh_batch e items /\
    MEM (lh_sig c n a) (lh_batch_out e items ss) /\ LENGTH ns = n /\
    MEM (lh_checked c ns) (lh_batch_out e items ss)
    ==> (MEM (lh_sig c n a) e /\ MEM (lh_checked c ns) e /\
          (!j b. MEM (lh_delta c j b) (lh_batch_out e items ss) ==> MEM (lh_delta c j b) e)) \/
        (MEM (lh_sig c n a) items /\ (?s. MEM s ss /\ ns = list_of_seq s n) /\
          (!j b. MEM (lh_delta c j b) (lh_batch_out e items ss) ==> MEM (lh_delta c j b) items))`,
  REWRITE_TAC[LH_PREPARED; LH_FRESH_BATCH; LH_FRESH_ONE; LH_BOUND_NAMES; LH_BATCH_MEM;
     distinctness "lh_item"; injectivity "lh_item"] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_MESON_TAC[LENGTH_LIST_OF_SEQ]);;

let LH_BATCH_SUPPORT = prove
 (`!e items ss. lh_prepared e /\ lh_fresh_batch e items /\ ALL (lh_read_batch e items) ss
     ==> lh_env_support (lh_batch_out e items ss)`,
  REWRITE_TAC[LH_ENV_SUPPORT; LH_EXPORT; GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `a:lh_term`
     (X_CHOOSE_THEN `ns:num list` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  MP_TAC(SPECL [`e:lh_item list`;`items:lh_item list`;`ss:(num->num)list`;
    `c:num`;`n:num`;`a:lh_term`;`ns:num list`] LH_BATCH_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC LH_REQUEST_MONO THEN EXISTS_TAC `lh_vocab e` THEN
    REWRITE_TAC[LH_BATCH_OUT; LH_VOCAB_APPEND] THEN ASM_MESON_TAC[LH_PREPARED; LH_ENV_SUPPORT; LH_EXPORT];
    SUBGOAL_THEN `lh_global c ns IN lh_vocab (lh_batch_out e items ss)` ASSUME_TAC THENL
     [REWRITE_TAC[LH_VOCAB; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[LH_READ_BATCH]) THEN REWRITE_TAC[LH_SUPPORTED] THEN
      ASM_MESON_TAC[LH_READS_MONO; LH_BATCH_WEAKEN; LH_SUPPORTED]]]);;
