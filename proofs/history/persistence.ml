(* No later transaction can issue a new instance of an old name.
   A designation may add role metadata to it. *)
let LH_SAME_KEYS = new_definition
 `lh_same_keys e out <=>
    (!c. lh_named e c ==>
      (!n t. MEM (lh_sig c n t) out <=> MEM (lh_sig c n t) e) /\
      (!ns. MEM (lh_checked c ns) out <=> MEM (lh_checked c ns) e) /\
      (!n t. MEM (lh_delta c n t) out <=> MEM (lh_delta c n t) e))`;;

let LH_KEYS_TRANS = prove
 (`!e u v. lh_same_keys e u /\ lh_same_keys u v ==> lh_same_keys e v`,
  REWRITE_TAC[LH_SAME_KEYS; LH_NAMED] THEN MESON_TAC[]);;

let LH_KEYS_STEP = prove
 (`!catalog r cap e tx more out. lh_prepared e /\ lh_indexed e /\
    lh_extend catalog r cap e tx more out ==> lh_same_keys e out`,
  REWRITE_TAC[LH_EXTEND; ALL; GSYM LH_BATCH_OUT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_fresh_batch e items` MP_TAC THENL
   [ASM_MESON_TAC[LH_TX_SUPPORT];
    ASM_REWRITE_TAC[LH_FRESH_BATCH; LH_SAME_KEYS; LH_BATCH_MEM; LH_NAMED;
      LH_FRESH_ONE; distinctness "lh_item"; injectivity "lh_item"] THEN MESON_TAC[]]);;

let LH_KEYS_RUN = prove
 (`!l catalog cap e. lh_program catalog cap e l /\ lh_prepared e /\ lh_indexed e
    ==> lh_same_keys e (lh_record_run e l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_PROGRAM; LH_RECORD_RUN] THENL
   [REWRITE_TAC[LH_SAME_KEYS]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_KEYS_TRANS THEN
  EXISTS_TAC `lh_record_out e h` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LH_KEYS_STEP; LH_RECORD_STEP];
    ASM_MESON_TAC[LH_TX_CHAIN; LH_RECORD_STEP]]);;

let LH_PREFIX_KEYS = prove
 (`!xs ys catalog cap. lh_program catalog cap [] (APPEND xs ys)
    ==> let e = lh_record_run [] xs and out = lh_record_run [] (APPEND xs ys) in
       lh_same_keys e out /\
       (!m r b c us a. lh_named e c ==> (lh_decl out m r b c us a <=> lh_decl e m r b c us a))`,
  REWRITE_TAC[LH_PROGRAM_APPEND; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_prepared [] /\ lh_indexed []` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LH_INDEXED; MEM; LH_PREPARED; LH_REGISTER; LH_LISTED; LH_BOUND_NAMES;
      LH_ENV_SUPPORT; LH_EXPORT]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_prepared (lh_record_run [] xs) /\ lh_indexed (lh_record_run [] xs)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_ALL_KEYS]; ALL_TAC] THEN
  SUBGOAL_THEN `lh_same_keys (lh_record_run [] xs) (lh_record_run (lh_record_run [] xs) ys) /\
                lh_prepared (lh_record_run (lh_record_run [] xs) ys)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LH_KEYS_RUN; LH_ALL_KEYS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LH_DECL; LH_INSTANCE_OK] THEN REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_PREPARED; LH_REGISTER; LH_SAME_KEYS]) THEN ASM_MESON_TAC[]);;
