(* Temporary declarations of a group of types. No equations are
   installed, so every use of an older scheme can be transported. *)
let LH_ONLY_SIGS = new_definition
 `lh_only_sigs e items <=>
    !z. MEM z items ==> ?c n a. z = lh_sig c n a /\ lh_fresh e [c]`;;

let LH_ONLY_STATIC = prove
 (`!e items r. lh_only_sigs e items ==> lh_static e (APPEND e (lh_permit r items))`,
  REWRITE_TAC[LH_ONLY_SIGS; LH_STATIC; LH_PERMIT; LH_NAMED; LH_FRESH_ONE; LH_DECL;
    LH_INSTANCE_OK; LH_GRANT_ITEM; MEM_APPEND; distinctness "lh_item"; injectivity "lh_item"]
  THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[distinctness "lh_item"];
    ASM_MESON_TAC[distinctness "lh_item"];
    ASM_MESON_TAC[distinctness "lh_item"];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(!t. MEM t items ==> ~(t = lh_templates)) /\
       (!j b. ~MEM (lh_sig c j b) items) /\ (!ns. ~MEM (lh_checked c ns) items)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[distinctness "lh_item"; injectivity "lh_item"];
      ASM_MESON_TAC[]]]);;

let LH_ONLY_EXPORT = prove
 (`!e items r j. lh_only_sigs e items /\ lh_bound_names e /\
    (!c n a m b. MEM (lh_sig c n a) items /\ MEM (lh_sig c m b) items ==> n = m) /\
    lh_export (APPEND e (lh_permit r items)) j /\ ~lh_export e j
    ==> ?c n a. MEM (lh_sig c n a) items /\ j = lh_value_req c (list_of_seq r n) a`,
  REWRITE_TAC[LH_ONLY_SIGS; LH_EXPORT; LH_PERMIT; MEM_APPEND; LH_GRANT_ITEM;
    LH_FRESH_ONE; distinctness "lh_item"; injectivity "lh_item"] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[LH_BOUND_NAMES; distinctness "lh_item";
    injectivity "lh_item"]);;
