(* A polymorphic derivation can have a different validation list at
   every assignment. Specialize the family itself at the chosen point. *)
let LH_WR_SYNTAX = new_definition
 `lh_wr_syntax e = FILTER (\i. ~(?c ns. i = lh_checked c ns)) e`;;

let LH_WR_COLLECT = prove
 (`!e. ?xs. !c ns. MEM (lh_checked c ns) e ==> MEM (c,ns) xs`,
  LIST_INDUCT_TAC THENL
   [EXISTS_TAC `[]:(num#num list)list` THEN REWRITE_TAC[MEM];
    FIRST_X_ASSUM(X_CHOOSE_TAC `xs:(num#num list)list`) THEN
    ASM_CASES_TAC `?c ns. h = lh_checked c ns` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `c:num` (X_CHOOSE_THEN `ns:num list` SUBST1_TAC)) THEN
      EXISTS_TAC `CONS (c,ns) (xs:(num#num list)list)` THEN
      REWRITE_TAC[MEM; injectivity "lh_item"; PAIR_EQ] THEN ASM_MESON_TAC[];
      EXISTS_TAC `xs:(num#num list)list` THEN REWRITE_TAC[MEM] THEN ASM_MESON_TAC[]]]);;

let LH_WR_AUXILIARY = prove
 (`!e env. lh_wr_syntax e = lh_wr_syntax env
    ==> ?xs. lh_wr_scope e (APPEND (lh_wr_keys xs) env)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i. ~(?c ns. i = lh_checked c ns) ==> (MEM i e <=> MEM i env)`
    ASSUME_TAC THENL
   [X_GEN_TAC `i:lh_item` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `MEM (i:lh_item)`) THEN
    ASM_REWRITE_TAC[LH_WR_SYNTAX; MEM_FILTER]; ALL_TAC] THEN
  MP_TAC(SPEC `e:lh_item list` LH_WR_COLLECT) THEN
  DISCH_THEN(X_CHOOSE_TAC `xs:(num#num list)list`) THEN
  EXISTS_TAC `xs:(num#num list)list` THEN
  REWRITE_TAC[LH_WR_SCOPE; LH_WR_KEYS; MEM_APPEND; MEM_MAP; LH_INSTANCE_OK;
              distinctness "lh_item"; injectivity "lh_item"] THEN
  ASM_SIMP_TAC[distinctness "lh_item"] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN DISJ1_TAC THEN EXISTS_TAC `(c:num),MAP (lh_leval r) us` THEN ASM_SIMP_TAC[FST; SND]);;

let LH_WR_POLYMORPHIC = prove
 (`!env m g a.
    (!s t. lh_wr_syntax (env s) = lh_wr_syntax (env t)) /\
    (!s. ?b. !n. b <= n ==> lh_has (lh_derives (env s) m s n) g a (lh_sort_tm lh_zero))
    ==> !r. lh_wr_status (env r) m r g a`,
  REWRITE_TAC[LH_WR_STATUS; LH_HAS] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "typing")) THEN
  MAP_EVERY X_GEN_TAC [`r:num->num`; `s:num->num`] THEN
  REMOVE_THEN "typing" (MP_TAC o SPEC `s:num->num`) THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num`) THEN ASM_CASES_TAC `s:num->num = r` THENL
   [MAP_EVERY EXISTS_TAC [`[]:(num#num list)list`; `b:num`] THEN
    ASM_REWRITE_TAC[LH_WR_KEYS; APPEND; MAP; ALL] THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP LH_WR_AUXILIARY o
      SPECL [`s:num->num`; `r:num->num`]) THEN
    DISCH_THEN(X_CHOOSE_TAC `xs:(num#num list)list`) THEN
    MAP_EVERY EXISTS_TAC [`xs:(num#num list)list`; `b:num`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[LH_WR_DERIVATION; LE_REFL]]);;

let LH_WR_NO_GRANTS = prove
 (`!items s. lh_wr_syntax (lh_grants s items) = []`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC (prove
    (`!l:lh_item list. (!x. ~MEM x l) ==> l = []`,
     LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THEN MESON_TAC[])) THEN
  REWRITE_TAC[LH_WR_SYNTAX; MEM_FILTER; LH_GRANT_ITEM] THEN MESON_TAC[]);;

let LH_WR_ERASE_ITEMS = prove
 (`!ss items. lh_wr_syntax (lh_concat_map (\s. lh_grants s items) ss) = []`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_CONCAT_MAP; ITLIST; LH_WR_SYNTAX; FILTER_APPEND;
    FILTER; REWRITE_RULE[LH_WR_SYNTAX] LH_WR_NO_GRANTS; APPEND] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_WR_SYNTAX; LH_CONCAT_MAP]) THEN ASM_REWRITE_TAC[]);;

let LH_WR_ERASE_RUN = prove
 (`!l e. lh_wr_syntax (lh_wr_run e l) =
     APPEND (lh_wr_syntax e) (lh_wr_syntax (lh_concat_map I (MAP (\a. FST (SND a)) l)))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_WR_RUN; MAP; LH_WR_SYNTAX; LH_CONCAT_MAP;
    ITLIST; FILTER; APPEND_NIL; I_THM; FILTER_APPEND] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_WR_SYNTAX; LH_CONCAT_MAP]) THEN
  ASM_REWRITE_TAC[LH_WR_ITEMS; FILTER_APPEND; REWRITE_RULE[LH_WR_SYNTAX] LH_WR_ERASE_ITEMS;
                  APPEND_NIL; APPEND_ASSOC; I_THM]);;

let LH_WR_PUBLIC_ITEMS = new_recursive_definition LH_TX_RECURSION
 `(!c n a b. lh_wr_public_items (lh_ordinary c n a b) =
     CONS (lh_sig c n a) (lh_public_body c n b)) /\
  (!m fs ks hits wide vs packs. lh_wr_public_items (lh_inductives m fs ks hits wide vs packs) =
     APPEND (APPEND (lh_headers m fs)
               (APPEND (lh_con_sigs m fs) [lh_block m fs (lh_nonrec fs vs)]))
            (lh_concat_map (lh_publish vs) packs)) /\
  (!ks cs. lh_wr_public_items (lh_designation ks cs) = MAP2 lh_roleof ks cs) /\
  (!k c n a b. lh_wr_public_items (lh_builtin k c n a b) =
     CONS (lh_sig c n a) (CONS (lh_roleof k c) (lh_public_body c n b)))`;;

let LH_WR_DETERMINED = prove
 (`!tx catalog e r cap items.
    lh_submitted_tx catalog e r cap tx (APPEND e items) ==> items = lh_wr_public_items tx`,
  MATCH_MP_TAC LH_TX_INDUCT THEN
  REWRITE_TAC[LH_WR_TRANSACTION; LH_WR_INSTALL; LH_DESIGNATE; LH_WR_PUBLIC_ITEMS;
              LET_DEF; LET_END_DEF; GSYM APPEND_ASSOC; APPEND_LCANCEL] THEN
  REPEAT STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let LH_WR_PUBLIC_LIST = prove
 (`!l catalog cap e. lh_wr_history catalog cap e l
    ==> MAP (\a. FST (SND a)) l = MAP lh_wr_public_items (MAP FST l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_WR_HISTORY; LH_WR_STEP; MAP; CONS_11] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM ALL_MEM]) THEN
    MP_TAC(ISPEC `SND(SND(h:lh_tx#lh_item list#(num->num)list))` list_CASES) THEN
    ASM_MESON_TAC[MEM; LH_WR_DETERMINED];
    ASM_MESON_TAC[]]);;

let LH_WR_EXPANDED = new_definition
 `lh_wr_expanded l m fs s =
    APPEND (lh_wr_run [] (l s)) (lh_permit s (lh_headers m fs))`;;

let LH_WR_EXPANDED_SYNTAX = prove
 (`!l txs catalog m fs s cap.
    lh_wr_history catalog cap [] (l s) /\ MAP FST (l s) = txs
    ==> lh_wr_syntax (lh_wr_expanded l m fs s) =
        APPEND (lh_wr_syntax (lh_concat_map I (MAP lh_wr_public_items txs)))
               (lh_wr_syntax (lh_headers m fs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LH_WR_PUBLIC_LIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[LH_WR_EXPANDED; LH_PERMIT; LH_WR_SYNTAX; FILTER_APPEND;
      REWRITE_RULE[LH_WR_SYNTAX] LH_WR_NO_GRANTS; REWRITE_RULE[LH_WR_SYNTAX] LH_WR_ERASE_RUN;
      FILTER; APPEND; APPEND_NIL]);;

let LH_SOURCE_STATUS = prove
 (`!l txs catalog m fs g a.
    (!s. MAP FST (l s) = txs /\
         ?b. lh_wr_history catalog b [] (l s) /\
           lh_has (lh_derives (lh_wr_expanded l m fs s) m s b) g a (lh_sort_tm lh_zero))
    ==> !r. lh_wr_status (lh_wr_expanded l m fs r) m r g a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_WR_POLYMORPHIC THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `!s. lh_wr_syntax (lh_wr_expanded l m fs s) =
        APPEND (lh_wr_syntax (lh_concat_map I (MAP lh_wr_public_items txs)))
               (lh_wr_syntax (lh_headers m fs))`
      (fun th -> REWRITE_TAC[th]) THEN
    GEN_TAC THEN MATCH_MP_TAC LH_WR_EXPANDED_SYNTAX THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:num->num`) THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`catalog:lh_item list->lh_role->num->lh_term->bool`; `b:num`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `s:num->num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `s:num->num`) THEN
    REWRITE_TAC[LH_HAS] THEN MESON_TAC[LH_WR_LIFT]]);;
