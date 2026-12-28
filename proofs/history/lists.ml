let LH_MEM_FLAT = prove
 (`!xs f:A->B list y. MEM y (lh_concat_map f xs) <=> ?x. MEM x xs /\ MEM y (f x)`,
  REWRITE_TAC[LH_CONCAT_MAP] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITLIST; MEM_APPEND; MEM] THEN MESON_TAC[]);;

let LH_MEM_ENUM = prove
 (`!xs:A list i. MEM i (lh_enum xs) <=> i < LENGTH xs`,
  REWRITE_TAC[LH_ENUM; MEM_EXISTS_EL; LENGTH_LIST_OF_SEQ] THEN
  MESON_TAC[EL_LIST_OF_SEQ; I_THM]);;

let LH_PAIR_RIGHT = prove
 (`!xs:A list ys:B list p y.
    ALL2 p xs ys /\ MEM y ys ==> ?x. MEM x xs /\ p x y`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ALL2; MEM] THEN ASM_MESON_TAC[]);;

let LH_ROW_BOUNDS = prove
 (`!vs i j k. lh_row_at vs i j k ==>
     i < LENGTH vs /\ k < LENGTH (lh_ctors (lh_spec (EL i vs)))`,
  REWRITE_TAC[LH_ROW_AT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (i:num,k:num) (lh_rows vs)` MP_TAC THENL
   [ASM_MESON_TAC[MEM_EL];
    REWRITE_TAC[LH_ROWS; LH_MEM_FLAT; MEM_MAP; LH_MEM_ENUM; PAIR_EQ] THEN MESON_TAC[]]);;

let LH_SINGLETON_MAP = prove
 (`!xs:A list f:A->B x y. PAIRWISE (\i j. ~(i = j)) (MAP f xs) /\
      MEM x xs /\ MEM y xs /\ f x = f y ==> x = y`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; PAIRWISE; GSYM ALL_MEM; MEM; MEM_MAP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[]);;

let LH_GRANT_ITEM = prove
 (`!xs r t. MEM t (lh_grants r xs) <=>
   ?c n a. MEM (lh_sig c n a) xs /\ t = lh_checked c (list_of_seq r n)`,
  REWRITE_TAC[LH_GRANTS; GSYM LH_CONCAT_MAP; LH_MEM_FLAT] THEN
  SUBGOAL_THEN `!x r t. MEM t (lh_grant r x) <=>
    ?c n a. x = lh_sig c n a /\ t = lh_checked c (list_of_seq r n)` MP_TAC THENL
   [MATCH_MP_TAC LH_ITEM_INDUCT THEN REWRITE_TAC[LH_GRANT; LH_FORMAL_KEY; MEM;
      injectivity "lh_item"; distinctness "lh_item"] THEN MESON_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN MESON_TAC[]]);;

let LH_ISSUED = prove
 (`!ss items t. MEM t (lh_concat_map (\s. lh_grants s items) ss) <=>
     ?s c n a. MEM s ss /\ MEM (lh_sig c n a) items /\ t = lh_checked c (list_of_seq s n)`,
  REWRITE_TAC[LH_MEM_FLAT; LH_GRANT_ITEM] THEN MESON_TAC[]);;
