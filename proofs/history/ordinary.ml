(* A single step may check the same tuple more than once. All its
   instances read exactly the same predecessor table. *)
let LH_PAGES = new_definition
 `lh_pages c n a b ss = APPEND (CONS (lh_sig c n a) (lh_public_body c n b))
       (MAP (\s. lh_checked c (list_of_seq s n)) ss)`;;

let LH_ORDINARY_EXTEND = prove
 (`!catalog r cap e c n a b more out.
     lh_extend catalog r cap e (lh_ordinary c n a b) more out <=>
     ALL (\s. lh_ordinary_ok e s cap c n a b) (CONS r more) /\
     out = APPEND e (lh_pages c n a b (CONS r more))`,
  SUBGOAL_THEN `!ss c n a b.
    lh_concat_map (\s. lh_grants s (CONS (lh_sig c n a) (lh_public_body c n b))) ss =
    MAP (\s. lh_checked c (list_of_seq s n)) ss` ASSUME_TAC THENL
   [REWRITE_TAC[LH_CONCAT_MAP] THEN LIST_INDUCT_TAC THEN
    ASM_REWRITE_TAC[ITLIST; MAP] THEN REPEAT GEN_TAC THEN
    SPEC_TAC(`b:lh_body`,`b:lh_body`) THEN MATCH_MP_TAC LH_BODY_INDUCT THEN
    REWRITE_TAC[LH_GRANTS; ITLIST; LH_PUBLIC_BODY; LH_GRANT; LH_FORMAL_KEY; APPEND];
    REWRITE_TAC[LH_EXTEND; LH_TRANSACTION; LH_PAGES; ALL; APPEND_LCANCEL] THEN
    REPEAT GEN_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
      STRIP_TAC THEN EXISTS_TAC `CONS (lh_sig c n a) (lh_public_body c n b)` THEN
      ASM_REWRITE_TAC[]]]);;

let LH_BOUND_NAMES = new_definition
 `lh_bound_names e <=>
    !c. ((?ns. MEM (lh_checked c ns) e) \/ (?j b. MEM (lh_delta c j b) e) \/
         (?op. MEM (lh_roleof op c) e)) ==> ?n a. MEM (lh_sig c n a) e`;;

let LH_FRESH_KEY = prove
 (`!e c. lh_bound_names e /\ ~MEM lh_templates e /\ lh_fresh e [c] ==>
    (!ns. ~(lh_global c ns IN lh_vocab e)) /\
    (!ns. ~MEM (lh_checked c ns) e) /\ (!j b. ~MEM (lh_delta c j b) e)`,
  REWRITE_TAC[LH_BOUND_NAMES; LH_VOCAB; IN_ELIM_THM; LH_SYMBOL_INJ; LH_SYMBOL_DISTINCT;
    LH_FRESH_ONE] THEN MESON_TAC[]);;

let LH_PAGES_INFO = prove
 (`!c n a b ss.
    (!i j t. MEM (lh_sig i j t) (lh_pages c n a b ss) <=> i = c /\ j = n /\ t = a) /\
    (!i j t. MEM (lh_delta i j t) (lh_pages c n a b ss)
          <=> i = c /\ j = n /\ b = lh_open_def t) /\
    (!i ns. MEM (lh_checked i ns) (lh_pages c n a b ss)
          <=> i = c /\ ?s. MEM s ss /\ ns = list_of_seq s n) /\
    ~MEM lh_templates (lh_pages c n a b ss) /\ lh_ordinary_env (lh_pages c n a b ss)`,
  REPLICATE_TAC 3 GEN_TAC THEN MATCH_MP_TAC LH_BODY_INDUCT THEN
  REWRITE_TAC[LH_ORDINARY_ENV; LH_PAGES; MEM_APPEND; MEM; MEM_MAP; LH_PUBLIC_BODY;
    injectivity "lh_item"; distinctness "lh_item";
    injectivity "lh_body"; distinctness "lh_body"] THEN MESON_TAC[]);;

let LH_PAGES_BOUND = prove
 (`!e c n a b ss. lh_bound_names e ==> lh_bound_names (APPEND e (lh_pages c n a b ss))`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`c:num`;`n:num`;`a:lh_term`;`b:lh_body`;
    `ss:(num->num)list`] LH_PAGES_INFO) THEN REWRITE_TAC[LH_ORDINARY_ENV] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LH_BOUND_NAMES; MEM_APPEND] THEN MESON_TAC[]);;

let LH_PAGES_EXPORT = prove
 (`!e c n a b ss j. lh_bound_names e /\ ~MEM lh_templates e /\ lh_fresh e [c] /\
   lh_export (APPEND e (lh_pages c n a b ss)) j ==>
    lh_export e j \/
    ?s. MEM s ss /\ (j = lh_value_req c (list_of_seq s n) a \/
      ?t. b = lh_open_def t /\ j = lh_delta_req c (list_of_seq s n) a t)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`e:lh_item list`;`c:num`] LH_FRESH_KEY) THEN
  REWRITE_TAC[LH_EXPORT; MEM_APPEND; LH_PAGES_INFO; LH_FRESH_ONE] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
