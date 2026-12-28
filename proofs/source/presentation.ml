(* Keep the decorated source on the left of each pair. The right side
   is purely numerical. No choice of a model or of a fresh expansion. *)
let LH_PRESENT_TERM = new_definition
 `lh_present_term r t = (t,lh_ground r t)`;;

let LH_PRESENT_TEL = new_definition
 `lh_present_tel r es = (es,lh_tground r es)`;;

let LH_NUM_GOAL = new_recursive_definition LH_GOAL_RECURSION
 `(!r g. lh_num_goal r (lh_ctx g) = lh_ctx (lh_tground r g)) /\
  (!r g x y t. lh_num_goal r (lh_eq g x y t) =
    lh_eq (lh_tground r g) (lh_ground r x) (lh_ground r y) (lh_ground r t)) /\
  (!r g f x u j t. lh_num_goal r (lh_field g f x u j t) =
    lh_field (lh_tground r g) f (lh_ground r x) (lh_numlevel (lh_leval r u)) j (lh_ground r t)) /\
  (!r g x y t. lh_num_goal r (lh_wh g x y t) =
    lh_wh (lh_tground r g) (lh_ground r x) (lh_ground r y) (lh_ground r t))`;;

let LH_NUM_CTOR = new_recursive_definition LH_CTOR_RECURSION
 `!r c ps ds js. lh_num_ctor r (lh_con c ps ds js) =
    lh_con c (lh_tground r ps) (lh_tground r ds) (MAP (lh_ground r) js)`;;

let LH_NUM_FAM = new_recursive_definition LH_FAM_RECURSION
 `!r f ps ix h cs. lh_num_fam r (lh_fam f ps ix h cs) =
    lh_fam f (lh_tground r ps) (lh_tground r ix) (lh_numlevel (lh_leval r h))
           (MAP (lh_num_ctor r) cs)`;;

let LH_NUM_SHAPE = new_recursive_definition LH_SHAPE_RECURSION
 `(!r. lh_num_shape r lh_plain = lh_plain) /\
  (!r i bs js. lh_num_shape r (lh_child i bs js) =
    lh_child i (lh_tground r bs) (MAP (lh_ground r) js))`;;

let LH_NUM_VIEW = new_recursive_definition LH_VIEW_RECURSION
 `!r f us qs a ss. lh_num_view r (lh_component f us qs a ss) =
    lh_component (lh_num_fam (lh_leval r o lh_actuals us) f)
      (MAP (lh_numlevel o lh_leval r) us) (MAP (lh_ground r) qs)
      (lh_num_fam r a) (MAP (MAP (lh_num_shape r)) ss)`;;

let LH_ASSOCIATED = new_definition
 `lh_associated c t <=>
    (?n a. t = lh_sig c n a \/ t = lh_delta c n a) \/
    (?n fs nr. t = lh_block n fs nr /\ MEM c (lh_names fs)) \/
    (?n v vs peers rows. t = lh_group n v vs peers rows /\ MEM c peers) \/
    (?k. t = lh_roleof k c)`;;

let LH_NUM_ITEM = new_recursive_definition LH_ITEM_RECURSION
 `(!r c n a. lh_num_item r (lh_sig c n a) = lh_sig c n (lh_ground r a)) /\
  (!r c n b. lh_num_item r (lh_delta c n b) = lh_delta c n (lh_ground r b)) /\
  (!r n fs nr. lh_num_item r (lh_block n fs nr) = lh_block n (MAP (lh_num_fam r) fs) nr) /\
  (!r n v vs peers rows. lh_num_item r (lh_group n v vs peers rows) =
    lh_group n (lh_numlevel (lh_leval r v)) (MAP (lh_num_view r) vs)
             peers (MAP (lh_ground r) rows)) /\
  (!r k c. lh_num_item r (lh_roleof k c) = lh_roleof k c) /\
  (!r c ns. lh_num_item r (lh_checked c ns) = lh_checked c ns) /\
  (!r. lh_num_item r lh_templates = lh_templates)`;;

let LH_FROM_LIST = new_definition
 `lh_from_list ns i = if i < LENGTH ns then EL i ns else 0`;;

let LH_RESOLVE = new_definition
 `lh_resolve e c ns =
    MAP (lh_num_item (lh_from_list ns)) (FILTER (lh_associated c) e)`;;

let LH_PRESENTATION = new_definition
 `lh_presentation (ds:(lh_tx#((num->num)list))list) e r z =
   (ds,e,{((c,ns),lh_resolve e c ns) | c ns | MEM (lh_checked c ns) e},z,lh_num_goal r z)`;;

let LH_PRESENT_SUB = prove
 (`!r s t. lh_present_term r (lh_sub s t) =
      (lh_sub s t,lh_sub (lh_ground r o s) (SND (lh_present_term r t)))`,
  REWRITE_TAC[LH_PRESENT_TERM; LH_SUB_GROUND]);;

let LH_PRESENT_TSUB = prove
 (`!r s es. lh_present_tel r (lh_tsub s es) =
      (lh_tsub s es,lh_tsub (lh_ground r o s) (SND (lh_present_tel r es)))`,
  REWRITE_TAC[LH_PRESENT_TEL; LH_TGROUND_SUB]);;

let LH_PRESENT_INST = prove
 (`!r s t es.
     SND (lh_present_term r (lh_inst s t)) = lh_ground (lh_leval r o s) t /\
     SND (lh_present_tel r (lh_tinst s es)) = lh_tground (lh_leval r o s) es`,
  REWRITE_TAC[LH_PRESENT_TERM; LH_PRESENT_TEL; LH_GROUND_INST; LH_TGROUND_INST]);;

let LH_PRESENT_OPEN = prove
 (`!r xs t es.
     lh_ground r (lh_open_many xs t) =
       lh_open_many (MAP (lh_ground r) xs) (lh_ground r t) /\
     lh_tground r (lh_topen xs es) =
       lh_topen (MAP (lh_ground r) xs) (lh_tground r es) /\
     lh_ground r (lh_close es t) = lh_close (lh_tground r es) (lh_ground r t)`,
  REWRITE_TAC[LH_GROUND; LH_TGROUND; LH_OPEN_MAP; LH_TOPEN_MAP; LH_CLOSE_MAP]);;

let LH_RESOLVE_LEVELS = prove
 (`!r us. lh_from_list (MAP (lh_leval r) us) = lh_leval r o lh_actuals us`,
  REWRITE_TAC[FUN_EQ_THM; LH_FROM_LIST; LH_ACTUALS; o_THM; LENGTH_MAP] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[EL_MAP; LH_LEVAL]);;

let LH_RESOLVE_INSTANCE = prove
 (`!c n t r us.
     lh_num_item (lh_from_list (MAP (lh_leval r) us)) (lh_sig c n t) =
     lh_sig c n (lh_ground r (lh_inst (lh_actuals us) t))`,
  REWRITE_TAC[LH_NUM_ITEM; LH_RESOLVE_LEVELS; LH_GROUND_INST]);;
