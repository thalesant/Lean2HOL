(* A rule name can carry a constructor, all fields and witnesses of legality.
   The index is part of the conclusion, even for a proof with erased value. *)
let LH_SYSTEM_INDUCT,LH_SYSTEM_RECURSION = define_type
 "lh_system = lh_rules (W->bool) (W->I#V) (W->P->bool) (W->P->I#V)";;

let LH_ENABLED = new_recursive_definition LH_SYSTEM_RECURSION
 `!ws:W->bool c:W->I#V j:W->P->bool d:W->P->I#V.
    lh_enabled (lh_rules ws c j d) = ws`;;

let LH_OUT = new_recursive_definition LH_SYSTEM_RECURSION
 `!ws:W->bool c:W->I#V j:W->P->bool d:W->P->I#V.
    lh_out (lh_rules ws c j d) = c`;;

let LH_POSITIONS = new_recursive_definition LH_SYSTEM_RECURSION
 `!ws:W->bool c:W->I#V j:W->P->bool d:W->P->I#V.
    lh_positions (lh_rules ws c j d) = j`;;

let LH_INPUT_AT = new_recursive_definition LH_SYSTEM_RECURSION
 `!ws:W->bool c:W->I#V j:W->P->bool d:W->P->I#V.
    lh_input_at (lh_rules ws c j d) = d`;;

let LH_GEN_STEP = new_definition
 `lh_gen_step (s:(I,P,V,W)lh_system) x q <=>
    ?w. lh_enabled s w /\
        (!p. p IN lh_positions s w ==> lh_input_at s w p IN x) /\
        q = lh_out s w`;;

let LH_GENERATED = new_definition
 `lh_generated (s:(I,P,V,W)lh_system) = lh_lfp (lh_gen_step s)`;;

let LH_APPLICABLE = new_definition
 `lh_applicable (s:(I,P,V,W)lh_system) w <=>
    lh_enabled s w /\
    (!p. p IN lh_positions s w ==> lh_input_at s w p IN lh_generated s)`;;

let LH_GEN_MONO = prove
 (`!s:(I,P,V,W)lh_system x y.
     x SUBSET y ==> lh_gen_step s x SUBSET lh_gen_step s y`,
  REWRITE_TAC[SUBSET; IN; LH_GEN_STEP] THEN MESON_TAC[]);;

let LH_GENERATED_CASES = prove
 (`!s:(I,P,V,W)lh_system q.
     q IN lh_generated s <=> ?w. lh_applicable s w /\ q = lh_out s w`,
  REPEAT GEN_TAC THEN
  MP_TAC(AP_THM (MATCH_MP LH_LFP_FIXED
    (ISPEC `s:(I,P,V,W)lh_system` LH_GEN_MONO)) `q:I#V`) THEN
  REWRITE_TAC[LH_APPLICABLE; LH_GENERATED; IN; LH_GEN_STEP; CONJ_ASSOC; ETA_AX]);;

let LH_GENERATED_INTRO = prove
 (`!s:(I,P,V,W)lh_system w.
     lh_applicable s w ==> lh_out s w IN lh_generated s`,
  MESON_TAC[LH_GENERATED_CASES]);;

let LH_GENERATED_INDUCT = prove
 (`!s:(I,P,V,W)lh_system t.
     (!w. lh_applicable s w /\
          (!p. p IN lh_positions s w ==> t (lh_input_at s w p))
          ==> t (lh_out s w))
     ==> !q. q IN lh_generated s ==> t q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[IN] THEN GEN_REWRITE_TAC I [GSYM(REWRITE_RULE[IN] SUBSET)] THEN
  REWRITE_TAC[LH_GENERATED; ETA_AX] THEN MATCH_MP_TAC LH_LFP_INDUCT THEN
  REWRITE_TAC[LH_GEN_MONO; GSYM LH_GENERATED] THEN
  REWRITE_TAC[SUBSET; IN; LH_GEN_STEP;
              REWRITE_RULE[IN] IN_INTER] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_APPLICABLE; IN]) THEN ASM_MESON_TAC[]);;

(* Transfer to a closed predicate without carrying generation hypotheses. *)
let LH_GENERATED_LEAST = prove
 (`!s:(I,P,V,W)lh_system x.
     (!w. lh_enabled s w /\
          (!p. p IN lh_positions s w ==> lh_input_at s w p IN x)
          ==> lh_out s w IN x)
     ==> lh_generated s SUBSET x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LH_GENERATED] THEN
  MATCH_MP_TAC LH_LFP_LEAST THEN REWRITE_TAC[SUBSET; IN; LH_GEN_STEP] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN]) THEN ASM_MESON_TAC[]);;
