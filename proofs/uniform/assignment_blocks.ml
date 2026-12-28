(* All agreement lemmas keep the original written expressions. *)
let LH_BELOW_BOUNDS = prove
 (`!m r s. lh_agree_below m r s ==>
    !e cap g a u q.
    (lh_leval r u <= cap /\ lh_has (lh_derives e m s cap) g a (lh_sort_tm u) /\ q <=>
     lh_leval s u <= cap /\ lh_has (lh_derives e m s cap) g a (lh_sort_tm u) /\ q) /\
    (!b. lh_leval r u <= cap /\ lh_path (lh_derives e m s cap) g a b (lh_sort_tm u) /\ q <=>
         lh_leval s u <= cap /\ lh_path (lh_derives e m s cap) g a b (lh_sort_tm u) /\ q) /\
    (!b w. lh_leval r u <= cap /\ w /\ lh_path (lh_derives e m s cap) g a b (lh_sort_tm u) /\ q <=>
           lh_leval s u <= cap /\ w /\ lh_path (lh_derives e m s cap) g a b (lh_sort_tm u) /\ q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `lh_has (lh_derives e m s cap) g a (lh_sort_tm u)` THENL
   [SUBGOAL_THEN `lh_leval r u = lh_leval s u` (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[LH_BELOW_TAG]; ASM_REWRITE_TAC[LH_PATH]]);;

let lh_at_arity t =
  [MATCH_MP LH_BELOW_EQUAL t; MATCH_MP LH_BELOW_AT t; MATCH_MP LH_BELOW_DECL t;
   MATCH_MP LH_BELOW_ARGUMENTS t; MATCH_MP LH_BELOW_LAYERS t; MATCH_MP LH_BELOW_BOUNDS t;
   LH_FORM; LH_PREFIX; LET_DEF; LET_END_DEF];;

let LH_BELOW_ALIGN = prove
 (`!m r s. lh_agree_below m r s ==> !xs e cap g ys.
    lh_align r cap (lh_derives e m r cap) g xs ys <=>
    lh_align s cap (lh_derives e m s cap) g xs ys`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  FIRST_ASSUM(fun t ->
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP LH_BELOW_EQUAL t]) THEN
    ASM_REWRITE_TAC(LH_ALIGN :: lh_at_arity t)));;

let LH_BELOW_FIELD_SIZE = prove
 (`!m r s. lh_agree_below m r s ==> !xs e cap h g.
    lh_field_size (lh_derives e m r cap) r cap h g xs <=>
    lh_field_size (lh_derives e m s cap) s cap h g xs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  FIRST_ASSUM(fun t ->
    let eqs = lh_at_arity t @ map (fun th -> MATCH_MP th t) [] in
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP LH_BELOW_EQUAL t]) THEN
    ASM_REWRITE_TAC ([LH_FIELD_SIZE] @ eqs)));;

let LH_BELOW_HEADER_OK = prove
 (`!m r s. lh_agree_below m r s ==> !e cap ps h f.
    lh_header_ok e m r cap ps h f <=>
    lh_header_ok e m s cap ps h f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun t ->
    let eqs = lh_at_arity t @ map (fun th -> MATCH_MP th t) [LH_BELOW_ALIGN] in
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP LH_BELOW_EQUAL t]) THEN
    ASM_REWRITE_TAC ([LH_HEADER_OK] @ eqs)));;

let LH_BELOW_CTOR_OK = prove
 (`!m r s. lh_agree_below m r s ==> !c e cap fs ps h f.
    lh_ctor_ok e m r cap fs ps h f c <=>
    lh_ctor_ok e m s cap fs ps h f c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_CTOR_INDUCT THEN
  FIRST_ASSUM(fun t ->
    let eqs = lh_at_arity t @ map (fun th -> MATCH_MP th t) [LH_BELOW_ALIGN; LH_BELOW_FIELD_SIZE] in
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP LH_BELOW_EQUAL t]) THEN
    ASM_REWRITE_TAC ([LH_CTOR_OK] @ eqs)));;

let LH_BELOW_CHECK_FAMILIES = prove
 (`!m r s. lh_agree_below m r s ==> !e cap fs ps h.
    lh_check_families e m r cap fs ps h <=>
    lh_check_families e m s cap fs ps h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun t ->
    let eqs = lh_at_arity t @ map (fun th -> MATCH_MP th t) [LH_BELOW_HEADER_OK; LH_BELOW_CTOR_OK] in
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP LH_BELOW_EQUAL t]) THEN
    ASM_REWRITE_TAC ([LH_CHECK_FAMILIES; GSYM ALL_MEM] @ eqs)));;

let LH_BELOW_COPY_GUARDS = prove
 (`!m r s. lh_agree_below m r s ==> !k e sigs cap ps h.
    lh_copy_guards e sigs m r cap ps h k <=>
    lh_copy_guards e sigs m s cap ps h k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_KEY5_INDUCT THEN
  FIRST_ASSUM(fun t ->
    let eqs = lh_at_arity t @ map (fun th -> MATCH_MP th t) [] in
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP LH_BELOW_EQUAL t]) THEN
    ASM_REWRITE_TAC ([MESON[LH_Q1_FROM_N3] `!r h a. lh_n3 h a /\ lh_q1 r h a <=> lh_n3 h a`; LH_COPY_GUARDS; LH_K52; LH_N2] @ eqs)));;

let LH_BELOW_EXPANSION = prove
 (`!m r s. lh_agree_below m r s ==> !e cap fs ps h keys hits wide vs.
    lh_expansion e m r cap fs ps h keys hits wide vs <=>
    lh_expansion e m s cap fs ps h keys hits wide vs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun t ->
    let eqs = lh_at_arity t @ map (fun th -> MATCH_MP th t) [LH_BELOW_COPY_GUARDS] in
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP LH_BELOW_EQUAL t]) THEN
    ASM_REWRITE_TAC ([LH_EXPANSION; GSYM ALL_MEM] @ eqs)));;

let LH_BELOW_COMPACT = prove
 (`!m r s. lh_agree_below m r s ==> !e env cap h g k w a b.
    lh_leval r h = lh_leval s h ==>
    (lh_compact_domain (lh_derives e m r cap) (lh_derives env m r cap) r cap h g k w a b <=>
     lh_compact_domain (lh_derives e m s cap) (lh_derives env m s cap) s cap h g k w a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun t -> REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[LH_COMPACT_DOMAIN; MATCH_MP LH_BELOW_EQUAL t]) THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `lh_has (lh_derives env m s cap) k b (lh_sort_tm u)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `lh_leval r u = lh_leval s u` (fun th -> REWRITE_TAC[th]) THEN
  ASM_MESON_TAC[LH_BELOW_TAG]);;

let lh_scan_agreement ths =
  FIRST_ASSUM(fun t ->
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    let eqs = lh_at_arity t @ map (fun th -> MATCH_MP th t) ths in
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP LH_BELOW_EQUAL t]) THEN
    ASM_SIMP_TAC([LH_EXPOSE; LH_POS_FIELDS; LH_ENDPOINT] @ eqs));;

let LH_BELOW_EXPOSE = prove
 (`!m r s. lh_agree_below m r s ==>
    !bs e env cap fs ps h g k w a sh. lh_leval r h = lh_leval s h ==>
     (lh_expose e m r cap (lh_derives e m r cap) (lh_derives env m r cap)
          fs ps h g k w a bs sh <=>
      lh_expose e m s cap (lh_derives e m s cap) (lh_derives env m s cap)
          fs ps h g k w a bs sh)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  lh_scan_agreement [LH_BELOW_COMPACT]);;

let LH_BELOW_POS_FIELDS = prove
 (`!m r s. lh_agree_below m r s ==>
    !zs e env cap fs ps h g k w i js ss. lh_leval r h = lh_leval s h ==>
     (lh_pos_fields e m r cap (lh_derives e m r cap) (lh_derives env m r cap)
          fs ps h g k w i js zs ss <=>
      lh_pos_fields e m s cap (lh_derives e m s cap) (lh_derives env m s cap)
          fs ps h g k w i js zs ss)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  lh_scan_agreement [LH_BELOW_COMPACT; LH_BELOW_EXPOSE]);;

let LH_BELOW_POSITIVE = prove
 (`!m r s. lh_agree_below m r s ==> !e exp cap fs ps h vs.
    lh_leval r h = lh_leval s h ==>
     (lh_positive e exp m r cap fs ps h vs <=> lh_positive e exp m s cap fs ps h vs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun t -> REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LH_POSITIVE; MATCH_MP LH_BELOW_POS_FIELDS t]));;

let LH_BELOW_HEIGHT = prove
 (`!m r s. lh_agree_below m r s ==>
     !e cap fs ps h. lh_check_families e m r cap fs ps h ==> lh_leval r h = lh_leval s h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LH_CHECK_FAMILIES; GSYM ALL_MEM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_header_ok e m r cap ps h (HD fs)` MP_TAC THENL
   [MP_TAC(ISPEC `fs:lh_family list` list_CASES) THEN ASM_MESON_TAC[MEM; HD]; REWRITE_TAC[LH_HEADER_OK; LET_DEF; LET_END_DEF; LH_LEQUIV] THEN
    ASM_MESON_TAC[LH_BELOW_LEVEL]]);;
