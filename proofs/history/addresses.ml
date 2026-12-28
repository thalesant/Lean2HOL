let LH_ADDRESS = new_definition
 `lh_address v = (lh_levels v,lh_fixed_args v,lh_owner v)`;;

let LH_COPY_ADDRESS = prove
 (`!key ps vs q. lh_copy_view ps key vs ==>
    MAP SND (lh_sibling_list q key) = MAP lh_address vs`,
  MATCH_MP_TAC LH_KEY5_INDUCT THEN REWRITE_TAC[LH_COPY_VIEW; LH_PRIVATE_LIST; GSYM MAP_o] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LH_PARALLEL_MAP THEN
  FIRST_ASSUM(fun th -> let f,args = strip_comb(concl th) in
    if fst(dest_const f) = "ALL2" then EXISTS_TAC (hd args) else failwith "pair") THEN
  ASM_REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[LH_ADDRESS; LH_OWNER; LH_FIXED_ARGS; LH_LEVELS; SND]);;

let LH_ADDRESS_ORDER = prove
 (`!e m r cap fs ps h ks hits wide vs q.
    lh_expansion e m r cap fs ps h ks hits wide vs ==>
    MAP lh_address vs = APPEND
      (MAP (\f. (lh_formals m,lh_vars (LENGTH ps) 0,f)) fs)
      (MAP SND (lh_concat_map (lh_sibling_list q) ks))`,
  REWRITE_TAC[LH_EXPANSION; LET_DEF; LET_END_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[MAP_APPEND] THEN
  CONV_TAC SYM_CONV THEN BINOP_TAC THENL
   [MATCH_MP_TAC LH_PARALLEL_MAP THEN EXISTS_TAC `lh_original_view m ps` THEN
    ASM_REWRITE_TAC[LH_ORIGINAL_VIEW; LH_ADDRESS] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[LH_OWNER; LH_LEVELS; LH_FIXED_ARGS];
    GEN_REWRITE_TAC LAND_CONV [LH_MAP_FLAT] THEN MATCH_MP_TAC LH_FLATTEN THEN
    EXISTS_TAC `lh_copy_view ps` THEN ASM_REWRITE_TAC[] THEN MESON_TAC[LH_COPY_ADDRESS]]);;

let LH_ORIGIN_AT = prove
 (`!fs m ps links wide vs i.
    MAP lh_name wide = APPEND (MAP lh_name fs) (MAP FST links) /\
    MAP lh_address vs = APPEND
      (MAP (\f. (lh_formals m,lh_vars (LENGTH (ps:lh_entry list)) 0,f)) fs)
      (MAP SND links) /\ i < LENGTH wide
    ==> i < LENGTH vs /\
        (if i < LENGTH fs then
           lh_name (EL i wide) = lh_name (EL i fs) /\
           lh_address (EL i vs) = (lh_formals m,lh_vars (LENGTH ps) 0,EL i fs)
         else MEM (lh_name (EL i wide),lh_address (EL i vs)) links)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (wide:lh_family list) = LENGTH (fs:lh_family list) +
                    LENGTH (links:(num#lh_level list#lh_term list#lh_family)list) /\
                LENGTH (wide:lh_family list) = LENGTH (vs:lh_view list)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o AP_TERM `LENGTH:num list->num`) THEN
    FIRST_ASSUM(MP_TAC o AP_TERM `LENGTH:(lh_level list#lh_term list#lh_family)list->num`) THEN
    REWRITE_TAC[LENGTH_APPEND; LENGTH_MAP] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `i < LENGTH (vs:lh_view list)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `EL i:num list->num`) THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `EL i:(lh_level list#lh_term list#lh_family)list->
    lh_level list#lh_term list#lh_family`) THEN
  ASM_SIMP_TAC[EL_APPEND; LENGTH_MAP; EL_MAP] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[EL_MAP] THEN MESON_TAC[];
    SUBGOAL_THEN `i - LENGTH (fs:lh_family list) <
        LENGTH (links:(num#lh_level list#lh_term list#lh_family)list)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[EL_MAP] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[PAIR; MEM_EL]]]);;
