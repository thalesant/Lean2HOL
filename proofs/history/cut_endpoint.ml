let LH_VARS_PREFIX = prove
 (`!bs l d js zs. LENGTH bs = l /\ APPEND (lh_vars l d) js = APPEND bs zs
      ==> bs = lh_vars l d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (lh_vars l d) = l` ASSUME_TAC THENL
   [REWRITE_TAC[LH_VARS; LENGTH_REVERSE; LENGTH_LIST_OF_SEQ]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [LIST_EQ] THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(AP_TERM `EL n:lh_term list->lh_term`
    (ASSUME `APPEND (lh_vars l d) js = APPEND bs zs`)) THEN
  ASM_REWRITE_TAC[EL_APPEND] THEN MESON_TAC[]);;

let LH_ENDPOINT_CANCEL = prove
 (`!n d c ls l p a back t.
    lh_weaken d p = lh_call c ls (lh_vars l d) /\
    lh_unwrite back n [] (lh_weaken n p) = lh_weaken n a /\
    lh_unwrite back n [] (lh_call c ls (lh_vars l n)) = lh_weaken n t
    ==> p = lh_call c ls (lh_vars l 0) /\ a = t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p = lh_call c ls (lh_vars l 0)` SUBST_ALL_TAC THENL
   [GEN_REWRITE_TAC BINOP_CONV [GSYM (SPEC `d:num` LH_WEAKEN_CANCEL)] THEN
    ASM_REWRITE_TAC[LH_WEAKEN_CALL; LH_WEAKEN_VARS];
    RULE_ASSUM_TAC(REWRITE_RULE[LH_WEAKEN_CALL; LH_WEAKEN_VARS]) THEN
    ASM_MESON_TAC[LH_WEAKEN_CANCEL]]);;

let LH_LOWER_SPINE = prove
 (`!n u names d.
    ((?i zs. lh_weaken n u = lh_apps (lh_var i) zs) \/
     (?c vs zs. lh_weaken n u = lh_call c vs zs /\ MEM c names /\ LENGTH zs = d))
    ==> (?i zs. u = lh_apps (lh_var i) zs) \/
        (?c vs zs. u = lh_call c vs zs /\ MEM c names /\ LENGTH zs = d)`,
  REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [DISJ1_TAC; DISJ2_TAC] THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `lh_rename (\i. i - n)` o
    check (fun th -> is_eq (concl th) && type_of(lhs(concl th)) = `:lh_term`)) THEN
  REWRITE_TAC[LH_WEAKEN_CANCEL; LH_CALL; LH_APPS_RENAME; LH_RENAME] THEN
  ASM_MESON_TAC[LENGTH_MAP]);;

let LH_ENDPOINT_VARS = prove
 (`!n u names l c ls bs js.
    ((?i zs. u = lh_apps (lh_var i) zs) \/
     (?f us zs. u = lh_call f us zs /\ MEM f names /\ LENGTH zs = l)) /\
    lh_call c ls bs = lh_weaken n u /\
    (?zs. APPEND (lh_vars l n) js = APPEND bs zs)
    ==> bs = lh_vars l n`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [UNDISCH_TAC `lh_call c ls bs = lh_weaken n u` THEN
    ASM_REWRITE_TAC[LH_CALL; LH_WEAKEN; LH_APPS_RENAME; LH_RENAME] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\t. lh_tip t []`) THEN
    REWRITE_TAC[LH_TIP_APPS; LH_TIP; PAIR_EQ; LH_TERM_DISTINCT];
    UNDISCH_TAC `lh_call c ls bs = lh_weaken n u` THEN
    ASM_REWRITE_TAC[LH_WEAKEN_CALL; LH_CALL_INJECTIVE] THEN
    ASM_MESON_TAC[LH_VARS_PREFIX; LENGTH_MAP]]);;

(* A surviving mark can reach the endpoint at a different binder depth.
   Cancel there, but invert the scan at the recorded site. *)
let LH_CUT_ENDPOINT = prove
 (`!e m r cap fs ps h ks hits wide vs q roots bundles i n a p d bs js.
    let links = lh_concat_map (lh_sibling_list q) ks in
    let priv = MAP FST links and l = LENGTH ps and ls = lh_formals m in
    let names = APPEND (MAP lh_name fs) priv and c = lh_name (EL i wide) in
    let site = lh_walk e (MAP lh_name fs) (ls,l) q n [] [] (lh_weaken n a) in
    lh_expansion e m r cap fs ps h ks hits wide vs /\
    lh_renaming e m fs ps ks hits wide q roots bundles /\
    lh_fresh e (lh_names wide) /\ i < LENGTH wide /\
    lh_absent priv (lh_weaken n a) /\ (!u. MEM u (FST site) ==> MEM u hits) /\
    SND site = lh_weaken n p /\
    ((?j zs. p = lh_apps (lh_var j) zs) \/
     (?f us zs. p = lh_call f us zs /\ MEM f names /\ LENGTH zs = l)) /\
    lh_call c ls bs = lh_weaken d p /\
    (?zs. APPEND (lh_vars l d) js = APPEND bs zs)
    ==> bs = lh_vars l d /\ p = lh_call c ls (lh_vars l 0) /\ a = lh_catalogue_call vs i`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let e = `e:lh_item list` and m = `m:num` and fs = `fs:lh_family list` and ps = `ps:lh_entry list`
  and q = `q:lh_instance->num->num` and n = `n:num` in
  let half = [`ks:lh_instance list`;`hits:lh_hit list`;`wide:lh_family list`] in
  let last = [q;`roots:lh_family list`;`bundles:(lh_family list)list`] in
  let links = `lh_concat_map (lh_sibling_list q) ks` in
  let priv = `MAP FST (lh_concat_map (lh_sibling_list q) ks)` in
  let back = mk_comb(`lh_back_address`,links) in
  SUBGOAL_THEN `bs = lh_vars (LENGTH (ps:lh_entry list)) d` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC LH_ENDPOINT_VARS THEN MAP_EVERY EXISTS_TAC [`p:lh_term`;
      `APPEND (MAP lh_name fs) (MAP FST (lh_concat_map (lh_sibling_list q) ks))`;
      `lh_name (EL i wide)`;`lh_formals m`;`js:lh_term list`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]] THEN
  MATCH_MP_TAC LH_ENDPOINT_CANCEL THEN MAP_EVERY EXISTS_TAC [n;`d:num`;
    list_mk_comb(`lh_back`,[priv;back;`LENGTH (ps:lh_entry list)`])] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`lh_weaken n a`;e;`MAP lh_name fs`;`lh_formals m,LENGTH (ps:lh_entry list)`;
      q;priv;back;n;`[]:lh_term list`;`[]:lh_term list`] LH_UNWALK) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF; SND; MAP; LH_APPS] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(SPECL ([e;m;fs;ps] @ half @ last) LH_BACK_ALL) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM ALL_MEM] THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[]];
      ASM_REWRITE_TAC[]];
    MP_TAC(SPECL ([e;m;`r:num->num`;`cap:num`;fs;ps;`h:lh_level`] @ half @ [`vs:lh_view list`]
      @ last @ [`i:num`]) LH_BACK_COORDINATE) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; MESON_TAC[]]]);;
