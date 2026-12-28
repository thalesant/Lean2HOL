(* Methods are total representatives. Only legal answers at active
   positions matter. Compatibility compares ALL matching cross-pairs. *)
let LH_LEGAL_ANSWERS = new_definition
 `lh_legal_answers (s:(I,P,V,W)lh_system) (m:I#V->A->bool) w a <=>
    !p. p IN lh_positions s w ==> a p IN m (lh_input_at s w p)`;;

let LH_METHODS = new_definition
 `lh_methods (s:(I,P,V,W)lh_system) (m:I#V->A->bool) h <=>
    (!w a. lh_applicable s w /\ lh_legal_answers s m w a
           ==> h w a IN m (lh_out s w)) /\
    (!w a b. lh_applicable s w /\ lh_legal_answers s m w a /\
             lh_legal_answers s m w b /\
             (!p. p IN lh_positions s w ==> a p = b p)
             ==> h w a = h w b)`;;

let LH_COMPATIBLE = new_definition
 `lh_compatible (s:(I,P,V,W)lh_system) (m:I#V->A->bool) (h:W->(P->A)->A) <=>
    !w u a b. lh_applicable s w /\ lh_applicable s u /\
              lh_out s w = lh_out s u /\
              lh_legal_answers s m w a /\ lh_legal_answers s m u b /\
              (!p r. p IN lh_positions s w /\ r IN lh_positions s u /\
                     lh_input_at s w p = lh_input_at s u r ==> a p = b r)
              ==> h w a = h u b`;;

let LH_ANSWER_STEP = new_definition
 `lh_answer_step (s:(I,P,V,W)lh_system) (m:I#V->A->bool) h g z <=>
    ?w a. lh_applicable s w /\ lh_legal_answers s m w a /\
          (!p. p IN lh_positions s w ==> (lh_input_at s w p,a p) IN g) /\
          z = (lh_out s w,(h w a:A))`;;

let LH_ANSWERS = new_definition
 `lh_answers (s:(I,P,V,W)lh_system) (m:I#V->A->bool) h =
    lh_lfp (lh_answer_step s m h)`;;

let LH_ANSWER_MONO = prove
 (`!s:(I,P,V,W)lh_system m:I#V->A->bool h x y.
     x SUBSET y ==> lh_answer_step s m h x SUBSET lh_answer_step s m h y`,
  REWRITE_TAC[SUBSET; IN; LH_ANSWER_STEP] THEN
  REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`w:W`; `a:P->A`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let LH_ANSWER_CASES = prove
 (`!s:(I,P,V,W)lh_system m:I#V->A->bool h q y.
     (q,y) IN lh_answers s m h <=>
     ?w a. lh_applicable s w /\ lh_legal_answers s m w a /\
           (!p. p IN lh_positions s w ==> (lh_input_at s w p,a p) IN lh_answers s m h) /\
           q = lh_out s w /\ y = h w a`,
  REPEAT GEN_TAC THEN
  MP_TAC(AP_THM (MATCH_MP LH_LFP_FIXED
    (ISPECL [`s:(I,P,V,W)lh_system`;`m:I#V->A->bool`;`h:W->(P->A)->A`]
            LH_ANSWER_MONO)) `q:I#V,y:A`) THEN
  REWRITE_TAC[LH_ANSWERS; IN; LH_ANSWER_STEP; PAIR_EQ; ETA_AX]);;

let LH_ANSWER_INTRO = prove
 (`!s:(I,P,V,W)lh_system m:I#V->A->bool h w a.
     lh_applicable s w /\ lh_legal_answers s m w a /\
     (!p. p IN lh_positions s w ==> (lh_input_at s w p,a p) IN lh_answers s m h)
     ==> (lh_out s w,h w a) IN lh_answers s m h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[LH_ANSWER_CASES] THEN
  MAP_EVERY EXISTS_TAC [`w:W`; `a:P->A`] THEN ASM_REWRITE_TAC[]);;

let LH_ANSWER_TYPED = prove
 (`!s:(I,P,V,W)lh_system m:I#V->A->bool h q y.
     lh_methods s m h /\ (q,y) IN lh_answers s m h
     ==> q IN lh_generated s /\ y IN m q`,
  ONCE_REWRITE_TAC[LH_ANSWER_CASES] THEN
  REWRITE_TAC[LH_METHODS] THEN MESON_TAC[LH_GENERATED_INTRO]);;

let LH_ANSWER_INDUCT = prove
 (`!s:(I,P,V,W)lh_system m:I#V->A->bool h t.
     (!w a. lh_applicable s w /\ lh_legal_answers s m w a /\
            (!p. p IN lh_positions s w ==>
                 (lh_input_at s w p,a p) IN lh_answers s m h /\ t (lh_input_at s w p) (a p))
            ==> t (lh_out s w) (h w a))
     ==> !q y. (q,y) IN lh_answers s m h ==> t q y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`lh_answer_step (s:(I,P,V,W)lh_system) (m:I#V->A->bool) h`;
    `\z:(I#V)#A. (t:I#V->A->bool) (FST z) (SND z)`] LH_LFP_INDUCT) THEN
  REWRITE_TAC[LH_ANSWER_MONO; GSYM LH_ANSWERS] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN; LH_ANSWER_STEP;
              REWRITE_RULE[IN] IN_INTER; PAIR_EQ] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IN]);;

(* Choose in all active fibers at once, including for an infinite rule. *)
let LH_ANSWER_EXISTS = prove
 (`!s:(I,P,V,W)lh_system m:I#V->A->bool h.
     lh_methods s m h ==> !q. q IN lh_generated s ==> ?y. (q,y) IN lh_answers s m h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_GENERATED_INDUCT THEN
  X_GEN_TAC `w:W` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `a:P->A` o REWRITE_RULE[SKOLEM_THM_GEN])) THEN
  EXISTS_TAC `(h:W->(P->A)->A) w a` THEN MATCH_MP_TAC LH_ANSWER_INTRO THEN
  ASM_REWRITE_TAC[LH_LEGAL_ANSWERS] THEN ASM_MESON_TAC[LH_ANSWER_TYPED]);;

(* Induct on one computation. The competing computation stays arbitrary
   and may end with a different rule, with a different set of positions. *)
let LH_ANSWER_FUNCTIONAL = prove
 (`!s:(I,P,V,W)lh_system m:I#V->A->bool h.
     lh_compatible s m h ==>
     !q y. (q,y) IN lh_answers s m h ==> !z. (q,z) IN lh_answers s m h ==> y = z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_COMPATIBLE] THEN DISCH_TAC THEN
  MATCH_MP_TAC LH_ANSWER_INDUCT THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN ONCE_REWRITE_TAC[LH_ANSWER_CASES] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:W` (X_CHOOSE_THEN `b:P->A` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhand o concl)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let LH_ANSWER = new_definition
 `lh_answer (s:(I,P,V,W)lh_system) (m:I#V->A->bool) h q =
    @y. (q,y) IN lh_answers s m h`;;

let LH_ANSWER_GRAPH = prove
 (`!s:(I,P,V,W)lh_system m:I#V->A->bool h q.
     lh_methods s m h /\ q IN lh_generated s
     ==> (q,lh_answer s m h q) IN lh_answers s m h`,
  REWRITE_TAC[LH_ANSWER] THEN MESON_TAC[SELECT_AX; LH_ANSWER_EXISTS]);;

let LH_ANSWER_IN = prove
 (`!s:(I,P,V,W)lh_system m:I#V->A->bool h q.
     lh_methods s m h /\ q IN lh_generated s ==> lh_answer s m h q IN m q`,
  MESON_TAC[LH_ANSWER_GRAPH; LH_ANSWER_TYPED]);;

let LH_ANSWER_EQ = prove
 (`!s:(I,P,V,W)lh_system m:I#V->A->bool h q y.
     lh_methods s m h /\ lh_compatible s m h /\ q IN lh_generated s /\
     (q,y) IN lh_answers s m h ==> lh_answer s m h q = y`,
  MESON_TAC[LH_ANSWER_GRAPH; LH_ANSWER_FUNCTIONAL]);;

let LH_ANSWER_ROW = prove
 (`!s:(I,P,V,W)lh_system m:I#V->A->bool h w.
     lh_methods s m h /\ lh_compatible s m h /\ lh_applicable s w
     ==> lh_answer s m h (lh_out s w) = h w (lh_answer s m h o lh_input_at s w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_ANSWER_EQ THEN ASM_SIMP_TAC[LH_GENERATED_INTRO] THEN
  MATCH_MP_TAC LH_ANSWER_INTRO THEN
  ASM_REWRITE_TAC[LH_LEGAL_ANSWERS; o_THM] THEN
  ASM_MESON_TAC[LH_APPLICABLE; LH_ANSWER_GRAPH; LH_ANSWER_IN]);;

let LH_SOLVES = new_definition
 `lh_solves (s:(I,P,V,W)lh_system) (m:I#V->A->bool) h f <=>
    (!q. q IN lh_generated s ==> f q IN m q) /\
    (!w. lh_applicable s w ==> f (lh_out s w) = h w (f o lh_input_at s w))`;;

let LH_ANSWER_SOLVES = prove
 (`!s:(I,P,V,W)lh_system m:I#V->A->bool h.
     lh_methods s m h /\ lh_compatible s m h ==> lh_solves s m h (lh_answer s m h)`,
  SIMP_TAC[LH_SOLVES; LH_ANSWER_IN; LH_ANSWER_ROW]);;

let LH_SOLVES_UNIQUE = prove
 (`!s:(I,P,V,W)lh_system m:I#V->A->bool h f g.
     lh_methods s m h /\ lh_solves s m h f /\ lh_solves s m h g
     ==> !q. q IN lh_generated s ==> f q = g q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_SOLVES; LH_METHODS] THEN STRIP_TAC THEN
  MATCH_MP_TAC LH_GENERATED_INDUCT THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[LH_LEGAL_ANSWERS; o_THM] THEN ASM_MESON_TAC[LH_APPLICABLE]);;

(* Restricting the total representative gives literal uniqueness in
   HOL Light's dependent product. No off-domain equation is required. *)
let LH_RESTRICT_SOLUTION = prove
 (`!s:(I,P,V,W)lh_system m:I#V->A->bool h f.
     lh_methods s m h /\ lh_solves s m h f
     ==> lh_solves s m h (RESTRICTION (lh_generated s) f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_SOLVES; LH_METHODS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; LH_GENERATED_INTRO] THEN
  GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[LH_LEGAL_ANSWERS; o_THM; RESTRICTION] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LH_APPLICABLE]) THEN ASM_SIMP_TAC[]);;

let LH_DEPENDENT_RECURSION = prove
 (`!s:(I,P,V,W)lh_system m:I#V->A->bool h.
     lh_methods s m h /\ lh_compatible s m h
     ==> ?!f. f IN cartesian_product (lh_generated s) m /\
              (!w. lh_applicable s w ==> f (lh_out s w) = h w (f o lh_input_at s w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; GSYM CONJ_ASSOC; GSYM LH_SOLVES] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `RESTRICTION (lh_generated (s:(I,P,V,W)lh_system))
                            (lh_answer s (m:I#V->A->bool) h)` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
                 LH_RESTRICT_SOLUTION; LH_ANSWER_SOLVES];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `lh_generated (s:(I,P,V,W)lh_system)` THEN
    ASM_REWRITE_TAC[IN] THEN ASM_MESON_TAC[REWRITE_RULE[IN] LH_SOLVES_UNIQUE]]);;

(* Two useful ways of discharging the local obligation. *)
let LH_INJECTIVE_COMPATIBLE = prove
 (`!s:(I,P,V,W)lh_system m:I#V->A->bool h.
    lh_methods s m h /\
    (!w u. lh_applicable s w /\ lh_applicable s u /\ lh_out s w = lh_out s u
           ==> w = u)
    ==> lh_compatible s m h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_METHODS; LH_COMPATIBLE] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `w:W = u` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[]; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

let LH_PROOF_COMPATIBLE = prove
 (`!k:num->A->bool s:(I,P,V,W)lh_system c h.
     oc_sizes k /\ (!q. q IN lh_generated s ==> c q IN lh_class k 0) /\
     lh_methods s (\q. lh_el k (c q)) h
     ==> lh_compatible s (\q. lh_el k (c q)) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LH_METHODS; LH_COMPATIBLE] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (ISPECL [`k:num->A->bool`; `(c:I#V->A) (lh_out (s:(I,P,V,W)lh_system) w)`]
    LH_PROOF_UNIQUE) THEN
  ASM_MESON_TAC[LH_GENERATED_INTRO]);;
