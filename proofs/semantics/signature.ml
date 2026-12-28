(* A numerical key selects a declaration's own level assignment.
   An operation carries the complete checking context and an ordered
   list of the local indices that are actually operands. *)
let LH_REQUEST_INDUCT,LH_REQUEST_RECURSION = define_type
 "lh_request = lh_value_req num (num list) lh_term | lh_delta_req num (num list) lh_term lh_term | lh_op_req lh_symbol (lh_entry list) (num list) lh_term | lh_law_req (lh_entry list) lh_term lh_term lh_term | lh_use_req (lh_symbol->bool) (lh_item list) num num";;

let LH_MEETS = new_recursive_definition LH_REQUEST_RECURSION
 `(!k:num->A->bool w r c ns a.
     lh_meets k w r (lh_value_req c ns a) <=>
       !d. w (lh_global c ns) [] IN lh_el k (lh_eval k w (lh_from_list ns) d a)) /\
  (!k w r c ns a b. lh_meets k w r (lh_delta_req c ns a b) <=>
       !d. w (lh_global c ns) [] = lh_eval k w (lh_from_list ns) d b /\
           w (lh_global c ns) [] IN lh_el k (lh_eval k w (lh_from_list ns) d a)) /\
  (!k w r z g is a. lh_meets k w r (lh_op_req z g is a) <=>
       ALL (\i. i < LENGTH g) is /\
       !d. lh_fits k w r g d ==> w z (MAP d is) IN lh_el k (lh_eval k w r d a)) /\
  (!k w r g x y a. lh_meets k w r (lh_law_req g x y a) <=>
       lh_holds k w r g x y a) /\
  (!k w r s e m cap. lh_meets k w r (lh_use_req s e m cap) <=>
       lh_stable k w s e m r cap)`;;

let LH_SUPPORTED = new_recursive_definition LH_REQUEST_RECURSION
 `(!s r c ns a. lh_supported s r (lh_value_req c ns a) <=>
       lh_global c ns IN s /\ lh_reads s (lh_from_list ns) a) /\
  (!s r c ns a b. lh_supported s r (lh_delta_req c ns a b) <=>
       lh_global c ns IN s /\ lh_reads s (lh_from_list ns) a /\ lh_reads s (lh_from_list ns) b) /\
  (!s r z g is a. lh_supported s r (lh_op_req z g is a) <=>
       z IN s /\ lh_treads s r g /\ lh_reads s r a) /\
  (!s r g x y a. lh_supported s r (lh_law_req g x y a) <=>
       lh_treads s r g /\ lh_reads s r x /\ lh_reads s r y /\ lh_reads s r a) /\
  (!s r t e m cap. lh_supported s r (lh_use_req t e m cap) <=> t SUBSET s)`;;

let LH_AGREES_AT = prove
 (`!s w:lh_symbol->A list->A v z. lh_agrees s w v /\ z IN s ==> w z = v z`,
  SIMP_TAC[LH_AGREES]);;

let LH_MEETS_AGREE = prove
 (`!j s k:num->A->bool w v r.
      lh_supported s r j /\ lh_agrees s w v /\ lh_meets k w r j ==> lh_meets k v r j`,
  MATCH_MP_TAC LH_REQUEST_INDUCT THEN REWRITE_TAC[LH_SUPPORTED; LH_MEETS] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[LH_AGREES_AT; LH_EVAL_AGREE];
    ASM_MESON_TAC[LH_AGREES_AT; LH_EVAL_AGREE];
    ASM_MESON_TAC[LH_AGREES_AT; LH_FITS_AGREE; LH_EVAL_AGREE];
    ASM_MESON_TAC[LH_HOLDS_AGREE];
    MATCH_MP_TAC LH_STABLE_AGREE THEN EXISTS_TAC `w:lh_symbol->A list->A` THEN
    ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[LH_AGREES; SUBSET]) THEN
    REWRITE_TAC[LH_AGREES] THEN ASM_MESON_TAC[]]);;

let LH_SIGNATURE = new_definition
 `lh_signature (k:num->A->bool) w r js <=> ALL (lh_meets k w r) js`;;

let LH_EXTENSION = prove
 (`!k:num->A->bool w v s r old news.
    lh_signature k w r old /\ ALL (lh_supported s r) old /\ lh_agrees s w v
    ==> (lh_signature k v r (APPEND old news) <=> lh_signature k v r news)`,
  REWRITE_TAC[LH_SIGNATURE; ALL_APPEND; GSYM ALL_MEM] THEN MESON_TAC[LH_MEETS_AGREE]);;

let LH_LAW_USE = prove
 (`!k:num->A->bool w r g x y a d s.
    lh_meets k w r (lh_law_req g x y a) /\ lh_sub_fits k w r d s g
    ==> lh_sat k w r d (lh_sub s x) (lh_sub s y) (lh_sub s a)`,
  REWRITE_TAC[LH_MEETS; LH_HOLDS_SUB] THEN MESON_TAC[LH_HOLDS_SUB]);;

let LH_OPERATION_USE = prove
 (`!k:num->A->bool w r z g is a d s.
    lh_meets k w r (lh_op_req z g is a) /\ lh_sub_fits k w r d s g
    ==> w z (MAP (lh_eval k w r d) (MAP s is)) IN lh_el k (lh_eval k w r d (lh_sub s a))`,
  REWRITE_TAC[LH_MEETS; LH_FITS_SUB; LH_EVAL_SUB; GSYM MAP_o] THEN MESON_TAC[]);;

(* The source interface selects the checked instances and schemes from
   an environment. It does not depend on a soundness derivation. *)
let LH_VOCAB = new_definition
 `lh_vocab e = {z |
    (?c ns. z = lh_global c ns /\ (MEM (lh_checked c ns) e \/ MEM lh_templates e)) \/
    (?role c. z = lh_global c [] /\ MEM (lh_roleof role c) e) \/
    (?role c. z = lh_global c [0] /\ MEM (lh_roleof role c) e /\
              MEM role [lh_r_list;lh_r_nil;lh_r_cons] /\
              lh_present e [lh_r_str;lh_r_oflist;lh_r_list;lh_r_nil;lh_r_cons;lh_r_char;lh_r_ofnat]) \/
    (?f i n fs nr. z = lh_projection f i /\ MEM (lh_block n fs nr) e /\
                    MEM f (MAP lh_name fs)) \/
    ((?n. z = lh_number n) /\ lh_present e lh_nat_roles) \/
    ((?bs. z = lh_bytes bs) /\
       lh_present e [lh_r_str;lh_r_oflist;lh_r_list;lh_r_nil;lh_r_cons;lh_r_char;lh_r_ofnat])}`;;

let LH_VALUES = new_definition
 `lh_values (k:num->A->bool) w r e <=>
    !c n a ns. MEM (lh_sig c n a) e /\ LENGTH ns = n /\
               (MEM (lh_checked c ns) e \/ MEM lh_templates e)
       ==> lh_meets k w r (lh_value_req c ns a) /\
           (!j b. MEM (lh_delta c j b) e ==> lh_meets k w r (lh_delta_req c ns a b))`;;

let LH_REALIZATION = new_definition
 `lh_realization (k:num->A->bool) w e m r cap <=>
    lh_values k w r e /\ lh_meets k w r (lh_use_req (lh_vocab e) e m cap)`;;

let LH_DECL_SOUND = prove
 (`!k:num->A->bool w e m r cap g c us vs a.
    lh_values k w r e /\ lh_decl e m r cap c us a /\ ALL2 lh_lequiv us vs
    ==> lh_holds k w r g (lh_const_tm c us) (lh_const_tm c vs) a`,
  REWRITE_TAC[LH_DECL; LH_ARGUMENTS; LH_LEVELS_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lh_meets (k:num->A->bool) w r (lh_value_req c (MAP (lh_leval r) us) b)`
  MP_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_VALUES; LH_INSTANCE_OK]) THEN ASM_MESON_TAC[LENGTH_MAP];
    REWRITE_TAC[LH_MEETS; LH_HOLDS; LH_SAT; LH_EVAL; LH_RESOLVE_LEVELS] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM LH_LEVELS_EQ]) THEN
    ASM_REWRITE_TAC[LH_EVAL_INST] THEN ASM_MESON_TAC[LH_LEVELS_EQ]]);;

(* Lookup uses the arity in the signature. Match any published body
   of that name, just as the raw delta rule does. Admitted histories
   publish it with the same arity, and do so only for open definitions. *)
let LH_DELTA_SOUND = prove
 (`!k:num->A->bool w e m r cap g c us a j b.
    lh_values k w r e /\ lh_decl e m r cap c us a /\ MEM (lh_delta c j b) e
    ==> lh_holds k w r g (lh_const_tm c us) (lh_inst (lh_actuals us) b) a`,
  REWRITE_TAC[LH_DECL; LH_ARGUMENTS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `lh_meets (k:num->A->bool) w r (lh_delta_req c (MAP (lh_leval r) us) b' b)`
    MP_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LH_VALUES; LH_INSTANCE_OK]) THEN
    ASM_MESON_TAC[LENGTH_MAP];
    ASM_REWRITE_TAC[LH_MEETS; LH_HOLDS; LH_SAT; LH_EVAL; LH_RESOLVE_LEVELS;
                    LH_EVAL_INST] THEN MESON_TAC[]]);;

(* A signature that supplies every enabled checked instance and the
   use-specific schemes induces a realization of the stage 5 rules. *)
let LH_COVERS = new_definition
 `lh_covers e m cap js <=>
    MEM (lh_use_req (lh_vocab e) e m cap) js /\
    (!c n a ns. MEM (lh_sig c n a) e /\ LENGTH ns = n /\
                (MEM (lh_checked c ns) e \/ MEM lh_templates e)
     ==> MEM (lh_value_req c ns a) js /\
         (!j b. MEM (lh_delta c j b) e ==> MEM (lh_delta_req c ns a b) js))`;;

let LH_SIGNATURE_REALIZATION = prove
 (`!k:num->A->bool w r e m cap js.
    lh_covers e m cap js /\ lh_signature k w r js
    ==> lh_realization k w e m r cap`,
  REWRITE_TAC[LH_COVERS; LH_SIGNATURE; GSYM ALL_MEM; LH_REALIZATION; LH_VALUES] THEN
  MESON_TAC[]);;
