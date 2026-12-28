(* Syntax of public records. A constructor belongs to its enclosing family.
   Parameters, indices, fields and result arguments are in binder order. *)
let LH_CTOR_INDUCT,LH_CTOR_RECURSION = define_type
 "lh_ctor = lh_con num (lh_entry list) (lh_entry list) (lh_term list)";;

let LH_FAM_INDUCT,LH_FAM_RECURSION = define_type
 "lh_family = lh_fam num (lh_entry list) (lh_entry list) lh_level (lh_ctor list)";;

let LH_SHAPE_INDUCT,LH_SHAPE_RECURSION = define_type
 "lh_shape = lh_plain | lh_child num (lh_entry list) (lh_term list)";;

(* Original owner, public levels and fixed arguments, specialized family
   in public syntax, one classification per field of each constructor. *)
let LH_VIEW_INDUCT,LH_VIEW_RECURSION = define_type
 "lh_view = lh_component lh_family (lh_level list) (lh_term list) lh_family ((lh_shape list)list)";;

let LH_ROLE_INDUCT,LH_ROLE_RECURSION = define_type
 "lh_role = lh_r_nat | lh_r_z | lh_r_s | lh_r_bool | lh_r_false | lh_r_true | lh_r_list | lh_r_nil | lh_r_cons | lh_r_char | lh_r_ofnat | lh_r_str | lh_r_oflist | lh_r_identity | lh_r_refl | lh_r_quot | lh_r_mk | lh_r_qlift | lh_r_qind | lh_r_add | lh_r_subtract | lh_r_mul | lh_r_pow | lh_r_div | lh_r_mod | lh_r_gcd | lh_r_land | lh_r_lor | lh_r_xor | lh_r_shl | lh_r_shr | lh_r_beq | lh_r_ble";;

(* A group records its arity, elimination level, peers in component order
   and the checked row templates in component/constructor order. *)
let LH_ITEM_INDUCT,LH_ITEM_RECURSION = define_type
 "lh_item = lh_sig num num lh_term | lh_delta num num lh_term | lh_block num (lh_family list) (num list) | lh_group num lh_level (lh_view list) (num list) (lh_term list) | lh_roleof lh_role num | lh_checked num (num list) | lh_templates";;

let LH_GOAL_INDUCT,LH_GOAL_RECURSION = define_type
 "lh_goal = lh_ctx (lh_entry list) | lh_eq (lh_entry list) lh_term lh_term lh_term | lh_field (lh_entry list) num lh_term lh_level num lh_term | lh_wh (lh_entry list) lh_term lh_term lh_term";;

let LH_CNAME = GEN_ALL (new_recursive_definition LH_CTOR_RECURSION
 `lh_cname (lh_con c ps ds js) = c`);;

let LH_FIELDS = GEN_ALL (new_recursive_definition LH_CTOR_RECURSION
 `lh_fields (lh_con c ps ds js) = ds`);;

let LH_RESULTS = GEN_ALL (new_recursive_definition LH_CTOR_RECURSION
 `lh_results (lh_con c ps ds js) = js`);;

let LH_NAME = GEN_ALL (new_recursive_definition LH_FAM_RECURSION
 `lh_name (lh_fam f ps ix h cs) = f`);;

let LH_PARS = GEN_ALL (new_recursive_definition LH_FAM_RECURSION
 `lh_pars (lh_fam f ps ix h cs) = ps`);;

let LH_INDICES = GEN_ALL (new_recursive_definition LH_FAM_RECURSION
 `lh_indices (lh_fam f ps ix h cs) = ix`);;

let LH_HEIGHT = GEN_ALL (new_recursive_definition LH_FAM_RECURSION
 `lh_height (lh_fam f ps ix h cs) = h`);;

let LH_CTORS = GEN_ALL (new_recursive_definition LH_FAM_RECURSION
 `lh_ctors (lh_fam f ps ix h cs) = cs`);;

let LH_OWNER = GEN_ALL (new_recursive_definition LH_VIEW_RECURSION
 `lh_owner (lh_component f us qs a ds) = f`);;

let LH_LEVELS = GEN_ALL (new_recursive_definition LH_VIEW_RECURSION
 `lh_levels (lh_component f us qs a ds) = us`);;

let LH_FIXED_ARGS = GEN_ALL (new_recursive_definition LH_VIEW_RECURSION
 `lh_fixed_args (lh_component f us qs a ds) = qs`);;

let LH_SPEC = GEN_ALL (new_recursive_definition LH_VIEW_RECURSION
 `lh_spec (lh_component f us qs a ds) = a`);;

let LH_SHAPES = GEN_ALL (new_recursive_definition LH_VIEW_RECURSION
 `lh_shapes (lh_component f us qs a ds) = ds`);;

let LH_VARS = new_definition
 `lh_vars n d = REVERSE (list_of_seq (\i. lh_var (d+i)) n)`;;

let LH_FORMALS = new_definition
 `lh_formals n = list_of_seq lh_param n`;;

let LH_CALL = new_definition
 `lh_call f us xs = lh_apps (lh_const_tm f us) xs`;;

let LH_EXT = new_definition
 `lh_ext g a = APPEND g [lh_assume a]`;;

(* During the assignment-independent elimination test use the template
   vocabulary. No transaction publishes this marker. *)
let LH_INSTANCE_OK = new_definition
 `lh_instance_ok e r c us <=>
    MEM lh_templates e \/ MEM (lh_checked c (MAP (lh_leval r) us)) e`;;

let LH_GRANT = new_recursive_definition LH_ITEM_RECURSION
 `(!r c n a. lh_grant r (lh_sig c n a) =
      [lh_checked c (MAP (lh_leval r) (lh_formals n))]) /\
  (!r c n b. lh_grant r (lh_delta c n b) = []) /\
  (!r n fs nr. lh_grant r (lh_block n fs nr) = []) /\
  (!r n v vs peers rows. lh_grant r (lh_group n v vs peers rows) = []) /\
  (!r k c. lh_grant r (lh_roleof k c) = []) /\
  (!r c ns. lh_grant r (lh_checked c ns) = []) /\
  (!r. lh_grant r lh_templates = [])`;;

let LH_GRANTS = new_definition
 `lh_grants r items = ITLIST (\i xs. APPEND (lh_grant r i) xs) items []`;;

let LH_PERMIT = new_definition
 `lh_permit r items = APPEND items (lh_grants r items)`;;

let LH_DECL = new_definition
 `lh_decl e m r cap c us a <=>
    lh_instance_ok e r c us /\
    ?n b. MEM (lh_sig c n b) e /\ lh_arguments n m r cap us /\
          a = lh_inst (lh_actuals us) b`;;

let LH_HAS = new_definition
 `lh_has p g x a <=> p (lh_eq g x x a)`;;

let LH_TYPE_EQ = new_definition
 `lh_type_eq r cap p g a b <=>
    ?u. lh_leval r u <= cap /\ p (lh_eq g a b (lh_sort_tm u))`;;

let LH_FORM = new_definition
 `lh_form r cap p g a <=> lh_type_eq r cap p g a a`;;

let LH_PI_PREM = new_definition
 `lh_pi_prem r cap p g a b <=>
    lh_form r cap p g a /\ lh_form r cap p (lh_ext g a) b`;;

let LH_LET_PREM = new_definition
 `lh_let_prem r cap p g a v b d <=>
    lh_form r cap p g a /\ lh_has p g v a /\
    lh_has p (APPEND g [lh_define a v]) b d`;;

(* Consume the actual signature, recording both formation premises per
   application, including the last application of a partial prefix. *)
let LH_SPINE = new_recursive_definition list_RECURSION
 `(!r cap p g f a b. lh_spine r cap p g f a [] b <=>
       a = b /\ lh_has p g f a) /\
  (!r cap p g f a x xs b. lh_spine r cap p g f a (CONS x xs) b <=>
       ?d t. a = lh_pi_tm d t /\ lh_pi_prem r cap p g d t /\
             lh_has p g f a /\ lh_has p g x d /\
             lh_spine r cap p g (lh_apply f x) (lh_plug x t) xs b)`;;

let LH_PREFIX = new_definition
 `lh_prefix e m r cap p g c us xs b <=>
    ?a. lh_decl e m r cap c us a /\
        lh_spine r cap p g (lh_const_tm c us) a xs b`;;

let LH_SORT_GUARD = new_definition
 `lh_sort_guard r cap u v <=> lh_lequiv u v /\ lh_leval r u < cap`;;

let LH_CONTEXT_RULE = new_definition
 `lh_context_rule r cap p z <=>
    z = lh_ctx [] \/
    (?g a. p (lh_ctx g) /\ lh_form r cap p g a /\ z = lh_ctx (lh_ext g a)) \/
    (?g a v. p (lh_ctx g) /\ lh_form r cap p g a /\ lh_has p g v a /\
             z = lh_ctx (APPEND g [lh_define a v]))`;;

let LH_CORE = new_definition
 `lh_core e m r cap p g x y t <=>
    (?i. x = lh_var i /\ y = x /\
          (lh_local g i (lh_assume t) \/ ?v. lh_local g i (lh_define t v))) \/
    (?u v. lh_sort_guard r cap u v /\ x = lh_sort_tm u /\
           y = lh_sort_tm v /\ t = lh_sort_tm (lh_succ u)) \/
    (?c us vs. x = lh_const_tm c us /\ y = lh_const_tm c vs /\
               lh_decl e m r cap c us t /\ ALL2 lh_lequiv us vs /\
               (?b. lh_decl e m r cap c vs b)) \/
    (?a a' b b' u v.
       lh_leval r u <= cap /\ lh_leval r v <= cap /\
       p (lh_eq g a a' (lh_sort_tm u)) /\
       p (lh_eq (lh_ext g a) b b' (lh_sort_tm v)) /\
       x = lh_pi_tm a b /\ y = lh_pi_tm a' b' /\
       t = lh_sort_tm (lh_imax_expr u v)) \/
    (?a a' b u u'. lh_type_eq r cap p g a a' /\
       lh_form r cap p (lh_ext g a) b /\ p (lh_eq (lh_ext g a) u u' b) /\
       x = lh_lam_tm a u /\ y = lh_lam_tm a' u' /\ t = lh_pi_tm a b) \/
    (?a b f h u v. lh_pi_prem r cap p g a b /\ p (lh_eq g f h (lh_pi_tm a b)) /\
       p (lh_eq g u v a) /\ x = lh_apply f u /\ y = lh_apply h v /\ t = lh_plug u b) \/
    (?a b v d. lh_let_prem r cap p g a v b d /\
       x = lh_let a v b /\ y = x /\ t = lh_plug v d) \/
    (?a. p (lh_eq g x y a) /\ lh_type_eq r cap p g a t) \/
    p (lh_eq g y x t) \/
    (?b. p (lh_eq g x b t) /\ p (lh_eq g b y t)) \/
    (?a b. lh_pi_prem r cap p g a b /\ t = lh_pi_tm a b /\ lh_has p g x t /\
           y = lh_lam_tm a (lh_apply (lh_weaken 1 x) (lh_var 0))) \/
    (lh_has p g t (lh_sort_tm lh_zero) /\ lh_has p g x t /\ lh_has p g y t)`;;

(* Traversal retains the actual result universe even after substitution
   into the tail. Skipping an unused binder needs no projection. *)
let LH_SINGLE = new_definition
 `lh_single e m r cap f us a c <=>
    ?n fs nr. MEM (lh_block n fs nr) e /\ MEM a fs /\
              lh_name a = f /\ lh_ctors a = [c] /\ lh_arguments n m r cap us`;;

let LH_LEGAL = new_definition
 `lh_legal r cap p g f x h i a <=>
    (?b. p (lh_field g f x h i (lh_pi_tm a b))) /\
    lh_form r cap p g a /\
    (lh_leval r h = 0 ==> ?u. lh_leval r u = 0 /\ lh_has p g a (lh_sort_tm u))`;;

let LH_TRAVERSE = new_definition
 `lh_traverse e m r cap p g f x h i t <=>
    (i = 0 /\ ?us a c ps js out.
       lh_single e m r cap f us a c /\ LENGTH ps = LENGTH (lh_pars a) /\
       LENGTH js = LENGTH (lh_indices a) /\ h = lh_lsub (lh_actuals us) (lh_height a) /\
       lh_has p g x (lh_call f us (APPEND ps js)) /\
       lh_prefix e m r cap p g (lh_cname c) us ps t /\
       lh_prefix e m r cap p g f us (APPEND ps js) out) \/
    (?j a b. i = SUC j /\ p (lh_field g f x h j (lh_pi_tm a b)) /\
       ((~lh_uses 0 b /\ t = lh_rename PRE b) \/
        (lh_legal r cap p g f x h j a /\ lh_has p g (lh_proj_tm f j x) a /\
         t = lh_plug (lh_proj_tm f j x) b)))`;;

let LH_PROJECT = new_definition
 `lh_project r cap p g x y t <=>
    ?f i u v h. x = lh_proj_tm f i u /\ y = lh_proj_tm f i v /\
      lh_legal r cap p g f u h i t /\
      (u = v \/ ?a b k. p (lh_eq g u v a) /\ lh_legal r cap p g f v k i b /\
                         lh_type_eq r cap p g t b)`;;

let LH_REBUILD = new_definition
 `lh_rebuild e m r cap p g f us ps z xs t <=>
    ?n fs nr a c.
      MEM (lh_block n fs nr) e /\ MEM f nr /\
      lh_single e m r cap f us a c /\ lh_indices a = [] /\
      LENGTH ps = LENGTH (lh_pars a) /\ t = lh_call f us ps /\
      xs = list_of_seq (\i. lh_proj_tm f i z) (LENGTH (lh_fields c)) /\
      lh_has p g z t /\
      (!i. i < LENGTH xs ==> ?d h. lh_legal r cap p g f z h i d /\
                                   lh_has p g (lh_proj_tm f i z) d) /\
      lh_prefix e m r cap p g (lh_cname c) us (APPEND ps xs) t`;;

let LH_STRUCT_ETA = new_definition
 `lh_struct_eta e m r cap p g x y t <=>
    ?f us ps xs a c. lh_rebuild e m r cap p g f us ps x xs t /\
       lh_single e m r cap f us a c /\ y = lh_call (lh_cname c) us (APPEND ps xs)`;;

let LH_PROJ_BETA = new_definition
 `lh_proj_beta e m r cap p g x y t <=>
    ?f us a c ps xs i z h out.
      lh_single e m r cap f us a c /\ LENGTH ps = LENGTH (lh_pars a) /\
      LENGTH xs = LENGTH (lh_fields c) /\ i < LENGTH xs /\
      z = lh_call (lh_cname c) us (APPEND ps xs) /\
      lh_prefix e m r cap p g (lh_cname c) us (APPEND ps xs) out /\
      x = lh_proj_tm f i z /\ y = EL i xs /\
      lh_legal r cap p g f z h i t /\ lh_has p g x t /\ lh_has p g y t`;;

let LH_UNFOLD = new_definition
 `lh_unfold e m r cap p g x y t <=>
    (?a b v d. lh_let_prem r cap p g a v b d /\ x = lh_let a v b /\
               y = lh_plug v b /\ t = lh_plug v d) \/
    (?a b v d. lh_pi_prem r cap p g a d /\ lh_has p g v a /\
               lh_has p (lh_ext g a) b d /\ x = lh_apply (lh_lam_tm a b) v /\
               y = lh_plug v b /\ t = lh_plug v d) \/
    (?i. x = lh_var i /\ lh_local g i (lh_define t y)) \/
    (?c n us b. x = lh_const_tm c us /\ lh_decl e m r cap c us t /\
                MEM (lh_delta c n b) e /\ y = lh_inst (lh_actuals us) b)`;;
