(* Every theorem returned by the stage, including datatype packages. *)
let () =
  let results =
    [LH_SYMBOL_INDUCT; LH_SYMBOL_RECURSION; LH_SYMBOL_INJ; LH_SYMBOL_DISTINCT;
     LH_EVAL; LH_PUSH_AGREE; LH_EVAL_FREE; LH_EVAL_CLOSED; LH_PUSH_RENAME;
     LH_EVAL_RENAME; LH_EVAL_WEAKEN; LH_EVAL_LIFT; LH_EVAL_SUB; LH_EVAL_PLUG;
     LH_EVAL_INST; LH_EVAL_GROUND;
     LH_ENTRY_SAT; LH_FITS; LH_FITS_EMPTY; LH_ENTRY_SHIFT; LH_FORALL_INDEX;
     LH_FITS_SNOC; LH_FITS_EXT; LH_FITS_DEF; LH_SUB_FITS; LH_EVAL_ENTRY_SUB;
     LH_FITS_SUB; LH_SAT; LH_HOLDS; LH_HOLDS_SUB;
     LH_AGREES; LH_AGREES_REFL; LH_AGREES_TRANS; LH_READS; LH_EVAL_AGREE;
     LH_ENTRY_READS; LH_TREADS; LH_ENTRY_AGREE; LH_FITS_AGREE; LH_HOLDS_AGREE;
     LH_AT_SORT; LH_BINDER_VALUES; LH_BINDER_TYPES; LH_HOLDS_PI; LH_HOLDS_LAM;
     LH_AT_VALUE; LH_AT_FUNCTION; LH_HOLDS_APP; LH_HOLDS_BETA; LH_HOLDS_ETA;
     LH_HOLDS_LET; LH_PROOF_UNIQUE; LH_HOLDS_IRREL;
     LH_MEANING; LH_PREMISES; LH_PREM_EQ; LH_PREM_HAS; LH_FIELD_CONTRACT;
     LH_BLOCK_LAWS; LH_PRIMITIVE_LAWS; LH_SCHEMES; LH_STABLE; LH_STABLE_AGREE;
     LH_SELECT_SOUND;
     LH_REQUEST_INDUCT; LH_REQUEST_RECURSION; LH_MEETS; LH_SUPPORTED; LH_AGREES_AT;
     LH_MEETS_AGREE; LH_SIGNATURE; LH_EXTENSION; LH_LAW_USE; LH_OPERATION_USE;
     LH_VOCAB; LH_VALUES; LH_REALIZATION; LH_DECL_SOUND; LH_DELTA_SOUND; LH_COVERS;
     LH_SIGNATURE_REALIZATION;
     LH_HOLDS_VAR; LH_HOLDS_LOCAL; LH_HOLDS_SORT; LH_HOLDS_CONV; LH_HOLDS_SYM;
     LH_HOLDS_TRANS; LH_HOLDS_LEFT; LH_CORE_SOUND; LH_UNFOLD_SOUND;
     LH_EQUATION_SOUND; LH_RULE_SOUND; LH_DERIVATION_SOUND; LH_RELATIVE;
     LH_SOURCE_SOUND; LH_PATH_SOUND; LH_SORT_SEPARATION; LH_SIGNATURE_SOUND;
     LH_ORDINARY_ENV; LH_NO_FIELD_PREMISE; LH_NO_FIELDS; LH_NO_ROWS;
     LH_NO_PRIMITIVES; LH_ORDINARY_REALIZATION; LH_EMPTY_REALIZATION;
     LH_OPAQUE_NO_DELTA; LH_PUT; LH_PUT_AGREES; LH_INSTALL_VALUE; LH_BODY_VALUE;
     LH_BODY_ENTRIES; LH_INSTALL_BODY;
     LH_LEGAL_SUB; LH_LEGAL_SUB_FITS; LH_ADD_ASSUMPTION; LH_ADD_DEFINITION;
     LH_CHANGE_TYPE; LH_PROP_IN_CTX; LH_PROP_CONST; LH_CHECKED_LAW_USE;
     LH_CHECKED_OPERATION_USE;
     LH_PROPS; LH_PROOF_CTX; LH_IDENTITY_TY; LH_IDENTITY_TM; LH_P_CONTEXT;
     LH_P_TYPED; LH_H_CONTEXT; LH_P_WEAK; LH_H_TYPED; LH_IMAX_ZERO_CAST;
     LH_INNER_PI; LH_INNER_LAM; LH_PROP_EMPTY; LH_IDENTITY_PROP; LH_IDENTITY_ONE;
     LH_ALIAS_CTX; LH_ALIAS_CONTEXT; LH_ALIAS_EQ; LH_H_AT_ALIAS; LH_ALIAS_LET;
     LH_IDENTITY_VALUE; LH_LET_VALUE;
     LH_DEMO_HISTORY; LH_DEMO_ENV; LH_ORDINARY_CONS; LH_FRESH_ONE; LH_DEMO_ADMITTED;
     LH_DEMO_TABLE; LH_IDENTITY_STAR; LH_DEMO_REALIZATION; LH_DEMO_PUBLISHED;
     LH_DEMO_CONTEXT; LH_DEMO_UNINHABITED; LH_DEMO_DELTA; LH_DEMO_SEALED;
     LH_DEMO_APPLICATION;
     LH_TAG_EVIDENCE; LH_TAG_READ; LH_TAG_VALUE; LH_TAG_UNPACK; LH_MARKED_PROOF;
     LH_BLOCKED_PROOF; LH_FIELD_BLOCKS_K] in
  if List.length results <> 164 || List.length (List.sort_uniq compare results) <> 164
  then failwith "Stage 6 inventory";
  List.iter (fun th ->
    if hyp th <> [] || frees (concl th) <> [] then
      failwith ("Open stage 6 result: " ^ string_of_thm th)) results;;

let () =
  lh_check "LH_EVAL_FREE" LH_EVAL_FREE
    `!t k:num->A->bool w r d e.
        (!i. lh_uses i t ==> d i = e i)
        ==> lh_eval k w r d t = lh_eval k w r e t`;
  lh_check "LH_EVAL_SUB" LH_EVAL_SUB
    `!t k:num->A->bool w r d s.
        lh_eval k w r d (lh_sub s t) = lh_eval k w r (lh_eval k w r d o s) t`;
  lh_check "LH_EVAL_PLUG" LH_EVAL_PLUG
    `!k:num->A->bool w r d x b.
        lh_eval k w r d (lh_plug x b) =
        lh_eval k w r (lh_push (lh_eval k w r d x) d) b`;
  lh_check "LH_EVAL_INST" LH_EVAL_INST
    `!t k:num->A->bool w r d s.
        lh_eval k w r d (lh_inst s t) = lh_eval k w (lh_leval r o s) d t`;
  lh_check "LH_EVAL_GROUND" LH_EVAL_GROUND
    `!t k:num->A->bool w r s d.
        lh_eval k w s d (lh_ground r t) = lh_eval k w r d t`;
  lh_check "LH_FITS_EMPTY" LH_FITS_EMPTY
    `!k:num->A->bool w r d. lh_fits k w r [] d`;
  lh_check "LH_FITS_SNOC" LH_FITS_SNOC
    `!k:num->A->bool w r g e d x.
       lh_fits k w r (APPEND g [e]) (lh_push x d) <=>
       lh_fits k w r g d /\ lh_entry_sat k w r d x e`;
  lh_check "LH_FITS_SUB" LH_FITS_SUB
    `!k:num->A->bool w r d s g. lh_sub_fits k w r d s g <=>
         lh_fits k w r g (lh_eval k w r d o s)`;
  lh_check "LH_EVAL_AGREE" LH_EVAL_AGREE
    `!t s k:num->A->bool w v r.
       lh_agrees s w v /\ lh_reads s r t
       ==> !d. lh_eval k w r d t = lh_eval k v r d t`;
  lh_check "LH_FITS_AGREE" LH_FITS_AGREE
    `!s k:num->A->bool w v r g d. lh_agrees s w v /\ lh_treads s r g
       ==> (lh_fits k w r g d <=> lh_fits k v r g d)`;
  lh_check "LH_HOLDS_AGREE" LH_HOLDS_AGREE
    `!s k:num->A->bool w v r g x y a.
       lh_agrees s w v /\ lh_treads s r g /\
       lh_reads s r x /\ lh_reads s r y /\ lh_reads s r a
       ==> (lh_holds k w r g x y a <=> lh_holds k v r g x y a)`;
  lh_check "LH_HOLDS_PI" LH_HOLDS_PI
    `!k:num->A->bool w r g a a' b b' u v.
       oc_sizes k /\ lh_holds k w r g a a' (lh_sort_tm u) /\
       lh_holds k w r (lh_ext g a) b b' (lh_sort_tm v)
       ==> lh_holds k w r g (lh_pi_tm a b) (lh_pi_tm a' b')
                            (lh_sort_tm (lh_imax_expr u v))`;
  lh_check "LH_HOLDS_LAM" LH_HOLDS_LAM
    `!k:num->A->bool w r g a a' b x y u v.
       oc_sizes k /\ lh_holds k w r g a a' (lh_sort_tm u) /\
       lh_holds k w r (lh_ext g a) b b (lh_sort_tm v) /\
       lh_holds k w r (lh_ext g a) x y b
       ==> lh_holds k w r g (lh_lam_tm a x) (lh_lam_tm a' y) (lh_pi_tm a b)`;
  lh_check "LH_HOLDS_APP" LH_HOLDS_APP
    `!k:num->A->bool w r g a b f h x y u v.
       oc_sizes k /\ lh_holds k w r g a a (lh_sort_tm u) /\
       lh_holds k w r (lh_ext g a) b b (lh_sort_tm v) /\
       lh_holds k w r g f h (lh_pi_tm a b) /\ lh_holds k w r g x y a
       ==> lh_holds k w r g (lh_apply f x) (lh_apply h y) (lh_plug x b)`;
  lh_check "LH_HOLDS_BETA" LH_HOLDS_BETA
    `!k:num->A->bool w r g a b f x u v.
       oc_sizes k /\ lh_holds k w r g a a (lh_sort_tm u) /\
       lh_holds k w r (lh_ext g a) b b (lh_sort_tm v) /\
       lh_holds k w r (lh_ext g a) f f b /\ lh_holds k w r g x x a
       ==> lh_holds k w r g (lh_apply (lh_lam_tm a f) x) (lh_plug x f) (lh_plug x b)`;
  lh_check "LH_HOLDS_ETA" LH_HOLDS_ETA
    `!k:num->A->bool w r g a b f u v.
       oc_sizes k /\ lh_holds k w r g a a (lh_sort_tm u) /\
       lh_holds k w r (lh_ext g a) b b (lh_sort_tm v) /\
       lh_holds k w r g f f (lh_pi_tm a b)
       ==> lh_holds k w r g f (lh_lam_tm a (lh_apply (lh_weaken 1 f) (lh_var 0)))
                             (lh_pi_tm a b)`;
  lh_check "LH_HOLDS_LET" LH_HOLDS_LET
    `!k:num->A->bool w r g a v b t.
       lh_holds k w r g v v a /\ lh_holds k w r (APPEND g [lh_define a v]) b b t
       ==> lh_holds k w r g (lh_let a v b) (lh_plug v b) (lh_plug v t) /\
           lh_holds k w r g (lh_let a v b) (lh_let a v b) (lh_plug v t)`;
  lh_check "LH_MEETS_AGREE" LH_MEETS_AGREE
    `!j s k:num->A->bool w v r.
         lh_supported s r j /\ lh_agrees s w v /\ lh_meets k w r j ==> lh_meets k v r j`;
  lh_check "LH_EXTENSION" LH_EXTENSION
    `!k:num->A->bool w v s r old news.
       lh_signature k w r old /\ ALL (lh_supported s r) old /\ lh_agrees s w v
       ==> (lh_signature k v r (APPEND old news) <=> lh_signature k v r news)`;
  lh_check "LH_SIGNATURE_REALIZATION" LH_SIGNATURE_REALIZATION
    `!k:num->A->bool w r e m cap js.
       lh_covers e m cap js /\ lh_signature k w r js
       ==> lh_realization k w e m r cap`;
  lh_check "LH_DERIVATION_SOUND" LH_DERIVATION_SOUND
    `!k:num->A->bool w e m r cap q.
       oc_sizes k /\ lh_values k w r e /\ lh_schemes k w e m r cap q
       ==> lh_derives e m r cap SUBSET lh_meaning k w r q`;
  lh_check "LH_RELATIVE" LH_RELATIVE
    `!k:num->A->bool w e m r cap g x y a.
       oc_sizes k /\ lh_realization k w e m r cap /\
       lh_derives e m r cap (lh_eq g x y a) ==> lh_holds k w r g x y a`;
  lh_check "LH_SOURCE_SOUND" LH_SOURCE_SOUND
    `!k:num->A->bool w catalog ds e m r cap g x y a d.
       oc_sizes k /\ lh_realization k w e m r cap /\
       lh_source catalog ds e m r cap (lh_eq g x y a) /\ lh_fits k w r g d
       ==> lh_eval k w r d x = lh_eval k w r d y /\
           lh_eval k w r d x IN lh_el k (lh_eval k w r d a)`;
  lh_check "LH_PATH_SOUND" LH_PATH_SOUND
    `!k:num->A->bool w e m r cap g x y a.
       oc_sizes k /\ lh_realization k w e m r cap /\
       lh_path (lh_derives e m r cap) g x y a ==> lh_holds k w r g x y a`;
  lh_check "LH_SORT_SEPARATION" LH_SORT_SEPARATION
    `!k:num->A->bool w e m r cap g u v a d.
       oc_sizes k /\ lh_realization k w e m r cap /\
       lh_derives e m r cap (lh_eq g (lh_sort_tm u) (lh_sort_tm v) a) /\
       lh_fits k w r g d ==> lh_leval r u = lh_leval r v`;
  lh_check "LH_SIGNATURE_SOUND" LH_SIGNATURE_SOUND
    `!k:num->A->bool w js e m r cap g x y a d.
       oc_sizes k /\ lh_covers e m cap js /\ lh_signature k w r js /\
       lh_derives e m r cap (lh_eq g x y a) /\ lh_fits k w r g d
       ==> lh_sat k w r d x y a`;
  lh_check "LH_OPAQUE_NO_DELTA" LH_OPAQUE_NO_DELTA
    `!catalog e r cap c n a b more out i j u.
       lh_extend catalog r cap e (lh_ordinary c n a (lh_opaque_def b)) more out
       ==> (MEM (lh_delta i j u) out <=> MEM (lh_delta i j u) e)`;
  lh_check "LH_INSTALL_VALUE" LH_INSTALL_VALUE
    `!k:num->A->bool w r s js c ns a x.
       lh_signature k w r js /\ ALL (lh_supported s r) js /\
       ~(lh_global c ns IN s) /\ lh_reads s (lh_from_list ns) a /\
       (!d. x IN lh_el k (lh_eval k w (lh_from_list ns) d a))
       ==> lh_signature k (lh_put w (lh_global c ns) x) r
                        (APPEND js [lh_value_req c ns a])`;
  lh_check "LH_INSTALL_BODY" LH_INSTALL_BODY
    `!k:num->A->bool w e m cap s js c ns a b d publish.
       oc_sizes k /\ lh_realization k w e m (lh_from_list ns) cap /\
       lh_derives e m (lh_from_list ns) cap (lh_eq [] b b a) /\
       lh_signature k w (lh_from_list ns) js /\ ALL (lh_supported s (lh_from_list ns)) js /\
       ~(lh_global c ns IN s) /\ lh_reads s (lh_from_list ns) a /\
       lh_reads s (lh_from_list ns) b
       ==> lh_signature k (lh_put w (lh_global c ns) (lh_eval k w (lh_from_list ns) d b))
             (lh_from_list ns) (APPEND js (lh_body_entries publish c ns a b))`;
  lh_check "LH_LEGAL_SUB_FITS" LH_LEGAL_SUB_FITS
    `!k:num->A->bool w e m r cap g s h d.
       oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
       lh_legal_sub (lh_derives e m r cap) g s h
       ==> lh_sub_fits k w r d s h`;
  lh_check "LH_CHECKED_LAW_USE" LH_CHECKED_LAW_USE
    `!k:num->A->bool w e m r cap g s h d x y a.
       oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
       lh_legal_sub (lh_derives e m r cap) g s h /\
       lh_meets k w r (lh_law_req h x y a)
       ==> lh_sat k w r d (lh_sub s x) (lh_sub s y) (lh_sub s a)`;
  lh_check "LH_CHECKED_OPERATION_USE" LH_CHECKED_OPERATION_USE
    `!k:num->A->bool w e m r cap g s h d z is a.
       oc_sizes k /\ lh_realization k w e m r cap /\ lh_fits k w r g d /\
       lh_legal_sub (lh_derives e m r cap) g s h /\
       lh_meets k w r (lh_op_req z h is a)
       ==> w z (MAP (lh_eval k w r d) (MAP s is)) IN lh_el k (lh_eval k w r d (lh_sub s a))`;
  lh_check "LH_IDENTITY_PROP" LH_IDENTITY_PROP
    `!e r. lh_derives e 0 r 1 (lh_eq [] lh_identity_ty lh_identity_ty (lh_sort_tm lh_zero))`;
  lh_check "LH_IDENTITY_ONE" LH_IDENTITY_ONE
    `!e r. lh_derives e 0 r 1 (lh_eq [] lh_identity_tm lh_identity_tm lh_identity_ty)`;
  lh_check "LH_ALIAS_EQ" LH_ALIAS_EQ
    `!e r. lh_derives e 0 r 1 (lh_eq lh_alias_ctx (lh_var 0) (lh_var 2) (lh_sort_tm lh_zero))`;
  lh_check "LH_H_AT_ALIAS" LH_H_AT_ALIAS
    `!e r. lh_derives e 0 r 1 (lh_eq lh_alias_ctx (lh_var 1) (lh_var 1) (lh_var 0))`;
  lh_check "LH_ALIAS_LET" LH_ALIAS_LET
    `!e r. lh_derives e 0 r 1 (lh_eq lh_proof_ctx
        (lh_let (lh_sort_tm lh_zero) (lh_var 1) (lh_var 1)) (lh_var 0) (lh_var 1))`;
  lh_check "LH_IDENTITY_VALUE" LH_IDENTITY_VALUE
    `!k:num->A->bool w r d. oc_sizes k ==>
       lh_eval k w r d lh_identity_tm IN lh_el k (lh_eval k w r d lh_identity_ty)`;
  lh_check "LH_LET_VALUE" LH_LET_VALUE
    `!k:num->A->bool w r d. oc_sizes k /\ lh_fits k w r lh_proof_ctx d ==>
       lh_eval k w r d (lh_let (lh_sort_tm lh_zero) (lh_var 1) (lh_var 1)) = d 0 /\
       d 0 IN lh_el k (d 1)`;
  lh_check "LH_DEMO_ADMITTED" LH_DEMO_ADMITTED
    `!catalog r. lh_admitted catalog r 1 lh_demo_history lh_demo_env`;
  lh_check "LH_DEMO_REALIZATION" LH_DEMO_REALIZATION
    `!k:num->A->bool r. oc_sizes k ==> lh_realization k (lh_demo_table k) lh_demo_env 0 r 1`;
  lh_check "LH_DEMO_PUBLISHED" LH_DEMO_PUBLISHED
    `(!c n b. MEM (lh_delta c n b) lh_demo_env <=>
          c = 1 /\ n = 0 /\ b = lh_const_tm 0 []) /\
       MEM (lh_sig 2 0 (lh_sort_tm lh_zero)) lh_demo_env /\
       MEM (lh_sig 3 0 lh_identity_ty) lh_demo_env`;
  lh_check "LH_DEMO_CONTEXT" LH_DEMO_CONTEXT
    `!catalog r. lh_source catalog lh_demo_history lh_demo_env 0 r 1
                      (lh_ctx [lh_assume (lh_const_tm 0 [])])`;
  lh_check "LH_DEMO_UNINHABITED" LH_DEMO_UNINHABITED
    `!k:num->A->bool r. oc_sizes k
       ==> ~(?d. lh_fits k (lh_demo_table k) r [lh_assume (lh_const_tm 0 [])] d)`;
  lh_check "LH_DEMO_DELTA" LH_DEMO_DELTA
    `!catalog r. lh_source catalog lh_demo_history lh_demo_env 0 r 1
         (lh_eq [] (lh_const_tm 1 []) (lh_const_tm 0 []) (lh_sort_tm lh_zero))`;
  lh_check "LH_DEMO_SEALED" LH_DEMO_SEALED
    `!m r cap p g c us y a. c = 2 \/ c = 3
       ==> ~lh_unfold lh_demo_env m r cap p g (lh_const_tm c us) y a`;
  lh_check "LH_DEMO_APPLICATION" LH_DEMO_APPLICATION
    `!k:num->A->bool r d. oc_sizes k ==>
        lh_eval k (lh_demo_table k) r d (lh_const_tm 1 []) =
        lh_eval k (lh_demo_table k) r d (lh_const_tm 0 []) /\
        lh_eval k (lh_demo_table k) r d (lh_const_tm 1 []) IN
          lh_el k (lh_eval k (lh_demo_table k) r d (lh_sort_tm lh_zero))`;
  lh_check "LH_MARKED_PROOF" LH_MARKED_PROOF
    `!k:num->A->bool c a s. oc_sizes k /\ a IN lh_class k 0
       ==> lh_tag_read k c a (lh_star k,lh_tag_evidence c a s) = (a,s)`;
  lh_check "LH_BLOCKED_PROOF" LH_BLOCKED_PROOF
    `!k:num->A->bool c a i js. oc_sizes k /\ a IN lh_class k 0
       ==> lh_tag_read k c a (lh_star k,{}) = (a,{}) /\
           ~(lh_tag_read k c a (lh_star k,lh_tag_evidence c a {(i,js)}) =
             lh_tag_read k c a (lh_star k,{}))`;
  lh_check "LH_FIELD_BLOCKS_K" LH_FIELD_BLOCKS_K
    `!vs a c ps d ds js. ~lh_k_guard vs a (lh_con c ps (CONS d ds) js)`;;
