(* Transaction boundaries. The only items in the two temporary
   environments beyond the predecessor are family signatures. *)
let LH_FRESH = new_definition
 `lh_fresh e cs <=>
    PAIRWISE (\i j. ~(i = j)) cs /\
    (!i n a. MEM i cs ==> ~MEM (lh_sig i n a) e)`;;

let LH_NAMES = new_definition
 `lh_names fs = APPEND (MAP lh_name fs)
    (lh_concat_map (\f. MAP lh_cname (lh_ctors f)) fs)`;;

let LH_BINDERS = new_definition
 `lh_binders es <=> ALL (\e. ?a. e = lh_assume a) es`;;

let LH_ALIGN = new_recursive_definition list_RECURSION
 `(!r cap p g ys. lh_align r cap p g [] ys <=> ys = []) /\
  (!r cap p g z zs ys. lh_align r cap p g (CONS z zs) ys <=>
     ?a b bs. z = lh_assume a /\ ys = CONS (lh_assume b) bs /\
       lh_type_eq r cap p g a b /\ lh_align r cap p (lh_ext g a) zs bs)`;;

let LH_HEADER = new_definition
 `lh_header f = lh_close (lh_pars f) (lh_close (lh_indices f) (lh_sort_tm (lh_height f)))`;;

let LH_HEADERS = new_definition
 `lh_headers m fs = MAP (\f. lh_sig (lh_name f) m (lh_header f)) fs`;;

let LH_HEADER_OK = new_definition
 `lh_header_ok e m r cap ps h f <=>
    let p = lh_derives e m r cap in
    lh_lscope m (lh_height f) /\ lh_lequiv (lh_height f) h /\
    lh_align r cap p [] ps (lh_pars f) /\ lh_binders (lh_indices f) /\
    p (lh_ctx (APPEND (lh_pars f) (lh_indices f))) /\
    lh_form r cap p [] (lh_header f)`;;

let LH_CON_TAIL = new_definition
 `lh_con_tail m f ds js =
    lh_close ds (lh_call (lh_name f) (lh_formals m)
      (APPEND (lh_vars (LENGTH (lh_pars f)) (LENGTH ds)) js))`;;

let LH_CON_TYPE = new_recursive_definition LH_CTOR_RECURSION
 `!m f c ps ds js. lh_con_type m f (lh_con c ps ds js) =
      lh_close ps (lh_con_tail m f ds js)`;;

let LH_CON_SIGS = new_definition
 `lh_con_sigs m fs =
    lh_concat_map (\f. MAP (\c. lh_sig (lh_cname c) m (lh_con_type m f c)) (lh_ctors f)) fs`;;

let LH_FIELD_SIZE = new_recursive_definition list_RECURSION
 `(!p r cap h g. lh_field_size p r cap h g [] <=> T) /\
  (!p r cap h g z zs. lh_field_size p r cap h g (CONS z zs) <=>
    ?a u. z = lh_assume a /\ lh_leval r u <= cap /\ lh_has p g a (lh_sort_tm u) /\
          (lh_lequiv h lh_zero \/ lh_lle u h) /\
          lh_field_size p r cap h (lh_ext g a) zs)`;;

let LH_CTOR_OK = new_recursive_definition LH_CTOR_RECURSION
 `!e m r cap fs ps h f c qs ds js.
    lh_ctor_ok e m r cap fs ps h f (lh_con c qs ds js) <=>
      let p = lh_derives e m r cap in
      lh_align r cap p [] ps qs /\ p (lh_ctx (APPEND qs ds)) /\
      lh_field_size p r cap h qs ds /\ ALL (lh_absent (MAP lh_name fs)) js /\
      LENGTH js = LENGTH (lh_indices f) /\
      lh_prefix e m r cap p (APPEND qs ds) (lh_name f) (lh_formals m)
         (APPEND (lh_vars (LENGTH ps) (LENGTH ds)) js) (lh_sort_tm (lh_height f)) /\
      lh_has p qs (lh_con_tail m f ds js) (lh_sort_tm h)`;;

let LH_CHECK_FAMILIES = new_definition
 `lh_check_families e m r cap fs ps h <=>
    ~(fs = []) /\ lh_fresh e (lh_names fs) /\ lh_binders ps /\
    ALL (lh_header_ok e m r cap ps h) fs /\
    ALL (\f. ALL (lh_ctor_ok (APPEND e (lh_permit r (lh_headers m fs))) m r cap fs ps h f)
                 (lh_ctors f)) fs`;;

(* K.52 is per earlier sibling, including those with no constructors
   and those with impossible indices. N2 changes back to e. *)
let LH_K52 = new_definition
 `lh_k52 sigs m r cap ps us qs f <=>
    let a = lh_special ps us qs f in
    LENGTH qs = LENGTH (lh_pars f) /\
    lh_prefix sigs m r cap (lh_derives sigs m r cap) ps (lh_name f) us qs
              (lh_close (lh_indices a) (lh_sort_tm (lh_height a)))`;;

let LH_N2 = new_definition
 `lh_n2 e m r cap ps ix <=> lh_derives e m r cap (lh_ctx (APPEND ps ix))`;;

let LH_N3 = new_definition
 `lh_n3 h a <=> lh_lequiv (lh_height a) h`;;

let LH_Q1 = new_definition
 `lh_q1 r h a <=> lh_leval r (lh_height a) = lh_leval r h`;;

let LH_COPY_GUARDS = new_recursive_definition LH_KEY5_RECURSION
 `!e sigs m r cap ps h fs us qs.
    lh_copy_guards e sigs m r cap ps h (lh_nested fs us qs) <=>
      (?n nr. MEM (lh_block n fs nr) e /\ lh_arguments n m r cap us) /\
      ALL (\f. let a = lh_special ps us qs f in
        lh_k52 sigs m r cap ps us qs f /\
        lh_n2 e m r cap ps (lh_indices a) /\ lh_n3 h a /\ lh_q1 r h a) fs`;;

let LH_Q1_FROM_N3 = prove
 (`!r h a. lh_n3 h a ==> lh_q1 r h a`,
  SIMP_TAC[LH_N3; LH_Q1; LH_LEQUIV]);;

let LH_ORIGINAL_VIEW = new_definition
 `lh_original_view m ps f v <=>
    ?ss. v = lh_component f (lh_formals m) (lh_vars (LENGTH (ps:lh_entry list)) 0) f ss`;;

let LH_SIBLINGS = new_definition
 `lh_siblings fs vs <=> MAP lh_owner vs = fs`;;

let LH_COPY_VIEW = new_recursive_definition LH_KEY5_RECURSION
 `!ps fs us qs vs. lh_copy_view ps (lh_nested fs us qs) vs <=>
    lh_siblings fs vs /\
    ALL2 (\f v. ?ss. v = lh_component f us qs (lh_special ps us qs f) ss) fs vs`;;

let LH_EXPAND_CTOR = new_recursive_definition LH_CTOR_RECURSION
 `!e s p q rename c ps ds js b.
    lh_expand_ctor e s p q rename (lh_con c ps ds js) b <=>
      ?es. b = lh_con (rename c) ps es js /\ LENGTH es = LENGTH ds /\
           lh_close es (lh_sort_tm lh_zero) =
           SND (lh_walk e s p q 0 [] [] (lh_close ds (lh_sort_tm lh_zero)))`;;

let LH_EXPAND_FAM = new_recursive_definition LH_FAM_RECURSION
 `!e s p q rename f ps ix h cs b.
    lh_expand_fam e s p q rename (lh_fam f ps ix h cs) b <=>
      ?ds. b = lh_fam (rename f) ps ix h ds /\
           ALL2 (lh_expand_ctor e s p q rename) cs ds`;;

let LH_EXPANSION = new_definition
 `lh_expansion e m r cap fs ps h keys hits wide vs <=>
    ?q orig copies roots bundles.
      let s = MAP lh_name fs and p = (lh_formals m,LENGTH ps) in
      lh_discovery e s p q fs ps keys hits /\
      ALL (lh_copy_guards e (APPEND e (lh_permit r (lh_headers m fs))) m r cap ps h) keys /\
      ALL2 (lh_original_view m ps) fs orig /\ ALL2 (lh_copy_view ps) keys copies /\
      vs = APPEND orig (lh_concat_map I copies) /\
      ALL2 (lh_expand_fam e s p q I) fs roots /\
      ALL2 (\k bs. ALL2 (lh_expand_fam e s p q (q k)) (lh_bundle ps k) bs)
           keys bundles /\
      wide = APPEND roots (lh_concat_map I bundles)`;;

(* A stored signature is a telescope and terminal expression, a stored
   row records component, public constructor, method slot, shapes and RHS.
   The peer names are resolved fresh local constants while checking rows. *)
let LH_PACK_INDUCT,LH_PACK_RECURSION = define_type
 "lh_pack = lh_peers num lh_level (num list) (((lh_entry list)#lh_term)list) ((num#num#num#(lh_shape list)#lh_term)list)";;

let LH_STORED_SIG = new_definition
 `lh_stored_sig ps vs v r cap p i pair <=>
    let es = lh_peer_tel ps vs v i and ds = FST pair in
    let a = lh_peer_type ps vs v i and b = lh_close ds (SND pair) in
    p (lh_ctx es) /\ p (lh_ctx ds) /\ lh_align r cap p [] es ds /\
    lh_form r cap p [] a /\ lh_form r cap p [] b /\ lh_type_eq r cap p [] a b`;;

let LH_GENERATED_SIGS = new_definition
 `lh_generated_sigs n ps vs v peers =
    MAP (\i. lh_sig (EL i peers) n (lh_peer_type ps vs v i)) (lh_enum vs)`;;

let LH_STORED_SIGS = new_definition
 `lh_stored_sigs n peers tys =
    MAP (\i. lh_sig (EL i peers) n (lh_close (FST (EL i tys)) (SND (EL i tys))))
        (lh_enum peers)`;;

(* The method, arguments and actual recursive calls are fixed. A stored
   lambda can use different annotations. Compare each annotation in its
   own prefix and forbid new occurrences of peer names in the annotations. *)
let LH_ANSWER_MATCH = new_definition
 `lh_answer_match r cap p g us vs peers ss j x <=>
    let s = EL j ss and d = LENGTH ss in
    let es = lh_tren (lh_insert_prefix (lh_width vs) d j) (lh_inputs s) in
    ?bs. lh_align r cap p g es bs /\ p (lh_ctx (APPEND g bs)) /\
         lh_absent peers (lh_close bs (lh_sort_tm lh_zero)) /\
         x = lh_abstract bs (lh_answer_body us vs peers d j s)`;;

let LH_ROW_MATCH = new_definition
 `lh_row_match r cap p g us vs peers k row rhs <=>
    row = (FST (EL k (lh_rows vs)),lh_cname (lh_row_ctor vs k),k,
           lh_row_shapes vs k,rhs) /\
    let ss = lh_row_shapes vs k in
    ?args. ALL2 (lh_answer_match r cap p g us vs peers ss) (lh_children ss) args /\
           rhs = lh_apps (lh_select_method vs k (LENGTH ss))
                         (APPEND (lh_vars (LENGTH ss) 0) args)`;;

let LH_ROW_CHECK = new_definition
 `lh_row_check e n r cap ps vs v peers k row <=>
    let p = lh_derives e n r cap in
    let g = APPEND (lh_shared ps vs v)
              (lh_tren (\i. lh_width vs + i) (lh_fields (lh_row_ctor vs k))) in
    let t = lh_method_result vs k (lh_width vs) 0 in
    let body = lh_row_body (lh_formals n) vs peers k in
    p (lh_ctx g) /\ lh_has p g body t /\
    ?rhs. lh_row_match r cap p g (lh_formals n) vs peers k row rhs /\
          p (lh_eq g body rhs t)`;;

let LH_PACK_OK = new_recursive_definition LH_PACK_RECURSION
 `!e exp m r cap ps h wide vs n v peers tys rows.
    lh_pack_ok e exp m r cap ps h wide vs (lh_peers n v peers tys rows) <=>
      m <= n /\ lh_lscope n v /\ lh_elim exp m r cap wide h v /\
      LENGTH peers = LENGTH vs /\ lh_fresh e peers /\
      ALL2 (lh_stored_sig ps vs v r cap (lh_derives e n r cap)) (lh_enum vs) tys /\
      ALL2 (lh_row_check (APPEND e (lh_permit r (lh_generated_sigs n ps vs v peers)))
              n r cap ps vs v peers) (lh_enum (lh_rows vs)) rows`;;

let LH_PUBLISH = new_recursive_definition LH_PACK_RECURSION
 `!vs n v peers tys rows. lh_publish vs (lh_peers n v peers tys rows) =
    APPEND (lh_stored_sigs n peers tys)
       [lh_group n v vs peers (MAP (lh_row_body (lh_formals n) vs peers)
                                   (lh_enum (lh_rows vs)))]`;;

let LH_PEER_NAMES = new_recursive_definition LH_PACK_RECURSION
 `!n v peers tys rows. lh_peer_names (lh_peers n v peers tys rows) = peers`;;

let LH_NONREC = new_definition
 `lh_nonrec fs vs = MAP (\i. lh_name (EL i fs))
    (FILTER (\i. ALL (ALL (\s. s = lh_plain)) (lh_shapes (EL i vs))) (lh_enum fs))`;;

let LH_INSTALL = new_definition
 `lh_install e m r cap fs keys hits wide vs packs out <=>
    let ps = lh_pars (HD fs) and h = lh_height (HD fs) in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let pub = APPEND e (APPEND (lh_headers m fs)
                 (APPEND (lh_con_sigs m fs) [lh_block m fs (lh_nonrec fs vs)])) in
    lh_check_families e m r cap fs ps h /\
    lh_expansion e m r cap fs ps h keys hits wide vs /\
    lh_check_families e m r cap wide ps h /\
    lh_positive e exp m r cap wide ps h vs /\
    ~(packs = []) /\ lh_fresh pub (lh_concat_map lh_peer_names packs) /\
    ALL (lh_pack_ok (APPEND pub (lh_grants r (APPEND (lh_headers m fs) (lh_con_sigs m fs))))
                    exp m r cap ps h wide vs) packs /\
    out = APPEND pub (lh_concat_map (lh_publish vs) packs)`;;

let LH_ROW_COMPARISON = prove
 (`!e n r cap ps vs v peers k i c j ss rhs.
    lh_row_check e n r cap ps vs v peers k (i,c,j,ss,rhs)
    ==> j = k /\
        lh_derives e n r cap
          (lh_eq (APPEND (lh_shared ps vs v)
                    (lh_tren (\a. lh_width vs + a) (lh_fields (lh_row_ctor vs k))))
                 (lh_row_body (lh_formals n) vs peers k) rhs
                 (lh_method_result vs k (lh_width vs) 0))`,
  REWRITE_TAC[LH_ROW_CHECK; LH_ROW_MATCH; LET_DEF; LET_END_DEF; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
