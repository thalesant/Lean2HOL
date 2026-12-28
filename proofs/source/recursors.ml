(* Generated syntax. Component and row numbers are positions in ordered
   lists. Variables are counted backwards from the end of each prefix. *)
let LH_ENUM = new_definition
 `lh_enum (xs:A list) = list_of_seq I (LENGTH xs)`;;

let LH_ROWS = new_definition
 `lh_rows vs = lh_concat_map
    (\i. MAP (\j. i,j) (lh_enum (lh_ctors (lh_spec (EL i vs))))) (lh_enum vs)`;;

let LH_WIDTH = new_definition
 `lh_width vs = LENGTH vs + LENGTH (lh_rows vs)`;;

let LH_PCOUNT = new_definition
 `lh_pcount vs = LENGTH (lh_fixed_args (HD vs))`;;

let LH_AT_POS = new_definition
 `lh_at_pos n i = lh_var (n - SUC i)`;;

let LH_ROW_CTOR = new_definition
 `lh_row_ctor vs k =
    EL (SND (EL k (lh_rows vs))) (lh_ctors (lh_spec (EL (FST (EL k (lh_rows vs))) vs)))`;;

let LH_ROW_SHAPES = new_definition
 `lh_row_shapes vs k =
    EL (SND (EL k (lh_rows vs))) (lh_shapes (EL (FST (EL k (lh_rows vs))) vs))`;;

let LH_CHILDREN = new_definition
 `lh_children ds = FILTER (\j. ~(EL j ds = lh_plain)) (lh_enum ds)`;;

let LH_TARGET = new_recursive_definition LH_SHAPE_RECURSION
 `(lh_target lh_plain = 0) /\ (!i bs js. lh_target (lh_child i bs js) = i)`;;

let LH_INPUTS = new_recursive_definition LH_SHAPE_RECURSION
 `(lh_inputs lh_plain = []) /\ (!i bs js. lh_inputs (lh_child i bs js) = bs)`;;

let LH_CHILD_ARGS = new_recursive_definition LH_SHAPE_RECURSION
 `(lh_child_args lh_plain = []) /\ (!i bs js. lh_child_args (lh_child i bs js) = js)`;;

let LH_ABSTRACT = new_definition
 `lh_abstract es b = ITLIST (\e t. lh_lam_tm (@a. e = lh_assume a) t) es b`;;

(* Embed p, x[0..j) into p, L[0..w), x[0..d), where d may include
   hypotheses. The input telescope is lifted over this renaming. *)
let LH_INSERT_PREFIX = new_definition
 `lh_insert_prefix w d j i = (d-j) + i + (if i < j then 0 else w)`;;

let LH_CHILD_BODY = new_definition
 `lh_child_body w d j s f =
    let n = LENGTH (lh_inputs s) in
    let u = ITER n lh_rup (lh_insert_prefix w d j) in
    lh_apply (lh_apps f (MAP (lh_rename u) (lh_child_args s)))
             (lh_apps (lh_at_pos (n+d) j) (lh_vars n 0))`;;

let LH_IH = new_definition
 `lh_ih w d j s =
    lh_close (lh_tren (lh_insert_prefix w d j) (lh_inputs s))
      (lh_child_body w d j s
        (lh_at_pos (LENGTH (lh_inputs s)+d+w) (lh_target s)))`;;

let LH_ANSWER_BODY = new_definition
 `lh_answer_body us vs peers d j s =
    lh_child_body (lh_width vs) d j s
      (lh_call (EL (lh_target s) peers) us
        (lh_vars (lh_pcount vs + lh_width vs) (LENGTH (lh_inputs s)+d)))`;;

let LH_RECUR_CALL = new_definition
 `lh_recur_call us vs peers d j s =
    lh_abstract (lh_tren (lh_insert_prefix (lh_width vs) d j) (lh_inputs s))
      (lh_answer_body us vs peers d j s)`;;

let LH_SELECT_METHOD = new_definition
 `lh_select_method vs k d = lh_at_pos (d + LENGTH (lh_rows vs)) k`;;

let LH_ROW_BODY = new_definition
 `lh_row_body us vs peers k =
    let ss = lh_row_shapes vs k in
    let d = LENGTH ss in
    lh_apps (lh_select_method vs k d)
      (APPEND (lh_vars d 0)
        (MAP (\j. lh_recur_call us vs peers d j (EL j ss)) (lh_children ss)))`;;

(* Indices and the major at depth w after the parameters. *)
let LH_MAJOR_TEL = new_definition
 `lh_major_tel a w =
    let ix = lh_indices (lh_spec a) in
    lh_ext (lh_tren (\i. w+i) ix)
      (lh_call (lh_name (lh_owner a)) (lh_levels a)
         (APPEND (MAP (lh_weaken (LENGTH ix+w)) (lh_fixed_args a))
                 (lh_vars (LENGTH ix) 0)))`;;

let LH_MOTIVE = new_definition
 `lh_motive vs v i = lh_close (lh_major_tel (EL i vs) i) (lh_sort_tm v)`;;

(* Result in p, L[0..w), fields, ih[0..h). Also used at full width
   and h=0 to check the open computation row. *)
let LH_METHOD_RESULT = new_definition
 `lh_method_result vs k w h =
    let i = FST (EL k (lh_rows vs)) in
    let a = EL i vs and c = lh_row_ctor vs k in
    let d = LENGTH (lh_fields c) in
    lh_apply
      (lh_apps (lh_at_pos (w+d+h) i)
         (MAP (lh_rename (lh_insert_prefix w (d+h) d)) (lh_results c)))
      (lh_call (lh_cname c) (lh_levels a)
         (APPEND (MAP (lh_weaken (w+d+h)) (lh_fixed_args a)) (lh_vars d h)))`;;

let LH_METHOD = new_definition
 `lh_method vs k =
    let ss = lh_row_shapes vs k and w = LENGTH vs + k in
    let js = lh_children ss in
    lh_close (lh_tren (\i. w+i) (lh_fields (lh_row_ctor vs k)))
      (lh_close
        (list_of_seq (\h. lh_assume
           (lh_ih w (LENGTH ss+h) (EL h js) (EL (EL h js) ss))) (LENGTH js))
        (lh_method_result vs k w (LENGTH js)))`;;

let LH_SHARED = new_definition
 `lh_shared ps vs v =
    APPEND ps
      (APPEND (MAP (lh_assume o lh_motive vs v) (lh_enum vs))
              (MAP (lh_assume o lh_method vs) (lh_enum (lh_rows vs))))`;;

let LH_PEER_TEL = new_definition
 `lh_peer_tel ps vs v i =
    APPEND (lh_shared ps vs v) (lh_major_tel (EL i vs) (lh_width vs))`;;

let LH_PEER_RESULT = new_definition
 `lh_peer_result vs i =
    let d = SUC (LENGTH (lh_indices (lh_spec (EL i vs)))) in
    lh_apps (lh_at_pos (lh_width vs + d) i) (lh_vars d 0)`;;

let LH_PEER_TYPE = new_definition
 `lh_peer_type ps vs v i = lh_close (lh_peer_tel ps vs v i) (lh_peer_result vs i)`;;

(* At each index first open the next classifier with the previous
   left argument. The opposite list is independently checked by its spine. *)
let LH_ARG_EQ = new_recursive_definition list_RECURSION
 `(!p g acc xs ys. lh_arg_eq p g acc [] xs ys <=> xs = [] /\ ys = []) /\
  (!p g acc e es xs ys. lh_arg_eq p g acc (CONS e es) xs ys <=>
    ?a x y us vs. e = lh_assume a /\ xs = CONS x us /\ ys = CONS y vs /\
      p (lh_eq g x y (lh_open_many acc a)) /\
      lh_arg_eq p g (APPEND acc [x]) es us vs)`;;

let LH_PEER_AT = new_definition
 `lh_peer_at e m r cap n v vs peers rows i us ps ls js <=>
    MEM (lh_group n v vs peers rows) e /\ i < LENGTH vs /\
    LENGTH peers = LENGTH vs /\ LENGTH rows = LENGTH (lh_rows vs) /\
    lh_arguments n m r cap us /\ lh_leval r (lh_lsub (lh_actuals us) v) < cap /\
    LENGTH (ps:lh_term list) = lh_pcount vs /\ LENGTH (ls:lh_term list) = lh_width vs /\
    LENGTH (js:lh_term list) = LENGTH (lh_indices (lh_spec (EL i vs)))`;;

let LH_RECUR_ARGS = new_definition
 `lh_recur_args ps ls js z = APPEND ps (APPEND ls (APPEND js [z:lh_term]))`;;

let LH_MAJOR_PREFIX = new_definition
 `lh_major_prefix e m r cap f <=>
    ?n v vs peers rows i us ps ls js.
      lh_peer_at e m r cap n v vs peers rows i us ps ls js /\
      f = lh_call (EL i peers) us (APPEND ps (APPEND ls js))`;;

let LH_ROW_AT = new_definition
 `lh_row_at vs i k j <=>
    k < LENGTH (lh_rows vs) /\ EL k (lh_rows vs) = (i,j)`;;

let LH_K_GUARD = new_definition
 `lh_k_guard vs a c <=> LENGTH (vs:lh_view list) = 1 /\
    lh_lequiv (lh_height (lh_spec a)) lh_zero /\ lh_ctors (lh_spec a) = [c] /\
    lh_fields c = []`;;

(* z is the written major, z' the constructor used by the row.
   A previously nonrecursive structure can have recursive fields in a
   specialized copy. Check the selected expanded row for contraction. *)
let LH_MAJOR_MODE = new_definition
 `lh_major_mode e m r cap p g vs a c ss us qs xs z z' carrier <=>
    z = z' \/ lh_k_guard vs a c \/
    (0 < lh_leval r (lh_lsub (lh_actuals us) (lh_height (lh_owner a))) /\
     ALL (\sh. sh = lh_plain) ss /\
     lh_rebuild e m r cap p g (lh_name (lh_owner a)) us qs z xs carrier)`;;

let LH_IOTA = new_definition
 `lh_iota e m r cap p g x y t <=>
    ?n v vs peers rows i k j us ps ls js z a c s vs' qs xs z' carrier ra ca b d.
      lh_peer_at e m r cap n v vs peers rows i us ps ls js /\
      lh_row_at vs i k j /\ a = EL i vs /\ c = lh_row_ctor vs k /\
      s = lh_actuals us /\ ALL2 lh_lequiv vs' (MAP (lh_lsub s) (lh_levels a)) /\
      lh_arg_eq p g [] (lh_tinst (lh_actuals vs') (lh_pars (lh_owner a))) qs
         (MAP (lh_open_many ps o lh_inst s) (lh_fixed_args a)) /\
      LENGTH xs = LENGTH (lh_fields c) /\
      lh_arg_eq p g ps (lh_tinst s (lh_indices (lh_spec a))) js
         (MAP (lh_open_many (APPEND ps xs) o lh_inst s) (lh_results c)) /\
      carrier = lh_call (lh_name (lh_owner a)) vs' (APPEND qs js) /\
      ca = APPEND qs xs /\ z' = lh_call (lh_cname c) vs' ca /\
      lh_prefix e m r cap p g (lh_cname c) vs' ca b /\
      lh_has p g z' carrier /\ lh_has p g z carrier /\
      lh_major_mode e m r cap p g vs a c (lh_row_shapes vs k) vs' qs xs z z' carrier /\
      ra = lh_recur_args ps ls js z /\ x = lh_call (EL i peers) us ra /\
      lh_prefix e m r cap p g (EL i peers) us ra d /\
      t = lh_apply (lh_apps (EL i ls) js) z /\
      EL k rows = lh_row_body (lh_formals n) vs peers k /\
      y = lh_open_many (APPEND ps (APPEND ls xs)) (lh_inst s (EL k rows)) /\
      lh_has p g x t /\ lh_has p g y t`;;
