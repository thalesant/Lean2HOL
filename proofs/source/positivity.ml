(* The compact context keeps ordinary fields. The map w embeds its
   variables into the full context, skipping earlier recursive fields. *)
let LH_COMPACT_DOMAIN = new_definition
 `lh_compact_domain p q r cap h g k w a b <=>
    ?u. lh_leval r u <= cap /\ (0 < lh_leval r h ==> lh_leval r u <= lh_leval r h) /\
        lh_has q k b (lh_sort_tm u) /\
        p (lh_eq g a (lh_rename w b) (lh_sort_tm u))`;;

let LH_COMPACT_ARGS = new_recursive_definition list_RECURSION
 `(!p q g k w xs ys js. lh_compact_args p q g k w xs ys [] js <=> js = []) /\
  (!p q g k w xs ys e es js. lh_compact_args p q g k w xs ys (CONS e es) js <=>
     ?a j b rest. e = lh_assume a /\ js = CONS j rest /\
       lh_has q k b (lh_open_many ys a) /\
       p (lh_eq g j (lh_rename w b) (lh_open_many xs a)) /\
       lh_compact_args p q g k w (APPEND xs [j]) (APPEND ys [b]) es rest)`;;

let LH_POS_DOMAIN = new_definition
 `lh_pos_domain s a b <=> ~lh_absent s (lh_pi_tm a b) /\ lh_absent s a`;;

let LH_ENDPOINT = new_definition
 `lh_endpoint e m r cap p q fs ps g k w i js a <=>
    i < LENGTH fs /\ ALL (lh_absent (MAP lh_name fs)) js /\
    let f = EL i fs in
    let xs = lh_vars (LENGTH (ps:lh_entry list)) (LENGTH g - LENGTH ps)
    and ys = lh_vars (LENGTH ps) (LENGTH k - LENGTH ps) in
    a = lh_call (lh_name f) (lh_formals m) (APPEND xs js) /\
    lh_prefix e m r cap p g (lh_name f) (lh_formals m) (APPEND xs js)
       (lh_sort_tm (lh_height f)) /\
    lh_compact_args p q g k w xs ys (lh_indices f) js`;;

(* A finite list of Pi inputs is the witness to descent. Each node
   starts a fresh typed path. A free suffix ends descent immediately.
   Only the second terminal case records a recursive target. U4 bounds
   traversed domains only on that branch. On a plain branch k, w and
   the dummy d are immaterial. lh_pos_fields checks the whole domain. *)
let LH_EXPOSE = new_recursive_definition list_RECURSION
 `(!e m r cap p q fs ps h g k w a sh.
    lh_expose e m r cap p q fs ps h g k w a [] sh <=>
      ?u b. lh_leval r u <= cap /\ lh_path p g a b (lh_sort_tm u) /\
        ((lh_absent (MAP lh_name fs) b /\ sh = lh_plain) \/
         (?i js. sh = lh_child i [] js /\
                 lh_endpoint e m r cap p q fs ps g k w i js b))) /\
  (!e m r cap p q fs ps h g k w a z zs sh.
    lh_expose e m r cap p q fs ps h g k w a (CONS z zs) sh <=>
      ?u b c d tail. lh_leval r u <= cap /\ z = lh_assume b /\
        lh_path p g a (lh_pi_tm b c) (lh_sort_tm u) /\
        lh_pos_domain (MAP lh_name fs) b c /\
        (~(sh = lh_plain) ==> lh_compact_domain p q r cap h g k w b d) /\
        lh_expose e m r cap p q fs ps h (lh_ext g b) (lh_ext k d) (lh_rup w) c zs tail /\
        ((tail = lh_plain /\ sh = lh_plain) \/
         ?i js. tail = lh_child i zs js /\ sh = lh_child i (CONS z zs) js))`;;

let LH_POS_FIELDS = new_recursive_definition list_RECURSION
 `(!e m r cap p q fs ps h g k w i js ss.
    lh_pos_fields e m r cap p q fs ps h g k w i js [] ss <=>
      ss = [] /\ ?a. lh_endpoint e m r cap p q fs ps g k w i js a) /\
  (!e m r cap p q fs ps h g k w i js z zs ss.
    lh_pos_fields e m r cap p q fs ps h g k w i js (CONS z zs) ss <=>
      ?a sh rest bs. z = lh_assume a /\ ss = CONS sh rest /\
        lh_expose e m r cap p q fs ps h g k w a bs sh /\
        ((sh = lh_plain /\ ?b. lh_compact_domain p q r cap h g k w a b /\
           lh_pos_fields e m r cap p q fs ps h (lh_ext g a) (lh_ext k b)
                         (lh_rup w) i js zs rest) \/
         (~(sh = lh_plain) /\
           lh_pos_fields e m r cap p q fs ps h (lh_ext g a) k
                         (SUC o w) i js zs rest)))`;;

let LH_POSITIVE = new_definition
 `lh_positive e exp m r cap fs ps h vs <=>
    LENGTH vs = LENGTH fs /\
    (!i. i < LENGTH fs ==>
      ALL2 (\c ss. lh_pos_fields exp m r cap (lh_derives exp m r cap)
           (lh_derives e m r cap) fs ps h ps ps I i (lh_results c) (lh_fields c) ss)
        (lh_ctors (EL i fs)) (lh_shapes (EL i vs)))`;;

(* The two singleton tests use the original level expressions. For a
   proof field retain a symbolic typing derivation at a universally
   zero classifier and require such typing at every assignment. *)
let LH_PROOF_FIELD = new_definition
 `lh_proof_field exp m r cap g a <=>
    lh_has (lh_derives exp m r cap) g a (lh_sort_tm lh_zero) /\
    (!s. ?b. !n. b <= n ==> lh_has (lh_derives (CONS lh_templates exp) m s n) g a (lh_sort_tm lh_zero))`;;

let LH_SINGLETON_FIELDS = new_recursive_definition list_RECURSION
 `(!exp m r cap g js. lh_singleton_fields exp m r cap g js [] <=> T) /\
  (!exp m r cap g js z zs. lh_singleton_fields exp m r cap g js (CONS z zs) <=>
     ?a. z = lh_assume a /\
       (MEM (lh_var (LENGTH zs)) js \/ lh_proof_field exp m r cap g a) /\
       lh_singleton_fields exp m r cap (lh_ext g a) js zs)`;;

let LH_LARGE_ELIM = new_definition
 `lh_large_elim exp m r cap fs h <=>
    (!s. 0 < lh_leval s h) \/
    (?f. fs = [f] /\ (lh_ctors f = [] \/
       ?c. lh_ctors f = [c] /\
           lh_singleton_fields exp m r cap (lh_pars f) (lh_results c) (lh_fields c)))`;;

let LH_ELIM = new_definition
 `lh_elim exp m r cap fs h v <=>
    lh_leval r v < cap /\ (lh_lequiv v lh_zero \/ lh_large_elim exp m r cap fs h)`;;

let LH_ABSENT_APPS = prove
 (`!xs s f. lh_absent s (lh_apps f xs) <=> lh_absent s f /\ ALL (lh_absent s) xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LH_APPS; LH_ABSENT; ALL] THEN
  MESON_TAC[]);;

let LH_ENDPOINT_OCCURS = prove
 (`!e m r cap p q fs ps g k w i js a.
    lh_endpoint e m r cap p q fs ps g k w i js a
    ==> ~lh_absent (MAP lh_name fs) a`,
  REWRITE_TAC[LH_ENDPOINT; LET_DEF; LET_END_DEF] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
  REWRITE_TAC[LH_CALL; LH_ABSENT_APPS; LH_ABSENT] THEN
  ASM_MESON_TAC[MEM_MAP; MEM_EL]);;

let LH_EXPOSE_MARK = prove
 (`!bs e m r cap p q fs ps h g k w a sh.
    lh_expose e m r cap p q fs ps h g k w a bs sh
    ==> sh = lh_plain \/ ?i js. sh = lh_child i bs js`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LH_EXPOSE] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
