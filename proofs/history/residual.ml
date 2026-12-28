(* A chosen application may be replaced as a unit. Its erasure is the
   original term, kept on the left. n counts the intervening fields and
   binders above the fixed parameter context. g is a proof-local name. *)
let LH_PAINTED = new_recursive_definition LH_TERM_RECURSION
 `(!P:lh_term->bool g:num n:num i u.
     lh_painted P g n (lh_var i) u <=> u = lh_var i) /\
  (!P g n l u. lh_painted P g n (lh_sort_tm l) u <=> u = lh_sort_tm l) /\
  (!P g n c ls u. lh_painted P g n (lh_const_tm c ls) u <=> u = lh_const_tm c ls) /\
  (!P g n f x u. lh_painted P g n (lh_apply f x) u <=>
      (?p. P p /\ lh_apply f x = lh_weaken n p /\ u = lh_const_tm g []) \/
      (?a b. lh_painted P g n f a /\ lh_painted P g n x b /\ u = lh_apply a b)) /\
  (!P g n a b u. lh_painted P g n (lh_lam_tm a b) u <=>
      ?x y. lh_painted P g n a x /\ lh_painted P g (SUC n) b y /\ u = lh_lam_tm x y) /\
  (!P g n a b u. lh_painted P g n (lh_pi_tm a b) u <=>
      ?x y. lh_painted P g n a x /\ lh_painted P g (SUC n) b y /\ u = lh_pi_tm x y) /\
  (!P g n a v b u. lh_painted P g n (lh_let a v b) u <=>
      ?x z y. lh_painted P g n a x /\ lh_painted P g n v z /\
        lh_painted P g (SUC n) b y /\ u = lh_let x z y) /\
  (!P g n c j a u. lh_painted P g n (lh_proj_tm c j a) u <=>
      ?x. lh_painted P g n a x /\ u = lh_proj_tm c j x) /\
  (!P g n j u. lh_painted P g n (lh_numeral j) u <=> u = lh_numeral j) /\
  (!P g n bs u. lh_painted P g n (lh_string bs) u <=> u = lh_string bs)`;;
