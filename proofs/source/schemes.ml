(* Nominal designation of four already checked inductive blocks.
   arity, owner, parameters, indices, height and constructor order are
   fixed by the scheme. The ordinary block checks supply the recursors. *)
let LH_TYPE_ONE = new_definition
 `lh_type_one = lh_sort_tm (lh_succ lh_zero)`;;

let LH_ARR_TM = new_definition
 `lh_arr_tm a b = lh_pi_tm a (lh_weaken 1 b)`;;

let LH_BASE_DATA = new_definition
 `lh_base_data n fs ks cs <=>
    (?a z s. ks = lh_nat_roles /\ cs = [a;z;s] /\ n = 0 /\
       fs = [lh_fam a [] [] (lh_succ lh_zero)
             [lh_con z [] [] [];lh_con s [] [lh_assume (lh_const_tm a [])] []]]) \/
    (?a x y. ks = lh_bool_roles /\ cs = [a;x;y] /\ n = 0 /\
       fs = [lh_fam a [] [] (lh_succ lh_zero)
             [lh_con x [] [] [];lh_con y [] [] []]]) \/
    (?a x y u ps. ks = [lh_r_list;lh_r_nil;lh_r_cons] /\ cs = [a;x;y] /\ n = 1 /\
       u = lh_succ (lh_param 0) /\ ps = [lh_assume (lh_sort_tm u)] /\
       fs = [lh_fam a ps [] u
          [lh_con x ps [] []; lh_con y ps
             [lh_assume (lh_var 0);lh_assume (lh_call a [lh_param 0] [lh_var 1])] []]]) \/
    (?a x ps. ks = [lh_r_identity;lh_r_refl] /\ cs = [a;x] /\ n = 1 /\
       ps = [lh_assume (lh_sort_tm (lh_param 0));lh_assume (lh_var 0)] /\
       fs = [lh_fam a ps [lh_assume (lh_var 1)] lh_zero [lh_con x ps [] [lh_var 0]]])`;;

let LH_DESIGNATE = new_definition
 `lh_designate e ks cs out <=>
    ?n fs nr. MEM (lh_block n fs nr) e /\ lh_base_data n fs ks cs /\
      (!k c. MEM k ks ==> ~MEM (lh_roleof k c) e) /\
      out = APPEND e (MAP2 lh_roleof ks cs)`;;

let LH_QPARAMS = new_definition
 `lh_qparams =
    [lh_assume (lh_sort_tm (lh_param 0));
     lh_assume (lh_arr_tm (lh_var 0) (lh_arr_tm (lh_var 0) (lh_sort_tm lh_zero)))]`;;

let LH_QAT = new_definition
 `lh_qat e d = lh_call (lh_id_of e lh_r_quot) [lh_param 0] [lh_var (SUC d);lh_var d]`;;

(* In the respectfulness formula the context, inside x and y, is
   alpha, relation, beta, f, x, y. The arrow weakens its codomain. *)
let LH_RESPECT = new_definition
 `lh_respect e =
    lh_pi_tm (lh_var 3) (lh_pi_tm (lh_var 4)
      (lh_arr_tm (lh_apps (lh_var 4) [lh_var 1;lh_var 0])
        (lh_call (lh_id_of e lh_r_identity) [lh_param 1]
          [lh_var 3;lh_apply (lh_var 2) (lh_var 1);lh_apply (lh_var 2) (lh_var 0)])))`;;

let LH_QUOT_SCHEME = new_definition
 `lh_quot_scheme e k n a <=>
    (k = lh_r_quot /\ n = 1 /\ a = lh_close lh_qparams (lh_sort_tm (lh_param 0))) \/
    (k = lh_r_mk /\ n = 1 /\ lh_present e [lh_r_quot] /\
       a = lh_close lh_qparams (lh_arr_tm (lh_var 1) (lh_qat e 0))) \/
    (k = lh_r_qlift /\ n = 2 /\ lh_present e [lh_r_quot;lh_r_mk;lh_r_identity;lh_r_refl] /\
       a = lh_close (APPEND lh_qparams
             [lh_assume (lh_sort_tm (lh_param 1));
              lh_assume (lh_arr_tm (lh_var 2) (lh_var 0));lh_assume (lh_respect e);
              lh_assume (lh_qat e 3)]) (lh_var 3)) \/
    (k = lh_r_qind /\ n = 1 /\ lh_present e [lh_r_quot;lh_r_mk] /\
       a = lh_close (APPEND lh_qparams
             [lh_assume (lh_arr_tm (lh_qat e 0) (lh_sort_tm lh_zero));
              lh_assume (lh_pi_tm (lh_var 2) (lh_apply (lh_var 1)
                (lh_call (lh_id_of e lh_r_mk) [lh_param 0] [lh_var 3;lh_var 2;lh_var 0])));
              lh_assume (lh_qat e 2)]) (lh_apply (lh_var 2) (lh_var 0)))`;;

let LH_PRIM_SCHEME = new_definition
 `lh_prim_scheme e k n a <=>
    lh_quot_scheme e k n a \/
    (n = 0 /\
     (((k = lh_r_char \/ k = lh_r_str) /\ a = lh_type_one) \/
      (k = lh_r_ofnat /\ lh_present e (CONS lh_r_char lh_nat_roles) /\
         a = lh_arr_tm (lh_sym e lh_r_nat) (lh_sym e lh_r_char)) \/
      (k = lh_r_oflist /\ lh_present e [lh_r_list;lh_r_nil;lh_r_cons;lh_r_str;lh_r_char] /\
         a = lh_arr_tm (lh_call (lh_id_of e lh_r_list) [lh_zero] [lh_sym e lh_r_char])
                      (lh_sym e lh_r_str)) \/
      (MEM k lh_ops /\ lh_present e lh_nat_roles /\
         (lh_compare k ==> lh_present e lh_bool_roles) /\
         a = lh_arr_tm (lh_sym e lh_r_nat) (lh_arr_tm (lh_sym e lh_r_nat)
                  (lh_sym e (if lh_compare k then lh_r_bool else lh_r_nat))))))`;;
