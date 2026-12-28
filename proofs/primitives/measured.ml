let LH_DIV_TERM = new_definition
 `lh_div_term e c =
    lh_lam_tm (lh_sym e lh_r_nat)
      (lh_lam_tm (lh_sym e lh_r_nat)
        (lh_iter_tm e c (lh_sym e lh_r_nat) (lh_numeral 0)
          (lh_apply
            (lh_iter_tm e c
              (lh_arr_tm (lh_sym e lh_r_nat) (lh_sym e lh_r_nat))
              (lh_lam_tm (lh_sym e lh_r_nat) (lh_numeral 0))
              (lh_lam_tm (lh_sym e lh_r_nat)
                (lh_iter_tm e c (lh_sym e lh_r_nat)
                  (lh_apply (lh_sym e lh_r_s)
                    (lh_apply (lh_var 1) (lh_binary e lh_r_subtract (lh_var 0) (lh_var 5))))
                  (lh_numeral 0)
                  (lh_binary e lh_r_subtract (lh_var 5) (lh_var 0))))
              (lh_apply (lh_sym e lh_r_s) (lh_var 3)))
            (lh_var 3))
          (lh_var 0)))`;;

let LH_DIV_BODY = new_definition
 `lh_div_body (x:num) (y:num) =
    (lh_iteration 0
        (\ix0 ig0.
          (lh_at_num
            (lh_iteration (\m:num. 0)
              (\i prev.
                (\m:num.
                  (lh_iteration
                    (SUC (lh_at_num prev (lh_native lh_r_subtract m y)))
                    (\ix1 ig1. 0)
                    (lh_native lh_r_subtract y m))))
              (SUC x)) x)) y)`;;

let LH_DIV_LINK = prove
 (`!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_subtract
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_div_body (lh_div_term e c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_DIV_TERM] THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  REWRITE_TAC[LH_DIV_BODY] THEN lh_link_tac);;

let LH_MOD_TERM = new_definition
 `lh_mod_term e c =
    lh_lam_tm (lh_sym e lh_r_nat)
      (lh_lam_tm (lh_sym e lh_r_nat)
        (lh_iter_tm e c (lh_sym e lh_r_nat) (lh_numeral 0)
          (lh_iter_tm e c (lh_sym e lh_r_nat)
            (lh_iter_tm e c (lh_sym e lh_r_nat) (lh_var 3)
              (lh_apply
                (lh_iter_tm e c
                  (lh_arr_tm (lh_sym e lh_r_nat) (lh_sym e lh_r_nat))
                  (lh_lam_tm (lh_sym e lh_r_nat) (lh_numeral 0))
                  (lh_lam_tm (lh_sym e lh_r_nat)
                    (lh_iter_tm e c (lh_sym e lh_r_nat)
                      (lh_apply (lh_var 1) (lh_binary e lh_r_subtract (lh_var 0) (lh_var 7)))
                      (lh_var 2)
                      (lh_binary e lh_r_subtract (lh_var 7) (lh_var 0))))
                  (lh_apply (lh_sym e lh_r_s) (lh_var 5)))
                (lh_var 5))
              (lh_var 2))
            (lh_var 5)
            (lh_binary e lh_r_subtract (lh_var 2) (lh_var 3)))
          (lh_var 1)))`;;

let LH_MOD_BODY = new_definition
 `lh_mod_body (x:num) (y:num) =
    (lh_iteration 0
        (\ix0 ig0.
          (lh_iteration
            (lh_iteration x
              (\ix2 ig2.
                (lh_at_num
                  (lh_iteration (\m:num. 0)
                    (\i prev.
                      (\m:num.
                        (lh_iteration
                          (lh_at_num prev (lh_native lh_r_subtract m y))
                          (\ix3 ig3. m)
                          (lh_native lh_r_subtract y m))))
                    (SUC x)) x)) y)
            (\ix1 ig1. x)
            (lh_native lh_r_subtract y x))) x)`;;

let LH_MOD_LINK = prove
 (`!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_subtract
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_mod_body (lh_mod_term e c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_MOD_TERM] THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  REWRITE_TAC[LH_MOD_BODY] THEN lh_link_tac);;

let LH_GCD_TERM = new_definition
 `lh_gcd_term e c =
    lh_lam_tm (lh_sym e lh_r_nat)
      (lh_lam_tm (lh_sym e lh_r_nat)
        (lh_apply
          (lh_apply
            (lh_iter_tm e c
              (lh_arr_tm (lh_sym e lh_r_nat)
                (lh_arr_tm (lh_sym e lh_r_nat) (lh_sym e lh_r_nat)))
              (lh_lam_tm (lh_sym e lh_r_nat) (lh_lam_tm (lh_sym e lh_r_nat) (lh_numeral 0)))
              (lh_lam_tm (lh_sym e lh_r_nat)
                (lh_lam_tm (lh_sym e lh_r_nat)
                  (lh_iter_tm e c (lh_sym e lh_r_nat) (lh_var 0)
                    (lh_apply
                      (lh_apply (lh_var 4) (lh_binary e lh_r_mod (lh_var 2) (lh_var 3)))
                      (lh_var 3))
                    (lh_var 1))))
              (lh_apply (lh_sym e lh_r_s) (lh_var 1)))
            (lh_var 1))
          (lh_var 0)))`;;

let LH_GCD_BODY = new_definition
 `lh_gcd_body (x:num) (y:num) =
    (lh_at_num
        (lh_at_num
          (lh_iteration (\m:num. (\n:num. 0))
            (\i prev.
              (\m:num.
                (\n:num.
                  (lh_iteration n
                    (\ix0 ig0. (lh_at_num (lh_at_num prev (lh_native lh_r_mod n m)) m)) m))))
            (SUC x)) x) y)`;;

let LH_GCD_LINK = prove
 (`!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_mod
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_gcd_body (lh_gcd_term e c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_GCD_TERM] THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  REWRITE_TAC[LH_GCD_BODY] THEN lh_link_tac);;

let LH_LAND_TERM = new_definition
 `lh_land_term e c =
    lh_lam_tm (lh_sym e lh_r_nat)
      (lh_lam_tm (lh_sym e lh_r_nat)
        (lh_apply
          (lh_apply
            (lh_iter_tm e c
              (lh_arr_tm (lh_sym e lh_r_nat)
                (lh_arr_tm (lh_sym e lh_r_nat) (lh_sym e lh_r_nat)))
              (lh_lam_tm (lh_sym e lh_r_nat) (lh_lam_tm (lh_sym e lh_r_nat) (lh_numeral 0)))
              (lh_lam_tm (lh_sym e lh_r_nat)
                (lh_lam_tm (lh_sym e lh_r_nat)
                  (lh_iter_tm e c (lh_sym e lh_r_nat) (lh_numeral 0)
                    (lh_iter_tm e c (lh_sym e lh_r_nat) (lh_numeral 0)
                      (lh_binary e lh_r_add
                        (lh_binary e lh_r_add
                          (lh_apply
                            (lh_apply (lh_var 6)
                              (lh_binary e lh_r_div (lh_var 5) (lh_numeral 2)))
                            (lh_binary e lh_r_div (lh_var 4) (lh_numeral 2)))
                          (lh_apply
                            (lh_apply (lh_var 6)
                              (lh_binary e lh_r_div (lh_var 5) (lh_numeral 2)))
                            (lh_binary e lh_r_div (lh_var 4) (lh_numeral 2))))
                        (lh_iter_tm e c (lh_sym e lh_r_nat) (lh_numeral 0)
                          (lh_binary e lh_r_mod (lh_var 6) (lh_numeral 2))
                          (lh_binary e lh_r_mod (lh_var 5) (lh_numeral 2))))
                      (lh_var 2))
                    (lh_var 1))))
              (lh_apply (lh_sym e lh_r_s) (lh_var 1)))
            (lh_var 1))
          (lh_var 0)))`;;

let LH_LAND_BODY = new_definition
 `lh_land_body (x:num) (y:num) =
    (lh_at_num
        (lh_at_num
          (lh_iteration (\m:num. (\n:num. 0))
            (\i prev.
              (\m:num.
                (\n:num.
                  (lh_iteration 0
                    (\ix0 ig0.
                      (lh_iteration 0
                        (\ix1 ig1.
                          (lh_native lh_r_add
                            (lh_native lh_r_add
                              (lh_at_num
                                (lh_at_num prev (lh_native lh_r_div m 2))
                                (lh_native lh_r_div n 2))
                              (lh_at_num
                                (lh_at_num prev (lh_native lh_r_div m 2))
                                (lh_native lh_r_div n 2)))
                            (lh_iteration 0
                              (\ix2 ig2. (lh_native lh_r_mod n 2))
                              (lh_native lh_r_mod m 2)))) n)) m))))
            (SUC x)) x) y)`;;

let LH_LAND_LINK = prove
 (`!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_div /\
    lh_uses_op k w e en lh_r_add /\
    lh_uses_op k w e en lh_r_mod
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_land_body (lh_land_term e c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_LAND_TERM] THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  REWRITE_TAC[LH_LAND_BODY] THEN lh_link_tac);;

let LH_LOR_TERM = new_definition
 `lh_lor_term e c =
    lh_lam_tm (lh_sym e lh_r_nat)
      (lh_lam_tm (lh_sym e lh_r_nat)
        (lh_apply
          (lh_apply
            (lh_iter_tm e c
              (lh_arr_tm (lh_sym e lh_r_nat)
                (lh_arr_tm (lh_sym e lh_r_nat) (lh_sym e lh_r_nat)))
              (lh_lam_tm (lh_sym e lh_r_nat) (lh_lam_tm (lh_sym e lh_r_nat) (lh_numeral 0)))
              (lh_lam_tm (lh_sym e lh_r_nat)
                (lh_lam_tm (lh_sym e lh_r_nat)
                  (lh_iter_tm e c (lh_sym e lh_r_nat) (lh_var 0)
                    (lh_iter_tm e c (lh_sym e lh_r_nat) (lh_var 3)
                      (lh_binary e lh_r_add
                        (lh_binary e lh_r_add
                          (lh_apply
                            (lh_apply (lh_var 6)
                              (lh_binary e lh_r_div (lh_var 5) (lh_numeral 2)))
                            (lh_binary e lh_r_div (lh_var 4) (lh_numeral 2)))
                          (lh_apply
                            (lh_apply (lh_var 6)
                              (lh_binary e lh_r_div (lh_var 5) (lh_numeral 2)))
                            (lh_binary e lh_r_div (lh_var 4) (lh_numeral 2))))
                        (lh_iter_tm e c (lh_sym e lh_r_nat)
                          (lh_binary e lh_r_mod (lh_var 4) (lh_numeral 2))
                          (lh_numeral 1)
                          (lh_binary e lh_r_mod (lh_var 5) (lh_numeral 2))))
                      (lh_var 2))
                    (lh_var 1))))
              (lh_apply (lh_sym e lh_r_s) (lh_var 1)))
            (lh_var 1))
          (lh_var 0)))`;;

let LH_LOR_BODY = new_definition
 `lh_lor_body (x:num) (y:num) =
    (lh_at_num
        (lh_at_num
          (lh_iteration (\m:num. (\n:num. 0))
            (\i prev.
              (\m:num.
                (\n:num.
                  (lh_iteration n
                    (\ix0 ig0.
                      (lh_iteration m
                        (\ix1 ig1.
                          (lh_native lh_r_add
                            (lh_native lh_r_add
                              (lh_at_num
                                (lh_at_num prev (lh_native lh_r_div m 2))
                                (lh_native lh_r_div n 2))
                              (lh_at_num
                                (lh_at_num prev (lh_native lh_r_div m 2))
                                (lh_native lh_r_div n 2)))
                            (lh_iteration
                              (lh_native lh_r_mod n 2)
                              (\ix2 ig2. 1)
                              (lh_native lh_r_mod m 2)))) n)) m))))
            (SUC x)) x) y)`;;

let LH_LOR_LINK = prove
 (`!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_div /\
    lh_uses_op k w e en lh_r_add /\
    lh_uses_op k w e en lh_r_mod
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_lor_body (lh_lor_term e c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_LOR_TERM] THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  REWRITE_TAC[LH_LOR_BODY] THEN lh_link_tac);;

let LH_XOR_TERM = new_definition
 `lh_xor_term e c =
    lh_lam_tm (lh_sym e lh_r_nat)
      (lh_lam_tm (lh_sym e lh_r_nat)
        (lh_apply
          (lh_apply
            (lh_iter_tm e c
              (lh_arr_tm (lh_sym e lh_r_nat)
                (lh_arr_tm (lh_sym e lh_r_nat) (lh_sym e lh_r_nat)))
              (lh_lam_tm (lh_sym e lh_r_nat) (lh_lam_tm (lh_sym e lh_r_nat) (lh_numeral 0)))
              (lh_lam_tm (lh_sym e lh_r_nat)
                (lh_lam_tm (lh_sym e lh_r_nat)
                  (lh_iter_tm e c (lh_sym e lh_r_nat) (lh_var 0)
                    (lh_iter_tm e c (lh_sym e lh_r_nat) (lh_var 3)
                      (lh_binary e lh_r_add
                        (lh_binary e lh_r_add
                          (lh_apply
                            (lh_apply (lh_var 6)
                              (lh_binary e lh_r_div (lh_var 5) (lh_numeral 2)))
                            (lh_binary e lh_r_div (lh_var 4) (lh_numeral 2)))
                          (lh_apply
                            (lh_apply (lh_var 6)
                              (lh_binary e lh_r_div (lh_var 5) (lh_numeral 2)))
                            (lh_binary e lh_r_div (lh_var 4) (lh_numeral 2))))
                        (lh_iter_tm e c (lh_sym e lh_r_nat)
                          (lh_binary e lh_r_mod (lh_var 4) (lh_numeral 2))
                          (lh_iter_tm e c (lh_sym e lh_r_nat) (lh_numeral 1) (lh_numeral 0)
                            (lh_binary e lh_r_mod (lh_var 6) (lh_numeral 2)))
                          (lh_binary e lh_r_mod (lh_var 5) (lh_numeral 2))))
                      (lh_var 2))
                    (lh_var 1))))
              (lh_apply (lh_sym e lh_r_s) (lh_var 1)))
            (lh_var 1))
          (lh_var 0)))`;;

let LH_XOR_BODY = new_definition
 `lh_xor_body (x:num) (y:num) =
    (lh_at_num
        (lh_at_num
          (lh_iteration (\m:num. (\n:num. 0))
            (\i prev.
              (\m:num.
                (\n:num.
                  (lh_iteration n
                    (\ix0 ig0.
                      (lh_iteration m
                        (\ix1 ig1.
                          (lh_native lh_r_add
                            (lh_native lh_r_add
                              (lh_at_num
                                (lh_at_num prev (lh_native lh_r_div m 2))
                                (lh_native lh_r_div n 2))
                              (lh_at_num
                                (lh_at_num prev (lh_native lh_r_div m 2))
                                (lh_native lh_r_div n 2)))
                            (lh_iteration
                              (lh_native lh_r_mod n 2)
                              (\ix2 ig2.
                                (lh_iteration 1 (\ix3 ig3. 0) (lh_native lh_r_mod n 2)))
                              (lh_native lh_r_mod m 2)))) n)) m))))
            (SUC x)) x) y)`;;

let LH_XOR_LINK = prove
 (`!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_div /\
    lh_uses_op k w e en lh_r_add /\
    lh_uses_op k w e en lh_r_mod
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_xor_body (lh_xor_term e c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_XOR_TERM] THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  REWRITE_TAC[LH_XOR_BODY] THEN lh_link_tac);;
