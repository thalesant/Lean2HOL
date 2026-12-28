let LH_ADD_TERM = new_definition
 `lh_add_term e c =
    lh_lam_tm (lh_sym e lh_r_nat)
      (lh_lam_tm (lh_sym e lh_r_nat)
        (lh_apply
          (lh_iter_tm e c
            (lh_arr_tm (lh_sym e lh_r_nat) (lh_sym e lh_r_nat))
            (lh_lam_tm (lh_sym e lh_r_nat) (lh_var 0))
            (lh_lam_tm (lh_sym e lh_r_nat)
              (lh_apply (lh_sym e lh_r_s) (lh_apply (lh_var 1) (lh_var 0))))
            (lh_var 0))
          (lh_var 1)))`;;

let LH_ADD_BODY = new_definition
 `lh_add_body (x:num) (y:num) =
    (lh_at_num (lh_iteration (\m:num. m) (\i prev. (\m:num. (SUC (lh_at_num prev m)))) y) x)`;;

let LH_ADD_LINK = prove
 (`!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) [])
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_add_body (lh_add_term e c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_ADD_TERM] THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  REWRITE_TAC[LH_ADD_BODY] THEN lh_link_tac);;

let LH_SUBTRACT_TERM = new_definition
 `lh_subtract_term e c =
    lh_lam_tm (lh_sym e lh_r_nat)
      (lh_lam_tm (lh_sym e lh_r_nat)
        (lh_apply
          (lh_iter_tm e c
            (lh_arr_tm (lh_sym e lh_r_nat) (lh_sym e lh_r_nat))
            (lh_lam_tm (lh_sym e lh_r_nat) (lh_var 0))
            (lh_lam_tm (lh_sym e lh_r_nat)
              (lh_iter_tm e c (lh_sym e lh_r_nat) (lh_numeral 0) (lh_var 1)
                (lh_apply (lh_var 1) (lh_var 0))))
            (lh_var 0))
          (lh_var 1)))`;;

let LH_SUBTRACT_BODY = new_definition
 `lh_subtract_body (x:num) (y:num) =
    (lh_at_num
        (lh_iteration (\m:num. m)
          (\i prev. (\m:num. (lh_iteration 0 (\p q. p) (lh_at_num prev m)))) y) x)`;;

let LH_SUBTRACT_LINK = prove
 (`!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) [])
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_subtract_body (lh_subtract_term e c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_SUBTRACT_TERM] THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  REWRITE_TAC[LH_SUBTRACT_BODY] THEN lh_link_tac);;

let LH_MUL_TERM = new_definition
 `lh_mul_term e c =
    lh_lam_tm (lh_sym e lh_r_nat)
      (lh_lam_tm (lh_sym e lh_r_nat)
        (lh_apply
          (lh_iter_tm e c
            (lh_arr_tm (lh_sym e lh_r_nat) (lh_sym e lh_r_nat))
            (lh_lam_tm (lh_sym e lh_r_nat) (lh_numeral 0))
            (lh_lam_tm (lh_sym e lh_r_nat)
              (lh_binary e lh_r_add (lh_apply (lh_var 1) (lh_var 0)) (lh_var 0)))
            (lh_var 0))
          (lh_var 1)))`;;

let LH_MUL_BODY = new_definition
 `lh_mul_body (x:num) (y:num) =
    (lh_at_num
        (lh_iteration (\m:num. 0)
          (\i prev. (\m:num. (lh_native lh_r_add (lh_at_num prev m) m))) y) x)`;;

let LH_MUL_LINK = prove
 (`!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_add
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_mul_body (lh_mul_term e c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_MUL_TERM] THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  REWRITE_TAC[LH_MUL_BODY] THEN lh_link_tac);;

let LH_POW_TERM = new_definition
 `lh_pow_term e c =
    lh_lam_tm (lh_sym e lh_r_nat)
      (lh_lam_tm (lh_sym e lh_r_nat)
        (lh_iter_tm e c (lh_sym e lh_r_nat) (lh_numeral 1)
          (lh_binary e lh_r_mul (lh_var 0) (lh_var 3))
          (lh_var 0)))`;;

let LH_POW_BODY = new_definition
 `lh_pow_body (x:num) (y:num) =
    (lh_iteration 1 (\i prev. (lh_native lh_r_mul prev x)) y)`;;

let LH_POW_LINK = prove
 (`!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_mul
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_pow_body (lh_pow_term e c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_POW_TERM] THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  REWRITE_TAC[LH_POW_BODY] THEN lh_link_tac);;

let LH_BEQ_TERM = new_definition
 `lh_eq_test_term e c =
    lh_lam_tm (lh_sym e lh_r_nat)
      (lh_lam_tm (lh_sym e lh_r_nat)
        (lh_apply
          (lh_iter_tm e c
            (lh_arr_tm (lh_sym e lh_r_nat) (lh_sym e lh_r_bool))
            (lh_lam_tm (lh_sym e lh_r_nat)
              (lh_iter_tm e c (lh_sym e lh_r_bool) (lh_truth e T) (lh_truth e F) (lh_var 0)))
            (lh_lam_tm (lh_sym e lh_r_nat)
              (lh_iter_tm e c (lh_sym e lh_r_bool) (lh_truth e F)
                (lh_apply (lh_var 3) (lh_var 1))
                (lh_var 0)))
            (lh_var 1))
          (lh_var 0)))`;;

let LH_BEQ_BODY = new_definition
 `lh_beq_body (x:num) (y:num) =
    (lh_at_num
        (lh_iteration
          (\m:num. (lh_iteration T (\ix0 ig0. F) m))
          (\i prev. (\m:num. (lh_iteration F (\p q. (lh_at_num prev p)) m))) x) y)`;;

let LH_BEQ_LINK = prove
 (`!k:num->A->bool w e r d c en bt. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_booleans k w e bt
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en bt)) lh_beq_body (lh_eq_test_term e c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_BEQ_TERM] THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  REWRITE_TAC[LH_BEQ_BODY] THEN lh_link_tac);;

let LH_BLE_TERM = new_definition
 `lh_ble_term e c =
    lh_lam_tm (lh_sym e lh_r_nat)
      (lh_lam_tm (lh_sym e lh_r_nat)
        (lh_apply
          (lh_iter_tm e c
            (lh_arr_tm (lh_sym e lh_r_nat) (lh_sym e lh_r_bool))
            (lh_lam_tm (lh_sym e lh_r_nat) (lh_truth e T))
            (lh_lam_tm (lh_sym e lh_r_nat)
              (lh_iter_tm e c (lh_sym e lh_r_bool) (lh_truth e F)
                (lh_apply (lh_var 3) (lh_var 1))
                (lh_var 0)))
            (lh_var 1))
          (lh_var 0)))`;;

let LH_BLE_BODY = new_definition
 `lh_ble_body (x:num) (y:num) =
    (lh_at_num
        (lh_iteration (\m:num. T)
          (\i prev. (\m:num. (lh_iteration F (\p q. (lh_at_num prev p)) m))) x) y)`;;

let LH_BLE_LINK = prove
 (`!k:num->A->bool w e r d c en bt. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_booleans k w e bt
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en bt)) lh_ble_body (lh_ble_term e c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_BLE_TERM] THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  REWRITE_TAC[LH_BLE_BODY] THEN lh_link_tac);;

let LH_SHL_TERM = new_definition
 `lh_shl_term e c =
    lh_lam_tm (lh_sym e lh_r_nat)
      (lh_lam_tm (lh_sym e lh_r_nat)
        (lh_apply
          (lh_iter_tm e c
            (lh_arr_tm (lh_sym e lh_r_nat) (lh_sym e lh_r_nat))
            (lh_lam_tm (lh_sym e lh_r_nat) (lh_var 0))
            (lh_lam_tm (lh_sym e lh_r_nat)
              (lh_apply (lh_var 1) (lh_binary e lh_r_mul (lh_var 0) (lh_numeral 2))))
            (lh_var 0))
          (lh_var 1)))`;;

let LH_SHL_BODY = new_definition
 `lh_shl_body (x:num) (y:num) =
    (lh_at_num
        (lh_iteration (\m:num. m)
          (\i prev. (\m:num. (lh_at_num prev (lh_native lh_r_mul m 2)))) y) x)`;;

let LH_SHL_LINK = prove
 (`!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_mul
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_shl_body (lh_shl_term e c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_SHL_TERM] THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  REWRITE_TAC[LH_SHL_BODY] THEN lh_link_tac);;

let LH_SHR_TERM = new_definition
 `lh_shr_term e c =
    lh_lam_tm (lh_sym e lh_r_nat)
      (lh_lam_tm (lh_sym e lh_r_nat)
        (lh_apply
          (lh_iter_tm e c
            (lh_arr_tm (lh_sym e lh_r_nat) (lh_sym e lh_r_nat))
            (lh_lam_tm (lh_sym e lh_r_nat) (lh_var 0))
            (lh_lam_tm (lh_sym e lh_r_nat)
              (lh_binary e lh_r_div (lh_apply (lh_var 1) (lh_var 0)) (lh_numeral 2)))
            (lh_var 0))
          (lh_var 1)))`;;

let LH_SHR_BODY = new_definition
 `lh_shr_body (x:num) (y:num) =
    (lh_at_num
        (lh_iteration (\m:num. m)
          (\i prev. (\m:num. (lh_native lh_r_div (lh_at_num prev m) 2))) y) x)`;;

let LH_SHR_LINK = prove
 (`!k:num->A->bool w e r d c en. oc_sizes k /\
    lh_numbers k w e en /\
    lh_num_rec k (lh_val w e lh_r_nat) en (w (lh_global c [1]) []) /\
    lh_uses_op k w e en lh_r_div
    ==> lh_link k w r d (lh_arrow_map k (lh_val w e lh_r_nat) en
          (lh_arrow_map k (lh_val w e lh_r_nat) en en)) lh_shr_body (lh_shr_term e c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LH_SHR_TERM] THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC LH_LINK_LAM THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  REWRITE_TAC[LH_SHR_BODY] THEN lh_link_tac);;
