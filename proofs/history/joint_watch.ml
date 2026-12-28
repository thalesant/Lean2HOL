let LH_JOINT_WATCH = new_definition
 `lh_joint_watch (k:num->A->bool) z u x r d old n r0 c gs wide0 e m cap fs ks wide q B i
       g N J G K H label <=>
    let pars = lh_pars (HD gs) and ps = lh_pars (HD fs) in
    let keys = lh_vocab (APPEND old (lh_permit r0 (lh_headers n gs))) in
    let exp = APPEND e (lh_permit r (lh_headers m wide)) in
    let hidden = MAP FST (lh_concat_map (lh_sibling_list q) ks) in
    lh_earlier_observer k z old n r0 c N J G wide0 pars x g /\
    lh_selected_scope k u exp m r cap wide ps N K H label i /\
    z (lh_global g []) [] = lh_eval k u r d B /\
    G (lh_global g []) = lh_marker k N (label i) [] (z (lh_global g []) []) (LENGTH (lh_indices (EL i wide))) /\
    (!a. a IN keys ==> G a = H a) /\ (!f j. lh_projection f j IN keys ==> J f = K f) /\
    (!f gs us. lh_older old f gs ==> G (lh_global f (MAP (lh_leval r0) us)) = {}) /\
    (!f gs us. lh_older e f gs ==> H (lh_global f (MAP (lh_leval r) us)) = {}) /\
    (!j. j < LENGTH wide /\ ~(j = i) ==> H (lh_global (lh_name (EL j wide)) (list_of_seq r m)) = {}) /\
    (!c ns. ~MEM c hidden ==> lh_pure (H (lh_global c ns))) /\
    (!bs. lh_pure (H (lh_bytes bs)))`;;
