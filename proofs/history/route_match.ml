(* A comparison for a pair of fields, before selecting any recursive
   argument. No inclusion of generated predicates is required here. *)
let LH_ROUTE_MATCH = new_definition
 `lh_route_match (k:num->A->bool) v0 d0 rows0 w0 names s W z v u ds ts <=>
    lh_from_args names s z \/
    ?t earlier later paint0 paint a0 r0 N0 J0 G0 e0 h0 a r N J G e h
       p x i es rs l public b j n m.
      lh_retraced t earlier /\ lh_retraced (lh_sub s t) later /\
      lh_branch_at k d0 (rows0 (lh_row_number k w0)) (SND (lh_unpair k w0)) p x i es rs /\
      lh_bounded k v0 l x es /\
      lh_exposure k a0 r0 N0 J0 G0 e0 h0 (paint0 earlier) (lh_input_route k v0 x es rs b) n /\
      lh_exposure k a r N J G e h (paint later) (lh_input_route k v u ds ts j) m /\
      lh_notes k a0 r0 N0 J0 G0 e0 h0 (paint0 earlier) =
        lh_notes k a r N J G e h (paint later) /\
      public b = lh_sub s (W i) /\ z = public j`;;
