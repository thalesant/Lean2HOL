let LH_RETRACE_DISCOVERED = prove
 (`!e s p q fs ps keys hits names old t n.
    lh_discovery e s p q fs ps keys hits /\ SND p = LENGTH ps /\
    (!gs us qs f d xs. MEM (lh_nested gs us qs) keys /\
       MEM (lh_found (lh_nested gs us qs) f d xs) hits ==>
       MEM (q (lh_nested gs us qs) f) names /\
       old (q (lh_nested gs us qs) f) = (f,us,qs)) /\
    lh_absent names t /\
    (!u. MEM u (FST (lh_walk e s p q n [] [] t)) ==> MEM u hits)
    ==> lh_retraced t (lh_unwrite (lh_back names old (SND p)) n [] (SND (lh_walk e s p q n [] [] t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LH_RETRACED] THEN
  MAP_EVERY EXISTS_TAC [`e:lh_item list`;`s:num list`;`p:lh_level list#num`;
    `q:lh_instance->num->num`;`names:num list`;`old:num->num#lh_level list#lh_term list`;
    `n:num`] THEN REWRITE_TAC[GSYM ALL_MEM] THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LH_REGISTERED_HIT THEN EXISTS_TAC `ps:lh_entry list` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LH_DISCOVERED; LH_HIT_KEY]);;
