(* ========================================================================= *)
(* The extraction theorem. The residue pressure decreases and the lows are   *)
(* recovered there; a lower bound for the catalyst price comes from          *)
(* coverage after a different reduction to a large auxiliary                 *)
(* characteristic; cancelling the catalyst price and taking limits recovers  *)
(* one exact copy in characteristic zero; the large-scale box choice         *)
(* (RH_ACTIVATION_EXTRACTION_EXISTS_BOX) gives the error uniformly; the      *)
(* copies accumulate over the lanes.                                         *)
(*                                                                           *)
(*   RH_ACTIVATION_EXTRACTION_LAW        the extraction theorem              *)
(*                                                                           *)
(* The theorem states the extraction law itself (no constant names the       *)
(* proposition; the notes on its encoding are in                             *)
(* RH/rh_activation_extraction_statement.ml); it is polymorphic in the       *)
(* types A of the field of the cold price and K of the number field.         *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_activation_extraction_statement.ml,                *)
(* RH/rh_activation_sensor_law.ml and RH/rh_pressure_mask_law.ml). The       *)
(* sensor laws are no hypotheses: they are the theorem                       *)
(* RH_ACTIVATION_SENSORS_LAW                                                 *)
(* (RH/rh_activation_sensor_product_formula.ml, which this file also         *)
(* needs): the lemmas RH_ACTIVATION_EXTRACTION_FINAL_LOWS_LE and _COPY_LE    *)
(* cite its first conjunct (the limit of the sensor price) at the            *)
(* coefficient ring integer_ring (type int), with the field (:A) of the      *)
(* cold price and (in _LOWS_LE) the residue field integer_mod_ring q (type   *)
(* int) as pricing fields. The auxiliary lemmas are                          *)
(* RH_ACTIVATION_EXTRACTION_FINAL_LOWS_LE, _CATALYST_LOWER and _COPY_LE; the *)
(* comparison of two barred limits, RH_ACTIVATION_EXTRACTION_FINAL_BAR_ERROR,*)
(* stands in RH/rh_activation_sensor_defs.ml.                                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_extraction_statement.ml";;
needs "RH/rh_activation_sensor_law.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_activation_extraction_amplify.ml";;
needs "RH/rh_activation_extraction_residue.ml";;
needs "RH/rh_activation_mask_price_join.ml";;
needs "Tensor/rh_price_basic.ml";;
needs "RH/rh_activation_sensor_product_formula.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_EXTRACTION_FINAL_LOWS_LE = prove
 (`!(q:num) (a:A ring)
    (pr:(A->real)#(plane_price#(int->A)))
    (Jq:plane_price_int) (V:(real^2)view)
    (J:idx->bool) (lows:idx->rh_low) (S:rh_int_sensors).
     rh_digit_prime q /\ rh_pricing integer_ring a pr /\
     rh_cold_price (integer_mod_ring q) Jq /\
     rh_activation_extraction_is_reduction integer_ring pr
       (rh_digit_prime_res q) Jq /\
     FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\ FINITE J /\
     (!i. i IN J ==> rh_low q (rh_view_carrier V) (lows i)) /\
     rh_activation_sensors S /\
     (!i. i IN J ==> rh_activation_sensors_covers S (rh_low_x (lows i)) q
                       (rh_low_v (lows i)))
     ==> rh_price_center (integer_mod_ring q) Jq
           (rh_view_with_lows q V J lows) <=
         rh_activation_sensors_bar integer_ring a S V pr`,
  (REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `prime q` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_digit_prime]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_digit_prime_res q = ring_of_int (integer_mod_ring q)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; rh_digit_prime_res; INTEGER_MOD_RING_OF_INT];
    ALL_TAC] THEN
  ABBREV_TAC `P' = rh_pricing_comp (rh_cold_price_pricing (integer_mod_ring q) Jq)
                     (rh_digit_prime_res q)` THEN
  SUBGOAL_THEN `rh_pricing integer_ring (integer_mod_ring q) P'` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICING_COMP; RH_COLD_PRICE_PRICING; RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_view_carrier (rh_view_with_lows q V (J:idx->bool) lows) = rh_view_carrier V`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RH_VIEW_REL_WITH_LOWS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!W t. FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\ &0 < t
          ==> rh_price_center (integer_mod_ring q) Jq W <=
              rh_activation_sensors_price integer_ring (integer_mod_ring q) S W P' t`
  (LABEL_TAC "cen") THENL
   [ASM_SMT_TAC[rh_activation_sensors_price; RH_PRICING_COMP_APPLY; RH_COLD_PRICE_PRICING_APPLY;
     RH_PRICING_CENTER_LE_MASK_PRICE; INTEGER_RING; RH_ACTIVATION_SENSORS_NEG;
     rh_activation_sensors; rh_activation_sensors_masks; RH_ACTIVATION_TENT_MASK_VALID];
    ALL_TAC]) THEN
  (TRANS_TAC REAL_LE_TRANS `rh_activation_sensors_bar integer_ring (integer_mod_ring q) S
     (rh_view_with_lows q V (J:idx->bool) lows) P'` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_ACTIVATION_EXTRACTION_FINAL_BAR_ERROR THEN
    MAP_EVERY EXISTS_TAC
     [`\t:real. rh_price_center (integer_mod_ring q) Jq
                  (rh_view_with_lows q V (J:idx->bool) lows)`;
      `rh_activation_sensors_price integer_ring (integer_mod_ring q) S
         (rh_view_with_lows q V (J:idx->bool) lows) P'`; `&0`] THEN
    ASM_SIMP_TAC[LIMIT_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV; real_div; REAL_MUL_LZERO;
      REAL_ADD_RID; CONJUNCT1 RH_ACTIVATION_SENSORS_LAW;
      RH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS];
    ALL_TAC]) THEN
  (TRANS_TAC REAL_LE_TRANS `rh_activation_sensors_bar integer_ring (integer_mod_ring q) S V P'` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RH_ACTIVATION_EXTRACTION_FINAL_BAR_ERROR THEN
    MAP_EVERY EXISTS_TAC
     [`rh_activation_sensors_price integer_ring (integer_mod_ring q) S V P'`;
      `rh_activation_sensors_price integer_ring (a:A ring) S V pr`; `&0`] THEN
    ASM_SMT_TAC[real_div; REAL_MUL_LZERO; REAL_ADD_RID; RH_ACTIVATION_SENSORS_LAW;
      RH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS; rh_activation_sensors_price;
      RH_ACTIVATION_EXTRACTION_IS_REDUCTION_MASK_PRICE; FIELD_INTEGER_MOD_RING; INTEGER_RING;
      RING_HOMOMORPHISM_INTEGER_RING_OF_INT]]) THEN
  (MP_TAC(ISPECL
   [`rh_view_carrier (V:(real^2)view)`; `J:idx->bool`;
    `\W. rh_activation_sensors_bar integer_ring (integer_mod_ring q) S W
           (P':(int->real)#(plane_price_int#(int->int)))`; `V:(real^2)view`;
    `\i. rh_view_copy (rh_view_carrier (V:(real^2)view))
           (rh_low_dest ((lows:idx->rh_low) i)) (rh_low_res q (lows i))`;
    `\i:idx. &0`] RH_VIEW_PRICE_JOIN_LE_ADD) THEN
  REWRITE_TAC[SUM_0; REAL_ADD_RID; GSYM rh_view_with_lows] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[RH_VIEW_REL_COPY] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_activation_extraction_reach q (rh_low_v ((lows:idx->rh_low) i))
      (rh_activation_sensors_i S) (rh_activation_sensors_masks S)
      (rh_activation_sensors_z (S:rh_int_sensors))
      (rh_low_x (lows i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_sensors_covers; rh_activation_extraction_reach;
     rh_activation_sensors_has; rh_activation_sensors_masks; rh_activation_sensors;
     RH_ACTIVATION_TENT_MASK_PROFILE];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL
   [`integer_ring`; `q:num`; `rh_low_v ((lows:idx->rh_low) i)`;
    `rh_activation_sensors_i (S:rh_int_sensors)`;
    `rh_activation_sensors_masks (S:rh_int_sensors)`;
    `rh_activation_sensors_z (S:rh_int_sensors)`;
    `rh_low_x ((lows:idx->rh_low) i)`; `rh_digit_prime_res q`;
    `Jq:plane_price_int`; `W:(real^2)view`] RH_ACTIVATION_EXTRACTION_REACH_COPY) THEN
  ASM_SIMP_TAC[INTEGER_RING; IN_UNIV; RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_SENSORS_NEG; rh_activation_sensors; rh_activation_sensors_masks;
     RH_ACTIVATION_TENT_MASK_VALID; rh_low];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `cc:real`) THEN
  MATCH_MP_TAC RH_ACTIVATION_EXTRACTION_FINAL_BAR_ERROR THEN
  MAP_EVERY EXISTS_TAC
   [`rh_activation_sensors_price integer_ring (integer_mod_ring q) S
       (rh_view_sup W (rh_view_copy (rh_view_carrier (V:(real^2)view))
          (rh_low_dest ((lows:idx->rh_low) i)) (rh_low_res q (lows i)))) P'`;
    `rh_activation_sensors_price integer_ring (integer_mod_ring q) S W P'`;
    `cc:real`] THEN
  ASM_SIMP_TAC[CONJUNCT1 RH_ACTIVATION_SENSORS_LAW; RH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS;
    RH_VIEW_REL_SUP; RH_VIEW_REL_COPY; INTER_IDEMPOT; rh_activation_sensors_price; rh_low_dest;
    rh_low_res]));;

let RH_ACTIVATION_EXTRACTION_FINAL_CATALYST_LOWER = prove
 (`!(a:A ring)
    (pr:(A->real)#(plane_price#(int->A)))
    (p:num) (rho:int->int) (Jp:plane_price_int)
    (S:rh_int_sensors) (b:(int)rh_activation_extraction_box)
    (w:idx->int) (d:real).
     prime p /\
     rh_pricing integer_ring a pr /\
     ring_homomorphism (integer_ring,integer_mod_ring p) rho /\
     rh_cold_price (integer_mod_ring p) Jp /\
     rh_activation_extraction_is_reduction integer_ring pr rho Jp /\
     (!x y. x IN rh_activation_extraction_box_z b /\
            y IN rh_activation_extraction_box_z b /\ rho x = rho y ==> x = y) /\
     rh_activation_sensors S /\ rh_activation_extraction_box integer_ring b /\
     rh_activation_sensors_covers_small S w p (&1 / &100) d
     ==> ?c. !t. &0 < t
                 ==> norm rh_final_site *
                     lib_rlog (&(CARD (rh_activation_extraction_box_z b))) <=
                     rh_activation_extraction_lane_catalyst_price a pr t S b w
                       rh_final_site d + c / t`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPECL [`w:idx->int`; `rh_final_site`; `d:real`] o
    MATCH_MP RH_ACTIVATION_EXTRACTION_LANE_SENSORS) THEN
  SUBGOAL_THEN
   `rh_activation_extraction_reach p (&1 / &100)
      (rh_activation_extraction_lane_relevant (S:rh_int_sensors) w d)
      (rh_activation_extraction_lane_catalyst S rh_final_site)
      (\i l. @z:int. l = ixint z) (\l. @z:int. l = ixint z)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `rh_activation_sensors_covers_small (S:rh_int_sensors) w p (&1 / &100) d` THEN
    REWRITE_TAC[rh_activation_sensors_covers_small; rh_activation_extraction_reach;
                rh_activation_sensors_has] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s0:real` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `s:real` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `nn:num` (X_CHOOSE_THEN `tt:rh_activation_tent`
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `k:idx` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`nn:num`; `k:idx`] THEN
    SUBGOAL_THEN `k IN rh_activation_extraction_lane_relevant
                    (S:rh_int_sensors) w d` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[rh_activation_extraction_lane_relevant; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SMT_TAC[rh_activation_extraction_lane_catalyst; rh_activation_tent_catalyst;
      RH_MASK_PROFILE_CAP; RH_ACTIVATION_TENT_MASK_VALID; RH_PL_INF_APPLY; RH_PAIR_PL_APPLY;
      RH_ACTIVATION_TENT_MASK_PROFILE; rh_pair_eval; RH_PAIR_MK_PROJ; rh_final_site; DOT_LMUL;
      RH_AXIS_INNER];
    ALL_TAC]) THEN
  (ABBREV_TAC `Rel = rh_activation_extraction_lane_relevant (S:rh_int_sensors) w d` THEN
  ABBREV_TAC `Cat = rh_activation_extraction_lane_catalyst
                       (S:rh_int_sensors) rh_final_site` THEN
  ABBREV_TAC `Zb = rh_activation_extraction_box_z (b:(int)rh_activation_extraction_box)` THEN
  SUBGOAL_THEN `FINITE (Zb:int->bool) /\ ~(Zb = {})` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_extraction_box]; ALL_TAC] THEN
  ABBREV_TAC `Dz = IMAGE ixint (Zb:int->bool)` THEN
  SUBGOAL_THEN `FINITE (Dz:idx->bool) /\ ~(Dz = {})` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Dz" THEN ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY]; ALL_TAC] THEN
  ASSUME_TAC RH_ACTIVATION_EXTRACTION_AMPLIFY_SELECT_IXINT) THEN
  (MP_TAC(ISPECL
   [`integer_ring`; `p:num`; `&1 / &100`; `Rel:idx->bool`; `Cat:idx->rh_mask`;
    `\i:idx l:idx. @z:int. l = ixint z`; `\l:idx. @z:int. l = ixint z`;
    `rho:int->int`; `Jp:plane_price_int`; `rh_view_bot (Dz:idx->bool):(real^2)view`]
    RH_ACTIVATION_EXTRACTION_REACH_COPY) THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_BOT; INTEGER_RING; IN_UNIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM rh_final_site] THEN
  DISCH_THEN(X_CHOOSE_TAC `cc:real`) THEN EXISTS_TAC `cc:real` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `P' = rh_pricing_comp (rh_cold_price_pricing (integer_mod_ring p) Jp)
                                   (rho:int->int)` THEN
  ABBREV_TAC `W = rh_view_sup (rh_view_bot Dz)
                    (rh_view_copy Dz rh_final_site (\l. (rho:int->int) (@z. l = ixint z)))
                  :(real^2)view`) THEN
  (SUBGOAL_THEN
   `norm rh_final_site * lib_rlog (&(CARD (Zb:int->bool))) =
    rh_price_center (integer_mod_ring p) Jp (W:(real^2)view)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(W:(real^2)view) = rh_view_atom rh_final_site (Dz:idx->bool)`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `rh_view_copy (Dz:idx->bool) rh_final_site (\l. (rho:int->int) (@z. l =
        ixint z)):(real^2)view` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; RH_VIEW_REL_BOT; RH_VIEW_REL_COPY];
        MATCH_MP_TAC RH_VIEW_COPY_INJECTIVE THEN EXPAND_TAC "Dz" THEN
        REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    ASM_SMT_TAC[CARD_IMAGE_INJ; TR_BASIC_IXNUM_INJ; RH_PRICE_CENTER_ATOM; rh_cold_price;
      rh_plane_price];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `rh_pricing_mask_price integer_ring (integer_mod_ring p) P' t
    (W:(real^2)view) Rel Cat (\i l. @z:int. l = ixint z)` THEN
  SUBGOAL_THEN `rh_pricing integer_ring (integer_mod_ring p) P'` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICING_COMP; RH_COLD_PRICE_PRICING];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "P'" THEN
    MP_TAC(ISPECL
     [`integer_ring`; `integer_mod_ring p`;
      `rh_pricing_comp (rh_cold_price_pricing (integer_mod_ring p) Jp) (rho:int->int)`;
      `t:real`; `W:(real^2)view`; `Rel:idx->bool`; `Cat:idx->rh_mask`;
      `\i:idx l:idx. @z:int. l = ixint z`] RH_PRICING_CENTER_LE_MASK_PRICE) THEN
    REWRITE_TAC[RH_PRICING_COMP_APPLY; RH_COLD_PRICE_PRICING_APPLY] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[INTEGER_RING; IN_UNIV] THEN
    EXPAND_TAC "W" THEN
    ASM_REWRITE_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_BOT; RH_VIEW_REL_COPY; INTER_IDEMPOT];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `rh_pricing_mask_price integer_ring (integer_mod_ring p) P' t (rh_view_bot
    (Dz:idx->bool):(real^2)view) Rel Cat (\i l. @z:int. l = ixint z) + cc / t` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_LE_RADD; rh_activation_extraction_lane_catalyst_price] THEN
  EXPAND_TAC "P'" THEN
  MATCH_MP_TAC RH_ACTIVATION_EXTRACTION_IS_REDUCTION_MASK_PRICE THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; INTEGER_RING; IN_UNIV; RH_VIEW_REL_BOT]));;

let RH_ACTIVATION_EXTRACTION_FINAL_COPY_LE = prove
 (`!(a:A ring)
    (pr:(A->real)#(plane_price#(int->A)))
    (p:num) (rho:int->int) (Jp:plane_price_int)
    (S:rh_int_sensors) (b:(int)rh_activation_extraction_box)
    (w:idx->int) (d:real) (V:(real^2)view) (delta:real).
     prime p /\
     rh_pricing integer_ring a pr /\
     ring_homomorphism (integer_ring,integer_mod_ring p) rho /\
     rh_cold_price (integer_mod_ring p) Jp /\
     rh_activation_extraction_is_reduction integer_ring pr rho Jp /\
     (!x y. x IN rh_activation_extraction_box_z b /\
            y IN rh_activation_extraction_box_z b /\ rho x = rho y ==> x = y) /\
     rh_activation_sensors S /\ rh_activation_extraction_box integer_ring b /\
     rh_activation_sensors_covers_small S w p (&1 / &100) d /\
     (!y. y IN ring_carrier a ==> rh_pricing_v pr y <= &1) /\
     (!x y. rh_pricing_map pr x = rh_pricing_map pr y ==> x = y) /\
     FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
     (!l. l IN rh_view_carrier V ==> w l IN rh_activation_extraction_box_w b) /\
     log(&(CARD(rh_activation_extraction_box_c b))) <=
     &(rh_activation_extraction_box_b b) * delta /\
     log(&(CARD(rh_activation_extraction_box_z_prime b))) <=
     log(&(CARD(rh_activation_extraction_box_z b))) + delta
     ==> rh_activation_sensors_bar integer_ring a S
           (rh_view_sup V (rh_view_copy (rh_view_carrier V) rh_final_site w))
           pr <=
         rh_activation_sensors_bar integer_ring a S V pr +
         (&2 * abs d + &2 * norm rh_final_site) * delta`,
  (REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_EXTRACTION_FINAL_CATALYST_LOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN
  ABBREV_TAC `V' = rh_view_sup V (rh_view_copy (rh_view_carrier V) rh_final_site (w:idx->int))` THEN
  SUBGOAL_THEN `rh_view_carrier (V':(real^2)view) = rh_view_carrier (V:(real^2)view)` ASSUME_TAC THENL
   [EXPAND_TAC "V'" THEN REWRITE_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPY; INTER_IDEMPOT];
    ALL_TAC]) THEN
  (MATCH_MP_TAC RH_ACTIVATION_EXTRACTION_FINAL_BAR_ERROR THEN
  MAP_EVERY EXISTS_TAC
   [`rh_activation_sensors_price integer_ring (a:A ring) S (V':(real^2)view) pr`;
    `\t. rh_activation_sensors_price integer_ring (a:A ring) S (V:(real^2)view) pr t +
         (&2 * abs d + &2 * norm rh_final_site) * delta`;
    `c:real`] THEN
  ASM_SIMP_TAC[CONJUNCT1 RH_ACTIVATION_SENSORS_LAW;
      RH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM tendsto_real_def] THEN ASM_SIMP_TAC[REALLIM_ADD; REALLIM_CONST; ETA_AX;
      tendsto_real_def; CONJUNCT1 RH_ACTIVATION_SENSORS_LAW;
      RH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC) THEN
  (MP_TAC(ISPECL [`a:A ring`; `pr:(A->real)#(plane_price#(int->A))`;
                 `t:real`; `S:rh_int_sensors`;
                 `b:(int)rh_activation_extraction_box`; `w:idx->int`;
                 `rh_final_site`; `d:real`; `V:(real^2)view`]
     RH_ACTIVATION_EXTRACTION_LANE_AMPLIFY) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `0 < rh_activation_extraction_box_b (b:(int)rh_activation_extraction_box) /\
    0 < CARD (rh_activation_extraction_box_c b) /\
    0 < CARD (rh_activation_extraction_box_z b) /\
    0 < CARD (rh_activation_extraction_box_z_prime b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_extraction_box;
     CARD_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS; REAL_OF_NUM_LT]) THEN
  (REPEAT DISCH_TAC THEN MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
  EXISTS_TAC `&(rh_activation_extraction_box_b (b:(int)rh_activation_extraction_box))` THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
  MP_TAC(ISPECL [`&2 * abs d + norm rh_final_site`;
                 `log(&(CARD(rh_activation_extraction_box_c (b:(int)rh_activation_extraction_box))))`;
                 `&(rh_activation_extraction_box_b (b:(int)rh_activation_extraction_box)) * delta`]
         REAL_LE_LMUL) THEN
  MP_TAC(ISPECL [`&(rh_activation_extraction_box_b (b:(int)rh_activation_extraction_box)) *
                  norm rh_final_site`;
                 `log(&(CARD(rh_activation_extraction_box_z_prime (b:(int)rh_activation_extraction_box))))`;
                 `log(&(CARD(rh_activation_extraction_box_z (b:(int)rh_activation_extraction_box)))) + delta`]
         REAL_LE_LMUL) THEN
  MP_TAC(ISPECL [`&(rh_activation_extraction_box_b (b:(int)rh_activation_extraction_box))`;
                 `norm rh_final_site *
                  log(&(CARD(rh_activation_extraction_box_z (b:(int)rh_activation_extraction_box))))`;
                 `rh_activation_extraction_lane_catalyst_price (a:A ring) pr t S b w rh_final_site d +
                  c / t`]
         REAL_LE_LMUL) THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; NORM_POS_LE;
               REAL_ARITH `&0 <= x ==> &0 <= &2 * abs d + x`] THEN
  ASM_REAL_ARITH_TAC));;

(* ------------------------------------------------------------------------- *)
(* The extraction theorem.                                                   *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_EXTRACTION_LAW = prove
 (`!(w:real) (C:real) (eps:real).
      &0 <= w /\ &0 <= C /\ &0 < eps
      ==> ?N. !m. N <= m
              ==> !(a:A ring) (H:plane_price)
                   (k:K ring) (i:K->A) (q:num)
                   (Jq:plane_price_int).
                    rh_cold_price a H /\ number_field k /\
                    ring_homomorphism (k,a) i /\
                    rh_digit_prime q /\
                    rh_cold_price (integer_mod_ring q) Jq /\
                    rh_activation_extraction_is_reduction integer_ring
                      (rh_cold_price_global a H k i) (rh_digit_prime_res q) Jq
                    ==> !(p:num) (rho:int->int)
                         (Jp:plane_price_int).
                          prime p /\
                          ring_homomorphism (integer_ring,integer_mod_ring p)
                            rho /\
                          rh_cold_price (integer_mod_ring p) Jp /\
                          rh_activation_extraction_is_reduction integer_ring
                            (rh_cold_price_global a H k i) rho Jp /\
                          &m pow 2 <= log(&p)
                          ==> !(V:(real^2)view) (J:idx->bool)
                               (lows:idx->rh_low) (n:num) (z:num->idx->int)
                               (S:rh_int_sensors).
                                FINITE (rh_view_carrier V) /\
                                ~(rh_view_carrier V = {}) /\ FINITE J /\
                                (!b. b IN J
                                     ==> rh_low q (rh_view_carrier V)
                                           (lows b)) /\
                                rh_activation_sensors S /\
                                (!b. b IN J
                                     ==> rh_activation_sensors_covers S
                                           (rh_low_x (lows b)) q
                                           (rh_low_v (lows b))) /\
                                (!j. j < n
                                     ==> rh_activation_sensors_covers_small S
                                           (z j) p (&1 / &100) C) /\
                                (!j e. j < n /\ e IN rh_view_carrier V
                                       ==> rh_width_le (z j e) (w * &m))
                                ==> rh_price_center (integer_mod_ring q) Jq
                                      (rh_view_with_final q V J lows n z) <=
                                    rh_activation_sensors_bar integer_ring a S
                                      V
                                      (rh_cold_price_global a H k i) +
                                    &n * eps`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Cst = &2 * abs C + &2 * norm rh_final_site` THEN
  SUBGOAL_THEN `&0 < Cst` ASSUME_TAC THENL
   [ASM_SMT_TAC[NORM_POS_LT; rh_final_site; rh_axis; CART_EQ; DIMINDEX_2; FORALL_2;
     VECTOR_2; VEC_COMPONENT; VECTOR_MUL_COMPONENT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`w:real`; `eps / Cst`] RH_ACTIVATION_EXTRACTION_EXISTS_BOX) THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(int)rh_activation_extraction_box` STRIP_ASSUME_TAC) THEN
  REPEAT STRIP_TAC) THEN
  (SUBGOAL_THEN
   `rh_pricing integer_ring (a:A ring) (rh_cold_price_global a H (k:K ring) i) /\
    (!y. y IN ring_carrier a
         ==> rh_pricing_v (rh_cold_price_global a H k i) y <= &1) /\
    (!x y. rh_pricing_map (rh_cold_price_global a H k i) x =
           rh_pricing_map (rh_cold_price_global a H k i) y ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_COLD_PRICE_GLOBAL; RH_COLD_PRICE_GLOBAL_APPLY] THEN
    ASM_SMT_TAC[RH_TRIV_AV_APPLY; NUMBER_FIELD_ALT; rh_cold_price; rh_price; rh_flex_price;
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; RING_1; RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL;
      ring_monomorphism; RING_OF_INT; RING_OF_INT_EQ_CHAR_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN rh_activation_extraction_box_z (b:(int)rh_activation_extraction_box) /\
          y IN rh_activation_extraction_box_z b /\ (rho:int->int) x = rho y ==> x = y`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `p:num` o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "log")) (concl th))) THEN
    ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!x y. (\i. if i < n then (z:num->idx->int) i x else &0) =
          (\i. if i < n then z i y else &0) <=>
          !i. i < n ==> z i x = z i y`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_with_final q V (J:idx->bool) lows n z =
    rh_view_with_lows q
      (rh_view_sup V
        (rh_view_join (rh_view_carrier V) {j | j < n}
           (\j. rh_view_copy (rh_view_carrier V) rh_final_site
                  ((z:num->idx->int) j))))
      J lows`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[rh_view_with_final; GSYM RH_VIEW_WITH_LOWS_SUP] THEN AP_TERM_TAC THEN
    SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_COPY; RH_VIEW_REL_JOIN; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[];
    ALL_TAC]) THEN
  (ABBREV_TAC
   `U = rh_view_join (rh_view_carrier (V:(real^2)view)) {j | j < n}
          (\j. rh_view_copy (rh_view_carrier V) rh_final_site
                 ((z:num->idx->int) j))` THEN
  SUBGOAL_THEN `rh_view_carrier (rh_view_sup V U) = rh_view_carrier (V:(real^2)view)`
  ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN
    SIMP_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_JOIN; FINITE_NUMSEG_LT;
             RH_VIEW_REL_COPY; EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `rh_activation_sensors_bar integer_ring (a:A ring) S (rh_view_sup V U)
    (rh_cold_price_global a H (k:K ring) i)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_EXTRACTION_FINAL_LOWS_LE];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL
   [`rh_view_carrier (V:(real^2)view)`; `{j:num | j < n}`;
    `\W. rh_activation_sensors_bar integer_ring (a:A ring) S W
           (rh_cold_price_global a H (k:K ring) i)`;
    `V:(real^2)view`;
    `\j. rh_view_copy (rh_view_carrier (V:(real^2)view)) rh_final_site
           ((z:num->idx->int) j)`;
    `\j:num. eps:real`] RH_VIEW_PRICE_JOIN_LE_ADD) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; SUM_CONST; CARD_NUMSEG_LT; RH_VIEW_REL_COPY; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`W:(real^2)view`; `j:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `rh_cold_price_global (a:A ring) H (k:K ring) i`;
                 `p:num`; `rho:int->int`; `Jp:plane_price_int`;
                 `S:rh_int_sensors`; `b:(int)rh_activation_extraction_box`;
                 `(z:num->idx->int) j`; `C:real`; `W:(real^2)view`; `eps / Cst`]
     RH_ACTIVATION_EXTRACTION_FINAL_COPY_LE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ]]));;
