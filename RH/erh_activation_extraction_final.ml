(* ========================================================================= *)
(* The extraction theorem for a general number field K. General version of   *)
(* RH/rh_activation_extraction_final.ml (the case K = Q). The residue        *)
(* pressure decreases and the lows are recovered there; a lower bound for    *)
(* the catalyst price comes from coverage after a different reduction to a   *)
(* large auxiliary characteristic; cancelling the catalyst price and taking  *)
(* limits recovers one exact copy in characteristic zero; the large-scale    *)
(* box choice (ERH_ACTIVATION_EXTRACTION_EXISTS_BOX) gives the error         *)
(* uniformly; the copies accumulate over the lanes.                          *)
(*                                                                           *)
(*   ERH_ACTIVATION_EXTRACTION_LAW        the extraction theorem             *)
(*                                                                           *)
(* No constant names the proposition; the notes on its encoding are in       *)
(* RH/erh_activation_extraction_statement.ml.                                *)
(*                                                                           *)
(* Encoding (RH/erh_activation_extraction_statement.ml,                      *)
(* RH/erh_activation_extraction_amplify.ml,                                  *)
(* RH/erh_activation_sensor_law.ml, RH/erh_activation_extraction_box.ml      *)
(* and RH/rh_pressure_mask_law.ml). The sensor laws are no hypotheses: they  *)
(* are the theorem                                                           *)
(* ERH_ACTIVATION_SENSORS_LAW (RH/erh_activation_sensor_product_formula.ml,  *)
(* which this file also needs), cited for its first conjunct (the limit of   *)
(* the sensor price) at the types used by the proof: the coefficient type K  *)
(* of O_K (ring_of_integers k, a subring of the number field k:K ring) with  *)
(* the field A of the cold price and the residue fields integer_mod_ring q   *)
(* and integer_mod_ring p (type int) as pricing fields.                      *)
(* The lanes are those of RH/erh_activation_extraction_amplify.ml with       *)
(* r = ring_of_integers k. The auxiliary lemmas are                          *)
(* RH_ACTIVATION_EXTRACTION_FINAL_BAR_ERROR of                               *)
(* RH/rh_activation_sensor_defs.ml (it does not depend on K; with            *)
(* RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER), and                           *)
(* ERH_ACTIVATION_EXTRACTION_FINAL_LOWS_LE, _CATALYST_LOWER, _COPY_LE, the   *)
(* general versions (_CATALYST_LOWER and _COPY_LE for any coefficient        *)
(* ring; the labels of the catalyst system are the codes                     *)
(* erh_activation_extraction_lane_code of                                    *)
(* RH/erh_activation_extraction_amplify.ml, decoded by                       *)
(* ERH_ACTIVATION_EXTRACTION_AMPLIFY_DECODE; the typing facts of the         *)
(* relevant sensors are ERH_ACTIVATION_EXTRACTION_LANE_SENSORS).             *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_activation_extraction_statement.ml";;
needs "RH/erh_activation_sensor_law.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/erh_activation_extraction_amplify.ml";;
needs "RH/rh_activation_extraction_residue.ml";;
needs "RH/rh_activation_mask_price_join.ml";;
needs "Tensor/rh_price_basic.ml";;
needs "RH/rh_activation_extraction_final.ml";;
needs "RH/rh_activation_sensor_product_formula.ml";;
needs "RH/erh_activation_sensor_product_formula.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas.                                                          *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_EXTRACTION_FINAL_LOWS_LE = prove
 (`!(k:K ring) (Q:(K)erh_digit_prime_data) (a:A ring)
    (pr:(A->real)#(plane_price#(K->A)))
    (Jq:plane_price_int) (V:(real^2)view)
    (J:idx->bool) (lows:idx->(K)erh_low) (S:(idx,K)rh_activation_sensors).
     erh_digit_prime k Q /\ rh_pricing (ring_of_integers k) a pr /\
     rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq /\
     rh_activation_extraction_is_reduction (ring_of_integers k) pr
       (erh_digit_prime_res Q) Jq /\
     FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\ FINITE J /\
     (!i. i IN J ==> erh_low k Q (rh_view_carrier V) (lows i)) /\
     rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V) S /\
     (!i. i IN J ==> rh_activation_sensors_covers S (erh_low_x (lows i))
                       (erh_digit_prime_q Q) (erh_low_v (lows i)))
     ==> rh_price_center (integer_mod_ring (erh_digit_prime_q Q)) Jq
           (erh_view_with_lows Q V J lows) <=
         rh_activation_sensors_bar (ring_of_integers k) a S V pr`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (fun l -> ASSUME_TAC(MATCH_MP l th))
    [ERH_DIGIT_PRIME_RES_HOM; ERH_DIGIT_PRIME_PRIME_Q]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER) THEN
  ABBREV_TAC `q = erh_digit_prime_q (Q:(K)erh_digit_prime_data)` THEN
  ABBREV_TAC `P' = rh_pricing_comp (rh_cold_price_pricing (integer_mod_ring q) Jq)
                     (erh_digit_prime_res (Q:(K)erh_digit_prime_data))` THEN
  SUBGOAL_THEN `rh_pricing (ring_of_integers (k:K ring)) (integer_mod_ring q) P'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICING_COMP; RH_COLD_PRICE_PRICING];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_view_carrier (erh_view_with_lows (Q:(K)erh_digit_prime_data) V (J:idx->bool) lows) = rh_view_carrier V`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ERH_VIEW_REL_WITH_LOWS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!W t. rh_view_carrier W = rh_view_carrier (V:(real^2)view) /\ &0 < t
          ==> rh_price_center (integer_mod_ring q) Jq W <=
              rh_activation_sensors_price (ring_of_integers (k:K ring)) (integer_mod_ring q) S W P' t`
  (LABEL_TAC "cen") THENL
   [ASM_SMT_TAC[rh_activation_sensors_price; RH_PRICING_COMP_APPLY; RH_COLD_PRICE_PRICING_APPLY;
     RH_PRICING_CENTER_LE_MASK_PRICE];
    ALL_TAC]) THEN
  (MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `rh_activation_sensors_bar (ring_of_integers (k:K ring)) (integer_mod_ring q) S
                (erh_view_with_lows (Q:(K)erh_digit_prime_data) V (J:idx->bool) lows) P'` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_ACTIVATION_EXTRACTION_FINAL_BAR_ERROR THEN
    MAP_EVERY EXISTS_TAC
     [`\t:real. rh_price_center (integer_mod_ring q) Jq
                 (erh_view_with_lows (Q:(K)erh_digit_prime_data) V (J:idx->bool) lows)`;
      `rh_activation_sensors_price (ring_of_integers (k:K ring)) (integer_mod_ring q) S
         (erh_view_with_lows (Q:(K)erh_digit_prime_data) V (J:idx->bool) lows) P'`;
      `&0`] THEN
    ASM_SIMP_TAC[LIMIT_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV; real_div; REAL_MUL_LZERO;
                 REAL_ADD_RID; CONJUNCT1 ERH_ACTIVATION_SENSORS_LAW];
    ALL_TAC]) THEN
  (MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `rh_activation_sensors_bar (ring_of_integers (k:K ring)) (integer_mod_ring q) S V P'` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RH_ACTIVATION_EXTRACTION_FINAL_BAR_ERROR THEN
    ASM_SMT_TAC[ERH_ACTIVATION_SENSORS_LAW;
      rh_activation_sensors_price; RH_ACTIVATION_EXTRACTION_IS_REDUCTION_MASK_PRICE;
      FIELD_INTEGER_MOD_RING]]) THEN
  (MP_TAC(ISPECL
   [`rh_view_carrier (V:(real^2)view)`; `J:idx->bool`;
    `\W. rh_activation_sensors_bar (ring_of_integers (k:K ring)) (integer_mod_ring q) S W
           (P':(int->real)#(plane_price_int#(K->int)))`; `V:(real^2)view`;
    `\i. rh_view_copy (rh_view_carrier (V:(real^2)view))
           (erh_low_dest ((lows:idx->(K)erh_low) i))
           (erh_low_res (Q:(K)erh_digit_prime_data) (lows i))`;
    `\i:idx. &0`] RH_VIEW_PRICE_JOIN_LE_ADD) THEN
  REWRITE_TAC[SUM_0; REAL_ADD_RID; GSYM erh_view_with_lows] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[RH_VIEW_REL_COPY] THEN
  REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `rh_activation_extraction_reach q (erh_low_v ((lows:idx->(K)erh_low) i))
      (rh_activation_sensors_i S) (rh_activation_sensors_masks S)
      (rh_activation_sensors_z (S:(idx,K)rh_activation_sensors))
      (erh_low_x (lows i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_sensors_covers; rh_activation_extraction_reach;
     rh_activation_sensors_has; rh_activation_sensors_masks; RH_ACTIVATION_TENT_MASK_PROFILE];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `&0 < erh_low_v ((lows:idx->(K)erh_low) i) /\
                (!l. l IN rh_view_carrier (V:(real^2)view)
                     ==> erh_low_x (lows i) l IN ring_carrier (ring_of_integers (k:K ring)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_low; erh_width_le];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL
   [`ring_of_integers (k:K ring)`; `q:num`; `erh_low_v ((lows:idx->(K)erh_low) i)`;
    `rh_activation_sensors_i (S:(idx,K)rh_activation_sensors)`;
    `rh_activation_sensors_masks (S:(idx,K)rh_activation_sensors)`;
    `rh_activation_sensors_z (S:(idx,K)rh_activation_sensors)`;
    `erh_low_x ((lows:idx->(K)erh_low) i)`;
    `erh_digit_prime_res (Q:(K)erh_digit_prime_data)`; `Jq:plane_price_int`; `W:(real^2)view`]
    RH_ACTIVATION_EXTRACTION_REACH_COPY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  (DISCH_THEN(X_CHOOSE_TAC `cc:real`) THEN
  MATCH_MP_TAC RH_ACTIVATION_EXTRACTION_FINAL_BAR_ERROR THEN
  MAP_EVERY EXISTS_TAC
   [`rh_activation_sensors_price (ring_of_integers (k:K ring)) (integer_mod_ring q) S
       (rh_view_sup W (rh_view_copy (rh_view_carrier (V:(real^2)view))
          (erh_low_dest ((lows:idx->(K)erh_low) i))
          (erh_low_res (Q:(K)erh_digit_prime_data) (lows i)))) P'`;
    `rh_activation_sensors_price (ring_of_integers (k:K ring)) (integer_mod_ring q) S W P'`;
    `cc:real`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[CONJUNCT1 ERH_ACTIVATION_SENSORS_LAW; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY;
      INTER_IDEMPOT];
    ASM_SIMP_TAC[CONJUNCT1 ERH_ACTIVATION_SENSORS_LAW];
    ASM_SMT_TAC[rh_activation_sensors_price; erh_low_dest; erh_low_res]]));;

let ERH_ACTIVATION_EXTRACTION_FINAL_CATALYST_LOWER = prove
 (`!(r:R ring) (a:A ring)
    (pr:(A->real)#(plane_price#(R->A)))
    (p:num) (rho:R->int) (Jp:plane_price_int)
    (S:(idx,R)rh_activation_sensors) (b:(R)rh_activation_extraction_box)
    (w:idx->R) (d:real).
     prime p /\
     rh_pricing r a pr /\
     ring_homomorphism (r,integer_mod_ring p) rho /\
     rh_cold_price (integer_mod_ring p) Jp /\
     rh_activation_extraction_is_reduction r pr rho Jp /\
     (!x y. x IN rh_activation_extraction_box_z b /\
            y IN rh_activation_extraction_box_z b /\ rho x = rho y ==> x = y) /\
     rh_activation_sensors S /\ rh_activation_extraction_box r b /\
     rh_activation_sensors_covers_small S w p (&1 / &100) d
     ==> ?c. !t. &0 < t
                 ==> norm rh_final_site *
                     lib_rlog (&(CARD (rh_activation_extraction_box_z b))) <=
                     erh_activation_extraction_lane_catalyst_price r a pr t S b w
                       rh_final_site d + c / t`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPECL [`w:idx->R`; `rh_final_site`; `d:real`] o
    MATCH_MP ERH_ACTIVATION_EXTRACTION_LANE_SENSORS) THEN
  ABBREV_TAC `Zb = rh_activation_extraction_box_z (b:(R)rh_activation_extraction_box)` THEN
  SUBGOAL_THEN `FINITE (Zb:R->bool) /\ ~(Zb = {}) /\ Zb SUBSET ring_carrier (r:R ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_extraction_box]; ALL_TAC] THEN
  ABBREV_TAC `Dz = IMAGE (erh_activation_extraction_lane_code (Zb:R->bool)) Zb` THEN
  SUBGOAL_THEN `FINITE (Dz:idx->bool) /\ ~(Dz = {})` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Dz" THEN ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY]; ALL_TAC] THEN
  ABBREV_TAC
   `dc = \l:idx. @z:R. z IN Zb /\ erh_activation_extraction_lane_code Zb z = l` THEN
  SUBGOAL_THEN
   `!l. l IN Dz
        ==> (dc:idx->R) l IN Zb /\ erh_activation_extraction_lane_code Zb (dc l) = l`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Dz"; "dc"] THEN
    ASM_SIMP_TAC[ERH_ACTIVATION_EXTRACTION_AMPLIFY_DECODE];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_activation_extraction_reach p (&1 / &100)
      (erh_activation_extraction_lane_relevant (S:(idx,R)rh_activation_sensors) w d)
      (erh_activation_extraction_lane_catalyst S rh_final_site)
      (\i:idx. (dc:idx->R)) dc`
  ASSUME_TAC THENL
   [UNDISCH_TAC `rh_activation_sensors_covers_small (S:(idx,R)rh_activation_sensors)
                   w p (&1 / &100) d` THEN
    REWRITE_TAC[rh_activation_sensors_covers_small; rh_activation_extraction_reach;
                rh_activation_sensors_has] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s0:real` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `s:real` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `nn:num` (X_CHOOSE_THEN `tt:rh_activation_tent`
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `kk:idx` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`nn:num`; `kk:idx`] THEN
    SUBGOAL_THEN `kk IN erh_activation_extraction_lane_relevant
                    (S:(idx,R)rh_activation_sensors) w d` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[erh_activation_extraction_lane_relevant; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SMT_TAC[erh_activation_extraction_lane_catalyst; rh_activation_tent_catalyst;
      RH_MASK_PROFILE_CAP; RH_ACTIVATION_TENT_MASK_VALID; RH_PL_INF_APPLY; RH_PAIR_PL_APPLY;
      RH_ACTIVATION_TENT_MASK_PROFILE; rh_pair_eval; RH_PAIR_MK_PROJ; rh_final_site; DOT_LMUL;
      RH_AXIS_INNER];
    ALL_TAC]) THEN
  (ABBREV_TAC `Rel = erh_activation_extraction_lane_relevant
                       (S:(idx,R)rh_activation_sensors) w d` THEN
  ABBREV_TAC `Cat = erh_activation_extraction_lane_catalyst
                       (S:(idx,R)rh_activation_sensors) rh_final_site` THEN
  MP_TAC(ISPECL
   [`r:R ring`; `p:num`; `&1 / &100`; `Rel:idx->bool`; `Cat:idx->rh_mask`;
    `\i:idx. (dc:idx->R)`; `dc:idx->R`; `rho:R->int`;
    `Jp:plane_price_int`; `rh_view_bot (Dz:idx->bool):(real^2)view`]
    RH_ACTIVATION_EXTRACTION_REACH_COPY) THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_BOT] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM rh_final_site] THEN
  DISCH_THEN(X_CHOOSE_TAC `cc:real`) THEN EXISTS_TAC `cc:real` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `P' = rh_pricing_comp (rh_cold_price_pricing (integer_mod_ring p) Jp)
                                   (rho:R->int)` THEN
  ABBREV_TAC `W = rh_view_sup (rh_view_bot Dz)
                    (rh_view_copy Dz rh_final_site (\l. (rho:R->int) ((dc:idx->R) l)))
                  :(real^2)view`) THEN
  (SUBGOAL_THEN
   `norm rh_final_site * lib_rlog (&(CARD (Zb:R->bool))) =
    rh_price_center (integer_mod_ring p) Jp (W:(real^2)view)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(W:(real^2)view) = rh_view_atom rh_final_site (Dz:idx->bool)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; RH_VIEW_REL_BOT; RH_VIEW_REL_COPY;
       RH_VIEW_COPY_INJECTIVE];
      ALL_TAC] THEN
    ASM_SMT_TAC[CARD_IMAGE_INJ; ERH_ACTIVATION_EXTRACTION_LANE_CODE_INJ; RH_PRICE_CENTER_ATOM;
      rh_cold_price; rh_plane_price];
    ALL_TAC] THEN
  UNDISCH_THEN `!x y. x IN Zb /\ y IN Zb /\ (rho:R->int) x = rho y ==> x = y`
    (K ALL_TAC) THEN
  TRANS_TAC REAL_LE_TRANS `rh_pricing_mask_price (r:R ring) (integer_mod_ring p) P' t
    (W:(real^2)view) Rel Cat (\i:idx. (dc:idx->R))` THEN
  SUBGOAL_THEN `rh_pricing (r:R ring) (integer_mod_ring p) P'` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICING_COMP; RH_COLD_PRICE_PRICING];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "P'" THEN
    MP_TAC(ISPECL
     [`r:R ring`; `integer_mod_ring p`;
      `rh_pricing_comp (rh_cold_price_pricing (integer_mod_ring p) Jp) (rho:R->int)`;
      `t:real`; `W:(real^2)view`; `Rel:idx->bool`; `Cat:idx->rh_mask`;
      `\i:idx. (dc:idx->R)`] RH_PRICING_CENTER_LE_MASK_PRICE) THEN
    REWRITE_TAC[RH_PRICING_COMP_APPLY; RH_COLD_PRICE_PRICING_APPLY] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN EXPAND_TAC "W" THEN
    ASM_REWRITE_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_BOT; RH_VIEW_REL_COPY; INTER_IDEMPOT] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `rh_pricing_mask_price (r:R ring) (integer_mod_ring p) P' t (rh_view_bot
    (Dz:idx->bool):(real^2)view) Rel Cat (\i:idx. (dc:idx->R)) + cc / t` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_LE_RADD; erh_activation_extraction_lane_catalyst_price] THEN
  EXPAND_TAC "P'" THEN
  MATCH_MP_TAC RH_ACTIVATION_EXTRACTION_IS_REDUCTION_MASK_PRICE THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; RH_VIEW_REL_BOT] THEN ASM SET_TAC[]));;

let ERH_ACTIVATION_EXTRACTION_FINAL_COPY_LE = prove
 (`!(r:R ring) (a:A ring)
    (pr:(A->real)#(plane_price#(R->A)))
    (p:num) (rho:R->int) (Jp:plane_price_int)
    (S:(idx,R)rh_activation_sensors) (b:(R)rh_activation_extraction_box)
    (w:idx->R) (d:real) (V:(real^2)view) (delta:real).
     prime p /\
     rh_pricing r a pr /\
     ring_homomorphism (r,integer_mod_ring p) rho /\
     rh_cold_price (integer_mod_ring p) Jp /\
     rh_activation_extraction_is_reduction r pr rho Jp /\
     (!x y. x IN rh_activation_extraction_box_z b /\
            y IN rh_activation_extraction_box_z b /\ rho x = rho y ==> x = y) /\
     rh_activation_sensors_over r (rh_view_carrier V) S /\
     rh_activation_extraction_box r b /\
     rh_activation_sensors_covers_small S w p (&1 / &100) d /\
     (!y. y IN ring_carrier a ==> rh_pricing_v pr y <= &1) /\
     (!x y. x IN ring_carrier r /\ y IN ring_carrier r /\
            rh_pricing_map pr x = rh_pricing_map pr y ==> x = y) /\
     FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
     (!l. l IN rh_view_carrier V ==> w l IN rh_activation_extraction_box_w b) /\
     log(&(CARD(rh_activation_extraction_box_c b))) <=
     &(rh_activation_extraction_box_b b) * delta /\
     log(&(CARD(rh_activation_extraction_box_z_prime b))) <=
     log(&(CARD(rh_activation_extraction_box_z b))) + delta
     ==> rh_activation_sensors_bar r a S
           (rh_view_sup V (rh_view_copy (rh_view_carrier V) rh_final_site w))
           pr <=
         rh_activation_sensors_bar r a S V pr +
         (&2 * abs d + &2 * norm rh_final_site) * delta`,
  (REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_ACTIVATION_EXTRACTION_FINAL_CATALYST_LOWER) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_activation_sensors_over]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN
  ABBREV_TAC `V' = rh_view_sup V (rh_view_copy (rh_view_carrier V) rh_final_site (w:idx->R))` THEN
  SUBGOAL_THEN `rh_view_carrier (V':(real^2)view) = rh_view_carrier (V:(real^2)view)` ASSUME_TAC THENL
   [EXPAND_TAC "V'" THEN REWRITE_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPY; INTER_IDEMPOT];
    ALL_TAC]) THEN
  (MATCH_MP_TAC RH_ACTIVATION_EXTRACTION_FINAL_BAR_ERROR THEN
  MAP_EVERY EXISTS_TAC
   [`rh_activation_sensors_price (r:R ring) (a:A ring) S (V':(real^2)view) pr`;
    `\t. rh_activation_sensors_price (r:R ring) (a:A ring) S (V:(real^2)view) pr t +
         (&2 * abs d + &2 * norm rh_final_site) * delta`;
    `c:real`] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[CONJUNCT1 ERH_ACTIVATION_SENSORS_LAW]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM tendsto_real_def] THEN MATCH_MP_TAC REALLIM_ADD THEN
    ASM_SIMP_TAC[REALLIM_CONST; ETA_AX; tendsto_real_def; CONJUNCT1 ERH_ACTIVATION_SENSORS_LAW];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN REWRITE_TAC[]) THEN
  (MP_TAC(ISPECL [`r:R ring`; `a:A ring`; `pr:(A->real)#(plane_price#(R->A))`;
                 `t:real`; `S:(idx,R)rh_activation_sensors`;
                 `b:(R)rh_activation_extraction_box`; `w:idx->R`;
                 `rh_final_site`; `d:real`; `V:(real^2)view`]
     ERH_ACTIVATION_EXTRACTION_LANE_AMPLIFY) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `0 < rh_activation_extraction_box_b (b:(R)rh_activation_extraction_box) /\
    0 < CARD (rh_activation_extraction_box_c b) /\
    0 < CARD (rh_activation_extraction_box_z b) /\
    0 < CARD (rh_activation_extraction_box_z_prime b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_extraction_box;
     CARD_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS; REAL_OF_NUM_LT]) THEN
  (REPEAT DISCH_TAC THEN MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
  EXISTS_TAC `&(rh_activation_extraction_box_b (b:(R)rh_activation_extraction_box))` THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
  MP_TAC(ISPECL [`&2 * abs d + norm rh_final_site`;
                 `log(&(CARD(rh_activation_extraction_box_c (b:(R)rh_activation_extraction_box))))`;
                 `&(rh_activation_extraction_box_b (b:(R)rh_activation_extraction_box)) * delta`]
         REAL_LE_LMUL) THEN
  MP_TAC(ISPECL [`&(rh_activation_extraction_box_b (b:(R)rh_activation_extraction_box)) *
                  norm rh_final_site`;
                 `log(&(CARD(rh_activation_extraction_box_z_prime (b:(R)rh_activation_extraction_box))))`;
                 `log(&(CARD(rh_activation_extraction_box_z (b:(R)rh_activation_extraction_box)))) + delta`]
         REAL_LE_LMUL) THEN
  MP_TAC(ISPECL [`&(rh_activation_extraction_box_b (b:(R)rh_activation_extraction_box))`;
                 `norm rh_final_site *
                  log(&(CARD(rh_activation_extraction_box_z (b:(R)rh_activation_extraction_box))))`;
                 `erh_activation_extraction_lane_catalyst_price (r:R ring) (a:A ring) pr t S b w rh_final_site d +
                  c / t`]
         REAL_LE_LMUL) THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; NORM_POS_LE;
               REAL_ARITH `&0 <= x ==> &0 <= &2 * abs d + x`] THEN
  ASM_REAL_ARITH_TAC));;

(* ------------------------------------------------------------------------- *)
(* The extraction theorem.                                                   *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_EXTRACTION_LAW = prove
 (`!(k:K ring) (w:real) (C:real) (eps:real).
      number_field k /\ &0 <= w /\ &0 <= C /\ &0 < eps
      ==> ?N. !m. N <= m
              ==> !(a:A ring) (H:plane_price)
                   (i:K->A) (Q:(K)erh_digit_prime_data)
                   (Jq:plane_price_int).
                    rh_cold_price a H /\ ring_homomorphism (k,a) i /\
                    erh_digit_prime k Q /\
                    rh_cold_price (integer_mod_ring (erh_digit_prime_q Q))
                      Jq /\
                    rh_activation_extraction_is_reduction (ring_of_integers k)
                      (erh_cold_price_global a H i) (erh_digit_prime_res Q) Jq
                    ==> !(p:num) (rho:K->int)
                         (Jp:plane_price_int).
                          prime p /\
                          ring_homomorphism
                            (ring_of_integers k,integer_mod_ring p) rho /\
                          rh_cold_price (integer_mod_ring p) Jp /\
                          rh_activation_extraction_is_reduction
                            (ring_of_integers k) (erh_cold_price_global a H i)
                            rho Jp /\
                          &m pow 2 <= log(&p)
                          ==> !(V:(real^2)view) (J:idx->bool)
                               (lows:idx->(K)erh_low) (n:num) (z:num->idx->K)
                               (S:(idx,K)rh_activation_sensors).
                                FINITE (rh_view_carrier V) /\
                                ~(rh_view_carrier V = {}) /\ FINITE J /\
                                (!b. b IN J
                                     ==> erh_low k Q (rh_view_carrier V)
                                           (lows b)) /\
                                rh_activation_sensors_over (ring_of_integers k)
                                  (rh_view_carrier V) S /\
                                (!b. b IN J
                                     ==> rh_activation_sensors_covers S
                                           (erh_low_x (lows b))
                                           (erh_digit_prime_q Q)
                                           (erh_low_v (lows b))) /\
                                (!j. j < n
                                     ==> rh_activation_sensors_covers_small S
                                           (z j) p (&1 / &100) C) /\
                                (!j e. j < n /\ e IN rh_view_carrier V
                                       ==> erh_width_le (ring_of_integers k)
                                             (z j e) (w * &m))
                                ==> rh_price_center
                                      (integer_mod_ring (erh_digit_prime_q Q))
                                      Jq
                                      (erh_view_with_final Q V J lows n z) <=
                                    rh_activation_sensors_bar
                                      (ring_of_integers k) a S V
                                      (erh_cold_price_global a H i) +
                                    &n * eps`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Cst = &2 * abs C + &2 * norm rh_final_site` THEN
  SUBGOAL_THEN `&0 < Cst` ASSUME_TAC THENL
   [ASM_SMT_TAC[NORM_POS_LT; rh_final_site; rh_axis; CART_EQ; DIMINDEX_2; FORALL_2;
     VECTOR_2; VEC_COMPONENT; VECTOR_MUL_COMPONENT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `w:real`; `eps / Cst`] ERH_ACTIVATION_EXTRACTION_EXISTS_BOX) THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(K)rh_activation_extraction_box` STRIP_ASSUME_TAC) THEN
  REPEAT STRIP_TAC) THEN
  (SUBGOAL_THEN
   `rh_pricing (ring_of_integers (k:K ring)) (a:A ring)
      (erh_cold_price_global a H (i:K->A)) /\
    (!y. y IN ring_carrier a
         ==> rh_pricing_v (erh_cold_price_global a H i) y <= &1) /\
    (!x y. x IN ring_carrier (ring_of_integers k) /\
           y IN ring_carrier (ring_of_integers k) /\
           rh_pricing_map (erh_cold_price_global a H i) x =
           rh_pricing_map (erh_cold_price_global a H i) y ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ERH_COLD_PRICE_GLOBAL; ERH_COLD_PRICE_GLOBAL_APPLY] THEN
    ASM_SMT_TAC[RH_TRIV_AV_APPLY; NUMBER_FIELD_IMP_FIELD; rh_cold_price; rh_price; rh_flex_price;
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; RING_1; RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL;
      ring_monomorphism; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN rh_activation_extraction_box_z (b:(K)rh_activation_extraction_box) /\
          y IN rh_activation_extraction_box_z b /\ (rho:K->int) x = rho y ==> x = y`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!x y. (\i. if i < n then (z:num->idx->K) i x else (ARB:K)) =
          (\i. if i < n then z i y else ARB) <=>
          !i. i < n ==> z i x = z i y`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `erh_view_with_final (Q:(K)erh_digit_prime_data) V (J:idx->bool) lows n z =
    erh_view_with_lows Q
      (rh_view_sup V
        (rh_view_join (rh_view_carrier V) {j | j < n}
           (\j. rh_view_copy (rh_view_carrier V) rh_final_site
                  ((z:num->idx->K) j))))
      J lows`
  SUBST1_TAC THENL
   [SIMP_TAC[erh_view_with_final; GSYM ERH_VIEW_WITH_LOWS_SUP; ASSUME `FINITE (J:idx->bool)`] THEN
    AP_TERM_TAC THEN
    SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_COPY; RH_VIEW_REL_JOIN; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[];
    ALL_TAC]) THEN
  (ABBREV_TAC
   `U = rh_view_join (rh_view_carrier (V:(real^2)view)) {j | j < n}
          (\j. rh_view_copy (rh_view_carrier V) rh_final_site
                 ((z:num->idx->K) j))` THEN
  SUBGOAL_THEN `rh_view_carrier (rh_view_sup V U) = rh_view_carrier (V:(real^2)view)`
  ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN
    SIMP_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_JOIN; FINITE_NUMSEG_LT;
             RH_VIEW_REL_COPY; EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `rh_activation_sensors_bar (ring_of_integers (k:K ring)) (a:A ring) S
    (rh_view_sup V U) (erh_cold_price_global a H (i:K->A))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ERH_ACTIVATION_EXTRACTION_FINAL_LOWS_LE];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL
   [`rh_view_carrier (V:(real^2)view)`; `{j:num | j < n}`;
    `\W. rh_activation_sensors_bar (ring_of_integers (k:K ring)) (a:A ring) S W
           (erh_cold_price_global a H (i:K->A))`;
    `V:(real^2)view`;
    `\j. rh_view_copy (rh_view_carrier (V:(real^2)view)) rh_final_site
           ((z:num->idx->K) j)`;
    `\j:num. eps:real`] RH_VIEW_PRICE_JOIN_LE_ADD) THEN
  SIMP_TAC[FINITE_NUMSEG_LT; SUM_CONST; CARD_NUMSEG_LT; RH_VIEW_REL_COPY; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`W:(real^2)view`; `j:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:K ring)`; `a:A ring`;
                 `erh_cold_price_global (a:A ring) H (i:K->A)`;
                 `p:num`; `rho:K->int`; `Jp:plane_price_int`;
                 `S:(idx,K)rh_activation_sensors`; `b:(K)rh_activation_extraction_box`;
                 `(z:num->idx->K) j`; `C:real`; `W:(real^2)view`; `eps / Cst`]
     ERH_ACTIVATION_EXTRACTION_FINAL_COPY_LE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ]]));;
