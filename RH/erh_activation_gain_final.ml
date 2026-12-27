(* ========================================================================= *)
(* The thermal comparison and the conclusion of activation, for a general    *)
(* number field K (the general version of RH/rh_activation_gain_final.ml,    *)
(* which is the case K = Q). Given the local cover condition, the sensors    *)
(* are priced at a thermal sample and at the cold price in the same field;   *)
(* the cheap auxiliary programs realizing all required virtual tags are      *)
(* concatenated, the local envelope law applied, and the program path        *)
(* followed back. The program cost being arbitrarily small, this gives the   *)
(* asymptotic inequality uniformly in the sample                             *)
(* (ERH_ACTIVATION_GAIN_THERMAL); with RH/erh_activation_gain_global.ml it   *)
(* gives the activation bound (ERH_ACTIVATION_GAIN_LAW).                     *)
(*                                                                           *)
(*   ERH_ACTIVATION_GAIN_THERMAL      the thermal comparison                 *)
(*                                                                           *)
(* The theorem is the thermal comparison itself (no constant names it; the   *)
(* notes on its encoding are in RH/erh_activation_gain_thermal.ml).          *)
(*                                                                           *)
(* Encoding (RH/erh_activation_gain_thermal.ml;                              *)
(* RH/rh_pressure_exchange_law.ml). The sensor laws and the local envelope   *)
(* law are not hypotheses. The sensor laws are the theorem                   *)
(* ERH_ACTIVATION_SENSORS_LAW (RH/erh_activation_sensor_product_formula.ml,  *)
(* which this file also needs), cited at the coefficient type K of O_K and   *)
(* the field type A of the cold prices; the local envelope law is the        *)
(* theorem RH_LOCAL_DATA_ENVELOPE (RH/rh_pressure_exchange_envelope.ml,      *)
(* loaded by RH/rh_pressure_theorem.ml, which this file also needs), cited   *)
(* by ERH_ACTIVATION_GAIN_FINAL_COMPARISON at the type (:K) of the local     *)
(* integers (the subring tr_arith_fin_place_whole k P of k:K ring) and the   *)
(* field (:A). The local data of the place P are local data over             *)
(* tr_arith_fin_place_whole k P. Internal lemmas:                            *)
(* ERH_ACTIVATION_GAIN_FINAL_BALANCE (for any coefficient ring; applied at   *)
(* the local integers, whose prices agree with the prices over O_K for the   *)
(* same pricing: ERH_ACTIVATION_GAIN_FINAL_PRICE_WHOLE; the map              *)
(* tr_arith_fin_place_to_whole into the local integers is the identity),     *)
(* _DATUM and _COMPARISON, with the helpers _OVER_WHOLE, _COMP_TO_WHOLE,     *)
(* _BOSE, _NORM_PRESS_RENAME, _WHOLE_HOM and _GLOBAL_WHOLE;                  *)
(* RH_ACTIVATION_GAIN_FINAL_WEIGHT_ONE, _EREAL_SUB of                        *)
(* RH/rh_activation_gain_final.ml and                                        *)
(* RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER, which do not depend on K, are  *)
(* reused.                                                                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_activation_gain_thermal.ml";;
needs "RH/rh_pressure_exchange_law.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_activation_gain_path_pressure.ml";;
needs "RH/rh_activation_gain_v_tag_lift.ml";;
needs "RH/rh_activation_mask_price_basic.ml";;
needs "RH/rh_activation_mask_price_change.ml";;
needs "RH/rh_pressure_mask_reindex.ml";;
needs "RH/rh_activation_gain_final.ml";;
needs "RH/rh_activation_sensor_product_formula.ml";;
needs "RH/rh_pressure_theorem.ml";;
needs "RH/erh_activation_sensor_product_formula.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the local integers, systems of sensors over a ring, and  *)
(* the balance (with a general coefficient ring).                            *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_GAIN_FINAL_OVER_WHOLE = prove
 (`!(k:K ring) P Ls (S:(idx,K)rh_activation_sensors).
        number_field k /\ P IN tr_arith_fin_place k /\
        rh_activation_sensors_over (ring_of_integers k) Ls S
        ==> rh_activation_sensors_over (tr_arith_fin_place_whole k P) Ls S`,
  ASM_SIMP_TAC[rh_activation_sensors_over; TR_ARITH_FIN_PLACE_INTEGERS_IN_WHOLE]);;

let ERH_ACTIVATION_GAIN_FINAL_COMP_TO_WHOLE = prove
 (`!(k:K ring) P
    (pr:(A->real)#(plane_price#(K->A))).
        rh_pricing_comp pr (tr_arith_fin_place_to_whole k P) = pr`,
  ASM_SIMP_TAC[rh_pricing_comp; tr_arith_fin_place_to_whole; ETA_AX; rh_pricing_v;
    rh_pricing_price; rh_pricing_map]);;

let ERH_ACTIVATION_GAIN_FINAL_PRICE_WHOLE = prove
 (`!(k:K ring) P (a:A ring)
    (pr:(A->real)#(plane_price#(K->A)))
    (S:(idx,K)rh_activation_sensors) (V:(real^2)view) t.
        number_field k /\ P IN tr_arith_fin_place k /\
        rh_pricing (tr_arith_fin_place_whole k P) a pr /\
        FINITE (rh_view_carrier V) /\
        rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V) S
        ==> rh_activation_sensors_price (tr_arith_fin_place_whole k P) a S V pr
              t =
            rh_activation_sensors_price (ring_of_integers k) a S V pr t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_activation_sensors_price] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:K ring)`; `tr_arith_fin_place_whole (k:K ring) P`;
    `a:A ring`; `pr:(A->real)#(plane_price#(K->A))`; `t:real`; `V:(real^2)view`;
    `rh_activation_sensors_i (S:(idx,K)rh_activation_sensors)`;
    `rh_activation_sensors_masks (S:(idx,K)rh_activation_sensors)`;
    `rh_activation_sensors_z (S:(idx,K)rh_activation_sensors)`;
    `tr_arith_fin_place_to_whole (k:K ring) P`] RH_PRICING_MASK_PRICE_MAP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_TO_WHOLE; RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER];
    ALL_TAC] THEN
  REWRITE_TAC[ERH_ACTIVATION_GAIN_FINAL_COMP_TO_WHOLE; tr_arith_fin_place_to_whole; ETA_AX]);;

let ERH_ACTIVATION_GAIN_FINAL_BOSE = prove
 (`!(r:R ring) (S:(idx,R)rh_activation_sensors) (V:(real^2)view).
        rh_activation_sensors_over r (rh_view_carrier V) S
        ==> rh_bose r (rh_activation_sensors_bose r S V) /\
            FINITE (rh_bose_x (rh_activation_sensors_bose r S V)) /\
            rh_bose_l (rh_activation_sensors_bose r S V) = rh_view_carrier V`,
  ASM_SMT_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER; rh_activation_sensors_bose;
    RH_ACTIVATION_MASK_PRICE_CHANGE_BOSE]);;

let ERH_ACTIVATION_GAIN_FINAL_NORM_PRESS_RENAME = prove
 (`!(r:R ring) (a:A ring) (TT:(R)rh_bose)
    (pr:(A->real)#(plane_price#(R->A)))
    t As M Ls (f:idx->idx) (sig:idx->idx->R) w.
     (!j l. j IN As /\ l IN Ls ==> sig j l IN ring_carrier r)
     ==> rh_bose_norm_press r a TT pr t As M
           (\j. rh_signal_rename r Ls f
                  (rh_signal_c r Ls (sig j):idx->(idx->num)->R)) w =
         rh_bose_norm_press r a TT pr t As M
           (\j. rh_signal_c r Ls (sig j)) w`,
  ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_BASIC_NORM_PRESS_CONG; RH_SIGNAL_RENAME_C]);;

let ERH_ACTIVATION_GAIN_FINAL_BALANCE = prove
 (`!(r:R ring) (a:A ring)
    (pr:(A->real)#(plane_price#(R->A)))
    (t:real) (S:(idx,R)rh_activation_sensors)
    (T':(idx,R)rh_activation_sensors) (V:(real^2)view).
     rh_pricing r a pr /\ &0 < t /\
     FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
     rh_activation_sensors_over r (rh_view_carrier V) S /\
     rh_activation_sensors_over r (rh_view_carrier V) T'
     ==> rh_bose_norm_press r a
           (rh_activation_sensors_bose r S V) pr t
           (rh_activation_sensors_i T') (rh_activation_sensors_masks T')
           (\j. rh_signal_c r (rh_view_carrier V)
                  (rh_activation_sensors_z T' j))
           (ring_1 (rh_bose_weights a
                      (rh_activation_sensors_bose r S V))) =
         lib_ereal (rh_activation_sensors_price r a
                      (rh_activation_sensors_append S T') V pr t +
                    rh_activation_sensors_dummy S t)`,
  MATCH_ACCEPT_TAC RH_ACTIVATION_GAIN_FINAL_BALANCE_OVER);;

let ERH_ACTIVATION_GAIN_FINAL_WHOLE_HOM = prove
 (`!(k:K ring) (a:A ring) (i:K->A) P.
        ring_homomorphism (k,a) i
        ==> ring_homomorphism (tr_arith_fin_place_whole k P,a) i`,
  ASM_SMT_TAC[tr_arith_fin_place_whole; RING_HOMOMORPHISM_FROM_SUBRING_GENERATED]);;

let ERH_ACTIVATION_GAIN_FINAL_GLOBAL_WHOLE = prove
 (`!(k:K ring) (a:A ring) (H:plane_price)
    (i:K->A) P.
        rh_cold_price a H /\ ring_homomorphism (k,a) i
        ==> rh_pricing (tr_arith_fin_place_whole k P) a
              (erh_cold_price_global a H i)`,
  ASM_SMT_TAC[erh_cold_price_global; RH_PRICING_COMP; RH_COLD_PRICE_PRICING;
    ERH_ACTIVATION_GAIN_FINAL_WHOLE_HOM]);;

let ERH_ACTIVATION_GAIN_FINAL_DATUM = prove
 (`!(a:A ring) (H:plane_price) (k:K ring) (i:K->A)
    (P:K->bool) (c:real).
     number_field k /\ algebraically_closed_field a /\
     ring_homomorphism (k,a) i /\ rh_cold_price a H /\
     P IN tr_arith_fin_place k /\ &0 < c
     ==> ?D. rh_local_data_valid (tr_arith_fin_place_whole k P) a
               (tr_arith_fin_place_res_prime k P) D /\
             rh_local_data_beta (tr_arith_fin_place_res_prime k P) D =
             c * rh_primes_d_log (tr_arith_fin_place_res_prime k P) /\
             !t av price.
               &0 < t /\ rh_cold_price_sample a H k i (c / t) P av price /\
               &0 <= c / t
               ==> rh_local_data_admissible (tr_arith_fin_place_whole k P) a
                     (tr_arith_fin_place_res_prime k P) D t
                     (rh_cold_price_sample_at_whole i av price)
                     (erh_cold_price_global a H i)`,
  (REPEAT STRIP_TAC THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) P` THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_RES_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `field (a:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `ring_neg a (ring_of_num (a:A ring) p)`; `p - 1`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_OF_NUM] THEN ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `pi0:A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`a:A ring`;
                 `ring_pow a (ring_inv a (ring_of_num (a:A ring) p)) (p - 1)`;
                 `p EXP 2`] ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_INV; RING_OF_NUM; EXP_EQ_0] THEN ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `s0:A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `RhLocalData c (i:K->A) pi0 s0:(K,A)rh_local_data` THEN
  SUBGOAL_THEN `rh_local_data_valid (tr_arith_fin_place_whole (k:K ring) P)
                  (a:A ring) p (RhLocalData c (i:K->A) pi0 s0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_local_data_valid; rh_local_data_c; rh_local_data_phi; rh_local_data_pi;
     rh_local_data_s; ERH_ACTIVATION_GAIN_FINAL_WHOLE_HOM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_local_data_beta; rh_local_data_c; rh_primes_d_log]) THEN
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_local_data_admissible; rh_local_data_phi; rh_local_data_c;
                  RH_COLD_PRICE_SAMPLE_AT_WHOLE_APPLY;
                  ERH_COLD_PRICE_GLOBAL_APPLY] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_COLD_PRICE_SAMPLE_AT_WHOLE];
    MATCH_MP_TAC ERH_ACTIVATION_GAIN_FINAL_GLOBAL_WHOLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC;
    ASM_SMT_TAC[rh_cold_price_sample]] THEN
  UNDISCH_TAC `rh_cold_price_sample a H (k:K ring) (i:K->A) (c / t) P av price` THEN
  REWRITE_TAC[rh_cold_price_sample] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num (a:A ring) p = (i:K->A) (ring_of_num k p)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_OF_NUM] THEN
  EXPAND_TAC "p" THEN ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_ABV_RES_PRIME] THEN
  SUBGOAL_THEN `&0 < &p` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_RPOW; REAL_LT_INV_EQ; LOG_INV] THEN
  UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD));;

let ERH_ACTIVATION_GAIN_FINAL_COMPARISON = prove
 (`!(a:A ring) (k:K ring) (P:K->bool) (W:K ring) (p:num)
    (S:(idx,K)rh_activation_sensors) (T':(idx,K)rh_activation_sensors)
    (minus:idx->rh_activation_tent) (V:(real^2)view) (c:real)
    (D:(K,A)rh_local_data).
     field a /\ ring_char a = 0 /\
     tr_arith_fin_place_whole k P = W /\ tr_arith_fin_place_res_prime k P = p /\
     FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
     rh_activation_sensors_over W (rh_view_carrier V) S /\
     rh_activation_sensors_over W (rh_view_carrier V) T' /\
     (!j. j IN rh_activation_sensors_i T' ==> rh_activation_tent (minus j)) /\
     prime p /\ rh_local_data_valid W a p D /\
     rh_local_data_beta p D = c * rh_primes_d_log p /\
     (!j. j IN rh_activation_sensors_i T'
          ==> erh_activation_gain_covered k S V P c
                (rh_activation_sensors_z T' j)
                (rh_activation_sensors_tent T' j) (minus j))
     ==> rh_local_data_rel W a p D
           (\pr t. rh_bose_norm_press W a
                     (rh_activation_sensors_bose W S V) pr t
                     (rh_activation_sensors_i T')
                     (rh_activation_sensors_masks T')
                     (\j. rh_signal_c W (rh_view_carrier V)
                            (rh_activation_sensors_z T' j))
                     (ring_1 (rh_bose_weights a
                        (rh_activation_sensors_bose W S V))))
           (\pr t. rh_bose_norm_press W a
                     (rh_activation_sensors_bose W S V) pr t
                     (rh_activation_sensors_i T')
                     (\j. rh_activation_tent_mask (minus j))
                     (\j. rh_signal_c W (rh_view_carrier V)
                            (rh_activation_sensors_z T' j))
                     (ring_1 (rh_bose_weights a
                        (rh_activation_sensors_bose W S V))))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`W:K ring`; `S:(idx,K)rh_activation_sensors`; `V:(real^2)view`]
    ERH_ACTIVATION_GAIN_FINAL_BOSE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`W:K ring`; `rh_view_carrier (V:(real^2)view)`;
                 `T':(idx,K)rh_activation_sensors`]
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `TT = rh_activation_sensors_bose (W:K ring)
                     (S:(idx,K)rh_activation_sensors) V` THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE (BINDER_CONV o RAND_CONV)
    [erh_activation_gain_covered]) THEN
  ASM_REWRITE_TAC[RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `As:idx->num->bool` (X_CHOOSE_THEN `nn:idx->num->num`
    (X_CHOOSE_THEN `req:idx->num->pl->bool` (X_CHOOSE_THEN `dl:idx->real`
     (X_CHOOSE_THEN `sel:idx->real^2->num` (LABEL_TAC "cov")))))) THEN
  REWRITE_TAC[rh_local_data_rel] THEN X_GEN_TAC `e:real` THEN DISCH_TAC) THEN
  (MP_TAC(ISPECL
   [`W:K ring`; `TT:(K)rh_bose`; `p:num`;
    `{(j,b) | j IN rh_activation_sensors_i (T':(idx,K)rh_activation_sensors) /\
              b IN (As:idx->num->bool) j}`;
    `\jb:idx#num. (nn:idx->num->num) (FST jb) (SND jb)`;
    `\jb:idx#num. rh_activation_sensors_z (T':(idx,K)rh_activation_sensors) (FST jb)`;
    `\jb:idx#num. (req:idx->num->pl->bool) (FST jb) (SND jb)`; `e / &2`]
    RH_BOSE_VTAG_REALIZE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_PRODUCT_DEPENDENT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `UU:(K)rh_bose` (X_CHOOSE_THEN `ee:idx->idx`
    STRIP_ASSUME_TAC))) THEN
  (FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[FORALL_IN_GSPEC; RIGHT_IMP_EXISTS_THM;
    SKOLEM_THM] o check (can (find_term ((=)
      `rh_bose_tag:(K)ring->(K)rh_bose->num->num->(idx->(idx->num)->K)->pl->bool`))
      o concl)) THEN
  DISCH_THEN(X_CHOOSE_THEN `gg:idx->num->pl` (LABEL_TAC "tags")) THEN
  SUBGOAL_THEN `rh_bose (W:K ring) (UU:(K)rh_bose) /\
                FINITE (rh_bose_x UU) /\
                rh_bose_l UU = rh_view_carrier (V:(real^2)view)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_PATH_BOSE; RH_BOSE_PATH_FINITE; RH_BOSE_PATH_L];
    ALL_TAC]) THEN
  (MP_TAC(SPECL
   [`W:K ring`; `a:A ring`; `p:num`; `D:(K,A)rh_local_data`;
    `UU:(K)rh_bose`; `rh_activation_sensors_i (T':(idx,K)rh_activation_sensors)`;
    `rh_activation_sensors_masks (T':(idx,K)rh_activation_sensors)`;
    `\j. rh_activation_tent_mask ((minus:idx->rh_activation_tent) j)`;
    `\j. (rh_signal_c (W:K ring) (rh_bose_l (UU:(K)rh_bose))
            (rh_activation_sensors_z (T':(idx,K)rh_activation_sensors) j)
          :idx->(idx->num)->K)`]
    (INST_TYPE [`:K`,`:A`; `:A`,`:B`] RH_LOCAL_DATA_ENVELOPE)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_ACTIVATION_TENT_MASK_VALID];
      ASM_SMT_TAC[rh_bose_signals; RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN];
      ASM_SMT_TAC[RH_BOSE_TAPS_CENTER];
      ASM_SIMP_TAC[];
      ALL_TAC];
    ALL_TAC]) THENL
  [(X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[rh_local_data_tag_cover] THEN
  USE_THEN "cov" (MP_TAC o C MATCH_MP (ASSUME
    `(j:idx) IN rh_activation_sensors_i (T':(idx,K)rh_activation_sensors)`)) THEN
  STRIP_TAC THEN
  EXISTS_TAC `(As:idx->num->bool) j` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`(nn:idx->num->num) j`; `(gg:idx->num->pl) j`; `\b:num. (dl:idx->real) j`] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_activation_sensors_masks; RH_ACTIVATION_TENT_MASK_PROFILE] THEN
  X_GEN_TAC `Q:real^2` THEN DISCH_TAC THEN
  EXISTS_TAC `(sel:idx->real^2->num) j Q` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Q:real^2`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN ASM_SMT_TAC[]);
   (REWRITE_TAC[rh_local_data_rel] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t0:real` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `t:real` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_FORALL THEN
  X_GEN_TAC `P0:(A->real)#(plane_price#(K->A))` THEN
  MATCH_MP_TAC MONO_FORALL THEN
  X_GEN_TAC `H0:(A->real)#(plane_price#(K->A))` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_local_data_admissible]) THEN
  MP_TAC(ISPECL
   [`W:K ring`; `a:A ring`; `TT:(K)rh_bose`; `UU:(K)rh_bose`;
    `ee:idx->idx`; `e / &2`; `t:real`; `P0:(A->real)#(plane_price#(K->A))`;
    `H0:(A->real)#(plane_price#(K->A))`;
    `rh_activation_sensors_i (T':(idx,K)rh_activation_sensors)`;
    `rh_activation_sensors_masks (T':(idx,K)rh_activation_sensors)`;
    `\j. rh_activation_tent_mask ((minus:idx->rh_activation_tent) j)`;
    `\j. (rh_signal_c (W:K ring) (rh_view_carrier (V:(real^2)view))
            (rh_activation_sensors_z (T':(idx,K)rh_activation_sensors) j)
          :idx->(idx->num)->K)`;
    `lib_ereal (e / &2)`] RH_BOSE_PATH_COMPARE) THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 lib_ereal_add))] THEN
  SUBGOAL_THEN `e / &2 + e / &2 = e` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_TENT_MASK_VALID];
    ASM_SMT_TAC[rh_bose_signals; RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN];
    ALL_TAC]) THEN
  (ASM_SIMP_TAC[ERH_ACTIVATION_GAIN_FINAL_NORM_PRESS_RENAME])]);;

(* ------------------------------------------------------------------------- *)
(* Thermal comparison via virtual covers and the local envelope law.         *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_GAIN_THERMAL = prove
 (`!(a:A ring) (H:plane_price) (k:K ring) (i:K->A)
     (V:(real^2)view) (S:(idx,K)rh_activation_sensors)
     (T':(idx,K)rh_activation_sensors) (minus:idx->rh_activation_tent)
     (P:K->bool) (c:real).
        number_field k /\
        algebraically_closed_field a /\ ring_homomorphism (k,a) i /\
        rh_cold_price a H /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V)
          S /\
        rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V)
          T' /\
        (!j. j IN rh_activation_sensors_i T'
             ==> rh_activation_tent (minus j)) /\
        P IN tr_arith_fin_place k /\ &0 < c /\
        (!j. j IN rh_activation_sensors_i T'
             ==> erh_activation_gain_covered k S V P c
                   (rh_activation_sensors_z T' j)
                   (rh_activation_sensors_tent T' j) (minus j))
        ==> !e. &0 < e
                ==> eventually
                      (\t. !av price.
                             rh_cold_price_sample a H k i (c / t) P av price /\
                             &0 <= c / t
                             ==> rh_activation_sensors_price
                                   (ring_of_integers k) a
                                   (rh_activation_sensors_append S T') V
                                   (erh_cold_price_sample_pricing k P i av
                                      price)
                                   t <=
                                 rh_activation_sensors_bar
                                   (ring_of_integers k) a
                                   (rh_activation_sensors_append S
                                      (rh_activation_sensors_mk
                                         (rh_activation_sensors_i T') minus
                                         (rh_activation_sensors_z T')))
                                   V (erh_cold_price_global a H i) + e)
                      rh_activation_bar_filter`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `prime (tr_arith_fin_place_res_prime (k:K ring) P)` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_ARITH_FIN_PLACE_RES_PRIME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (a:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (a:A ring) = 0` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; NUMBER_FIELD_IMP_FIELD; RING_HOMOMORPHISM_1;
     RING_1; FIELD_NONTRIVIAL; RING_CHAR_MONOMORPHIC_IMAGE; number_field];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ERH_ACTIVATION_GAIN_FINAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:(K,A)rh_local_data` STRIP_ASSUME_TAC)) THEN
  (ABBREV_TAC `T2 = rh_activation_sensors_mk (rh_activation_sensors_i T') minus
                     (rh_activation_sensors_z (T':(idx,K)rh_activation_sensors))` THEN
  SUBGOAL_THEN `rh_activation_sensors_i (T2:(idx,K)rh_activation_sensors) =
                  rh_activation_sensors_i T' /\
                rh_activation_sensors_tent T2 = minus /\
                rh_activation_sensors_z T2 = rh_activation_sensors_z T'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_sensors_i; rh_activation_sensors_tent; rh_activation_sensors_z];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_activation_sensors_over (ring_of_integers (k:K ring))
                  (rh_view_carrier (V:(real^2)view))
                  (T2:(idx,K)rh_activation_sensors)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_sensors_over; rh_activation_sensors];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `k:K ring`; `P:K->bool`;
                 `tr_arith_fin_place_whole (k:K ring) P`;
                 `tr_arith_fin_place_res_prime (k:K ring) P`;
                 `S:(idx,K)rh_activation_sensors`;
                 `T':(idx,K)rh_activation_sensors`; `minus:idx->rh_activation_tent`;
                 `V:(real^2)view`; `c:real`; `D:(K,A)rh_local_data`]
    ERH_ACTIVATION_GAIN_FINAL_COMPARISON) THEN
  ASM_SIMP_TAC[ERH_ACTIVATION_GAIN_FINAL_OVER_WHOLE; rh_local_data_rel] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:real` (LABEL_TAC "rel"))) THEN
  (MP_TAC RH_ACTIVATION_BAR_FILTER_POS THEN
  SUBGOAL_THEN `eventually (\t. t0 <= t) rh_activation_bar_filter` MP_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_BAR_FILTER_LE; lib_tendsto; EVENTUALLY_AT_POSINFINITY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
      (\t. rh_activation_sensors_price (ring_of_integers (k:K ring)) a
             (rh_activation_sensors_append S (T2:(idx,K)rh_activation_sensors)) V
             (erh_cold_price_global a H (i:K->A)) t <
           rh_activation_sensors_bar (ring_of_integers k) a
             (rh_activation_sensors_append S T2) V
             (erh_cold_price_global a H i) + e / &2)
      rh_activation_bar_filter`
  MP_TAC THENL
   [MP_TAC(SPECL
     [`ring_of_integers (k:K ring)`; `a:A ring`;
      `rh_activation_sensors_append S (T2:(idx,K)rh_activation_sensors)`;
      `V:(real^2)view`; `erh_cold_price_global a H (i:K->A)`]
      (CONJUNCT1(INST_TYPE [`:K`,`:R`] ERH_ACTIVATION_SENSORS_LAW))) THEN
    ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_DEFS_OVER_APPEND; GSYM tendsto_real_def; tendsto_real;
      ERH_COLD_PRICE_GLOBAL] THEN
    DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN
    ASM_SMT_TAC[EVENTUALLY_MONO];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (USE_THEN "rel" (MP_TAC o C MP (ASSUME `t0 <= t`) o SPEC `t:real`) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`rh_cold_price_sample_at_whole (i:K->A) av price`;
    `erh_cold_price_global a H (i:K->A)`]) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ERH_ACTIVATION_GAIN_FINAL_BALANCE o
    lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ERH_ACTIVATION_GAIN_FINAL_OVER_WHOLE; RH_COLD_PRICE_SAMPLE_AT_WHOLE];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`tr_arith_fin_place_whole (k:K ring) P`; `a:A ring`;
                 `erh_cold_price_global a H (i:K->A)`;
                 `t:real`; `S:(idx,K)rh_activation_sensors`;
                 `T2:(idx,K)rh_activation_sensors`; `V:(real^2)view`]
    ERH_ACTIVATION_GAIN_FINAL_BALANCE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ERH_ACTIVATION_GAIN_FINAL_OVER_WHOLE; ERH_ACTIVATION_GAIN_FINAL_GLOBAL_WHOLE];
      ALL_TAC] THEN
  SUBGOAL_THEN `rh_activation_sensors_masks (T2:(idx,K)rh_activation_sensors) =
                (\j. rh_activation_tent_mask (minus j))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; rh_activation_sensors_masks];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 lib_ereal_add)); LIB_EREAL_LE;
    ERH_ACTIVATION_GAIN_FINAL_PRICE_WHOLE; RH_ACTIVATION_SENSOR_DEFS_OVER_APPEND;
    RH_COLD_PRICE_SAMPLE_AT_WHOLE; erh_cold_price_sample_pricing;
    ERH_ACTIVATION_GAIN_FINAL_COMP_TO_WHOLE; ERH_ACTIVATION_GAIN_FINAL_GLOBAL_WHOLE] THEN
  ASM_REAL_ARITH_TAC));;
