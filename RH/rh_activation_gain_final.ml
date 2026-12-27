(* ========================================================================= *)
(* The thermal comparison and the conclusion of activation (K = Q). Given    *)
(* the local cover condition, the sensors are priced at a thermal sample and *)
(* at the cold price in the same field; the cheap auxiliary programs         *)
(* realizing all required virtual tags are concatenated, the local envelope  *)
(* law applied, and the program path followed back. The program cost being   *)
(* arbitrarily small, this gives the asymptotic inequality uniformly in the  *)
(* sample (RH_ACTIVATION_GAIN_THERMAL); RH/rh_activation_gain_global.ml      *)
(* derives the activation bound (RH_ACTIVATION_GAIN_LAW) from it.            *)
(*                                                                           *)
(*   RH_ACTIVATION_GAIN_THERMAL      the thermal comparison                  *)
(*                                                                           *)
(* The theorem is the thermal comparison itself (no constant names it; the   *)
(* notes on its encoding are in RH/rh_activation_gain_thermal.ml).           *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_activation_gain_thermal.ml;                        *)
(* RH/rh_pressure_exchange_law.ml). The sensor laws and the local envelope   *)
(* law are not hypotheses. The sensor laws are the theorem                   *)
(* RH_ACTIVATION_SENSORS_LAW (RH/rh_activation_sensor_product_formula.ml,    *)
(* which this file also needs; RH_ACTIVATION_GAIN_THERMAL cites its barred   *)
(* limit at the integers, :int); the local envelope law is the theorem       *)
(* RH_LOCAL_DATA_ENVELOPE (RH/rh_pressure_exchange_envelope.ml, loaded by    *)
(* RH/rh_pressure_theorem.ml, which this file also needs), cited by          *)
(* RH_ACTIVATION_GAIN_FINAL_COMPARISON at the local integers (the integers,  *)
(* :int) and the field (:A). For K = Q the local data of the place above     *)
(* the prime p are local data over integer_ring, the local integers being    *)
(* the integers. Internal lemmas: RH_ACTIVATION_GAIN_FINAL_BALANCE (the      *)
(* instance at the integers of _BALANCE_OVER, which is stated for any        *)
(* coefficient ring), _DATUM, _COMPARISON; helpers: _BOSE (validity of the   *)
(* sensor Bose system), _WEIGHT_ONE (renamed unit weight) and _EREAL_SUB.    *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_gain_thermal.ml";;
needs "RH/rh_pressure_exchange_law.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_activation_gain_path_pressure.ml";;
needs "RH/rh_activation_gain_v_tag_lift.ml";;
needs "RH/rh_activation_mask_price_basic.ml";;
needs "RH/rh_activation_mask_price_change.ml";;
needs "RH/rh_pressure_mask_reindex.ml";;
needs "RH/rh_pressure_theorem.ml";;
needs "RH/rh_activation_sensor_product_formula.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_ACTIVATION_GAIN_FINAL_BOSE = prove
 (`!(S:rh_int_sensors) (V:(real^2)view).
        rh_activation_sensors S
        ==> rh_bose integer_ring (rh_activation_sensors_bose integer_ring S V) /\
            FINITE (rh_bose_x (rh_activation_sensors_bose integer_ring S V)) /\
            rh_bose_l (rh_activation_sensors_bose integer_ring S V) =
            rh_view_carrier V`,
  SIMP_TAC[RH_ACTIVATION_LOW_FINAL_BOSE; RH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS]);;

let RH_ACTIVATION_GAIN_FINAL_WEIGHT_ONE = prove
 (`!(k:B ring) (r:A ring) (TT:(A)rh_bose) As M z.
        FINITE (rh_bose_x TT)
        ==> rh_bose_weight_rename k (rh_bose_l TT) ixinl
              (ring_1 (rh_bose_weights k TT)) =
            ring_1 (rh_bose_weights k (rh_bose_masks r TT As M z))`,
  MATCH_ACCEPT_TAC RH_ACTIVATION_MASK_PRICE_BASIC_WEIGHT_ONE);;

let RH_ACTIVATION_GAIN_FINAL_EREAL_SUB = prove
 (`!X m d. lib_ereal m = lib_ereal_sub X (lib_ereal d)
           ==> X = lib_ereal (m + d)`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `X:lib_ereal` LIB_EREAL_CASES) THEN
  ASM_SMT_TAC[lib_ereal_sub; LIB_EREAL_ADD_BOT; LIB_EREAL_ADD_TOP;
    LIB_EREAL_SUB_COE]);;

(* The balance over any coefficient ring.                                    *)

let RH_ACTIVATION_GAIN_FINAL_BALANCE_OVER = prove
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
  INTRO_TAC "!r a pr t S T' V; pr t fin ne S T" THEN
  USE_THEN "S" (fun s -> USE_THEN "T" (fun t' -> MAP_EVERY
   (STRIP_ASSUME_TAC o MATCH_MP RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER)
   [s; t'; MATCH_MP RH_ACTIVATION_SENSOR_DEFS_OVER_APPEND (CONJ s t')])) THEN
  MATCH_MP_TAC RH_ACTIVATION_GAIN_FINAL_EREAL_SUB THEN
  ASM_SIMP_TAC[rh_activation_sensors_price; RH_PRICING_COE_MASK_PRICE] THEN
  TRANS_TAC EQ_TRANS
   `rh_bose_norm_press (r:R ring) (a:A ring) (rh_bose_empty V) pr t
      (ixsum (rh_activation_sensors_i S) (rh_activation_sensors_i T'))
      (ixcase (rh_activation_sensors_masks S) (rh_activation_sensors_masks T'))
      (ixcase (\i. rh_signal_c r (rh_view_carrier V)
                     (rh_activation_sensors_z (S:(idx,R)rh_activation_sensors) i))
              (\j. rh_signal_c r (rh_view_carrier V)
                     (rh_activation_sensors_z (T':(idx,R)rh_activation_sensors) j)))
      (ring_1 (rh_bose_weights a (rh_bose_empty V:(R)rh_bose)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RH_ACTIVATION_SENSOR_DEFS_APPEND_APPLY] THEN
    MATCH_MP_TAC RH_ACTIVATION_MASK_PRICE_BASIC_NORM_PRESS_CONG THEN
    SIMP_TAC[RH_ACTIVATION_SENSOR_DEFS_FORALL_IXSUM; TR_BASIC_IXCASE;
      RH_ACTIVATION_SENSORS_ELIM; rh_activation_sensors_masks;
      RH_ACTIVATION_SENSOR_DEFS_APPEND_APPLY];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_NORM_PRESS_SUM o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_1; RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY; FINITE_EMPTY;
      RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[rh_activation_sensors_bose; rh_view_mask_bose; FINITE_EMPTY;
    rh_activation_sensors_dummy; GSYM RH_ACTIVATION_GAIN_FINAL_WEIGHT_ONE;
    RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RH_ACTIVATION_MASK_PRICE_BASIC_NORM_PRESS_CONG THEN
  ASM_SIMP_TAC[RH_SIGNAL_RENAME_C]);;

let RH_ACTIVATION_GAIN_FINAL_BALANCE = prove
 (`!(a:A ring)
    (pr:(A->real)#(plane_price#(int->A)))
    (t:real) (S:rh_int_sensors)
    (T':rh_int_sensors) (V:(real^2)view).
     rh_pricing integer_ring a pr /\ &0 < t /\
     FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
     rh_activation_sensors S /\ rh_activation_sensors T'
     ==> rh_bose_norm_press integer_ring a
           (rh_activation_sensors_bose integer_ring S V) pr t
           (rh_activation_sensors_i T') (rh_activation_sensors_masks T')
           (\j. rh_signal_c integer_ring (rh_view_carrier V)
                  (rh_activation_sensors_z T' j))
           (ring_1 (rh_bose_weights a
                      (rh_activation_sensors_bose integer_ring S V))) =
         lib_ereal (rh_activation_sensors_price integer_ring a
                      (rh_activation_sensors_append S T') V pr t +
                    rh_activation_sensors_dummy S t)`,
  SIMP_TAC[RH_ACTIVATION_GAIN_FINAL_BALANCE_OVER;
           RH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS]);;


let RH_ACTIVATION_GAIN_FINAL_DATUM = prove
 (`!(a:A ring) (H:plane_price) (k:K ring) (i:K->A)
    (P:K->bool) (c:real).
     number_field k /\ algebraically_closed_field a /\
     ring_homomorphism (k,a) i /\ rh_cold_price a H /\
     P IN tr_arith_fin_place k /\ &0 < c
     ==> ?D. rh_local_data_valid integer_ring a
               (tr_arith_fin_place_res_prime k P) D /\
             rh_local_data_beta (tr_arith_fin_place_res_prime k P) D =
             c * rh_primes_d_log (tr_arith_fin_place_res_prime k P) /\
             !t av price.
               &0 < t /\ rh_cold_price_sample a H k i (c / t) P av price /\
               &0 <= c / t
               ==> rh_local_data_admissible integer_ring a
                     (tr_arith_fin_place_res_prime k P) D t
                     (rh_cold_price_sample_pricing k P i av price)
                     (rh_cold_price_global a H k i)`,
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
  EXISTS_TAC `RhLocalData c (\n:int. (i:K->A) (ring_of_int k n)) pi0 s0:(int,A)rh_local_data` THEN
  SUBGOAL_THEN `rh_local_data_valid integer_ring (a:A ring) p
                  (RhLocalData c (\n:int. (i:K->A) (ring_of_int k n)) pi0 s0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_local_data_valid; rh_local_data_c; rh_local_data_phi;
                    rh_local_data_pi; rh_local_data_s] THEN
    SUBGOAL_THEN `(\n:int. (i:K->A) (ring_of_int k n)) = i o ring_of_int k`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_local_data_beta; rh_local_data_c; rh_primes_d_log]) THEN
  (INTRO_TAC "!t av price" THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_local_data_admissible; rh_local_data_phi; rh_local_data_c;
                  RH_COLD_PRICE_SAMPLE_PRICING_APPLY; RH_COLD_PRICE_GLOBAL_APPLY] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_COLD_PRICE_SAMPLE_PRICING];
    MATCH_MP_TAC RH_COLD_PRICE_GLOBAL THEN ASM_REWRITE_TAC[];
    ALL_TAC;
    ASM_SMT_TAC[rh_cold_price_sample]] THEN
  UNDISCH_TAC `rh_cold_price_sample a H (k:K ring) (i:K->A) (c / t) P av price` THEN
  REWRITE_TAC[rh_cold_price_sample] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num (a:A ring) p = (i:K->A) (ring_of_num k p)` SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_OF_NUM] THEN
  EXPAND_TAC "p" THEN ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_ABV_RES_PRIME] THEN
  SUBGOAL_THEN `&0 < &p` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_RPOW; REAL_LT_INV_EQ; LOG_INV] THEN
  UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD));;


let RH_ACTIVATION_GAIN_FINAL_COMPARISON = prove
 (`!(a:A ring) (S:rh_int_sensors)
    (T':rh_int_sensors) (minus:idx->rh_activation_tent)
    (V:(real^2)view) (p:num) (c:real) (D:(int,A)rh_local_data).
     field a /\ ring_char a = 0 /\
     FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
     rh_activation_sensors S /\ rh_activation_sensors T' /\
     (!j. j IN rh_activation_sensors_i T' ==> rh_activation_tent (minus j)) /\
     prime p /\ rh_local_data_valid integer_ring a p D /\
     rh_local_data_beta p D = c * rh_primes_d_log p /\
     (!j. j IN rh_activation_sensors_i T'
          ==> rh_activation_gain_covered S V p c (rh_activation_sensors_z T' j)
                (rh_activation_sensors_tent T' j) (minus j))
     ==> rh_local_data_rel integer_ring a p D
           (\pr t. rh_bose_norm_press integer_ring a
                     (rh_activation_sensors_bose integer_ring S V) pr t
                     (rh_activation_sensors_i T')
                     (rh_activation_sensors_masks T')
                     (\j. rh_signal_c integer_ring (rh_view_carrier V)
                            (rh_activation_sensors_z T' j))
                     (ring_1 (rh_bose_weights a
                        (rh_activation_sensors_bose integer_ring S V))))
           (\pr t. rh_bose_norm_press integer_ring a
                     (rh_activation_sensors_bose integer_ring S V) pr t
                     (rh_activation_sensors_i T')
                     (\j. rh_activation_tent_mask (minus j))
                     (\j. rh_signal_c integer_ring (rh_view_carrier V)
                            (rh_activation_sensors_z T' j))
                     (ring_1 (rh_bose_weights a
                        (rh_activation_sensors_bose integer_ring S V))))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_GAIN_FINAL_BOSE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `TT = rh_activation_sensors_bose integer_ring
                     S V` THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[rh_activation_gain_covered;
    RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o check (can (find_term ((=)
      `rh_activation_gain_covered`)) o concl)) THEN
  DISCH_THEN(X_CHOOSE_THEN `As:idx->num->bool` (X_CHOOSE_THEN `nn:idx->num->num`
    (X_CHOOSE_THEN `req:idx->num->pl->bool` (X_CHOOSE_THEN `dl:idx->real`
     (X_CHOOSE_THEN `sel:idx->real^2->num` (LABEL_TAC "cov")))))) THEN
  REWRITE_TAC[rh_local_data_rel] THEN X_GEN_TAC `e:real` THEN DISCH_TAC) THEN
  (MP_TAC(ISPECL
   [`integer_ring`; `TT:(int)rh_bose`; `p:num`;
    `{(j,b) | j IN rh_activation_sensors_i (T':rh_int_sensors) /\
              b IN (As:idx->num->bool) j}`;
    `\jb:idx#num. (nn:idx->num->num) (FST jb) (SND jb)`;
    `\jb:idx#num. rh_activation_sensors_z (T':rh_int_sensors) (FST jb)`;
    `\jb:idx#num. (req:idx->num->pl->bool) (FST jb) (SND jb)`; `e / &2`]
    RH_BOSE_VTAG_REALIZE) THEN
  REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_PRODUCT_DEPENDENT; rh_activation_sensors];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `UU:(int)rh_bose` (X_CHOOSE_THEN `ee:idx->idx`
    STRIP_ASSUME_TAC))) THEN
  (FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[FORALL_IN_GSPEC; RIGHT_IMP_EXISTS_THM;
    SKOLEM_THM] o check (fun th -> can (find_term ((=) `rh_bose_tag:(int)ring->(int)rh_bose->num->num->(idx->(idx->num)->int)->pl->bool`)) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `gg:idx->num->pl` (LABEL_TAC "tags")) THEN
  SUBGOAL_THEN `rh_bose integer_ring (UU:(int)rh_bose) /\
                FINITE (rh_bose_x UU) /\ rh_bose_l UU = rh_view_carrier (V:(real^2)view)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_PATH_BOSE; RH_BOSE_PATH_FINITE; RH_BOSE_PATH_L];
    ALL_TAC]) THEN
  (MP_TAC(SPECL
   [`integer_ring`; `a:A ring`; `p:num`; `D:(int,A)rh_local_data`;
    `UU:(int)rh_bose`; `rh_activation_sensors_i (T':rh_int_sensors)`;
    `rh_activation_sensors_masks (T':rh_int_sensors)`;
    `\j. rh_activation_tent_mask ((minus:idx->rh_activation_tent) j)`;
    `\j. (rh_signal_c integer_ring (rh_bose_l (UU:(int)rh_bose))
            (rh_activation_sensors_z (T':rh_int_sensors) j)
          :idx->(idx->num)->int)`]
    (INST_TYPE [`:int`,`:A`; `:A`,`:B`] RH_LOCAL_DATA_ENVELOPE)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[rh_activation_sensors];
      ASM_SMT_TAC[rh_activation_sensors_masks; RH_ACTIVATION_TENT_MASK_VALID;
        rh_activation_sensors];
      ASM_SMT_TAC[rh_bose_signals; RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN; INTEGER_RING];
      ASM_SMT_TAC[RH_BOSE_TAPS_CENTER; INTEGER_RING];
      ASM_SIMP_TAC[RH_ACTIVATION_SENSORS_NEG];
      ALL_TAC];
    ALL_TAC]) THENL
  [(X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[rh_local_data_tag_cover] THEN
  USE_THEN "cov" (MP_TAC o C MATCH_MP (ASSUME
    `(j:idx) IN rh_activation_sensors_i (T':rh_int_sensors)`)) THEN
  STRIP_TAC THEN
  EXISTS_TAC `(As:idx->num->bool) j` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`(nn:idx->num->num) j`; `(gg:idx->num->pl) j`; `\b:num. (dl:idx->real) j`] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_activation_sensors_masks; RH_ACTIVATION_TENT_MASK_PROFILE;
    RH_ACTIVATION_LOW_EXPENSE_SENSORS_FACTS] THEN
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
  X_GEN_TAC `P0:(A->real)#(plane_price#(int->A))` THEN
  MATCH_MP_TAC MONO_FORALL THEN
  X_GEN_TAC `H0:(A->real)#(plane_price#(int->A))` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_local_data_admissible]) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `a:A ring`; `TT:(int)rh_bose`; `UU:(int)rh_bose`;
    `ee:idx->idx`; `e / &2`; `t:real`; `P0:(A->real)#(plane_price#(int->A))`;
    `H0:(A->real)#(plane_price#(int->A))`;
    `rh_activation_sensors_i (T':rh_int_sensors)`;
    `rh_activation_sensors_masks (T':rh_int_sensors)`;
    `\j. rh_activation_tent_mask ((minus:idx->rh_activation_tent) j)`;
    `\j. (rh_signal_c integer_ring (rh_view_carrier (V:(real^2)view))
            (rh_activation_sensors_z (T':rh_int_sensors) j)
          :idx->(idx->num)->int)`;
    `lib_ereal (e / &2)`] RH_BOSE_PATH_COMPARE) THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 lib_ereal_add))] THEN
  SUBGOAL_THEN `e / &2 + e / &2 = e` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[rh_activation_sensors];
    ASM_SMT_TAC[rh_activation_sensors_masks; RH_ACTIVATION_TENT_MASK_VALID; rh_activation_sensors];
    ASM_SMT_TAC[rh_bose_signals; RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN; INTEGER_RING];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(\i. rh_signal_rename integer_ring (rh_view_carrier (V:(real^2)view))
          (ee:idx->idx)
          (rh_signal_c integer_ring (rh_view_carrier V)
             (rh_activation_sensors_z (T':rh_int_sensors) i)
           :idx->(idx->num)->int)) =
    (\i. (rh_signal_c integer_ring (rh_view_carrier V)
           (rh_activation_sensors_z T' i):idx->(idx->num)->int))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_SIGNAL_RENAME_C; INTEGER_RING];
    ASM_REWRITE_TAC[]])]);;


let RH_ACTIVATION_GAIN_THERMAL = prove
 (`!(a:A ring) (H:plane_price) (k:K ring) (i:K->A)
     (V:(real^2)view) (S:rh_int_sensors)
     (T':rh_int_sensors) (minus:idx->rh_activation_tent)
     (P:K->bool) (c:real).
        number_field k /\ extension_degree (subfield_generated k {},k) I = 1 /\
        algebraically_closed_field a /\ ring_homomorphism (k,a) i /\
        rh_cold_price a H /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors S /\ rh_activation_sensors T' /\
        (!j. j IN rh_activation_sensors_i T'
             ==> rh_activation_tent (minus j)) /\
        P IN tr_arith_fin_place k /\ &0 < c /\
        (!j. j IN rh_activation_sensors_i T'
             ==> rh_activation_gain_covered S V
                   (tr_arith_fin_place_res_prime k P) c
                   (rh_activation_sensors_z T' j)
                   (rh_activation_sensors_tent T' j) (minus j))
        ==> !e. &0 < e
                ==> eventually
                      (\t. !av price.
                             rh_cold_price_sample a H k i (c / t) P av price /\
                             &0 <= c / t
                             ==> rh_activation_sensors_price integer_ring a
                                   (rh_activation_sensors_append S T') V
                                   (rh_cold_price_sample_pricing k P i av
                                      price)
                                   t <=
                                 rh_activation_sensors_bar integer_ring a
                                   (rh_activation_sensors_append S
                                      (rh_activation_sensors_mk
                                         (rh_activation_sensors_i T') minus
                                         (rh_activation_sensors_z T')))
                                   V (rh_cold_price_global a H k i) + e)
                      rh_activation_bar_filter`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) P` THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_RES_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (a:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (a:A ring) = 0` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; NUMBER_FIELD_IMP_FIELD; RING_HOMOMORPHISM_1;
     RING_1; FIELD_NONTRIVIAL; RING_CHAR_MONOMORPHIC_IMAGE; number_field];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_GAIN_FINAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:(int,A)rh_local_data` STRIP_ASSUME_TAC)) THEN
  (ABBREV_TAC `T2 = rh_activation_sensors_mk (rh_activation_sensors_i T') minus
                     (rh_activation_sensors_z (T':rh_int_sensors))` THEN
  SUBGOAL_THEN `rh_activation_sensors_i (T2:rh_int_sensors) =
                  rh_activation_sensors_i T' /\
                rh_activation_sensors_tent T2 = minus /\
                rh_activation_sensors_z T2 = rh_activation_sensors_z T'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_sensors_i; rh_activation_sensors_tent; rh_activation_sensors_z];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_activation_sensors (T2:rh_int_sensors)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_sensors];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_pricing integer_ring (a:A ring)
                  (rh_cold_price_global a H (k:K ring) (i:K->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_COLD_PRICE_GLOBAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_GAIN_FINAL_COMPARISON) THEN
  ASM_REWRITE_TAC[rh_local_data_rel] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:real` (LABEL_TAC "rel"))) THEN
  (MP_TAC RH_ACTIVATION_BAR_FILTER_POS THEN
  SUBGOAL_THEN `eventually (\t. t0 <= t) rh_activation_bar_filter` MP_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_BAR_FILTER_LE; lib_tendsto; EVENTUALLY_AT_POSINFINITY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
      (\t. rh_activation_sensors_price integer_ring a
             (rh_activation_sensors_append S (T2:rh_int_sensors)) V
             (rh_cold_price_global a H (k:K ring) (i:K->A)) t <
           rh_activation_sensors_bar integer_ring a
             (rh_activation_sensors_append S T2) V
             (rh_cold_price_global a H k i) + e / &2)
      rh_activation_bar_filter`
  MP_TAC THENL
   [MP_TAC(SPECL
     [`integer_ring`; `a:A ring`;
      `rh_activation_sensors_append S (T2:rh_int_sensors)`;
      `V:(real^2)view`; `rh_cold_price_global a H (k:K ring) (i:K->A)`]
      (CONJUNCT1(INST_TYPE [`:int`,`:R`] RH_ACTIVATION_SENSORS_LAW))) THEN
    ASM_REWRITE_TAC[rh_activation_sensors_over; INTEGER_RING; IN_UNIV] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RH_ACTIVATION_SENSORS_APPEND THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM tendsto_real_def; tendsto_real] THEN
    DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN
    ASM_SMT_TAC[EVENTUALLY_MONO];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  INTRO_TAC "!av price" THEN
  STRIP_TAC) THEN
  (USE_THEN "rel" (MP_TAC o C MP (ASSUME `t0 <= t`) o SPEC `t:real`) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`rh_cold_price_sample_pricing (k:K ring) P (i:K->A) av price`;
    `rh_cold_price_global a H (k:K ring) (i:K->A)`]) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_pricing integer_ring (a:A ring)
                  (rh_cold_price_sample_pricing (k:K ring) P (i:K->A) av price)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_COLD_PRICE_SAMPLE_PRICING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`;
                 `rh_cold_price_sample_pricing (k:K ring) P (i:K->A) av price`;
                 `t:real`; `S:rh_int_sensors`; `T':rh_int_sensors`; `V:(real^2)view`]
    RH_ACTIVATION_GAIN_FINAL_BALANCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `rh_cold_price_global a H (k:K ring) (i:K->A)`;
                 `t:real`; `S:rh_int_sensors`; `T2:rh_int_sensors`; `V:(real^2)view`]
    RH_ACTIVATION_GAIN_FINAL_BALANCE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `rh_activation_sensors_masks (T2:rh_int_sensors) =
                (\j. rh_activation_tent_mask (minus j))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; rh_activation_sensors_masks];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 lib_ereal_add)); LIB_EREAL_LE] THEN
  ASM_REAL_ARITH_TAC));;
