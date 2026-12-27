(* ========================================================================= *)
(* Product formula with sensor penalties (general number field K).           *)
(*                                                                           *)
(* General version of RH/rh_activation_arch_sensor.ml, whose sensors had     *)
(* integer signals (O_K = Z).                                                *)
(*                                                                           *)
(*   ERH_ACTIVATION_ARCH_PF_SENSOR      the product formula with sensor      *)
(*                                      penalties                            *)
(*                                                                           *)
(* Encoding (RH/erh_activation_arch_bose.ml,                                 *)
(* RH/rh_activation_sensor_defs.ml, RH/erh_activation_sample.ml).            *)
(*  - The number field K is k:B ring with number_field k, O_K is             *)
(*    ring_of_integers k. The sensors over O_K are                           *)
(*    S:(idx,B)rh_activation_sensors with rh_activation_sensors_over         *)
(*    (ring_of_integers k) (rh_view_carrier V) S (valid tents, finite index  *)
(*    set, signals in O_K on the labels); the labels are the carrier of      *)
(*    V:(real^2)view, with FINITE (rh_view_carrier V); h, R, dl:idx->real    *)
(*    are used on the index set rh_activation_sensors_i S. The value of a    *)
(*    signal at an infinite place is w (rh_activation_sensors_z S j l) for   *)
(*    w IN infinite_places k.                                                *)
(*  - The damped sensors and the Bose system of the sensors are              *)
(*    rh_activation_sensors_damp and rh_activation_sensors_bose              *)
(*    (ring_of_integers k) S V; the pressure with the weight 1 is            *)
(*    rh_bose_press a TT pr t (ring_1 (rh_bose_weights a TT)); the pricings  *)
(*    are erh_cold_price_global a H i and                                    *)
(*    erh_cold_price_sample_pricing k v i av price; a raw pressure equal to  *)
(*    the real r is ... = lib_ereal r.                                       *)
(*  - Places, samples and the families of samples: as in                     *)
(*    RH/erh_activation_arch_product_formula.ml. The damped sensors are      *)
(*    written out.                                                           *)
(* The lemmas ERH_ACTIVATION_ARCH_SENSOR_... are internal.                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_sensor_defs.ml";;
needs "RH/erh_activation_sample.ml";;
needs "RH/erh_activation_arch_bose.ml";;
needs "RH/rh_activation_arch_sensor.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_ACTIVATION_ARCH_SENSOR_DAMP_BOSE = prove
 (`!(r:A ring) (S:(idx,A)rh_activation_sensors) (V:(real^2)view) (h:idx->real) (R:idx->real)
    (dl:idx->real) u.
     rh_activation_sensors S /\
     (!j. j IN rh_activation_sensors_i S ==> &0 <= h j + R j) /\
     (!j. j IN rh_activation_sensors_i S ==> &0 < dl j) /\ &0 <= u
     ==> rh_activation_arch_damp (rh_activation_sensors_bose r S V)
           (ixcase (\x. &0) (\p. h (ixfst p) + R (ixfst p)))
           (ixcase (\x. &0)
              (\p. h (ixfst p) + R (ixfst p) +
                   ixcase (\f. exp(--(R (ixfst p)))) (\q. dl (ixfst p)) (ixsnd p)))
           u =
         rh_activation_sensors_bose r
           (rh_activation_sensors_damp S (\j. u * (h j + R j))
              (\j. u * exp(--(R j))) (\j. u * dl j)) V`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_activation_arch_damp; rh_bose_place; rh_activation_sensors_bose; rh_view_mask_bose;
    rh_bose_masks; rh_bose_add_taps; rh_bose_add_rows; rh_bose_empty; rh_bose_tap; rh_bose_i;
    rh_bose_x; rh_bose_l; rh_bose_label; rh_bose_row; rh_bose_loc; rh_activation_sensors_damp;
    rh_activation_sensors_masks; rh_activation_sensors_i; rh_activation_sensors_tent;
    rh_activation_sensors_z] THEN
  REWRITE_TAC[rh_activation_tent_mask; rh_activation_tent_damp; rh_mask_y; rh_mask_tap;
    rh_mask_i; rh_mask_j; rh_activation_tent_i; rh_activation_tent_j;
    rh_activation_tent_head; rh_activation_tent_row; rh_activation_tent_side;
    rh_mask_tap_sig; rh_mask_share; rh_mask_row; rh_mask_tap_loc; rh_mask_head;
    rh_mask_side] THEN
  REWRITE_TAC[injectivity "rh_bose"] THEN
  CONJ_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `w:idx` THEN DISCH_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[RH_ACTIVATION_ARCH_SENSOR_IN_ROWS]);
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[RH_ACTIVATION_ARCH_SENSOR_IN_TAPS])] THEN
  ASM_SMT_TAC[RESTRICTION; TR_BASIC_IXCASE; TR_BASIC_IXPAIR; RH_ACTIVATION_LINE_PAIR_SITE;
    RH_ACTIVATION_LINE_PAIR_B; rh_activation_line_pair; RH_ACTIVATION_LINE_LOWER;
    REAL_LE_MUL; REAL_EXP_POS_LE]);;

let ERH_ACTIVATION_ARCH_SENSOR_TAPS = prove
 (`!(r:A ring) (S:(idx,A)rh_activation_sensors) (V:(real^2)view) i f g l.
     i IN rh_activation_sensors_i S /\ l IN rh_view_carrier V /\
     (!l'. l' IN rh_view_carrier V
           ==> rh_activation_sensors_z S i l' IN ring_carrier r)
     ==> (f IN rh_activation_tent_i (rh_activation_sensors_tent S i)
          ==> rh_bose_tap (rh_activation_sensors_bose r S V)
                (ixinr (ixpair i (ixinl f))) l =
              poly_add r
                (poly_const r (rh_activation_sensors_z S i l))
                (poly_neg r
                   (poly_var r (ixinr (ixpair i ixunit))))) /\
         (g IN rh_activation_tent_j (rh_activation_sensors_tent S i)
          ==> rh_bose_tap (rh_activation_sensors_bose r S V)
                (ixinr (ixpair i (ixinr (ixpair ixunit g)))) l =
              poly_var r (ixinr (ixpair i ixunit)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[rh_activation_sensors_bose; rh_view_mask_bose; rh_bose_masks; rh_bose_add_taps;
    rh_bose_empty; rh_bose_tap; rh_bose_x; rh_bose_l; rh_bose_label;
    RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXPAIR_IN_IXSIGMA; TR_BASIC_IXCASE;
    TR_BASIC_IXPAIR; rh_activation_sensors_masks; rh_activation_tent_mask; rh_mask_tap; rh_mask_i;
    rh_mask_y; rh_mask_j; rh_mask_tap_sig; RH_MASK_SHARE_NONE; IN_SING; RH_SIGNAL_VAR_APPLY;
    RH_SIGNAL_RENAME_C; RING_SUM_SING] THEN
  ASM_SIMP_TAC[RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXPAIR_IN_IXSIGMA; IN_SING;
    ring_sub; RH_SIGNAL_RING; RESTRICTION; RH_SIGNAL_C_APPLY; RH_SIGNAL_VAR_APPLY]);;

let ERH_ACTIVATION_ARCH_SENSOR_BOSE = prove
 (`!(r:A ring) (S:(idx,A)rh_activation_sensors) (V:(real^2)view).
        rh_activation_sensors_over r (rh_view_carrier V) S
        ==> rh_bose r (rh_activation_sensors_bose r S V)`,
  ASM_SMT_TAC[rh_activation_sensors_bose; rh_view_mask_bose; RH_BOSE_MASKS;
    RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY; rh_activation_sensors_over; rh_activation_sensors;
    rh_activation_sensors_masks; RH_ACTIVATION_TENT_MASK_VALID;
    RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN]);;

let ERH_ACTIVATION_ARCH_SENSOR_BUDGET_OK = prove
 (`!(S:(idx,B)rh_activation_sensors) (V:(real^2)view) (h:idx->real)
    (R:idx->real) (dl:idx->real) (k:B ring).
     number_field k /\
     rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V) S /\
     (!j. j IN rh_activation_sensors_i S ==> &0 < dl j) /\
     (!j l w. j IN rh_activation_sensors_i S /\ l IN rh_view_carrier V /\
              w IN infinite_places k
              ==> w (rh_activation_sensors_z S j l) <= exp(h j))
     ==> !w j l.
           w IN infinite_places k /\
           j IN rh_bose_i
                  (rh_activation_sensors_bose (ring_of_integers k) S V) /\
           l IN rh_bose_l
                  (rh_activation_sensors_bose (ring_of_integers k) S V)
           ==> tr_mv_polynomial_l1 (ring_of_integers k) w
                 (\x. rh_activation_arch_radius
                        (ixcase (\x. &0) (\p. h (ixfst p) + R (ixfst p)) x))
                 (rh_bose_tap
                    (rh_activation_sensors_bose (ring_of_integers k) S V) j l) <
               exp (ixcase (\x. &0)
                      (\p. h (ixfst p) + R (ixfst p) +
                           ixcase (\f. exp(--(R (ixfst p)))) (\q. dl (ixfst p))
                             (ixsnd p)) j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RH_ACTIVATION_ARCH_SENSOR_BOSE_FIELDS] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_ACTIVATION_ARCH_NORM_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP RH_ACTIVATION_ARCH_ABSOLUTE_SEMINORM) THEN
  SUBGOAL_THEN
   `!j l. j IN rh_activation_sensors_i (S:(idx,B)rh_activation_sensors) /\
          l IN rh_view_carrier (V:(real^2)view)
          ==> rh_activation_sensors_z S j l IN ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_activation_sensors_over]; ALL_TAC] THEN
  ABBREV_TAC `v:B->real = w` THEN
  SUBGOAL_THEN `!x. &0 <= rh_activation_arch_radius
                    (ixcase (\x. &0) (\p. (h:idx->real) (ixfst p) + R (ixfst p)) x)`
  ASSUME_TAC THENL [REWRITE_TAC[RH_ACTIVATION_ARCH_RADIUS_NONNEG]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. (v:B->real) (ring_1 (ring_of_integers (k:B ring))) * exp x <= exp x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_MUL_LID; REAL_LE_RMUL; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RH_ACTIVATION_ARCH_SENSOR_IN_TAPS] o
    check (can (find_term ((=) `ixsigma`)) o concl)) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_SIMP_TAC[ERH_ACTIVATION_ARCH_SENSOR_TAPS; TR_BASIC_IXCASE; TR_BASIC_IXPAIR] THENL
   [TRANS_TAC REAL_LET_TRANS `exp ((h:idx->real) i) + exp (h i + R i)` THEN
      REWRITE_TAC[RH_ACTIVATION_ARCH_SENSOR_HEAD_BOUND] THEN
      SUBGOAL_THEN `poly_neg (ring_of_integers (k:B ring))
                      (poly_var (ring_of_integers k) (ixinr (ixpair i ixunit)))
                    IN ring_carrier (poly_ring (ring_of_integers k) (:idx))` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_NEG; POLY_RING_CLAUSES; POLY_VAR_UNIV];
        ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `tr_mv_polynomial_l1 (ring_of_integers (k:B ring)) v (\x.
        rh_activation_arch_radius (ixcase (\x. &0) (\p. (h:idx->real) (ixfst p) + R (ixfst p)) x))
        (poly_const (ring_of_integers k) (rh_activation_sensors_z (S:(idx,B)rh_activation_sensors) i
        l)) + tr_mv_polynomial_l1 (ring_of_integers k) v (\x. rh_activation_arch_radius (ixcase (\x.
        &0) (\p. h (ixfst p) + R (ixfst p)) x)) (poly_neg (ring_of_integers k) (poly_var
        (ring_of_integers k) (ixinr (ixpair i ixunit))))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[TR_MV_NORM_L1_ADD; POLY_CONST];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers (k:B ring)`; `v:B->real`;
        `\x. rh_activation_arch_radius
               (ixcase (\x. &0) (\p. (h:idx->real) (ixfst p) + R (ixfst p)) x)`;
        `(:idx)`; `poly_var (ring_of_integers (k:B ring)) (ixinr (ixpair i ixunit))`]
        TR_MV_NORM_L1_NEG) THEN
      ASM_SMT_TAC[POLY_VAR_UNIV; TR_MV_POLYNOMIAL_L1_C; TR_MV_POLYNOMIAL_L1_X; TR_BASIC_IXCASE;
        TR_BASIC_IXPAIR; rh_activation_arch_radius; tr_mv_polynomial_ring_seminorm];
    ASM_SMT_TAC[REAL_LET_TRANS; TR_MV_POLYNOMIAL_L1_X; TR_BASIC_IXCASE; TR_BASIC_IXPAIR;
      rh_activation_arch_radius; REAL_EXP_MONO_LT; tr_mv_polynomial_ring_seminorm]]);;

let ERH_ACTIVATION_ARCH_PF_SENSOR = prove
 (`!(S:(idx,B)rh_activation_sensors) (V:(real^2)view) (h:idx->real)
    (R:idx->real) (dl:idx->real) (a:A ring)
    (H:plane_price) (k:B ring) (i:B->A).
        number_field k /\
        rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V) S /\
        FINITE (rh_view_carrier V) /\
        (!j. j IN rh_activation_sensors_i S ==> &0 <= h j + R j) /\
        (!j. j IN rh_activation_sensors_i S ==> &0 < dl j) /\
        (!j l w. j IN rh_activation_sensors_i S /\ l IN rh_view_carrier V /\
                 w IN infinite_places k
                 ==> w (rh_activation_sensors_z S j l) <= exp(h j)) /\
        ring_homomorphism (k,a) i /\ rh_cold_price a H /\
        rh_cold_price_product_formula_at a H k i
        ==> ?C. !(s:(B->bool)->bool) M c t r
                 (q:(B->bool)->(A->real)->
                    plane_price->real).
                  FINITE s /\ s SUBSET tr_arith_fin_place k /\
                  M = sum s (\v. tr_arith_place_weight k (INR v)) /\
                  &0 < M /\ &0 < c /\ &0 < t /\
                  rh_bose_press a
                    (rh_activation_sensors_bose (ring_of_integers k)
                       (rh_activation_sensors_damp S
                          (\j. c / M * (h j + R j))
                          (\j. c / M * exp(--(R j)))
                          (\j. c / M * dl j)) V)
                    (erh_cold_price_global a H i) t
                    (ring_1 (rh_bose_weights a
                       (rh_activation_sensors_bose (ring_of_integers k)
                          (rh_activation_sensors_damp S
                             (\j. c / M * (h j + R j))
                             (\j. c / M * exp(--(R j)))
                             (\j. c / M * dl j)) V))) =
                  lib_ereal r /\
                  (!v av price.
                     v IN s /\
                     rh_cold_price_sample a H k i (c / t) v av price
                     ==> rh_bose_press a
                           (rh_activation_sensors_bose (ring_of_integers k) S V)
                           (erh_cold_price_sample_pricing k v i av price) t
                           (ring_1 (rh_bose_weights a
                              (rh_activation_sensors_bose (ring_of_integers k)
                                 S V))) =
                         lib_ereal (q v av price))
                  ==> ?(av:(B->bool)->A->real)
                       (price:(B->bool)->plane_price).
                        (!v. v IN s
                             ==> rh_cold_price_sample a H k i (c / t) v (av v)
                                   (price v)) /\
                        M * r <= sum s (\v. tr_arith_place_weight k (INR v) *
                                            q v (av v) (price v)) +
                                 c / t * C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`rh_activation_sensors_bose (ring_of_integers (k:B ring)) (S:(idx,B)rh_activation_sensors) V`;
    `ixcase (\x. &0) (\p. (h:idx->real) (ixfst p) + R (ixfst p))`;
    `ixcase (\x. &0)
       (\p. (h:idx->real) (ixfst p) + R (ixfst p) +
            ixcase (\f. exp(--(R (ixfst p)))) (\q. (dl:idx->real) (ixfst p))
              (ixsnd p))`; `a:A ring`; `H:plane_price`; `k:B ring`; `i:B->A`]
   ERH_ACTIVATION_ARCH_PF_BOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ERH_ACTIVATION_ARCH_SENSOR_BOSE; RH_ACTIVATION_ARCH_SENSOR_BOSE_FIELDS] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_FINITE_IXSUM; FINITE_EMPTY; TR_BASIC_FINITE_IXSIGMA; FINITE_SING;
       rh_activation_sensors_over; rh_activation_sensors];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL ERH_ACTIVATION_ARCH_SENSOR_BUDGET_OK) THEN
    ASM_SMT_TAC[RH_ACTIVATION_ARCH_SENSOR_BOSE_FIELDS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN EXISTS_TAC `C:real` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`s:(B->bool)->bool`; `M:real`; `c / M`; `t:real`;
    `c / t`; `r:real`; `q:(B->bool)->(A->real)->plane_price->real`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    UNDISCH_TAC `&0 < M` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[REAL_LT_DIV];
    MP_TAC(ISPECL [`S:(idx,B)rh_activation_sensors`; `V:(real^2)view`;
      `h:idx->real`; `R:idx->real`; `dl:idx->real`; `c / M`]
      (ISPEC `ring_of_integers (k:B ring)` ERH_ACTIVATION_ARCH_SENSOR_DAMP_BOSE)) THEN
    ASM_SMT_TAC[REAL_LE_DIV; rh_activation_sensors_over; rh_bose_press;
      ERH_COLD_PRICE_GLOBAL_APPLY; RH_ACTIVATION_ARCH_SENSOR_WEIGHTS_DAMP];
    ASM_SMT_TAC[rh_bose_press; ERH_COLD_PRICE_SAMPLE_PRICING_APPLY]]);;
