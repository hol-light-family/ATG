(* ========================================================================= *)
(* Invoking the tag test (general number field K). At an eligible            *)
(* horizontal coordinate mu (p mu near some l in the trimmed core band), a   *)
(* spectral algebra over the residue field at the finite place v respecting  *)
(* the certified tags at the gap mu 3/4 gives a tag test (dilating momenta,  *)
(* the coordinate going to 1 and the gap to 3/4; twisting the reduction by   *)
(* the Galois element h, whose inverse is the Frobenius at v), so            *)
(* admissibility makes the twisted output pass the top tag at the momentum.  *)
(*                                                                           *)
(* General version of RH/rh_activation_low_test.ml (K = Q: trivial Galois    *)
(* group, residue fields integer_mod_ring p).                                *)
(*                                                                           *)
(*   ERH_ACTIVATION_LOW_SENSORS_PASS     the twisted output passes the top   *)
(*                                       tag                                 *)
(*                                                                           *)
(* Encoding (RH/erh_comparison_gain.ml, RH/erh_comparison_tag_test.ml,       *)
(* RH/erh_activation_low_reach.ml, RH/erh_primes_frob.ml,                    *)
(* RH/rh_activation_low_local.ml).                                           *)
(*  - The number field K is kh:N ring; the digit prime is                    *)
(*    Q:(N)erh_digit_prime_data with erh_digit_prime kh Q, the scale is      *)
(*    s:rh_scale with rh_primes_scale (erh_digit_prime_q Q) sa s; S are      *)
(*    sensors typed over O_K; labels the FINITE carrier of V, the index set  *)
(*    a FINITE set J:idx->bool with typed lows                               *)
(*    (erh_low kh Q (rh_view_carrier V) on J), outputs y:num->idx->N on      *)
(*    lanes j < n.                                                           *)
(*  - The finite place v is v:N->bool; that the inverse of h is the          *)
(*    Frobenius at v is erh_primes_is_frob kh v                              *)
(*    (group_inv (galois_group (subfield_generated kh {},kh) I) h) (it       *)
(*    includes v IN tr_arith_fin_place kh), with h:N->N in the Galois        *)
(*    group; the twisted output is \e. h (y j e).                            *)
(*  - The local integers at v are tr_arith_fin_place_whole kh v; the map     *)
(*    into them is the identity, so the sensors over them are S itself; the  *)
(*    residue field is tr_arith_fin_place_residue_field kh v (carrier type   *)
(*    N->bool: cosets) with the residue map tr_arith_fin_place_residue kh v. *)
(*  - The spectral algebra and the algebra homomorphism are in the form of   *)
(*    the hypothesis of RH_TRANSFER_TRANSFER                                 *)
(*    (RH/rh_activation_transfer_main.ml), where                             *)
(*    ERH_ACTIVATION_LOW_SENSORS_PASS is used                                *)
(*    (RH/erh_activation_low_final.ml): data (A, alg, spec) on a carrier     *)
(*    type B with rh_spectral_algebra, and phi a ring homomorphism from      *)
(*    product_ring (rh_view_carrier V) (\e. residue field) to A commuting    *)
(*    with the algebra maps on constants; phi at the reduced signal is phi   *)
(*    applied to the RESTRICTION to the labels of the reduced signal. The    *)
(*    signals z of the hypothesis on phi are typed (on the labels), as in    *)
(*    RH_TRANSFER_TRANSFER. Admissibility is                                 *)
(*    erh_admissible ... (:N->bool) (:B): the field type of the residue      *)
(*    fields and the carrier type B of the spectral algebra.                 *)
(*  - The coordinate mu of the momentum P is rh_momentum_s P = lib_ereal mu, *)
(*    the core band is rh_primes_band_carrier (rh_primes_scale_core s), the  *)
(*    evaluation of f at a momentum is rh_pl_eval f, passing a tag is        *)
(*    rh_spectral_algebra_pass spec. The logarithms at p mu and l are log    *)
(*    (both arguments are positive; p is the residue prime                   *)
(*    tr_arith_fin_place_res_prime kh v). The momentum of the hypothesis on  *)
(*    phi is P'.                                                             *)
(* RH_ACTIVATION_LOW_TEST_EVAL_HORIZONTAL and                                *)
(* RH_ACTIVATION_LOW_TEST_DILATE_GAP of RH/rh_activation_low_test.ml do      *)
(* not depend on K and are used here. Internal lemmas:                       *)
(* ERH_ACTIVATION_LOW_TEST_COORD_DEST, _Q_NE (with _Q_LE_M) and _FIRST. The  *)
(* tag test is assembled from _RED (the twisted reduction, the residue map   *)
(* after h, is a ring homomorphism on O_K, via _GALOIS_INTEGERS),            *)
(* _CORE_TEST, _AVAILABLE (the lift through a right inverse of the residue   *)
(* map, with _HOLDS_MAP and _BOSE) and _GOOD.                                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_activation_low_frob.ml";;
needs "RH/erh_activation_low_reach.ml";;
needs "RH/rh_activation_transfer_profile.ml";;
needs "RH/erh_comparison_gain.ml";;
needs "RH/rh_activation_holds.ml";;
needs "RH/rh_activation_low_dilation.ml";;
needs "RH/rh_activation_low_test.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_ACTIVATION_LOW_TEST_GALOIS_INTEGERS = prove
 (`!(kh:N ring) (h:N->N).
        h IN group_carrier(galois_group(subfield_generated kh {},kh) I)
        ==> ring_homomorphism(ring_of_integers kh,ring_of_integers kh) h /\
            (!x. x IN ring_carrier(ring_of_integers kh)
                 ==> h x IN ring_carrier(ring_of_integers kh)) /\
            (!x. group_inv(galois_group(subfield_generated kh {},kh) I) h
                   (h x) = x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(ring_of_integers kh,ring_of_integers kh) (h:N->N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INTEGERS THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
    SIMP_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
       GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    SET_TAC[];
    ASM_SMT_TAC[GALOIS_GROUP; GALOIS_GROUP_PERMUTES; PERMUTES_INVERSES]]);;

let ERH_ACTIVATION_LOW_TEST_RED = prove
 (`!(kh:N ring) v (h:N->N).
        number_field kh /\ v IN tr_arith_fin_place kh /\
        h IN group_carrier(galois_group(subfield_generated kh {},kh) I)
        ==> ring_homomorphism
              (ring_of_integers kh,tr_arith_fin_place_residue_field kh v)
              (\x. tr_arith_fin_place_residue kh v (h x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. tr_arith_fin_place_residue kh v ((h:N->N) x)) =
    tr_arith_fin_place_residue kh v o tr_arith_fin_place_to_whole kh v o h`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; tr_arith_fin_place_to_whole];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `tr_arith_fin_place_whole (kh:N ring) v` THEN
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_WHOLE; RING_HOMOMORPHISM_COMPOSE;
    TR_ARITH_FIN_PLACE_TO_WHOLE; ERH_ACTIVATION_LOW_TEST_GALOIS_INTEGERS]);;

let ERH_ACTIVATION_LOW_TEST_Q_LE_M = prove
 (`!q sa s. prime q /\ rh_primes_scale q sa s
            ==> q <= rh_primes_scale_m s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRIMES_SCALE_M_GE) THEN
  FIRST_X_ASSUM(ASSUME_TAC o el 3 o CONJUNCTS o
    GEN_REWRITE_RULE I [rh_primes_scale]) THEN
  ASM_SMT_TAC[EXP; num_CASES; EXP_EQ_0]);;

let ERH_ACTIVATION_LOW_TEST_Q_NE = prove
 (`!(kh:N ring) v q sa s.
        number_field kh /\ v IN tr_arith_fin_place kh /\ prime q /\
        rh_primes_scale q sa s /\
        rh_primes_scale_m s < tr_arith_fin_place_res_prime kh v
        ==> ~(ring_of_num (tr_arith_fin_place_residue_field kh v) q =
              ring_0 (tr_arith_fin_place_residue_field kh v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num (kh:N ring) q IN ring_carrier(ring_of_integers kh)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (kh:N ring)`; `q:num`] RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_arith_fin_place_to_whole; RING_HOMOMORPHISM_RING_OF_NUM;
    TR_ARITH_FIN_PLACE_WHOLE; tr_arith_fin_place_whole;
    RING_OF_NUM_SUBRING_GENERATED; TR_ARITH_FIN_PLACE_RESIDUE_TO_WHOLE_EQ_ZERO;
    TR_ARITH_FIN_PLACE_NAT_CAST_MEM; DIVIDES_LE; PRIME_0;
      ERH_ACTIVATION_LOW_TEST_Q_LE_M]);;

let ERH_ACTIVATION_LOW_TEST_CORE_TEST = prove
 (`!(kh:N ring) (k:K ring) (A:B ring) (alg:K->B) (Es:idx->bool) (red:N->K)
    (ph:(idx->K)->B).
        ring_homomorphism (ring_of_integers kh,k) red /\
        ring_homomorphism (product_ring Es (\e. k),A) ph /\
        (!c. c IN ring_carrier k ==> ph (RESTRICTION Es (\e. c)) = alg c)
        ==> erh_core_test kh k A alg Es red (\x. ph (RESTRICTION Es x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[erh_core_test] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_HOMOMORPHISM] o
    check (fun th -> can (find_term ((=) `ph:(idx->K)->B`)) (concl th) &&
                     not (is_forall (concl th)))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT];
    ASM_SMT_TAC[RESTRICTION_EXTENSION];
    REPEAT STRIP_TAC THEN REWRITE_TAC[RH_ACTIVATION_LOW_TEST_RESTRICT_OPS] THEN
    ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT];
    REPEAT STRIP_TAC THEN REWRITE_TAC[RH_ACTIVATION_LOW_TEST_RESTRICT_OPS] THEN
    ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT]]);;

let ERH_ACTIVATION_LOW_TEST_BOSE = prove
 (`!(r:A ring) (V:(real^2)view) (S:(idx,A)rh_activation_sensors).
        rh_activation_sensors_over r (rh_view_carrier V) S
        ==> rh_bose r (rh_activation_sensors_bose r S V) /\
            rh_bose_l (rh_activation_sensors_bose r S V) = rh_view_carrier V /\
            rh_bose_label (rh_activation_sensors_bose r S V) = V`,
  ASM_SMT_TAC[rh_activation_sensors_over; RH_ACTIVATION_LOW_TEST_MASK_BOSE;
    rh_activation_sensors_masks; rh_activation_sensors;
    RH_ACTIVATION_TENT_MASK_VALID; rh_activation_sensors_bose]);;

let ERH_ACTIVATION_LOW_TEST_COORD_DEST = prove
 (`!(P:momentum) t (a:(A)erh_low).
        rh_momentum_s P = lib_ereal t
        ==> rh_momentum_coord P (erh_low_dest a) =
            lib_ereal (erh_low_v a * t)`,
  ASM_SMT_TAC[erh_low_dest; RH_MOMENTUM_COORD_SMUL; RH_ACTIVATION_LOW_TEST_AXIS;
    rh_momentum_s; lib_ereal_cmul]);;

let ERH_ACTIVATION_LOW_TEST_AVAILABLE = prove
 (`!(kh:N ring) (S:(idx,N)rh_activation_sensors) (V:(real^2)view) v mu m
    (spec:num->B->momentum->bool) (ph:(idx->(N->bool))->B).
        number_field kh /\ v IN tr_arith_fin_place kh /\
        rh_activation_sensors_over (ring_of_integers kh) (rh_view_carrier V)
          S /\
        FINITE (rh_view_carrier V) /\ &0 < mu /\
        (!z i f.
           (!e. e IN rh_view_carrier V
                ==> z e IN ring_carrier (tr_arith_fin_place_whole kh v)) /\
           rh_bose_tag (tr_arith_fin_place_whole kh v)
             (rh_activation_sensors_bose (tr_arith_fin_place_whole kh v) S V)
             (tr_arith_fin_place_res_prime kh v) i
             (rh_signal_c (tr_arith_fin_place_whole kh v) (rh_view_carrier V) z)
             f
           ==> !P'. lib_ereal_lt (lib_ereal (mu * &3 / &4)) (rh_pl_eval f P')
                    ==> rh_spectral_algebra_pass spec i
                          (ph (RESTRICTION (rh_view_carrier V)
                                 (\e. tr_arith_fin_place_residue kh v (z e))))
                          P')
        ==> rh_core_test_available (tr_arith_fin_place_residue_field kh v)
              (rh_spectral_algebra_normalize mu spec) m
              (\x. ph (RESTRICTION (rh_view_carrier V) x)) V`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_core_test_available; RH_SPECTRAL_ALGEBRA_NORMALIZE_PASS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `P:momentum` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier (tr_arith_fin_place_residue_field (kh:N ring) v)
        ==> ?w. w IN ring_carrier (tr_arith_fin_place_whole kh v) /\
                tr_arith_fin_place_residue kh v w = c`
  MP_TAC THENL
   [MP_TAC(ISPECL [`kh:N ring`; `v:N->bool`] TR_ARITH_FIN_PLACE_WHOLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[tr_arith_fin_place_residue_field;
                tr_arith_fin_place_residue] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP QUOTIENT_RING_CARRIER
                    (MATCH_MP MAXIMAL_IMP_RING_IDEAL th)]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `rinv:(N->bool)->N`) THEN
  SUBGOAL_THEN
   `RESTRICTION (rh_view_carrier (V:(real^2)view)) (x:idx->(N->bool)) =
    RESTRICTION (rh_view_carrier V)
      (\e. tr_arith_fin_place_residue (kh:N ring) v (rinv (x e)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RESTRICTION_EXTENSION];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`\e. (rinv:(N->bool)->N) ((x:idx->(N->bool)) e)`; `m:num`;
     `rh_pair_pl (rh_pair_mk u (&0))`]) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(el 1 (CONJUNCTS (SPEC_ALL RH_BOSE_TAG_RULES))) THEN
    ASM_SMT_TAC[RH_BOSE_READ_RULES; rh_activation_sensors_over;
      TR_ARITH_FIN_PLACE_INTEGERS_IN_WHOLE; ERH_ACTIVATION_LOW_TEST_BOSE;
      RH_BOSE_TAPS_HOLDS; RH_VIEW_HOLDS_MAP];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_PL_EVAL_PAIR; RH_PAIR_MK_PROJ; LIB_EREAL_ADD_LID;
    RH_ACTIVATION_LOW_TEST_DILATE_GAP]);;

let ERH_ACTIVATION_LOW_TEST_FIRST = prove
 (`!(kh:N ring) (Q:(N)erh_digit_prime_data) (S:(idx,N)rh_activation_sensors)
    (V:(real^2)view) (v:N->bool) (h:N->N) mu l rho (a:(N)erh_low)
    (P:momentum) t.
        number_field kh /\
        h IN group_carrier(galois_group(subfield_generated kh {},kh) I) /\
        rh_activation_sensors_over (ring_of_integers kh) (rh_view_carrier V)
          S /\
        erh_low kh Q (rh_view_carrier V) a /\
        erh_activation_low_sensors_reaches S a rho /\
        erh_primes_is_frob kh v
          (group_inv(galois_group(subfield_generated kh {},kh) I) h) /\
        &0 < mu /\ &0 < l /\
        abs(log(&(tr_arith_fin_place_res_prime kh v) * mu) - log l) <= rho /\
        rh_momentum_s P = lib_ereal t /\
        l * t IN rh_primes_band_carrier (erh_low_big_s a)
        ==> ?f. rh_bose_tag (tr_arith_fin_place_whole kh v)
                  (rh_activation_sensors_bose (tr_arith_fin_place_whole kh v)
                     S V)
                  (tr_arith_fin_place_res_prime kh v) 1
                  (rh_signal_c (tr_arith_fin_place_whole kh v)
                     (rh_view_carrier V)
                     (\e. h (erh_low_x a e))) f /\
                lib_ereal_le
                  (rh_momentum_coord (rh_momentum_dilation mu P)
                     (erh_low_dest a))
                  (rh_pl_eval f (rh_momentum_dilation mu P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &(tr_arith_fin_place_res_prime (kh:N ring) v)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_RES_PRIME; PRIME_0; erh_primes_is_frob];
    ALL_TAC] THEN
  ABBREV_TAC `pv = tr_arith_fin_place_res_prime (kh:N ring) v` THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_low; REAL_LT_MUL_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN rh_view_carrier (V:(real^2)view)
        ==> (h:N->N) (erh_low_x (a:(N)erh_low) e) IN
            ring_carrier(ring_of_integers kh)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_low; erh_width_le; ERH_ACTIVATION_LOW_TEST_GALOIS_INTEGERS];
    ALL_TAC] THEN
  UNDISCH_TAC
    `erh_activation_low_sensors_reaches (S:(idx,N)rh_activation_sensors)
       a rho` THEN
  REWRITE_TAC[erh_activation_low_sensors_reaches] THEN
  DISCH_THEN(MP_TAC o SPEC `l * t`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `&pv * (mu * t)`) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[REAL_LT_MUL; LOG_MUL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tt:rh_activation_tent` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `rh_activation_tent tt` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_sensors_has; rh_activation_sensors;
     rh_activation_sensors_over];
    ALL_TAC] THEN
  EXISTS_TAC
   `rh_pl_rescale (rh_mask_profile (rh_activation_tent_mask tt)) (&pv)` THEN
  CONJ_TAC THENL
   [EXPAND_TAC "pv" THEN MATCH_MP_TAC ERH_ACTIVATION_SENSORS_HAS_FROB_TAG THEN
    EXISTS_TAC
     `group_inv(galois_group(subfield_generated (kh:N ring) {},kh) I) h` THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP ERH_ACTIVATION_LOW_TEST_GALOIS_INTEGERS) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV; ETA_AX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ERH_ACTIVATION_LOW_TEST_COORD_DEST; RH_MOMENTUM_COORD_DILATION;
    RH_MOMENTUM_SCALE_E_COE] THEN
  MP_TAC(ISPECL
   [`rh_pl_rescale (rh_mask_profile (rh_activation_tent_mask tt)) (&pv)`;
    `\z. inv(&pv) * rh_activation_tent_w tt (&pv * z)`;
    `rh_momentum_dilation mu P`; `mu * t`]
    RH_ACTIVATION_LOW_TEST_EVAL_HORIZONTAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[rh_momentum_s; RH_MOMENTUM_COORD_DILATION] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:real` THEN MATCH_MP_TAC REAL_CONTINUOUS_LMUL THEN
      SUBGOAL_THEN `(\z. rh_activation_tent_w tt (&pv * z)) =
                    rh_activation_tent_w tt o (\z. &pv * z)` SUBST1_TAC THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_COMPOSE THEN
      ASM_SIMP_TAC[RH_ACTIVATION_TENT_CONTINUOUS_W; REAL_CONTINUOUS_LMUL;
                   REAL_CONTINUOUS_AT_ID];
      ASM_SMT_TAC[rh_pl_rescale; RH_PL_SMUL_APPLY; RH_PL_PRE_SCALE_APPLY;
        VECTOR_MUL_COMPONENT; RH_ACTIVATION_TENT_MASK_PROFILE; rh_momentum_s;
          RH_MOMENTUM_SCALE_E_COE]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[LIB_EREAL_LE] THEN
  TRANS_TAC REAL_LE_TRANS
   `inv(&pv) * (erh_low_v (a:(N)erh_low) * (&pv * (mu * t)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < &pv` THEN
    CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LE_INV_EQ; REAL_LT_IMP_LE]]);;

let ERH_ACTIVATION_LOW_TEST_GOOD = prove
 (`!(kh:N ring) (Q:(N)erh_digit_prime_data) sa s
    (S:(idx,N)rh_activation_sensors) (v:N->bool) (h:N->N) mu l rho
    (V:(real^2)view) (J:idx->bool) (lows:idx->(N)erh_low)
    (spec:num->B->momentum->bool) (ph:(idx->(N->bool))->B).
        number_field kh /\ rh_primes_scale (erh_digit_prime_q Q) sa s /\
        h IN group_carrier(galois_group(subfield_generated kh {},kh) I) /\
        rh_activation_sensors_over (ring_of_integers kh) (rh_view_carrier V)
          S /\
        FINITE (rh_view_carrier V) /\
        (!i. i IN J ==> erh_low kh Q (rh_view_carrier V) (lows i)) /\
        (!i. i IN J ==> erh_activation_low_sensors_reaches S (lows i) rho) /\
        erh_primes_is_frob kh v
          (group_inv(galois_group(subfield_generated kh {},kh) I) h) /\
        &0 < mu /\
        l IN rh_primes_band_carrier (rh_primes_scale_core s) /\
        abs(log(&(tr_arith_fin_place_res_prime kh v) * mu) - log l) <= rho /\
        (!z i f.
           (!e. e IN rh_view_carrier V
                ==> z e IN ring_carrier (tr_arith_fin_place_whole kh v)) /\
           rh_bose_tag (tr_arith_fin_place_whole kh v)
             (rh_activation_sensors_bose (tr_arith_fin_place_whole kh v) S V)
             (tr_arith_fin_place_res_prime kh v) i
             (rh_signal_c (tr_arith_fin_place_whole kh v) (rh_view_carrier V) z)
             f
           ==> !P'. lib_ereal_lt (lib_ereal (mu * &3 / &4)) (rh_pl_eval f P')
                    ==> rh_spectral_algebra_pass spec i
                          (ph (RESTRICTION (rh_view_carrier V)
                                 (\e. tr_arith_fin_place_residue kh v (z e))))
                          P')
        ==> erh_tag_test_good s (tr_arith_fin_place_residue_field kh v)
              (rh_spectral_algebra_normalize mu spec)
              (\x. tr_arith_fin_place_residue kh v (h x))
              (\x. ph (RESTRICTION (rh_view_carrier V) x)) l V J lows`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `v IN tr_arith_fin_place (kh:N ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_primes_is_frob]; ALL_TAC] THEN
  REWRITE_TAC[erh_tag_test_good] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ERH_ACTIVATION_LOW_TEST_AVAILABLE THEN
    EXISTS_TAC `S:(idx,N)rh_activation_sensors` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:idx`; `P:momentum`; `t:real`] THEN STRIP_TAC THEN
  REWRITE_TAC[RH_SPECTRAL_ALGEBRA_NORMALIZE_PASS; erh_core_test_eval] THEN
  MP_TAC(ISPECL [`kh:N ring`; `Q:(N)erh_digit_prime_data`;
                 `S:(idx,N)rh_activation_sensors`; `V:(real^2)view`;
                 `v:N->bool`; `h:N->N`; `mu:real`; `l:real`; `rho:real`;
                 `(lows:idx->(N)erh_low) i`; `P:momentum`; `t:real`]
    ERH_ACTIVATION_LOW_TEST_FIRST) THEN
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_INTEGERS_IN_WHOLE;
    ERH_ACTIVATION_LOW_TEST_GALOIS_INTEGERS; erh_low; erh_width_le;
    LIB_EREAL_LT_TRANS; RH_ACTIVATION_LOW_TEST_DILATE_GAP;
      RH_PRIMES_BAND_POS_OF_MEM; rh_primes_scale]);;

let ERH_ACTIVATION_LOW_SENSORS_PASS = prove
 (`!(kh:N ring) (Q:(N)erh_digit_prime_data) (sa:num#real) (s:rh_scale)
    (S:(idx,N)rh_activation_sensors) (v:N->bool) (h:N->N) (mu:real) (l:real)
    (rho:real) (C:num) (V:(real^2)view) (J:idx->bool)
    (lows:idx->(N)erh_low) (n:num) (y:num->idx->N) (j:num) (P:momentum)
    (A:B ring) (alg:(N->bool)->B) (spec:num->B->momentum->bool)
    (phi:(idx->(N->bool))->B).
        erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q Q) sa s /\
        h IN group_carrier(galois_group(subfield_generated kh {},kh) I) /\
        rh_activation_sensors_over (ring_of_integers kh) (rh_view_carrier V) S /\
        FINITE (rh_view_carrier V) /\ FINITE J /\
        (!i. i IN J ==> erh_low kh Q (rh_view_carrier V) (lows i)) /\
        erh_admissible kh Q s C V J lows n y (:N->bool) (:B) /\
        (!i. i IN J ==> erh_activation_low_sensors_reaches S (lows i) rho) /\
        j < n /\
        erh_primes_is_frob kh v
          (group_inv(galois_group(subfield_generated kh {},kh) I) h) /\
        rh_primes_scale_m s < tr_arith_fin_place_res_prime kh v /\
        rh_momentum_s P = lib_ereal mu /\ &0 < mu /\
        l IN rh_primes_band_carrier (rh_primes_scale_core s) /\
        abs(log(&(tr_arith_fin_place_res_prime kh v) * mu) - log l) <= rho /\
        rh_spectral_algebra (tr_arith_fin_place_residue_field kh v)
                            (rh_primes_scale_m s) A alg spec /\
        ring_homomorphism
          (product_ring (rh_view_carrier V)
                        (\e. tr_arith_fin_place_residue_field kh v),A) phi /\
        (!c. c IN ring_carrier (tr_arith_fin_place_residue_field kh v)
             ==> phi (RESTRICTION (rh_view_carrier V) (\e. c)) = alg c) /\
        (!z i f.
           (!e. e IN rh_view_carrier V
                ==> z e IN ring_carrier (tr_arith_fin_place_whole kh v)) /\
           rh_bose_tag (tr_arith_fin_place_whole kh v)
             (rh_activation_sensors_bose (tr_arith_fin_place_whole kh v) S V)
             (tr_arith_fin_place_res_prime kh v) i
             (rh_signal_c (tr_arith_fin_place_whole kh v) (rh_view_carrier V) z)
             f
           ==> !P'. lib_ereal_lt (lib_ereal (mu * &3 / &4)) (rh_pl_eval f P')
                    ==> rh_spectral_algebra_pass spec i
                          (phi (RESTRICTION (rh_view_carrier V)
                                  (\e. tr_arith_fin_place_residue kh v (z e))))
                          P')
        ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
              (phi (RESTRICTION (rh_view_carrier V)
                      (\e. tr_arith_fin_place_residue kh v (h (y j e)))))
              P`,
  INTRO_TAC "![ph/phi] *" THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (fun l -> ASSUME_TAC(MATCH_MP l th))
    [ERH_DIGIT_PRIME_NUMBER_FIELD; ERH_DIGIT_PRIME_PRIME_Q]) THEN
  SUBGOAL_THEN `v IN tr_arith_fin_place (kh:N ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_primes_is_frob]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_momentum_s (rh_momentum_dilation (inv mu) P) = lib_ereal (&1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_momentum_s; RH_MOMENTUM_COORD_DILATION; REAL_LT_INV_EQ;
     RH_MOMENTUM_SCALE_E_COE; REAL_MUL_LINV];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o el 2 o CONJUNCTS o
    GEN_REWRITE_RULE I [erh_admissible]) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`tr_arith_fin_place_residue_field (kh:N ring) v`; `A:B ring`;
    `alg:(N->bool)->B`;
    `rh_spectral_algebra_normalize mu (spec:num->B->momentum->bool)`;
    `\x. tr_arith_fin_place_residue (kh:N ring) v ((h:N->N) x)`;
    `\x. (ph:(idx->(N->bool))->B)
           (RESTRICTION (rh_view_carrier (V:(real^2)view)) x)`;
    `l:real`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RH_SPECTRAL_ALGEBRA_NORMALIZE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[erh_tag_test] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC ERH_ACTIVATION_LOW_TEST_CORE_TEST THEN
        ASM_SIMP_TAC[ERH_ACTIVATION_LOW_TEST_RED];
        ASM_SIMP_TAC[ERH_ACTIVATION_LOW_TEST_Q_NE];
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC ERH_ACTIVATION_LOW_TEST_GOOD THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_NORMALIZE_PASS; erh_core_test_eval;
    RH_MOMENTUM_DILATION_INV]);;
