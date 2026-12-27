(* ========================================================================= *)
(* Invoking the tag test. At an eligible horizontal coordinate mu (p mu near *)
(* some l in the trimmed core band), a spectral algebra over the residue     *)
(* field at p respecting the certified tags at the gap mu 3/4 gives a tag    *)
(* test (dilating momenta, the coordinate going to 1 and the gap to 3/4;     *)
(* twisting the reduction by the inverse Frobenius, trivial for Q), so       *)
(* admissibility makes each output pass the top tag at the momentum.         *)
(*                                                                           *)
(*   RH_ACTIVATION_LOW_SENSORS_PASS      the output passes the top tag       *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_comparison_gain.ml,                                *)
(* RH/rh_comparison_tag_test.ml, RH/rh_activation_low_reach.ml,              *)
(* RH/rh_activation_transfer_statement.ml).                                  *)
(*  - The Galois element is trivial (the twisted output is y j itself) and   *)
(*    the Frobenius condition at the prime v (the p above) is                *)
(*    rh_primes_is_frob v. The local integers are the integers and the       *)
(*    residue field is integer_mod_ring v, with the residue map the          *)
(*    reduction ring_of_int (integer_mod_ring v) (the remainder mod v).      *)
(*  - The spectral algebra and the algebra homomorphism are in the form of   *)
(*    the hypothesis of RH_TRANSFER_TRANSFER                                 *)
(*    (RH/rh_activation_transfer_main.ml), where                             *)
(*    RH_ACTIVATION_LOW_SENSORS_PASS is used                                 *)
(*    (RH/rh_activation_low_final.ml): data (A, alg, spec) on a carrier      *)
(*    type B with rh_spectral_algebra, and phi a ring homomorphism from      *)
(*    product_ring (rh_view_carrier V) (\e. integer_mod_ring v) to A         *)
(*    commuting with the algebra maps on constants; phi at the reduced       *)
(*    signal is phi applied to the RESTRICTION to the labels of the reduced  *)
(*    signal. Admissibility is rh_admissible ... (:int) (:B): the field type *)
(*    int of the residue fields and the carrier type B of the spectral       *)
(*    algebra.                                                               *)
(*  - The digit prime is q with rh_digit_prime q, the scale is s:rh_scale    *)
(*    with rh_primes_scale q sa s; S are valid sensors over the integers;    *)
(*    labels the FINITE carrier of V, the index set a FINITE set J:idx->bool *)
(*    with typed lows (rh_low q (rh_view_carrier V) on J), outputs           *)
(*    y:num->idx->int on lanes j < n. The coordinate mu of the momentum P is *)
(*    rh_momentum_s P = lib_ereal mu, the core band is                       *)
(*    rh_primes_band_carrier (rh_primes_scale_core s), the evaluation of f   *)
(*    at a momentum is rh_pl_eval f, passing a tag is                        *)
(*    rh_spectral_algebra_pass spec. The logarithms at v mu and l are log    *)
(*    (both arguments are positive).                                         *)
(* Auxiliary lemmas: RH_ACTIVATION_LOW_TEST_EVAL_HORIZONTAL, _DILATE_GAP,    *)
(* _COORD_DEST, _Q_NE (with _Q_LE_M) and _FIRST; the tag test is assembled   *)
(* from _CORE_TEST, _AVAILABLE (with _MASK_BOSE) and _GOOD.                  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_low_frob.ml";;
needs "RH/rh_activation_low_reach.ml";;
needs "RH/rh_activation_transfer_profile.ml";;
needs "RH/rh_comparison_gain.ml";;
needs "RH/rh_activation_holds.ml";;
needs "RH/rh_activation_low_dilation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: RH_ACTIVATION_LOW_TEST_EVAL_HORIZONTAL, _DILATE_GAP,    *)
(* _COORD_DEST, _Q_NE and _FIRST, with helpers for the core test and         *)
(* availability.                                                             *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_LOW_TEST_FINITE_BETWEEN = prove
 (`!a b t. lib_ereal_lt (lib_ereal a) t /\ lib_ereal_lt t (lib_ereal b)
           ==> t = lib_ereal (lib_ereal_to_real t)`,
  ASM_SMT_TAC[LIB_EREAL_CASES; LIB_EREAL_LT; lib_ereal_to_real]);;

let RH_ACTIVATION_LOW_TEST_EVAL_HORIZONTAL = prove
 (`!(f:pl) (g:real->real) (P:momentum) (x:real).
        (!y. g real_continuous atreal y) /\
        (!X:real^2. rh_pl_fun f X = g (X$1)) /\
        rh_momentum_s P = lib_ereal x
        ==> rh_pl_eval f P = lib_ereal (g x)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Ob = {Q:momentum | Q IN topspace rh_momentum_topology /\
                     rh_momentum_s Q IN
                     ({t | lib_ereal_lt (lib_ereal (x - &1)) t} INTER
                      {t | lib_ereal_lt t (lib_ereal (x + &1))})}` THEN
  SUBGOAL_THEN `open_in rh_momentum_topology Ob` ASSUME_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_CONTINUOUS_MAP_PREIMAGE; RH_MOMENTUM_CONTINUOUS_S; OPEN_IN_INTER;
      LIB_EREAL_OPEN_HALFLINES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q:momentum. Q IN Ob
        ==> lib_ereal (lib_ereal_to_real (rh_momentum_s Q)) = rh_momentum_s Q`
  ASSUME_TAC THENL
   [EXPAND_TAC "Ob" THEN REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN
    MESON_TAC[RH_ACTIVATION_LOW_TEST_FINITE_BETWEEN];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:momentum) IN Ob` ASSUME_TAC THENL
   [EXPAND_TAC "Ob" THEN
    ASM_SMT_TAC[RH_MOMENTUM_TOPOLOGY_TOPSPACE; LIB_EREAL_LT];
    ALL_TAC] THEN
  MP_TAC(INST [`Ob INTER IMAGE rh_momentum_of (:real^2)`,
               `s:momentum->bool`]
   (ISPECL [`subtopology rh_momentum_topology Ob`;
            `lib_ereal_topology`; `rh_pl_eval f`;
            `\Q. lib_ereal (g
                   (lib_ereal_to_real (rh_momentum_s Q)))`]
    FORALL_IN_CLOSURE_OF_EQ)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LIB_EREAL_HAUSDORFF_SPACE] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; RH_PL_CONTINUOUS_EVAL];
      REWRITE_TAC[CONTINUOUS_MAP_ATPOINTOF; TOPSPACE_SUBTOPOLOGY;
                  RH_MOMENTUM_TOPOLOGY_TOPSPACE; INTER_UNIV] THEN
      X_GEN_TAC `Q:momentum` THEN DISCH_TAC THEN
      REWRITE_TAC[LIB_EREAL_LIMIT_COE] THEN
      MATCH_MP_TAC REALLIM_REAL_CONTINUOUS_FUNCTION THEN
      ASM_REWRITE_TAC[GSYM LIB_EREAL_LIMIT_COE] THEN
      MATCH_MP_TAC LIMIT_TRANSFORM_EVENTUALLY THEN
      EXISTS_TAC `rh_momentum_s` THEN ASM_SMT_TAC[EVENTUALLY_ATPOINTOF;
        OPEN_IN_SUBTOPOLOGY_REFL; RH_MOMENTUM_TOPOLOGY_TOPSPACE;
        CONTINUOUS_MAP_FROM_SUBTOPOLOGY; RH_MOMENTUM_CONTINUOUS_S; CONTINUOUS_MAP_ATPOINTOF;
        TOPSPACE_SUBTOPOLOGY];
      ASM_SMT_TAC[IN_IMAGE; RH_PL_EVAL_OF; RH_MOMENTUM_OF_S]];
    ALL_TAC] THEN
  ASM_SMT_TAC[CLOSURE_OF_SUBTOPOLOGY; OPEN_IN_INTER_CLOSURE_OF_SUBSET;
    RH_MOMENTUM_DENSE_RANGE_OF; INTER_UNIV]);;

let RH_ACTIVATION_LOW_TEST_AXIS = prove
 (`rh_axis = basis 1`,
  SIMP_TAC[rh_axis; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; BASIS_COMPONENT;
           ARITH]);;

let RH_ACTIVATION_LOW_TEST_COORD_DEST = prove
 (`!(P:momentum) t a.
        rh_momentum_s P = lib_ereal t
        ==> rh_momentum_coord P (rh_low_dest a) = lib_ereal (rh_low_v a * t)`,
  ASM_SMT_TAC[rh_low_dest; RH_MOMENTUM_COORD_SMUL; RH_ACTIVATION_LOW_TEST_AXIS; rh_momentum_s;
    lib_ereal_cmul]);;

let RH_ACTIVATION_LOW_TEST_DILATE_GAP = prove
 (`!mu (P:momentum) u.
        &0 < mu /\ lib_ereal_lt (lib_ereal (&3 / &4)) (rh_momentum_coord P u)
        ==> lib_ereal_lt (lib_ereal (mu * &3 / &4))
                         (rh_momentum_coord (rh_momentum_dilation mu P) u)`,
  ASM_SMT_TAC[RH_MOMENTUM_COORD_DILATION; RH_MOMENTUM_SCALE_E_COE; RH_MOMENTUM_SCALE_E_LT]);;

let RH_ACTIVATION_LOW_TEST_Q_LE_M = prove
 (`!q sa s. rh_digit_prime q /\ rh_primes_scale q sa s
            ==> q <= rh_primes_scale_m s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRIMES_SCALE_M_GE) THEN
  FIRST_X_ASSUM(ASSUME_TAC o el 3 o CONJUNCTS o
    GEN_REWRITE_RULE I [rh_primes_scale]) THEN
  ASM_SMT_TAC[EXP; num_CASES; EXP_EQ_0]);;

let RH_ACTIVATION_LOW_TEST_Q_NE = prove
 (`!q sa s v. rh_digit_prime q /\ rh_primes_scale q sa s /\
              rh_primes_scale_m s < v
              ==> ~(ring_of_num (integer_mod_ring v) q =
                    ring_0 (integer_mod_ring v))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_ACTIVATION_LOW_TEST_Q_LE_M o
    CONJ (ASSUME `rh_digit_prime q`)) THEN
  UNDISCH_TAC `ring_of_num (integer_mod_ring v) q = ring_0 (integer_mod_ring v)` THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INT_OF_NUM_REM; INT_OF_NUM_EQ] THEN
  ASM_SMT_TAC[MOD_LT; rh_digit_prime; PRIME_0]);;

let RH_ACTIVATION_LOW_TEST_RESTRICT_OPS = prove
 (`!(Es:idx->bool) (r:K ring) x y.
        RESTRICTION Es (\e. ring_add r (x e) (y e)) =
        ring_add (product_ring Es (\e. r)) (RESTRICTION Es x)
                 (RESTRICTION Es y) /\
        RESTRICTION Es (\e. ring_mul r (x e) (y e)) =
        ring_mul (product_ring Es (\e. r)) (RESTRICTION Es x)
                 (RESTRICTION Es y)`,
  ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_ACTIVATION_LOW_TEST_CORE_TEST = prove
 (`!v (A:B ring) (alg:int->B) (Es:idx->bool) (phi:(idx->int)->B).
        ring_homomorphism (product_ring Es (\e. integer_mod_ring v),A) phi /\
        (!c. c IN ring_carrier (integer_mod_ring v)
             ==> phi (RESTRICTION Es (\e. c)) = alg c)
        ==> rh_core_test (integer_mod_ring v) A alg Es
              (ring_of_int (integer_mod_ring v))
              (\x. phi (RESTRICTION Es x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_core_test; RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_HOMOMORPHISM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT];
    ASM_SMT_TAC[RESTRICTION_EXTENSION];
    REPEAT STRIP_TAC THEN REWRITE_TAC[RH_ACTIVATION_LOW_TEST_RESTRICT_OPS] THEN
    ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT];
    REPEAT STRIP_TAC THEN REWRITE_TAC[RH_ACTIVATION_LOW_TEST_RESTRICT_OPS] THEN
    ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT]]);;

let RH_ACTIVATION_LOW_TEST_MASK_BOSE = prove
 (`!(r:A ring) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A).
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r)
        ==> rh_bose r (rh_view_mask_bose r V As M x) /\
            rh_bose_l (rh_view_mask_bose r V As M x) = rh_view_carrier V /\
            rh_bose_label (rh_view_mask_bose r V As M x) = V`,
  MATCH_ACCEPT_TAC RH_ACTIVATION_LOW_EXPENSE_MASK_BOSE);;

let RH_ACTIVATION_LOW_TEST_AVAILABLE = prove
 (`!(S:rh_int_sensors) (V:(real^2)view) v mu m
    (spec:num->B->momentum->bool) (phi:(idx->int)->B).
        rh_activation_sensors S /\ FINITE (rh_view_carrier V) /\ &0 < mu /\
        (!z i f.
           rh_bose_tag integer_ring
             (rh_activation_sensors_bose integer_ring S V) v i
             (rh_signal_c integer_ring (rh_view_carrier V) z) f
           ==> !Q. lib_ereal_lt (lib_ereal (mu * &3 / &4)) (rh_pl_eval f Q)
                   ==> rh_spectral_algebra_pass spec i
                         (phi (RESTRICTION (rh_view_carrier V)
                                 (\e. ring_of_int (integer_mod_ring v) (z e))))
                         Q)
        ==> rh_core_test_available (integer_mod_ring v)
              (rh_spectral_algebra_normalize mu spec) m
              (\x. phi (RESTRICTION (rh_view_carrier V) x)) V`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_core_test_available; RH_SPECTRAL_ALGEBRA_NORMALIZE_PASS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (rh_view_carrier (V:(real^2)view)) (x:idx->int) =
    RESTRICTION (rh_view_carrier V)
      (\e. ring_of_int (integer_mod_ring v) (x e))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION; INTEGER_MOD_RING_CLAUSES] THEN
    ASM_SMT_TAC[INTEGER_MOD_RING_CARRIER_REM_EQ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`x:idx->int`; `m:num`; `rh_pair_pl (rh_pair_mk u (&0))`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_TAG_RULES; RH_BOSE_READ_RULES; RH_ACTIVATION_LOW_TEST_MASK_BOSE;
     INTEGER_RING; rh_activation_sensors_masks; rh_activation_sensors;
     RH_ACTIVATION_TENT_MASK_VALID; rh_activation_sensors_bose; RH_BOSE_TAPS_HOLDS];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_PL_EVAL_PAIR; RH_PAIR_MK_PROJ; LIB_EREAL_ADD_LID;
    RH_ACTIVATION_LOW_TEST_DILATE_GAP]);;

let RH_ACTIVATION_LOW_TEST_FIRST = prove
 (`!(S:rh_int_sensors) (V:(real^2)view) q v mu l rho
    (a:rh_low) (P:momentum) t.
        rh_activation_sensors S /\ rh_low q (rh_view_carrier V) a /\
        rh_activation_low_sensors_reaches S a rho /\ rh_primes_is_frob v /\
        &0 < mu /\ &0 < l /\ abs(log(&v * mu) - log l) <= rho /\
        rh_momentum_s P = lib_ereal t /\
        l * t IN rh_primes_band_carrier (rh_low_big_s a)
        ==> ?f. rh_bose_tag integer_ring
                  (rh_activation_sensors_bose integer_ring S V) v 1
                  (rh_signal_c integer_ring (rh_view_carrier V) (rh_low_x a)) f /\
                lib_ereal_le
                  (rh_momentum_coord (rh_momentum_dilation mu P) (rh_low_dest a))
                  (rh_pl_eval f (rh_momentum_dilation mu P))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &v` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_is_frob; PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rh_low_big_s a`; `l * t`] RH_PRIMES_BAND_POS_OF_MEM) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[rh_low]; ASM_SIMP_TAC[REAL_LT_MUL_EQ]];
    ALL_TAC] THEN
  UNDISCH_TAC `rh_activation_low_sensors_reaches S a rho` THEN
  REWRITE_TAC[rh_activation_low_sensors_reaches] THEN
  DISCH_THEN(MP_TAC o SPEC `l * t`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `&v * (mu * t)`) THEN ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; LOG_MUL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tt:rh_activation_tent` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `rh_activation_tent tt` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_sensors_has; rh_activation_sensors];
    ALL_TAC] THEN
  EXISTS_TAC `rh_pl_rescale (rh_mask_profile (rh_activation_tent_mask tt)) (&v)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_ACTIVATION_SENSORS_HAS_FROB_TAG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_ACTIVATION_LOW_TEST_COORD_DEST; RH_MOMENTUM_COORD_DILATION;
    RH_MOMENTUM_SCALE_E_COE] THEN
  MP_TAC(ISPECL [`rh_pl_rescale (rh_mask_profile (rh_activation_tent_mask tt)) (&v)`;
                 `\z. inv(&v) * rh_activation_tent_w tt (&v * z)`;
                 `rh_momentum_dilation mu P`; `mu * t`]
    RH_ACTIVATION_LOW_TEST_EVAL_HORIZONTAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `z:real` THEN MATCH_MP_TAC REAL_CONTINUOUS_LMUL THEN
      SUBGOAL_THEN `(\z. rh_activation_tent_w tt (&v * z)) =
                    rh_activation_tent_w tt o (\z. &v * z)` SUBST1_TAC THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_COMPOSE THEN
      ASM_SIMP_TAC[RH_ACTIVATION_TENT_CONTINUOUS_W; REAL_CONTINUOUS_LMUL;
                   REAL_CONTINUOUS_AT_ID];
      ASM_SMT_TAC[rh_pl_rescale; RH_PL_SMUL_APPLY; RH_PL_PRE_SCALE_APPLY; VECTOR_MUL_COMPONENT;
        RH_ACTIVATION_TENT_MASK_PROFILE; rh_momentum_s; RH_MOMENTUM_COORD_DILATION;
          RH_MOMENTUM_SCALE_E_COE]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[LIB_EREAL_LE] THEN
  TRANS_TAC REAL_LE_TRANS `inv(&v) * (rh_low_v a * (&v * (mu * t)))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < &v` THEN
    CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LE_INV_EQ; REAL_LT_IMP_LE]]);;

let RH_ACTIVATION_LOW_TEST_GOOD = prove
 (`!q sa s (S:rh_int_sensors) v mu l rho (V:(real^2)view)
    (J:idx->bool) (lows:idx->rh_low) (spec:num->B->momentum->bool)
    (phi:(idx->int)->B).
        rh_primes_scale q sa s /\ rh_activation_sensors S /\
        FINITE (rh_view_carrier V) /\
        (!i. i IN J ==> rh_low q (rh_view_carrier V) (lows i)) /\
        (!i. i IN J ==> rh_activation_low_sensors_reaches S (lows i) rho) /\
        rh_primes_is_frob v /\ &0 < mu /\
        l IN rh_primes_band_carrier (rh_primes_scale_core s) /\
        abs(log(&v * mu) - log l) <= rho /\
        (!z i f.
           rh_bose_tag integer_ring
             (rh_activation_sensors_bose integer_ring S V) v i
             (rh_signal_c integer_ring (rh_view_carrier V) z) f
           ==> !Q. lib_ereal_lt (lib_ereal (mu * &3 / &4)) (rh_pl_eval f Q)
                   ==> rh_spectral_algebra_pass spec i
                         (phi (RESTRICTION (rh_view_carrier V)
                                 (\e. ring_of_int (integer_mod_ring v) (z e))))
                         Q)
        ==> rh_tag_test_good s (integer_mod_ring v)
              (rh_spectral_algebra_normalize mu spec)
              (ring_of_int (integer_mod_ring v))
              (\x. phi (RESTRICTION (rh_view_carrier V) x)) l V J lows`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_tag_test_good] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_ACTIVATION_LOW_TEST_AVAILABLE THEN
    EXISTS_TAC `S:rh_int_sensors` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:idx`; `P:momentum`; `t:real`] THEN STRIP_TAC THEN
  REWRITE_TAC[RH_SPECTRAL_ALGEBRA_NORMALIZE_PASS; rh_core_test_eval] THEN
  MP_TAC(ISPECL [`S:rh_int_sensors`; `V:(real^2)view`;
                 `q:num`; `v:num`; `mu:real`; `l:real`; `rho:real`;
                 `(lows:idx->rh_low) i`; `P:momentum`; `t:real`]
    RH_ACTIVATION_LOW_TEST_FIRST) THEN
  ASM_SMT_TAC[LIB_EREAL_LT_TRANS; RH_ACTIVATION_LOW_TEST_DILATE_GAP; RH_PRIMES_BAND_POS_OF_MEM;
    rh_primes_scale]);;

let RH_ACTIVATION_LOW_SENSORS_PASS = prove
 (`!(q:num) (sa:num#real) (s:rh_scale) (S:rh_int_sensors)
    (v:num) (mu:real) (l:real) (rho:real) (C:num) (V:(real^2)view)
    (J:idx->bool) (lows:idx->rh_low) (n:num) (y:num->idx->int) (j:num)
    (P:momentum) (A:B ring) (alg:int->B) (spec:num->B->momentum->bool)
    (phi:(idx->int)->B).
        rh_digit_prime q /\ rh_primes_scale q sa s /\ rh_activation_sensors S /\
        FINITE (rh_view_carrier V) /\ FINITE J /\
        (!i. i IN J ==> rh_low q (rh_view_carrier V) (lows i)) /\
        rh_admissible q s C V J lows n y (:int) (:B) /\
        (!i. i IN J ==> rh_activation_low_sensors_reaches S (lows i) rho) /\
        j < n /\ rh_primes_is_frob v /\ rh_primes_scale_m s < v /\
        rh_momentum_s P = lib_ereal mu /\ &0 < mu /\
        l IN rh_primes_band_carrier (rh_primes_scale_core s) /\
        abs(log(&v * mu) - log l) <= rho /\
        rh_spectral_algebra (integer_mod_ring v) (rh_primes_scale_m s)
                            A alg spec /\
        ring_homomorphism
          (product_ring (rh_view_carrier V) (\e. integer_mod_ring v),A) phi /\
        (!c. c IN ring_carrier (integer_mod_ring v)
             ==> phi (RESTRICTION (rh_view_carrier V) (\e. c)) = alg c) /\
        (!z i f.
           rh_bose_tag integer_ring
             (rh_activation_sensors_bose integer_ring S V) v i
             (rh_signal_c integer_ring (rh_view_carrier V) z) f
           ==> !Q. lib_ereal_lt (lib_ereal (mu * &3 / &4)) (rh_pl_eval f Q)
                   ==> rh_spectral_algebra_pass spec i
                         (phi (RESTRICTION (rh_view_carrier V)
                                 (\e. ring_of_int (integer_mod_ring v) (z e))))
                         Q)
        ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
              (phi (RESTRICTION (rh_view_carrier V)
                      (\e. ring_of_int (integer_mod_ring v) (y j e))))
              P`,
  INTRO_TAC "![ph/phi] *" THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_momentum_s (rh_momentum_dilation (inv mu) P) = lib_ereal (&1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_momentum_s; RH_MOMENTUM_COORD_DILATION; REAL_LT_INV_EQ;
     RH_MOMENTUM_SCALE_E_COE; REAL_MUL_LINV];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o el 2 o CONJUNCTS o GEN_REWRITE_RULE I [rh_admissible]) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`integer_mod_ring v`; `A:B ring`; `alg:int->B`;
    `rh_spectral_algebra_normalize mu (spec:num->B->momentum->bool)`;
    `ring_of_int (integer_mod_ring v)`;
    `\x. (ph:(idx->int)->B) (RESTRICTION (rh_view_carrier (V:(real^2)view)) x)`; `l:real`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RH_SPECTRAL_ALGEBRA_NORMALIZE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[rh_tag_test] THEN ASM_SMT_TAC[RH_ACTIVATION_LOW_TEST_CORE_TEST;
        RH_ACTIVATION_LOW_TEST_Q_NE];
      MATCH_MP_TAC RH_ACTIVATION_LOW_TEST_GOOD THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_NORMALIZE_PASS; rh_core_test_eval;
    RH_MOMENTUM_DILATION_INV]);;

