(* ========================================================================= *)
(* Frobenius tag certificate of a sensor: a sensor on a Frobenius translate  *)
(* of a signal supplies a tag-one certificate for the signal, with profile   *)
(* the same tent mask rescaled by the prime.                                 *)
(*                                                                           *)
(*   RH_ACTIVATION_SENSORS_HAS_FROB_TAG      the tag certificate             *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_primes_frob.ml,                                    *)
(* RH/rh_activation_sensor_read.ml). The Galois group is trivial, so         *)
(* there is no Galois element (the translate of z is z); the finite place    *)
(* is a prime v, and the Frobenius condition on v is the predicate           *)
(* rh_primes_is_frob v (it includes prime v); the local integers are the     *)
(* integers and the map into them is the identity, so the sensors over       *)
(* them are S itself and the signal is z; the tag certificate is             *)
(* rh_bose_tag integer_ring (rh_activation_sensors_bose integer_ring S V)    *)
(* v 1 (rh_signal_c integer_ring (rh_view_carrier V) z)                      *)
(* (rh_pl_rescale (rh_mask_profile (rh_activation_tent_mask t)) (&v)). The   *)
(* sensors S are valid, rh_activation_sensors S (the signals are             *)
(* integers). The divisibility of x^p - x by p in the signal ring is         *)
(* computed in the product ring and transported by the ring homomorphism     *)
(* rh_signal_c (lemmas RH_ACTIVATION_LOW_FROB_PROD_POW,                      *)
(* _PROD_OF_NUM, _SIGNAL_C_RESTRICTION).                                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_low_local.ml";;
needs "RH/rh_activation_sensor_read.ml";;
needs "RH/rh_pressure_tag_defs.ml";;
needs "RH/rh_primes_frob.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_ACTIVATION_LOW_FROB_PROD_POW = prove
 (`!(Ls:L->bool) (r:A ring) (x:L->A) n.
        ring_pow (product_ring Ls (\l. r)) (RESTRICTION Ls x) n =
        RESTRICTION Ls (\l. ring_pow r (x l) n)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_pow; PRODUCT_RING; RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_ACTIVATION_LOW_FROB_PROD_OF_NUM = prove
 (`!(Ls:L->bool) (r:A ring) n.
        ring_of_num (product_ring Ls (\l. r)) n =
        RESTRICTION Ls (\l. ring_of_num r n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_of_num; PRODUCT_RING; RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_ACTIVATION_LOW_FROB_SIGNAL_C_RESTRICTION = prove
 (`!(r:A ring) (Ls:L->bool) (f:L->A).
        (rh_signal_c r Ls (RESTRICTION Ls f):L->(X->num)->A) =
        rh_signal_c r Ls f`,
  SIMP_TAC[rh_signal_c; RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_ACTIVATION_SENSORS_HAS_FROB_TAG = prove
 (`!(S:rh_int_sensors) (z:idx->int) (t:rh_activation_tent)
    (V:(real^2)view) (v:num).
        rh_activation_sensors S /\ rh_primes_is_frob v /\
        rh_activation_sensors_has S z t
        ==> rh_bose_tag integer_ring
              (rh_activation_sensors_bose integer_ring S V) v 1
              (rh_signal_c integer_ring (rh_view_carrier V) z)
              (rh_pl_rescale (rh_mask_profile (rh_activation_tent_mask t))
                             (&v))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose_l (rh_activation_sensors_bose integer_ring
                  S V) = rh_view_carrier V`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_activation_sensors_bose; rh_view_mask_bose; rh_bose_masks;
                rh_bose_add_taps; rh_bose_add_rows; rh_bose_l; rh_bose_empty;
                rh_bose_label];
    ALL_TAC] THEN
  SUBGOAL_THEN `prime v /\ !x:int. x pow v - x = &v * (@k. x pow v - x = &v * k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `rh_primes_is_frob v` THEN REWRITE_TAC[rh_primes_is_frob] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int` THEN
    CONV_TAC SELECT_CONV THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:int`) THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` (fun th -> EXISTS_TAC `--k:int` THEN
      MP_TAC th)) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(el 3 (CONJUNCTS (SPEC_ALL RH_BOSE_TAG_RULES))) THEN
  EXISTS_TAC `rh_signal_c integer_ring (rh_view_carrier (V:(real^2)view)) (z:idx->int)
              :idx->(idx->num)->int` THEN
  EXISTS_TAC `rh_mask_profile (rh_activation_tent_mask t)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_ACTIVATION_SENSORS_HAS_READ THEN
    ASM_REWRITE_TAC[rh_activation_sensors_over; INTEGER_RING; IN_UNIV];
    ASM_SMT_TAC[rh_bose_signals; RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN; INTEGER_RING];
    ALL_TAC;
    ASM_SMT_TAC[RH_PL_RESCALE_APPLY; REAL_DIV_LMUL; PRIME_IMP_NZ]] THEN
  ASM_REWRITE_TAC[rh_bose_signals] THEN
  ABBREV_TAC `Ls = rh_view_carrier (V:(real^2)view)` THEN
  ABBREV_TAC `Xs = rh_bose_x (rh_activation_sensors_bose integer_ring
                     S V)` THEN
  MP_TAC(ISPECL [`integer_ring`; `Ls:idx->bool`; `Xs:idx->bool`] RH_SIGNAL_C) THEN
  DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM RH_ACTIVATION_LOW_FROB_SIGNAL_C_RESTRICTION] THEN
  ABBREV_TAC `kk = RESTRICTION Ls (\l. @k. (z:idx->int) l pow v - z l = &v * k)` THEN
  SUBGOAL_THEN `kk IN ring_carrier (product_ring Ls (\l:idx. integer_ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "kk" THEN
    REWRITE_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT; INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_OF_NUM];
    ASM_SMT_TAC[RING_SUB; RING_POW; RING_HOMOMORPHISM_IN_CARRIER; PRODUCT_RING;
      RESTRICTION_IN_CARTESIAN_PRODUCT; INTEGER_RING];
    EXISTS_TAC `rh_signal_c integer_ring Ls kk:idx->(idx->num)->int` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
      GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th); GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
      RING_POW; RING_OF_NUM; PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT; INTEGER_RING;
        IN_UNIV]) THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[ring_sub; RH_ACTIVATION_LOW_FROB_PROD_POW;
                RH_ACTIVATION_LOW_FROB_PROD_OF_NUM; PRODUCT_RING; INTEGER_RING;
                INTEGER_RING_POW; INTEGER_RING_OF_NUM] THEN
    EXPAND_TAC "kk" THEN ASM_SMT_TAC[RESTRICTION_EXTENSION; RESTRICTION]]);;
