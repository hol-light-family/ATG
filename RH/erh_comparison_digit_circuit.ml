(* ========================================================================= *)
(* Full digit circuits for a general number field K, and the digit theorem   *)
(* specification erh_has_digit_circuits (a full circuit for each digit and   *)
(* aperture profile, for every large lane count, uniformly in a constant     *)
(* C). General version of RH/rh_comparison_digit_circuit.ml.                 *)
(*                                                                           *)
(*   erh_full_digit kh Q H Jq C s j Fp V J lows n ob z (:K) (:B)             *)
(*                               a full digit circuit                        *)
(*   erh_has_digit_circuits kh Q sa H Jq (:K) (:B)                           *)
(*                               the digit theorem specification             *)
(*   ERH_FULL_DIGIT_MONO         erh_full_digit is monotone in C             *)
(*                                                                           *)
(* Encoding (RH/erh_comparison_tag_test.ml,                                  *)
(* RH/erh_comparison_saturation.ml, RH/rh_read_certificates.ml; otherwise    *)
(* as in RH/rh_comparison_digit_circuit.ml).                                 *)
(*  - The number field K is kh:A ring, the digit prime is                    *)
(*    Q:(A)erh_digit_prime_data with erh_digit_prime kh Q where needed       *)
(*    (with erh_digit_prime_q Q, erh_digit_prime_c kh Q,                     *)
(*    erh_digit_prime_red Q, erh_digit_prime_beta Q of                       *)
(*    RH/erh_primes_digit_defs.ml), the scale is s, the digit is j           *)
(*    (j IN rh_digit s in the lemmas), the cold prices are H over kh and Jq  *)
(*    over the integers modulo erh_digit_prime_q Q, the views V have the     *)
(*    label set rh_view_carrier V, the index set of the low signals          *)
(*    lows:I->(A)erh_low is J:I->bool, the observable is ob and the profile  *)
(*    is Fp (o and F are HOL constants), and the tagged signal z is of type  *)
(*    num->idx->A (lanes i < n, labels of V).                                *)
(*  - The second conjunct of erh_full_digit, the width bound on z: that the  *)
(*    digit j is low is rh_digit_low s j, and the bound has                  *)
(*    log(rh_digit_big_r s j) pow C (rh_digit_big_r s j >= 1 for digits);    *)
(*    erh_width_le (ring_of_integers kh) also says that z has values in O_K  *)
(*    on the lanes i < n and the labels of V. The next conjunct says the     *)
(*    same of ob (without a width bound).                                    *)
(*  - The conjunct on the tag tests is as in erh_admissible                  *)
(*    (RH/erh_comparison_gain.ml; phantom types K of the field and B of      *)
(*    the carrier of the spectral algebras); it is stated for the P with     *)
(*    P IN rh_aperture_plus /\ P$1 = &1 and the momentum rh_momentum_of P.   *)
(*  - The conjunct with rh_view_knows is rh_view_knows W q                   *)
(*    (ring_additive_group (integer_mod_ring (q EXP N))) x                   *)
(*    (rh_profile_fun Fp), as for K = Q; x is the difference                 *)
(*    ring_sub kh (z i e) (ring_mul kh (erh_digit_prime_beta Q j) (ob i e))  *)
(*    in O_K, reduced by erh_digit_prime_red Q (rh_primes_scale_n s).        *)
(*  - erh_has_digit_circuits: the labels and the index set are as in         *)
(*    erh_unbounded_gain of RH/erh_comparison_gain.ml (labels: the FINITE    *)
(*    nonempty carrier of V; index set: a FINITE set J:idx->bool with        *)
(*    lows:idx->(A)erh_low valid on J); an aperture profile is               *)
(*    rh_aperture_profile (rh_profile_fun Fp); for all large lane counts is  *)
(*    explicit (?N. !n. N <= n ==> ...).                                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_comparison_tag_test.ml";;
needs "RH/erh_comparison_saturation.ml";;
needs "RH/rh_read_certificates.ml";;
needs "Tensor/rh_price_view_cost.ml";;
needs "RH/erh_primes_digit_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let erh_full_digit = new_definition
 `erh_full_digit (kh:A ring) (Q:(A)erh_digit_prime_data)
                 (H:plane_price)
                 (Jq:plane_price_int) (C:num)
                 (s:rh_scale) (j:num) (Fp:rh_profile) (V:(real^2)view)
                 (J:I->bool) (lows:I->(A)erh_low) (n:num)
                 (ob:num->idx->A) (z:num->idx->A)
                 (kty:K->bool) (bty:B->bool) <=>
    erh_low_ok V n J lows
      (&(rh_primes_scale_m s) * (&(rh_primes_scale_b s)) pow 10)
      ((&(rh_primes_scale_m s)) pow C) /\
    (!i e. i < n /\ e IN rh_view_carrier V
           ==> erh_width_le (ring_of_integers kh) (z i e)
                 (&j * erh_digit_prime_c kh Q +
                  (if rh_digit_low s j then &(rh_primes_scale_m s) else &1) *
                  log(rh_digit_big_r s j) pow C)) /\
    (!i e. i < n /\ e IN rh_view_carrier V
           ==> ob i e IN ring_carrier(ring_of_integers kh)) /\
    (!(k:K ring) (A:B ring) alg spec red ph l.
        rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
        erh_tag_test kh Q s k A alg (rh_view_carrier V) red ph l /\
        erh_tag_test_good s k spec red ph l V J lows
        ==> !i P. i < n /\ P IN rh_aperture_plus /\ P$1 = &1
                  ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
                        (erh_core_test_eval red ph (z i))
                        (rh_momentum_of P)) /\
    rh_price_center kh H V + erh_charge Q J lows <=
    rh_price_center (integer_mod_ring (erh_digit_prime_q Q)) Jq
      (erh_view_with_lows Q V J lows) +
    &n * (&C / rh_digit_big_r s j) /\
    (!i. i < n
         ==> rh_view_knows (erh_view_with_lows Q V J lows)
               (erh_digit_prime_q Q)
               (ring_additive_group
                  (integer_mod_ring
                     (erh_digit_prime_q Q EXP rh_primes_scale_n s)))
               (\e. erh_digit_prime_red Q (rh_primes_scale_n s)
                      (ring_sub kh (z i e)
                         (ring_mul kh (erh_digit_prime_beta Q j) (ob i e))))
               (rh_profile_fun Fp)) /\
    erh_saturation Q Jq C s j Fp (erh_view_with_lows Q V J lows) n ob`;;

let erh_has_digit_circuits = new_definition
 `erh_has_digit_circuits (kh:A ring) (Q:(A)erh_digit_prime_data) (sa:num#real)
                         (H:plane_price)
                         (Jq:plane_price_int)
                         (kty:K->bool) (bty:B->bool) <=>
    ?C:num.
      rh_primes_scale_large (erh_digit_prime_q Q) sa
        (\s. !j Fp. j IN rh_digit s /\ rh_aperture_profile (rh_profile_fun Fp)
                   ==> ?N:num. !n. N <= n
                         ==> ?(V:(real^2)view) (J:idx->bool)
                              (lows:idx->(A)erh_low)
                              (ob:num->idx->A) (z:num->idx->A).
                               FINITE (rh_view_carrier V) /\
                               ~(rh_view_carrier V = {}) /\
                               FINITE J /\
                               (!i. i IN J
                                    ==> erh_low kh Q (rh_view_carrier V)
                                                (lows i)) /\
                               erh_full_digit kh Q H Jq C s j Fp V J lows n
                                              ob z kty bty)`;;

let ERH_FULL_DIGIT_MONO = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) sa H Jq C C' s j Fp V
    (J:I->bool) lows n ob z
    (kty:K->bool) (bty:B->bool).
        rh_primes_scale (erh_digit_prime_q Q) sa s /\ j IN rh_digit s /\
        erh_full_digit kh Q H Jq C s j Fp V J lows n ob z kty bty /\ C <= C'
        ==> erh_full_digit kh Q H Jq C' s j Fp V J lows n ob z kty bty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_full_digit] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < rh_digit_big_r s j` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_DIGIT_BIG_R_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ERH_LOW_OK_MONO; REAL_POW_MONO; RH_PRIMES_SCALE_M_POS];
    ASM_SMT_TAC[ERH_WIDTH_LE_MONO; REAL_LE_LADD; REAL_LE_LMUL;
      REAL_POW_MONO; RH_DIGIT_ONE_LE_LOG_BIG_R];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `a <= b + c ==> c <= d ==> a <= b + d`)) THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_POS; REAL_LE_DIV2_EQ; REAL_OF_NUM_LE];
    ASM_SIMP_TAC[ERH_SATURATION_MONO]]);;
