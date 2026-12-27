(* ========================================================================= *)
(* Full digit circuits and the digit theorem specification                   *)
(* rh_has_digit_circuits (a full circuit for each digit and aperture         *)
(* profile, for every large lane count, uniformly in a constant C).          *)
(*                                                                           *)
(*   rh_full_digit q kh H Jq C s j Fp V J lows n ob z (:K) (:B)              *)
(*                               a full digit circuit                        *)
(*   rh_has_digit_circuits q sa kh H Jq (:K) (:B)                            *)
(*                               the digit theorem specification             *)
(*   RH_FULL_DIGIT_MONO          rh_full_digit is monotone in C              *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_comparison_gain.ml,                                *)
(* RH/rh_comparison_tag_test.ml, RH/rh_comparison_saturation.ml,             *)
(* RH/rh_read_certificates.ml).                                              *)
(*  - As in RH/rh_comparison_gain.ml: the digit prime q, the scale s, the    *)
(*    digit j (j IN rh_digit s in the lemmas), the cold prices H over the    *)
(*    model kh:A ring of Q and Jq over the integers modulo q, views V with   *)
(*    label set rh_view_carrier V, the index set J:I->bool of the low        *)
(*    signals lows:I->rh_low; the observable is ob and the profile is Fp     *)
(*    (o and F are HOL constants), and the tagged signal z is of type        *)
(*    num->idx->int (lanes i < n, labels of V).                              *)
(*  - The second conjunct of rh_full_digit, the width bound on z: that the   *)
(*    digit j is low is rh_digit_low s j, and the bound has                  *)
(*    log(rh_digit_big_r s j) pow C (rh_digit_big_r s j >= 1 for digits).    *)
(*  - The conjunct on the tag tests is as in rh_admissible                   *)
(*    (RH/rh_comparison_gain.ml; phantom types K of the field and B of the   *)
(*    carrier of the spectral algebras); it is stated for the P with         *)
(*    P IN rh_aperture_plus /\ P$1 = &1 and the momentum rh_momentum_of P.   *)
(*  - The conjunct with rh_view_knows is rh_view_knows W q                   *)
(*    (ring_additive_group (integer_mod_ring (q EXP N))) x                   *)
(*    (rh_profile_fun Fp), as in RH/rh_clock_job_peel.ml; x is the           *)
(*    difference z i e - rh_digit_prime_beta q j * ob i e, reduced by        *)
(*    rh_digit_prime_red q (rh_primes_scale_n s).                            *)
(*  - rh_has_digit_circuits: the labels and the index set are as in          *)
(*    rh_unbounded_gain of RH/rh_comparison_gain.ml (labels: the FINITE      *)
(*    nonempty carrier of V; index set: a FINITE set J:idx->bool with        *)
(*    lows:idx->rh_low valid on J); an aperture profile is                   *)
(*    rh_aperture_profile (rh_profile_fun Fp); for all large lane counts is  *)
(*    explicit (?N. !n. N <= n ==> ...).                                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_comparison_saturation.ml";;
needs "RH/rh_comparison_tag_test.ml";;
needs "RH/rh_comparison_gain.ml";;
needs "RH/rh_read_certificates.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_full_digit = new_definition
 `rh_full_digit (q:num) (kh:A ring) (H:plane_price)
                (Jq:plane_price_int) (C:num)
                (s:rh_scale) (j:num) (Fp:rh_profile) (V:(real^2)view)
                (J:I->bool) (lows:I->rh_low) (n:num)
                (ob:num->idx->int) (z:num->idx->int)
                (kty:K->bool) (bty:B->bool) <=>
    rh_low_ok V n J lows
      (&(rh_primes_scale_m s) * (&(rh_primes_scale_b s)) pow 10)
      ((&(rh_primes_scale_m s)) pow C) /\
    (!i e. i < n /\ e IN rh_view_carrier V
           ==> rh_width_le (z i e)
                 (&j * rh_digit_prime_c q +
                  (if rh_digit_low s j then &(rh_primes_scale_m s) else &1) *
                  log(rh_digit_big_r s j) pow C)) /\
    (!(k:K ring) (A:B ring) alg spec red ph l.
        rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
        rh_tag_test q s k A alg (rh_view_carrier V) red ph l /\
        rh_tag_test_good s k spec red ph l V J lows
        ==> !i P. i < n /\ P IN rh_aperture_plus /\ P$1 = &1
                  ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
                        (rh_core_test_eval red ph (z i)) (rh_momentum_of P)) /\
    rh_price_center kh H V + rh_charge q J lows <=
    rh_price_center (integer_mod_ring q) Jq (rh_view_with_lows q V J lows) +
    &n * (&C / rh_digit_big_r s j) /\
    (!i. i < n
         ==> rh_view_knows (rh_view_with_lows q V J lows) q
               (ring_additive_group
                  (integer_mod_ring (q EXP rh_primes_scale_n s)))
               (\e. rh_digit_prime_red q (rh_primes_scale_n s)
                      (z i e - rh_digit_prime_beta q j * ob i e))
               (rh_profile_fun Fp)) /\
    rh_saturation q Jq C s j Fp (rh_view_with_lows q V J lows) n ob`;;

let rh_has_digit_circuits = new_definition
 `rh_has_digit_circuits (q:num) (sa:num#real) (kh:A ring)
                        (H:plane_price)
                        (Jq:plane_price_int)
                        (kty:K->bool) (bty:B->bool) <=>
    ?C:num.
      rh_primes_scale_large q sa
        (\s. !j Fp. j IN rh_digit s /\ rh_aperture_profile (rh_profile_fun Fp)
                   ==> ?N:num. !n. N <= n
                         ==> ?(V:(real^2)view) (J:idx->bool) (lows:idx->rh_low)
                              (ob:num->idx->int) (z:num->idx->int).
                               FINITE (rh_view_carrier V) /\
                               ~(rh_view_carrier V = {}) /\
                               FINITE J /\
                               (!i. i IN J
                                    ==> rh_low q (rh_view_carrier V) (lows i)) /\
                               rh_full_digit q kh H Jq C s j Fp V J lows n ob z
                                             kty bty)`;;

let RH_FULL_DIGIT_MONO = prove
 (`!q sa (kh:A ring) H Jq C C' s j Fp V (J:I->bool) lows n ob z
    (kty:K->bool) (bty:B->bool).
        rh_primes_scale q sa s /\ j IN rh_digit s /\
        rh_full_digit q kh H Jq C s j Fp V J lows n ob z kty bty /\ C <= C'
        ==> rh_full_digit q kh H Jq C' s j Fp V J lows n ob z kty bty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_full_digit] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < rh_digit_big_r s j` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_DIGIT_BIG_R_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_LOW_OK_MONO; REAL_POW_MONO; RH_PRIMES_SCALE_M_POS];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `e:idx`]) THEN
    ASM_REWRITE_TAC[rh_width_le] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    ASM_SMT_TAC[REAL_EXP_MONO_LE; REAL_LE_LADD; REAL_LE_LMUL; REAL_POW_MONO;
      RH_DIGIT_ONE_LE_LOG_BIG_R];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `a <= b + c ==> c <= d ==> a <= b + d`)) THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_POS; REAL_LE_DIV2_EQ; REAL_OF_NUM_LE];
    ASM_SIMP_TAC[RH_SATURATION_MONO]]);;
