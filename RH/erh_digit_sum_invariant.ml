(* ========================================================================= *)
(* The digit sum invariant, for a general number field K. A tensor is        *)
(* built from low signals, outputs y and a running signal w (initially y);   *)
(* erh_digit_sum_progress at depth j records the low bounds, holdings of     *)
(* the outputs at the anchors of a read frame, widths, the tag condition     *)
(* on w - y and the price ledger (including the hypothetical cost of         *)
(* reading w to precision j); erh_digit_sum_attainable is its existence at   *)
(* a fixed lane count. General version of RH/rh_digit_sum_invariant.ml.      *)
(*                                                                           *)
(*   rh_digit_sum_penalty q D        the penalty (of the K = Q version, at   *)
(*                                   q = erh_digit_prime_q Q)                *)
(*   rh_digit_sum_quota q s D j      the quota (of the K = Q version)        *)
(*   erh_digit_sum_residue Q j n w   the residue, coded                      *)
(*   erh_digit_sum_progress kh Q s H Jq D r j V J lows n y w (:K) (:B)       *)
(*                                   the invariant at depth j                *)
(*   erh_digit_sum_attainable kh Q s H Jq D r n j (:K) (:B)                  *)
(*                                   its existence with n lanes              *)
(*   ERH_DIGIT_SUM_LOG_Q_POS, ERH_DIGIT_SUM_PENALTY_NONNEG                   *)
(*   ERH_DIGIT_SUM_RED_IN, ERH_DIGIT_SUM_LANE_SETTING                        *)
(*   ERH_DIGIT_SUM_PASS_ADD, ERH_DIGIT_SUM_PASS_OF_SUB                       *)
(*   RH_DIGIT_SUM_LOG_CARD_VEC       (of the K = Q version)                  *)
(*                                                                           *)
(* Encoding (RH/erh_comparison_gain.ml, RH/erh_comparison_digit_circuit.ml   *)
(* (tag), RH/erh_digit_sum_estimates.ml, RH/rh_comparison_frame.ml).         *)
(*  - The penalty and the quota depend on the digit prime only through its   *)
(*    rational prime: they are the constants rh_digit_sum_penalty and        *)
(*    rh_digit_sum_quota of RH/rh_digit_sum_invariant.ml at                  *)
(*    q = erh_digit_prime_q Q.                                               *)
(*  - kh, Q, s, the cold prices H over kh and Jq over integer_mod_ring q,    *)
(*    the read frame r (a pair with rh_read_frame r), the views V (labels    *)
(*    rh_view_carrier V), the low signals J:I->bool, lows:I->(A)erh_low;     *)
(*    the outputs y and the running signal w are num->idx->A (lanes          *)
(*    i < n). The widths are erh_digit_sum_output_width and                  *)
(*    erh_digit_sum_acc_width of RH/erh_digit_sum_estimates.ml; that V       *)
(*    holds x at u is rh_view_has V u x; w i - y i is                        *)
(*    \e. ring_sub kh (w i e) (y i e).                                       *)
(*  - The two width conditions (erh_width_le (ring_of_integers kh)) also     *)
(*    carry the typing of y and w (values in O_K on lanes i < n and labels   *)
(*    of V).                                                                 *)
(*  - The residue: the function that sends a label e to the reductions of    *)
(*    the w i e to precision j is coded as in the K = Q version: the group   *)
(*    is rh_resonance_lane_group (q EXP j) n and                             *)
(*    erh_digit_sum_residue Q j n w =                                        *)
(*    \e. rh_resonance_lane_code n (\i. erh_digit_prime_red Q j (w i e)).    *)
(*    The read cost is rh_cold_price_read_cost (integer_mod_ring q) Jq.      *)
(*  - The tag condition is as in erh_full_digit (phantom types K and B of    *)
(*    the spectral algebras).                                                *)
(*  - erh_digit_sum_attainable: the existential quantifiers are as in        *)
(*    erh_unbounded_gain (RH/erh_comparison_gain.ml): the labels are the     *)
(*    FINITE nonempty carrier of V; the index set is a FINITE set            *)
(*    J:idx->bool with lows:idx->(A)erh_low valid on J.                      *)
(*  - RH_DIGIT_SUM_LOG_CARD_VEC (for the coded groups) does not mention K:   *)
(*    it serves here as well.                                                *)
(*  - ERH_DIGIT_SUM_LOG_Q_POS and ERH_DIGIT_SUM_PENALTY_NONNEG assume the    *)
(*    validity of Q (erh_digit_prime kh Q).                                  *)
(*  - ERH_DIGIT_SUM_LANE_SETTING collects, for a valid Q and a read frame   *)
(*    r, the typing facts of the group at depth j read with the three        *)
(*    shares of r: the index set {i | i < 3}, the share sets, the group,     *)
(*    the residue of a signal w whose values on E have bounded width (so     *)
(*    lie in O_K) and the logarithm of the cardinality (as log).             *)
(*  - ERH_DIGIT_SUM_PASS_ADD and ERH_DIGIT_SUM_PASS_OF_SUB are stated for    *)
(*    any core test (erh_core_test kh k A alg Es red ph) over a spectral     *)
(*    algebra and signals with values in O_K on Es.                          *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_comparison_frame.ml";;
needs "RH/erh_digit_sum_estimates.ml";;
needs "RH/rh_read_cost.ml";;
needs "RH/erh_primes_digit_basic.ml";;
needs "RH/erh_comparison_gain.ml";;
needs "RH/rh_resonance_secant_spec.ml";;
needs "Tensor/lib_real_log.ml";;
needs "RH/rh_digit_sum_invariant.ml";;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Residues (penalty and quota: rh_digit_sum_penalty, rh_digit_sum_quota).   *)
(* ------------------------------------------------------------------------- *)

let erh_digit_sum_residue = new_definition
 `erh_digit_sum_residue (Q:(A)erh_digit_prime_data) (j:num) (n:num)
                        (w:num->idx->A) =
    \e:idx. rh_resonance_lane_code n
              (\i. erh_digit_prime_red Q j (w i e))`;;

(* ------------------------------------------------------------------------- *)
(* The invariant and attainability.                                          *)
(* ------------------------------------------------------------------------- *)

let erh_digit_sum_progress = new_definition
 `erh_digit_sum_progress (kh:A ring) (Q:(A)erh_digit_prime_data) (s:rh_scale)
      (H:plane_price)
      (Jq:plane_price_int) (D:num)
      (r:(real^2->bool)#(num->real^2->bool)) (j:num) (V:(real^2)view)
      (J:I->bool) (lows:I->(A)erh_low) (n:num) (y:num->idx->A)
      (w:num->idx->A) (kty:K->bool) (bty:B->bool) <=>
    erh_low_ok V n J lows
      (&j * (&(rh_primes_scale_m s) * (&(rh_primes_scale_b s)) pow 10))
      (&j * (&(rh_primes_scale_m s)) pow D) /\
    (!i u. i < n /\ u IN rh_read_frame_anchors r ==> rh_view_has V u (y i)) /\
    (!i e. i < n /\ e IN rh_view_carrier V
           ==> erh_width_le (ring_of_integers kh) (y i e)
                 (erh_digit_sum_output_width kh Q (rh_primes_scale_m s))) /\
    (!i e. i < n /\ e IN rh_view_carrier V
           ==> erh_width_le (ring_of_integers kh) (w i e)
                 (erh_digit_sum_acc_width kh Q s j)) /\
    (!(k:K ring) (A:B ring) alg spec red ph l.
        rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
        erh_tag_test kh Q s k A alg (rh_view_carrier V) red ph l /\
        erh_tag_test_good s k spec red ph l V J lows
        ==> !i P. i < n /\ P IN rh_aperture_plus /\ P$1 = &1
                  ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
                        (erh_core_test_eval red ph
                           (\e. ring_sub kh (w i e) (y i e)))
                        (rh_momentum_of P)) /\
    &n * rh_digit_sum_quota (erh_digit_prime_q Q) s D j <=
    rh_price_center (integer_mod_ring (erh_digit_prime_q Q)) Jq
      (erh_view_with_final Q V J lows n y) -
    rh_price_center kh H V - erh_charge Q J lows +
    rh_cold_price_read_cost (integer_mod_ring (erh_digit_prime_q Q)) Jq
      (rh_resonance_lane_group (erh_digit_prime_q Q EXP j) n)
      (erh_view_with_final Q V J lows n y) (erh_digit_sum_residue Q j n w)
      (rh_read_frame_f r)`;;

let erh_digit_sum_attainable = new_definition
 `erh_digit_sum_attainable (kh:A ring) (Q:(A)erh_digit_prime_data) (s:rh_scale)
      (H:plane_price)
      (Jq:plane_price_int) (D:num)
      (r:(real^2->bool)#(num->real^2->bool)) (n:num) (j:num)
      (kty:K->bool) (bty:B->bool) <=>
    ?(V:(real^2)view) (J:idx->bool) (lows:idx->(A)erh_low) (y:num->idx->A)
     (w:num->idx->A).
       FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
       FINITE J /\
       (!i. i IN J ==> erh_low kh Q (rh_view_carrier V) (lows i)) /\
       erh_digit_sum_progress kh Q s H Jq D r j V J lows n y w kty bty`;;

(* ------------------------------------------------------------------------- *)
(* Elementary facts.                                                         *)
(* ------------------------------------------------------------------------- *)

let ERH_DIGIT_SUM_LOG_Q_POS = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data).
        erh_digit_prime kh Q ==> &0 < log(&(erh_digit_prime_q Q))`,
  ASM_SMT_TAC[LOG_POS_LT; PRIME_GE_2; ERH_DIGIT_PRIME_PRIME_Q]);;

let ERH_DIGIT_SUM_PENALTY_NONNEG = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) D.
        erh_digit_prime kh Q
        ==> &0 <= rh_digit_sum_penalty (erh_digit_prime_q Q) D`,
  ASM_SMT_TAC[rh_digit_sum_penalty; ERH_DIGIT_SUM_LOG_Q_POS]);;

(* The reduction of an integer of K lies in the residue range.               *)

let ERH_DIGIT_SUM_RED_IN = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) N x.
        erh_digit_prime kh Q /\ x IN ring_carrier(ring_of_integers kh)
        ==> &0 <= erh_digit_prime_red Q N x /\
            erh_digit_prime_red Q N x < &(erh_digit_prime_q Q EXP N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `N:num` o MATCH_MP ERH_DIGIT_PRIME_RED_HOM) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `0 < erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP N`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ERH_DIGIT_PRIME_Q_POS; EXP_LT_0; LT_NZ]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; IN_ELIM_THM]);;

(* The typing facts of a lane group at depth j with three shares: the index  *)
(* set and the share sets of a read frame, the group, the residue of a       *)
(* signal of bounded width on E and the logarithm of the cardinality.        *)

let ERH_DIGIT_SUM_LANE_SETTING = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) j n (w:num->idx->A) h r E.
        erh_digit_prime kh Q /\ rh_read_frame r /\
        (!i e. i < n /\ e IN E
               ==> erh_width_le (ring_of_integers kh) (w i e) h)
        ==> ~(erh_digit_prime_q Q = 0) /\
            ~(erh_digit_prime_q Q EXP j = 0) /\
            FINITE {i:num | i < 3} /\ ~({i:num | i < 3} = {}) /\
            (!i. i IN {i:num | i < 3} ==> FINITE (rh_read_frame_shares r i)) /\
            abelian_group
              (rh_resonance_lane_group (erh_digit_prime_q Q EXP j) n) /\
            FINITE (group_carrier
              (rh_resonance_lane_group (erh_digit_prime_q Q EXP j) n)) /\
            (!e. e IN E
                 ==> erh_digit_sum_residue Q j n w e IN
                     group_carrier
                      (rh_resonance_lane_group
                        (erh_digit_prime_q Q EXP j) n)) /\
            lib_rlog (&(CARD (group_carrier
               (rh_resonance_lane_group (erh_digit_prime_q Q EXP j) n)))) =
            &n * &j * log(&(erh_digit_prime_q Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(erh_digit_prime_q (Q:(A)erh_digit_prime_data) = 0) /\
    ~(erh_digit_prime_q Q EXP j = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ERH_DIGIT_PRIME_Q_POS; EXP_LT_0; LT_NZ]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_read_frame]) THEN
  ASM_SIMP_TAC[RH_DIGIT_SUM_LOG_CARD_VEC; LIB_RLOG_POS; REAL_OF_NUM_LT; LT_NZ;
    RH_RESONANCE_LANE_GROUP; FINITE_NUMSEG_LT; IN_ELIM_THM;
    CONJUNCT1(SPEC_ALL RH_REFLECTION_MIRROR_WORDS); erh_digit_sum_residue;
    GSYM MEMBER_NOT_EMPTY] THEN
  ASM_SMT_TAC[RH_RESONANCE_LANE_CODE_IN; ERH_DIGIT_SUM_RED_IN; erh_width_le]);;

(* Passes of sums and differences of signals with values in O_K: the sum of  *)
(* two signals that pass passes, and a signal passes if another one and      *)
(* their difference pass.                                                    *)

let ERH_DIGIT_SUM_PASS_ADD = prove
 (`!(kh:A ring) (k:K ring) m (A:B ring) alg spec Es red ph i x y P.
        rh_spectral_algebra k m A alg spec /\
        erh_core_test kh k A alg Es red ph /\
        (!e. e IN Es ==> x e IN ring_carrier(ring_of_integers kh)) /\
        (!e. e IN Es ==> y e IN ring_carrier(ring_of_integers kh)) /\
        rh_spectral_algebra_pass spec i (erh_core_test_eval red ph x) P /\
        rh_spectral_algebra_pass spec i (erh_core_test_eval red ph y) P
        ==> rh_spectral_algebra_pass spec i
              (erh_core_test_eval red ph (\e. ring_add kh (x e) (y e))) P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP RH_SPECTRAL_ALGEBRA_AXIOMS) THEN
  MP_TAC(SPEC_ALL ERH_CORE_TEST_EVAL_HOM) THEN
  ASM_SIMP_TAC[RH_SPECTRAL_ALGEBRA_PASS_ADD]);;

let ERH_DIGIT_SUM_PASS_OF_SUB = prove
 (`!(kh:A ring) (k:K ring) m (A:B ring) alg spec Es red ph i x y P.
        rh_spectral_algebra k m A alg spec /\
        erh_core_test kh k A alg Es red ph /\
        (!e. e IN Es ==> x e IN ring_carrier(ring_of_integers kh)) /\
        (!e. e IN Es ==> y e IN ring_carrier(ring_of_integers kh)) /\
        rh_spectral_algebra_pass spec i (erh_core_test_eval red ph x) P /\
        rh_spectral_algebra_pass spec i
          (erh_core_test_eval red ph (\e. ring_sub kh (x e) (y e))) P
        ==> rh_spectral_algebra_pass spec i (erh_core_test_eval red ph y) P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP RH_SPECTRAL_ALGEBRA_AXIOMS) THEN
  MP_TAC(SPEC_ALL ERH_CORE_TEST_EVAL_HOM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "evin") (MP_TAC o CONJUNCT1)) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\e. ring_sub (kh:A ring) ((x:idx->A) e) (y e)`; `y:idx->A`]) THEN
  SUBGOAL_THEN
   `!e. e IN Es
        ==> ring_sub kh ((x:idx->A) e) (y e) IN
            ring_carrier(ring_of_integers kh) /\
            ring_add kh (ring_sub kh (x e) (y e)) (y e) = x e`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS; RING_SUB];
      RING_TAC THEN
      ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
      (\e. ring_add kh (ring_sub kh ((x:idx->A) e) (y e)) (y e)) =
    erh_core_test_eval red ph x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_core_test_eval; ERH_CORE_TEST_PH_CONG];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `erh_core_test_eval (red:A->K) (ph:(idx->K)->B) y =
      ring_sub (A:B ring) (erh_core_test_eval red ph x)
        (erh_core_test_eval red ph (\e. ring_sub kh ((x:idx->A) e) (y e)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[th] THEN MATCH_MP_TAC(RING_RULE
       `a IN ring_carrier (A:B ring) /\ b IN ring_carrier A
        ==> b = ring_sub A (ring_add A a b) a`);
      MATCH_MP_TAC RH_SPECTRAL_ALGEBRA_PASS_SUB THEN
      MAP_EVERY EXISTS_TAC [`k:K ring`; `m:num`; `alg:K->B`] THEN
      ASM_REWRITE_TAC[]]) THEN
  CONJ_TAC THEN USE_THEN "evin" MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;
