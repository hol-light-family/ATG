(* ========================================================================= *)
(* The digit sum invariant. A tensor is built from low signals, outputs y    *)
(* and a running signal w (initially y); rh_digit_sum_progress at depth j    *)
(* records the low bounds, holdings of the outputs at the anchors of a read  *)
(* frame, widths, the tag condition on w - y and the price ledger            *)
(* (including the hypothetical cost of reading w to precision j);            *)
(* rh_digit_sum_attainable is its existence at a fixed lane count.           *)
(*                                                                           *)
(*   rh_digit_sum_penalty q D        the penalty                             *)
(*   rh_digit_sum_quota q s D j      the quota                               *)
(*   rh_digit_sum_residue q j n w    the residue, coded                      *)
(*   rh_digit_sum_progress q s kh H Jq D r j V J lows n y w (:K) (:B)        *)
(*                                   the invariant at depth j                *)
(*   rh_digit_sum_attainable q s kh H Jq D r n j (:K) (:B)                   *)
(*                                   its existence with n lanes              *)
(*   RH_DIGIT_SUM_LOG_Q_POS, RH_DIGIT_SUM_PENALTY_NONNEG,                    *)
(*   RH_DIGIT_SUM_LOG_CARD_VEC, RH_DIGIT_SUM_LANE_SETTING                    *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_comparison_gain.ml,                                *)
(* RH/rh_comparison_digit_circuit.ml (tag), RH/rh_digit_sum_estimates.ml,    *)
(* RH/rh_comparison_frame.ml).                                               *)
(*  - q, s, the cold prices H over kh:A ring and Jq over                     *)
(*    integer_mod_ring q, the read frame r (a pair with rh_read_frame r),    *)
(*    the views V (labels rh_view_carrier V), the low signals J:I->bool,     *)
(*    lows:I->rh_low; the outputs y and the running signal w are             *)
(*    num->idx->int (lanes i < n). The extra digits, the credit and the      *)
(*    widths are rh_digit_sum_extra, rh_digit_sum_credit,                    *)
(*    rh_digit_sum_output_width and rh_digit_sum_acc_width of                *)
(*    RH/rh_digit_sum_estimates.ml; that V holds x at u is                   *)
(*    rh_view_has V u x; w i - y i is \e. w i e - y i e.                     *)
(*  - The residue: the function that sends a label e to the reductions of    *)
(*    the w i e to precision j is coded: the group is                        *)
(*    rh_resonance_lane_group (q EXP j) n and rh_digit_sum_residue q j n w = *)
(*    \e. rh_resonance_lane_code n (\i. rh_digit_prime_red q j (w i e)).     *)
(*    The read cost is rh_cold_price_read_cost (integer_mod_ring q) Jq.      *)
(*  - The tag condition is as in rh_full_digit (phantom types K and B of     *)
(*    the spectral algebras).                                                *)
(*  - rh_digit_sum_attainable: the existential quantifiers are as in         *)
(*    rh_unbounded_gain (RH/rh_comparison_gain.ml): the labels are the       *)
(*    FINITE nonempty carrier of V; the index set is a FINITE set            *)
(*    J:idx->bool with lows:idx->rh_low valid on J.                          *)
(*  - RH_DIGIT_SUM_LOG_CARD_VEC is stated for the coded group (Z/q^j)^n      *)
(*    (rh_resonance_lane_group (q EXP j) n, for q nonzero, the condition of  *)
(*    RH_RESONANCE_LANE_GROUP), with the logarithm of the cardinality as     *)
(*    lib_rlog of the CARD of the carrier.                                   *)
(*  - RH_DIGIT_SUM_LOG_Q_POS and RH_DIGIT_SUM_PENALTY_NONNEG assume          *)
(*    rh_digit_prime q.                                                      *)
(*  - RH_DIGIT_SUM_LANE_SETTING collects, for rh_digit_prime q and a read    *)
(*    frame r, the typing facts of the group at depth j read with the three  *)
(*    shares of r: the index set {i | i < 3}, the share sets, the group,     *)
(*    the residue and the logarithm of the cardinality (as log).             *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "RH/rh_comparison_frame.ml";;
needs "RH/rh_digit_sum_estimates.ml";;
needs "RH/rh_primes_digit_basic.ml";;
needs "RH/rh_read_cost.ml";;
needs "RH/rh_resonance_secant_spec.ml";;
needs "Tensor/lib_real_log.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Penalty, quota and residues.                                              *)
(* ------------------------------------------------------------------------- *)

let rh_digit_sum_penalty = new_definition
 `rh_digit_sum_penalty (q:num) (D:num) = &2 * &D + log(&q)`;;

let rh_digit_sum_quota = new_definition
 `rh_digit_sum_quota (q:num) (s:rh_scale) (D:num) (j:num) =
    (&j + &(rh_digit_sum_extra (rh_primes_scale_m s)) / &100) *
    rh_aperture_mass * log(&q) -
    rh_digit_sum_credit (rh_primes_scale_n s) j * rh_digit_sum_penalty q D`;;

let rh_digit_sum_residue = new_definition
 `rh_digit_sum_residue (q:num) (j:num) (n:num) (w:num->idx->int) =
    \e:idx. rh_resonance_lane_code n (\i. rh_digit_prime_red q j (w i e))`;;

(* ------------------------------------------------------------------------- *)
(* The invariant and attainability.                                          *)
(* ------------------------------------------------------------------------- *)

let rh_digit_sum_progress = new_definition
 `rh_digit_sum_progress (q:num) (s:rh_scale) (kh:A ring)
      (H:plane_price)
      (Jq:plane_price_int) (D:num)
      (r:(real^2->bool)#(num->real^2->bool)) (j:num) (V:(real^2)view)
      (J:I->bool) (lows:I->rh_low) (n:num) (y:num->idx->int)
      (w:num->idx->int) (kty:K->bool) (bty:B->bool) <=>
    rh_low_ok V n J lows
      (&j * (&(rh_primes_scale_m s) * (&(rh_primes_scale_b s)) pow 10))
      (&j * (&(rh_primes_scale_m s)) pow D) /\
    (!i u. i < n /\ u IN rh_read_frame_anchors r ==> rh_view_has V u (y i)) /\
    (!i e. i < n /\ e IN rh_view_carrier V
           ==> rh_width_le (y i e)
                 (rh_digit_sum_output_width q (rh_primes_scale_m s))) /\
    (!i e. i < n /\ e IN rh_view_carrier V
           ==> rh_width_le (w i e) (rh_digit_sum_acc_width q s j)) /\
    (!(k:K ring) (A:B ring) alg spec red ph l.
        rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
        rh_tag_test q s k A alg (rh_view_carrier V) red ph l /\
        rh_tag_test_good s k spec red ph l V J lows
        ==> !i P. i < n /\ P IN rh_aperture_plus /\ P$1 = &1
                  ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
                        (rh_core_test_eval red ph (\e. w i e - y i e))
                        (rh_momentum_of P)) /\
    &n * rh_digit_sum_quota q s D j <=
    rh_price_center (integer_mod_ring q) Jq (rh_view_with_final q V J lows n y) -
    rh_price_center kh H V - rh_charge q J lows +
    rh_cold_price_read_cost (integer_mod_ring q) Jq
      (rh_resonance_lane_group (q EXP j) n)
      (rh_view_with_final q V J lows n y) (rh_digit_sum_residue q j n w)
      (rh_read_frame_f r)`;;

let rh_digit_sum_attainable = new_definition
 `rh_digit_sum_attainable (q:num) (s:rh_scale) (kh:A ring)
      (H:plane_price)
      (Jq:plane_price_int) (D:num)
      (r:(real^2->bool)#(num->real^2->bool)) (n:num) (j:num)
      (kty:K->bool) (bty:B->bool) <=>
    ?(V:(real^2)view) (J:idx->bool) (lows:idx->rh_low) (y:num->idx->int)
     (w:num->idx->int).
       FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
       FINITE J /\
       (!i. i IN J ==> rh_low q (rh_view_carrier V) (lows i)) /\
       rh_digit_sum_progress q s kh H Jq D r j V J lows n y w kty bty`;;

(* ------------------------------------------------------------------------- *)
(* Elementary facts.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_DIGIT_SUM_LOG_Q_POS = prove
 (`!q. rh_digit_prime q ==> &0 < log(&q)`,
  ASM_SMT_TAC[RH_DIGIT_PRIME; LOG_POS_LT; PRIME_GE_2]);;

let RH_DIGIT_SUM_PENALTY_NONNEG = prove
 (`!q D. rh_digit_prime q ==> &0 <= rh_digit_sum_penalty q D`,
  ASM_SMT_TAC[rh_digit_sum_penalty; RH_DIGIT_SUM_LOG_Q_POS]);;

let RH_DIGIT_SUM_LOG_CARD_VEC = prove
 (`!q j n. ~(q = 0)
           ==> lib_rlog (&(CARD (group_carrier
                                  (rh_resonance_lane_group (q EXP j) n)))) =
               &n * (&j * lib_rlog (&q))`,
  ASM_SMT_TAC[EXP_EQ_0; RH_RESONANCE_LANE_GROUP_FINITE; REAL_OF_NUM_POW;
    LIB_RLOG_POW]);;

(* The typing facts of a lane group at depth j with three shares: the index  *)
(* set and the share sets of a read frame, the group, the residue of a       *)
(* signal and the logarithm of the cardinality.                              *)

let RH_DIGIT_SUM_LANE_SETTING = prove
 (`!q j n (w:num->idx->int) r.
        rh_digit_prime q /\ rh_read_frame r
        ==> ~(q = 0) /\ ~(q EXP j = 0) /\
            FINITE {i:num | i < 3} /\ ~({i:num | i < 3} = {}) /\
            (!i. i IN {i:num | i < 3} ==> FINITE (rh_read_frame_shares r i)) /\
            abelian_group (rh_resonance_lane_group (q EXP j) n) /\
            FINITE (group_carrier (rh_resonance_lane_group (q EXP j) n)) /\
            (!e. rh_digit_sum_residue q j n w e IN
                 group_carrier (rh_resonance_lane_group (q EXP j) n)) /\
            lib_rlog (&(CARD (group_carrier
                               (rh_resonance_lane_group (q EXP j) n)))) =
            &n * &j * log(&q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(q EXP j = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_DIGIT_PRIME_Q_POS; EXP_LT_0; LT_NZ]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_read_frame]) THEN
  ASM_SIMP_TAC[RH_DIGIT_SUM_LOG_CARD_VEC; LIB_RLOG_POS; REAL_OF_NUM_LT; LT_NZ;
    RH_RESONANCE_LANE_GROUP; FINITE_NUMSEG_LT; IN_ELIM_THM;
    CONJUNCT1(SPEC_ALL RH_REFLECTION_MIRROR_WORDS); rh_digit_sum_residue;
    rh_digit_prime_red; RH_RESONANCE_LANE_CODE_IN; INT_REM_POS; INT_LT_REM;
    INT_OF_NUM_EQ; INT_OF_NUM_LT; GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_TAC THEN EXISTS_TAC `0` THEN ARITH_TAC);;
