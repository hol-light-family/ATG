(* ========================================================================= *)
(* Applying job results to seed packets. After the bit decomposition and     *)
(* pad preparation all job inputs exist; for one packet and one lane, the    *)
(* job results (one job per bit), scaled and summed over bits, give a packet *)
(* correction whose subtraction zeroes the scaled packet in tag tests near   *)
(* horizontal momentum 1 (job correctness plus the bank property), with the  *)
(* width and peel guarantees, at any later state                             *)
(* (RH_CLOCK_UPGRADE_BATCH_CORRECT).                                         *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_clock_job_success.ml,                              *)
(* RH/rh_clock_bits_statement.ml, RH/rh_clock_upgrade_sizing.ml,             *)
(* RH/rh_resonance_seed_bank.ml, RH/rh_comparison_tag_test.ml).              *)
(*  - A digit prime is q, a scale s:rh_scale, a digit j IN rh_digit s; the   *)
(*    data of the digit prime are rh_digit_prime_beta q,                     *)
(*    rh_digit_prime_red q (rh_primes_scale_n s), rh_digit_prime_c q,        *)
(*    rh_digit_prime_quot_pow q.                                             *)
(*  - rh_clock_upgrade_correct q s j B V J lows w z (:K) (:B) has three      *)
(*    conditions: the width of z at the labels of V; the peel guarantee,     *)
(*    with the additive group of the integers modulo q^N (as in              *)
(*    RH/rh_clock_job_peel.ml); the passes for all tag tests (red, ph, l)    *)
(*    with rh_tag_test q s k A alg (rh_view_carrier V) red ph l and          *)
(*    rh_tag_test_good s k spec red ph l V J lows, over spectral algebras on *)
(*    the phantom types K (field) and B (carrier). The low index set         *)
(*    J:I->bool is explicit.                                                 *)
(*  - The inputs of a batch form the record type rh_clock_upgrade_batch      *)
(*    (constructor rh_clock_upgrade_batch_mk B base bank o bits: the size    *)
(*    parameter B, the base state view, the seed bank record, the output     *)
(*    signal o and the bits record); the predicate                           *)
(*    rh_clock_upgrade_batch q s C n b (:K) (:B) (:H) (:L) collects the      *)
(*    conditions: the size conditions (rh_clock_upgrade_size), the base is a *)
(*    state (rh_birth_state), the bank is valid                              *)
(*    (rh_resonance_seed_bank_valid at the phantoms K, B) and the bits       *)
(*    (rh_clock_bits at the clock parameters of the batch and the phantom    *)
(*    price types H, L).                                                     *)
(*  - The clock parameters, the start state, eta, the jobs, the lows pulled  *)
(*    back along f, the base labels, the factor u and the combination of the *)
(*    job results r are rh_clock_upgrade_batch_p q s b, _start b,            *)
(*    _eta q s b, _job b a j k, _lows b f, _back f, _u q s b j,              *)
(*    _combine q s b j r; the multiplier of the jobs is                      *)
(*    rh_clock_upgrade_batch_gamma q s b (rh_digit_prime_beta q at the       *)
(*    parameter r of the clock parameters). Labels of the start state are    *)
(*    pair codes (rh_view_prod base fresh), with first component ixfst. A    *)
(*    later state is Tv with rh_birth_state Tv, reached by f with            *)
(*    rh_birth_hom (start) Tv f; the job results are r:idx->idx->int         *)
(*    (label, bit).                                                          *)
(*  - Typing lemmas: RH_CLOCK_UPGRADE_BATCH_START (the start view is a       *)
(*    state), _JOB (the jobs are jobs).                                      *)
(*  - Lemmas for packet correctness:                                         *)
(*    RH_CLOCK_UPGRADE_PACKET_PASS_ADD, _PASS_SUB, _PASS_SMUL, _PASS_ISUM    *)
(*    (passes of evaluations of sums, differences and scalar multiples),     *)
(*    _BETA_TAG_NE (the tag of a power of q does not vanish) and             *)
(*    _RED_COMBINE (the reduction of a combined job result).                 *)
(*  - The theorems RH_CLOCK_UPGRADE_BATCH_START to _CORRECT (except          *)
(*    _BASE_LE) assume rh_digit_prime q, rh_primes_scale q sa s and the      *)
(*    batch predicate.                                                       *)
(*                                                                           *)
(* Priority: prioritize_real (widths); integers are typed.                   *)
(* ========================================================================= *)
(* Pruned for this repository: 36 of the 37 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_clock_bits_statement.ml";;
needs "RH/rh_clock_job_success.ml";;
needs "RH/rh_clock_upgrade_sizing.ml";;
needs "RH/rh_comparison_tag_test.ml";;
needs "RH/rh_resonance_seed_bank.ml";;
needs "RH/rh_primes_digit_residue.ml";;
needs "Tensor/rh_price_view_basic.ml";;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The packet correction contract.                                           *)
(* ------------------------------------------------------------------------- *)

let rh_clock_upgrade_correct = new_definition
 `rh_clock_upgrade_correct (q:num) (s:rh_scale) (j:num) (bsz:num)
      (V:(real^2)view) (J:I->bool) (lows:I->rh_low) (w:idx->int) (z:idx->int)
      (kty:K->bool) (bty:B->bool) <=>
    (!e. e IN rh_view_carrier V
         ==> rh_width_le (z e) (&j * rh_digit_prime_c q - &bsz)) /\
    rh_view_knows (rh_view_with_lows q V J lows) q
      (ring_additive_group (integer_mod_ring (q EXP rh_primes_scale_n s)))
      (\e. rh_digit_prime_red q (rh_primes_scale_n s) (z e))
      (\P:real^2. max (P$1) (&0)) /\
    (!(k:K ring) (A:B ring) alg spec red ph l P.
        rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
        rh_tag_test q s k A alg (rh_view_carrier V) red ph l /\
        rh_tag_test_good s k spec red ph l V J lows /\
        rh_momentum_clock_horiz P
        ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
              (rh_core_test_eval red ph
                 (\e. rh_digit_prime_beta q j * w e - z e)) P)`;;

(* ------------------------------------------------------------------------- *)
(* Inputs for a batch of jobs.                                               *)
(* ------------------------------------------------------------------------- *)

let rh_clock_upgrade_batch_INDUCT,rh_clock_upgrade_batch_RECURSION =
  define_type
 "rh_clock_upgrade_batch =
    rh_clock_upgrade_batch_mk num ((real^2)view) rh_resonance_seed_bank
                              (num->idx->int) rh_clock_bits";;

let rh_clock_upgrade_batch_sz = define
 `rh_clock_upgrade_batch_sz (rh_clock_upgrade_batch_mk sz base bank out bits) =
  sz`;;

let rh_clock_upgrade_batch_base = define
 `rh_clock_upgrade_batch_base
    (rh_clock_upgrade_batch_mk sz base bank out bits) = base`;;

let rh_clock_upgrade_batch_bank = define
 `rh_clock_upgrade_batch_bank
    (rh_clock_upgrade_batch_mk sz base bank out bits) = bank`;;

let rh_clock_upgrade_batch_o = define
 `rh_clock_upgrade_batch_o (rh_clock_upgrade_batch_mk sz base bank out bits) =
  out`;;

let rh_clock_upgrade_batch_bits = define
 `rh_clock_upgrade_batch_bits
    (rh_clock_upgrade_batch_mk sz base bank out bits) = bits`;;

let rh_clock_upgrade_batch_p = new_definition
 `rh_clock_upgrade_batch_p (q:num) (s:rh_scale) (b:rh_clock_upgrade_batch) =
    rh_clock_upgrade_size_params q s (rh_clock_upgrade_batch_sz b)
      (rh_resonance_seed_bank_big_m (rh_clock_upgrade_batch_bank b))`;;

let rh_clock_upgrade_batch = new_definition
 `rh_clock_upgrade_batch (q:num) (s:rh_scale) (C:num) (n:num)
      (b:rh_clock_upgrade_batch) (kty:K->bool) (bty:B->bool) (hty:H->bool)
      (lty:L->bool) <=>
    rh_clock_upgrade_size q s C (rh_clock_upgrade_batch_sz b) /\
    rh_birth_state (rh_clock_upgrade_batch_base b) /\
    rh_resonance_seed_bank_valid n (rh_clock_upgrade_batch_bank b) q
      (rh_primes_scale_m s) C (rh_clock_upgrade_batch_base b)
      (rh_clock_upgrade_batch_o b) kty bty /\
    rh_clock_bits q (rh_clock_upgrade_batch_p q s b) C (rh_primes_scale_b s)
      (rh_clock_upgrade_batch_base b) n
      (rh_resonance_seed_bank_big_x (rh_clock_upgrade_batch_bank b))
      (rh_resonance_seed_bank_x (rh_clock_upgrade_batch_bank b))
      (rh_resonance_seed_bank_ux (rh_clock_upgrade_batch_bank b))
      (rh_clock_upgrade_batch_bits b) hty lty`;;

let RH_CLOCK_UPGRADE_PACKET_HEAD_IS s th =
  try fst(dest_const(fst(strip_comb(concl th)))) = s with Failure _ -> false;;

let RH_CLOCK_UPGRADE_PACKET_UNFOLD_TAC =
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_upgrade_batch] o
    check (RH_CLOCK_UPGRADE_PACKET_HEAD_IS "rh_clock_upgrade_batch")) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_clock_bits] o
    check (RH_CLOCK_UPGRADE_PACKET_HEAD_IS "rh_clock_bits")) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_resonance_seed_bank_valid] o
    check (RH_CLOCK_UPGRADE_PACKET_HEAD_IS "rh_resonance_seed_bank_valid")) THEN
  REWRITE_TAC[rh_resonance_seed_bank_valid_at; rh_resonance_seed_bank] THEN
  STRIP_TAC;;

let RH_CLOCK_UPGRADE_COORD_AXIS = prove
 (`!P. rh_momentum_coord P rh_axis = rh_momentum_s P`,
  GEN_TAC THEN REWRITE_TAC[rh_momentum_s; rh_axis] THEN AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; BASIS_COMPONENT; VECTOR_2; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* Start state, jobs.                                                        *)
(* ------------------------------------------------------------------------- *)

let rh_clock_upgrade_batch_start = new_definition
 `rh_clock_upgrade_batch_start (b:rh_clock_upgrade_batch) =
    rh_view_prod (rh_clock_upgrade_batch_base b)
                 (rh_clock_bits_fresh (rh_clock_upgrade_batch_bits b))`;;

let RH_CLOCK_UPGRADE_BATCH_START = prove
 (`!q sa s C n (b:rh_clock_upgrade_batch) (kty:K->bool) (bty:B->bool)
    (hty:H->bool) (lty:L->bool).
        rh_digit_prime q /\ rh_primes_scale q sa s /\
        rh_clock_upgrade_batch q s C n b kty bty hty lty
        ==> rh_birth_state (rh_clock_upgrade_batch_start b)`,
  REPEAT STRIP_TAC THEN RH_CLOCK_UPGRADE_PACKET_UNFOLD_TAC THEN
  ASM_SMT_TAC[rh_birth_state; rh_clock_upgrade_batch_start; RH_VIEW_REL_PROD;
    TR_BASIC_IXPROD_EQ_EMPTY; TR_BASIC_FINITE_IXPROD]);;

let rh_clock_upgrade_batch_eta = new_definition
 `rh_clock_upgrade_batch_eta (q:num) (s:rh_scale) (b:rh_clock_upgrade_batch) =
    &(rh_clock_params_r (rh_clock_upgrade_batch_p q s b)) * rh_digit_prime_c q`;;

let rh_clock_upgrade_batch_gamma = new_definition
 `rh_clock_upgrade_batch_gamma (q:num) (s:rh_scale)
                               (b:rh_clock_upgrade_batch) =
    rh_digit_prime_beta q (rh_clock_params_r (rh_clock_upgrade_batch_p q s b))`;;

let rh_clock_upgrade_batch_job = new_definition
 `rh_clock_upgrade_batch_job (b:rh_clock_upgrade_batch) (a:idx) (j:num)
                             (k:idx) =
    let bank = rh_clock_upgrade_batch_bank b
    and bits = rh_clock_upgrade_batch_bits b in
    rh_clock_job_mk
      (rh_clock_pitch_mk
         (rh_resonance_seed_bank_ix bank (rh_resonance_seed_bank_key bank a))
         (rh_resonance_seed_bank_iy bank a) (rh_resonance_seed_bank_iw bank a)
         (rh_resonance_seed_bank_ux bank (rh_resonance_seed_bank_key bank a))
         (rh_resonance_seed_bank_uy bank a))
      (\e. rh_resonance_seed_bank_y bank a j (ixfst e))
      (rh_clock_bits_bit bits (rh_resonance_seed_bank_key bank a) j k)
      (rh_clock_bits_pad bits (rh_resonance_seed_bank_key bank a) j k)`;;

let RH_CLOCK_UPGRADE_BATCH_JOB = prove
 (`!q sa s C n (b:rh_clock_upgrade_batch) a j k (kty:K->bool) (bty:B->bool)
    (hty:H->bool) (lty:L->bool).
        rh_digit_prime q /\ rh_primes_scale q sa s /\
        rh_clock_upgrade_batch q s C n b kty bty hty lty /\
        a IN rh_resonance_seed_bank_big_w (rh_clock_upgrade_batch_bank b) /\
        j < n /\ k IN rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b)
        ==> rh_clock_job (rh_clock_upgrade_batch_p q s b)
              (rh_view_carrier (rh_clock_upgrade_batch_start b))
              (rh_clock_upgrade_batch_job b a j k)`,
  (REPEAT STRIP_TAC THEN RH_CLOCK_UPGRADE_PACKET_UNFOLD_TAC) THEN
  (REWRITE_TAC[rh_clock_job; rh_clock_upgrade_batch_job] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[rh_clock_job_pitch; rh_clock_job_bit; rh_clock_pitch; rh_clock_pitch_ix;
    rh_clock_pitch_iy; rh_clock_pitch_iw; rh_clock_pitch_ux; rh_clock_pitch_uy;
    rh_clock_upgrade_batch_p; rh_clock_upgrade_size_params; rh_clock_params_q;
    rh_clock_params_big_m; rh_clock_params_z; rh_clock_params_m; rh_clock_upgrade_batch_start;
    RH_VIEW_REL_PROD]) THEN
  ASM_SMT_TAC[rh_resonance_seed_bank_split_z]);;

let RH_CLOCK_UPGRADE_PACKET_CENTER_FST = prove
 (`!V W:(real^2)view.
        rh_view_le
          (rh_view_comap (rh_view_carrier (rh_view_center (rh_view_prod V W)))
             (rh_view_center V) ixfst)
          (rh_view_center (rh_view_prod V W))`,
  ASM_SMT_TAC[rh_view_le; RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER; RH_VIEW_REL_PROD]);;

let RH_CLOCK_UPGRADE_BATCH_HELD = prove
 (`!q sa s C n (b:rh_clock_upgrade_batch) a j k (kty:K->bool) (bty:B->bool)
    (hty:H->bool) (lty:L->bool).
        rh_digit_prime q /\ rh_primes_scale q sa s /\
        rh_clock_upgrade_batch q s C n b kty bty hty lty /\
        a IN rh_resonance_seed_bank_big_w (rh_clock_upgrade_batch_bank b) /\
        j < n /\ k IN rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b)
        ==> rh_clock_job_held (rh_clock_upgrade_batch_p q s b)
              (rh_clock_upgrade_batch_gamma q s b)
              (rh_clock_upgrade_batch_job b a j k)
              (rh_clock_upgrade_batch_start b)`,
  (REPEAT STRIP_TAC THEN RH_CLOCK_UPGRADE_PACKET_UNFOLD_TAC) THEN
  (SUBGOAL_THEN `rh_resonance_seed_bank_key (rh_clock_upgrade_batch_bank b) a IN
                rh_resonance_seed_bank_big_x (rh_clock_upgrade_batch_bank b)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  (REWRITE_TAC[rh_clock_job_held; rh_clock_upgrade_batch_job] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[rh_clock_job_pitch; rh_clock_job_y; rh_clock_pitch_ux;
              rh_clock_pitch_uy; rh_clock_upgrade_batch_start]) THEN
  (CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_HOLDS_ON_PULL THEN
    ASM_SMT_TAC[RH_CLOCK_UPGRADE_PACKET_CENTER_FST];
    ALL_TAC]) THEN
  (REWRITE_TAC[rh_clock_letters; IN_INSERT; IN_UNION; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_clock_job_letter; rh_clock_job_low; rh_clock_job_bit;
                  rh_clock_job_pad] THEN
  TRY(MATCH_MP_TAC RH_VIEW_HOLDS_ON_MAP2) THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RH_VIEW_HOLDS_ON_MAP THEN ASM_SIMP_TAC[ETA_AX]));;

let RH_CLOCK_UPGRADE_BATCH_SMALL = prove
 (`!q sa s C n (b:rh_clock_upgrade_batch) a j k (kty:K->bool) (bty:B->bool)
    (hty:H->bool) (lty:L->bool).
        rh_digit_prime q /\ rh_primes_scale q sa s /\
        rh_clock_upgrade_batch q s C n b kty bty hty lty /\
        a IN rh_resonance_seed_bank_big_w (rh_clock_upgrade_batch_bank b) /\
        j < n /\ k IN rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b)
        ==> rh_clock_job_small (rh_clock_upgrade_batch_p q s b)
              (rh_clock_upgrade_batch_gamma q s b)
              (rh_clock_upgrade_batch_job b a j k)
              (rh_view_carrier (rh_clock_upgrade_batch_start b))
              (rh_clock_upgrade_batch_eta q s b)`,
  (REPEAT STRIP_TAC THEN RH_CLOCK_UPGRADE_PACKET_UNFOLD_TAC) THEN
    (SUBGOAL_THEN `rh_resonance_seed_bank_key (rh_clock_upgrade_batch_bank b) a IN
                rh_resonance_seed_bank_big_x (rh_clock_upgrade_batch_bank b)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_upgrade_size])) THEN
    (SUBGOAL_THEN `rh_clock_params_big_b (rh_clock_upgrade_batch_p q s b) =
                rh_clock_upgrade_batch_sz b` ASSUME_TAC THENL
   [REWRITE_TAC[rh_clock_upgrade_batch_p; rh_clock_upgrade_size_params;
                rh_clock_params_big_b]; ALL_TAC]) THEN
    (SUBGOAL_THEN `&1 <= &(rh_clock_upgrade_batch_sz b)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC]) THEN
    (REWRITE_TAC[rh_clock_job_small; rh_clock_upgrade_batch_job] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[rh_clock_job_y; rh_clock_upgrade_batch_start; RH_VIEW_REL_PROD]) THEN
    (SUBGOAL_THEN `&(rh_clock_upgrade_batch_sz b) pow 2 <= &(rh_clock_upgrade_batch_sz b) pow 3`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC]) THEN
    (CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR; RH_WIDTH_LE_MONO];
    ALL_TAC]) THEN
    (REWRITE_TAC[rh_clock_letters; IN_INSERT; IN_UNION; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_clock_job_letter; rh_clock_job_low; rh_clock_job_bit; rh_clock_job_pad;
    rh_clock_letter_cost; REAL_MUL_LZERO; REAL_ADD_RID; REAL_MUL_LID]) THENL
   [(SUBGOAL_THEN
   `rh_clock_bits_bit (rh_clock_upgrade_batch_bits b)
      (rh_resonance_seed_bank_key (rh_clock_upgrade_batch_bank b) a) j k e = &0 \/
    rh_clock_bits_bit (rh_clock_upgrade_batch_bits b)
      (rh_resonance_seed_bank_key (rh_clock_upgrade_batch_bank b) a) j k e = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ASM_REWRITE_TAC[RH_WIDTH_LE_ZERO];
    ASM_SMT_TAC[RH_WIDTH_LE_MONO; RH_WIDTH_LE_ONE; REAL_POW_LE]]);
    (SUBGOAL_THEN
   `rh_clock_bits_ix (rh_resonance_seed_bank_key (rh_clock_upgrade_batch_bank b) a)
       j k j' IN
    rh_clock_bits_idx (rh_resonance_seed_bank_big_x (rh_clock_upgrade_batch_bank b))
      n (rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b))
      (rh_clock_upgrade_batch_p q s b)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_bits_idx; rh_clock_bits_ix; TR_BASIC_IN_IXPROD; TR_BASIC_IN_IXNUMS];
    ALL_TAC]) THEN
    (MATCH_MP_TAC RH_WIDTH_LE_MONO THEN
  EXISTS_TAC `&(rh_clock_params_big_b (rh_clock_upgrade_batch_p q s b)) pow 2 +
              &(rh_clock_params_r (rh_clock_upgrade_batch_p q s b)) *
              rh_digit_prime_c q` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[rh_clock_upgrade_batch_gamma];
    ASM_REWRITE_TAC[rh_clock_upgrade_batch_eta] THEN ASM_REAL_ARITH_TAC]);
    (MATCH_MP_TAC RH_WIDTH_LE_MONO THEN
  EXISTS_TAC `&(rh_clock_params_big_b (rh_clock_upgrade_batch_p q s b)) pow 2` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_REWRITE_TAC[]])]);;

(* ------------------------------------------------------------------------- *)
(* Later states: lows pulled back, base labels.                              *)
(* ------------------------------------------------------------------------- *)

let rh_clock_upgrade_batch_lows = new_definition
 `rh_clock_upgrade_batch_lows (b:rh_clock_upgrade_batch) (f:idx->idx) =
    \kk:idx.
       rh_low_comap (rh_clock_bits_low (rh_clock_upgrade_batch_bits b) kk) f`;;

let rh_clock_upgrade_batch_back = new_definition
 `rh_clock_upgrade_batch_back (f:idx->idx) = \e:idx. ixfst (f e)`;;

let RH_CLOCK_UPGRADE_BATCH_BASE_LE = prove
 (`!(b:rh_clock_upgrade_batch) Tv f.
        rh_birth_hom (rh_clock_upgrade_batch_start b) Tv f
        ==> rh_view_le
              (rh_view_comap (rh_view_carrier Tv) (rh_clock_upgrade_batch_base b)
                             (rh_clock_upgrade_batch_back f))
              (rh_view_center Tv)`,
  REWRITE_TAC[rh_birth_hom; rh_clock_upgrade_batch_start;
              rh_clock_upgrade_batch_back; rh_view_le; RH_VIEW_REL_COMAP;
              RH_VIEW_REL_CENTER; RH_VIEW_REL_PROD] THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Combining the job results.                                                *)
(* ------------------------------------------------------------------------- *)

let rh_clock_upgrade_batch_u = new_definition
 `rh_clock_upgrade_batch_u (q:num) (s:rh_scale) (b:rh_clock_upgrade_batch)
                           (j:num) =
    rh_digit_prime_quot_pow q j
      (rh_clock_params_r (rh_clock_upgrade_batch_p q s b))
      (rh_clock_params_d (rh_clock_upgrade_batch_p q s b))`;;

let rh_clock_upgrade_batch_combine = new_definition
 `rh_clock_upgrade_batch_combine (q:num) (s:rh_scale)
                                 (b:rh_clock_upgrade_batch) (j:num)
                                 (r:idx->int) =
    rh_clock_upgrade_batch_u q s b j *
    isum (rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b))
         (\k. rh_clock_bits_c (rh_clock_upgrade_batch_bits b) k * r k)`;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas for packet correctness: passes of evaluations of sums,   *)
(* differences and scalar multiples, the nonvanishing of the tag of a power  *)
(* of q, and the reduction of a combined job result.                         *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_UPGRADE_PACKET_EVAL_CONGR = prove
 (`!(k:K ring) (A:B ring) alg Es red ph x y.
        rh_core_test k A alg Es red ph /\ (!e. e IN Es ==> x e = y e)
        ==> rh_core_test_eval red ph x = rh_core_test_eval red ph y`,
  REWRITE_TAC[rh_core_test; rh_core_test_eval] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let RH_CLOCK_UPGRADE_PACKET_SPEC_HOM = prove
 (`!(k:K ring) m (A:B ring) alg spec.
        rh_spectral_algebra k m A alg spec
        ==> field k /\ ring_homomorphism (k,A) alg`,
  SIMP_TAC[rh_spectral_algebra]);;

let RH_CLOCK_UPGRADE_PACKET_PASS_ADD = prove
 (`!(k:K ring) m (A:B ring) alg spec Es red ph i x y P.
        rh_spectral_algebra k m A alg spec /\
        rh_core_test k A alg Es red ph /\
        rh_spectral_algebra_pass spec i (rh_core_test_eval red ph x) P /\
        rh_spectral_algebra_pass spec i (rh_core_test_eval red ph y) P
        ==> rh_spectral_algebra_pass spec i
              (rh_core_test_eval red ph (\e. x e + y e)) P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_UPGRADE_PACKET_SPEC_HOM) THEN
  ASM_SIMP_TAC[RH_CORE_TEST_EVAL_HOM; RH_SPECTRAL_ALGEBRA_PASS_ADD]);;

let RH_CLOCK_UPGRADE_PACKET_PASS_SMUL = prove
 (`!(k:K ring) m (A:B ring) alg spec Es red ph i c x P.
        rh_spectral_algebra k m A alg spec /\
        rh_core_test k A alg Es red ph /\
        rh_spectral_algebra_pass spec i (rh_core_test_eval red ph x) P
        ==> rh_spectral_algebra_pass spec i
              (rh_core_test_eval red ph (\e. c * x e)) P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_UPGRADE_PACKET_SPEC_HOM) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_CORE_TEST_EVAL_SMUL th]) THEN
  MATCH_MP_TAC RH_SPECTRAL_ALGEBRA_PASS_SMUL THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `m:num`] THEN ASM_SIMP_TAC[RH_CORE_TEST_EVAL_HOM] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rh_core_test]) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP RH_CORE_TEST_RED) THEN
  ASM_SIMP_TAC[]);;

let RH_CLOCK_UPGRADE_PACKET_PASS_SUB = prove
 (`!(k:K ring) m (A:B ring) alg spec Es red ph i x y P.
        rh_spectral_algebra k m A alg spec /\
        rh_core_test k A alg Es red ph /\
        rh_spectral_algebra_pass spec i (rh_core_test_eval red ph x) P /\
        rh_spectral_algebra_pass spec i (rh_core_test_eval red ph y) P
        ==> rh_spectral_algebra_pass spec i
              (rh_core_test_eval red ph (\e. x e - y e)) P`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\e:idx. (x:idx->int) e - y e) = (\e. x e + (\e. --(&1) * y e) e)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_CLOCK_UPGRADE_PACKET_PASS_ADD; RH_CLOCK_UPGRADE_PACKET_PASS_SMUL]);;

let RH_CLOCK_UPGRADE_PACKET_PASS_ISUM = prove
 (`!(k:K ring) m (A:B ring) alg spec Es red ph i (s:C->bool) g P.
        rh_spectral_algebra k m A alg spec /\
        rh_core_test k A alg Es red ph /\ FINITE s /\
        (!t. t IN s
             ==> rh_spectral_algebra_pass spec i
                   (rh_core_test_eval red ph (g t)) P)
        ==> rh_spectral_algebra_pass spec i
              (rh_core_test_eval red ph (\e. isum s (\t. g t e))) P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 2 DISCH_TAC THEN
  SPEC_TAC(`s:C->bool`,`s:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[ISUM_CLAUSES] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_CORE_TEST_EVAL_CONST th]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_UPGRADE_PACKET_SPEC_HOM) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rh_core_test]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; INTEGER_RING; RH_SPECTRAL_ALGEBRA_PASS_ZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FORALL_IN_INSERT; ISUM_CLAUSES; RH_CLOCK_UPGRADE_PACKET_PASS_ADD; ETA_AX]);;

let RH_CLOCK_UPGRADE_PACKET_BETA_TAG_NE = prove
 (`!(k:K ring) red q r.
        field k /\ ring_homomorphism (integer_ring,k) red /\
        ~(ring_of_num k q = ring_0 k)
        ==> ~(red (rh_digit_prime_beta q r) = ring_0 k)`,
  ASM_SMT_TAC[rh_digit_prime_beta; INTEGER_RING_POW; RING_HOMOMORPHISM_POW;
    RING_HOMOMORPHISM_RING_OF_NUM; INTEGER_RING_OF_NUM; INTEGRAL_DOMAIN_POW_EQ_0;
    FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM]);;

let RH_CLOCK_UPGRADE_PACKET_DIGIT_PRIME = prove
 (`!q. rh_digit_prime q
       ==> prime q /\
           (!N. ring_homomorphism (integer_ring,integer_mod_ring (q EXP N))
                                  (rh_digit_prime_red q N))`,
  SIMP_TAC[rh_digit_prime]);;

let RH_CLOCK_UPGRADE_PACKET_RED_COMBINE = prove
 (`!(R:A ring) red (s:C->bool) u c x.
        ring_homomorphism (integer_ring,R) red /\ FINITE s
        ==> red (u * isum s (\k. c k * x k)) =
            ring_mul R (red u)
              (ring_sum R s (\k. ring_mul R (red (c k)) (red (x k))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `u * isum s (\k. c k * x k) =
    ring_mul integer_ring u
      (ring_sum integer_ring s (\k:C. ring_mul integer_ring (c k) (x k)))`
  SUBST1_TAC THENL [REWRITE_TAC[INTEGER_RING; INTEGER_RING_SUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUM_MUL; INTEGER_RING; IN_UNIV]);;

let RH_CLOCK_UPGRADE_PACKET_P_FIELDS = prove
 (`!q s b. rh_clock_params_q (rh_clock_upgrade_batch_p q s b) = q /\
           rh_clock_params_m (rh_clock_upgrade_batch_p q s b) =
           rh_primes_scale_m s /\
           rh_clock_params_big_b (rh_clock_upgrade_batch_p q s b) =
           rh_clock_upgrade_batch_sz b`,
  REWRITE_TAC[rh_clock_upgrade_batch_p; rh_clock_upgrade_size_params;
              rh_clock_params_q; rh_clock_params_m; rh_clock_params_big_b]);;

let RH_CLOCK_UPGRADE_PACKET_HAS_CONST s th =
  can (find_term (fun t -> is_const t && fst(dest_const t) = s)) (concl th);;

let RH_CLOCK_UPGRADE_PACKET_PASS_TAC th =
  MATCH_MP_TAC th THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `rh_primes_scale_m s`; `A:B ring`; `alg:K->B`;
    `rh_view_carrier (Tv:(real^2)view)`] THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]);;

let RH_CLOCK_UPGRADE_BATCH_CORRECT = prove
 (`!q sa s C n (b:rh_clock_upgrade_batch) j a jj Tv f (r:idx->idx->int)
    (kty:K->bool) (bty:B->bool) (hty:H->bool) (lty:L->bool).
        rh_digit_prime q /\ rh_primes_scale q sa s /\
        rh_clock_upgrade_batch q s C n b kty bty hty lty /\
        j IN rh_digit s /\ ~rh_digit_low s j /\
        a IN rh_resonance_seed_bank_big_w (rh_clock_upgrade_batch_bank b) /\
        jj < n /\
        rh_birth_state Tv /\ rh_birth_hom (rh_clock_upgrade_batch_start b) Tv f /\
        (!k. k IN rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b)
             ==> rh_clock_job_success (rh_clock_upgrade_batch_p q s b)
                   (rh_clock_upgrade_batch_gamma q s b)
                   (rh_clock_job_comap f (rh_clock_upgrade_batch_job b a jj k))
                   Tv (rh_clock_upgrade_batch_eta q s b) (\e. r e k) kty bty)
        ==> rh_clock_upgrade_correct q s j (rh_clock_upgrade_batch_sz b) Tv
              (rh_clock_bits_idx
                 (rh_resonance_seed_bank_big_x (rh_clock_upgrade_batch_bank b))
                 n (rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b))
                 (rh_clock_upgrade_batch_p q s b))
              (rh_clock_upgrade_batch_lows b f)
              (\e. rh_resonance_seed_bank_w (rh_clock_upgrade_batch_bank b) a jj
                     (rh_clock_upgrade_batch_back f e))
              (\e. rh_clock_upgrade_batch_combine q s b j (r e))
              kty bty`,
(REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_job_success; rh_clock_upgrade_batch_eta] THEN
  REPEAT STRIP_TAC THEN RH_CLOCK_UPGRADE_PACKET_UNFOLD_TAC) THEN
(SUBGOAL_THEN `rh_resonance_seed_bank_key (rh_clock_upgrade_batch_bank b) a IN
                rh_resonance_seed_bank_big_x (rh_clock_upgrade_batch_bank b)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
(SUBGOAL_THEN `!x. x IN rh_view_carrier (Tv:(real^2)view) ==>
     (f:idx->idx) x IN ixprod (rh_view_carrier (rh_clock_upgrade_batch_base b))
                   (rh_view_carrier (rh_clock_bits_fresh (rh_clock_upgrade_batch_bits b)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_birth_hom; rh_clock_upgrade_batch_start; RH_VIEW_REL_PROD]; ALL_TAC]) THEN
(FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_UPGRADE_PACKET_DIGIT_PRIME)) THEN
(SUBGOAL_THEN `FINITE (rh_clock_bits_idx (rh_resonance_seed_bank_big_x (rh_clock_upgrade_batch_bank b))
                  n (rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b))
                  (rh_clock_upgrade_batch_p q s b))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_clock_bits_idx; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS]; ALL_TAC]) THEN
(REWRITE_TAC[rh_clock_upgrade_correct] THEN REPEAT CONJ_TAC) THENL
[(X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[rh_clock_upgrade_batch_combine; rh_clock_upgrade_batch_u] THEN
  MATCH_MP_TAC RH_WIDTH_LE_MONO THEN
  EXISTS_TAC `(&j * rh_digit_prime_c q -
               &(rh_clock_params_d (rh_clock_upgrade_batch_p q s b)) *
               (&(rh_clock_params_r (rh_clock_upgrade_batch_p q s b)) *
                rh_digit_prime_c q) +
               (&(rh_clock_params_d (rh_clock_upgrade_batch_p q s b)) + &1) *
               rh_digit_prime_cc q) +
              ((&(rh_clock_params_big_b (rh_clock_upgrade_batch_p q s b)) pow 2 +
                rh_clock_job_width_goal (rh_clock_upgrade_batch_p q s b)
                  (&(rh_clock_params_r (rh_clock_upgrade_batch_p q s b)) *
                   rh_digit_prime_c q)) +
               &(rh_clock_params_big_b (rh_clock_upgrade_batch_p q s b)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_DIGIT_PRIME_WIDTH_QUOT_POW; RH_WIDTH_LE_SUM_OF_CARD; RH_WIDTH_LE_MUL;
     RH_CLOCK_UPGRADE_PACKET_P_FIELDS; REAL_OF_NUM_POW; RH_CLOCK_UPGRADE_SIZE_BITS_LE_EXP];
    ASM_SMT_TAC[rh_clock_upgrade_batch_p; RH_CLOCK_UPGRADE_SIZE_WIDTH_PACKET]]);
(MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
  EXISTS_TAC `\e. ring_mul (integer_mod_ring (q EXP rh_primes_scale_n s))
      (rh_digit_prime_red q (rh_primes_scale_n s) (rh_clock_upgrade_batch_u q s b j))
      (group_sum (ring_additive_group (integer_mod_ring (q EXP rh_primes_scale_n s)))
         (rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b))
         (\kk. ring_mul (integer_mod_ring (q EXP rh_primes_scale_n s))
                 (rh_digit_prime_red q (rh_primes_scale_n s)
                    (rh_clock_bits_c (rh_clock_upgrade_batch_bits b) kk))
                 (rh_digit_prime_red q (rh_primes_scale_n s)
                    ((r:idx->idx->int) e kk))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; rh_clock_upgrade_batch_combine] THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RH_CLOCK_UPGRADE_PACKET_RED_COMBINE THEN ASM_REWRITE_TAC[]]) THEN
(MATCH_MP_TAC RH_VIEW_KNOWS_CONST_MUL THEN
  ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; EXP_EQ_0; PRIME_IMP_NZ]) THEN
(CONJ_TAC THENL
   [REWRITE_TAC[rh_digit_prime_red; INTEGER_MOD_RING_CARRIER_REM]; ALL_TAC] THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_SUM THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP] THEN
  X_GEN_TAC `kk:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_CONST_MUL THEN
  ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; EXP_EQ_0; PRIME_IMP_NZ] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_digit_prime_red; INTEGER_MOD_RING_CARRIER_REM]; ALL_TAC]) THEN
(FIRST_ASSUM(MP_TAC o SPEC `kk:idx` o
    check (RH_CLOCK_UPGRADE_PACKET_HAS_CONST "rh_clock_job_peel")) THEN
  REWRITE_TAC[ASSUME `kk IN rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b)`] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[rh_clock_job_peel; RH_CLOCK_UPGRADE_PACKET_P_FIELDS] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`rh_primes_scale_n s`; `rh_digit_prime_red q (rh_primes_scale_n s)`;
    `rh_view_with_lows q (Tv:(real^2)view)
       (rh_clock_bits_idx
          (rh_resonance_seed_bank_big_x (rh_clock_upgrade_batch_bank b))
          n (rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b))
          (rh_clock_upgrade_batch_p q s b))
       (rh_clock_upgrade_batch_lows b f)`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC) THEN
(CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_CENTER_MONO THEN REWRITE_TAC[RH_VIEW_LE_WITH_LOWS];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[rh_clock_job_comap; rh_clock_job_pad; rh_clock_upgrade_batch_job] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[rh_clock_job_pad] THEN
  SUBGOAL_THEN `vector[rh_clock_params_v (rh_clock_upgrade_batch_p q s b); &0]:real^2 =
                rh_clock_params_v (rh_clock_upgrade_batch_p q s b) % rh_axis`
  SUBST1_TAC THENL
   [SIMP_TAC[rh_axis; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT] THEN
    REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC RH_VIEW_HOLDS_PULL THEN
  EXISTS_TAC `rh_view_center (rh_view_with_lows q
     (rh_view_prod (rh_clock_upgrade_batch_base b)
                   (rh_clock_bits_fresh (rh_clock_upgrade_batch_bits b)))
     (rh_clock_bits_idx
        (rh_resonance_seed_bank_big_x (rh_clock_upgrade_batch_bank b))
        n (rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b))
        (rh_clock_upgrade_batch_p q s b))
     (rh_clock_bits_low (rh_clock_upgrade_batch_bits b)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_HAS_HOLDS; RH_CLOCK_UPGRADE_PACKET_P_FIELDS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_VIEW_CENTER_WITH_LOWS; RH_VIEW_COMAP_WITH_LOWS; RH_VIEW_REL_WITH_LOWS;
    RH_VIEW_REL_CENTER; rh_clock_upgrade_batch_lows] THEN
  MATCH_MP_TAC RH_VIEW_WITH_LOWS_MONO THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `rh_birth_hom (rh_clock_upgrade_batch_start b) Tv f` THEN
  SIMP_TAC[rh_birth_hom; rh_clock_upgrade_batch_start]);
(REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_tag_test]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_tag_test_good]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_UPGRADE_PACKET_SPEC_HOM) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rh_core_test])) THEN
(SUBGOAL_THEN `!e. e IN rh_view_carrier (Tv:(real^2)view)
                    ==> rh_clock_upgrade_batch_back f e IN
                        rh_view_carrier (rh_clock_upgrade_batch_base b)`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_clock_upgrade_batch_back] THEN ASM_SMT_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR];
    ALL_TAC]) THEN
(SUBGOAL_THEN
   `rh_core_test (k:K ring) (A:B ring) (alg:K->B)
      (rh_view_carrier (rh_clock_upgrade_batch_base b)) (red:int->K)
      (rh_core_test_project (ph:(idx->K)->B) (rh_clock_upgrade_batch_back f)) /\
    rh_core_test_available k (spec:num->B->momentum->bool) (rh_primes_scale_m s)
      (rh_core_test_project ph (rh_clock_upgrade_batch_back f))
      (rh_clock_upgrade_batch_base b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CORE_TEST_PROJECT; RH_CORE_TEST_AVAILABLE_PROJECT;
      RH_CLOCK_UPGRADE_BATCH_BASE_LE];
    ALL_TAC]) THEN
(SUBGOAL_THEN `~((red:int->K) (rh_clock_upgrade_batch_gamma q s b) = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_upgrade_batch_gamma; RH_CLOCK_UPGRADE_PACKET_BETA_TAG_NE];
    ALL_TAC]) THEN
(SUBGOAL_THEN `&1 / &(rh_primes_scale_b s) <= l /\ l <= &(rh_primes_scale_b s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_scale; rh_primes_regular_l; IN_REAL_INTERVAL];
    ALL_TAC]) THEN
(FIRST_ASSUM(MP_TAC o SPEC `l:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC)) THEN
(SUBGOAL_THEN
   `!kk. kk IN rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b)
         ==> (!P. rh_clock_sector_endpoint
                    (rh_resonance_seed_bank_iw (rh_clock_upgrade_batch_bank b) a) P
                  ==> rh_spectral_algebra_pass (spec:num->B->momentum->bool)
                        (rh_primes_scale_m s)
                        (rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
                           (\e. rh_clock_upgrade_batch_gamma q s b pow
                                rh_clock_params_d (rh_clock_upgrade_batch_p q s b) *
                                (rh_clock_bits_bit (rh_clock_upgrade_batch_bits b)
                                   (rh_resonance_seed_bank_key
                                      (rh_clock_upgrade_batch_bank b) a)
                                   jj kk (f e) *
                                 rh_resonance_seed_bank_y
                                   (rh_clock_upgrade_batch_bank b) a jj
                                   (ixfst (f e))) -
                                r e kk)) P) /\
             (!P. rh_momentum_clock_horiz P /\
                  ~rh_clock_sector_endpoint
                     (rh_resonance_seed_bank_iw (rh_clock_upgrade_batch_bank b) a) P
                  ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
                        (rh_core_test_eval red ph (\e. r e kk)) P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `kk:idx` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `kk:idx` o
      check (RH_CLOCK_UPGRADE_PACKET_HAS_CONST "rh_clock_job_peel")) THEN
    REWRITE_TAC[ASSUME `kk IN rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b)`] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[rh_clock_job_tag; RH_CLOCK_UPGRADE_PACKET_P_FIELDS] THEN
    DISCH_THEN(MP_TAC o SPECL [`k:K ring`; `A:B ring`; `alg:K->B`;
      `spec:num->B->momentum->bool`; `red:int->K`; `ph:(idx->K)->B`; `i0:num`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GSYM(CONJUNCT2(CONJUNCT2
        (SPEC_ALL RH_CLOCK_UPGRADE_PACKET_P_FIELDS)))] THEN
      (X_GEN_TAC `Q:momentum` THEN
  MP_TAC(SPEC `rh_momentum_s Q` LIB_EREAL_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LIB_EREAL_LE] THEN STRIP_TAC) THEN
(SUBGOAL_THEN `&0 <= rh_clock_params_b (rh_clock_upgrade_batch_p q s b)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_params_b; REAL_LE_DIV; REAL_LE_MUL];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:real`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    STRIP_TAC]) THEN
(SUBGOAL_THEN
   `rh_clock_bits_ix (rh_resonance_seed_bank_key (rh_clock_upgrade_batch_bank b) a)
       jj kk i0 IN
    rh_clock_bits_idx (rh_resonance_seed_bank_big_x (rh_clock_upgrade_batch_bank b))
      n (rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b))
      (rh_clock_upgrade_batch_p q s b)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_bits_idx; rh_clock_bits_ix; TR_BASIC_IN_IXPROD;
      TR_BASIC_IN_IXNUMS];
    ALL_TAC]) THEN
(SUBGOAL_THEN
   `rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
      (rh_clock_job_low (rh_clock_upgrade_batch_gamma q s b)
         (rh_clock_job_comap f (rh_clock_upgrade_batch_job b a jj kk)) i0) =
    rh_core_test_eval red ph
      (rh_low_x (rh_clock_upgrade_batch_lows b f
         (rh_clock_bits_ix (rh_resonance_seed_bank_key (rh_clock_upgrade_batch_bank b) a)
            jj kk i0)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_UPGRADE_PACKET_EVAL_CONGR THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `A:B ring`; `alg:K->B`;
                          `rh_view_carrier (Tv:(real^2)view)`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[rh_clock_job_low; rh_clock_job_comap; rh_clock_job_bit;
                rh_clock_job_pad; rh_clock_upgrade_batch_job;
                rh_clock_upgrade_batch_lows; RH_LOW_X_COMAP;
                rh_clock_upgrade_batch_gamma] THEN
    ASM_SMT_TAC[rh_clock_job_bit; rh_clock_job_pad];
    ALL_TAC]) THEN
(FIRST_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `x:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[rh_clock_upgrade_batch_lows; RH_LOW_BIG_S_COMAP; INTERIOR_OF_SUBSET];
    REWRITE_TAC[rh_clock_upgrade_batch_lows; rh_low_dest] THEN
    ASM_SMT_TAC[RH_MOMENTUM_COORD_SMUL; RH_CLOCK_UPGRADE_COORD_AXIS; lib_ereal_cmul; LIB_EREAL_LT;
      RH_LOW_V_COMAP]]);
      ALL_TAC] THEN
    REWRITE_TAC[rh_clock_job_comap; rh_clock_job_bit; rh_clock_job_y;
                rh_clock_job_pitch; rh_clock_upgrade_batch_job] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_SIMP_TAC[rh_clock_job_bit; rh_clock_job_y; rh_clock_job_pitch; rh_clock_pitch_iw];
    ALL_TAC]) THEN
(SUBGOAL_THEN
   `rh_clock_upgrade_batch_u q s b j *
    rh_clock_upgrade_batch_gamma q s b pow
      rh_clock_params_d (rh_clock_upgrade_batch_p q s b) =
    rh_digit_prime_beta q j` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_upgrade_batch_u; rh_clock_upgrade_batch_gamma; RH_DIGIT_PRIME_QUOT_POW_MUL;
     rh_clock_upgrade_batch_p; RH_CLOCK_UPGRADE_SIZE_DEPTH_LE];
    ALL_TAC]) THEN
(ASM_CASES_TAC
   `rh_clock_sector_endpoint
      (rh_resonance_seed_bank_iw (rh_clock_upgrade_batch_bank b) a) P` THENL
 [(SUBGOAL_THEN
   `rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
      (\e. rh_digit_prime_beta q j *
           rh_resonance_seed_bank_w (rh_clock_upgrade_batch_bank b) a jj
             (rh_clock_upgrade_batch_back f e) -
           rh_clock_upgrade_batch_combine q s b j (r e)) =
    rh_core_test_eval red ph
      (\e. rh_digit_prime_beta q j *
           (rh_resonance_seed_bank_w (rh_clock_upgrade_batch_bank b) a jj
              (rh_clock_upgrade_batch_back f e) -
            rh_resonance_seed_bank_x (rh_clock_upgrade_batch_bank b)
              (rh_resonance_seed_bank_key (rh_clock_upgrade_batch_bank b) a) jj
              (rh_clock_upgrade_batch_back f e) *
            rh_resonance_seed_bank_y (rh_clock_upgrade_batch_bank b) a jj
              (rh_clock_upgrade_batch_back f e)) +
           rh_clock_upgrade_batch_u q s b j *
           isum (rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b))
             (\kk. rh_clock_bits_c (rh_clock_upgrade_batch_bits b) kk *
                   (rh_clock_upgrade_batch_gamma q s b pow
                      rh_clock_params_d (rh_clock_upgrade_batch_p q s b) *
                    (rh_clock_bits_bit (rh_clock_upgrade_batch_bits b)
                       (rh_resonance_seed_bank_key (rh_clock_upgrade_batch_bank b) a)
                       jj kk (f e) *
                     rh_resonance_seed_bank_y (rh_clock_upgrade_batch_bank b) a jj
                       (ixfst (f e))) -
                    r e kk)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_UPGRADE_PACKET_EVAL_CONGR THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `A:B ring`; `alg:K->B`;
                          `rh_view_carrier (Tv:(real^2)view)`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[rh_clock_upgrade_batch_combine; rh_clock_upgrade_batch_back;
      INT_RING `c * (G * (x * y) - z:int) = (G * y) * (c * x) - c * z`; ISUM_SUB; ISUM_LMUL] THEN
    ASM_SMT_TAC[];
    ALL_TAC]) THEN
(RH_CLOCK_UPGRADE_PACKET_PASS_TAC RH_CLOCK_UPGRADE_PACKET_PASS_ADD THEN
  CONJ_TAC THENL
   [RH_CLOCK_UPGRADE_PACKET_PASS_TAC RH_CLOCK_UPGRADE_PACKET_PASS_SMUL THEN
    SUBGOAL_THEN
     `rh_core_test_eval (red:int->K) (ph:(idx->K)->B)
        (\e. rh_resonance_seed_bank_w (rh_clock_upgrade_batch_bank b) a jj
               (rh_clock_upgrade_batch_back f e) -
             rh_resonance_seed_bank_x (rh_clock_upgrade_batch_bank b)
               (rh_resonance_seed_bank_key (rh_clock_upgrade_batch_bank b) a) jj
               (rh_clock_upgrade_batch_back f e) *
             rh_resonance_seed_bank_y (rh_clock_upgrade_batch_bank b) a jj
               (rh_clock_upgrade_batch_back f e)) =
      rh_core_test_eval red
        (rh_core_test_project ph (rh_clock_upgrade_batch_back f))
        (\e. rh_resonance_seed_bank_w (rh_clock_upgrade_batch_bank b) a jj e -
             rh_resonance_seed_bank_x (rh_clock_upgrade_batch_bank b)
               (rh_resonance_seed_bank_key (rh_clock_upgrade_batch_bank b) a) jj e *
             rh_resonance_seed_bank_y (rh_clock_upgrade_batch_bank b) a jj e)`
    SUBST1_TAC THENL [REWRITE_TAC[RH_CORE_TEST_PROJECT_EVAL]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL
      [`k:K ring`; `A:B ring`; `alg:K->B`; `spec:num->B->momentum->bool`;
       `red:int->K`;
       `rh_core_test_project (ph:(idx->K)->B) (rh_clock_upgrade_batch_back f)`] o
      check (fun th ->
        RH_CLOCK_UPGRADE_PACKET_HAS_CONST "rh_resonance_seed_bank_x" th &&
        RH_CLOCK_UPGRADE_PACKET_HAS_CONST "rh_clock_sector_endpoint" th)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
(RH_CLOCK_UPGRADE_PACKET_PASS_TAC RH_CLOCK_UPGRADE_PACKET_PASS_SMUL THEN
  RH_CLOCK_UPGRADE_PACKET_PASS_TAC RH_CLOCK_UPGRADE_PACKET_PASS_ISUM THEN
  X_GEN_TAC `t:idx` THEN DISCH_TAC THEN BETA_TAC THEN
  RH_CLOCK_UPGRADE_PACKET_PASS_TAC RH_CLOCK_UPGRADE_PACKET_PASS_SMUL THEN
  FIRST_ASSUM(MP_TAC o SPEC `t:idx` o
    check (fun th ->
      RH_CLOCK_UPGRADE_PACKET_HAS_CONST "rh_clock_sector_endpoint" th &&
      RH_CLOCK_UPGRADE_PACKET_HAS_CONST "rh_clock_upgrade_batch_gamma" th)) THEN
  REWRITE_TAC[ASSUME `t IN rh_clock_bits_big_bit (rh_clock_upgrade_batch_bits b)`] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);
 (REWRITE_TAC[rh_clock_upgrade_batch_combine] THEN
  RH_CLOCK_UPGRADE_PACKET_PASS_TAC RH_CLOCK_UPGRADE_PACKET_PASS_SUB THEN
  CONJ_TAC THENL
   [RH_CLOCK_UPGRADE_PACKET_PASS_TAC RH_CLOCK_UPGRADE_PACKET_PASS_SMUL THEN
    REWRITE_TAC[GSYM RH_CORE_TEST_PROJECT_EVAL; ETA_AX] THEN
    ASM_SMT_TAC[];
    RH_CLOCK_UPGRADE_PACKET_PASS_TAC RH_CLOCK_UPGRADE_PACKET_PASS_SMUL THEN
    ASM_SIMP_TAC[RH_CLOCK_UPGRADE_PACKET_PASS_ISUM; RH_CLOCK_UPGRADE_PACKET_PASS_SMUL]])])]);;
