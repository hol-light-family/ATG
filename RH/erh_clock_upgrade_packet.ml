(* ========================================================================= *)
(* Applying job results to seed packets, for a general number field K.       *)
(* After the bit decomposition and pad preparation all job inputs exist; for *)
(* one packet and one lane, the job results (one job per bit), scaled and    *)
(* summed over bits, give a packet correction whose subtraction zeroes the   *)
(* scaled packet in tag tests near horizontal momentum 1 (job correctness    *)
(* plus the bank property), with the width and peel guarantees, at any later *)
(* state (ERH_CLOCK_UPGRADE_BATCH_CORRECT). General version of               *)
(* RH/rh_clock_upgrade_packet.ml (K = Q).                                    *)
(*                                                                           *)
(*   erh_clock_upgrade_correct kh Q s j B V J lows w z (:K) (:B)             *)
(*                                     the packet correction contract: z     *)
(*                                     corrects the packet w                 *)
(*   (A)erh_clock_upgrade_batch, erh_clock_upgrade_batch_mk, accessors _sz,  *)
(*   _base, _bank, _o, _bits           the inputs for a batch of jobs        *)
(*   erh_clock_upgrade_batch kh Q s C n b (:K) (:B) (:H) (:L)                *)
(*                                     the conditions on a batch b           *)
(*   erh_clock_upgrade_batch_p Q s b, _start b, _eta kh Q s b, _gamma Q s b, *)
(*   _job b a j k, _lows b f, _u kh Q s b j, _combine kh Q s b j r           *)
(*                                     the clock parameters, the start       *)
(*                                     state, eta, the multiplier of the     *)
(*                                     jobs, the jobs, the lows pulled back  *)
(*                                     along f, the factor u and the         *)
(*                                     combination of the job results r      *)
(*   rh_clock_upgrade_batch_back f     the base labels (K-independent, of    *)
(*                                     RH/rh_clock_upgrade_packet.ml)        *)
(*   ERH_CLOCK_UPGRADE_BATCH_START, _JOB (typing), _HELD, _SMALL,            *)
(*   _BASE_LE, _CORRECT                                                      *)
(*                                                                           *)
(* Encoding (RH/erh_clock_job_success.ml, RH/erh_clock_bits_statement.ml,    *)
(* RH/erh_clock_upgrade_sizing.ml, RH/erh_resonance_seed_bank.ml,            *)
(* RH/erh_comparison_tag_test.ml).                                           *)
(*  - The number field K is kh:A ring, O_K is ring_of_integers kh; a digit   *)
(*    prime is Q:(A)erh_digit_prime_data with erh_digit_prime kh Q, a scale  *)
(*    s:rh_scale, a digit j IN rh_digit s; the data of the digit prime are   *)
(*    erh_digit_prime_beta Q, erh_digit_prime_red Q (rh_primes_scale_n s),   *)
(*    erh_digit_prime_c kh Q, erh_digit_prime_quot_pow kh Q                  *)
(*    (RH/erh_primes_digit_defs.ml, RH/erh_primes_digit_basic.ml).           *)
(*    Products, differences and sums in O_K are ring_mul kh, ring_sub kh     *)
(*    and ring_sum (ring_of_integers kh); the multiple of x by c in O_K is   *)
(*    ring_mul kh c x.                                                       *)
(*  - erh_clock_upgrade_correct kh Q s j B V J lows w z (:K) (:B) has three  *)
(*    conditions: the width of z at the labels of V (erh_width_le includes   *)
(*    the typing of z); the peel guarantee, with the additive group of the   *)
(*    integers modulo q^N (as in RH/erh_clock_job_peel.ml); the passes       *)
(*    for all tag tests (red, ph, l) with                                    *)
(*    erh_tag_test kh Q s k A alg (rh_view_carrier V) red ph l and           *)
(*    erh_tag_test_good s k spec red ph l V J lows, over spectral algebras   *)
(*    on the phantom types K (field) and B (carrier). The low index set      *)
(*    J:I->bool is explicit.                                                 *)
(*  - The inputs of a batch form the polymorphic record type                 *)
(*    (A)erh_clock_upgrade_batch (constructor                                *)
(*    erh_clock_upgrade_batch_mk B base bank o bits: the size parameter B,   *)
(*    the base state view, the seed bank record, the output signal o and     *)
(*    the bits record); the predicate                                        *)
(*    erh_clock_upgrade_batch kh Q s C n b (:K) (:B) (:H) (:L) collects the  *)
(*    conditions: the size conditions (erh_clock_upgrade_size), the base is  *)
(*    a state (rh_birth_state), the bank is valid                            *)
(*    (erh_resonance_seed_bank_valid at the phantoms K, B; it includes the   *)
(*    typing of the bank) and the bits (erh_clock_bits at the clock          *)
(*    parameters of the batch and the phantom price types H, L).             *)
(*  - The multiplier of the jobs is erh_clock_upgrade_batch_gamma Q s b      *)
(*    (erh_digit_prime_beta Q at the parameter r of the clock parameters).   *)
(*    Labels of the start state are pair codes (rh_view_prod base fresh),    *)
(*    with first component ixfst. A later state is Tv with                   *)
(*    rh_birth_state Tv, reached by f with rh_birth_hom (start) Tv f; the    *)
(*    job results are r:idx->idx->A (label, bit).                            *)
(*  - Lemmas: ERH_CLOCK_UPGRADE_PACKET_P_FIELDS (the components of the       *)
(*    clock parameters of a batch) and _UNFOLD_TAC; _PASS_ADD, _PASS_SMUL,   *)
(*    _PASS_SUB, _PASS_RSUM (passes of O_K combinations of integral          *)
(*    signals); _BETA_TAG_NE; _RED_COMBINE (the residue of a combination);   *)
(*    _OK, _MEM_RULES, _MEM_TAC, _INT_TAC, _PASS_TAC (integrality in O_K);   *)
(*    _SUM_ID, _ENDPOINT_ID and their O_K forms _SUM_ID_OK,                  *)
(*    _ENDPOINT_ID_OK. The K-independent helpers                             *)
(*    RH_CLOCK_UPGRADE_PACKET_HEAD_IS, _HAS_CONST, _SPEC_HOM and             *)
(*    _CENTER_FST of RH/rh_clock_upgrade_packet.ml are reused.               *)
(*  - The theorems ERH_CLOCK_UPGRADE_BATCH_START to _CORRECT (except         *)
(*    _BASE_LE) assume erh_digit_prime kh Q, rh_primes_scale q sa s and the  *)
(*    batch predicate.                                                       *)
(*                                                                           *)
(* Priority: prioritize_real (widths); ring elements are typed.              *)
(* ========================================================================= *)
(* Pruned for this repository: 35 of the 36 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/erh_clock_bits_statement.ml";;
needs "RH/erh_clock_job_success.ml";;
needs "RH/erh_clock_tag_job.ml";;
needs "RH/erh_clock_upgrade_sizing.ml";;
needs "RH/erh_comparison_tag_test.ml";;
needs "RH/erh_resonance_seed_bank.ml";;
needs "RH/erh_primes_digit_residue.ml";;
needs "Tensor/rh_price_view_basic.ml";;
needs "RH/rh_activation_transfer_spectral_algebra.ml";;
needs "RH/rh_clock_upgrade_packet.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The packet correction contract.                                           *)
(* ------------------------------------------------------------------------- *)

let erh_clock_upgrade_correct = new_definition
 `erh_clock_upgrade_correct (kh:A ring) (Q:(A)erh_digit_prime_data)
      (s:rh_scale) (j:num) (bsz:num) (V:(real^2)view) (J:I->bool)
      (lows:I->(A)erh_low) (w:idx->A) (z:idx->A)
      (kty:K->bool) (bty:B->bool) <=>
    (!e. e IN rh_view_carrier V
         ==> erh_width_le (ring_of_integers kh) (z e)
               (&j * erh_digit_prime_c kh Q - &bsz)) /\
    rh_view_knows (erh_view_with_lows Q V J lows) (erh_digit_prime_q Q)
      (ring_additive_group
         (integer_mod_ring (erh_digit_prime_q Q EXP rh_primes_scale_n s)))
      (\e. erh_digit_prime_red Q (rh_primes_scale_n s) (z e))
      (\P:real^2. max (P$1) (&0)) /\
    (!(k:K ring) (A:B ring) alg spec red ph l P.
        rh_spectral_algebra k (rh_primes_scale_m s) A alg spec /\
        erh_tag_test kh Q s k A alg (rh_view_carrier V) red ph l /\
        erh_tag_test_good s k spec red ph l V J lows /\
        rh_momentum_clock_horiz P
        ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
              (erh_core_test_eval red ph
                 (\e. ring_sub kh (ring_mul kh (erh_digit_prime_beta Q j) (w e))
                                  (z e))) P)`;;

(* ------------------------------------------------------------------------- *)
(* Inputs for a batch of jobs.                                               *)
(* ------------------------------------------------------------------------- *)

let erh_clock_upgrade_batch_INDUCT,erh_clock_upgrade_batch_RECURSION =
  define_type
 "erh_clock_upgrade_batch =
    erh_clock_upgrade_batch_mk num ((real^2)view) (A)erh_resonance_seed_bank
                               (num->idx->A) (A)erh_clock_bits";;

let erh_clock_upgrade_batch_sz = new_recursive_definition
  erh_clock_upgrade_batch_RECURSION
 `erh_clock_upgrade_batch_sz
    (erh_clock_upgrade_batch_mk sz base bank (out:num->idx->A) bits) = sz`;;

let erh_clock_upgrade_batch_base = new_recursive_definition
  erh_clock_upgrade_batch_RECURSION
 `erh_clock_upgrade_batch_base
    (erh_clock_upgrade_batch_mk sz base bank (out:num->idx->A) bits) = base`;;

let erh_clock_upgrade_batch_bank = new_recursive_definition
  erh_clock_upgrade_batch_RECURSION
 `erh_clock_upgrade_batch_bank
    (erh_clock_upgrade_batch_mk sz base bank (out:num->idx->A) bits) = bank`;;

let erh_clock_upgrade_batch_o = new_recursive_definition
  erh_clock_upgrade_batch_RECURSION
 `erh_clock_upgrade_batch_o
    (erh_clock_upgrade_batch_mk sz base bank (out:num->idx->A) bits) = out`;;

let erh_clock_upgrade_batch_bits = new_recursive_definition
  erh_clock_upgrade_batch_RECURSION
 `erh_clock_upgrade_batch_bits
    (erh_clock_upgrade_batch_mk sz base bank (out:num->idx->A) bits) = bits`;;

let erh_clock_upgrade_batch_p = new_definition
 `erh_clock_upgrade_batch_p (Q:(A)erh_digit_prime_data) (s:rh_scale)
                            (b:(A)erh_clock_upgrade_batch) =
    rh_clock_upgrade_size_params (erh_digit_prime_q Q) s
      (erh_clock_upgrade_batch_sz b)
      (erh_resonance_seed_bank_big_m (erh_clock_upgrade_batch_bank b))`;;

let erh_clock_upgrade_batch = new_definition
 `erh_clock_upgrade_batch (kh:A ring) (Q:(A)erh_digit_prime_data)
      (s:rh_scale) (C:num) (n:num) (b:(A)erh_clock_upgrade_batch)
      (kty:K->bool) (bty:B->bool) (hty:H->bool) (lty:L->bool) <=>
    erh_clock_upgrade_size kh Q s C (erh_clock_upgrade_batch_sz b) /\
    rh_birth_state (erh_clock_upgrade_batch_base b) /\
    erh_resonance_seed_bank_valid kh n (erh_clock_upgrade_batch_bank b)
      (erh_digit_prime_q Q) (rh_primes_scale_m s) C
      (erh_clock_upgrade_batch_base b) (erh_clock_upgrade_batch_o b) kty bty /\
    erh_clock_bits kh Q (erh_clock_upgrade_batch_p Q s b) C
      (rh_primes_scale_b s) (erh_clock_upgrade_batch_base b) n
      (erh_resonance_seed_bank_big_x (erh_clock_upgrade_batch_bank b))
      (erh_resonance_seed_bank_x (erh_clock_upgrade_batch_bank b))
      (erh_resonance_seed_bank_ux (erh_clock_upgrade_batch_bank b))
      (erh_clock_upgrade_batch_bits b) hty lty`;;

(* ------------------------------------------------------------------------- *)
(* Clock parameters, start state, jobs.                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Auxiliary: components of the clock parameters and unfolding of a batch.   *)
(* ------------------------------------------------------------------------- *)

let ERH_CLOCK_UPGRADE_PACKET_P_FIELDS = prove
 (`!(Q:(A)erh_digit_prime_data) s (b:(A)erh_clock_upgrade_batch).
        rh_clock_params_q (erh_clock_upgrade_batch_p Q s b) =
        erh_digit_prime_q Q /\
        rh_clock_params_m (erh_clock_upgrade_batch_p Q s b) =
        rh_primes_scale_m s /\
        rh_clock_params_big_b (erh_clock_upgrade_batch_p Q s b) =
        erh_clock_upgrade_batch_sz b`,
  REWRITE_TAC[erh_clock_upgrade_batch_p; rh_clock_upgrade_size_params;
              rh_clock_params_q; rh_clock_params_m; rh_clock_params_big_b]);;

let ERH_CLOCK_UPGRADE_PACKET_UNFOLD_TAC =
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_clock_upgrade_batch] o
    check (RH_CLOCK_UPGRADE_PACKET_HEAD_IS "erh_clock_upgrade_batch")) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [erh_clock_bits] o
    check (RH_CLOCK_UPGRADE_PACKET_HEAD_IS "erh_clock_bits")) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [erh_resonance_seed_bank_valid] o
    check (RH_CLOCK_UPGRADE_PACKET_HEAD_IS "erh_resonance_seed_bank_valid")) THEN
  REWRITE_TAC[erh_resonance_seed_bank_valid_at; erh_resonance_seed_bank] THEN
  STRIP_TAC;;

let erh_clock_upgrade_batch_start = new_definition
 `erh_clock_upgrade_batch_start (b:(A)erh_clock_upgrade_batch) =
    rh_view_prod (erh_clock_upgrade_batch_base b)
                 (erh_clock_bits_fresh (erh_clock_upgrade_batch_bits b))`;;

let ERH_CLOCK_UPGRADE_BATCH_START = prove
 (`!(kh:A ring) Q sa s C n (b:(A)erh_clock_upgrade_batch) (kty:K->bool)
    (bty:B->bool) (hty:H->bool) (lty:L->bool).
        erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q Q) sa s /\
        erh_clock_upgrade_batch kh Q s C n b kty bty hty lty
        ==> rh_birth_state (erh_clock_upgrade_batch_start b)`,
  REPEAT STRIP_TAC THEN ERH_CLOCK_UPGRADE_PACKET_UNFOLD_TAC THEN
  ASM_SMT_TAC[rh_birth_state; erh_clock_upgrade_batch_start; RH_VIEW_REL_PROD;
    TR_BASIC_IXPROD_EQ_EMPTY; TR_BASIC_FINITE_IXPROD]);;

let erh_clock_upgrade_batch_eta = new_definition
 `erh_clock_upgrade_batch_eta (kh:A ring) (Q:(A)erh_digit_prime_data)
                              (s:rh_scale) (b:(A)erh_clock_upgrade_batch) =
    &(rh_clock_params_r (erh_clock_upgrade_batch_p Q s b)) *
    erh_digit_prime_c kh Q`;;

let erh_clock_upgrade_batch_gamma = new_definition
 `erh_clock_upgrade_batch_gamma (Q:(A)erh_digit_prime_data) (s:rh_scale)
                                (b:(A)erh_clock_upgrade_batch) =
    erh_digit_prime_beta Q (rh_clock_params_r (erh_clock_upgrade_batch_p Q s b))`;;

let erh_clock_upgrade_batch_job = new_definition
 `erh_clock_upgrade_batch_job (b:(A)erh_clock_upgrade_batch) (a:idx) (j:num)
                              (k:idx) =
    let bank = erh_clock_upgrade_batch_bank b
    and bits = erh_clock_upgrade_batch_bits b in
    erh_clock_job_mk
      (rh_clock_pitch_mk
         (erh_resonance_seed_bank_ix bank (erh_resonance_seed_bank_key bank a))
         (erh_resonance_seed_bank_iy bank a)
         (erh_resonance_seed_bank_iw bank a)
         (erh_resonance_seed_bank_ux bank (erh_resonance_seed_bank_key bank a))
         (erh_resonance_seed_bank_uy bank a))
      (\e. erh_resonance_seed_bank_y bank a j (ixfst e))
      (erh_clock_bits_bit bits (erh_resonance_seed_bank_key bank a) j k)
      (erh_clock_bits_pad bits (erh_resonance_seed_bank_key bank a) j k)`;;

let ERH_CLOCK_UPGRADE_BATCH_JOB = prove
 (`!(kh:A ring) Q sa s C n (b:(A)erh_clock_upgrade_batch) a j k
    (kty:K->bool) (bty:B->bool) (hty:H->bool) (lty:L->bool).
        erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q Q) sa s /\
        erh_clock_upgrade_batch kh Q s C n b kty bty hty lty /\
        a IN erh_resonance_seed_bank_big_w (erh_clock_upgrade_batch_bank b) /\
        j < n /\ k IN erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b)
        ==> erh_clock_job kh (erh_clock_upgrade_batch_p Q s b)
              (erh_clock_upgrade_batch_gamma Q s b)
              (rh_view_carrier (erh_clock_upgrade_batch_start b))
              (erh_clock_upgrade_batch_job b a j k)`,
  (REPEAT STRIP_TAC THEN ERH_CLOCK_UPGRADE_PACKET_UNFOLD_TAC) THEN
  (REWRITE_TAC[erh_clock_job; erh_clock_upgrade_batch_job] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[erh_clock_job_pitch; erh_clock_job_bit; erh_clock_job_y; erh_clock_job_pad;
    rh_clock_pitch; rh_clock_pitch_ix; rh_clock_pitch_iy; rh_clock_pitch_iw;
    rh_clock_pitch_ux; rh_clock_pitch_uy; erh_clock_upgrade_batch_p;
    rh_clock_upgrade_size_params; rh_clock_params_q; rh_clock_params_big_m;
    rh_clock_params_z; rh_clock_params_m; erh_clock_upgrade_batch_start;
    RH_VIEW_REL_PROD]) THEN
  (RULE_ASSUM_TAC(REWRITE_RULE[rh_resonance_seed_bank_split_z])) THEN
  (SUBGOAL_THEN `erh_resonance_seed_bank_key (erh_clock_upgrade_batch_bank b) a IN
                erh_resonance_seed_bank_big_x (erh_clock_upgrade_batch_bank
                  (b:(A)erh_clock_upgrade_batch))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  (REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC)
    THEN
  TRY(REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    NO_TAC)) THENL
   [ASM_SMT_TAC[erh_clock_upgrade_batch_gamma; ERH_DIGIT_PRIME_BETA_IN];
    ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR];
    ASM_SMT_TAC[RING_OF_INTEGERS; RING_0; RING_1];
    ASM_SMT_TAC[rh_clock_params_big_b; ERH_CLOCK_UPGRADE_PACKET_P_FIELDS; erh_width_le];
    ASM_SMT_TAC[RING_MUL_LZERO; RING_0; RING_MUL_LID; RING_1]]);;

let ERH_CLOCK_UPGRADE_BATCH_HELD = prove
 (`!(kh:A ring) Q sa s C n (b:(A)erh_clock_upgrade_batch) a j k
    (kty:K->bool) (bty:B->bool) (hty:H->bool) (lty:L->bool).
        erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q Q) sa s /\
        erh_clock_upgrade_batch kh Q s C n b kty bty hty lty /\
        a IN erh_resonance_seed_bank_big_w (erh_clock_upgrade_batch_bank b) /\
        j < n /\ k IN erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b)
        ==> erh_clock_job_held (erh_clock_upgrade_batch_p Q s b) kh
              (erh_clock_upgrade_batch_gamma Q s b)
              (erh_clock_upgrade_batch_job b a j k)
              (erh_clock_upgrade_batch_start b)`,
  (REPEAT STRIP_TAC THEN ERH_CLOCK_UPGRADE_PACKET_UNFOLD_TAC) THEN
  (SUBGOAL_THEN `erh_resonance_seed_bank_key (erh_clock_upgrade_batch_bank b) a IN
                erh_resonance_seed_bank_big_x
                  (erh_clock_upgrade_batch_bank (b:(A)erh_clock_upgrade_batch))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  (REWRITE_TAC[erh_clock_job_held; erh_clock_upgrade_batch_job] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[erh_clock_job_pitch; erh_clock_job_y; rh_clock_pitch_ux;
              rh_clock_pitch_uy; erh_clock_upgrade_batch_start]) THEN
  (CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_HOLDS_ON_PULL THEN
    ASM_SMT_TAC[RH_CLOCK_UPGRADE_PACKET_CENTER_FST];
    ALL_TAC]) THEN
  (REWRITE_TAC[rh_clock_letters; IN_INSERT; IN_UNION; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[erh_clock_job_letter; erh_clock_job_low; erh_clock_job_bit;
                  erh_clock_job_pad] THEN
  TRY(MATCH_MP_TAC RH_VIEW_HOLDS_ON_MAP2) THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RH_VIEW_HOLDS_ON_MAP THEN ASM_SIMP_TAC[ETA_AX]));;

let ERH_CLOCK_UPGRADE_BATCH_SMALL = prove
 (`!(kh:A ring) Q sa s C n (b:(A)erh_clock_upgrade_batch) a j k
    (kty:K->bool) (bty:B->bool) (hty:H->bool) (lty:L->bool).
        erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q Q) sa s /\
        erh_clock_upgrade_batch kh Q s C n b kty bty hty lty /\
        a IN erh_resonance_seed_bank_big_w (erh_clock_upgrade_batch_bank b) /\
        j < n /\ k IN erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b)
        ==> erh_clock_job_small (erh_clock_upgrade_batch_p Q s b) kh
              (erh_clock_upgrade_batch_gamma Q s b)
              (erh_clock_upgrade_batch_job b a j k)
              (rh_view_carrier (erh_clock_upgrade_batch_start b))
              (erh_clock_upgrade_batch_eta kh Q s b)`,
  (REPEAT STRIP_TAC THEN ERH_CLOCK_UPGRADE_PACKET_UNFOLD_TAC) THEN
  (SUBGOAL_THEN `erh_resonance_seed_bank_key (erh_clock_upgrade_batch_bank b) a IN
                erh_resonance_seed_bank_big_x
                  (erh_clock_upgrade_batch_bank (b:(A)erh_clock_upgrade_batch))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_clock_upgrade_size])) THEN
  (SUBGOAL_THEN `rh_clock_params_big_b (erh_clock_upgrade_batch_p Q s b) =
                erh_clock_upgrade_batch_sz (b:(A)erh_clock_upgrade_batch)` ASSUME_TAC THENL
   [REWRITE_TAC[ERH_CLOCK_UPGRADE_PACKET_P_FIELDS]; ALL_TAC]) THEN
  (SUBGOAL_THEN `&1 <= &(erh_clock_upgrade_batch_sz (b:(A)erh_clock_upgrade_batch))`
   ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC]) THEN
  (REWRITE_TAC[erh_clock_job_small; erh_clock_upgrade_batch_job] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[erh_clock_job_y; erh_clock_upgrade_batch_start; RH_VIEW_REL_PROD]) THEN
  (SUBGOAL_THEN `&(erh_clock_upgrade_batch_sz (b:(A)erh_clock_upgrade_batch)) pow 2 <=
                 &(erh_clock_upgrade_batch_sz b) pow 3`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC]) THEN
  (CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR; ERH_WIDTH_LE_MONO];
    ALL_TAC]) THEN
  (REWRITE_TAC[rh_clock_letters; IN_INSERT; IN_UNION; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[erh_clock_job_letter; erh_clock_job_low; erh_clock_job_bit;
    erh_clock_job_pad; rh_clock_letter_cost; REAL_MUL_LZERO; REAL_ADD_RID;
    REAL_MUL_LID]) THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS; ERH_WIDTH_LE_ZERO; ERH_WIDTH_LE_MONO; ERH_WIDTH_LE_ONE;
      REAL_POW_LE];
    (SUBGOAL_THEN
   `rh_clock_bits_ix (erh_resonance_seed_bank_key (erh_clock_upgrade_batch_bank b) a)
       j k j' IN
    rh_clock_bits_idx (erh_resonance_seed_bank_big_x (erh_clock_upgrade_batch_bank b))
      n (erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b))
      (erh_clock_upgrade_batch_p Q s (b:(A)erh_clock_upgrade_batch))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_bits_idx; rh_clock_bits_ix; TR_BASIC_IN_IXPROD;
     TR_BASIC_IN_IXNUMS];
    ALL_TAC]) THEN
  (MATCH_MP_TAC ERH_WIDTH_LE_MONO THEN
  EXISTS_TAC `&(rh_clock_params_big_b (erh_clock_upgrade_batch_p Q s b)) pow 2 +
              &(rh_clock_params_r (erh_clock_upgrade_batch_p Q s b)) *
              erh_digit_prime_c (kh:A ring) Q` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[erh_clock_upgrade_batch_gamma];
    ASM_REWRITE_TAC[erh_clock_upgrade_batch_eta] THEN ASM_REAL_ARITH_TAC]);
    ASM_SMT_TAC[ERH_WIDTH_LE_MONO]]);;

(* ------------------------------------------------------------------------- *)
(* Later states: lows pulled back, base labels                               *)
(* (rh_clock_upgrade_batch_back of RH/rh_clock_upgrade_packet.ml).           *)
(* ------------------------------------------------------------------------- *)

let erh_clock_upgrade_batch_lows = new_definition
 `erh_clock_upgrade_batch_lows (b:(A)erh_clock_upgrade_batch) (f:idx->idx) =
    \kk:idx.
       erh_low_comap (erh_clock_bits_low (erh_clock_upgrade_batch_bits b) kk) f`;;

let ERH_CLOCK_UPGRADE_BATCH_BASE_LE = prove
 (`!(b:(A)erh_clock_upgrade_batch) Tv f.
        rh_birth_hom (erh_clock_upgrade_batch_start b) Tv f
        ==> rh_view_le
              (rh_view_comap (rh_view_carrier Tv)
                 (erh_clock_upgrade_batch_base b)
                 (rh_clock_upgrade_batch_back f))
              (rh_view_center Tv)`,
  REWRITE_TAC[rh_birth_hom; erh_clock_upgrade_batch_start;
              rh_clock_upgrade_batch_back; rh_view_le; RH_VIEW_REL_COMAP;
              RH_VIEW_REL_CENTER; RH_VIEW_REL_PROD] THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Combining the job results.                                                *)
(* ------------------------------------------------------------------------- *)

let erh_clock_upgrade_batch_u = new_definition
 `erh_clock_upgrade_batch_u (kh:A ring) (Q:(A)erh_digit_prime_data)
                            (s:rh_scale) (b:(A)erh_clock_upgrade_batch)
                            (j:num) =
    erh_digit_prime_quot_pow kh Q j
      (rh_clock_params_r (erh_clock_upgrade_batch_p Q s b))
      (rh_clock_params_d (erh_clock_upgrade_batch_p Q s b))`;;

let erh_clock_upgrade_batch_combine = new_definition
 `erh_clock_upgrade_batch_combine (kh:A ring) (Q:(A)erh_digit_prime_data)
                                  (s:rh_scale)
                                  (b:(A)erh_clock_upgrade_batch) (j:num)
                                  (r:idx->A) =
    ring_mul kh (erh_clock_upgrade_batch_u kh Q s b j)
      (ring_sum (ring_of_integers kh)
         (erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b))
         (\k. ring_mul kh (erh_clock_bits_c (erh_clock_upgrade_batch_bits b) k)
                          (r k)))`;;

(* ------------------------------------------------------------------------- *)
(* Packet correctness in a later state.                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Auxiliary: passes of combinations, the image of beta in a tag field is    *)
(* not zero, residues, identities.                                           *)
(* ------------------------------------------------------------------------- *)

let ERH_CLOCK_UPGRADE_PACKET_PASS_ADD = prove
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
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_UPGRADE_PACKET_SPEC_HOM) THEN
  MP_TAC(SPEC_ALL ERH_CORE_TEST_EVAL_HOM) THEN
  ASM_SIMP_TAC[RH_SPECTRAL_ALGEBRA_PASS_ADD]);;

let ERH_CLOCK_UPGRADE_PACKET_PASS_SMUL = prove
 (`!(kh:A ring) (k:K ring) m (A:B ring) alg spec Es red ph i c x P.
        rh_spectral_algebra k m A alg spec /\
        erh_core_test kh k A alg Es red ph /\
        c IN ring_carrier(ring_of_integers kh) /\
        (!e. e IN Es ==> x e IN ring_carrier(ring_of_integers kh)) /\
        rh_spectral_algebra_pass spec i (erh_core_test_eval red ph x) P
        ==> rh_spectral_algebra_pass spec i
              (erh_core_test_eval red ph (\e. ring_mul kh c (x e))) P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_UPGRADE_PACKET_SPEC_HOM) THEN
  MP_TAC(SPEC_ALL ERH_CORE_TEST_EVAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_CORE_TEST_EVAL_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RH_SPECTRAL_ALGEBRA_PASS_SMUL THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `m:num`] THEN ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [erh_core_test]) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP ERH_CORE_TEST_RED) THEN
  ASM_SIMP_TAC[]);;

let ERH_CLOCK_UPGRADE_PACKET_PASS_SUB = prove
 (`!(kh:A ring) (k:K ring) m (A:B ring) alg spec Es red ph i x y P.
        rh_spectral_algebra k m A alg spec /\
        erh_core_test kh k A alg Es red ph /\
        (!e. e IN Es ==> x e IN ring_carrier(ring_of_integers kh)) /\
        (!e. e IN Es ==> y e IN ring_carrier(ring_of_integers kh)) /\
        rh_spectral_algebra_pass spec i (erh_core_test_eval red ph x) P /\
        rh_spectral_algebra_pass spec i (erh_core_test_eval red ph y) P
        ==> rh_spectral_algebra_pass spec i
              (erh_core_test_eval red ph (\e. ring_sub kh (x e) (y e))) P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_UPGRADE_PACKET_SPEC_HOM) THEN
  MP_TAC(SPEC_ALL ERH_CLOCK_TAG_JOB_EVAL_SUB) THEN
  ASM_SMT_TAC[RH_SPECTRAL_ALGEBRA_PASS_SUB; ERH_CORE_TEST_EVAL_HOM]);;

let ERH_CLOCK_UPGRADE_PACKET_PASS_RSUM = prove
 (`!(kh:A ring) (k:K ring) m (A:B ring) alg spec Es red ph i (s:C->bool) g P.
        rh_spectral_algebra k m A alg spec /\
        erh_core_test kh k A alg Es red ph /\ FINITE s /\
        (!t e. t IN s /\ e IN Es ==> g t e IN ring_carrier(ring_of_integers kh)) /\
        (!t. t IN s
             ==> rh_spectral_algebra_pass spec i
                   (erh_core_test_eval red ph (g t)) P)
        ==> rh_spectral_algebra_pass spec i
              (erh_core_test_eval red ph
                 (\e. ring_sum (ring_of_integers kh) s (\t. g t e))) P`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 2 DISCH_TAC THEN
  SPEC_TAC(`s:C->bool`,`s:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC) THENL
  [((REPEAT DISCH_TAC THEN REWRITE_TAC[RING_SUM_CLAUSES; RING_OF_INTEGERS]) THEN
    (ASM_SIMP_TAC[ERH_CORE_TEST_EVAL_CONST; REWRITE_RULE[RING_OF_INTEGERS] (ISPEC
      `ring_of_integers (kh:A ring)` RING_0)]) THEN
    (FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_UPGRADE_PACKET_SPEC_HOM) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [erh_core_test])) THEN
    (SUBGOAL_THEN `(red:A->K) (ring_0 kh) = ring_0 k` SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC]) THEN
    (SUBST1_TAC(MATCH_MP RING_HOMOMORPHISM_0
      (ASSUME `ring_homomorphism (k:K ring,A:B ring) alg`)) THEN
    MATCH_MP_TAC RH_SPECTRAL_ALGEBRA_PASS_ZERO THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `m:num`; `alg:K->B`] THEN
    ASM_REWRITE_TAC[]));
   (MAP_EVERY X_GEN_TAC [`t0:C`; `s:C->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
        (\e. ring_sum (ring_of_integers (kh:A ring)) (t0 INSERT s)
               (\t. (g:C->idx->A) t e)) =
      erh_core_test_eval red ph
        (\e. ring_add kh (g t0 e) (ring_sum (ring_of_integers kh) s (\t. g t e)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC ERH_CLOCK_TAG_JOB_EVAL_CONG THEN
      MAP_EVERY EXISTS_TAC [`kh:A ring`; `k:K ring`; `A:B ring`; `alg:K->B`;
                            `Es:idx->bool`] THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES; IN_INSERT; RING_OF_INTEGERS];
      ALL_TAC] THEN
    MATCH_MP_TAC ERH_CLOCK_UPGRADE_PACKET_PASS_ADD THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `m:num`; `A:B ring`; `alg:K->B`;
                          `Es:idx->bool`] THEN
    ASM_SIMP_TAC[IN_INSERT; RING_SUM; ETA_AX] THEN
    REMOVE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
    ASM_SIMP_TAC[IN_INSERT])]);;

let ERH_CLOCK_UPGRADE_PACKET_BETA_TAG_NE = prove
 (`!(kh:A ring) Q (k:K ring) red r.
        erh_digit_prime kh Q /\ field k /\
        ring_homomorphism (ring_of_integers kh,k) red /\
        ~(ring_of_num k (erh_digit_prime_q Q) = ring_0 k)
        ==> ~(red (erh_digit_prime_beta Q r) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `q = erh_digit_prime_q (Q:(A)erh_digit_prime_data)` THEN
  SUBGOAL_THEN `ring_of_num (kh:A ring) (q EXP r) IN ring_carrier(ring_of_integers kh)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[RING_OF_INTEGERS]
      (ISPEC `ring_of_integers (kh:A ring)` RING_OF_NUM)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides (ring_of_integers (kh:A ring)) (erh_digit_prime_beta Q r)
      (ring_of_num kh (q EXP r))`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM ERH_DIGIT_PRIME_RED_EQ_ZERO] THEN
    MP_TAC(ISPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `r:num`]
      ERH_DIGIT_PRIME_RED_HOM) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; RING_OF_INTEGERS; INTEGER_MOD_RING_OF_NUM;
      INT_REM_REFL];
    ALL_TAC] THEN
  ASM_SMT_TAC[ring_divides; RING_OF_INTEGERS; RING_HOMOMORPHISM_RING_OF_NUM;
    RING_HOMOMORPHISM_MUL; RING_OF_NUM_EXP; RING_HOMOMORPHISM_IN_CARRIER; RING_MUL_LZERO;
    INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM]);;

let ERH_CLOCK_UPGRADE_PACKET_RED_COMBINE = prove
 (`!(kh:A ring) (R:B ring) red (s:C->bool) u c x.
        ring_homomorphism (ring_of_integers kh,R) red /\ FINITE s /\
        u IN ring_carrier(ring_of_integers kh) /\
        (!k. k IN s ==> c k IN ring_carrier(ring_of_integers kh) /\
                        x k IN ring_carrier(ring_of_integers kh))
        ==> red (ring_mul kh u
                   (ring_sum (ring_of_integers kh) s
                      (\k. ring_mul kh (c k) (x k)))) =
            ring_mul R (red u)
              (ring_sum R s (\k. ring_mul R (red (c k)) (red (x k))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (kh:A ring)`; `R:B ring`; `red:A->B`;
                 `s:C->bool`; `c:C->A`; `x:C->A`] RING_HOMOMORPHISM_SUM_MUL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_MUL;
    RING_OF_INTEGERS; RING_SUM]);;

let ERH_CLOCK_UPGRADE_PACKET_OK = prove
 (`!(kh:A ring).
     (!x y. x IN ring_carrier(ring_of_integers kh) /\
            y IN ring_carrier(ring_of_integers kh)
            ==> ring_add kh x y IN ring_carrier(ring_of_integers kh)) /\
     (!x y. x IN ring_carrier(ring_of_integers kh) /\
            y IN ring_carrier(ring_of_integers kh)
            ==> ring_mul kh x y IN ring_carrier(ring_of_integers kh)) /\
     (!x y. x IN ring_carrier(ring_of_integers kh) /\
            y IN ring_carrier(ring_of_integers kh)
            ==> ring_sub kh x y IN ring_carrier(ring_of_integers kh)) /\
     (!x n. x IN ring_carrier(ring_of_integers kh)
            ==> ring_pow kh x n IN ring_carrier(ring_of_integers kh)) /\
     ring_0 kh IN ring_carrier(ring_of_integers kh) /\
     ring_1 kh IN ring_carrier(ring_of_integers kh)`,
  ASM_SMT_TAC[RING_ADD; RING_MUL; RING_SUB; RING_POW; RING_0; RING_1; RING_OF_INTEGERS]);;

let ERH_CLOCK_UPGRADE_PACKET_SUM_ID = prove
 (`!(kh:A ring) (s:C->bool) c bt r G Y.
     FINITE s /\ G IN ring_carrier kh /\ Y IN ring_carrier kh /\
     (!k. k IN s ==> c k IN ring_carrier kh /\ bt k IN ring_carrier kh /\
                     r k IN ring_carrier kh)
     ==> ring_sum kh s
           (\k. ring_mul kh (c k)
                  (ring_sub kh (ring_mul kh G (ring_mul kh (bt k) Y)) (r k))) =
         ring_sub kh
           (ring_mul kh (ring_mul kh G Y)
              (ring_sum kh s (\k. ring_mul kh (c k) (bt k))))
           (ring_sum kh s (\k. ring_mul kh (c k) (r k)))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum kh (s:C->bool)
      (\k. ring_sub (kh:A ring)
             (ring_mul kh (ring_mul kh G Y) (ring_mul kh (c k) (bt k)))
             (ring_mul kh (c k) (r k)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:C`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN RING_TAC;
    ASM_SMT_TAC[RING_SUM_SUB; RING_MUL; RING_SUM_LMUL]]);;

let ERH_CLOCK_UPGRADE_PACKET_ENDPOINT_ID = prove
 (`!(kh:A ring) bt w X Y u G R.
     bt IN ring_carrier kh /\ w IN ring_carrier kh /\ X IN ring_carrier kh /\
     Y IN ring_carrier kh /\ u IN ring_carrier kh /\ G IN ring_carrier kh /\
     R IN ring_carrier kh /\ ring_mul kh u G = bt
     ==> ring_sub kh (ring_mul kh bt w) (ring_mul kh u R) =
         ring_add kh (ring_mul kh bt (ring_sub kh w (ring_mul kh X Y)))
           (ring_mul kh u (ring_sub kh (ring_mul kh (ring_mul kh G Y) X) R))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN RING_TAC);;

let ERH_CLOCK_UPGRADE_PACKET_SUM_ID_OK = prove
 (`!(kh:A ring) (s:C->bool) c bt r G Y.
     FINITE s /\ G IN ring_carrier(ring_of_integers kh) /\
     Y IN ring_carrier(ring_of_integers kh) /\
     (!k. k IN s ==> c k IN ring_carrier(ring_of_integers kh) /\
                     bt k IN ring_carrier(ring_of_integers kh) /\
                     r k IN ring_carrier(ring_of_integers kh))
     ==> ring_sum (ring_of_integers kh) s
           (\k. ring_mul kh (c k)
                  (ring_sub kh (ring_mul kh G (ring_mul kh (bt k) Y)) (r k))) =
         ring_sub kh
           (ring_mul kh (ring_mul kh G Y)
              (ring_sum (ring_of_integers kh) s (\k. ring_mul kh (c k) (bt k))))
           (ring_sum (ring_of_integers kh) s (\k. ring_mul kh (c k) (r k)))`,
  GEN_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (kh:A ring)` ERH_CLOCK_UPGRADE_PACKET_SUM_ID) THEN
  REWRITE_TAC[RING_OF_INTEGERS]);;

let ERH_CLOCK_UPGRADE_PACKET_ENDPOINT_ID_OK = prove
 (`!(kh:A ring) bt w X Y u G R.
     bt IN ring_carrier(ring_of_integers kh) /\
     w IN ring_carrier(ring_of_integers kh) /\
     X IN ring_carrier(ring_of_integers kh) /\
     Y IN ring_carrier(ring_of_integers kh) /\
     u IN ring_carrier(ring_of_integers kh) /\
     G IN ring_carrier(ring_of_integers kh) /\
     R IN ring_carrier(ring_of_integers kh) /\ ring_mul kh u G = bt
     ==> ring_sub kh (ring_mul kh bt w) (ring_mul kh u R) =
         ring_add kh (ring_mul kh bt (ring_sub kh w (ring_mul kh X Y)))
           (ring_mul kh u (ring_sub kh (ring_mul kh (ring_mul kh G Y) X) R))`,
  ASM_SMT_TAC[ERH_CLOCK_UPGRADE_PACKET_ENDPOINT_ID; RING_OF_INTEGERS]);;

let ERH_CLOCK_UPGRADE_PACKET_MEM_RULES =
  CONJUNCTS(SPEC_ALL ERH_CLOCK_UPGRADE_PACKET_OK);;

let rec ERH_CLOCK_UPGRADE_PACKET_MEM_TAC g =
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   MATCH_ACCEPT_TAC RING_SUM ORELSE
   FIRST (map MATCH_ACCEPT_TAC (snd(chop_list 4 ERH_CLOCK_UPGRADE_PACKET_MEM_RULES))) ORELSE
   (FIRST (map MATCH_MP_TAC (fst(chop_list 4 ERH_CLOCK_UPGRADE_PACKET_MEM_RULES))) THEN
    REPEAT CONJ_TAC THEN ERH_CLOCK_UPGRADE_PACKET_MEM_TAC) ORELSE
   (ASM_SIMP_TAC[] THEN NO_TAC)) g;;

let ERH_CLOCK_UPGRADE_PACKET_INT_TAC =
  REWRITE_TAC[rh_clock_upgrade_batch_back] THEN REPEAT STRIP_TAC THEN
  ERH_CLOCK_UPGRADE_PACKET_MEM_TAC;;

let ERH_CLOCK_UPGRADE_PACKET_PASS_TAC th =
  MATCH_MP_TAC th THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `rh_primes_scale_m s`; `A:B ring`; `alg:K->B`;
    `rh_view_carrier (Tv:(real^2)view)`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY ERH_CLOCK_UPGRADE_PACKET_INT_TAC;;

let ERH_CLOCK_UPGRADE_BATCH_CORRECT = prove
 (`!(kh:A ring) Q sa s C n (b:(A)erh_clock_upgrade_batch) j a jj Tv f
    (r:idx->idx->A) (kty:K->bool) (bty:B->bool) (hty:H->bool) (lty:L->bool).
        erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q Q) sa s /\
        erh_clock_upgrade_batch kh Q s C n b kty bty hty lty /\
        j IN rh_digit s /\ ~rh_digit_low s j /\
        a IN erh_resonance_seed_bank_big_w (erh_clock_upgrade_batch_bank b) /\
        jj < n /\
        rh_birth_state Tv /\
        rh_birth_hom (erh_clock_upgrade_batch_start b) Tv f /\
        (!k. k IN erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b)
             ==> erh_clock_job_success (erh_clock_upgrade_batch_p Q s b) kh
                   (erh_clock_upgrade_batch_gamma Q s b)
                   (erh_clock_job_comap f
                      (erh_clock_upgrade_batch_job b a jj k))
                   Tv (erh_clock_upgrade_batch_eta kh Q s b) (\e. r e k)
                   kty bty)
        ==> erh_clock_upgrade_correct kh Q s j (erh_clock_upgrade_batch_sz b)
              Tv
              (rh_clock_bits_idx
                 (erh_resonance_seed_bank_big_x (erh_clock_upgrade_batch_bank b))
                 n (erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b))
                 (erh_clock_upgrade_batch_p Q s b))
              (erh_clock_upgrade_batch_lows b f)
              (\e. erh_resonance_seed_bank_w (erh_clock_upgrade_batch_bank b) a
                     jj (rh_clock_upgrade_batch_back f e))
              (\e. erh_clock_upgrade_batch_combine kh Q s b j (r e))
              kty bty`,
  ((REPEAT GEN_TAC THEN REWRITE_TAC[erh_clock_job_success; erh_clock_upgrade_batch_eta] THEN
  REPEAT STRIP_TAC THEN ERH_CLOCK_UPGRADE_PACKET_UNFOLD_TAC) THEN
  (SUBGOAL_THEN `erh_resonance_seed_bank_key (erh_clock_upgrade_batch_bank b) a IN
                erh_resonance_seed_bank_big_x
                  (erh_clock_upgrade_batch_bank (b:(A)erh_clock_upgrade_batch))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!x. x IN rh_view_carrier (Tv:(real^2)view) ==>
     (f:idx->idx) x IN ixprod (rh_view_carrier (erh_clock_upgrade_batch_base b))
                   (rh_view_carrier (erh_clock_bits_fresh
                      (erh_clock_upgrade_batch_bits (b:(A)erh_clock_upgrade_batch))))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_birth_hom; erh_clock_upgrade_batch_start; RH_VIEW_REL_PROD];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `prime (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) /\
     (!N. ring_homomorphism
            (ring_of_integers (kh:A ring),integer_mod_ring (erh_digit_prime_q Q EXP N))
            (erh_digit_prime_red Q N))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_PRIME_PRIME_Q; ERH_DIGIT_PRIME_RED_HOM]; ALL_TAC]) THEN
  (SUBGOAL_THEN `FINITE (rh_clock_bits_idx (erh_resonance_seed_bank_big_x
    (erh_clock_upgrade_batch_bank b))
                  n (erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b))
                  (erh_clock_upgrade_batch_p Q s (b:(A)erh_clock_upgrade_batch)))`
                    ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_clock_bits_idx; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS];
      ALL_TAC]) THEN
  (SUBGOAL_THEN
    `!e kk. e IN rh_view_carrier (Tv:(real^2)view) /\
            kk IN erh_clock_bits_big_bit
                    (erh_clock_upgrade_batch_bits (b:(A)erh_clock_upgrade_batch))
            ==> (r:idx->idx->A) e kk IN ring_carrier(ring_of_integers kh)`
   ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_width_le];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
    `!kk. kk IN erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits
      (b:(A)erh_clock_upgrade_batch))
          ==> erh_clock_bits_c (erh_clock_upgrade_batch_bits b) kk IN
              ring_carrier(ring_of_integers kh)`
   ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_width_le];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `erh_clock_upgrade_batch_u (kh:A ring) Q s b j IN
                 ring_carrier(ring_of_integers kh)` ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_clock_upgrade_batch_u; ERH_DIGIT_PRIME_WIDTH_QUOT_POW; erh_width_le];
    ALL_TAC]) THEN
  (REWRITE_TAC[erh_clock_upgrade_correct] THEN REPEAT CONJ_TAC)) THENL
  [(X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[erh_clock_upgrade_batch_combine; erh_clock_upgrade_batch_u] THEN
  MATCH_MP_TAC ERH_WIDTH_LE_MONO THEN
  EXISTS_TAC `(&j * erh_digit_prime_c (kh:A ring) Q -
               &(rh_clock_params_d (erh_clock_upgrade_batch_p Q s
                 (b:(A)erh_clock_upgrade_batch))) *
               (&(rh_clock_params_r (erh_clock_upgrade_batch_p Q s b)) *
                erh_digit_prime_c kh Q) +
               (&(rh_clock_params_d (erh_clock_upgrade_batch_p Q s b)) + &1) *
               erh_digit_prime_cc Q) +
              ((&(rh_clock_params_big_b (erh_clock_upgrade_batch_p Q s b)) pow 2 +
                rh_clock_job_width_goal (erh_clock_upgrade_batch_p Q s b)
                  (&(rh_clock_params_r (erh_clock_upgrade_batch_p Q s b)) *
                   erh_digit_prime_c kh Q)) +
               &(rh_clock_params_big_b (erh_clock_upgrade_batch_p Q s b)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_PRIME_WIDTH_QUOT_POW; ERH_WIDTH_LE_SUM_OF_CARD; RING_OF_INTEGERS;
     ERH_WIDTH_LE_MUL; ERH_CLOCK_UPGRADE_PACKET_P_FIELDS; REAL_OF_NUM_POW;
     ERH_CLOCK_UPGRADE_SIZE_BITS_LE_EXP];
    ASM_SMT_TAC[erh_clock_upgrade_batch_p; ERH_CLOCK_UPGRADE_SIZE_WIDTH_PACKET]]);
   ((MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
  EXISTS_TAC `\e. ring_mul (integer_mod_ring (erh_digit_prime_q
    (Q:(A)erh_digit_prime_data) EXP rh_primes_scale_n s))
      (erh_digit_prime_red Q (rh_primes_scale_n s) (erh_clock_upgrade_batch_u (kh:A
        ring) Q s (b:(A)erh_clock_upgrade_batch) j))
      (group_sum (ring_additive_group (integer_mod_ring (erh_digit_prime_q Q EXP
        rh_primes_scale_n s)))
         (erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b))
         (\kk. ring_mul (integer_mod_ring (erh_digit_prime_q Q EXP rh_primes_scale_n s))
                 (erh_digit_prime_red Q (rh_primes_scale_n s)
                    (erh_clock_bits_c (erh_clock_upgrade_batch_bits b) kk))
                 (erh_digit_prime_red Q (rh_primes_scale_n s)
                    ((r:idx->idx->A) e kk))))` THEN
  CONJ_TAC THENL [ALL_TAC; X_GEN_TAC `e:idx` THEN
    ASM_SIMP_TAC[ERH_VIEW_REL_WITH_LOWS; GROUP_SUM_RING_ADDITIVE_GROUP;
                 erh_clock_upgrade_batch_combine] THEN DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ERH_CLOCK_UPGRADE_PACKET_RED_COMBINE THEN
  ASM_SIMP_TAC[]]) THEN
  (MATCH_MP_TAC RH_VIEW_KNOWS_CONST_MUL THEN
  ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; EXP_EQ_0; PRIME_IMP_NZ]) THEN
  (CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_SUM THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP] THEN
  X_GEN_TAC `kk:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_CONST_MUL THEN
  ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; EXP_EQ_0; PRIME_IMP_NZ] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC]) THEN
  (FIRST_ASSUM(MP_TAC o SPEC `kk:idx` o
    check (RH_CLOCK_UPGRADE_PACKET_HAS_CONST "erh_clock_job_peel")) THEN
  REWRITE_TAC[ASSUME `kk IN erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits
    (b:(A)erh_clock_upgrade_batch))`] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[erh_clock_job_peel; ERH_CLOCK_UPGRADE_PACKET_P_FIELDS] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`rh_primes_scale_n s`; `erh_digit_prime_red (Q:(A)erh_digit_prime_data)
     (rh_primes_scale_n s)`;
    `erh_view_with_lows (Q:(A)erh_digit_prime_data) (Tv:(real^2)view)
       (rh_clock_bits_idx
          (erh_resonance_seed_bank_big_x (erh_clock_upgrade_batch_bank
            (b:(A)erh_clock_upgrade_batch)))
          n (erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b))
          (erh_clock_upgrade_batch_p Q s b))
       (erh_clock_upgrade_batch_lows b f)`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC) THEN
  (CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_CENTER_MONO THEN REWRITE_TAC[ERH_VIEW_LE_WITH_LOWS];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[erh_clock_job_comap; erh_clock_job_pad; erh_clock_upgrade_batch_job] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[erh_clock_job_pad] THEN
  SUBGOAL_THEN `vector[rh_clock_params_v (erh_clock_upgrade_batch_p
    (Q:(A)erh_digit_prime_data) s (b:(A)erh_clock_upgrade_batch)); &0]:real^2 =
                rh_clock_params_v (erh_clock_upgrade_batch_p Q s b) % rh_axis`
  SUBST1_TAC THENL
   [SIMP_TAC[rh_axis; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT] THEN
    REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC RH_VIEW_HOLDS_PULL THEN
  EXISTS_TAC `rh_view_center (erh_view_with_lows (Q:(A)erh_digit_prime_data)
     (rh_view_prod (erh_clock_upgrade_batch_base b)
                   (erh_clock_bits_fresh (erh_clock_upgrade_batch_bits
                     (b:(A)erh_clock_upgrade_batch))))
     (rh_clock_bits_idx
        (erh_resonance_seed_bank_big_x (erh_clock_upgrade_batch_bank b))
        n (erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b))
        (erh_clock_upgrade_batch_p Q s b))
     (erh_clock_bits_low (erh_clock_upgrade_batch_bits b)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_HAS_HOLDS; ERH_CLOCK_UPGRADE_PACKET_P_FIELDS];
    ALL_TAC]) THEN
  (ASM_SIMP_TAC[ERH_VIEW_CENTER_WITH_LOWS; ERH_VIEW_COMAP_WITH_LOWS; ERH_VIEW_REL_WITH_LOWS;
     RH_VIEW_REL_CENTER; erh_clock_upgrade_batch_lows] THEN
  MATCH_MP_TAC ERH_VIEW_WITH_LOWS_MONO THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `rh_birth_hom (erh_clock_upgrade_batch_start
    (b:(A)erh_clock_upgrade_batch)) Tv f` THEN
  SIMP_TAC[rh_birth_hom; erh_clock_upgrade_batch_start]));
   (((REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_tag_test]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_tag_test_good]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_UPGRADE_PACKET_SPEC_HOM) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [erh_core_test])) THEN
  (SUBGOAL_THEN `!e. e IN rh_view_carrier (Tv:(real^2)view)
                    ==> rh_clock_upgrade_batch_back f e IN
                        rh_view_carrier (erh_clock_upgrade_batch_base
                          (b:(A)erh_clock_upgrade_batch))`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_clock_upgrade_batch_back] THEN ASM_SMT_TAC[TR_BASIC_IN_IXPROD;
     TR_BASIC_IXPAIR];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `erh_core_test (kh:A ring) (k:K ring) (A:B ring) (alg:K->B)
      (rh_view_carrier (erh_clock_upgrade_batch_base (b:(A)erh_clock_upgrade_batch)))
        (red:A->K)
      (rh_core_test_project (ph:(idx->K)->B) (rh_clock_upgrade_batch_back f)) /\
    rh_core_test_available k (spec:num->B->momentum->bool) (rh_primes_scale_m s)
      (rh_core_test_project ph (rh_clock_upgrade_batch_back f))
      (erh_clock_upgrade_batch_base b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_CORE_TEST_PROJECT; RH_CORE_TEST_AVAILABLE_PROJECT;
      ERH_CLOCK_UPGRADE_BATCH_BASE_LE];
    ALL_TAC])) THEN
  ((SUBGOAL_THEN `~((red:A->K) (erh_clock_upgrade_batch_gamma
    (Q:(A)erh_digit_prime_data) s (b:(A)erh_clock_upgrade_batch)) = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[erh_clock_upgrade_batch_gamma; ERH_CLOCK_UPGRADE_PACKET_BETA_TAG_NE];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `&1 / &(rh_primes_scale_b s) <= l /\ l <= &(rh_primes_scale_b s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_scale; rh_primes_regular_l; IN_REAL_INTERVAL];
    ALL_TAC]) THEN
  (FIRST_ASSUM(MP_TAC o SPEC `l:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC))) THEN
  (SUBGOAL_THEN
   `!kk. kk IN erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits
     (b:(A)erh_clock_upgrade_batch))
         ==> (!PP. rh_clock_sector_endpoint
                    (erh_resonance_seed_bank_iw (erh_clock_upgrade_batch_bank b) a) PP
                  ==> rh_spectral_algebra_pass (spec:num->B->momentum->bool)
                        (rh_primes_scale_m s)
                        (erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
                           (\e. ring_sub (kh:A ring)
                                  (ring_mul kh
                                     (ring_pow kh (erh_clock_upgrade_batch_gamma
                                       (Q:(A)erh_digit_prime_data) s b)
                                        (rh_clock_params_d (erh_clock_upgrade_batch_p Q
                                          s b)))
                                     (ring_mul kh
                                        (erh_clock_bits_bit (erh_clock_upgrade_batch_bits b)
                                           (erh_resonance_seed_bank_key
                                             (erh_clock_upgrade_batch_bank b) a)
                                           jj kk (f e))
                                        (erh_resonance_seed_bank_y
                                          (erh_clock_upgrade_batch_bank b) a jj
                                           (ixfst (f e)))))
                                  ((r:idx->idx->A) e kk))) PP) /\
             (!PP. rh_momentum_clock_horiz PP /\
                  ~rh_clock_sector_endpoint
                     (erh_resonance_seed_bank_iw (erh_clock_upgrade_batch_bank b) a) PP
                  ==> rh_spectral_algebra_pass spec (rh_primes_scale_m s)
                        (erh_core_test_eval red ph (\e. r e kk)) PP)`
  ASSUME_TAC THENL
   [X_GEN_TAC `kk:idx` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `kk:idx` o
      check (RH_CLOCK_UPGRADE_PACKET_HAS_CONST "erh_clock_job_peel")) THEN
    REWRITE_TAC[ASSUME `kk IN erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits
      (b:(A)erh_clock_upgrade_batch))`] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[erh_clock_job_tag; ERH_CLOCK_UPGRADE_PACKET_P_FIELDS] THEN
    DISCH_THEN(MP_TAC o SPECL [`k:K ring`; `A:B ring`; `alg:K->B`;
      `spec:num->B->momentum->bool`; `red:A->K`; `ph:(idx->K)->B`; `i0:num`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GSYM(CONJUNCT2(CONJUNCT2
        (SPEC_ALL ERH_CLOCK_UPGRADE_PACKET_P_FIELDS)))] THEN
      ((X_GEN_TAC `PP:momentum` THEN
  MP_TAC(SPEC `rh_momentum_s PP` LIB_EREAL_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LIB_EREAL_LE] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `&0 <= rh_clock_params_b (erh_clock_upgrade_batch_p
    (Q:(A)erh_digit_prime_data) s (b:(A)erh_clock_upgrade_batch))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_clock_params_b; REAL_LE_DIV; REAL_POS; REAL_LE_MUL];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:real`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    STRIP_TAC])) THEN
    ((SUBGOAL_THEN
   `rh_clock_bits_ix (erh_resonance_seed_bank_key (erh_clock_upgrade_batch_bank
     (b:(A)erh_clock_upgrade_batch)) a)
       jj kk i0 IN
    rh_clock_bits_idx (erh_resonance_seed_bank_big_x (erh_clock_upgrade_batch_bank b))
      n (erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b))
      (erh_clock_upgrade_batch_p (Q:(A)erh_digit_prime_data) s b)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_bits_idx; rh_clock_bits_ix; TR_BASIC_IXPAIR_IN_IXPROD;
      TR_BASIC_IN_IXNUMS];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
      (erh_clock_job_low (kh:A ring) (erh_clock_upgrade_batch_gamma
        (Q:(A)erh_digit_prime_data) s (b:(A)erh_clock_upgrade_batch))
         (erh_clock_job_comap f (erh_clock_upgrade_batch_job b a jj kk)) i0) =
    erh_core_test_eval red ph
      (erh_low_x (erh_clock_upgrade_batch_lows b f
         (rh_clock_bits_ix (erh_resonance_seed_bank_key (erh_clock_upgrade_batch_bank b) a)
            jj kk i0)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ERH_CLOCK_TAG_JOB_EVAL_CONG THEN
    MAP_EVERY EXISTS_TAC [`kh:A ring`; `k:K ring`; `A:B ring`; `alg:K->B`;
                          `rh_view_carrier (Tv:(real^2)view)`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[erh_clock_job_low; erh_clock_job_comap; erh_clock_job_bit;
                erh_clock_job_pad; erh_clock_upgrade_batch_job;
                erh_clock_upgrade_batch_lows; ERH_LOW_X_COMAP;
                erh_clock_upgrade_batch_gamma] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_SIMP_TAC[erh_clock_job_bit; erh_clock_job_pad];
    ALL_TAC])) THEN
    (FIRST_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `x:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[erh_clock_upgrade_batch_lows; ERH_LOW_BIG_S_COMAP; INTERIOR_OF_SUBSET];
    ASM_SIMP_TAC[erh_clock_upgrade_batch_lows; erh_low_dest;
      RH_MOMENTUM_COORD_SMUL; RH_CLOCK_UPGRADE_COORD_AXIS; lib_ereal_cmul; LIB_EREAL_LT;
      ERH_LOW_V_COMAP] THEN
    ASM_SMT_TAC[]]);
      ALL_TAC] THEN
    REWRITE_TAC[erh_clock_job_comap; erh_clock_job_bit; erh_clock_job_y;
                erh_clock_job_pitch; erh_clock_upgrade_batch_job] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_SIMP_TAC[erh_clock_job_bit; erh_clock_job_y; erh_clock_job_pitch;
      rh_clock_pitch_iw];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `ring_mul (kh:A ring) (erh_clock_upgrade_batch_u kh Q s (b:(A)erh_clock_upgrade_batch) j)
      (ring_pow kh (erh_clock_upgrade_batch_gamma (Q:(A)erh_digit_prime_data) s b)
         (rh_clock_params_d (erh_clock_upgrade_batch_p Q s b))) =
    erh_digit_prime_beta Q j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[erh_clock_upgrade_batch_u; erh_clock_upgrade_batch_gamma;
      ERH_DIGIT_PRIME_QUOT_POW_MUL; erh_clock_upgrade_batch_p;
      ERH_CLOCK_UPGRADE_SIZE_DEPTH_LE];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `erh_digit_prime_beta (Q:(A)erh_digit_prime_data) j IN ring_carrier(ring_of_integers
     (kh:A ring)) /\
    erh_clock_upgrade_batch_gamma Q s (b:(A)erh_clock_upgrade_batch) IN
      ring_carrier(ring_of_integers kh) /\
    (!e. e IN rh_view_carrier (Tv:(real^2)view)
         ==> erh_resonance_seed_bank_w (erh_clock_upgrade_batch_bank b) a jj
               (ixfst ((f:idx->idx) e)) IN ring_carrier(ring_of_integers kh) /\
             erh_resonance_seed_bank_x (erh_clock_upgrade_batch_bank b)
               (erh_resonance_seed_bank_key (erh_clock_upgrade_batch_bank b) a) jj
               (ixfst ((f:idx->idx) e)) IN ring_carrier(ring_of_integers kh) /\
             erh_resonance_seed_bank_y (erh_clock_upgrade_batch_bank b) a jj
               (ixfst ((f:idx->idx) e)) IN ring_carrier(ring_of_integers kh)) /\
    (!e kk. e IN rh_view_carrier Tv /\
            kk IN erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b)
            ==> erh_clock_bits_bit (erh_clock_upgrade_batch_bits b)
                  (erh_resonance_seed_bank_key (erh_clock_upgrade_batch_bank b) a) jj kk
                  (f e) IN ring_carrier(ring_of_integers kh))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_PRIME_BETA_IN; erh_clock_upgrade_batch_gamma;
     rh_clock_upgrade_batch_back; ERH_CLOCK_UPGRADE_PACKET_OK];
    ALL_TAC]) THEN
  (ASM_CASES_TAC
   `rh_clock_sector_endpoint
      (erh_resonance_seed_bank_iw (erh_clock_upgrade_batch_bank
        (b:(A)erh_clock_upgrade_batch)) a) P` THENL
   [(SUBGOAL_THEN
   `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
      (\e. ring_sub (kh:A ring)
             (ring_mul kh (erh_digit_prime_beta (Q:(A)erh_digit_prime_data) j)
                (erh_resonance_seed_bank_w (erh_clock_upgrade_batch_bank
                  (b:(A)erh_clock_upgrade_batch)) a jj
                   (rh_clock_upgrade_batch_back f e)))
             (erh_clock_upgrade_batch_combine kh Q s b j ((r:idx->idx->A) e))) =
    erh_core_test_eval red ph
      (\e. ring_add kh
             (ring_mul kh (erh_digit_prime_beta Q j)
                (ring_sub kh
                   (erh_resonance_seed_bank_w (erh_clock_upgrade_batch_bank b) a jj
                     (ixfst (f e)))
                   (ring_mul kh
                      (erh_resonance_seed_bank_x (erh_clock_upgrade_batch_bank b)
                         (erh_resonance_seed_bank_key (erh_clock_upgrade_batch_bank b) a) jj
                         (ixfst (f e)))
                      (erh_resonance_seed_bank_y (erh_clock_upgrade_batch_bank b) a jj
                         (ixfst (f e))))))
             (ring_mul kh (erh_clock_upgrade_batch_u kh Q s b j)
                (ring_sum (ring_of_integers kh)
                   (erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits b))
                   (\kk. ring_mul kh (erh_clock_bits_c (erh_clock_upgrade_batch_bits b) kk)
                           (ring_sub kh
                              (ring_mul kh
                                 (ring_pow kh (erh_clock_upgrade_batch_gamma Q s b)
                                    (rh_clock_params_d (erh_clock_upgrade_batch_p Q s b)))
                                 (ring_mul kh
                                    (erh_clock_bits_bit (erh_clock_upgrade_batch_bits b)
                                       (erh_resonance_seed_bank_key
                                         (erh_clock_upgrade_batch_bank b) a)
                                       jj kk (f e))
                                    (erh_resonance_seed_bank_y
                                      (erh_clock_upgrade_batch_bank b) a jj
                                       (ixfst (f e)))))
                              (r e kk))))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ERH_CLOCK_TAG_JOB_EVAL_CONG THEN
  MAP_EVERY EXISTS_TAC [`kh:A ring`; `k:K ring`; `A:B ring`; `alg:K->B`;
                        `rh_view_carrier (Tv:(real^2)view)`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[erh_clock_upgrade_batch_combine; rh_clock_upgrade_batch_back] THEN
  SUBGOAL_THEN
   `ring_sum (ring_of_integers (kh:A ring)) (erh_clock_bits_big_bit
     (erh_clock_upgrade_batch_bits (b:(A)erh_clock_upgrade_batch)))
      (\t. ring_mul kh (erh_clock_bits_c (erh_clock_upgrade_batch_bits b) t)
             (erh_clock_bits_bit (erh_clock_upgrade_batch_bits b)
                (erh_resonance_seed_bank_key (erh_clock_upgrade_batch_bank b) a) jj t
                ((f:idx->idx) e))) =
    erh_resonance_seed_bank_x (erh_clock_upgrade_batch_bank b)
      (erh_resonance_seed_bank_key (erh_clock_upgrade_batch_bank b) a) jj (ixfst (f e))`
  ASSUME_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kh:A ring`; `erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits
     (b:(A)erh_clock_upgrade_batch))`;
    `erh_clock_bits_c (erh_clock_upgrade_batch_bits (b:(A)erh_clock_upgrade_batch))`;
    `\t. erh_clock_bits_bit (erh_clock_upgrade_batch_bits (b:(A)erh_clock_upgrade_batch))
           (erh_resonance_seed_bank_key (erh_clock_upgrade_batch_bank b) a) jj t
           ((f:idx->idx) e)`;
    `\t. (r:idx->idx->A) e t`;
    `ring_pow (kh:A ring) (erh_clock_upgrade_batch_gamma (Q:(A)erh_digit_prime_data) s
      (b:(A)erh_clock_upgrade_batch))
       (rh_clock_params_d (erh_clock_upgrade_batch_p Q s b))`;
    `erh_resonance_seed_bank_y (erh_clock_upgrade_batch_bank
      (b:(A)erh_clock_upgrade_batch)) a jj
       (ixfst ((f:idx->idx) e))`]
    ERH_CLOCK_UPGRADE_PACKET_SUM_ID_OK) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ERH_CLOCK_UPGRADE_PACKET_MEM_TAC; ERH_CLOCK_UPGRADE_PACKET_MEM_TAC;
      ASM_SMT_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  POP_ASSUM SUBST1_TAC THEN
  MATCH_MP_TAC ERH_CLOCK_UPGRADE_PACKET_ENDPOINT_ID_OK THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ERH_CLOCK_UPGRADE_PACKET_MEM_TAC;
    ALL_TAC]) THEN
  ERH_CLOCK_UPGRADE_PACKET_PASS_TAC ERH_CLOCK_UPGRADE_PACKET_PASS_ADD THENL
   [ERH_CLOCK_UPGRADE_PACKET_PASS_TAC ERH_CLOCK_UPGRADE_PACKET_PASS_SMUL THEN
  FIRST_ASSUM(MP_TAC o SPECL
    [`k:K ring`; `A:B ring`; `alg:K->B`; `spec:num->B->momentum->bool`;
     `red:A->K`;
     `rh_core_test_project (ph:(idx->K)->B) (rh_clock_upgrade_batch_back f)`] o
    check (fun th ->
      RH_CLOCK_UPGRADE_PACKET_HAS_CONST "erh_resonance_seed_bank_x" th &&
      RH_CLOCK_UPGRADE_PACKET_HAS_CONST "rh_clock_sector_endpoint" th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ERH_CORE_TEST_PROJECT_EVAL; rh_clock_upgrade_batch_back] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC];
    REWRITE_TAC[erh_clock_upgrade_batch_combine; rh_clock_upgrade_batch_back] THEN
  ERH_CLOCK_UPGRADE_PACKET_PASS_TAC ERH_CLOCK_UPGRADE_PACKET_PASS_SUB THENL
   [ERH_CLOCK_UPGRADE_PACKET_PASS_TAC ERH_CLOCK_UPGRADE_PACKET_PASS_SMUL THEN
    FIRST_ASSUM(MP_TAC o SPECL
      [`k:K ring`; `A:B ring`; `alg:K->B`; `spec:num->B->momentum->bool`;
       `red:A->K`;
       `rh_core_test_project (ph:(idx->K)->B) (rh_clock_upgrade_batch_back f)`] o
      check (fun th ->
        RH_CLOCK_UPGRADE_PACKET_HAS_CONST "erh_resonance_seed_bank_w" th &&
        RH_CLOCK_UPGRADE_PACKET_HAS_CONST "rh_momentum_clock_horiz" th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ERH_CORE_TEST_PROJECT_EVAL; rh_clock_upgrade_batch_back] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC]] THEN
  ERH_CLOCK_UPGRADE_PACKET_PASS_TAC ERH_CLOCK_UPGRADE_PACKET_PASS_SMUL THEN
  ERH_CLOCK_UPGRADE_PACKET_PASS_TAC ERH_CLOCK_UPGRADE_PACKET_PASS_RSUM THEN
  X_GEN_TAC `t:idx` THEN DISCH_TAC THEN BETA_TAC THEN
  ERH_CLOCK_UPGRADE_PACKET_PASS_TAC ERH_CLOCK_UPGRADE_PACKET_PASS_SMUL THEN
  FIRST_ASSUM(MP_TAC o SPEC `t:idx` o
    check (fun th ->
      RH_CLOCK_UPGRADE_PACKET_HAS_CONST "rh_clock_sector_endpoint" th &&
      RH_CLOCK_UPGRADE_PACKET_HAS_CONST "erh_clock_upgrade_batch_gamma" th)) THEN
  REWRITE_TAC[ASSUME `t IN erh_clock_bits_big_bit (erh_clock_upgrade_batch_bits
    (b:(A)erh_clock_upgrade_batch))`] THEN
  DISCH_THEN(fun th -> MAP_FIRST MATCH_MP_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[]))]);;
