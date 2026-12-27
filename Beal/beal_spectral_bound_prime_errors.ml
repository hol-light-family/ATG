(* ========================================================================= *)
(* The primes of a logarithmic range, the uniform Mertens estimate           *)
(* beal_sb_echo_clear u e above u, its consequences for the sums of the      *)
(* echo depths and of the echo amounts over the primes of a range, the       *)
(* rebate of a calibration state at a prime and the lower bound of the sum   *)
(* of the rebates of a regular state.                                        *)
(*                                                                           *)
(*   beal_sb_echo_primes u w         the primes p with u <= log(&p) < w      *)
(*     BEAL_SB_ECHO_MEM_PRIMES       membership in it                        *)
(*     BEAL_SB_ECHO_PRIMES_FINITE, _PRIMES_PRIME                             *)
(*                                   it is a finite set of primes            *)
(*     BEAL_SB_ECHO_PRIMES           the set in the form of the prime        *)
(*                                   estimate                                *)
(*   beal_sb_echo_clear u e          the uniform Mertens estimate above u    *)
(*                                   with the error e                        *)
(*   BEAL_SB_ECHO_CLEAR_SUM_DEPTH    the upper bound of the sum of the echo  *)
(*                                   depths over the primes of a range       *)
(*   BEAL_SB_ECHO_MEM_LOG            &p * (kappa * t) IN beal_band_set E in  *)
(*                                   terms of log(&p)                        *)
(*   BEAL_SB_ECHO_CLEAR_SUM_AMOUNT   the lower bound of the sum of the echo  *)
(*                                   amounts over the primes of a range      *)
(*   beal_cal_state_rebate s A st p  the rebate of the state st at p         *)
(*   BEAL_CAL_STATE_REGULAR_SUM_REBATE                                       *)
(*                                   the lower bound of the sum of the       *)
(*                                   rebates of a regular state              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A prime is p:num with prime p; a finite set of primes is a set of       *)
(*   numbers (Beal/beal_prime_estimate_error_term.ml,                        *)
(*   Beal/beal_spectral_bound_marker_error.ml). beal_sb_echo_primes u w is   *)
(*   defined as a part of beal_pe_primes w; it is the set {p | prime p /\    *)
(*   u <= log(&p) /\ log(&p) < w} (BEAL_SB_ECHO_PRIMES), the form of         *)
(*   BEAL_PE_RESULT_CLEAR_RATE.                                              *)
(* - Bands are the type beal_band, with beal_band_lo, beal_band_hi,          *)
(*   beal_band_len, beal_band_width; r in the band E is                      *)
(*   r IN beal_band_set E.                                                   *)
(* - A calibration state is st with beal_cal_state k s q A st at the field   *)
(*   type complex (Beal/beal_calibration_state.ml), with                     *)
(*   beal_cal_state_kappa st and beal_cal_state_h A st; the band of the      *)
(*   input is beal_spectral_input_band s. The expectation over x in A is     *)
(*   sum A f / &(CARD A) (0 for A empty); the sum of a real function f over  *)
(*   the old slots of x is beal_wp_multiset_sum f (beal_cal_state_old st x), *)
(*   the sum with multiplicities                                             *)
(*   (Beal/beal_window_price_support_multiset.ml); the band of a slot z is   *)
(*   beal_packet_slot_band z.                                                *)
(* - Rates: the power of g with the exponent 49000 is                        *)
(*   beal_rate_r g (&49000) (integer argument).                              *)
(* - Junk values. log (&p) and division by &p under sums over sets of        *)
(*   primes only; log of beal_band_lo E / kappa, beal_band_lo D,             *)
(*   beal_band_hi D, kappa, t at positive arguments (bands are a type,       *)
(*   &0 < kappa and &0 < t are hypotheses); CARD A with FINITE A; the echo   *)
(*   amount is an integral that is 0 for a function that is not integrable   *)
(*   (Beal/beal_spectral_bound_marker_error.ml).                             *)
(* - The estimate for the rates, BEAL_SB_EVENTUALLY_CLEAR of                 *)
(*   Beal/beal_spectral_bound_global_estimate.ml, follows directly from      *)
(*   BEAL_PE_RESULT_CLEAR_RATE and BEAL_SB_ECHO_PRIMES.                      *)
(* - BEAL_SB_ECHO_MEM_LOG has the hypothesis prime p; in                     *)
(*   BEAL_SB_ECHO_MEM_PRIMES prime p is a conjunct of the right side.        *)
(* - BEAL_CAL_STATE_REGULAR_SUM_REBATE has the standard hypotheses of a      *)
(*   state (beal_spectral_field k, beal_spectral_input k emb s, FINITE A,    *)
(*   beal_cal_state k s q A st: the multisets beal_cal_state_old st x have   *)
(*   finite support). No hypothesis ~(A = {}) (both sides are 0 for A        *)
(*   empty).                                                                 *)
(* Inputs: Beal/beal_spectral_bound_marker_error.ml (beal_sb_echo_depth,     *)
(* beal_sb_echo_amount, BEAL_SB_ECHO_SUM_AMOUNT),                            *)
(* Beal/beal_calibration_state_bounds.ml (through it the state of            *)
(* Beal/beal_calibration_state.ml: beal_cal_state, beal_cal_state_regular,   *)
(* beal_cal_state_h), Beal/beal_prime_estimate_error_term.ml                 *)
(* (beal_pe_primes), Beal/beal_prime_estimate_main.ml                        *)
(* (not used by the proofs).                                                 *)
(* Proof of BEAL_CAL_STATE_REGULAR_SUM_REBATE: for every x IN A and every    *)
(* old slot z of x the sum over the primes of the echo amount is at least    *)
(* (len - e) * (2 * width) (BEAL_SB_ECHO_CLEAR_SUM_AMOUNT with               *)
(* BEAL_CAL_STATE_REGULAR_LEN, BEAL_CAL_STATE_REGULAR_FREQ through log,      *)
(* BEAL_CAL_STATE_KAPPA_POS); the multiset sum is a finite sum over the      *)
(* support (BEAL_WP_MULTISET_SUM_SUPPORT), the sums are exchanged            *)
(* (SUM_SWAP), and beal_cal_state_h A st is the mean number of old slots.    *)
(* Arithmetic priority: real. Natural-number binders (p, q) are forced by &p *)
(* and annotated where not.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 12 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral_bound_marker_error.ml";;
needs "Beal/beal_calibration_state_bounds.ml";;
needs "Beal/beal_prime_estimate_error_term.ml";;
needs "Beal/beal_prime_estimate_main.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Echoes: the primes of a logarithmic range and the uniform Mertens         *)
(* estimate.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* Primes in a half-open range, logarithmic units *)
let beal_sb_echo_primes = new_definition
 `beal_sb_echo_primes (u:real) (w:real) =
    {p | p IN beal_pe_primes w /\ u <= log(&p) /\ log(&p) < w}`;;

let BEAL_SB_ECHO_MEM_PRIMES = prove
 (`!u w p. p IN beal_sb_echo_primes u w <=>
           prime p /\ u <= log(&p) /\ log(&p) < w`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_sb_echo_primes; IN_ELIM_THM; BEAL_PE_MEM_PRIMES] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* beal_sb_echo_primes u w is a finite set of primes *)
let BEAL_SB_ECHO_PRIMES_FINITE = prove
 (`!u w. FINITE (beal_sb_echo_primes u w)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `beal_pe_primes w` THEN
  SIMP_TAC[BEAL_PE_FINITE_PRIMES; beal_sb_echo_primes; SUBSET; IN_ELIM_THM]);;

let BEAL_SB_ECHO_PRIMES_PRIME = prove
 (`!u w p. p IN beal_sb_echo_primes u w ==> prime p`,
  SIMP_TAC[BEAL_SB_ECHO_MEM_PRIMES]);;

(* The set beal_sb_echo_primes u w in the form of                            *)
(* Beal/beal_prime_estimate_error_term.ml                                    *)
let BEAL_SB_ECHO_PRIMES = prove
 (`!u w. beal_sb_echo_primes u w =
         {p | prime p /\ u <= log(&p) /\ log(&p) < w}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; BEAL_SB_ECHO_MEM_PRIMES]);;

(* Uniform availability of a PNT estimate above u *)
let beal_sb_echo_clear = new_definition
 `beal_sb_echo_clear (u:real) (e:real) <=>
    !x y. u <= x /\ x <= y
          ==> abs(sum (beal_sb_echo_primes x y) (\p. log(&p) / &p) -
                  (y - x)) <= e`;;

let BEAL_SB_ECHO_CLEAR_SUM_DEPTH = prove
 (`!u w e D.
        beal_sb_echo_clear u e /\ u <= w
        ==> sum (beal_sb_echo_primes u w) (\p. beal_sb_echo_depth D p) <=
            &2 / beal_band_lo D * (w - u + e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_sb_echo_depth; SUM_LMUL] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_DIV; BEAL_BAND_POS; beal_sb_echo_clear]);;

let BEAL_SB_ECHO_MEM_LOG = prove
 (`!E p kappa t.
        prime p /\ &0 < kappa /\ &0 < t
        ==> (&p * (kappa * t) IN beal_band_set E <=>
             log(beal_band_lo E) - (log kappa + log t) <= log(&p) /\
             log(&p) < log(beal_band_hi E) - (log kappa + log t))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SB_ECHO_P_POS) THEN
  REWRITE_TAC[BEAL_BAND_MEM_IFF] THEN
  MP_TAC(SPEC `E:beal_band` BEAL_BAND_POS) THEN
  MP_TAC(SPEC `E:beal_band` BEAL_BAND_HI_POS) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(beal_band_lo E <= &p * (kappa * t) <=>
     log(beal_band_lo E) <= log(&p * (kappa * t))) /\
    (&p * (kappa * t) < beal_band_hi E <=>
     log(&p * (kappa * t)) < log(beal_band_hi E))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[LOG_MONO_LE; LOG_MONO_LT; REAL_LT_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_MUL; REAL_LT_MUL] THEN REAL_ARITH_TAC);;

let BEAL_SB_ECHO_CLEAR_SUM_AMOUNT = prove
 (`!u w e D kappa E.
        beal_sb_echo_clear u e /\
        &0 < kappa /\
        u <= log(beal_band_lo E / kappa) - log(beal_band_hi D) /\
        log(beal_band_lo E / kappa) - log(beal_band_lo D) + beal_band_len E <=
        w
        ==> (beal_band_len E - e) * (&2 * beal_band_width D) <=
            sum (beal_sb_echo_primes u w)
                (\p. beal_sb_echo_amount D kappa E p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_SB_ECHO_SUM_AMOUNT THEN
  ASM_REWRITE_TAC[BEAL_SB_ECHO_PRIMES_FINITE; BEAL_SB_ECHO_PRIMES_PRIME] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_BAND_MEM_POS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_BAND_MEM_IFF]) THEN
  MP_TAC(SPEC `E:beal_band` BEAL_BAND_POS) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_POS) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_HI_POS) THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC `x = log(beal_band_lo E) - (log kappa + log t)` THEN
  ABBREV_TAC `y = log(beal_band_hi E) - (log kappa + log t)` THEN
  SUBGOAL_THEN `log(beal_band_lo E / kappa) = log(beal_band_lo E) - log kappa`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MATCH_MP_TAC LOG_DIV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `log(beal_band_lo D) <= log t /\ log t <= log(beal_band_hi D)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{p | p IN beal_sb_echo_primes u w /\
         &p * (kappa * t) IN beal_band_set E} =
    beal_sb_echo_primes x y`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_SB_ECHO_MEM_PRIMES; BEAL_SB_ECHO_MEM_LOG;
     BEAL_BAND_LEN_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_BAND_LEN_POS; beal_sb_echo_clear; BEAL_BAND_LEN_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The rebate of a calibration state at a prime.                             *)
(* ------------------------------------------------------------------------- *)

(* Echo savings target at a prime, system normalization. Each old slot       *)
(* saves its resonance amount on exactly one chosen packet letter, on each   *)
(* of its two leaves.                                                        *)
let beal_cal_state_rebate = new_definition
 `beal_cal_state_rebate (s:beal_input) (A:idx->bool) (st:beal_cal_state)
                        (p:num) =
    &2 *
    sum A (\x. beal_wp_multiset_sum
                 (\z. beal_sb_echo_amount (beal_spectral_input_band s)
                        (beal_cal_state_kappa st) (beal_packet_slot_band z) p)
                 (beal_cal_state_old st x)) /
    &(CARD A)`;;

let BEAL_CAL_STATE_REGULAR_SUM_REBATE = prove
 (`!k emb s (q:num) A st g d u w e.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_cal_state_regular k s q A st g d /\
        beal_sb_echo_clear u e /\
        u <= beal_rate_r g (&49000) -
             log(beal_band_hi (beal_spectral_input_band s)) /\
        beal_rate_r g (&70000) -
        log(beal_band_lo (beal_spectral_input_band s)) +
        beal_band_len (beal_spectral_input_band s) <= w
        ==> &4 * beal_band_width (beal_spectral_input_band s) *
            (beal_band_len (beal_spectral_input_band s) - e) *
            beal_cal_state_h A st <=
            sum (beal_sb_echo_primes u w)
                (\p. beal_cal_state_rebate s A st p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x z. x IN A /\ ~(beal_cal_state_old st x z = 0)
          ==> (beal_band_len (beal_spectral_input_band s) - e) *
              (&2 * beal_band_width (beal_spectral_input_band s)) <=
              sum (beal_sb_echo_primes u w)
                  (\p. beal_sb_echo_amount (beal_spectral_input_band s)
                         (beal_cal_state_kappa st)
                         (beal_packet_slot_band z) p)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:idx`; `z:(complex->complex)#beal_band`] o
      MATCH_MP BEAL_CAL_STATE_REGULAR_FREQ) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:idx`; `z:(complex->complex)#beal_band`] o
      MATCH_MP BEAL_CAL_STATE_REGULAR_LEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_STATE_KAPPA_POS) THEN
    SUBGOAL_THEN
     `beal_rate_r g (&49000) <=
      log(beal_band_lo (beal_packet_slot_band
                          (z:(complex->complex)#beal_band)) /
          beal_cal_state_kappa st) /\
      log(beal_band_lo (beal_packet_slot_band z) / beal_cal_state_kappa st) <=
      beal_rate_r g (&70000)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[LOG_EXP; LOG_MONO_LE_IMP; REAL_EXP_POS_LT];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    MATCH_MP_TAC BEAL_SB_ECHO_CLEAR_SUM_AMOUNT THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN A
        ==> ((beal_band_len (beal_spectral_input_band s) - e) *
             (&2 * beal_band_width (beal_spectral_input_band s))) *
            &(nsum (:(complex->complex)#beal_band)
                   (beal_cal_state_old st x)) <=
            sum (beal_sb_echo_primes u w)
                (\p. beal_wp_multiset_sum
                       (\z. beal_sb_echo_amount (beal_spectral_input_band s)
                              (beal_cal_state_kappa st)
                              (beal_packet_slot_band z) p)
                       (beal_cal_state_old st x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `FINITE {z | ~(beal_cal_state_old st (x:idx) z = 0)}`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_CAL_STATE_OLD; BEAL_PACKET_SLOTS_MULTISET;
       beal_wp_multiset];
      ALL_TAC] THEN
    REWRITE_TAC[BEAL_WP_MULTISET_SUM_SUPPORT] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o rand o snd) THEN
    ASM_REWRITE_TAC[BEAL_SB_ECHO_PRIMES_FINITE] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SUM_LMUL] THEN
    SUBGOAL_THEN
     `&(nsum (:(complex->complex)#beal_band) (beal_cal_state_old st x)) =
      sum {z | ~(beal_cal_state_old st (x:idx) z = 0)}
          (\z. &(beal_cal_state_old st x z))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[REAL_OF_NUM_SUM; NSUM_SUPERSET; SUBSET_UNIV];
      ALL_TAC] THEN
    ASM_SMT_TAC[SUM_LMUL; SUM_LE; REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((beal_band_len (beal_spectral_input_band s) - e) *
     (&2 * beal_band_width (beal_spectral_input_band s))) *
    sum A (\x. &(nsum (:(complex->complex)#beal_band)
                      (beal_cal_state_old st x))) <=
    sum (beal_sb_echo_primes u w)
        (\p. sum A
               (\x. beal_wp_multiset_sum
                      (\z. beal_sb_echo_amount (beal_spectral_input_band s)
                             (beal_cal_state_kappa st)
                             (beal_packet_slot_band z) p)
                      (beal_cal_state_old st x)))`
  ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o rand o snd) THEN
    ASM_SMT_TAC[BEAL_SB_ECHO_PRIMES_FINITE; SUM_LMUL; SUM_LE];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cal_state_rebate; beal_cal_state_h; real_div;
              SUM_LMUL; SUM_RMUL] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
    (ISPEC `inv(&(CARD(A:idx->bool)))` REAL_LE_LMUL))) THEN
  REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN REAL_ARITH_TAC);;

type_invention_error := false;;
