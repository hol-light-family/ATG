(* ========================================================================= *)
(* The denominator primes of a band D against a band I (the primes p with    *)
(* D inside p I), the sum of their logarithms and its asymptotics on the     *)
(* bands of constant logarithmic length, from the prime number theorem.      *)
(*                                                                           *)
(*   beal_ns_denominators bi bd        the denominator primes (a set of num) *)
(*   beal_ns_den_log bi bd             the sum of their logarithms           *)
(*   beal_ns_log_band g t              the band of logarithmic length g that *)
(*                                     starts at exp t                       *)
(*   BEAL_NS_MEM_DENOMINATORS          membership in the denominator primes  *)
(*   BEAL_NS_DENOMINATORS_BAND         bd lies in bi scaled by a denominator *)
(*                                     prime                                 *)
(*   BEAL_NS_DENOMINATORS_ANTI         a larger band bd has fewer of them    *)
(*   BEAL_NS_DENOMINATORS_LARGE        they are large for bands bd far out   *)
(*   BEAL_NS_DEN_LOG_LIMIT             the limit of beal_ns_den_log on the   *)
(*                                     bands beal_ns_log_band g t, divided   *)
(*                                     by exp t                              *)
(*   BEAL_NS_DENOMINATORS_SUM_BOUND    the sums of log p / p over the        *)
(*                                     denominator primes are bounded        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A prime is p:num with prime p; a finite set of primes is a set of       *)
(*   numbers (BEAL_NS_DENOMINATORS_FINITE, BEAL_NS_DENOMINATORS_PRIME), as   *)
(*   beal_pe_primes of Beal/beal_prime_estimate_error_term.ml. The bands I   *)
(*   and D are named bi and bd.                                              *)
(* - The estimates of the prime number theorem with remainder are the        *)
(*   theorem BEAL_PE_RESULT of Beal/beal_prime_estimate_main.ml;             *)
(*   BEAL_NS_SCALE_LIMIT, _DEN_LOG_LIMIT,                                    *)
(*   _DENOMINATORS_SUM_BOUND have no hypothesis for them. They are used only *)
(*   through BEAL_PE_RESULT_THETA_LIMIT of that file.                        *)
(* - A limit for a real variable that tends to infinity is                   *)
(*   (f ---> l) at_posinfinity.                                              *)
(* - Every statement about beal_ns_log_band g t has the hypothesis &0 < g    *)
(*   (for g <= 0 it is an unspecified band, as beal_band_mk);                *)
(*   BEAL_NS_LOG_BAND gives the two endpoints in one statement, for          *)
(*   rewriting.                                                              *)
(* - The logarithms are taken at quotients of endpoints of bands and at      *)
(*   primes, all positive; the sums are over finite sets.                    *)
(* - BEAL_NS_MEM_DENOMINATORS is stated for every number p, with prime p on  *)
(*   the right-hand side.                                                    *)
(* Inputs: Beal/beal_band.ml (bands, beal_band_le, _scale, _len),            *)
(* Beal/beal_prime_estimate_error_term.ml (beal_pe_primes; with it           *)
(* Beal/beal_rate.ml), Beal/beal_prime_estimate_main.ml                      *)
(* (BEAL_PE_RESULT_THETA_LIMIT).                                             *)
(* Proofs. The three asymptotic statements BEAL_NS_SCALE_LIMIT,              *)
(* _DEN_LOG_LIMIT, _DENOMINATORS_SUM_BOUND are written out with epsilons     *)
(* from BEAL_PE_RESULT_THETA_LIMIT. Lemmas used: REALLIM_AT_POSINFINITY,     *)
(* REALLIM_SUB, SUM_DIFF, SUM_SUBSET_SIMPLE, SUM_LE, BEAL_PE_PRIMES_MONO,    *)
(* BEAL_PE_PRIME_LOG_LE, BEAL_BAND_EXP_LEN.                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 18 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_band.ml";;
needs "Beal/beal_prime_estimate_error_term.ml";;
needs "Beal/beal_prime_estimate_main.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The denominator primes and the sum of their logarithms.                   *)
(* ------------------------------------------------------------------------- *)

(* The denominator primes *)
let beal_ns_denominators = new_definition
 `beal_ns_denominators (bi:beal_band) (bd:beal_band) =
    beal_pe_primes (log (beal_band_lo bd / beal_band_lo bi)) DIFF
    beal_pe_primes (log (beal_band_hi bd / beal_band_hi bi))`;;

(* The sum of the logarithms of the denominator primes *)
let beal_ns_den_log = new_definition
 `beal_ns_den_log (bi:beal_band) (bd:beal_band) =
    sum (beal_ns_denominators bi bd) (\p. log(&p))`;;

let BEAL_NS_PRIME_ONE_LT = prove
 (`!p. prime p ==> &1 < &p`,
  ASM_SMT_TAC[PRIME_GE_2]);;

let BEAL_NS_PRIME_POS = prove
 (`!p. prime p ==> &0 < &p`,
  ASM_SMT_TAC[PRIME_GE_2]);;

let BEAL_NS_PRIME_LOG_POS = prove
 (`!p. prime p ==> &0 < log(&p)`,
  ASM_SMT_TAC[LOG_POS_LT; BEAL_NS_PRIME_ONE_LT]);;

(* Membership, for every number p *)
let BEAL_NS_MEM_DENOMINATORS = prove
 (`!bi bd p.
        p IN beal_ns_denominators bi bd <=>
        prime p /\
        &p * beal_band_lo bi <= beal_band_lo bd /\
        beal_band_hi bd < &p * beal_band_hi bi`,
  ASM_SMT_TAC[beal_ns_denominators; BEAL_PE_MEM_PRIMES;
    BEAL_PE_PRIME_LOG_LE; EXP_LOG; REAL_LT_DIV;
    BEAL_BAND_POS; BEAL_BAND_HI_POS; REAL_LE_RDIV_EQ; REAL_NOT_LE]);;

(* The set of the denominator primes is finite *)
let BEAL_NS_DENOMINATORS_FINITE = prove
 (`!bi bd. FINITE (beal_ns_denominators bi bd)`,
  SIMP_TAC[beal_ns_denominators; FINITE_DIFF; BEAL_PE_FINITE_PRIMES]);;

(* The denominator primes are primes *)
let BEAL_NS_DENOMINATORS_PRIME = prove
 (`!bi bd p. p IN beal_ns_denominators bi bd ==> prime p`,
  SIMP_TAC[BEAL_NS_MEM_DENOMINATORS]);;

let BEAL_NS_DENOMINATORS_BAND = prove
 (`!bi bd p.
        p IN beal_ns_denominators bi bd
        ==> beal_band_le bd (beal_band_scale bi (&p))`,
  ASM_SMT_TAC[BEAL_NS_MEM_DENOMINATORS; BEAL_NS_PRIME_POS; BEAL_BAND_LE_IFF;
    BEAL_BAND_SCALE]);;

let BEAL_NS_DENOMINATORS_ANTI = prove
 (`!bi bd bd'.
        beal_band_le bd bd'
        ==> beal_ns_denominators bi bd' SUBSET beal_ns_denominators bi bd`,
  ASM_SMT_TAC[BEAL_BAND_LE_IFF; BEAL_NS_MEM_DENOMINATORS]);;

let BEAL_NS_DENOMINATORS_LARGE = prove
 (`!bi A. ?B. !bd. B <= beal_band_lo bd
                   ==> !p. p IN beal_ns_denominators bi bd ==> A <= &p`,
  REPEAT GEN_TAC THEN EXISTS_TAC `A * beal_band_hi bi` THEN
  X_GEN_TAC `bd:beal_band` THEN DISCH_TAC THEN X_GEN_TAC `p:num` THEN
  REWRITE_TAC[BEAL_NS_MEM_DENOMINATORS] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `beal_band_hi bi` THEN
  ASM_SMT_TAC[BEAL_BAND_HI_POS; BEAL_BAND_LT]);;

(* ------------------------------------------------------------------------- *)
(* The asymptotics, under the prime number theorem with remainder.           *)
(* ------------------------------------------------------------------------- *)

(* A band of logarithmic length g, starting at exp t *)
let beal_ns_log_band = new_definition
 `beal_ns_log_band (g:real) (t:real) = beal_band_mk (exp t) (exp g * exp t)`;;

(* The endpoints of beal_ns_log_band, in one statement *)
let BEAL_NS_LOG_BAND = prove
 (`!g t. &0 < g
         ==> beal_band_lo (beal_ns_log_band g t) = exp t /\
             beal_band_hi (beal_ns_log_band g t) = exp g * exp t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[beal_ns_log_band] THEN
  MATCH_MP_TAC BEAL_BAND_MK THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
  ASM_SMT_TAC[REAL_MUL_LID; REAL_LT_RMUL; REAL_EXP_POS_LT; REAL_EXP_0;
    REAL_EXP_MONO_LT]);;

let BEAL_NS_SCALE_LIMIT = prove
 (`!a. &0 < a
           ==> ((\t. sum (beal_pe_primes (log (a * exp t))) (\p. log(&p)) /
                     exp t) ---> a) at_posinfinity`,
  MP_TAC BEAL_PE_RESULT_THETA_LIMIT THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN DISCH_TAC THEN
  X_GEN_TAC `a:real` THEN DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / a:real`) THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `b / a:real` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a * exp t`) THEN
  ANTS_TAC THENL
   [MP_TAC(SPEC `t:real` REAL_EXP_LE_X) THEN
    SUBGOAL_THEN `b <= a * t` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LDIV_EQ];
      ALL_TAC] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `a * t <= a * exp t` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `s = sum (beal_pe_primes (log (a * exp t))) (\p. log(&p))` THEN
  SUBGOAL_THEN `s / (a * exp t) - &1 = (s / exp t - a) / a` SUBST1_TAC THENL
   [MP_TAC(SPEC `t:real` REAL_EXP_POS_LT) THEN UNDISCH_TAC `&0 < a` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < a ==> abs a = a`;
               REAL_LT_DIV2_EQ]);;

let BEAL_NS_DEN_LOG_LIMIT = prove
 (`!bi g. &0 < g /\ g < beal_band_len bi
              ==> ((\t. beal_ns_den_log bi (beal_ns_log_band g t) / exp t)
                   ---> (&1 / beal_band_lo bi - exp g / beal_band_hi bi))
                  at_posinfinity`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `exp g / beal_band_hi bi <= &1 / beal_band_lo bi`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ; BEAL_BAND_HI_POS; real_div; REAL_MUL_SYM;
     BEAL_BAND_EXP_LEN; REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. beal_ns_den_log bi (beal_ns_log_band g t) / exp t) =
    (\t. sum (beal_pe_primes (log (&1 / beal_band_lo bi * exp t)))
             (\p. log(&p)) / exp t -
         sum (beal_pe_primes (log (exp g / beal_band_hi bi * exp t)))
             (\p. log(&p)) / exp t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real` THEN
    ASM_SIMP_TAC[beal_ns_den_log; beal_ns_denominators; BEAL_NS_LOG_BAND] THEN
    ASM_SMT_TAC[real_div; SUM_DIFF; BEAL_PE_FINITE_PRIMES; BEAL_PE_PRIMES_MONO;
      LOG_MONO_LE_IMP; REAL_LT_MUL; REAL_LT_DIV; REAL_EXP_POS_LT;
      BEAL_BAND_HI_POS; REAL_LE_RMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_SUB THEN ASM_SMT_TAC[BEAL_NS_SCALE_LIMIT; REAL_LT_DIV;
    REAL_EXP_POS_LT; BEAL_BAND_HI_POS]);;

let BEAL_NS_DENOMINATORS_SUM_BOUND = prove
 (`!bi. ?C. &0 < C /\
                ?B. !bd. B <= beal_band_lo bd
                         ==> sum (beal_ns_denominators bi bd)
                                 (\p. log(&p) / &p) <= C`,
  MP_TAC BEAL_PE_RESULT_THETA_LIMIT THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
  DISCH_THEN(MP_TAC o SPEC `&1`) THEN REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN X_GEN_TAC `bi:beal_band` THEN
  MP_TAC(SPEC_ALL BEAL_BAND_POS) THEN
  MP_TAC(SPEC_ALL BEAL_BAND_HI_POS) THEN REPEAT DISCH_TAC THEN
  EXISTS_TAC `&2 * beal_band_hi bi / beal_band_lo bi` THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; REAL_ARITH `&0 < &2`] THEN
  EXISTS_TAC `b * beal_band_lo bi` THEN X_GEN_TAC `bd:beal_band` THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `bd:beal_band` BEAL_BAND_POS) THEN
  MP_TAC(SPEC `bd:beal_band` BEAL_BAND_LT) THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `beal_band_lo bd / beal_band_lo bi`) THEN
  ASM_SIMP_TAC[real_ge; REAL_LE_RDIV_EQ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH
   `abs(x - &1) < &1 ==> x < &2`)) THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LT_DIV] THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (beal_ns_denominators bi bd)
        (\p. log(&p) * (beal_band_hi bi / beal_band_lo bd))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[BEAL_NS_DENOMINATORS_FINITE] THEN
    X_GEN_TAC `p:num` THEN REWRITE_TAC[BEAL_NS_MEM_DENOMINATORS] THEN
    ASM_SMT_TAC[BEAL_NS_PRIME_POS; BEAL_NS_PRIME_LOG_POS; real_div;
      REAL_LE_LMUL; REAL_LE_RDIV_EQ; REAL_MUL_SYM;
      REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_RMUL] THEN
  TRANS_TAC REAL_LE_TRANS
   `(&2 * beal_band_lo bd / beal_band_lo bi) *
    beal_band_hi bi / beal_band_lo bd` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum (beal_pe_primes (log (beal_band_lo bd / beal_band_lo bi)))
          (\p. log(&p))` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; SUM_SUBSET_SIMPLE; BEAL_PE_FINITE_PRIMES;
      beal_ns_denominators; SUBSET_DIFF; IN_DIFF; BEAL_PE_MEM_PRIMES;
      BEAL_NS_PRIME_LOG_POS];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < beal_band_lo bd` THEN
    UNDISCH_TAC `&0 < beal_band_lo bi` THEN CONV_TAC REAL_FIELD]);;

type_invention_error := false;;
