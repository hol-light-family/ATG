(* ========================================================================= *)
(* The primes below a bound on the logarithmic scale and, in this head       *)
(* comment, the statement of the prime number theorem with remainder that    *)
(* the analytic part of the proof uses. No constant names the statement: it  *)
(* is the theorem BEAL_PE_RESULT of Beal/beal_prime_estimate_main.ml.        *)
(*                                                                           *)
(* BEAL_PE_RESULT is the conjunction of three estimates, each for EVERY      *)
(* natural A, eventually in x:                                               *)
(*                                                                           *)
(*   BEAL_PE_RESULT_THETA         |th x - exp x| <= exp x / x^A              *)
(*   BEAL_PE_RESULT_MERTENS       |sum_{p in s} log p / p - (y - x)|         *)
(*                                  <= 1 / x^A                               *)
(*   BEAL_PE_RESULT_EXISTS_PRIME  a prime p with x < log p < x + 1 / x^A     *)
(*                                                                           *)
(* (th x = the sum of log p over the primes p with log p <= x; in the        *)
(* second: for all y >= x and every finite set s of primes that contains the *)
(* primes with x < log p < y and is contained in x <= log p <= y.) In the    *)
(* variable X = exp x the error is X / (log X)^A for every A; this is weaker *)
(* than the classical error X exp(-c sqrt(log X)) of de la Vallee Poussin    *)
(* (exp(-c sqrt x) <= 1/x^A eventually, for every A). It is what follows     *)
(* from the theorem                                                          *)
(*   PNT_THETA_ERROR (Sieve/pnt_error.ml):                                   *)
(*     !A. ?Cb. !x. &2 <= x                                                  *)
(*         ==> abs(sum {p | prime p /\ &p <= x} (\p. log(&p)) - x)           *)
(*             <= Cb * x / log x pow A                                       *)
(* by the partial summation of Beal/beal_prime_estimate_main.ml.             *)
(* The estimates are used in three places, and each needs less than the      *)
(* estimate it comes from:                                                   *)
(*  (i)   th(log X) / X --> 1: BEAL_PE_RESULT_THETA_LIMIT (from the first    *)
(*        with A = 1), used in                                               *)
(*        Beal/beal_neutral_substitution_denominators.ml.                    *)
(*  (ii)  For any given e > 0 there is eventually a prime p with             *)
(*        x < log p < x + e: BEAL_PE_RESULT_PRIME_GAP (from the third with   *)
(*        A = 1), used in Beal/beal_neutral_substitution_periods.ml.         *)
(*  (iii) For a rate g of base b the error of the second at x >= b^48000 is  *)
(*        at most b^(-1000000): BEAL_PE_RESULT_CLEAR_RATE (a case of         *)
(*        BEAL_PE_RESULT_MERTENS_RATE), used in                              *)
(*        Beal/beal_spectral_bound_global_estimate.ml. The exponent A = 21   *)
(*        suffices: 1/(b^48000)^21 = b^(-1008000) <= b^(-1000000).           *)
(* BEAL_PE_RESULT, the three estimates one by one and the theorems of (i) to *)
(* (iii) are in Beal/beal_prime_estimate_main.ml, which needs this file for  *)
(* the primes.                                                               *)
(*                                                                           *)
(*   beal_pe_primes x           the set of the primes p with log p <= x      *)
(*   BEAL_PE_MEM_PRIMES         membership in it                             *)
(*   BEAL_PE_FINITE_LOG_LE, BEAL_PE_FINITE_PRIMES   it is finite             *)
(*   BEAL_PE_PRIME_LOG_LE       for a prime p: log(&p) <= x <=> &p <= exp x  *)
(*   BEAL_PE_PRIMES_MONO        beal_pe_primes x grows with x                *)
(*   BEAL_PE_FINITE_HALF_OPEN   the set of the primes with x <= log p < y is *)
(*                              finite                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A prime is p:num with prime p; a finite set of primes is a set          *)
(*   s:num->bool with FINITE s and !p. p IN s ==> prime p.                   *)
(* - log is applied to &p for prime p only (p >= 2), so no junk value of     *)
(*   log occurs.                                                             *)
(* - Eventually in x is eventually (\x. ...) at_posinfinity                  *)
(*   (EVENTUALLY_AT_POSINFINITY: ?b. !x. x >= b ==> ...), so that            *)
(*   EVENTUALLY_AND, EVENTUALLY_MONO and lib_tendsto apply; the limit of (i) *)
(*   is (f ---> &1) at_posinfinity; for all sufficiently large rates g is    *)
(*   ?g0. !g. beal_rate_le g0 g ==> ... (Beal/beal_rate.ml).                 *)
(* Inputs: the preludes; Beal/beal_rate.ml (the rates of (iii); no theorem   *)
(* of this file uses it).                                                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_rate.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The primes with logarithm at most x.                                      *)
(* ------------------------------------------------------------------------- *)

(* the logarithmic scale and the natural scale *)
let BEAL_PE_PRIME_LOG_LE = prove
 (`!p x. prime p ==> (log(&p) <= x <=> &p <= exp x)`,
  ASM_SMT_TAC[PRIME_GE_2; EXP_LOG; REAL_EXP_MONO_LE]);;

let BEAL_PE_FINITE_LOG_LE = prove
 (`!x. FINITE {p | prime p /\ log(&p) <= x}`,
  GEN_TAC THEN
  X_CHOOSE_TAC `N:num` (SPEC `exp x` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:num | p <= N}` THEN
  ASM_SMT_TAC[FINITE_NUMSEG_LE; BEAL_PE_PRIME_LOG_LE]);;

let beal_pe_primes = new_definition
 `beal_pe_primes (x:real) = {p | prime p /\ log(&p) <= x}`;;

let BEAL_PE_MEM_PRIMES = prove
 (`!x p. p IN beal_pe_primes x <=> prime p /\ log(&p) <= x`,
  REWRITE_TAC[beal_pe_primes; IN_ELIM_THM]);;

(* beal_pe_primes x is finite *)
let BEAL_PE_FINITE_PRIMES = prove
 (`!x. FINITE (beal_pe_primes x)`,
  REWRITE_TAC[beal_pe_primes; BEAL_PE_FINITE_LOG_LE]);;

(* beal_pe_primes x grows with x *)
let BEAL_PE_PRIMES_MONO = prove
 (`!x y. x <= y ==> beal_pe_primes x SUBSET beal_pe_primes y`,
  ASM_SMT_TAC[BEAL_PE_MEM_PRIMES]);;

(* the set of the primes p with x <= log p < y is finite *)
let BEAL_PE_FINITE_HALF_OPEN = prove
 (`!x y. FINITE {p | prime p /\ x <= log(&p) /\ log(&p) < y}`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{p | prime p /\ log(&p) <= y}` THEN
  ASM_SMT_TAC[BEAL_PE_FINITE_LOG_LE]);;

type_invention_error := false;;
