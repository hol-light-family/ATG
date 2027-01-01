(* ========================================================================= *)
(* A power of the logarithm against a power of x, from HOL Light's library   *)
(* alone.                                                                    *)
(*                                                                           *)
(*   LOG_POW_LE_RPOW                                                         *)
(*     |- !k e x. &0 < e /\ &1 <= x                                          *)
(*                ==> log x pow k <= (&k / e) pow k * x rpow e               *)
(*                                                                           *)
(* In the usual notation: for every natural number k, every real e > 0 and   *)
(* every real x >= 1,                                                        *)
(*   log(x)^k <= (k / e)^k x^e.                                              *)
(* So every power of log x is at most a constant times any positive power of *)
(* x, with the constant written out. In the statement log is the natural     *)
(* logarithm, pow is the power with a natural number as exponent, rpow is    *)
(* the power with a real exponent (Multivariate/transcendentals.ml of HOL    *)
(* Light), and & embeds the natural numbers in the real numbers. For k = 0   *)
(* the statement is 1 <= x^e.                                                *)
(*                                                                           *)
(* The source is LOG_POW_LE_SQRT of Sieve/nt.ml of HOL Light,                *)
(*   log(y)^k <= (2 k)^k sqrt(y)   for y >= 1,                               *)
(* which is the case e = 1/2. At y = x^(2 e), where log y = 2 e log x and    *)
(* sqrt y = x^e, it reads                                                    *)
(*   (2 e)^k log(x)^k <= (2 k)^k x^e,                                        *)
(* and this divided by (2 e)^k is the statement. VK_LOG_POW_2_LE_RPOW of     *)
(* Extras/von_koch.ml, log(x)^2 <= (2 / e)^2 x^e, is the case k = 2. For a   *)
(* natural number n >= 1 in the place of x and 1 + log n in the place of     *)
(* log x, HOL Light has LOG_POW_RPOW_BOUND (Sieve/dseries.ml).               *)
(*                                                                           *)
(* Needs, of HOL Light only: Sieve/nt.ml (LOG_POW_LE_SQRT) and               *)
(* Multivariate/transcendentals.ml (log, rpow, LOG_RPOW, RPOW_LE_1,          *)
(* RPOW_POS_LE, RPOW_RPOW, RPOW_SQRT).                                       *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

(* This file reads no file of the repository. A file that needs it beside    *)
(* files of the repository names those first: they read the proof of the     *)
(* Riemann hypothesis and with it Multivariate/make_complex.ml of HOL Light, *)
(* which must be read before the files that need parts of it.                *)

type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Let y = x^(2 e), so that y >= 1 (RPOW_LE_1), log y = 2 e log x            *)
(* (LOG_RPOW) and sqrt y = y^(1/2) = x^e (RPOW_SQRT, RPOW_RPOW). Then        *)
(* LOG_POW_LE_SQRT at y is                                                   *)
(*   (2 e)^k log(x)^k <= (2 k)^k x^e,                                        *)
(* that is, 2^k (e^k log(x)^k) <= 2^k (k^k x^e). The factor 2^k > 0 is       *)
(* cancelled, and (k / e)^k x^e = (k^k x^e) / e^k with e^k > 0.              *)
(* ------------------------------------------------------------------------- *)

let LOG_POW_LE_RPOW = prove
 (`!k e x. &0 < e /\ &1 <= x ==> log x pow k <= (&k / e) pow k * x rpow e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x /\ &0 <= x /\ &0 <= &2 * e` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `x rpow (&2 * e)`] LOG_POW_LE_SQRT) THEN
  ASM_SIMP_TAC[RPOW_LE_1; LOG_RPOW; GSYM RPOW_SQRT; RPOW_POS_LE;
               RPOW_RPOW] THEN
  REWRITE_TAC[REAL_ARITH `(&2 * e) * &1 / &2 = e`; REAL_POW_MUL;
              REAL_POW_DIV] THEN
  ASM_SIMP_TAC[REAL_ARITH `a / b * c = (a * c) / b`; REAL_LE_RDIV_EQ;
               REAL_POW_LT] THEN
  SIMP_TAC[GSYM REAL_MUL_ASSOC; REAL_LE_LMUL_EQ; REAL_POW_LT;
           REAL_ARITH `&0 < &2`] THEN
  REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
