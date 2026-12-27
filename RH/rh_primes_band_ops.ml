(* ========================================================================= *)
(* Single-interval bands and positive rescaling by division.                 *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - rh_primes_band_single a b and rh_primes_band_div B k are the interval  *)
(*    sets, with the validity lemmas RH_PRIMES_BAND_SINGLE and               *)
(*    RH_PRIMES_BAND_DIV carrying the hypotheses 0 < a < b and 0 < k.        *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 16 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_primes_band.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Band consisting of a single interval [a,b].                               *)
(* ------------------------------------------------------------------------- *)

let rh_primes_band_single = new_definition
 `rh_primes_band_single (a:real) (b:real) = {(a,b)}`;;

let RH_PRIMES_BAND_SINGLE = prove
 (`!a b. &0 < a /\ a < b ==> rh_primes_band(rh_primes_band_single a b)`,
  ASM_SMT_TAC[rh_primes_band; rh_primes_band_single; FINITE_SING]);;

let RH_PRIMES_BAND_CARD_SINGLE = prove
 (`!a b. rh_primes_band_card(rh_primes_band_single a b) = 1`,
  REWRITE_TAC[rh_primes_band_card; rh_primes_band_single; CARD_SING]);;

let RH_PRIMES_BAND_CARRIER_SINGLE = prove
 (`!a b. rh_primes_band_carrier(rh_primes_band_single a b) =
         real_interval[a,b]`,
  REWRITE_TAC[EXTENSION; RH_PRIMES_BAND_MEM_CARRIER; rh_primes_band_single;
              IN_SING; UNWIND_THM2]);;

let RH_PRIMES_BAND_LOG_LENGTH_SINGLE = prove
 (`!a b. rh_primes_band_log_length(rh_primes_band_single a b) =
         log b - log a`,
  REWRITE_TAC[rh_primes_band_log_length; rh_primes_band_single; SUM_SING]);;

let RH_PRIMES_BAND_FUNDAMENTAL_SINGLE = prove
 (`!a b r. &0 < a /\ a < b /\ &1 < r /\ b = r * a
           ==> rh_primes_band_fundamental (rh_primes_band_single a b) r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_primes_band_fundamental; RH_PRIMES_BAND_LOG_LENGTH_SINGLE;
    LOG_MUL; REAL_ARITH `(r + a) - a:real = r`; rh_primes_band_covers;
    RH_PRIMES_BAND_CARRIER_SINGLE; IN_REAL_INTERVAL] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  ABBREV_TAC `t = (log a - log x) / log r` THEN
  EXISTS_TAC `int_of_real(floor t + &1)` THEN
  ASM_SIMP_TAC[RH_PRIMES_BAND_OPS_ZPOW_EXP; REAL_OF_INT_OF_REAL; INTEGER_CLOSED;
    FLOOR] THEN
  MP_TAC(SPEC `t:real` FLOOR) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t:real`; `floor t + &1`; `log r`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`floor t + &1`; `t + &1`; `log r`] REAL_LE_RMUL) THEN
  ASM_SMT_TAC[EXP_LOG; REAL_EXP_ADD; REAL_EXP_MONO_LE; REAL_DIV_RMUL;
              LOG_POS_LT]);;

(* ------------------------------------------------------------------------- *)
(* Band rescaled by division by k > 0, the set of x with k x in the band.    *)
(* ------------------------------------------------------------------------- *)

let rh_primes_band_div = new_definition
 `rh_primes_band_div (B:real#real->bool) (k:real) =
        IMAGE (\i:real#real. (FST i / k,SND i / k)) B`;;

(* The rescaling of intervals is injective (internal).                      *)

let RH_PRIMES_BAND_OPS_DIV_INJ = prove
 (`!k (i:real#real) j. &0 < k /\ (FST i / k,SND i / k) = (FST j / k,SND j / k)
        ==> i = j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN
  CONJ_TAC THEN MATCH_MP_TAC(REAL_FIELD
   `&0 < k /\ x / k = y / k ==> x = y`) THEN ASM_REWRITE_TAC[]);;

let RH_PRIMES_BAND_DIV = prove
 (`!(B:real#real->bool) k.
        rh_primes_band B /\ &0 < k ==> rh_primes_band(rh_primes_band_div B k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_primes_band; rh_primes_band_div] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE; REAL_LT_DIV;
    REAL_LT_DIV2_EQ; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ASM_SMT_TAC[REAL_LE_DIV2_EQ]);;

let RH_PRIMES_BAND_CARD_DIV = prove
 (`!(B:real#real->bool) k.
        rh_primes_band B /\ &0 < k
        ==> rh_primes_band_card(rh_primes_band_div B k) =
            rh_primes_band_card B`,
  ASM_SMT_TAC[rh_primes_band_card; rh_primes_band_div; CARD_IMAGE_INJ;
    rh_primes_band; RH_PRIMES_BAND_OPS_DIV_INJ]);;

let RH_PRIMES_BAND_LOG_LENGTH_DIV = prove
 (`!(B:real#real->bool) k.
        rh_primes_band B /\ &0 < k
        ==> rh_primes_band_log_length(rh_primes_band_div B k) =
            rh_primes_band_log_length B`,
  ASM_SMT_TAC[rh_primes_band_log_length; rh_primes_band_div; SUM_IMAGE;
    RH_PRIMES_BAND_OPS_DIV_INJ; SUM_EQ; rh_primes_band; o_THM;
    LOG_DIV]);;

let RH_PRIMES_BAND_MEM_CARRIER_DIV = prove
 (`!(B:real#real->bool) k x.
        &0 < k
        ==> (x IN rh_primes_band_carrier(rh_primes_band_div B k) <=>
             k * x IN rh_primes_band_carrier B)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_primes_band_carrier; rh_primes_band_div; IN_ELIM_THM;
              EXISTS_IN_IMAGE] THEN
  ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ]);;

let RH_PRIMES_BAND_FUNDAMENTAL_DIV = prove
 (`!(B:real#real->bool) r k.
        rh_primes_band B /\ rh_primes_band_fundamental B r /\ &0 < k
        ==> rh_primes_band_fundamental (rh_primes_band_div B k) r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_primes_band_fundamental; rh_primes_band_covers] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RH_PRIMES_BAND_LOG_LENGTH_DIV] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k * x:real`) THEN
  ASM_SMT_TAC[REAL_LT_MUL; RH_PRIMES_BAND_MEM_CARRIER_DIV; REAL_MUL_ASSOC]);;
