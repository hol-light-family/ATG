(* ========================================================================= *)
(* Assigning places and tags at a surplus (K = Q): finite places for the     *)
(* two bands, with a different tag for each band, and the weight accounting  *)
(* (RH_ACTIVATION_HIGH_SELECT_PLACES).                                       *)
(*                                                                           *)
(* Encoding (K = Q, as in RH/rh_primes_frob.ml). The Galois group is         *)
(* trivial, so there are no Frobenius arguments and both prime weights are   *)
(* rh_primes_prime_weight; a finite place v is a prime v, which is its own   *)
(* residue prime, the Frobenius condition is rh_primes_is_frob v, and the    *)
(* weight of a place is 1, so the summand of the accounting is &(tag v)      *)
(* times rh_primes_d_log v. The set of the places is a finite set D of       *)
(* naturals. Bands are those of RH/rh_primes_band.ml (rh_primes_band core    *)
(* and rh_primes_band boost).                                                *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_primes_band.ml";;
needs "RH/rh_primes_frob.ml";;
needs "RH/rh_primes_frob_api.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_ACTIVATION_HIGH_SELECT_PLACES = prove
 (`!core boost m x.
        rh_primes_band core /\ rh_primes_band boost /\
        DISJOINT (rh_primes_band_carrier core) (rh_primes_band_carrier boost)
        ==> ?D tag.
              FINITE D /\
              sum D (\v. &(tag v) * rh_primes_d_log v) =
              &m * rh_primes_band_weight core x rh_primes_prime_weight +
              rh_primes_band_weight boost x rh_primes_prime_weight /\
              (!v. v IN D
                   ==> (tag v = m /\ v IN rh_primes_band_primes core x /\
                        rh_primes_is_frob v) \/
                       (tag v = 1 /\ v IN rh_primes_band_primes boost x /\
                        rh_primes_is_frob v))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_primes_band_primes core x) /\
                FINITE (rh_primes_band_primes boost x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_primes_band_primes; RH_PRIMES_BAND_FINITE_PRIMES];
    ALL_TAC] THEN
  SUBGOAL_THEN `DISJOINT (rh_primes_band_primes core x)
                         (rh_primes_band_primes boost x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[DISJOINT; IN_INTER; RH_PRIMES_BAND_MEM_PRIMES];
    ALL_TAC] THEN
  EXISTS_TAC `rh_primes_band_primes core x UNION rh_primes_band_primes boost x` THEN
  EXISTS_TAC `\v:num. if v IN rh_primes_band_primes core x then m else 1` THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SUM_UNION; rh_primes_band_weight] THEN
    BINOP_TAC THENL
     [ASM_SMT_TAC[SUM_LMUL; SUM_EQ; RH_PRIMES_PRIME_WEIGHT_EQ;
       RH_PRIMES_BAND_MEM_PRIMES];
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(v IN rh_primes_band_primes core x)` ASSUME_TAC THENL
       [ASM SET_TAC[]; ASM_REWRITE_TAC[REAL_MUL_LID]] THEN
      ASM_SMT_TAC[RH_PRIMES_PRIME_WEIGHT_EQ; RH_PRIMES_BAND_MEM_PRIMES]];
    ASM_SMT_TAC[RH_PRIMES_IS_FROB; RH_PRIMES_BAND_MEM_PRIMES]]);;
