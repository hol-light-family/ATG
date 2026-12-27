(* ========================================================================= *)
(* The finite-set version of BEAL_WEIGHTED_TOTAL_RES_PRIME                   *)
(* (Beal/beal_weighted.ml): a total over the finite places as a finite sum,  *)
(* the finite set of the places over a finite set of primes, and the         *)
(* weighted sum over it of a function of the residue characteristic.         *)
(*                                                                           *)
(*   beal_wsum_over_primes k s         the finite places over s              *)
(*   BEAL_WSUM_TOTAL_EQ_SUM            a total as the sum over a finite set  *)
(*                                      outside which f is 0                 *)
(*   BEAL_WSUM_FINITE_PREIMAGE         for finite s the finite places over s *)
(*                                      are finitely many                    *)
(*   BEAL_WSUM_MEM_OVER_PRIMES         membership in that set                *)
(*   BEAL_WSUM_SUM_OVER_PRIMES         the weighted sum over that set of a   *)
(*                                      function of the residue              *)
(*                                      characteristic                       *)
(*                                                                           *)
(* (The weighted sum itself is beal_weighted_wsum of Beal/beal_weighted.ml.) *)
(* Encoding (as Beal/beal_weighted.ml).                                      *)
(* - A finite set of finite places is s:(K->bool)->bool with FINITE s and    *)
(*   s SUBSET tr_arith_fin_place k; a finite set of primes is s:num->bool    *)
(*   with FINITE s and (!p. p IN s ==> prime p).                             *)
(* - beal_wsum_over_primes k s is the set itself, finite by                  *)
(*   BEAL_WSUM_FINITE_PREIMAGE (restated for the constant, with the          *)
(*   inclusion in the finite places, as BEAL_WSUM_OVER_PRIMES).              *)
(* - BEAL_WSUM_MEM_OVER_PRIMES states the membership in tr_arith_fin_place k *)
(*   as well. BEAL_WSUM_FINITE_PREIMAGE does not need that the elements of s *)
(*   are primes; BEAL_WSUM_SUM_OVER_PRIMES does.                             *)
(* Inputs: Beal/beal_weighted.ml (beal_weighted_total and                    *)
(* BEAL_WEIGHTED_TOTAL_RES_PRIME, from which the last statement follows);    *)
(* TR_ARITH_FIN_PLACE_FINITE_RES_PRIME (Tensor/tr_arith_place_value.ml).     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_weighted.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_WSUM_TOTAL_EQ_SUM = prove
 (`!(k:K ring) f c s.
        beal_weighted_total k f c /\
        FINITE s /\ s SUBSET tr_arith_fin_place k /\
        (!v. v IN tr_arith_fin_place k /\ ~(v IN s) ==> f v = &0)
        ==> c = sum s (\v. tr_arith_place_weight k (INR v) * f v)`,
  ASM_SMT_TAC[beal_weighted_total; beal_weighted_wsum; SUM_SUPERSET]);;

let BEAL_WSUM_FINITE_PREIMAGE = prove
 (`!(k:K ring) (s:num->bool).
        number_field k /\ FINITE s
        ==> FINITE {v | v IN tr_arith_fin_place k /\
                        tr_arith_fin_place_res_prime k v IN s}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `UNIONS (IMAGE (\p. tr_arith_p_place (k:K ring) p) s)` THEN
  ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE;
               TR_ARITH_FIN_PLACE_FINITE_RES_PRIME] THEN
  REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM;
              tr_arith_p_place] THEN
  MESON_TAC[]);;

(* The finite places over s *)
let beal_wsum_over_primes = new_definition
 `beal_wsum_over_primes (k:K ring) (s:num->bool) =
    {v | v IN tr_arith_fin_place k /\
         tr_arith_fin_place_res_prime k v IN s}`;;

(* beal_wsum_over_primes k s is a finite set of finite places *)
let BEAL_WSUM_OVER_PRIMES = prove
 (`!(k:K ring) (s:num->bool).
        number_field k /\ FINITE s
        ==> FINITE (beal_wsum_over_primes k s) /\
            beal_wsum_over_primes k s SUBSET tr_arith_fin_place k`,
  SIMP_TAC[beal_wsum_over_primes; BEAL_WSUM_FINITE_PREIMAGE] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

let BEAL_WSUM_MEM_OVER_PRIMES = prove
 (`!(k:K ring) (s:num->bool) v.
        v IN beal_wsum_over_primes k s <=>
        v IN tr_arith_fin_place k /\ tr_arith_fin_place_res_prime k v IN s`,
  REWRITE_TAC[beal_wsum_over_primes; IN_ELIM_THM]);;

let BEAL_WSUM_SUM_OVER_PRIMES = prove
 (`!(k:K ring) (s:num->bool) (f:num->real).
        number_field k /\ FINITE s /\ (!p. p IN s ==> prime p)
        ==> sum (beal_wsum_over_primes k s)
                (\v. tr_arith_place_weight k (INR v) *
                     f (tr_arith_fin_place_res_prime k v)) =
            sum s f`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `g = \p:num. if p IN s then (f:num->real) p else &0` THEN
  MP_TAC(ISPECL [`k:K ring`; `g:num->real`] BEAL_WEIGHTED_TOTAL_RES_PRIME) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `beal_wsum_over_primes (k:K ring) s` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_WSUM_TOTAL_EQ_SUM)) THEN
  ASM_SIMP_TAC[BEAL_WSUM_OVER_PRIMES] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WSUM_MEM_OVER_PRIMES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum {p | prime p} (g:num->real) = sum (s:num->bool) (f:num->real)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `sum s (g:num->real)` THEN
    ASM_SMT_TAC[SUM_SUPERSET; SUM_EQ];
    ASM_SMT_TAC[SUM_EQ; BEAL_WSUM_MEM_OVER_PRIMES]]);;

type_invention_error := false;;
