(* ========================================================================= *)
(* The q-expansion of the modular invariant j.                               *)
(*                                                                           *)
(* The modular invariant j as a Laurent series over any field k.             *)
(* modular_jnum is the integer power series E_4^3 / prod_{j >= 1} (1 -       *)
(* q^j)^24 = q j(q), with E_4 = 1 + 240 sum_{m >= 1} sigma_3(m) q^m;         *)
(* modular_jq k is its image in k((q)) divided by q (MODULAR_JQ).            *)
(*                                                                           *)
(* Statement: j is compatible with coefficient maps along any field          *)
(* homomorphism (MODULAR_JQ_COEFFMAP;                                        *)
(* MODULAR_JQ_COEFFEMB, for the map from Q).                                 *)
(*                                                                           *)
(* Two new constants: modular_jnum and modular_jq. The file needs            *)
(* FLT/modcurve_laurent.ml.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 35 theorems of this file are kept.   *)

needs "FLT/modcurve_laurent.ml";;

(* ------------------------------------------------------------------------- *)
(* The numerator of j.                                                       *)
(* ------------------------------------------------------------------------- *)

let modular_jnum = new_definition
 `modular_jnum =
        let r = powser_ring integer_ring (:1) in
        let e4 = (\m:1->num. if m one = 0 then (&1:int)
                             else &240 * &(nsum {d | d divides m one}
                                                (\d. d EXP 3))) in
        let etp = (\m:1->num.
                     ring_product r (1..m one)
                      (\j. ring_sub r (ring_1 r)
                             (ring_pow r (poly_var integer_ring one) j)) m) in
        ring_mul r (ring_pow r e4 3) (ring_inv r (ring_pow r etp 24))`;;

(* ------------------------------------------------------------------------- *)
(* The modular invariant j as a Laurent series.                              *)
(* ------------------------------------------------------------------------- *)

let modular_jq = new_definition
 `modular_jq (k:A ring) =
        ring_div (laurent_field k)
         (laurent_embed k (\m:1->num. ring_of_int k (modular_jnum m)))
         (laurent_t k)`;;

let MODULAR_JQ = prove
 (`!k:A ring.
        field k
        ==> modular_jq k IN ring_carrier(laurent_field k) /\
            !i. laurent_coeff k i (modular_jq k) =
                if &0 <= i + &1
                then ring_of_int k (coeff (num_of_int(i + &1)) modular_jnum)
                else ring_0 k`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\m:1->num. ring_of_int (k:A ring) (modular_jnum m)) IN
    ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_POWSER_RING_CARRIER_COEFF; COEFF; RING_OF_INT];
    ALL_TAC] THEN
  ASM_SMT_TAC[modular_jq; RING_POW_1; LRF_BASICS; LAURENT_COEFF_REP; RING_DIV;
    LRF_EMBED; COEFF]);;

let MODULAR_JQ_COEFFMAP = prove
 (`!(k:A ring) (k':B ring) (h:A->B).
        field k /\ field k' /\ ring_homomorphism(k,k') h
        ==> laurent_coeffmap (k,k') h (modular_jq k) = modular_jq k'`,
  ASM_SMT_TAC[LAURENT_COEFF_EQ; LAURENT_COEFFMAP; MODULAR_JQ;
    RING_HOMOMORPHISM_RING_OF_INT; RING_HOMOMORPHISM_0]);;

let MODULAR_JQ_COEFFEMB = prove
 (`!(l:B ring) (h:real->B).
        field l /\ ring_homomorphism(rational_field,l) h
        ==> laurent_coeffmap (rational_field,l) h (modular_jq rational_field) =
            modular_jq l`,
  ASM_SMT_TAC[MODULAR_JQ_COEFFMAP; FIELD_RATIONAL_FIELD]);;

let MODULAR_JQ_COEFFMAP_QEXPAND = prove
 (`!(k:A ring) (k':B ring) (h:A->B) n.
        field k /\ field k' /\ ring_homomorphism(k,k') h /\ ~(n = 0)
        ==> laurent_coeffmap (k,k') h (laurent_qexpand k n (modular_jq k)) =
            laurent_qexpand k' n (modular_jq k')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`; `n:num`;
                 `modular_jq (k:A ring)`] LAURENT_COEFFMAP_QEXPAND) THEN
  ASM_SIMP_TAC[MODULAR_JQ; MODULAR_JQ_COEFFMAP]);;
