(* ========================================================================= *)
(* The critical line for all number fields: the deduction of the critical    *)
(* line (erh_critical_line) from the prime inputs (ERH_PRIMES_PRIME_TARGET   *)
(* and ERH_HAS_DIGIT_PRIMES), the arithmetic upper bound on the gain per     *)
(* lane (ERH_ARITHMETIC_BOUND) and the geometric construction giving         *)
(* arbitrarily large gain (ERH_GAIN_LOWER_BOUND): if the critical line       *)
(* failed for some number field, prime excess would hold frequently for a    *)
(* Galois field with the Chebotarev input, bounding the gain of every        *)
(* admissible configuration, while admissible configurations with larger     *)
(* gain exist at all large scales. General version of                        *)
(* RH/rh_comparison_critical_line.ml.                                        *)
(*                                                                           *)
(*   ERH_CRITICAL_LINE_OF_COMPARISON  the critical line (erh_critical_line)  *)
(*                                                                           *)
(* Encoding. The four inputs are not hypotheses: the proof cites the         *)
(* theorems ERH_PRIMES_PRIME_TARGET (RH/erh_primes_theorem.ml),              *)
(* ERH_HAS_DIGIT_PRIMES (RH/erh_primes_digit_exists.ml; at the type          *)
(* complex), ERH_ARITHMETIC_BOUND (RH/erh_activation_theorem.ml) and         *)
(* ERH_GAIN_LOWER_BOUND (RH/erh_comparison_unbounded_gain.ml; at the types   *)
(* named below). The conclusion is erh_critical_line (RH/erh_rational.ml),   *)
(* the statement for the number fields inside C: the theorem states it       *)
(* outright, as ERH_MAIN_CRITICAL_LINE of RH/extended_riemann_hypothesis.ml  *)
(* does.                                                                     *)
(*  - ERH_HAS_DIGIT_PRIMES and ERH_GAIN_LOWER_BOUND are stated for the       *)
(*    number fields of every type: they enter at the type complex, since     *)
(*    ERH_PRIMES_PRIME_TARGET produces a number field inside C               *)
(*    (subfield_generated complex_ring K for a set K of complex numbers);    *)
(*    ERH_ARITHMETIC_BOUND is stated for the number fields inside C          *)
(*    already. The phantom types K, B (the field and carrier types of the    *)
(*    spectral algebras of erh_admissible) are the same in                   *)
(*    ERH_ARITHMETIC_BOUND and ERH_GAIN_LOWER_BOUND: ERH_GAIN_LOWER_BOUND    *)
(*    is taken at the two types at which ERH_ARITHMETIC_BOUND holds,         *)
(*    complex->bool and the carrier type of the spectral algebras of the     *)
(*    transfer theorem.                                                      *)
(*  - This file needs the files of the four theorems in the order in which   *)
(*    RH/extended_riemann_hypothesis.ml loads them.                          *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_primes_target.ml";;
needs "RH/erh_activation_statement.ml";;
needs "RH/erh_primes_digit_defs.ml";;
needs "RH/erh_comparison_gain.ml";;
needs "RH/erh_rational.ml";;
needs "RH/erh_comparison_unbounded_gain.ml";;
needs "RH/erh_activation_theorem.ml";;
needs "RH/erh_primes_digit_exists.ml";;
needs "RH/erh_primes_theorem.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_CRITICAL_LINE_OF_COMPARISON = prove
 (`erh_critical_line`,
  LABEL_TAC "pt" ERH_PRIMES_PRIME_TARGET THEN
  LABEL_TAC "hdp" (ISPEC `(:complex)` ERH_HAS_DIGIT_PRIMES) THEN
  LABEL_TAC "ab" ERH_ARITHMETIC_BOUND THEN
  LABEL_TAC "glb" (INST_TYPE
   [`:complex`,`:A`; `:complex->bool`,`:K`;
    `:(num#((real^2#real)->bool)#((idx->complex)->bool)->idx->(idx->num)->
       complex)->bool`,`:B`] ERH_GAIN_LOWER_BOUND) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  REMOVE_THEN "pt" (MP_TAC o C MP (ASSUME `~erh_critical_line`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `Kc:complex->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "freq"))))) THEN
  USE_THEN "hdp" (MP_TAC o SPECL
   [`subfield_generated complex_ring (Kc:complex->bool)`; `1000000`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(complex)erh_digit_prime_data`
    STRIP_ASSUME_TAC) THEN
  USE_THEN "freq" (MP_TAC o SPEC
   `erh_digit_prime_q (Q:(complex)erh_digit_prime_data)`) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[ERH_DIGIT_PRIME_PRIME_Q]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` (X_CHOOSE_THEN `sa:num#real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "fr"))))) THEN
  USE_THEN "ab" (MP_TAC o SPEC `Kc:complex->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `Q:(complex)erh_digit_prime_data`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:(real^2)layout->(idx->complex)->real option`
    (X_CHOOSE_THEN `Jq:plane_price_int`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "bound"))))) THEN
  USE_THEN "glb" (MP_TAC o SPECL
   [`subfield_generated complex_ring (Kc:complex->bool)`;
    `Q:(complex)erh_digit_prime_data`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LT_IMP_LE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`sa:num#real`; `H:(real^2)layout->(idx->complex)->real option`;
    `Jq:plane_price_int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[erh_unbounded_gain]] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:num` (LABEL_TAC "ug")) THEN
  USE_THEN "bound" (MP_TAC o SPECL
   [`sa:num#real`; `h:complex->complex`; `C:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bd:real` (LABEL_TAC "bd")) THEN
  USE_THEN "ug" (LABEL_TAC "ug1" o SPEC `Bd + &1`) THEN
  USE_THEN "fr" (fun fr -> USE_THEN "bd" (fun bd -> USE_THEN "ug1" (fun ug ->
    MP_TAC(MATCH_MP RH_PRIMES_SCALE_FREQUENTLY_LARGE_AND
      (CONJ (BETA_RULE(MATCH_MP RH_PRIMES_SCALE_FREQUENTLY_LARGE_AND
                                (CONJ fr bd))) ug))))) THEN
  ASM_SMT_TAC[rh_primes_scale_frequently]);;
