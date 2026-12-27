(* ========================================================================= *)
(* The critical line for K = Q (Theorem 1.1, rh_critical_line): its          *)
(* deduction from the prime inputs (RH_PRIMES_PRIME_TARGET and               *)
(* RH_HAS_DIGIT_PRIMES), the arithmetic upper bound on the gain per lane     *)
(* (RH_ARITHMETIC_BOUND) and the geometric construction giving arbitrarily   *)
(* large gain (RH_GAIN_LOWER_BOUND): if the critical line failed, prime      *)
(* excess would hold frequently, bounding the gain of every admissible       *)
(* configuration, while admissible configurations with larger gain exist     *)
(* at all large scales.                                                      *)
(*                                                                           *)
(*   RH_CRITICAL_LINE_OF_COMPARISON   the critical line (rh_critical_line)   *)
(*                                                                           *)
(* Encoding (K = Q). The four inputs are not hypotheses: the theorem states  *)
(* its conclusion rh_critical_line (RH/rh_rational.ml) outright, and its     *)
(* proof cites the theorems named below.                                     *)
(*  - The two prime inputs are the theorems RH_PRIMES_PRIME_TARGET           *)
(*    (RH/rh_primes_theorem.ml) and RH_HAS_DIGIT_PRIMES                      *)
(*    (RH/rh_primes_digit_exists.ml), each given to the proof where it       *)
(*    is used (the frequent excess; the choice of the digit prime q).        *)
(*  - The two bounds are not hypotheses either. The upper bound is the       *)
(*    theorem RH_ARITHMETIC_BOUND (RH/rh_activation_theorem.ml), which       *)
(*    holds at one model of Q, the rationals inside C,                       *)
(*    subfield_generated complex_ring {}, and at the types int and           *)
(*    (num#((real^2#real)->bool)#((idx->int)->bool)->idx->(idx->num)->int)   *)
(*    ->bool of the fields and of the carriers of the spectral algebras of   *)
(*    rh_admissible. The lower bound is the theorem RH_GAIN_LOWER_BOUND      *)
(*    (RH/rh_comparison_unbounded_gain.ml), which holds at every model and   *)
(*    all types: it is taken at the same model and the same types. The       *)
(*    lower bound has the antecedent that the model is a number field of     *)
(*    degree one over its prime subfield: that is the theorem                *)
(*    RH_MAIN_MODEL_OF_Q, which stands in this file, in front of the         *)
(*    theorem that cites it. The upper bound has no antecedent (its proof    *)
(*    cites the same two facts). The proof begins by assuming the two        *)
(*    conditions on the model and the lower bound, from these two theorems,  *)
(*    and takes the upper bound where the lower bound has lost its           *)
(*    antecedent.                                                            *)
(*  - This file needs the files of the two bounds in the order in which      *)
(*    RH/riemann_hypothesis.ml loads them.                                   *)
(*  - The Chebotarev condition is no hypothesis, here or in                  *)
(*    RH_ARITHMETIC_BOUND: for Q it is the theorem RH_PRIMES_CHEBOTAREV      *)
(*    (RH/rh_primes_chebotarev_proof.ml), cited where it is used, in the     *)
(*    proof of RH_ACTIVATION_THEOREM_ESTIMATE (RH/rh_activation_theorem.ml)  *)
(*    behind the upper bound. The hypothesis of RH_PRIMES_PRIME_TARGET is    *)
(*    not rh_riemann_hypothesis, equivalent to not rh_critical_line by       *)
(*    RH_CRITICAL_LINE_EQ_RIEMANN_HYPOTHESIS.                                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_statement.ml";;
needs "RH/rh_primes_target.ml";;
needs "RH/rh_primes_chebotarev_proof.ml";;
needs "RH/rh_primes_digit_exists.ml";;
needs "RH/rh_primes_theorem.ml";;
needs "RH/rh_comparison_unbounded_gain.ml";;
needs "RH/rh_activation_theorem.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_MAIN_MODEL_OF_Q = prove
 (`number_field (subfield_generated complex_ring {}) /\
   extension_degree
    (subfield_generated (subfield_generated complex_ring {}) {},
     subfield_generated complex_ring {}) I = 1`,
  ASM_SMT_TAC[SUBFIELD_GENERATED_IDEMPOT; NUMBER_FIELD_PRIME_SUBFIELD;
              FIELD_COMPLEX_RING; RING_CHAR_COMPLEX_RING]);;

let RH_CRITICAL_LINE_OF_COMPARISON = prove
 (`rh_critical_line`,
  STRIP_ASSUME_TAC RH_MAIN_MODEL_OF_Q THEN
  ASSUME_TAC(ISPEC `subfield_generated complex_ring {}` (INST_TYPE
   [`:int`,`:K`;
    `:(num#((real^2#real)->bool)#((idx->int)->bool)->idx->(idx->num)->int)
      ->bool`,`:B`] RH_GAIN_LOWER_BOUND)) THEN
  REWRITE_TAC[RH_CRITICAL_LINE_EQ_RIEMANN_HYPOTHESIS] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASSUME_TAC RH_ARITHMETIC_BOUND THEN
  MP_TAC RH_PRIMES_PRIME_TARGET THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASSUME_TAC RH_HAS_DIGIT_PRIMES THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC o SPEC `1000000`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RH_DIGIT_PRIME]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sa:num#real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:(real^2)layout->(idx->complex)->real option`
    (X_CHOOSE_THEN `Jq:plane_price_int` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN
  ASM_SIMP_TAC[LT_IMP_LE] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`sa:num#real`; `H:(real^2)layout->(idx->complex)->real option`;
    `Jq:plane_price_int`]) THEN
  ASM_REWRITE_TAC[rh_unbounded_gain] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`sa:num#real`; `C:num`]) THEN
  DISCH_THEN(X_CHOOSE_TAC `Bd:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Bd + &1`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th1 -> FIRST_X_ASSUM(fun th2 ->
    MP_TAC(MATCH_MP RH_PRIMES_SCALE_LARGE_AND (CONJ th1 th2)))) THEN
  ASM_SMT_TAC[RH_PRIMES_SCALE_FREQUENTLY_LARGE_AND;
    rh_primes_scale_frequently]);;
