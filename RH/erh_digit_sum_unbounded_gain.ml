(* ========================================================================= *)
(* The geometric construction from the digit theorem, for a general number   *)
(* field K. Choose a common lane count for the finitely many digits,         *)
(* initialize the ledger at depth m and induct on the precision up to N (the *)
(* read costs at successive depths telescope), then close the ledger         *)
(* (ERH_DIGIT_SUM_UNBOUNDED_GAIN_OF_DIGIT_CIRCUITS). General version of      *)
(* RH/rh_digit_sum_unbounded_gain.ml.                                        *)
(*                                                                           *)
(* Encoding (RH/erh_comparison_digit_circuit.ml and                          *)
(* RH/erh_comparison_gain.ml): the typing of the parameters is explicit      *)
(* (erh_digit_prime kh Q, which includes number_field kh,                    *)
(* rh_primes_scale_params sa, the cold prices).                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_comparison_digit_circuit.ml";;
needs "RH/erh_comparison_gain.ml";;
needs "RH/rh_read_finite_read.ml";;
needs "RH/erh_digit_sum_diagonal.ml";;
needs "RH/erh_digit_sum_successor.ml";;
needs "RH/erh_digit_sum_carry.ml";;
needs "RH/rh_read_cost_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_DIGIT_SUM_UNBOUNDED_GAIN_OF_DIGIT_CIRCUITS = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) sa H Jq
    (kty:K->bool) (bty:B->bool).
        erh_digit_prime kh Q /\ rh_primes_scale_params sa /\
        rh_cold_price kh H /\
        rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq /\
        erh_has_digit_circuits kh Q sa H Jq kty bty
        ==> erh_unbounded_gain kh Q sa H Jq kty bty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_has_digit_circuits] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC ERH_DIGIT_SUM_UNBOUNDED_GAIN_OF_FULL_PRECISION THEN
  EXISTS_TAC `C:num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `sa:num#real`;
                 `C:num`] ERH_DIGIT_SUM_EVENTUALLY_FITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o
    MATCH_MP RH_PRIMES_SCALE_LARGE_AND o CONJ th)) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] RH_PRIMES_SCALE_LARGE_MONO) THEN
  X_GEN_TAC `s:rh_scale` THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "dc")) THEN
  DISCH_TAC THEN
  X_GEN_TAC `r:(real^2->bool)#(num->real^2->bool)` THEN STRIP_TAC THEN
  REMOVE_THEN "dc" (MP_TAC o GEN `j:num` o
    SPECL [`j:num`; `rh_read_frame_f r`]) THEN
  SUBGOAL_THEN `rh_aperture_profile (rh_profile_fun (rh_read_frame_f r))`
    (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `rh_read_frame_good r` THEN SIMP_TAC[rh_read_frame_good];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `NN:num->num` (LABEL_TAC "nn")) THEN
  MP_TAC(ISPECL [`NN:num->num`; `rh_digit s`] UPPER_BOUND_FINITE_SET) THEN
  REWRITE_TAC[RH_DIGIT_FINITE] THEN DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
  EXISTS_TAC `a + 1` THEN REWRITE_TAC[ARITH_RULE `~(a + 1 = 0)`] THEN
  SUBGOAL_THEN
   `!d. rh_primes_scale_m s + d <= rh_primes_scale_n s
        ==> erh_digit_sum_attainable (kh:A ring) (Q:(A)erh_digit_prime_data) s
              (H:plane_price) Jq C r (a + 1)
              (rh_primes_scale_m s + d) (kty:K->bool) (bty:B->bool)`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `rh_primes_scale_n s - rh_primes_scale_m s`) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRIMES_SCALE_M_LE_N) THEN
    ASM_SIMP_TAC[ARITH_RULE `(m:num) <= n ==> m + (n - m) = n`; LE_REFL]] THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[ADD_CLAUSES; ERH_DIGIT_SUM_ATTAINABLE_INITIAL];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `rh_primes_scale_m s + d IN rh_digit s` ASSUME_TAC THENL
   [REWRITE_TAC[rh_digit; IN_ELIM_THM] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  REMOVE_THEN "nn" (MP_TAC o SPEC `rh_primes_scale_m s + d`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `a + 1`) THEN
  ASM_SMT_TAC[ERH_DIGIT_SUM_ATTAINABLE_STEP]);;
