(* ========================================================================= *)
(* The arithmetic bound for a general number field K (the bound of the       *)
(* manuscript, in the adjusted context of the finite comparison); the        *)
(* general version of RH/rh_activation_theorem.ml, which is the case         *)
(* K = Q. For every Galois number field K inside C with the Chebotarev       *)
(* input and every digit prime of K, the gain per lane of admissible         *)
(* configurations is at most five, eventually along the scales with prime    *)
(* excess, for the restriction to K of one cold price with the product       *)
(* formula on the algebraic numbers and its reduction at the digit prime.    *)
(*                                                                           *)
(*   ERH_ARITHMETIC_BOUND                                                    *)
(*                                                                           *)
(* Statement: no constant names the proposition (the notes on its encoding   *)
(* are in RH/erh_activation_statement.ml: number fields k =                  *)
(* subfield_generated complex_ring Kc inside C), with erh_admissible at the  *)
(* phantom types (:complex->bool) and                                        *)
(*   (:(num#((real^2#real)->bool)#((idx->complex)->bool)->idx->(idx->num)->  *)
(*      complex)->bool)                                                      *)
(* of its spectral algebras: the field type of the residue fields of O_K     *)
(* (quotient rings, carrier type complex->bool for the number fields inside  *)
(* C) and the carrier type of the spectral algebras of the transfer          *)
(* theorem, the types at which the low sensor law applies admissibility      *)
(* (ERH_ACTIVATION_LOW_SENSORS_LAW of RH/erh_activation_low_final.ml at      *)
(* N = complex; the case K = Q has int, the type of the integers modulo p,   *)
(* in their place). erh_admissible fixes the types of the fields and of the  *)
(* spectral algebras, and the bound needs admissibility for the spectral     *)
(* algebras that the low sensor law applies it to (the final comparison      *)
(* uses ERH_GAIN_LOWER_BOUND at the same phantom types, as in the case       *)
(* K = Q).                                                                   *)
(* Proof: the laws ERH_ACTIVATION_HIGH_LAW                                   *)
(* (RH/erh_activation_high_bridge.ml), ERH_ACTIVATION_EXTRACTION_LAW         *)
(* (RH/erh_activation_extraction_final.ml) and                               *)
(* ERH_ACTIVATION_LOW_SENSORS_LAW; H from RH_COLD_PRICE_EXISTS_PF of         *)
(* Tensor/rh_price_global.ml on the algebraic numbers, with the inclusion I  *)
(* of k into the algebraic numbers (k is a number field inside C); Jq at     *)
(* the digit prime from RH_COLD_PRICE_PRODUCT_FORMULA_AT_EXISTS_REDUCTION    *)
(* of RH/rh_price_residue.ml along erh_digit_prime_res Q; the auxiliary      *)
(* split prime p from the Chebotarev input with a reduction rho of O_K to    *)
(* integer_mod_ring p (ERH_PRIMES_SPLITS_EXISTS_MAP); the conjugated         *)
(* outputs g o y (Galois action, ERH_WIDTH_LE_MAP).                          *)
(* Lemmas: ERH_ACTIVATION_THEOREM_MODEL, _ONTO, _RESIDUE, _GALOIS (a Galois  *)
(* automorphism g of K maps O_K into O_K, by                                 *)
(* RING_HOMOMORPHISM_RING_OF_INTEGERS of ANT/numfield.ml, and is injective   *)
(* on K), _WITH_FINAL_CONJ, _HEIGHT and _ESTIMATE. The hypothesis            *)
(* rh_primes_scale_params sa of the statement is not needed by the proof.    *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/algebraic_numbers.ml";;
needs "RH/erh_activation_statement.ml";;
needs "RH/rh_pressure_theorem.ml";;
needs "RH/erh_activation_sensor_product_formula.ml";;
needs "RH/erh_activation_gain_final.ml";;
needs "RH/rh_activation_transfer_main.ml";;
needs "RH/erh_activation_low_final.ml";;
needs "RH/erh_activation_high_bridge.ml";;
needs "RH/erh_activation_extraction_final.ml";;
needs "RH/rh_price_residue.ml";;
needs "Tensor/rh_price_global.ml";;
needs "RH/erh_primes_digit_basic.ml";;
needs "RH/erh_primes_frob_api.ml";;
needs "RH/rh_label_restriction.ml";;
needs "RH/erh_activation_gain_global.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The model of K, residue reductions, Galois automorphisms and the laws.    *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_THEOREM_MODEL = prove
 (`!Kc:complex->bool.
     number_field (subfield_generated complex_ring Kc)
     ==> field (subfield_generated complex_ring Kc) /\
         ring_homomorphism (subfield_generated complex_ring Kc,algebraic_numbers) I /\
         algebraically_closed_field algebraic_numbers`,
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_NUMBERS;
    NUMBER_FIELD_SUBFIELD_OF_ALGEBRAIC_NUMBERS; RING_HOMOMORPHISM_SUBFIELD_INCLUSION]);;

let ERH_ACTIVATION_THEOREM_ONTO = prove
 (`!(r:R ring) p (rho:R->int).
     ~(p = 0) /\ ring_homomorphism (r,integer_mod_ring p) rho
     ==> IMAGE rho (ring_carrier r) = ring_carrier (integer_mod_ring p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:int` THEN DISCH_TAC THEN
  EXISTS_TAC `ring_of_int (r:R ring) y` THEN REWRITE_TAC[RING_OF_INT] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
  REWRITE_TAC[INTEGER_MOD_RING_OF_INT] THEN
  UNDISCH_TAC `y IN ring_carrier (integer_mod_ring p)` THEN
  SUBGOAL_THEN `0 < p` (fun th -> SIMP_TAC[th; INTEGER_MOD_RING]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[INT_REM_LT]);;

let ERH_ACTIVATION_THEOREM_RESIDUE = prove
 (`!(H:(real^2)layout->(idx->complex)->real option) (Kc:complex->bool) p
    (rho:complex->int).
     number_field (subfield_generated complex_ring Kc) /\
     rh_cold_price algebraic_numbers H /\
     rh_cold_price_product_formula_at algebraic_numbers H
       (subfield_generated complex_ring Kc) I /\
     prime p /\
     ring_homomorphism
       (ring_of_integers (subfield_generated complex_ring Kc),integer_mod_ring p)
       rho
     ==> ?Jp. rh_cold_price (integer_mod_ring p) Jp /\
              rh_activation_extraction_is_reduction
                (ring_of_integers (subfield_generated complex_ring Kc))
                (erh_cold_price_global algebraic_numbers H I) rho Jp`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`algebraic_numbers`;
                 `H:(real^2)layout->(idx->complex)->real option`;
                 `subfield_generated complex_ring Kc`; `I:complex->complex`;
                 `integer_mod_ring p`; `rho:complex->int`]
         RH_COLD_PRICE_PRODUCT_FORMULA_AT_EXISTS_REDUCTION) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ERH_ACTIVATION_THEOREM_MODEL; FIELD_INTEGER_MOD_RING;
     ERH_ACTIVATION_THEOREM_ONTO; PRIME_IMP_NZ];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  ASM_SIMP_TAC[rh_activation_extraction_is_reduction; ERH_COLD_PRICE_GLOBAL_APPLY]);;

let ERH_ACTIVATION_THEOREM_GALOIS = prove
 (`!(k:K ring) g.
     g IN group_carrier (galois_group (subfield_generated k {},k) I)
     ==> ring_homomorphism (ring_of_integers k,ring_of_integers k) g /\
         (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\ g x = g y
                ==> x = y)`,
  ASM_SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM; RING_HOMOMORPHISM_RING_OF_INTEGERS;
    ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM; PERMUTES_INJECTIVE]);;

(* ------------------------------------------------------------------------- *)
(* Conjugated outputs, heights and the estimate.                             *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_THEOREM_WITH_FINAL_CONJ = prove
 (`!(Q:(A)erh_digit_prime_data) (V:(real^2)view) (J:idx->bool)
    (lows:idx->(A)erh_low) n (y:num->idx->A) (g:A->A) (Ks:A->bool).
     (!j e. j < n /\ e IN rh_view_carrier V ==> y j e IN Ks) /\
     (!x x'. x IN Ks /\ x' IN Ks /\ g x = g x' ==> x = x')
     ==> erh_view_with_final Q V J lows n (\j e. g (y j e)) =
         erh_view_with_final Q V J lows n y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_view_with_final] THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COPY]);;

let ERH_ACTIVATION_THEOREM_HEIGHT = prove
 (`!(q:num) (s:rh_scale) d (C:num).
     2 <= rh_primes_scale_m s /\ 2 <= q /\ 1 <= d
     ==> &0 <= &(rh_primes_scale_m s) * (log(&q) / &d) +
               &C * sqrt(log(&(rh_primes_scale_m s))) /\
         &(rh_primes_scale_m s) * (log(&q) / &d) +
         &C * sqrt(log(&(rh_primes_scale_m s))) <=
         (log(&q) / &d + &C) * &(rh_primes_scale_m s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; SQRT_POS_LE; LOG_POS; REAL_LE_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(log(&(rh_primes_scale_m s))) <= &(rh_primes_scale_m s)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LSQRT THEN REWRITE_TAC[REAL_POS] THEN
    TRANS_TAC REAL_LE_TRANS `&(rh_primes_scale_m s)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LOG_LE_REFL THEN ASM_ARITH_TAC;
      ASM_SMT_TAC[REAL_LE_RMUL; REAL_OF_NUM_LE]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= c /\ c * s <= c * m ==> m * l + c * s <= (l + c) * m`) THEN
  ASM_SIMP_TAC[REAL_POS; REAL_LE_LMUL]);;

let ERH_ACTIVATION_THEOREM_ESTIMATE = prove
 (`!(Kc:complex->bool) (Q:(complex)erh_digit_prime_data)
    (H:(real^2)layout->(idx->complex)->real option)
    (Jq:plane_price_int) (sa:num#real)
    (g:complex->complex) (C:num).
     number_field (subfield_generated complex_ring Kc) /\
     erh_primes_chebotarev (subfield_generated complex_ring Kc) /\
     erh_digit_prime (subfield_generated complex_ring Kc) Q /\
     rh_cold_price algebraic_numbers H /\
     rh_cold_price_product_formula algebraic_numbers H /\
     rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq /\
     rh_activation_extraction_is_reduction
       (ring_of_integers (subfield_generated complex_ring Kc))
       (erh_cold_price_global algebraic_numbers H I)
       (erh_digit_prime_res Q) Jq /\
     g IN group_carrier
            (galois_group
               (subfield_generated (subfield_generated complex_ring Kc) {},
                subfield_generated complex_ring Kc) I)
     ==> rh_primes_scale_large (erh_digit_prime_q Q) sa
           (\s. erh_primes_scale_excess (subfield_generated complex_ring Kc)
                  (erh_digit_prime_q Q) s g
                ==> !(V:(real^2)view) (J:idx->bool)
                     (lows:idx->(complex)erh_low) (n:num)
                     (y:num->idx->complex).
                      FINITE (rh_view_carrier V) /\
                      ~(rh_view_carrier V = {}) /\
                      FINITE J /\ ~(n = 0) /\
                      (!i. i IN J
                           ==> erh_low (subfield_generated complex_ring Kc) Q
                                 (rh_view_carrier V) (lows i)) /\
                      erh_admissible (subfield_generated complex_ring Kc)
                        Q s C V J lows n y (:complex->bool)
                        (:(num#((real^2#real)->bool)#((idx->complex)->bool)->
                           idx->(idx->num)->complex)->bool)
                      ==> erh_gain (subfield_generated complex_ring Kc)
                            (rh_price_restrict H I) Q Jq V J lows n y <= &5)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_ACTIVATION_THEOREM_MODEL) THEN
  ABBREV_TAC `KK = subfield_generated complex_ring (Kc:complex->bool)` THEN
  ABBREV_TAC `q = erh_digit_prime_q (Q:(complex)erh_digit_prime_data)` THEN
  SUBGOAL_THEN `rh_cold_price_product_formula_at algebraic_numbers H KK I`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_cold_price_product_formula];
    ALL_TAC] THEN
  SUBGOAL_THEN `prime q` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_MESON_TAC[ERH_DIGIT_PRIME_PRIME_Q]; ALL_TAC]) THEN
  (MP_TAC(SPEC `KK:complex ring`
    (INST_TYPE [`:complex`,`:A`; `:complex`,`:K`]
       ERH_ACTIVATION_HIGH_LAW)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`q:num`; `sa:num#real`; `&C:real`]) THEN
  DISCH_THEN(X_CHOOSE_THEN `D:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "high")))) THEN
  (SUBGOAL_THEN `&0 <= erh_digit_prime_c (KK:complex ring) Q` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[erh_digit_prime_c; erh_digit_cost] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC LOG_POS THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL
    [`KK:complex ring`; `erh_digit_prime_c (KK:complex ring) Q + &C`;
     `D:real`; `&1`]
    (INST_TYPE [`:complex`,`:A`; `:complex`,`:K`]
       ERH_ACTIVATION_EXTRACTION_LAW)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `Next:num` (LABEL_TAC "ext"))]) THEN
  (FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [erh_primes_chebotarev]) THEN
  DISCH_THEN(X_CHOOSE_THEN `Maux:real` (LABEL_TAC "aux")) THEN
  MP_TAC(SPECL [`KK:complex ring`; `Q:(complex)erh_digit_prime_data`;
                `sa:num#real`; `C:num`]
    (INST_TYPE [`:complex`,`:N`; `:complex`,`:A`]
       ERH_ACTIVATION_LOW_SENSORS_LAW)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "low")) THEN
  (MP_TAC(SPECL [`q:num`; `sa:num#real`; `Next:num`] RH_PRIMES_SCALE_TENDSTO_M) THEN
  MP_TAC(SPECL [`q:num`; `sa:num#real`; `Maux:real`] RH_PRIMES_SCALE_TENDSTO_M_REAL) THEN
  REMOVE_THEN "low" MP_TAC THEN REMOVE_THEN "high" MP_TAC THEN
  REWRITE_TAC[rh_primes_scale_large] THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` (LABEL_TAC "high")) THEN
  DISCH_THEN(X_CHOOSE_THEN `N2:num` (LABEL_TAC "low")) THEN
  DISCH_THEN(X_CHOOSE_THEN `N3:num` (LABEL_TAC "mreal")) THEN
  DISCH_THEN(X_CHOOSE_THEN `N4:num` (LABEL_TAC "mnum")) THEN
  EXISTS_TAC `N1 + N2 + N3 + N4:num` THEN X_GEN_TAC `s:rh_scale` THEN
  STRIP_TAC THEN DISCH_TAC) THEN
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "mnum" (MP_TAC o SPEC `s:rh_scale`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  REMOVE_THEN "mreal" (MP_TAC o SPEC `s:rh_scale`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC]) THEN
  (REMOVE_THEN "aux" (MP_TAC o SPEC `&(rh_primes_scale_m s)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`KK:complex ring`; `p:num`] ERH_PRIMES_SPLITS_EXISTS_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `rho:complex->int`) THEN
  MP_TAC(SPEC_ALL ERH_ACTIVATION_THEOREM_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Jp:plane_price_int` STRIP_ASSUME_TAC)) THEN
  (REMOVE_THEN "low" (MP_TAC o SPEC `s:rh_scale`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`algebraic_numbers`;
    `erh_cold_price_global algebraic_numbers
       (H:(real^2)layout->(idx->complex)->real option) I`;
    `V:(real^2)view`; `J:idx->bool`; `lows:idx->(complex)erh_low`; `n:num`;
    `y:num->idx->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC ERH_COLD_PRICE_GLOBAL THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `S:(idx,complex)rh_activation_sensors`
      STRIP_ASSUME_TAC)]) THEN
  (SUBGOAL_THEN `2 <= rh_primes_scale_m s` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_SCALE_M_GE]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= q` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= extension_degree (subfield_generated (KK:complex ring) {},KK) I`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_DEGREE_POS]; ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `s:rh_scale`;
                `extension_degree (subfield_generated (KK:complex ring) {},KK) I`;
                `C:num`] ERH_ACTIVATION_THEOREM_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_ACTIVATION_THEOREM_GALOIS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [erh_admissible])) THEN
  (REMOVE_THEN "high" (MP_TAC o SPEC `s:rh_scale`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `g:complex->complex`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 < p`]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`algebraic_numbers`; `H:(real^2)layout->(idx->complex)->real option`;
    `I:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`V:(real^2)view`; `n:num`; `\j e. (g:complex->complex) ((y:num->idx->complex) j e)`;
    `S:(idx,complex)rh_activation_sensors`]) THEN
  ASM_REWRITE_TAC[rh_activation_high_budget; rh_activation_high_height] THEN
  ANTS_TAC) THENL
  [(CONJ_TAC THENL
   [ASM_SMT_TAC[ERH_WIDTH_LE_MAP; erh_digit_prime_c; erh_digit_cost];
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[]]); ALL_TAC] THEN
  (DISCH_THEN(X_CHOOSE_THEN `T':(idx,complex)rh_activation_sensors`
    STRIP_ASSUME_TAC)) THEN
  (REMOVE_THEN "ext" (MP_TAC o SPEC `rh_primes_scale_m s`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`algebraic_numbers`; `H:(real^2)layout->(idx->complex)->real option`;
    `I:complex->complex`; `Q:(complex)erh_digit_prime_data`;
    `Jq:plane_price_int`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`p:num`; `rho:complex->int`; `Jp:plane_price_int`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`V:(real^2)view`; `J:idx->bool`; `lows:idx->(complex)erh_low`; `n:num`;
    `\j e. (g:complex->complex) ((y:num->idx->complex) j e)`;
    `T':(idx,complex)rh_activation_sensors`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC) THENL
  [(CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_SENSORS_COVERS_MONO];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC ERH_WIDTH_LE_MONO THEN
    ASM_SMT_TAC[ERH_WIDTH_LE_MAP; erh_digit_prime_c; erh_digit_cost]]); ALL_TAC] THEN
  (DISCH_TAC) THEN
  (SUBGOAL_THEN
   `erh_view_with_final (Q:(complex)erh_digit_prime_data) (V:(real^2)view)
      (J:idx->bool) (lows:idx->(complex)erh_low) n
      (\j e. (g:complex->complex) ((y:num->idx->complex) j e)) =
    erh_view_with_final Q V J lows n y`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MATCH_MP_TAC ERH_ACTIVATION_THEOREM_WITH_FINAL_CONJ THEN
    EXISTS_TAC `ring_carrier (KK:complex ring)` THEN ASM_SMT_TAC[erh_width_le;
      ring_of_integers; RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC]) THEN
  (ASM_SIMP_TAC[erh_gain; RH_COLD_PRICE_RESTRICT_CENTER; REAL_LE_LDIV_EQ;
    REAL_OF_NUM_LT; LE_1]) THEN
  (RULE_ASSUM_TAC(REWRITE_RULE[ERH_COLD_PRICE_GLOBAL_APPLY]) THEN
  ASM_REAL_ARITH_TAC));;

(* ------------------------------------------------------------------------- *)
(* Upper bound on the normalized excess price.                               *)
(* ------------------------------------------------------------------------- *)

let ERH_ARITHMETIC_BOUND = prove
 (`!Kc:complex->bool.
      number_field (subfield_generated complex_ring Kc) /\
      galois_extension
        (subfield_generated (subfield_generated complex_ring Kc) {},
         subfield_generated complex_ring Kc) I /\
      erh_primes_chebotarev (subfield_generated complex_ring Kc)
      ==> !Q:(complex)erh_digit_prime_data.
            erh_digit_prime (subfield_generated complex_ring Kc) Q
            ==> ?(H:(real^2)layout->(idx->complex)->real option)
                 (Jq:plane_price_int).
                  rh_cold_price (subfield_generated complex_ring Kc) H /\
                  rh_cold_price (integer_mod_ring (erh_digit_prime_q Q)) Jq /\
                  !(sa:num#real) (g:complex->complex) (C:num).
                    rh_primes_scale_params sa /\
                    g IN group_carrier
                           (galois_group
                              (subfield_generated
                                 (subfield_generated complex_ring Kc) {},
                               subfield_generated complex_ring Kc) I)
                    ==> ?Bd. rh_primes_scale_large (erh_digit_prime_q Q) sa
                               (\s. erh_primes_scale_excess
                                      (subfield_generated complex_ring Kc)
                                      (erh_digit_prime_q Q) s g
                                    ==> !(V:(real^2)view) (J:idx->bool)
                                         (lows:idx->(complex)erh_low) (n:num)
                                         (y:num->idx->complex).
                                          FINITE (rh_view_carrier V) /\
                                          ~(rh_view_carrier V = {}) /\
                                          FINITE J /\ ~(n = 0) /\
                                          (!i. i IN J
                                               ==> erh_low
                                                     (subfield_generated
                                                        complex_ring Kc)
                                                     Q (rh_view_carrier V)
                                                     (lows i)) /\
                                          erh_admissible
                                           (subfield_generated complex_ring Kc)
                                           Q s C V J lows n y
                                           (:complex->bool)
                                           (:(num#((real^2#real)->bool)#
                                              ((idx->complex)->bool)->idx->
                                              (idx->num)->complex)->bool)
                                          ==> erh_gain
                                                (subfield_generated
                                                   complex_ring Kc)
                                                H Q Jq V J lows n y <= Bd)`,
  X_GEN_TAC `Kc:complex->bool` THEN STRIP_TAC THEN
  X_GEN_TAC `Q:(complex)erh_digit_prime_data` THEN DISCH_TAC THEN
  MP_TAC RH_COLD_PRICE_EXISTS_PF THEN
  DISCH_THEN(X_CHOOSE_THEN `H:(real^2)layout->(idx->complex)->real option`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `rh_cold_price_product_formula_at algebraic_numbers H
                  (subfield_generated complex_ring Kc) I` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_cold_price_product_formula; ERH_ACTIVATION_THEOREM_MODEL];
    ALL_TAC] THEN
  ASM_SMT_TAC[ERH_ACTIVATION_THEOREM_RESIDUE; ERH_DIGIT_PRIME_PRIME_Q;
    ERH_DIGIT_PRIME_RES_HOM; RH_COLD_PRICE_RESTRICT; ERH_ACTIVATION_THEOREM_MODEL;
    ERH_ACTIVATION_THEOREM_ESTIMATE]);;
