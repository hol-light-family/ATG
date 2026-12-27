(* ========================================================================= *)
(* The arithmetic bound (the bound of the manuscript, in the adjusted        *)
(* context of the finite comparison): the gain per lane of admissible        *)
(* configurations is at most five, eventually along the scales with prime    *)
(* excess, for the restriction of one cold price with the product formula    *)
(* on the algebraic numbers and its reduction at the digit prime. This is    *)
(* the case K = Q; the general version is RH/erh_activation_theorem.ml.      *)
(*                                                                           *)
(*   RH_ARITHMETIC_BOUND         (it asks for a bound Bd; the proof gives 5) *)
(*                                                                           *)
(* Statement: the arithmetic bound itself (no constant names the             *)
(* proposition; the notes on its encoding are in                             *)
(* RH/rh_activation_statement.ml), without the Chebotarev condition (a       *)
(* theorem for Q, see below) and at                                          *)
(*  - the model k = subfield_generated complex_ring {} of Q (Q inside C,     *)
(*    the model of RH/riemann_hypothesis.ml; the product formula of the cold *)
(*    price, RH_COLD_PRICE_EXISTS_PF on the algebraic numbers, covers the    *)
(*    subfields of complex_ring);                                            *)
(*  - the phantom types (:int) and                                           *)
(*      (:(num#((real^2#real)->bool)#((idx->int)->bool)->idx->(idx->num)->   *)
(*         int)->bool)                                                       *)
(*    of the spectral algebras of rh_admissible: the field type of the       *)
(*    residue fields integer_mod_ring p and the carrier type of the          *)
(*    spectral algebras of the transfer theorem (RH_TRANSFER_COMPACTNESS,    *)
(*    coefficients int). rh_admissible fixes the types of the fields and of  *)
(*    the spectral algebras, and the bound needs admissibility for the       *)
(*    spectral algebras that the low sensor law applies it to                *)
(*    (RH_ACTIVATION_LOW_SENSORS_LAW of RH/rh_activation_low_final.ml): at   *)
(*    other phantom types (for instance a field type with two elements)      *)
(*    admissibility is weaker and the bound is not available.                *)
(*    RH_CRITICAL_LINE_OF_COMPARISON (RH/rh_comparison_critical_line.ml)     *)
(*    cites this theorem, and RH_GAIN_LOWER_BOUND (proved for every model    *)
(*    and all types) at this model and these types.                          *)
(* Proof: the high law, the extraction law and the low sensor law            *)
(* (RH_ACTIVATION_HIGH_LAW of RH/rh_activation_high_bridge.ml,               *)
(* RH_ACTIVATION_EXTRACTION_LAW of RH/rh_activation_extraction_final.ml,     *)
(* RH_ACTIVATION_LOW_SENSORS_LAW); H from RH_COLD_PRICE_EXISTS_PF of         *)
(* Tensor/rh_price_global.ml on the algebraic numbers, with the inclusion I  *)
(* of the model of Q; Jq at the digit prime from                             *)
(* RH_COLD_PRICE_PRODUCT_FORMULA_AT_EXISTS_REDUCTION of                      *)
(* RH/rh_price_residue.ml.                                                   *)
(* Lemmas: RH_ACTIVATION_THEOREM_MODEL (the model of Q in C and its          *)
(* inclusion into the algebraic numbers), _INTEGERS, _RHO_HOM,               *)
(* _RHO_ONTO (the integers of the model and their reductions mod p),         *)
(* _RESIDUE (reduction prices at every prime) and _ESTIMATE (the bound by    *)
(* five).                                                                    *)
(* The Chebotarev input of _ESTIMATE is the theorem RH_PRIMES_CHEBOTAREV     *)
(* (RH/rh_primes_chebotarev_proof.ml), given to its proof; it is not a       *)
(* hypothesis of _ESTIMATE.                                                  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "ANT/relative_split.ml";;
needs "RH/rh_activation_statement.ml";;
needs "RH/rh_pressure_theorem.ml";;
needs "RH/rh_activation_sensor_product_formula.ml";;
needs "RH/rh_activation_gain_final.ml";;
needs "RH/rh_activation_transfer_main.ml";;
needs "RH/rh_activation_low_final.ml";;
needs "RH/rh_activation_high_bridge.ml";;
needs "RH/rh_activation_extraction_final.ml";;
needs "RH/rh_price_residue.ml";;
needs "Tensor/rh_price_global.ml";;
needs "RH/rh_primes_digit_basic.ml";;
needs "RH/rh_primes_frob_api.ml";;
needs "RH/rh_label_restriction.ml";;
needs "RH/rh_primes_chebotarev_proof.ml";;
needs "RH/rh_activation_gain_global.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_ACTIVATION_THEOREM_MODEL = prove
 (`number_field (subfield_generated complex_ring {}) /\
   extension_degree (subfield_generated (subfield_generated complex_ring {}) {},
                     subfield_generated complex_ring {}) I = 1 /\
   field (subfield_generated complex_ring {}) /\
   ring_homomorphism (subfield_generated complex_ring {},algebraic_numbers) I /\
   algebraically_closed_field algebraic_numbers`,
  ASM_SMT_TAC[SUBFIELD_GENERATED_IDEMPOT; NUMBER_FIELD_PRIME_SUBFIELD;
    FIELD_COMPLEX_RING; RING_CHAR_COMPLEX_RING;
    ALGEBRAIC_NUMBERS_CLOSURE;
    algebraic_extension; field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let RH_ACTIVATION_THEOREM_INTEGERS = prove
 (`ring_carrier (ring_of_integers (subfield_generated complex_ring {})) =
      {Cx(real_of_int n) | n IN (:int)} /\
   ring_0 (ring_of_integers (subfield_generated complex_ring {})) = Cx(&0) /\
   ring_1 (ring_of_integers (subfield_generated complex_ring {})) = Cx(&1) /\
   ring_neg (ring_of_integers (subfield_generated complex_ring {})) = (--) /\
   ring_add (ring_of_integers (subfield_generated complex_ring {})) = (+) /\
   ring_mul (ring_of_integers (subfield_generated complex_ring {})) = ( * )`,
  ASM_SIMP_TAC[RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER; FIELD_COMPLEX_RING;
    COMPLEX_RING_OF_INT; ring_of_integers; SUBRING_GENERATED; SUBFIELD_GENERATED;
    COMPLEX_RING_CLAUSES]);;

let RH_ACTIVATION_THEOREM_RHO_HOM = prove
 (`!p. ring_homomorphism
         (ring_of_integers (subfield_generated complex_ring {}),
          integer_mod_ring p)
         (\z:complex. ring_of_int (integer_mod_ring p) (int_of_real (Re z)))`,
  GEN_TAC THEN REWRITE_TAC[ring_homomorphism; RH_ACTIVATION_THEOREM_INTEGERS; IMP_CONJ;
    RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC; IN_UNIV; SUBSET; FORALL_IN_IMAGE; RE_CX;
    int_tybij; RING_OF_INT; GSYM CX_MUL; RE_NEG; RE_ADD; GSYM int_neg_th;
    GSYM int_add_th; GSYM int_mul_th] THEN
  ASM_SMT_TAC[int_of_num_th;
    int_tybij; RING_OF_INT_CLAUSES]);;

let RH_ACTIVATION_THEOREM_RHO_ONTO = prove
 (`!p. IMAGE (\z:complex. ring_of_int (integer_mod_ring p) (int_of_real (Re z)))
             (ring_carrier (ring_of_integers (subfield_generated complex_ring {}))) =
       ring_carrier (integer_mod_ring p)`,
  GEN_TAC THEN REWRITE_TAC[RH_ACTIVATION_THEOREM_INTEGERS; EXTENSION; IN_IMAGE;
    IN_ELIM_THM; IN_UNIV] THEN
  X_GEN_TAC `y:int` THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[RING_OF_INT];
    DISCH_TAC THEN EXISTS_TAC `Cx(real_of_int y)` THEN
    REWRITE_TAC[RE_CX; int_tybij] THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[INTEGER_MOD_RING_OF_INT] THEN
    ASM_SMT_TAC[INTEGER_MOD_RING; INT_REM_0; INT_REM_LT]]);;

let RH_ACTIVATION_THEOREM_RESIDUE = prove
 (`!(H:(real^2)layout->(idx->complex)->real option) p.
     rh_cold_price algebraic_numbers H /\
     rh_cold_price_product_formula_at algebraic_numbers H
       (subfield_generated complex_ring {}) I /\
     prime p
     ==> ?Jp. rh_cold_price (integer_mod_ring p) Jp /\
              rh_activation_extraction_is_reduction integer_ring
                (rh_cold_price_global algebraic_numbers H
                   (subfield_generated complex_ring {}) I)
                (ring_of_int (integer_mod_ring p)) Jp`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`algebraic_numbers`;
                 `H:(real^2)layout->(idx->complex)->real option`;
                 `subfield_generated complex_ring {}`; `I:complex->complex`;
                 `integer_mod_ring p`;
                 `\z:complex. ring_of_int (integer_mod_ring p) (int_of_real (Re z))`]
         RH_COLD_PRICE_PRODUCT_FORMULA_AT_EXISTS_REDUCTION) THEN
  ASM_REWRITE_TAC[RH_ACTIVATION_THEOREM_MODEL; FIELD_INTEGER_MOD_RING;
                  RH_ACTIVATION_THEOREM_RHO_HOM;
                  RH_ACTIVATION_THEOREM_RHO_ONTO] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `J:plane_price_int` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[rh_activation_extraction_is_reduction;
                                 RH_COLD_PRICE_GLOBAL_APPLY; I_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`L:(real^2)layout`;
    `\x:idx. ring_of_int (subfield_generated complex_ring {})
                         ((TT:idx->int) x)`]) THEN
  REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED; COMPLEX_RING_OF_INT;
    RH_ACTIVATION_THEOREM_INTEGERS; I_THM; RE_CX; int_tybij; IN_ELIM_THM; IN_UNIV] THEN
  ANTS_TAC THENL [MESON_TAC[]; REWRITE_TAC[]]);;

let RH_ACTIVATION_THEOREM_ESTIMATE = prove
 (`!q (H:(real^2)layout->(idx->complex)->real option)
    (Jq:plane_price_int) (sa:num#real) (C:num).
     rh_digit_prime q /\
     rh_cold_price algebraic_numbers H /\
     rh_cold_price_product_formula algebraic_numbers H /\
     rh_cold_price (integer_mod_ring q) Jq /\
     rh_activation_extraction_is_reduction integer_ring
       (rh_cold_price_global algebraic_numbers H
          (subfield_generated complex_ring {}) I)
       (rh_digit_prime_res q) Jq
     ==> rh_primes_scale_large q sa
           (\s. rh_primes_scale_excess q s
                ==> !(V:(real^2)view) (J:idx->bool) (lows:idx->rh_low)
                     (n:num) (y:num->idx->int).
                      FINITE (rh_view_carrier V) /\
                      ~(rh_view_carrier V = {}) /\
                      FINITE J /\ ~(n = 0) /\
                      (!i. i IN J ==> rh_low q (rh_view_carrier V) (lows i)) /\
                      rh_admissible q s C V J lows n y (:int)
                        (:(num#((real^2#real)->bool)#((idx->int)->bool)->idx->
                           (idx->num)->int)->bool)
                      ==> rh_gain (subfield_generated complex_ring {})
                            (rh_price_restrict H I) q Jq V J lows n y <= &5)`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  ASSUME_TAC RH_PRIMES_CHEBOTAREV THEN
  (SUBGOAL_THEN `rh_cold_price_product_formula_at algebraic_numbers H
                  (subfield_generated complex_ring {}) I` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_cold_price_product_formula; RH_ACTIVATION_THEOREM_MODEL];
    ALL_TAC]) THEN
  (MP_TAC(INST_TYPE [`:complex`,`:A`; `:complex`,`:K`]
     RH_ACTIVATION_HIGH_LAW) THEN
  DISCH_THEN(MP_TAC o SPECL [`q:num`; `sa:num#real`; `&C:real`]) THEN
  DISCH_THEN(X_CHOOSE_THEN `D:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "high")))) THEN
  (MP_TAC(SPECL [`log(&q) + &C`; `D:real`; `&1`]
    (INST_TYPE [`:complex`,`:A`; `:complex`,`:K`]
      RH_ACTIVATION_EXTRACTION_LAW)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LT_01] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC LOG_POS THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2 o CONJUNCT1 o
      GEN_REWRITE_RULE I [rh_digit_prime]) THEN ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `Next:num` (LABEL_TAC "ext"))]) THEN
  (FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [rh_primes_chebotarev]) THEN
  DISCH_THEN(X_CHOOSE_THEN `Maux:real` (LABEL_TAC "aux"))) THEN
  (MP_TAC(SPECL [`q:num`; `sa:num#real`; `C:num`]
    (INST_TYPE [`:complex`,`:A`] RH_ACTIVATION_LOW_SENSORS_LAW)) THEN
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
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (REMOVE_THEN "mnum" (MP_TAC o SPEC `s:rh_scale`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  REMOVE_THEN "mreal" (MP_TAC o SPEC `s:rh_scale`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC]) THEN
  (REMOVE_THEN "aux" (MP_TAC o SPEC `&(rh_primes_scale_m s)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC)) THEN
  (MP_TAC(SPEC_ALL RH_ACTIVATION_THEOREM_RESIDUE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Jp:plane_price_int` STRIP_ASSUME_TAC)) THEN
  (REMOVE_THEN "low" (MP_TAC o SPEC `s:rh_scale`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`algebraic_numbers`;
    `rh_cold_price_global algebraic_numbers H
       (subfield_generated complex_ring {}) I`;
    `V:(real^2)view`; `J:idx->bool`; `lows:idx->rh_low`; `n:num`;
    `y:num->idx->int`]) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RH_COLD_PRICE_GLOBAL THEN
    ASM_REWRITE_TAC[RH_ACTIVATION_THEOREM_MODEL];
    DISCH_THEN(X_CHOOSE_THEN `S:rh_int_sensors` STRIP_ASSUME_TAC)]) THEN
  (SUBGOAL_THEN `2 <= rh_primes_scale_m s` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_SCALE_M_GE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log(&q)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2 o CONJUNCT1 o
      GEN_REWRITE_RULE I [rh_digit_prime]) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log(&(rh_primes_scale_m s))` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC]) THEN
  (REMOVE_THEN "high" (MP_TAC o SPEC `s:rh_scale`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 < p`]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`algebraic_numbers`; `H:(real^2)layout->(idx->complex)->real option`;
    `subfield_generated complex_ring {}`; `I:complex->complex`]) THEN
  ASM_REWRITE_TAC[RH_ACTIVATION_THEOREM_MODEL] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`V:(real^2)view`; `n:num`; `y:num->idx->int`; `S:rh_int_sensors`]) THEN
  ASM_REWRITE_TAC[rh_activation_high_budget; rh_activation_high_height] THEN
  ANTS_TAC) THENL
  [(REWRITE_TAC[REAL_DIV_1] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; SQRT_POS_LE];
    ASM_SMT_TAC[rh_admissible; rh_digit_prime_c; rh_digit_cost]]); ALL_TAC] THEN
  (DISCH_THEN(X_CHOOSE_THEN `T':rh_int_sensors` STRIP_ASSUME_TAC)) THEN
  (REMOVE_THEN "ext" (MP_TAC o SPEC `rh_primes_scale_m s`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`algebraic_numbers`; `H:(real^2)layout->(idx->complex)->real option`;
    `subfield_generated complex_ring {}`; `I:complex->complex`; `q:num`;
    `Jq:plane_price_int`]) THEN
  ASM_REWRITE_TAC[RH_ACTIVATION_THEOREM_MODEL] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`p:num`; `ring_of_int (integer_mod_ring p)`; `Jp:plane_price_int`]) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`V:(real^2)view`; `J:idx->bool`; `lows:idx->rh_low`; `n:num`;
    `y:num->idx->int`; `T':rh_int_sensors`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC) THENL
  [(CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_SENSORS_COVERS_MONO];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_WIDTH_LE_MONO THEN
  EXISTS_TAC `&(rh_primes_scale_m s) * rh_digit_prime_c q +
              &C * sqrt(log(&(rh_primes_scale_m s)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[rh_admissible];
    ALL_TAC] THEN
  REWRITE_TAC[rh_digit_prime_c; rh_digit_cost] THEN
  SUBGOAL_THEN `sqrt(log(&(rh_primes_scale_m s))) <= &(rh_primes_scale_m s)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LSQRT THEN REWRITE_TAC[REAL_POS] THEN
    TRANS_TAC REAL_LE_TRANS `&(rh_primes_scale_m s)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LOG_LE_REFL THEN ASM_ARITH_TAC;
      REWRITE_TAC[REAL_POW_2] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= c /\ c * s <= c * m ==> m * l + c * s <= (l + c) * m`) THEN
  ASM_SIMP_TAC[REAL_POS; REAL_LE_LMUL]); ALL_TAC] THEN
  (DISCH_TAC) THEN
  (ASM_SIMP_TAC[rh_gain; RH_COLD_PRICE_RESTRICT_CENTER; RH_ACTIVATION_THEOREM_MODEL] THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RH_COLD_PRICE_GLOBAL_APPLY]) THEN
  ASM_REAL_ARITH_TAC));;

let RH_ARITHMETIC_BOUND = prove
 (`!q. rh_digit_prime q
       ==> ?(H:(real^2)layout->(idx->complex)->real option)
            (Jq:plane_price_int).
             rh_cold_price (subfield_generated complex_ring {}) H /\
             rh_cold_price (integer_mod_ring q) Jq /\
             !(sa:num#real) (C:num).
               ?Bd. rh_primes_scale_large q sa
                      (\s. rh_primes_scale_excess q s
                           ==> !(V:(real^2)view) (J:idx->bool)
                                (lows:idx->rh_low) (n:num)
                                (y:num->idx->int).
                                 FINITE (rh_view_carrier V) /\
                                 ~(rh_view_carrier V = {}) /\
                                 FINITE J /\ ~(n = 0) /\
                                 (!i. i IN J
                                      ==> rh_low q (rh_view_carrier V)
                                            (lows i)) /\
                                 rh_admissible q s C V J lows n y
                                   (:int)
                                   (:(num#((real^2#real)->bool)#
                                      ((idx->int)->bool)->idx->
                                      (idx->num)->int)->bool)
                                 ==> rh_gain
                                      (subfield_generated complex_ring {})
                                      H q Jq V J lows n y <= Bd)`,
  MP_TAC(CONJ (CONJUNCT1 RH_ACTIVATION_THEOREM_MODEL)
              (CONJUNCT1(CONJUNCT2 RH_ACTIVATION_THEOREM_MODEL))) THEN
  STRIP_TAC THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  MP_TAC RH_COLD_PRICE_EXISTS_PF THEN
  DISCH_THEN(X_CHOOSE_THEN `H:(real^2)layout->(idx->complex)->real option`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `rh_cold_price_product_formula_at algebraic_numbers H
                  (subfield_generated complex_ring {}) I` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_cold_price_product_formula; RH_ACTIVATION_THEOREM_MODEL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`H:(real^2)layout->(idx->complex)->real option`; `q:num`]
    RH_ACTIVATION_THEOREM_RESIDUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rh_digit_prime]);
    DISCH_THEN(X_CHOOSE_THEN `Jq:plane_price_int` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `rh_price_restrict (H:(real^2)layout->(idx->complex)->real option)
                     (I:complex->complex)` THEN
  EXISTS_TAC `Jq:plane_price_int` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_COLD_PRICE_RESTRICT; RH_ACTIVATION_THEOREM_MODEL];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN EXISTS_TAC `&5` THEN
  MATCH_MP_TAC RH_ACTIVATION_THEOREM_ESTIMATE THEN
  ASM_SMT_TAC[FUN_EQ_THM; rh_digit_prime_res; INTEGER_MOD_RING_OF_INT]);;
