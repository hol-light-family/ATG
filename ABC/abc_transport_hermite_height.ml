(* ========================================================================= *)
(* Height of Hermite transport. Each linear factor of a basis polynomial     *)
(* costs at most 2 + m + |t| as a multiplier on the absolute coefficients    *)
(* after any of the translations needed for the samples; the product over    *)
(* the fewer than m nu factors, and one more such exponential for the row    *)
(* sums, bound the row sums of the integral Hermite matrix at shift t.       *)
(*                                                                           *)
(* Encoding (see ABC/abc_transport_hermite_matrix.ml): the sum over the      *)
(* slots is the sum over abc_transport_hermite_slot m nu; an entry is        *)
(* real_of_int of the entry of the matrix over integer_ring at t. The        *)
(* argument 2 + m + |t| of log is at least 2.                                *)
(* The bound is ABC_TRANSPORT_HERMITE_MATRIX_HEIGHT; the lemmas are          *)
(* ABC_TRANSPORT_HERMITE_HFACTOR (one linear factor), _HFACTOR_POW (a        *)
(* power of a linear factor), _HPROD (the product over a finite set) and     *)
(* _FUND_BOUND (a basis polynomial).                                         *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_transport_hermite_matrix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_TRANSPORT_HERMITE_HFACTOR = prove
 (`!x c p B A.
        p IN ring_carrier(poly_ring real_ring (:1)) /\
        (!d. abs(coeff d (poly_taylor_shift real_ring x p)) <= B) /\
        &1 + abs(x - c) <= A
        ==> !d. abs(coeff d (poly_taylor_shift real_ring x
                    (ring_mul (poly_ring real_ring (:1))
                       (poly_sub real_ring (poly_var real_ring one)
                          (poly_const real_ring c)) p))) <= A * B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`real_ring`; `x:real`]
    RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT) THEN
  REWRITE_TAC[REAL_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
    POLY_X_MINUS_A_IN_CARRIER; ABC_TRANSPORT_HERMITE_XA_SHIFT;
    REAL_FIELD_CLAUSES; IN_UNIV; POLY_RING_CLAUSES; COEFF_POLY_MUL_X_MINUS;
    ABC_TRANSPORT_HERMITE_POLY_OF_IN; POLY_TAYLOR_SHIFT_IN_CARRIER]) THEN
  X_GEN_TAC `d:num` THEN
  TRANS_TAC REAL_LE_TRANS `B + abs(x - c) * B` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `abs u <= B /\ abs((x - c) * q) <= y
      ==> abs(u - (c - x) * q) <= B + y`) THEN
    ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_LMUL];
    REWRITE_TAC[REAL_ARITH `B + y * B = (&1 + y) * B`] THEN
    ASM_SMT_TAC[REAL_LE_RMUL]]);;

let ABC_TRANSPORT_HERMITE_HFACTOR_POW = prove
 (`!x c A b p.
        p IN ring_carrier(poly_ring real_ring (:1)) /\
        (!d. abs(coeff d (poly_taylor_shift real_ring x p)) <= A pow b) /\
        &1 + abs(x - c) <= A
        ==> !n d. abs(coeff d (poly_taylor_shift real_ring x
                    (ring_mul (poly_ring real_ring (:1))
                       (ring_pow (poly_ring real_ring (:1))
                          (poly_sub real_ring (poly_var real_ring one)
                             (poly_const real_ring c)) n) p)))
                  <= A pow (n + b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[ring_pow; ADD_CLAUSES; RING_MUL_LID]; ALL_TAC] THEN
  REWRITE_TAC[ring_pow; ADD_CLAUSES; real_pow] THEN
  ASM_SMT_TAC[RING_MUL_ASSOC; RING_POW; ABC_TRANSPORT_HERMITE_HFACTOR;
    RING_MUL; POLY_X_MINUS_A_IN_CARRIER; REAL_RING_CLAUSES]);;

let ABC_TRANSPORT_HERMITE_HPROD = prove
 (`!x A nu s.
        FINITE s /\ (!k. k IN s ==> &1 + abs(x - &k) <= A) /\ &1 <= A
        ==> !d. abs(coeff d (poly_taylor_shift real_ring x
                    (ring_product (poly_ring real_ring (:1)) s
                       (\k. ring_pow (poly_ring real_ring (:1))
                              (poly_sub real_ring (poly_var real_ring one)
                                 (poly_const real_ring
                                    (ring_of_num real_ring k))) nu))))
                <= A pow (CARD s * nu)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; CARD_CLAUSES; MULT_CLAUSES;
     real_pow] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT; REAL_RING_CLAUSES;
      RING_HOMOMORPHISM_1; POLY_RING_CLAUSES; COEFF_POLY_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `s:num->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SMT_TAC[RING_PRODUCT_CLAUSES;
    CARD_CLAUSES; RING_POW; POLY_X_MINUS_A_IN_CARRIER; REAL_RING_CLAUSES;
    ABC_TRANSPORT_HERMITE_HFACTOR_POW; RING_PRODUCT;
    REAL_RING_OF_NUM]);;

let ABC_TRANSPORT_HERMITE_FUND_BOUND = prove
 (`!x A m nu j.
        j IN abc_transport_hermite_slot m nu /\
        (!k. k < m ==> &1 + abs(x - &k) <= A) /\ &1 <= A
        ==> !d. abs(coeff d (poly_taylor_shift real_ring x
                    (abc_transport_hermite_fundamental real_ring m nu j)))
                <= A pow (m * nu)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FST(j:num#num) < m` ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_transport_hermite_slot; IN_CROSS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`x:real`; `A:real`; `nu:num`;
                 `{k:num | k < m} DELETE FST(j:num#num)`]
    ABC_TRANSPORT_HERMITE_HPROD) THEN
  ASM_SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG_LT; IN_DELETE; IN_ELIM_THM;
               CARD_DELETE; CARD_NUMSEG_LT] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`x:real`; `ring_of_num real_ring (FST(j:num#num)):real`;
                 `A:real`; `(m - 1) * nu`;
                 `ring_product (poly_ring real_ring (:1))
                    ({k:num | k < m} DELETE FST(j:num#num))
                    (\k. ring_pow (poly_ring real_ring (:1))
                           (poly_sub real_ring (poly_var real_ring one)
                              (poly_const real_ring
                                 (ring_of_num real_ring k))) nu)`]
    ABC_TRANSPORT_HERMITE_HFACTOR_POW) THEN
  ASM_SIMP_TAC[RING_PRODUCT; REAL_RING_OF_NUM] THEN
  DISCH_THEN(MP_TAC o SPEC `SND(j:num#num)`) THEN
  REWRITE_TAC[GSYM REAL_RING_OF_NUM;
    GSYM abc_transport_hermite_fundamental] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `d:num` THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  ASM_SMT_TAC[REAL_POW_MONO; ABC_TRANSPORT_HERMITE_SLOT_BOUND]);;

let ABC_TRANSPORT_HERMITE_MATRIX_HEIGHT = prove
 (`!m nu t i.
        i IN abc_transport_hermite_slot m nu
        ==> sum (abc_transport_hermite_slot m nu)
                (\j. abs(real_of_int
                           (abc_transport_hermite_matrix integer_ring m nu t
                              i j)))
            <= exp(((&10 * &m) * &nu) * log((&2 + &m) + abs(real_of_int t)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `A = (&2 + &m) + abs(real_of_int t)` THEN
  SUBGOAL_THEN `FST(i:num#num) < m` ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_transport_hermite_slot; IN_CROSS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN abc_transport_hermite_slot m nu
        ==> abs(real_of_int(abc_transport_hermite_matrix integer_ring m nu t
                              i j)) <= A pow (m * nu)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num#num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `real_of_int(abc_transport_hermite_matrix integer_ring m nu t i j) =
      abc_transport_hermite_matrix real_ring m nu (real_of_int t) i j`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[REAL_RING_OF_INT; ABC_TRANSPORT_HERMITE_MATRIX_MAP;
       RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING];
      ALL_TAC] THEN
    REWRITE_TAC[abc_transport_hermite_matrix; abc_transport_hermite_sample;
      REAL_RING_CLAUSES; REAL_RING_OF_NUM] THEN
    ASM_SMT_TAC[ABC_TRANSPORT_HERMITE_FUND_BOUND];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&(CARD(abc_transport_hermite_slot m nu)) * A pow (m * nu)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_BOUND; abc_transport_hermite_slot; FINITE_CROSS;
     FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SIMP_TAC[abc_transport_hermite_slot; CARD_CROSS; FINITE_NUMSEG_LT;
           CARD_NUMSEG_LT] THEN
  TRANS_TAC REAL_LE_TRANS `A pow (m * nu) * A pow (m * nu)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `&2 pow (m * nu)` THEN
      ASM_SMT_TAC[REAL_OF_NUM_POW; LT_POW2_REFL;
        REAL_POW_LE2];
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_POW_ADD; REAL_OF_NUM_MUL; REAL_EXP_N; EXP_LOG;
    REAL_POW_MONO]);;
