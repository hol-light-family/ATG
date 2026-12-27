(* ========================================================================= *)
(* Digit polynomials: a nonnegative integer below exp(n h) is the value of   *)
(* the integer polynomial abc_rational_probes_digits_poly n b d (the sum     *)
(* over j < n of X(d j) X(b)^j) at any point whose b coordinate is the base  *)
(* ceil(exp h) and whose digit coordinates d j carry suitable digits         *)
(* (ABC_RATIONAL_PROBES_DIGITS_WRITE); the polynomial has total degree at    *)
(* most n and coefficient 1-norm at most n (_DIGITS_DEGREE,                  *)
(* _DIGITS_NORM_LE).                                                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Polynomials as in Tensor/tr_shared_mv_polynomial_coefficient.ml, over   *)
(*   integer_ring, in variables of a type V: the polynomial ring is          *)
(*   poly_ring integer_ring (:V). The value of P at z is                     *)
(*   poly_evaluate integer_ring P z; the total degree is poly_deg.           *)
(* - The digit coordinates are d:num->V with an explicit length n (the       *)
(*   values for j < n matter): abc_rational_probes_digits_poly n b d.        *)
(* - The norm of integer polynomials (the coefficient 1-norm, i.e. the l1    *)
(*   seminorm at radius 1 for the absolute value of the integers) is the     *)
(*   abbreviation                                                            *)
(*     abc_rational_probes_norm P =                                          *)
(*       tr_mv_polynomial_l1 integer_ring (\x. abs(real_of_int x))           *)
(*         (\i. &1) P                                                        *)
(*   (Tensor/tr_shared_mv_polynomial_norm.ml);                               *)
(*   ABC/abc_rational_probes_bounds.ml and ABC/abc_rational_probes_codes.ml  *)
(*   use it too.                                                             *)
(* - The base is abc_rational_probes_digits_base h = abc_nat_ceil(exp h),    *)
(*   with the natural ceiling of ABC/abc_basic.ml.                           *)
(* - ABC_RATIONAL_PROBES_DIGITS_WRITE: the digits are c:num->num with        *)
(*   c j < abc_rational_probes_digits_base h for j < n.                      *)
(* Priority: num (degrees, digits).                                          *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_basic.ml";;
needs "Tensor/tr_shared_mv_polynomial_norm.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let abc_rational_probes_norm = new_definition
 `abc_rational_probes_norm (P:(V->num)->int) =
    tr_mv_polynomial_l1 integer_ring (\x:int. abs(real_of_int x)) (\i:V. &1) P`;;

let abc_rational_probes_digits_poly = new_definition
 `abc_rational_probes_digits_poly (n:num) (b:V) (d:num->V) =
    ring_sum (poly_ring integer_ring (:V)) {j | j < n}
      (\j. poly_mul integer_ring (poly_var integer_ring (d j))
             (ring_pow (poly_ring integer_ring (:V))
                       (poly_var integer_ring b) j))`;;

let ABC_RATIONAL_PROBES_NORM_SEMINORM = prove
 (`tr_mv_polynomial_ring_seminorm integer_ring (\x:int. abs(real_of_int x))`,
  REWRITE_TAC[tr_mv_polynomial_ring_seminorm; INTEGER_RING; IN_UNIV; int_neg_th; int_add_th;
    int_mul_th; int_of_num_th; REAL_ABS_NUM; REAL_ABS_NEG; REAL_ABS_MUL; REAL_LE_REFL] THEN
  REAL_ARITH_TAC);;

let ABC_RATIONAL_PROBES_DIGITS_TERM_IN = prove
 (`!(b:V) (d:num->V) j.
        poly_mul integer_ring (poly_var integer_ring (d j))
          (ring_pow (poly_ring integer_ring (:V)) (poly_var integer_ring b) j)
        IN ring_carrier(poly_ring integer_ring (:V))`,
  SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV; RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_POW;
    RING_POLYNOMIAL_VAR]);;

let ABC_RATIONAL_PROBES_DIGITS_POLY_IN_POLY_RING = prove
 (`!n (b:V) d.
        abc_rational_probes_digits_poly n b d IN
        ring_carrier(poly_ring integer_ring (:V))`,
  REWRITE_TAC[abc_rational_probes_digits_poly; RING_SUM]);;

let ABC_RATIONAL_PROBES_DIGITS_DEGREE = prove
 (`!n (b:V) d.
        poly_deg integer_ring (abc_rational_probes_digits_poly n b d) <= n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_rational_probes_digits_poly] THEN
  MATCH_MP_TAC POLY_DEG_RING_SUM_LE THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; ABC_RATIONAL_PROBES_DIGITS_TERM_IN] THEN
  ASM_SMT_TAC[POLY_DEG_MUL_LE; POLY_RING_CLAUSES; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_POW;
    POLY_DEG_VAR; POLY_DEG_VAR_POW]);;

let ABC_RATIONAL_PROBES_NORM_POLY_SEMINORM = prove
 (`!s:V->bool. tr_mv_polynomial_ring_seminorm (poly_ring integer_ring s)
                 abc_rational_probes_norm`,
  GEN_TAC THEN
  SUBGOAL_THEN `abc_rational_probes_norm:((V->num)->int)->real =
                tr_mv_polynomial_l1 integer_ring (\x:int. abs(real_of_int x))
                                    (\i:V. &1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; abc_rational_probes_norm]; ALL_TAC] THEN
  ASM_SMT_TAC[TR_MV_POLYNOMIAL_L1; ABC_RATIONAL_PROBES_NORM_SEMINORM]);;

let ABC_RATIONAL_PROBES_NORM_VAR = prove
 (`!i:V. abc_rational_probes_norm (poly_var integer_ring i) = &1`,
  ASM_SMT_TAC[abc_rational_probes_norm; TR_MV_POLYNOMIAL_L1_X; INTEGER_RING]);;

let ABC_RATIONAL_PROBES_NORM_NONNEG = prove
 (`!p:(V->num)->int. &0 <= abc_rational_probes_norm p`,
  ASM_SMT_TAC[abc_rational_probes_norm; tr_mv_polynomial_l1; SUM_POS_LE; REAL_LE_MUL;
    TR_MV_POLYNOMIAL_RADIUS_WEIGHT_NONNEG]);;

let ABC_RATIONAL_PROBES_NORM_VAR_POW_LE = prove
 (`!(i:V) j. abc_rational_probes_norm
               (ring_pow (poly_ring integer_ring (:V)) (poly_var integer_ring i) j)
             <= &1`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `j = 0` THENL
   [ASM_SMT_TAC[ring_pow; POLY_RING_CLAUSES; abc_rational_probes_norm; TR_MV_POLYNOMIAL_L1_ONE;
     INTEGER_RING];
    MP_TAC(ISPECL [`poly_ring integer_ring (:V)`; `abc_rational_probes_norm:((V->num)->int)->real`;
                   `poly_var integer_ring (i:V)`; `j:num`] TR_MV_NORM_POW) THEN
    ASM_SIMP_TAC[ABC_RATIONAL_PROBES_NORM_POLY_SEMINORM; ABC_RATIONAL_PROBES_NORM_VAR;
      REAL_POW_ONE; POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV; RING_POLYNOMIAL_VAR]]);;

let ABC_RATIONAL_PROBES_DIGITS_NORM_LE = prove
 (`!n (b:V) d.
        abc_rational_probes_norm (abc_rational_probes_digits_poly n b d) <= &n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_rational_probes_digits_poly] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_NORM_RING_SUM o lhand o snd) THEN
  REWRITE_TAC[ABC_RATIONAL_PROBES_NORM_POLY_SEMINORM; FINITE_NUMSEG_LT;
              ABC_RATIONAL_PROBES_DIGITS_TERM_IN] THEN
  MATCH_MP_TAC(REAL_ARITH `(y:real) <= z ==> (x:real) <= y ==> x <= z`) THEN
  MP_TAC(ISPECL [`{j:num | j < n}`;
                 `\j. abc_rational_probes_norm
                       (poly_mul integer_ring (poly_var integer_ring ((d:num->V) j))
                          (ring_pow (poly_ring integer_ring (:V))
                             (poly_var integer_ring (b:V)) j))`;
                 `&1`] SUM_BOUND) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM; REAL_MUL_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(REWRITE_RULE
    [tr_mv_polynomial_ring_seminorm]
    (ISPEC `(:V)` ABC_RATIONAL_PROBES_NORM_POLY_SEMINORM))))) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`poly_var integer_ring ((d:num->V) j)`;
    `ring_pow (poly_ring integer_ring (:V)) (poly_var integer_ring (b:V)) j`]) THEN
  REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
  ASM_SMT_TAC[RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_POW; ABC_RATIONAL_PROBES_NORM_VAR;
    POLY_RING_CLAUSES; ABC_RATIONAL_PROBES_NORM_VAR_POW_LE]);;

let abc_rational_probes_digits_base = new_definition
 `abc_rational_probes_digits_base (h:real) = abc_nat_ceil(exp h)`;;

let ABC_RATIONAL_PROBES_DIGITS_BASE_LE = prove
 (`!h:real. &(abc_rational_probes_digits_base h) <= exp h + &1`,
  ASM_SMT_TAC[abc_rational_probes_digits_base; ABC_NAT_CEIL_LT_ADD_ONE;
    REAL_EXP_POS_LE]);;

let ABC_RATIONAL_PROBES_DIGITS_EXPAND = prove
 (`!B n m. 0 < B /\ m < B EXP n
           ==> ?c:num->num. (!j. j < n ==> c j < B) /\
                            nsum {j | j < n} (\j. c j * B EXP j) = m`,
  GEN_TAC THEN INDUCT_TAC THEN REPEAT STRIP_TAC THENL
   [EXISTS_TAC `\j:num. 0` THEN
    UNDISCH_TAC `m < B EXP 0` THEN
    REWRITE_TAC[EXP; LT; ARITH_RULE `m < 1 <=> m = 0`; EMPTY_GSPEC; NSUM_CLAUSES] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m MOD (B EXP n)`) THEN
  ASM_SIMP_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_RULE `0 < B ==> ~(B = 0)`] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\j. if j = n then m DIV (B EXP n) else (c:num->num) j` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RDIV_LT_EQ; EXP];
    ALL_TAC] THEN
  SUBGOAL_THEN `{j | j < SUC n} = n INSERT {j | j < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[NSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  ASM_SMT_TAC[NSUM_EQ]);;

let ABC_RATIONAL_PROBES_DIGITS_EVAL = prove
 (`!n (b:V) (d:num->V) (z:V->int).
        poly_evaluate integer_ring (abc_rational_probes_digits_poly n b d) z =
        isum {j | j < n} (\j. z (d j) * z b pow j)`,
  REPEAT GEN_TAC THEN SIMP_TAC[abc_rational_probes_digits_poly; POLY_EVALUATE_RING_SUM;
    INTEGER_RING; IN_UNIV; FINITE_NUMSEG_LT; ABC_RATIONAL_PROBES_DIGITS_TERM_IN] THEN
  ASM_SIMP_TAC[INTEGER_RING_SUM; POLY_RING_CLAUSES; POLY_EVALUATE_MUL; RING_POLYNOMIAL_VAR;
    RING_POLYNOMIAL_POW; INTEGER_RING;
    IN_UNIV; POLY_EVALUATE_POW; POLY_EVALUATE_VAR; INTEGER_RING_POW]);;

let ABC_RATIONAL_PROBES_DIGITS_WRITE = prove
 (`!n (b:V) (d:num->V) (h:real) (m:num).
        &m < exp(&n * h)
        ==> ?c:num->num.
              (!j. j < n ==> c j < abc_rational_probes_digits_base h) /\
              (!z:V->int.
                   z b = &(abc_rational_probes_digits_base h) /\
                   (!j. j < n ==> z (d j) = &(c j))
                   ==> poly_evaluate integer_ring
                         (abc_rational_probes_digits_poly n b d) z = &m)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `B = abc_rational_probes_digits_base h` THEN
  SUBGOAL_THEN `0 < B` ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_rational_probes_digits_base; ABC_NAT_CEIL_POS; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `m < B EXP n` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_POW] THEN
    ASM_SMT_TAC[REAL_LTE_TRANS; REAL_EXP_N; REAL_POW_LE2; REAL_EXP_POS_LE;
      abc_rational_probes_digits_base; ABC_NAT_LE_CEIL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_DIGITS_EXPAND) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:num->num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ABC_RATIONAL_PROBES_DIGITS_EVAL] THEN
  ASM_SMT_TAC[REAL_OF_NUM_ISUM; FINITE_NUMSEG_LT; ISUM_EQ; INT_OF_NUM_MUL; INT_OF_NUM_POW]);;
