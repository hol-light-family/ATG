(* ========================================================================= *)
(* Integer multiples of an integer m among the complex numbers, and          *)
(* division by Delta.                                                        *)
(*                                                                           *)
(* zmultiple m x says that the complex number x is Cx(real_of_int(m * t))    *)
(* for an integer t. These are closed under sums, differences, finite sums   *)
(* and integer factors (ZMULTIPLE_ADD, ZMULTIPLE_SUB, ZMULTIPLE_VSUM,        *)
(* ZMULTIPLE_LMUL), and zmultiple (&1) x says that x is an integer           *)
(* (ZMULTIPLE_ONE).                                                          *)
(*                                                                           *)
(* Division by Delta = q + ... keeps multiples of m: if the sums             *)
(* sum_(i<=n) tau(i) c(n-i) are multiples of m for n <= J, then so is c(n)   *)
(* for n < J, since tau(0) = 0, tau(1) = 1 and tau is integral               *)
(* (ZMULTIPLE_DELTA_DIV).                                                    *)
(*                                                                           *)
(* The constant coefficient of a power of a form of level one is the power   *)
(* of the constant coefficient (QCOEFF_LEVEL_ONE_POW_0), and the constant 1  *)
(* and the powers of a function with an integral q-expansion have integral   *)
(* q-expansions (ZQEXP_ONE, ZQEXP_POW).                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 30 theorems of this file are kept.  *)

needs "FLT/mf_taurec.ml";;
let mf_sturmcong_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Complex numbers that are integer multiples of an integer m.               *)
(* ------------------------------------------------------------------------- *)

let zmultiple = new_definition
 `zmultiple (m:int) (x:complex) <=> ?t. x = Cx(real_of_int(m * t))`;;

let ZMULTIPLE_0 = prove
 (`!m. zmultiple m (Cx(&0))`,
  ASM_SMT_TAC[zmultiple; int_of_num_th]);;

let ZMULTIPLE_ADD = prove
 (`!m x y. zmultiple m x /\ zmultiple m y ==> zmultiple m (x + y)`,
  ASM_SMT_TAC[zmultiple; INT_ADD_LDISTRIB; int_add_th; CX_ADD]);;

let ZMULTIPLE_SUB = prove
 (`!m x y. zmultiple m x /\ zmultiple m y ==> zmultiple m (x - y)`,
  ASM_SMT_TAC[zmultiple; INT_SUB_LDISTRIB; int_sub_th; CX_SUB]);;

let ZMULTIPLE_LMUL = prove
 (`!m a x. zmultiple m x ==> zmultiple m (Cx(real_of_int a) * x)`,
  REWRITE_TAC[zmultiple] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `a * t:int` THEN
  ASM_SMT_TAC[CX_MUL]);;

let ZMULTIPLE_VSUM = prove
 (`!m (f:A->complex) s.
        FINITE s /\ (!i. i IN s ==> zmultiple m (f i))
        ==> zmultiple m (vsum s f)`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; VSUM_CLAUSES; COMPLEX_VEC_0;
    ZMULTIPLE_0; ZMULTIPLE_ADD]);;

let ZMULTIPLE_ONE = prove
 (`!x. zmultiple (&1) x <=> ?y. integer y /\ x = Cx y`,
  GEN_TAC THEN REWRITE_TAC[zmultiple; INT_MUL_LID] THEN
  ASM_SMT_TAC[int_tybij]);;

(* ------------------------------------------------------------------------- *)
(* Division by an integral power series with constant term 1 keeps           *)
(* multiples of m.                                                           *)
(* ------------------------------------------------------------------------- *)

let ZMULTIPLE_UNIT_DIV = prove
 (`!m d c J.
        d 0 = Cx(&1) /\ (!i. ?t. d i = Cx(real_of_int t)) /\
        (!n. n <= J ==> zmultiple m (vsum(0..n) (\i. d i * c(n - i))))
        ==> !n. n <= J ==> zmultiple m (c n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC
   `!n. n <= J ==> zmultiple m (vsum(0..n) (\i. d i * c(n - i)))` THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0;
    ADD_CLAUSES; COMPLEX_MUL_LID; SUB_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN `zmultiple m (vsum(1..n) (\i. d i * c(n - i)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ZMULTIPLE_VSUM THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    ASM_SMT_TAC[ZMULTIPLE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `c n = (c n + vsum(1..n) (\i. d i * c(n - i))) -
          vsum(1..n) (\i. d i * c(n - i))`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ASM_SIMP_TAC[ZMULTIPLE_SUB]]);;

(* ------------------------------------------------------------------------- *)
(* Division by Delta = q + ... keeps multiples of m: if the products         *)
(* sum_(i<=n) tau(i) c(n-i) are multiples of m for n <= J, then c(n) is      *)
(* one for n < J (ZMULTIPLE_UNIT_DIV for d(i) = tau(i + 1), since tau(0) = 0 *)
(* and tau(1) = 1).                                                          *)
(* ------------------------------------------------------------------------- *)

let ZMULTIPLE_DELTA_DIV = prove
 (`!m c J.
        (!n. n <= J ==> zmultiple m (vsum(0..n) (\i. rtau i * c(n - i))))
        ==> !n. n < J ==> zmultiple m (c n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:int`; `\i. rtau(i + 1)`; `c:num->complex`; `J - 1`]
    ZMULTIPLE_UNIT_DIV) THEN
  REWRITE_TAC[ADD_CLAUSES; RTAU_0_1] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [MESON_TAC[TAUZ]; ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k + 1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`1`; `\i. rtau i * (c:num->complex)((k + 1) - i)`; `0`;
                   `k:num`] VSUM_OFFSET) THEN
    SIMP_TAC[ADD_CLAUSES; ARITH_RULE `(k + 1) - (i + 1) = k - i`] THEN
    ASM_SMT_TAC[VSUM_CLAUSES_LEFT; RTAU_0_1; COMPLEX_MUL_LZERO;
      COMPLEX_ADD_LID];
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Powers: the constant coefficient of a power of a form of level one, and   *)
(* the integral q-expansion of a power.                                      *)
(* ------------------------------------------------------------------------- *)

let QCOEFF_LEVEL_ONE_POW_0 = prove
 (`!k f n. modular_form k (group_carrier modular_group) f
           ==> qcoefficient (&1) (\z. f z pow n) 0 =
               qcoefficient (&1) f 0 pow n`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THENL
   [SIMP_TAC[complex_pow; QCOEFF_CONST; REAL_LT_01];
    REWRITE_TAC[complex_pow] THEN
    MP_TAC(ISPECL [`k:num`; `n * k:num`; `f:complex->complex`;
                   `\z. (f:complex->complex) z pow n`]
           QCOEFF_LEVEL_ONE_MUL) THEN
    ASM_SMT_TAC[MODULAR_FORM_POW; NUMSEG_SING; VSUM_SING]]);;

let ZQEXP_ONE = prove
 (`zqexp (\z. Cx(&1))`,
  SIMP_TAC[zqexp; IN_UPPER_HALFPLANE; INTEGER_QSERIES_CONST; INTEGER_CLOSED]);;

let ZQEXP_POW = prove
 (`!f n. zqexp f ==> zqexp (\z. f z pow n)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[complex_pow; ZQEXP_ONE; ZQEXP_MUL]);;

the_interface := mf_sturmcong_saved_interface;;
