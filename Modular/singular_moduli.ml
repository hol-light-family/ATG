(* ========================================================================= *)
(* Singular moduli: the modular invariant j is an algebraic integer at the   *)
(* imaginary quadratic points of the upper half-plane.                       *)
(*                                                                           *)
(* For n /= 0 the modular polynomial of level n (modular_polynomial n of     *)
(* FLT/mf_modpoly.ml) is the product of the X - j(g z) over the              *)
(* primitive integer matrices g in Hermite normal form of determinant n      *)
(* (hnf_prim n): a monic polynomial in X whose coefficients are polynomials  *)
(* in j(z) with integer coefficients. Hence                                  *)
(*                                                                           *)
(*   KLEIN_J_HNF_PRIM_INTEGRAL: j(g z) is integral over Z[j(z)] for g in     *)
(*     hnf_prim n: if j(z) is an algebraic integer, so is j(g z).            *)
(*   KLEIN_J_HECKE_INTEGRAL: for a prime p, if j(z) is an algebraic integer  *)
(*     then so are j(p z) and the j((z + i) / p) (the invariants of the      *)
(*     p + 1 sublattices of index p of the lattice Z z + Z).                 *)
(*                                                                           *)
(* If n >= 2 is not a square, the diagonal Phi_n(X,X) of the modular         *)
(* polynomial has the leading coefficient 1 or -1                            *)
(* (MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT of FLT/modcurve_phi.ml).       *)
(* If a point z of the upper half-plane is fixed by a primitive integer      *)
(* matrix M of determinant n, then M = h g with h in the modular group and g *)
(* in hnf_prim n, and j(g z) = j(h g z) = j(z): so j(z) is a root of         *)
(* Phi_n(X,X).                                                               *)
(*                                                                           *)
(*   KLEIN_J_FIXED_POINT_INTEGRAL: j(z) is an algebraic integer if z is      *)
(*     fixed by a primitive integer matrix whose determinant is at least 2   *)
(*     and not a square.                                                     *)
(*   KLEIN_J_QUADRATIC_INTEGRAL: j(z) is an algebraic integer at every       *)
(*     point z of the upper half-plane with a z^2 + b z + c = 0 for some     *)
(*     integers a /= 0, b, c.                                                *)
(*                                                                           *)
(* For the second theorem: such a point z is fixed by the matrix with the    *)
(* rows (x - b, -c) and (a, x), for every integer x. Its determinant is      *)
(* m = x^2 - b x + a c, with 4 m = (2 x - b)^2 + (4 a c - b^2), and it is    *)
(* primitive when x is prime to a. Here 4 a c - b^2 > 0, and for             *)
(* x = 1 + 4 a^3 c the number 2 x - b is larger than 4 a c - b^2, so that    *)
(* 4 m lies strictly between the squares of 2 x - b and 2 x - b + 1: m is    *)
(* not a square, and m >= 2.                                                 *)
(*                                                                           *)
(* The theta coordinates s = fermat_s and t = fermat_t of                    *)
(* Modular/fermat_theta.ml. The function L = s^4 satisfies                   *)
(*                                                                           *)
(*   j(8 z) L^2 (1 - L)^2 = 256 (1 - L + L^2)^3     (KLEIN_J_FERMAT_S_POW_4) *)
(*                                                                           *)
(* and this relation is unchanged when L is replaced by 1 - L = t^4 or by    *)
(* 1 / L. For u = 16 L it reads                                              *)
(*                                                                           *)
(*   (u^2 - 16 u + 256)^3 = j(8 z) u^2 (u - 16)^2,                           *)
(*                                                                           *)
(* a monic equation of degree 6 for u with coefficients in Z[j(8 z)]. Hence  *)
(*                                                                           *)
(*   FERMAT_THETA_ALGEBRAIC_INTEGER: if j(8 z) is an algebraic integer, then *)
(*     2 s, 2 / s, 2 t and 2 / t are algebraic integers at z.                *)
(*   FERMAT_THETA_QUADRATIC_INTEGRAL: at every imaginary quadratic point z   *)
(*     of the upper half-plane 2 s, 2 / s, 2 t and 2 / t are algebraic       *)
(*     integers, and s(z), t(z) are algebraic numbers.                       *)
(*                                                                           *)
(* Sources: H. Hasse, Neue Begruendung der komplexen Multiplikation I        *)
(* (1927), Satz 8; S. Lang, Elliptic Functions, chapter 5 (the modular       *)
(* equation); D. A. Cox, Primes of the Form x^2 + n y^2, section 11.         *)
(* ========================================================================= *)

needs "FLT/modcurve_phi.ml";;
needs "Modular/fermat_theta.ml";;
needs "ANT/algebraic_places.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The values of j at the points g z, g a primitive matrix in Hermite normal *)
(* form of determinant n, are roots of the modular polynomial of level n,    *)
(* which is monic with coefficients in Z[j(z)].                              *)
(* ------------------------------------------------------------------------- *)

let KLEIN_J_HNF_PRIM_INTEGRAL = prove
 (`!n (g:int^2^2) z.
        ~(n = 0) /\ g IN hnf_prim n /\ z IN upper_halfplane /\
        algebraic_integer(klein_j z)
        ==> algebraic_integer(klein_j(fractional_linear g z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` MODULAR_POLYNOMIAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`klein_j(fractional_linear (g:int^2^2) z)`; `z:complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `cproduct (hnf_prim n)
      (\M. klein_j(fractional_linear (g:int^2^2) z) -
           klein_j(fractional_linear M z)) =
    Cx(&0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[CPRODUCT_EQ_0; FINITE_HNF_PRIM; COMPLEX_SUB_REFL];
    DISCH_THEN(ASSUME_TAC o SYM)] THEN
  MATCH_MP_TAC ALGEBRAIC_INTEGER_MONIC_ROOT THEN
  MAP_EVERY EXISTS_TAC
   [`CARD(hnf_prim n)`;
    `\k. vsum (0..n * CARD(hnf_prim n))
              (\i. modular_polynomial n k i * klein_j z pow i)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS `vsum (0..n * CARD(hnf_prim n)) (\i. if i = 0 then
      Cx(&1) else vec 0)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[VSUM_EQ; complex_pow; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO;
       COMPLEX_VEC_0];
      REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0]];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC ALGEBRAIC_INTEGER_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC ALGEBRAIC_INTEGER_MUL THEN
    ASM_SIMP_TAC[ALGEBRAIC_INTEGER_POW] THEN
    MP_TAC(SPEC_ALL MODULAR_POLYNOMIAL_INTEGER) THEN
    ASM_SMT_TAC[ALGEBRAIC_INTEGER_INTEGER]]);;

(* ------------------------------------------------------------------------- *)
(* The neighbours of prime index: for a prime p the matrices of hnf_prim p   *)
(* are those with the rows (p,0), (0,1) and (1,b), (0,p) for b < p, which    *)
(* send z to p z and to (z + b) / p; and j has the period 1.                 *)
(* ------------------------------------------------------------------------- *)

let KLEIN_J_HECKE_INTEGRAL = prove
 (`!p z. prime p /\ z IN upper_halfplane /\ algebraic_integer(klein_j z)
         ==> algebraic_integer(klein_j(Cx(&p) * z)) /\
             !i. algebraic_integer(klein_j((z + Cx(&i)) / Cx(&p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[KLEIN_J_HNF_PRIM_INTEGRAL; HNF_PRIM_DIAG; MOEBIUS_HNF;
     COMPLEX_ADD_RID; COMPLEX_DIV_1];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN
  MP_TAC(SPECL
   [`p:num`; `ring_mat2 (&1) (&(i MOD p)) (&0) (&p):int^2^2`; `z:complex`]
   KLEIN_J_HNF_PRIM_INTEGRAL) THEN
  ASM_SIMP_TAC[HNF_PRIM_PRIME; MOEBIUS_HNF; COMPLEX_MUL_LID] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_HECKE_MATRICES];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`&(i DIV p):real`; `(z + Cx(&(i MOD p))) / Cx(&p)`]
    KLEIN_J_TRANSLATION) THEN
  REWRITE_TAC[INTEGER_CLOSED] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `Cx(&i) = Cx(&(i DIV p)) * Cx(&p) + Cx(&(i MOD p))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[CX_MUL; CX_ADD; REAL_OF_NUM_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The diagonal of a polynomial in two variables: the coefficient of x^s in  *)
(* sum_(k,i) c k i x^(k + i) is the sum of the c a (s - a), a <= s.          *)
(* ------------------------------------------------------------------------- *)

let SINGMOD_VSUM_DIAGONAL = prove
 (`!(c:num->num->complex) m n x.
        (!k i. m < k \/ n < i ==> c k i = Cx(&0))
        ==> vsum (0..m) (\k. vsum (0..n) (\i. c k i * x pow i) * x pow k) =
            vsum (0..m + n) (\s. vsum (0..s) (\a. c a (s - a)) * x pow s)`,
  MATCH_ACCEPT_TAC MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_VSUM_DIAG);;

(* ------------------------------------------------------------------------- *)
(* A point z with j(g z) = j(z) for some g in hnf_prim m, where m >= 2 is    *)
(* not a square: j(z) is a root of the diagonal Phi_m(X,X) of the modular    *)
(* polynomial, which has integer coefficients and the leading coefficient 1  *)
(* or -1.                                                                    *)
(* ------------------------------------------------------------------------- *)

let SINGMOD_HNF_PRIM_FIXED = prove
 (`!m (g:int^2^2) z.
        z IN upper_halfplane /\ g IN hnf_prim m /\
        klein_j(fractional_linear g z) = klein_j z /\
        2 <= m /\ ~(?k. m = k * k)
        ==> algebraic_integer(klein_j z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `m:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:num->num->int`; `b:num`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `c:num->num->int`; `b:num`]
    MODULAR_POLYNOMIAL_DATA_CX_COEFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cx") THEN
  MP_TAC(SPECL [`m:num`; `c:num->num->int`; `b:num`]
    MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num`
   (CONJUNCTS_THEN2 (LABEL_TAC "lead") (LABEL_TAC "top"))) THEN
  MP_TAC(SPEC `m:num` MODULAR_POLYNOMIAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "box")
   (MP_TAC o SPECL [`klein_j z`; `z:complex`])) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `cproduct (hnf_prim m)
      (\M. klein_j z - klein_j(fractional_linear M z)) = Cx(&0)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CPRODUCT_EQ_0; FINITE_HNF_PRIM] THEN
    EXISTS_TAC `g:int^2^2` THEN ASM_REWRITE_TAC[COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SINGMOD_VSUM_DIAGONAL] THEN
  USE_THEN "cx" (fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[VSUM_CX; GSYM int_isum] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `d <= CARD(hnf_prim m) + m * CARD(hnf_prim m)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `isum (0..d) (\a. (c:num->num->int) a (d - a)) = &0`
    MP_TAC THENL
     [MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `a:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      SUBGOAL_THEN `Cx(real_of_int((c:num->num->int) a (d - a))) = Cx(&0)`
      MP_TAC THENL
       [ASM_SMT_TAC[];
        REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq]];
      USE_THEN "lead" (DISJ_CASES_THEN SUBST1_TAC) THEN
      CONV_TAC INT_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum (0..d)
         (\s. Cx(real_of_int(isum (0..s) (\a. (c:num->num->int) a (s - a)))) *
              klein_j z pow s) = Cx(&0)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_NUMSEG; LE_0; NOT_LE] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  REWRITE_TAC[ALGEBRAIC_INTEGER_EXPLICIT] THEN
  MAP_EVERY EXISTS_TAC
   [`d:num`;
    `\i. real_of_int(isum (0..d) (\a. (c:num->num->int) a (d - a)) *
                     isum (0..i) (\a. c a (i - a)))`] THEN
  REWRITE_TAC[INTEGER_REAL_OF_INT] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SIMP_TAC[int_mul_th; CX_MUL; GSYM COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL;
      FINITE_NUMSEG; COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Fixed points of primitive integer matrices. An integer matrix of          *)
(* determinant m > 0 is h r with h in the modular group and r in Hermite     *)
(* normal form, and r is primitive if the matrix is.                         *)
(* ------------------------------------------------------------------------- *)

let KLEIN_J_FIXED_POINT_INTEGRAL = prove
 (`!(g:int^2^2) m z.
        z IN upper_halfplane /\ mat2_primitive g /\
        ring_matrix_det integer_ring g = &m /\
        2 <= m /\ ~(?k. m = k * k) /\
        fractional_linear g z = z
        ==> algebraic_integer(klein_j z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `g:int^2^2`] HECKE_MATRICES_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`h:int^2^2`; `r:int^2^2`] THEN STRIP_TAC THEN
  MATCH_MP_TAC SINGMOD_HNF_PRIM_FIXED THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `r:int^2^2`] THEN
  ASM_SIMP_TAC[hnf_prim; IN_ELIM_THM] THEN ASM_SMT_TAC[mat2_primitive;
    MAT2_DIVIDES_MUL_RIGHT; KLEIN_J_FRACTIONAL_LINEAR;
    FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; FRACTIONAL_LINEAR_MUL_POS;
      IN_MODULAR_GROUP; INTEGER_MATRIX_DET_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Imaginary quadratic points. The discriminant of an integer quadratic      *)
(* equation with a root in the upper half-plane is negative; and a number    *)
(* strictly between two consecutive squares is not a square.                 *)
(* ------------------------------------------------------------------------- *)

let SINGMOD_DISCRIMINANT = prove
 (`!z (a:int) (b:int) (c:int).
        z IN upper_halfplane /\ ~(a = &0) /\
        Cx(real_of_int a) * z pow 2 + Cx(real_of_int b) * z +
        Cx(real_of_int c) = Cx(&0)
        ==> b pow 2 < &4 * a * c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; int_lt; int_eq; int_mul_th; int_pow_th;
    int_of_num_th; COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_CX;
    IM_CX; COMPLEX_POW_2; complex_mul; RE; IM; REAL_ADD_RID] THEN
  MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
   [`Re z`,`x:real`; `Im z`,`y:real`; `real_of_int a`,`u:real`;
    `real_of_int b`,`v:real`; `real_of_int c`,`w:real`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&4 * (u:real) * w - v pow 2 = (&2 * u * y) pow 2`
  ASSUME_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LT_POW_2; REAL_ENTIRE]);;

let SINGMOD_NOT_SQUARE = prove
 (`!(t:int) (d:int) (k:int).
        &0 < d /\ d < t /\ &0 <= k ==> ~(k pow 2 = t pow 2 + d)`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC(INT_ARITH `(k:int) <= t \/ t + &1 <= k`) THENL
   [ASM_SMT_TAC[INT_POW_LE2];
    MP_TAC(SPECL [`2`; `t + &1:int`; `k:int`] INT_POW_LE2) THEN
    ASM_SMT_TAC[]]);;

let KLEIN_J_QUADRATIC_INTEGRAL = prove
 (`!z (a:int) (b:int) (c:int).
        z IN upper_halfplane /\ ~(a = &0) /\
        Cx(real_of_int a) * z pow 2 + Cx(real_of_int b) * z +
        Cx(real_of_int c) = Cx(&0)
        ==> algebraic_integer(klein_j z)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `x:int = &1 + &4 * a pow 3 * c` THEN
  SUBGOAL_THEN `&4 * (a:int) * c - b pow 2 < &2 * x - b` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    MP_TAC(SPECL [`a pow 2 - &1:int`; `&4 * (a:int) * c`] INT_LE_MUL) THEN
    MP_TAC(SPEC `&4 * (b:int) - &1` INT_LE_SQUARE) THEN
    MP_TAC(SPEC `b:int` INT_LE_SQUARE) THEN
    MP_TAC(SPECL [`&1:int`; `a:int`] INT_LE_SQUARE_ABS) THEN
    ASM_SMT_TAC[SINGMOD_DISCRIMINANT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?m. &m:int = x pow 2 - b * x + a * c /\ 2 <= m /\ ~(?k. m = k * k)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&2:int <= x pow 2 - b * x + a * c` ASSUME_TAC THENL
     [MP_TAC(SPECL [`2`; `&2:int`; `&2 * (x:int) - b`] INT_POW_LE2) THEN
      ASM_SMT_TAC[SINGMOD_DISCRIMINANT];
      ALL_TAC] THEN
    EXISTS_TAC `num_of_int((x:int) pow 2 - b * x + a * c)` THEN
    SUBGOAL_THEN
     `&(num_of_int((x:int) pow 2 - b * x + a * c)):int =
      x pow 2 - b * x + a * c`
    ASSUME_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_LE] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` MP_TAC) THEN
    DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_MUL] THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`&2 * (x:int) - b`; `&4 * (a:int) * c - b pow 2`; `&2 * &k:int`]
     SINGMOD_NOT_SQUARE) THEN
    ASM_SMT_TAC[SINGMOD_DISCRIMINANT];
    ALL_TAC] THEN
  MATCH_MP_TAC KLEIN_J_FIXED_POINT_INTEGRAL THEN
  MAP_EVERY EXISTS_TAC [`ring_mat2 (x - b) (--c) a x:int^2^2`; `m:num`] THEN
  ASM_SIMP_TAC[INTEGER_MATRIX_DET_MAT2; mat2_primitive;
                  RING_MAT2_COMPONENT; FRACTIONAL_LINEAR_MAT2] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "x" THEN CONV_TAC INTEGER_RULE;
    INT_ARITH_TAC;
    REWRITE_TAC[int_sub_th; int_neg_th; CX_SUB; CX_NEG] THEN
    SUBGOAL_THEN `~(Cx(real_of_int a) * z + Cx(real_of_int x) = Cx(&0))`
    MP_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN
      REWRITE_TAC[IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID; REAL_ENTIRE] THEN
      UNDISCH_TAC `z IN upper_halfplane` THEN
      UNDISCH_TAC `~(a:int = &0)` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE; int_eq; int_of_num_th] THEN
      REAL_ARITH_TAC;
      UNDISCH_TAC
       `Cx(real_of_int a) * z pow 2 + Cx(real_of_int b) * z +
        Cx(real_of_int c) = Cx(&0)` THEN
      CONV_TAC COMPLEX_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* The modular function lambda: a number l with                              *)
(* j l^2 (1 - l)^2 = 256 (1 - l + l^2)^3 for an algebraic integer j. Then    *)
(* u = 16 l is a root of                                                     *)
(*   u^6 - 48 u^5 + (1536 - j) u^4 + (32 j - 28672) u^3                      *)
(*     + (393216 - 256 j) u^2 - 3145728 u + 16777216,                        *)
(* that is of (u^2 - 16 u + 256)^3 - j u^2 (u - 16)^2; and the relation      *)
(* holds for 1 - l and 1 / l as well.                                        *)
(* ------------------------------------------------------------------------- *)

let SINGMOD_LAMBDA_INTEGRAL = prove
 (`!j l. algebraic_integer j /\
         j * l pow 2 * (Cx(&1) - l) pow 2 =
         Cx(&256) * (Cx(&1) - l + l pow 2) pow 3
         ==> algebraic_integer(Cx(&16) * l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGEBRAIC_INTEGER_MONIC_ROOT THEN
  MAP_EVERY EXISTS_TAC
   [`6`;
    `\i. if i = 0 then Cx(&16777216)
         else if i = 1 then --Cx(&3145728)
         else if i = 2 then Cx(&393216) - Cx(&256) * j
         else if i = 3 then Cx(&32) * j - Cx(&28672)
         else if i = 4 then Cx(&1536) - j
         else if i = 5 then --Cx(&48)
         else Cx(&1)`] THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_INTEGER_SUB; ALGEBRAIC_INTEGER_MUL;
     ALGEBRAIC_INTEGER_NEG; ALGEBRAIC_INTEGER_NUM];
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_VSUM_CONV) THEN
    REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    CONV_TAC COMPLEX_RING]);;

let SINGMOD_LAMBDA_COMPLEMENT = prove
 (`!j l. j * l pow 2 * (Cx(&1) - l) pow 2 =
         Cx(&256) * (Cx(&1) - l + l pow 2) pow 3
         ==> j * (Cx(&1) - l) pow 2 * (Cx(&1) - (Cx(&1) - l)) pow 2 =
             Cx(&256) *
             (Cx(&1) - (Cx(&1) - l) + (Cx(&1) - l) pow 2) pow 3`,
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let SINGMOD_LAMBDA_INVERSE = prove
 (`!j l. ~(l = Cx(&0)) /\
         j * l pow 2 * (Cx(&1) - l) pow 2 =
         Cx(&256) * (Cx(&1) - l + l pow 2) pow 3
         ==> j * inv l pow 2 * (Cx(&1) - inv l) pow 2 =
             Cx(&256) * (Cx(&1) - inv l + inv l pow 2) pow 3`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `!l. ~(l = Cx(&0)) /\ l pow 6 * x = l pow 6 * y ==> x = y`) THEN
  EXISTS_TAC `l:complex` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `l pow 6 * j * inv l pow 2 * (Cx(&1) - inv l) pow 2 =
    j * l pow 2 * (Cx(&1) - l) pow 2 /\
    l pow 6 * Cx(&256) * (Cx(&1) - inv l + inv l pow 2) pow 3 =
    Cx(&256) * (Cx(&1) - l + l pow 2) pow 3`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  UNDISCH_TAC `~(l = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let SINGMOD_FOURTH_ROOT = prove
 (`!j l w. algebraic_integer j /\ w pow 4 = l /\
           j * l pow 2 * (Cx(&1) - l) pow 2 =
           Cx(&256) * (Cx(&1) - l + l pow 2) pow 3
           ==> algebraic_integer(Cx(&2) * w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGEBRAIC_INTEGER_POW_ROOT THEN
  EXISTS_TAC `4` THEN ASM_SMT_TAC[COMPLEX_POW_MUL; CX_POW;
    SINGMOD_LAMBDA_INTEGRAL]);;

(* ------------------------------------------------------------------------- *)
(* The theta coordinates: s^4 is the function lambda at 8 z, t^4 = 1 - s^4,  *)
(* and 2 s, 2 / s, 2 t, 2 / t are fourth roots of 16 l for l = s^4, 1 / s^4, *)
(* t^4, 1 / t^4.                                                             *)
(* ------------------------------------------------------------------------- *)

let FERMAT_THETA_ALGEBRAIC_INTEGER = prove
 (`!z. z IN upper_halfplane /\ algebraic_integer(klein_j(Cx(&8) * z))
       ==> algebraic_integer(Cx(&2) * fermat_s z) /\
           algebraic_integer(Cx(&2) * inv(fermat_s z)) /\
           algebraic_integer(Cx(&2) * fermat_t z) /\
           algebraic_integer(Cx(&2) * inv(fermat_t z))`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FERMAT_THETA_QUARTIC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP KLEIN_J_FERMAT_S_POW_4) THEN
  REWRITE_TAC[COMPLEX_RING `(s:complex) pow 8 = (s pow 4) pow 2`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SINGMOD_LAMBDA_COMPLEMENT) THEN
  SUBGOAL_THEN `Cx(&1) - fermat_s z pow 4 = fermat_t z pow 4`
  SUBST1_TAC THENL
   [UNDISCH_TAC `fermat_s z pow 4 + fermat_t z pow 4 = Cx(&1)` THEN
    CONV_TAC COMPLEX_RING;
    DISCH_TAC] THEN
  ASM_SMT_TAC[SINGMOD_FOURTH_ROOT; COMPLEX_POW_INV; SINGMOD_LAMBDA_INVERSE;
    COMPLEX_POW_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Imaginary quadratic points. A number x for which 2 x is an algebraic      *)
(* integer is an algebraic number; and if a z^2 + b z + c = 0, then 8 z is   *)
(* imaginary quadratic too: a (8 z)^2 + 8 b (8 z) + 64 c = 0.                *)
(* ------------------------------------------------------------------------- *)

let SINGMOD_HALF_ALGEBRAIC = prove
 (`!x. algebraic_integer(Cx(&2) * x) ==> x IN ring_carrier algebraic_numbers`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP ALGEBRAIC_INTEGER_IN_ALGEBRAIC_NUMBERS) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `x = (Cx(&2) * x) / Cx(&2)` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_FIELD; ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_CLOSED]]);;

let FERMAT_THETA_QUADRATIC_INTEGRAL = prove
 (`!z (a:int) (b:int) (c:int).
        z IN upper_halfplane /\ ~(a = &0) /\
        Cx(real_of_int a) * z pow 2 + Cx(real_of_int b) * z +
        Cx(real_of_int c) = Cx(&0)
        ==> algebraic_integer(Cx(&2) * fermat_s z) /\
            algebraic_integer(Cx(&2) * inv(fermat_s z)) /\
            algebraic_integer(Cx(&2) * fermat_t z) /\
            algebraic_integer(Cx(&2) * inv(fermat_t z)) /\
            fermat_s z IN ring_carrier algebraic_numbers /\
            fermat_t z IN ring_carrier algebraic_numbers`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FERMAT_THETA_ALGEBRAIC_INTEGER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC KLEIN_J_QUADRATIC_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `&8 * b:int`; `&64 * c:int`] THEN
    ASM_REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX];
      UNDISCH_TAC
       `Cx(real_of_int a) * z pow 2 + Cx(real_of_int b) * z +
        Cx(real_of_int c) = Cx(&0)` THEN
      CONV_TAC COMPLEX_RING];
    STRIP_TAC THEN ASM_SIMP_TAC[SINGMOD_HALF_ALGEBRAIC]]);;
