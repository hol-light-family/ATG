(* ========================================================================= *)
(* The Weierstrass functions wp and zeta of a lattice in the complex plane.  *)
(*                                                                           *)
(*   lattice_basis w1 w2      w1 is nonzero and w2 / w1 is not real          *)
(*   lattice_point w1 w2 p    the point m w1 + n w2, for a pair p = (m,n)    *)
(*                            of integers                                    *)
(*   period_lattice w1 w2     the lattice, the image of lattice_point        *)
(*   lattice_wp w1 w2 z       1 / z^2 + sum (1 / (z - l)^2 - 1 / l^2)        *)
(*   lattice_zeta w1 w2 z     1 / z + sum (1 / (z - l) + 1 / l + z / l^2)    *)
(*   lattice_wp_deriv w1 w2 z   -2 sum 1 / (z - l)^3, over all l             *)
(*   lattice_eisenstein w1 w2 k   the sum of 1 / l^k                         *)
(*   lattice_g2, lattice_g3   60 G_4 and 140 G_6                             *)
(*   lattice_eta w1 w2 l      the quasi-period zeta(z + l) - zeta(z)         *)
(*   lattice_s2 w1 w2         the constant of the canonical normalisation    *)
(*   int_box N                the pairs (m,n) with |m| <= N and |n| <= N     *)
(*   lattice_power_sum w1 w2 k z   the sum of 1 / (z - l)^k                  *)
(*   lattice_wp_higher w1 w2 i z   the i-th derivative of wp(z) - 1 / z^2    *)
(*                            near the origin                                *)
(*                                                                           *)
(* The sums run over the nonzero lattice points l, as sums of families       *)
(* indexed by pairs of integers in the sense of Multivariate/family_sums.ml  *)
(* (where a sum runs over all pairs the term for l = 0 is 0, since           *)
(* inv(Cx(&0)) = Cx(&0)). The sigma function and the addition formula are in *)
(* Modular/weierstrass_sigma.ml.                                             *)
(*                                                                           *)
(* Lattices: the lattice is a group (PERIOD_LATTICE_0, PERIOD_LATTICE_ADD,   *)
(* PERIOD_LATTICE_NEG, PERIOD_LATTICE_SUB), discrete                         *)
(* (FINITE_PERIOD_LATTICE_BOUNDED, PERIOD_LATTICE_DISCRETE), closed and      *)
(* countable with connected complement, and every point is congruent to one  *)
(* of bounded norm (LATTICE_REDUCE). The sums of 1 / l^k and of 1 / |l|^k    *)
(* converge for integers k >= 3 (LATTICE_INV_POW_SUMMABLE), and the terms of *)
(* the series above are bounded by a constant times max(|m|,|n|)^-3,         *)
(* uniformly on compact sets that avoid the nonzero lattice points           *)
(* (LATTICE_TERMS_BOUND).                                                    *)
(*                                                                           *)
(* Tools: the sum of a family is the limit of its sums over an exhaustion by *)
(* finite sets (FAMILY_SUMS_EXHAUSTION); a family of holomorphic functions   *)
(* with a summable bound near every point can be differentiated term by term *)
(* (HAS_COMPLEX_DERIVATIVE_FAMILY_SUM, from the theorem on uniform limits);  *)
(* and Liouville's theorem for elliptic functions: an entire doubly periodic *)
(* function is constant (LIOUVILLE_PERIOD_LATTICE), and a doubly periodic    *)
(* function that is holomorphic off the lattice and has the limit c at the   *)
(* origin is equal to c (ELLIPTIC_LIOUVILLE).                                *)
(*                                                                           *)
(* wp and zeta: both are holomorphic off the lattice, with the principal     *)
(* parts 1 / z^2 and 1 / z at the origin (LATTICE_WP_PRINCIPAL_PART,         *)
(* LATTICE_ZETA_PRINCIPAL_PART); zeta' = -wp and wp' = lattice_wp_deriv      *)
(* (LATTICE_ZETA_DERIVATIVE, LATTICE_WP_DERIVATIVE); wp is even, zeta and    *)
(* wp' are odd; wp and wp' have the lattice as periods (LATTICE_WP_PERIODIC, *)
(* LATTICE_WP_DERIV_PERIODIC) and zeta(z + l) = zeta(z) + eta(l)             *)
(* (LATTICE_ZETA_PERIODIC), where eta is additive on the lattice             *)
(* (LATTICE_ETA_ADD).                                                        *)
(*                                                                           *)
(* The Laurent expansion and the differential equation: the derivatives of   *)
(* wp(z) - 1 / z^2 are sums of inverse powers (lattice_power_sum,            *)
(* lattice_wp_higher) whose values at the origin are the Eisenstein sums     *)
(* (LATTICE_WP_HIGHER_0), so that Taylor's theorem gives the expansion to    *)
(* any order (LATTICE_WP_HIGHER_TAYLOR), in particular wp(z) = 1 / z^2 +     *)
(* 3 G_4 z^2 + 5 G_6 z^4 + O(z^5) and the corresponding expansion of wp'     *)
(* (LATTICE_WP_LAURENT). Hence, by ELLIPTIC_LIOUVILLE, wp'^2 = 4 wp^3 -      *)
(* g2 wp - g3 off the lattice (LATTICE_WP_DIFFERENTIAL_EQUATION).            *)
(*                                                                           *)
(* Legendre's relation (LEGENDRE_RELATION): eta(w1) w2 - eta(w2) w1 is       *)
(* 2 pi i if Im(cnj(w1) w2) > 0, and -2 pi i otherwise. The integral of zeta *)
(* along a segment whose midpoint is half a lattice point l is eta(l) / 2    *)
(* times the difference of the endpoints, by the reflection in the midpoint  *)
(* (LATTICE_ZETA_SEGMENT_INTEGRAL). The sides of the triangle with the       *)
(* vertices w1 + w2 / 2, -w2 / 2 and -w1 + w2 / 2 are such segments, and the *)
(* triangle contains the single lattice point 0, in its interior, so that    *)
(* the integral around it is 2 pi i times its winding number.                *)
(*                                                                           *)
(* The canonical normalisation (LATTICE_ETA_CANONICAL): for all lattice      *)
(* points l, eta(l) = s2 l + (pi / A) cnj(l), where A = |Im(cnj(w1) w2)| is  *)
(* the area of a period parallelogram.                                       *)
(*                                                                           *)
(* The scaled lattice: the lattice of c w1, c w2 is c times the lattice of   *)
(* w1, w2 (LATTICE_POINT_SCALE, PERIOD_LATTICE_SCALE), and for c not zero    *)
(* c w1, c w2 is a basis iff w1, w2 is one (LATTICE_BASIS_SCALE).            *)
(* ========================================================================= *)
(* Pruned for this repository: 127 of 135 theorems of this file are kept.    *)

needs "Multivariate/cauchy.ml";;
needs "Multivariate/family_sums.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Boxes of pairs of integers, an exhaustion of (:int#int) by finite sets.   *)
(* ------------------------------------------------------------------------- *)

let int_box = new_definition
 `int_box N = {p:int#int | abs(FST p) <= &N /\ abs(SND p) <= &N}`;;

let IN_INT_BOX = prove
 (`!N m n. (m,n) IN int_box N <=> abs m <= &N /\ abs n <= &N`,
  REWRITE_TAC[int_box; IN_ELIM_THM]);;

let INT_BOX_CROSS = prove
 (`!N. int_box N = {i:int | abs i <= &N} CROSS {i:int | abs i <= &N}`,
  REWRITE_TAC[int_box; EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS]);;

let INT_BOX_FINITE = prove
 (`!N. FINITE(int_box N)`,
  SIMP_TAC[INT_BOX_CROSS; FINITE_CROSS; FINITE_INT_ABS_LE]);;

let INT_BOX_MONO = prove
 (`!M N. M <= N ==> int_box M SUBSET int_box N`,
  REWRITE_TAC[GSYM INT_OF_NUM_LE; int_box; SUBSET; IN_ELIM_THM] THEN
  INT_ARITH_TAC);;

let INT_BOX_EXHAUSTS = prove
 (`!t:int#int->bool. FINITE t ==> ?N. !n. N <= n ==> t SUBSET int_box n`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[EMPTY_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `t:int#int->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `N:num`) STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `N + num_of_int(abs a + abs b)` THEN
  ASM_SMT_TAC[IN_INT_BOX; INT_OF_NUM_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* The sum of a family is the limit of its sums over an exhaustion.          *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_EXHAUSTION = prove
 (`!(f:A->real^N) s l (u:num->A->bool).
        (f family_sums l) s /\
        (!n. FINITE(u n) /\ u n SUBSET s) /\
        (!t. FINITE t /\ t SUBSET s ==> ?N. !n. N <= n ==> t SUBSET u n)
        ==> ((\n. vsum (u n) f) --> l) sequentially`,
  ASM_SMT_TAC[family_sums; LIM_SEQUENTIALLY]);;

(* ------------------------------------------------------------------------- *)
(* Termwise differentiation of a family of holomorphic functions that is     *)
(* dominated, near each point, by a summable family of constants.            *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_FAMILY_SUM = prove
 (`!(f:A->complex->complex) f' s k (u:num->A->bool).
      open s /\
      (!n. FINITE(u n) /\ u n SUBSET k) /\
      (!t. FINITE t /\ t SUBSET k ==> ?N. !n. N <= n ==> t SUBSET u n) /\
      (!i z. i IN k /\ z IN s
             ==> (f i has_complex_derivative f' i z) (at z)) /\
      (!z. z IN s ==> family_summable k (\i. f' i z)) /\
      (!z. z IN s
           ==> ?d h. &0 < d /\ cball(z,d) SUBSET s /\
                     family_summable k (\i. lift(h i)) /\
                     !i w. i IN k /\ w IN cball(z,d) ==> norm(f i w) <= h i)
      ==> !z. z IN s
              ==> ((\w. family_sum k (\i. f i w)) has_complex_derivative
                   family_sum k (\i. f' i z)) (at z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\n:num. \w. vsum (u n) (\i:A. (f:A->complex->complex) i w)`;
    `\n:num. \w. vsum (u n) (\i:A. (f':A->complex->complex) i w)`;
    `\w. family_sum k (\i:A. (f:A->complex->complex) i w)`;
    `s:complex->bool`] HAS_COMPLEX_DERIVATIVE_UNIFORM_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_VSUM];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN
    DISCH_THEN(X_CHOOSE_THEN `h:A->real` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A->bool`; `\w:complex i:A. (f:A->complex->complex) i w`;
      `h:A->real`; `e:real`] FAMILY_SUM_COMPARISON_UNIFORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[dist];
    ALL_TAC] THEN
  ASM_SMT_TAC[LIM_UNIQUE; TRIVIAL_LIMIT_SEQUENTIALLY; FAMILY_SUMS_EXHAUSTION;
    FAMILY_SUMS_FAMILY_SUM]);;

(* ------------------------------------------------------------------------- *)
(* A finite product is close to 1 if its factors are.                        *)
(* ------------------------------------------------------------------------- *)

let NORM_CPRODUCT_EXP_SUM_BOUND = prove
 (`!(f:A->complex) s.
        FINITE s
        ==> norm(cproduct s f) <= exp(sum s (\i. norm(f i - Cx(&1)))) /\
            norm(cproduct s f - Cx(&1)) <=
            exp(sum s (\i. norm(f i - Cx(&1)))) - &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\i:A. (f:A->complex) i - Cx(&1)`; `s:A->bool`]
    NORM_CPRODUCT_SUB_1_LE) THEN
  MP_TAC(ISPECL [`\i:A. norm((f:A->complex) i - Cx(&1))`; `s:A->bool`]
    PRODUCT_ADD_1_LE_EXP) THEN
  ASM_REWRITE_TAC[COMPLEX_RING `Cx(&1) + (x - Cx(&1)) = x`; ETA_AX] THEN
  ASM_SMT_TAC[NORM_POS_LE; NORM_TRIANGLE_SUB; COMPLEX_NORM_CX]);;

(* ------------------------------------------------------------------------- *)
(* Lattices in the complex plane.                                            *)
(* ------------------------------------------------------------------------- *)

let lattice_point = new_definition
 `lattice_point w1 w2 (p:int#int) =
        Cx(real_of_int(FST p)) * w1 + Cx(real_of_int(SND p)) * w2`;;

let period_lattice = new_definition
 `period_lattice w1 w2 = IMAGE (lattice_point w1 w2) (:int#int)`;;

let lattice_basis = new_definition
 `lattice_basis w1 w2 <=> ~(w1 = Cx(&0)) /\ ~(Im(w2 / w1) = &0)`;;

let LATTICE_POINT = prove
 (`!w1 w2 m n. lattice_point w1 w2 (m,n) =
               Cx(real_of_int m) * w1 + Cx(real_of_int n) * w2`,
  REWRITE_TAC[lattice_point]);;

let LATTICE_POINT_0 = prove
 (`!w1 w2. lattice_point w1 w2 (&0,&0) = Cx(&0)`,
  REWRITE_TAC[LATTICE_POINT; int_of_num_th] THEN CONV_TAC COMPLEX_RING);;

let LATTICE_POINT_ADD = prove
 (`!w1 w2 m n m' n'.
        lattice_point w1 w2 (m + m',n + n') =
        lattice_point w1 w2 (m,n) + lattice_point w1 w2 (m',n')`,
  REWRITE_TAC[LATTICE_POINT; int_add_th; CX_ADD] THEN CONV_TAC COMPLEX_RING);;

let LATTICE_POINT_NEG = prove
 (`!w1 w2 m n. lattice_point w1 w2 (--m,--n) = --lattice_point w1 w2 (m,n)`,
  REWRITE_TAC[LATTICE_POINT; int_neg_th; CX_NEG] THEN CONV_TAC COMPLEX_RING);;

let LATTICE_POINT_SUB = prove
 (`!w1 w2 m n m' n'.
        lattice_point w1 w2 (m - m',n - n') =
        lattice_point w1 w2 (m,n) - lattice_point w1 w2 (m',n')`,
  REWRITE_TAC[LATTICE_POINT; int_sub_th; CX_SUB] THEN CONV_TAC COMPLEX_RING);;

let LATTICE_POINT_SWAP = prove
 (`!w1 w2 m n. lattice_point w2 w1 (n,m) = lattice_point w1 w2 (m,n)`,
  REWRITE_TAC[LATTICE_POINT] THEN CONV_TAC COMPLEX_RING);;

let IN_PERIOD_LATTICE = prove
 (`!w1 w2 z. z IN period_lattice w1 w2 <=>
             ?m n. z = lattice_point w1 w2 (m,n)`,
  REWRITE_TAC[period_lattice; IN_IMAGE; IN_UNIV; EXISTS_PAIR_THM]);;

let LATTICE_POINT_IN_PERIOD_LATTICE = prove
 (`!w1 w2 p. lattice_point w1 w2 p IN period_lattice w1 w2`,
  REWRITE_TAC[period_lattice; IN_IMAGE; IN_UNIV] THEN MESON_TAC[]);;

let PERIOD_LATTICE_0 = prove
 (`!w1 w2. Cx(&0) IN period_lattice w1 w2`,
  REWRITE_TAC[IN_PERIOD_LATTICE] THEN MESON_TAC[LATTICE_POINT_0]);;

let PERIOD_LATTICE_ADD = prove
 (`!w1 w2 x y. x IN period_lattice w1 w2 /\ y IN period_lattice w1 w2
               ==> x + y IN period_lattice w1 w2`,
  REWRITE_TAC[IN_PERIOD_LATTICE] THEN MESON_TAC[LATTICE_POINT_ADD]);;

let PERIOD_LATTICE_NEG = prove
 (`!w1 w2 x. --x IN period_lattice w1 w2 <=> x IN period_lattice w1 w2`,
  REWRITE_TAC[IN_PERIOD_LATTICE] THEN
  MESON_TAC[LATTICE_POINT_NEG; COMPLEX_NEG_NEG]);;

let PERIOD_LATTICE_SUB = prove
 (`!w1 w2 x y. x IN period_lattice w1 w2 /\ y IN period_lattice w1 w2
               ==> x - y IN period_lattice w1 w2`,
  REWRITE_TAC[IN_PERIOD_LATTICE] THEN MESON_TAC[LATTICE_POINT_SUB]);;

let PERIOD_LATTICE_BASIS = prove
 (`!w1 w2. w1 IN period_lattice w1 w2 /\ w2 IN period_lattice w1 w2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_PERIOD_LATTICE] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`&1:int`; `&0:int`];
    MAP_EVERY EXISTS_TAC [`&0:int`; `&1:int`]] THEN
  REWRITE_TAC[LATTICE_POINT; int_of_num_th] THEN CONV_TAC COMPLEX_RING);;

let PERIOD_LATTICE_SYM = prove
 (`!w1 w2. period_lattice w2 w1 = period_lattice w1 w2`,
  REWRITE_TAC[EXTENSION; IN_PERIOD_LATTICE] THEN
  MESON_TAC[LATTICE_POINT_SWAP]);;

let PERIOD_LATTICE_ADD_EQ = prove
 (`!w1 w2 z l.
        l IN period_lattice w1 w2
        ==> (z + l IN period_lattice w1 w2 <=> z IN period_lattice w1 w2)`,
  MESON_TAC[PERIOD_LATTICE_ADD; PERIOD_LATTICE_SUB;
            COMPLEX_RING `(z + l) - l:complex = z`]);;

let PERIOD_LATTICE_SUB_EQ = prove
 (`!w1 w2 z l.
        l IN period_lattice w1 w2
        ==> (z - l IN period_lattice w1 w2 <=> z IN period_lattice w1 w2)`,
  SIMP_TAC[complex_sub; PERIOD_LATTICE_ADD_EQ; PERIOD_LATTICE_NEG]);;

let LATTICE_BASIS_NONZERO = prove
 (`!w1 w2. lattice_basis w1 w2 ==> ~(w1 = Cx(&0)) /\ ~(w2 = Cx(&0))`,
  ASM_SMT_TAC[lattice_basis; complex_div; COMPLEX_MUL_LZERO; IM_CX]);;

(* ------------------------------------------------------------------------- *)
(* Bounds for lattice points; the lattice is discrete.                       *)
(* ------------------------------------------------------------------------- *)

let LATTICE_POINT_LOWER_BOUND = prove
 (`!w1 w2. lattice_basis w1 w2
           ==> ?d. &0 < d /\
                   !m n. d * max (abs(real_of_int m)) (abs(real_of_int n))
                         <= norm(lattice_point w1 w2 (m,n))`,
  REWRITE_TAC[lattice_basis] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `norm(w1:complex) * abs(Im(w2 / w1)) / (&1 + &2 * norm(w2 / w1))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; COMPLEX_NORM_NZ; REAL_LT_DIV; NORM_POS_LE];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[LATTICE_POINT; COMPLEX_FIELD `~(w1 = Cx(&0)) ==> a * w1 + b * w2
    = w1 * (b * w2 / w1 + a)`; COMPLEX_NORM_MUL;
    REAL_ARITH `(a * b / c) * x:real = a * (b * x) / c`] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; NORM_POS_LE; REAL_LE_LDIV_EQ; REAL_MAX_SYM;
    NORM_LATTICE_POINT_LOWER_BOUND]);;

let LATTICE_POINT_UPPER_BOUND = prove
 (`!w1 w2 m n.
        norm(lattice_point w1 w2 (m,n)) <=
        (norm w1 + norm w2) * max (abs(real_of_int m)) (abs(real_of_int n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LATTICE_POINT] THEN
  MATCH_MP_TAC(NORM_ARITH
   `!x y. norm(a:complex) <= x /\ norm(b:complex) <= y /\ x + y <= z
          ==> norm(a + b) <= z`) THEN
  MAP_EVERY EXISTS_TAC
   [`norm(w1:complex) * max (abs(real_of_int m)) (abs(real_of_int n))`;
    `norm(w2:complex) * max (abs(real_of_int m)) (abs(real_of_int n))`] THEN
  ASM_SMT_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_LE_LMUL;
    NORM_POS_LE]);;

let LATTICE_POINT_EQ_0 = prove
 (`!w1 w2 m n.
        lattice_basis w1 w2
        ==> (lattice_point w1 w2 (m,n) = Cx(&0) <=> m = &0 /\ n = &0)`,
  ASM_SMT_TAC[LATTICE_POINT_0; LATTICE_POINT_LOWER_BOUND; COMPLEX_NORM_0;
    int_of_num_th; REAL_LT_MUL]);;

let LATTICE_POINT_INJ = prove
 (`!w1 w2 p q.
        lattice_basis w1 w2 /\ lattice_point w1 w2 p = lattice_point w1 w2 q
        ==> p = q`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `p1 - p1':int`; `p2 - p2':int`]
    LATTICE_POINT_EQ_0) THEN
  ASM_REWRITE_TAC[LATTICE_POINT_SUB; COMPLEX_SUB_REFL; PAIR_EQ] THEN
  INT_ARITH_TAC);;

let FINITE_LATTICE_POINTS_BOUNDED = prove
 (`!w1 w2 r. lattice_basis w1 w2
             ==> FINITE {p | norm(lattice_point w1 w2 p) <= r}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o
    MATCH_MP LATTICE_POINT_LOWER_BOUND) THEN
  MP_TAC(SPEC `r / d:real` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `int_box N` THEN
  REWRITE_TAC[INT_BOX_FINITE; SUBSET; FORALL_PAIR_THM; IN_ELIM_THM;
              IN_INT_BOX; int_le; int_abs_th; int_of_num_th] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:int`; `n:int`]) THEN
  MP_TAC(SPECL [`max (abs(real_of_int m)) (abs(real_of_int n))`; `r:real`;
                `d:real`] REAL_LE_RDIV_EQ) THEN
  ASM_REAL_ARITH_TAC);;

let FINITE_PERIOD_LATTICE_BOUNDED = prove
 (`!w1 w2 r. lattice_basis w1 w2
             ==> FINITE {l | l IN period_lattice w1 w2 /\ norm l <= r}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (lattice_point w1 w2)
                    {p | norm(lattice_point w1 w2 p) <= r}` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_LATTICE_POINTS_BOUNDED; SUBSET;
    IN_ELIM_THM; period_lattice; IN_IMAGE; IN_UNIV] THEN
  MESON_TAC[]);;

let PERIOD_LATTICE_DISCRETE = prove
 (`!w1 w2. lattice_basis w1 w2
           ==> ?r. &0 < r /\
                   !l. l IN period_lattice w1 w2 /\ norm l < r
                       ==> l = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o
    MATCH_MP LATTICE_POINT_LOWER_BOUND) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[IN_PERIOD_LATTICE] THEN
  X_GEN_TAC `l:complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  ASM_SIMP_TAC[LATTICE_POINT_EQ_0; int_eq; int_of_num_th] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= max (abs(real_of_int m)) (abs(real_of_int n))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_ABS_INTEGER_LEMMA; INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:int`; `n:int`]) THEN
  SUBGOAL_THEN
   `d * &1 <= d * max (abs(real_of_int m)) (abs(real_of_int n))`
  MP_TAC THENL [ASM_SIMP_TAC[REAL_LE_LMUL_EQ]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let LATTICE_POINT_EQ_0_PAIR = prove
 (`!w1 w2 p.
        lattice_basis w1 w2
        ==> (lattice_point w1 w2 p = Cx(&0) <=> p = (&0,&0))`,
  SIMP_TAC[FORALL_PAIR_THM; PAIR_EQ; LATTICE_POINT_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Topology of a lattice: closed, countable, with connected complement.      *)
(* ------------------------------------------------------------------------- *)

let CLOSED_PERIOD_LATTICE_DELETE = prove
 (`!w1 w2 a. lattice_basis w1 w2 ==> closed(period_lattice w1 w2 DELETE a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
    MATCH_MP PERIOD_LATTICE_DISCRETE) THEN
  MATCH_MP_TAC DISCRETE_IMP_CLOSED THEN EXISTS_TAC `r:real` THEN
  ASM_REWRITE_TAC[IN_DELETE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y - x:complex`) THEN
  ASM_SIMP_TAC[PERIOD_LATTICE_SUB] THEN CONV_TAC COMPLEX_RING);;

let CLOSED_PERIOD_LATTICE = prove
 (`!w1 w2. lattice_basis w1 w2 ==> closed(period_lattice w1 w2)`,
  MESON_TAC[CLOSED_PERIOD_LATTICE_DELETE; CLOSED_INSERT; INSERT_DELETE;
            PERIOD_LATTICE_0]);;

let OPEN_DIFF_PERIOD_LATTICE = prove
 (`!w1 w2. lattice_basis w1 w2
           ==> open((:complex) DIFF period_lattice w1 w2) /\
               open((:complex) DIFF (period_lattice w1 w2 DELETE Cx(&0)))`,
  SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_PERIOD_LATTICE;
           CLOSED_PERIOD_LATTICE_DELETE]);;

let COUNTABLE_PERIOD_LATTICE = prove
 (`!w1 w2. COUNTABLE(period_lattice w1 w2)`,
  ASM_SMT_TAC[period_lattice; COUNTABLE_IMAGE; CROSS_UNIV; COUNTABLE_CROSS;
    INT_COUNTABLE]);;

let CONNECTED_DIFF_PERIOD_LATTICE = prove
 (`!w1 w2. connected((:complex) DIFF period_lattice w1 w2)`,
  ASM_SMT_TAC[CONNECTED_OPEN_DIFF_COUNTABLE; DIMINDEX_2; OPEN_UNIV;
    CONNECTED_UNIV; COUNTABLE_PERIOD_LATTICE]);;

(* ------------------------------------------------------------------------- *)
(* Every point is congruent modulo the lattice to a point of bounded norm.   *)
(* ------------------------------------------------------------------------- *)

let LATTICE_REDUCE = prove
 (`!w1 w2 z.
        lattice_basis w1 w2
        ==> ?l. l IN period_lattice w1 w2 /\
                norm(z - l) <= norm w1 + norm w2`,
  REWRITE_TAC[lattice_basis] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = Im(z / w1) / Im(w2 / w1)` THEN
  ABBREV_TAC `s = Re(z / w1) - t * Re(w2 / w1)` THEN
  SUBGOAL_THEN `z = Cx s * w1 + Cx t * w2` ASSUME_TAC THENL
   [SUBGOAL_THEN `z / w1 = Cx s + Cx t * w2 / w1` MP_TAC THENL
     [REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_CX;
                  IM_MUL_CX] THEN
      MAP_EVERY EXPAND_TAC ["s"; "t"] THEN
      UNDISCH_TAC `~(Im(w2 / w1) = &0)` THEN CONV_TAC REAL_FIELD;
      UNDISCH_TAC `~(w1 = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  EXISTS_TAC
   `lattice_point w1 w2 (int_of_real(floor s),int_of_real(floor t))` THEN
  SIMP_TAC[LATTICE_POINT_IN_PERIOD_LATTICE; LATTICE_POINT; REAL_OF_INT_OF_REAL;
    FLOOR] THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_RING
   `(a * w1 + b * w2) - (c * w1 + d * w2):complex =
    (a - c) * w1 + (b - d) * w2`; GSYM CX_SUB] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(a:complex) <= x /\ norm(b:complex) <= y
    ==> norm(a + b) <= x + y`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  CONJ_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE; FLOOR]);;

(* ------------------------------------------------------------------------- *)
(* Half periods.                                                             *)
(* ------------------------------------------------------------------------- *)

let LATTICE_POINT_HALF = prove
 (`!w1 w2 a b.
        lattice_basis w1 w2 /\
        lattice_point w1 w2 (a,b) / Cx(&2) IN period_lattice w1 w2
        ==> ?m n. a = &2 * m /\ b = &2 * n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_PERIOD_LATTICE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:int` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:int` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `(a:int,b:int)`;
                `(m + m:int,n + n:int)`] LATTICE_POINT_INJ) THEN
  ASM_REWRITE_TAC[LATTICE_POINT_ADD; PAIR_EQ] THEN ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SYM) THEN CONV_TAC COMPLEX_RING;
    INT_ARITH_TAC]);;

let LATTICE_HALF_PERIODS = prove
 (`!w1 w2. lattice_basis w1 w2
           ==> ~(w1 / Cx(&2) IN period_lattice w1 w2) /\
               ~(w2 / Cx(&2) IN period_lattice w1 w2) /\
               ~((w1 + w2) / Cx(&2) IN period_lattice w1 w2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `&1:int`; `&0:int`]
    LATTICE_POINT_HALF) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `&0:int`; `&1:int`]
    LATTICE_POINT_HALF) THEN
  ASM_SMT_TAC[LATTICE_POINT_HALF; LATTICE_POINT; int_of_num_th;
    COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* Summability over the lattice.                                             *)
(* ------------------------------------------------------------------------- *)

let INT_PAIR_MAX_GE_1 = prove
 (`!m n:int. ~(m = &0 /\ n = &0)
             ==> &1 <= max (abs(real_of_int m)) (abs(real_of_int n))`,
  ASM_SMT_TAC[]);;

let REAL_INV_POW_LE_LEMMA = prove
 (`!a M x k. &0 < a /\ &1 <= M /\ a * M <= x
             ==> inv(x pow k) <= inv(a pow k) * inv(M pow k)`,
  ASM_SMT_TAC[REAL_INV_MUL; REAL_POW_MUL; REAL_LE_INV2; REAL_POW_LT;
    REAL_LT_MUL; REAL_POW_LE2]);;

let INT_PAIRS_INV_POW_SUMMABLE = prove
 (`!B k. 3 <= k
         ==> family_summable (:int#int)
              (\p. lift(B * inv(max (abs(real_of_int(FST p)))
                                    (abs(real_of_int(SND p))) pow k)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_INT_PAIRS THEN
  MAP_EVERY EXISTS_TAC [`abs B:real`; `k:num`] THEN
  ASM_REWRITE_TAC[NORM_LIFT; REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_POW;
    REAL_ARITH `abs(max (abs a) (abs b)) = max (abs a) (abs b)`;
    REAL_LE_REFL]);;

let LATTICE_INV_POW_SUMMABLE = prove
 (`!w1 w2 k.
        lattice_basis w1 w2 /\ 3 <= k
        ==> family_summable (:int#int)
              (\p. inv(lattice_point w1 w2 p pow k)) /\
            family_summable (:int#int)
              (\p. lift(inv(norm(lattice_point w1 w2 p) pow k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o
    MATCH_MP LATTICE_POINT_LOWER_BOUND) THEN
  CONJ_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_INT_PAIRS THEN
  MAP_EVERY EXISTS_TAC [`inv(d pow k):real`; `k:num`] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_INV; COMPLEX_NORM_POW; NORM_LIFT; REAL_ABS_INV;
    REAL_ABS_POW; REAL_ABS_NORM; REAL_INV_POW_LE_LEMMA; INT_PAIR_MAX_GE_1]);;

(* ------------------------------------------------------------------------- *)
(* On a compact set that meets the lattice at most in 0, the distance to     *)
(* the nonzero lattice points grows linearly.                                *)
(* ------------------------------------------------------------------------- *)

let LATTICE_SHIFT_LOWER_BOUND = prove
 (`!w1 w2 s.
        lattice_basis w1 w2 /\ compact s /\
        (!l. l IN period_lattice w1 w2 /\ ~(l = Cx(&0)) ==> ~(l IN s))
        ==> ?c. &0 < c /\
                !z m n. z IN s /\ ~(m = &0 /\ n = &0)
                        ==> c * max (abs(real_of_int m)) (abs(real_of_int n))
                            <= norm(z - lattice_point w1 w2 (m,n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "off"))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o
    MATCH_MP LATTICE_POINT_LOWER_BOUND) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `&2 * R / d` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MP_TAC(ISPECL
   [`IMAGE (lattice_point w1 w2) (int_box (N + 1) DELETE (&0,&0))`;
    `s:complex->bool`] SEPARATE_COMPACT_CLOSED) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[COMPACT_IMP_CLOSED; FINITE_IMP_COMPACT; FINITE_IMAGE;
      FINITE_DELETE; INT_BOX_FINITE; EXTENSION; IN_INTER; NOT_IN_EMPTY;
      IN_IMAGE; IN_DELETE; EXISTS_PAIR_THM; PAIR_EQ] THEN
    ASM_SMT_TAC[LATTICE_POINT_IN_PERIOD_LATTICE;
      LATTICE_POINT_EQ_0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (d / &2) (e / (&N + &1))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MIN; REAL_HALF; REAL_LT_DIV;
                 REAL_ARITH `&0 < &N + &1`];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `max (abs(real_of_int m)) (abs(real_of_int n)) <= &N + &1`
  THENL
   [TRANS_TAC REAL_LE_TRANS `e:real` THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `e / (&N + &1) * max (abs(real_of_int m))
        (abs(real_of_int n))` THEN
      ASM_SMT_TAC[real_div; REAL_MUL_ASSOC; REAL_LE_LMUL; REAL_MUL_SYM;
        REAL_LE_LDIV_EQ; INT_PAIR_MAX_GE_1];
      ONCE_REWRITE_TAC[NORM_SUB] THEN REWRITE_TAC[GSYM dist] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[IN_IMAGE; IN_INT_BOX]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `d / &2 * max (abs(real_of_int m)) (abs(real_of_int n))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:int`; `n:int`]) THEN
  UNDISCH_TAC `!x:complex. x IN s ==> norm x <= R` THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `&2 * R < d * max (abs(real_of_int m)) (abs(real_of_int n))`
  MP_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `d * &N` THEN
   ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_LT_LMUL];
    ALL_TAC] THEN
  SPEC_TAC(`max (abs(real_of_int m)) (abs(real_of_int n))`,`M:real`) THEN
  GEN_TAC THEN
  SPEC_TAC(`lattice_point w1 w2 (m,n)`,`l:complex`) THEN GEN_TAC THEN
  REWRITE_TAC[REAL_ARITH `d / &2 * M = (d * M) / &2`] THEN
  SPEC_TAC(`d * M:real`,`x:real`) THEN GEN_TAC THEN
  CONV_TAC NORM_ARITH);;

(* ------------------------------------------------------------------------- *)
(* Liouville's theorem for doubly periodic functions.                        *)
(* ------------------------------------------------------------------------- *)

let LIOUVILLE_PERIOD_LATTICE = prove
 (`!f w1 w2.
        lattice_basis w1 w2 /\ f holomorphic_on (:complex) /\
        (!z l. l IN period_lattice w1 w2 ==> f(z + l) = f z)
        ==> ?c. !z. f z = c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIOUVILLE_THEOREM THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BOUNDED_SUBSET THEN
  EXISTS_TAC
   `IMAGE (f:complex->complex)
          (cball(Cx(&0),norm(w1:complex) + norm(w2:complex)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[COMPACT_IMP_BOUNDED; COMPACT_CONTINUOUS_IMAGE; COMPACT_CBALL;
      CONTINUOUS_ON_SUBSET; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
    X_GEN_TAC `z:complex` THEN
    MP_TAC(SPEC_ALL LATTICE_REDUCE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:complex` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `z - l:complex` THEN
    ASM_REWRITE_TAC[IN_CBALL; dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`z - l:complex`; `l:complex`]) THEN
    ASM_REWRITE_TAC[COMPLEX_RING `z - l + l:complex = z`]]);;

let ELLIPTIC_LIOUVILLE = prove
 (`!f w1 w2 c.
        lattice_basis w1 w2 /\
        f holomorphic_on ((:complex) DIFF period_lattice w1 w2) /\
        (!z l. l IN period_lattice w1 w2 /\ ~(z IN period_lattice w1 w2)
               ==> f(z + l) = f z) /\
        (f --> c) (at (Cx(&0)))
        ==> !z. ~(z IN period_lattice w1 w2) ==> f z = c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hol")
   (CONJUNCTS_THEN2 (LABEL_TAC "per") (LABEL_TAC "lim")))) THEN
  ABBREV_TAC
   `g = \z. if z IN period_lattice w1 w2 then c
            else (f:complex->complex) z` THEN
  SUBGOAL_THEN `?a. !z. (g:complex->complex) z = a` MP_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[PERIOD_LATTICE_0]] THEN
  MATCH_MP_TAC LIOUVILLE_PERIOD_LATTICE THEN
  MAP_EVERY EXISTS_TAC [`w1:complex`; `w2:complex`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[PERIOD_LATTICE_ADD_EQ]] THEN
  SUBGOAL_THEN
   `(g:complex->complex) holomorphic_on
    ((:complex) DIFF period_lattice w1 w2)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HOLOMORPHIC_TRANSFORM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. (g:complex->complex) continuous (at z)` ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN
    ASM_CASES_TAC `z IN period_lattice w1 w2` THENL
     [ALL_TAC;
      ASM_SMT_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
        CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_DIFF_PERIOD_LATTICE]] THEN
    REWRITE_TAC[CONTINUOUS_AT] THEN
    SUBGOAL_THEN `(g:complex->complex) z = c` SUBST1_TAC THENL
     [EXPAND_TAC "g" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LIM_AT; dist] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    USE_THEN "lim" (MP_TAC o SPEC `e:real` o REWRITE_RULE[LIM_AT]) THEN
    ASM_REWRITE_TAC[dist; COMPLEX_SUB_RZERO] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
      MATCH_MP PERIOD_LATTICE_DISCRETE) THEN
    EXISTS_TAC `min d1 r` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
    X_GEN_TAC `x:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(x IN period_lattice w1 w2)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PERIOD_LATTICE_SUB; COMPLEX_NORM_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:complex->complex) x = f(x - z)` SUBST1_TAC THENL
     [EXPAND_TAC "g" THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "per" (MP_TAC o SPECL [`x - z:complex`; `z:complex`]) THEN
      REWRITE_TAC[COMPLEX_RING `x - z + z:complex = x`] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[PERIOD_LATTICE_SUB_EQ];
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UNIV; IN_UNIV;
           GSYM complex_differentiable] THEN
  X_GEN_TAC `z:complex` THEN
  MP_TAC(ISPECL
   [`g:complex->complex`; `ball(Cx(&0),norm(z:complex) + &1)`;
    `{l | l IN period_lattice w1 w2 /\ norm l <= norm(z:complex) + &1}`]
   NO_ISOLATED_SINGULARITY) THEN
  ASM_SIMP_TAC[OPEN_BALL; FINITE_PERIOD_LATTICE_BOUNDED;
               CONTINUOUS_AT_IMP_CONTINUOUS_ON] THEN
  ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; IN_BALL; dist; COMPLEX_SUB_LZERO;
    NORM_NEG; HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_BALL]);;

(* ------------------------------------------------------------------------- *)
(* Bounds, uniform on a compact set that meets the lattice at most in 0,     *)
(* for the terms of the series of the Weierstrass functions.                 *)
(* ------------------------------------------------------------------------- *)

let LATTICE_COMPACT_BOUNDS = prove
 (`!w1 w2 s.
      lattice_basis w1 w2 /\ compact s /\
      (!l. l IN period_lattice w1 w2 /\ ~(l = Cx(&0)) ==> ~(l IN s))
      ==> ?c d R W.
            &0 < c /\ &0 < d /\ &0 <= R /\ &0 <= W /\
            !z m n. z IN s /\ ~(m = &0 /\ n = &0)
                    ==> &1 <= max (abs(real_of_int m)) (abs(real_of_int n)) /\
                        norm z <= R /\
                        c * max (abs(real_of_int m)) (abs(real_of_int n))
                        <= norm(z - lattice_point w1 w2 (m,n)) /\
                        d * max (abs(real_of_int m)) (abs(real_of_int n))
                        <= norm(lattice_point w1 w2 (m,n)) /\
                        norm(lattice_point w1 w2 (m,n))
                        <= W * max (abs(real_of_int m)) (abs(real_of_int n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_SHIFT_LOWER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o
    MATCH_MP LATTICE_POINT_LOWER_BOUND) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`c:real`; `d:real`; `R:real`; `norm(w1:complex) + norm(w2:complex)`] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; INT_PAIR_MAX_GE_1; LATTICE_POINT_UPPER_BOUND;
    REAL_LE_ADD; NORM_POS_LE]);;

let REAL_INV_POW_MUL_LE_LEMMA = prove
 (`!a b M x y i j.
        &0 < a /\ &0 < b /\ &1 <= M /\ a * M <= x /\ b * M <= y
        ==> inv(x pow i * y pow j) <=
            inv(a pow i * b pow j) * inv(M pow (i + j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `inv(a pow i * b pow j) * inv((M:real) pow (i + j)) =
    inv((a * M) pow i * (b * M) pow j)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_INV_MUL; REAL_POW_MUL; REAL_POW_ADD];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LT_MUL; REAL_LE_INV2; REAL_POW_LT; REAL_LE_MUL2;
    REAL_POW_LE2]);;

let WEIERSTRASS_TERMS_BOUND_LEMMA = prove
 (`!c d R W z l M.
        &0 < c /\ &0 < d /\ &0 <= R /\ &0 <= W /\ &1 <= M /\
        norm z <= R /\ c * M <= norm(z - l) /\ d * M <= norm l /\
        norm l <= W * M
        ==> norm(inv(z - l) + inv l + z / l pow 2) <=
            (R pow 2 * inv(c * d pow 2)) * inv(M pow 3) /\
            norm(inv((z - l) pow 2) - inv(l pow 2)) <=
            (R * (&2 * W + R) * inv(c pow 2 * d pow 2)) * inv(M pow 3) /\
            norm(inv((z - l) pow 3)) <= inv(c pow 3) * inv(M pow 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = Cx(&0)) /\ ~(z - l = Cx(&0))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_NORM_NZ; REAL_LT_MUL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_FIELD `~(l = Cx(&0)) /\ ~(z - l = Cx(&0)) ==> inv(z -
      l) + inv l + z / l pow 2 = z pow 2 * inv((z - l) pow 1 * l pow 2)`;
      COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_POW] THEN
    MP_TAC(SPECL [`c:real`; `d:real`; `M:real`; `norm(z - l:complex)`;
                  `norm(l:complex)`; `1`; `2`] REAL_INV_POW_MUL_LE_LEMMA) THEN
    ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_MUL2; REAL_POW_LE2;
      REAL_POW_LE; NORM_POS_LE; REAL_LE_INV_EQ; REAL_LE_MUL];
    ASM_SIMP_TAC[COMPLEX_FIELD `~(l = Cx(&0)) /\ ~(z - l = Cx(&0)) ==> inv((z -
      l) pow 2) - inv(l pow 2) = (z * (Cx(&2) * l - z)) * inv((z - l) pow 2 * l
      pow 2)`; COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_POW] THEN
    MP_TAC(SPECL [`c:real`; `d:real`; `M:real`; `norm(z - l:complex)`;
                  `norm(l:complex)`; `2`; `2`] REAL_INV_POW_MUL_LE_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `((R:real) * ((&2 * W + R) * M)) * (inv(c pow 2 * d
      pow 2) * inv(M pow 4))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE; REAL_LE_INV_EQ; REAL_POW_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[NORM_POS_LE] THEN
      TRANS_TAC REAL_LE_TRANS `&2 * W * M + (R:real) * &1` THEN CONJ_TAC THENL
       [TRANS_TAC REAL_LE_TRANS `norm(Cx(&2) * l) + norm(z:complex)` THEN
        CONJ_TAC THENL [CONV_TAC NORM_ARITH; ALL_TAC] THEN
        REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
        ASM_REAL_ARITH_TAC;
        ASM_SMT_TAC[REAL_LE_LMUL]];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      UNDISCH_TAC `&1 <= M` THEN CONV_TAC REAL_FIELD];
    ASM_SMT_TAC[COMPLEX_NORM_INV; COMPLEX_NORM_POW; REAL_INV_POW_LE_LEMMA]]);;

let LATTICE_TERMS_BOUND = prove
 (`!w1 w2 s.
      lattice_basis w1 w2 /\ compact s /\
      (!l. l IN period_lattice w1 w2 /\ ~(l = Cx(&0)) ==> ~(l IN s))
      ==> ?B. &0 <= B /\
              !z m n.
                z IN s /\ ~(m = &0 /\ n = &0)
                ==> norm(inv(z - lattice_point w1 w2 (m,n)) +
                         inv(lattice_point w1 w2 (m,n)) +
                         z / lattice_point w1 w2 (m,n) pow 2)
                    <= B * inv(max (abs(real_of_int m))
                                   (abs(real_of_int n)) pow 3) /\
                    norm(inv((z - lattice_point w1 w2 (m,n)) pow 2) -
                         inv(lattice_point w1 w2 (m,n) pow 2))
                    <= B * inv(max (abs(real_of_int m))
                                   (abs(real_of_int n)) pow 3) /\
                    norm(inv((z - lattice_point w1 w2 (m,n)) pow 3))
                    <= B * inv(max (abs(real_of_int m))
                                   (abs(real_of_int n)) pow 3)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP LATTICE_COMPACT_BOUNDS) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `(R:real) pow 2 * inv(c * d pow 2) +
    R * (&2 * W + R) * inv(c pow 2 * d pow 2) + inv(c pow 3)` THEN
  SUBGOAL_THEN
   `&0 <= R pow 2 * inv(c * d pow 2) /\
    &0 <= R * (&2 * W + R) * inv(c pow 2 * d pow 2) /\
    &0 <= inv(c pow 3)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_LE_INV_EQ];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`z:complex`; `m:int`; `n:int`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`c:real`; `d:real`; `R:real`; `W:real`; `z:complex`;
    `lattice_point w1 w2 (m,n)`;
    `max (abs(real_of_int m)) (abs(real_of_int n))`]
   WEIERSTRASS_TERMS_BOUND_LEMMA) THEN
  ASM_SMT_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Sums over the nonzero lattice points: summability and termwise            *)
(* differentiation from bounds on compact sets.                              *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_FAMILY_SUM_PUNCTURED = prove
 (`!(f:int#int->complex->complex) f' s.
      open s /\
      (!p z. ~(p = (&0,&0)) /\ z IN s
             ==> (f p has_complex_derivative f' p z) (at z)) /\
      (!z. z IN s
           ==> family_summable ((:int#int) DELETE (&0,&0)) (\p. f' p z)) /\
      (!z. z IN s
           ==> ?d h. &0 < d /\ cball(z,d) SUBSET s /\
                     family_summable ((:int#int) DELETE (&0,&0))
                                     (\p. lift(h p)) /\
                     !p w. ~(p = (&0,&0)) /\ w IN cball(z,d)
                           ==> norm(f p w) <= h p)
      ==> !z. z IN s
              ==> ((\w. family_sum ((:int#int) DELETE (&0,&0)) (\p. f p w))
                   has_complex_derivative
                   family_sum ((:int#int) DELETE (&0,&0)) (\p. f' p z))
                  (at z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_FAMILY_SUM THEN
  EXISTS_TAC `\n. int_box n DELETE (&0:int,&0:int)` THEN
  ASM_REWRITE_TAC[FINITE_DELETE; INT_BOX_FINITE; IN_DELETE; IN_UNIV] THEN
  ASM_SMT_TAC[INT_BOX_EXHAUSTS]);;

let LATTICE_TERMS_BOUND_PAIR = prove
 (`!w1 w2 s.
      lattice_basis w1 w2 /\ compact s /\
      (!l. l IN period_lattice w1 w2 /\ ~(l = Cx(&0)) ==> ~(l IN s))
      ==> ?B. &0 <= B /\
              !z p.
                z IN s /\ ~(p = (&0,&0))
                ==> norm(inv(z - lattice_point w1 w2 p) +
                         inv(lattice_point w1 w2 p) +
                         z / lattice_point w1 w2 p pow 2)
                    <= B * inv(max (abs(real_of_int(FST p)))
                                   (abs(real_of_int(SND p))) pow 3) /\
                    norm(inv((z - lattice_point w1 w2 p) pow 2) -
                         inv(lattice_point w1 w2 p pow 2))
                    <= B * inv(max (abs(real_of_int(FST p)))
                                   (abs(real_of_int(SND p))) pow 3) /\
                    norm(inv((z - lattice_point w1 w2 p) pow 3))
                    <= B * inv(max (abs(real_of_int(FST p)))
                                   (abs(real_of_int(SND p))) pow 3)`,
  ASM_SMT_TAC[LATTICE_TERMS_BOUND]);;

let LATTICE_FAMILY_DERIVATIVE = prove
 (`!w1 w2 (f:int#int->complex->complex) f'.
      lattice_basis w1 w2 /\
      (!p z. ~(p = (&0,&0)) /\
             ~(z IN period_lattice w1 w2 DELETE Cx(&0))
             ==> (f p has_complex_derivative f' p z) (at z)) /\
      (!s. compact s /\
           (!l. l IN period_lattice w1 w2 /\ ~(l = Cx(&0)) ==> ~(l IN s))
           ==> ?B. !z p. z IN s /\ ~(p = (&0,&0))
                         ==> norm(f p z)
                             <= B * inv(max (abs(real_of_int(FST p)))
                                            (abs(real_of_int(SND p))) pow 3) /\
                             norm(f' p z)
                             <= B * inv(max (abs(real_of_int(FST p)))
                                            (abs(real_of_int(SND p))) pow 3))
      ==> !z. ~(z IN period_lattice w1 w2 DELETE Cx(&0))
              ==> family_summable ((:int#int) DELETE (&0,&0)) (\p. f p z) /\
                  family_summable ((:int#int) DELETE (&0,&0)) (\p. f' p z) /\
                  ((\w. family_sum ((:int#int) DELETE (&0,&0)) (\p. f p w))
                   has_complex_derivative
                   family_sum ((:int#int) DELETE (&0,&0)) (\p. f' p z))
                  (at z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "der") (LABEL_TAC "bound"))) THEN
  SUBGOAL_THEN
   `!z. ~(z IN period_lattice w1 w2 DELETE Cx(&0))
        ==> family_summable ((:int#int) DELETE (&0,&0))
              (\p. (f:int#int->complex->complex) p z) /\
            family_summable ((:int#int) DELETE (&0,&0))
              (\p. (f':int#int->complex->complex) p z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "bound" (MP_TAC o SPEC `{z:complex}`) THEN
    REWRITE_TAC[COMPACT_SING; IN_SING] THEN ASM_SMT_TAC[FAMILY_SUMMABLE_SUBSET;
      FAMILY_SUMMABLE_INT_PAIRS];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`f:int#int->complex->complex`; `f':int#int->complex->complex`;
    `(:complex) DIFF (period_lattice w1 w2 DELETE Cx(&0))`]
   HAS_COMPLEX_DERIVATIVE_FAMILY_SUM_PUNCTURED) THEN
  ASM_SIMP_TAC[OPEN_DIFF_PERIOD_LATTICE; IN_DIFF; IN_UNIV] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `(:complex) DIFF (period_lattice w1 w2 DELETE Cx(&0))`
      OPEN_CONTAINS_CBALL) THEN
    ASM_SIMP_TAC[OPEN_DIFF_PERIOD_LATTICE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:complex`) THEN
    ASM_REWRITE_TAC[IN_DIFF; IN_UNIV] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
    REMOVE_THEN "bound" (MP_TAC o SPEC `cball(x:complex,d)`) THEN
    REWRITE_TAC[COMPACT_CBALL] THEN ANTS_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
    EXISTS_TAC
     `\p:int#int. B * inv(max (abs(real_of_int(FST p)))
                          (abs(real_of_int(SND p))) pow 3)` THEN
    ASM_SMT_TAC[FAMILY_SUMMABLE_SUBSET; INT_PAIRS_INV_POW_SUMMABLE];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let FAMILY_SUM_NEG_ALT = prove
 (`!s (f:A->real^N).
        family_summable s (\x. --(f x))
        ==> family_sum s (\x. --(f x)) = --(family_sum s f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FAMILY_SUMMABLE_NEG) THEN
  ASM_SIMP_TAC[VECTOR_NEG_NEG; ETA_AX; FAMILY_SUM_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The Weierstrass functions wp and zeta of a lattice, and the Eisenstein    *)
(* sums.                                                                     *)
(* ------------------------------------------------------------------------- *)

let lattice_zeta = new_definition
 `lattice_zeta w1 w2 z =
        inv z +
        family_sum ((:int#int) DELETE (&0,&0))
          (\p. inv(z - lattice_point w1 w2 p) + inv(lattice_point w1 w2 p) +
               z / lattice_point w1 w2 p pow 2)`;;

let lattice_wp = new_definition
 `lattice_wp w1 w2 z =
        inv(z pow 2) +
        family_sum ((:int#int) DELETE (&0,&0))
          (\p. inv((z - lattice_point w1 w2 p) pow 2) -
               inv(lattice_point w1 w2 p pow 2))`;;

let lattice_wp_deriv = new_definition
 `lattice_wp_deriv w1 w2 z =
        --Cx(&2) *
        family_sum (:int#int) (\p. inv((z - lattice_point w1 w2 p) pow 3))`;;

let lattice_eisenstein = new_definition
 `lattice_eisenstein w1 w2 k =
        family_sum (:int#int) (\p. inv(lattice_point w1 w2 p pow k))`;;

let lattice_g2 = new_definition
 `lattice_g2 w1 w2 = Cx(&60) * lattice_eisenstein w1 w2 4`;;

let lattice_g3 = new_definition
 `lattice_g3 w1 w2 = Cx(&140) * lattice_eisenstein w1 w2 6`;;

let LATTICE_ZETA_FAMILY = prove
 (`!w1 w2.
      lattice_basis w1 w2
      ==> !z. ~(z IN period_lattice w1 w2 DELETE Cx(&0))
              ==> family_summable ((:int#int) DELETE (&0,&0))
                    (\p. inv(z - lattice_point w1 w2 p) +
                         inv(lattice_point w1 w2 p) +
                         z / lattice_point w1 w2 p pow 2) /\
                  ((\z. lattice_zeta w1 w2 z - inv z) has_complex_derivative
                   --(lattice_wp w1 w2 z - inv(z pow 2))) (at z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`w1:complex`; `w2:complex`;
    `\p z. inv(z - lattice_point w1 w2 p) + inv(lattice_point w1 w2 p) +
           z / lattice_point w1 w2 p pow 2`;
    `\p z. --(inv((z - lattice_point w1 w2 p) pow 2) -
              inv(lattice_point w1 w2 p pow 2))`]
   LATTICE_FAMILY_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; IN_DELETE] THEN
      MAP_EVERY X_GEN_TAC [`m:int`; `n:int`; `z:complex`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `~(lattice_point w1 w2 (m,n) = Cx(&0)) /\
        ~(z - lattice_point w1 w2 (m,n) = Cx(&0))`
      MP_TAC THENL
       [ASM_SMT_TAC[LATTICE_POINT_EQ_0; COMPLEX_SUB_0;
         LATTICE_POINT_IN_PERIOD_LATTICE];
        ALL_TAC] THEN
      SPEC_TAC(`lattice_point w1 w2 (m,n)`,`l:complex`) THEN
      GEN_TAC THEN STRIP_TAC THEN COMPLEX_DIFF_TAC THEN
      MAP_EVERY UNDISCH_TAC [`~(l = Cx(&0))`; `~(z - l = Cx(&0))`] THEN
      CONV_TAC COMPLEX_FIELD;
      X_GEN_TAC `s:complex->bool` THEN
      DISCH_THEN(MP_TAC o MATCH_MP LATTICE_TERMS_BOUND_PAIR o
        CONJ (ASSUME `lattice_basis w1 w2`)) THEN
      ASM_SMT_TAC[NORM_NEG]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[lattice_zeta; lattice_wp;
    COMPLEX_RING `(a + b) - a:complex = b`; FAMILY_SUM_NEG_ALT]);;

let LATTICE_WP_FAMILY = prove
 (`!w1 w2.
      lattice_basis w1 w2
      ==> !z. ~(z IN period_lattice w1 w2 DELETE Cx(&0))
              ==> family_summable ((:int#int) DELETE (&0,&0))
                    (\p. inv((z - lattice_point w1 w2 p) pow 2) -
                         inv(lattice_point w1 w2 p pow 2)) /\
                  family_summable (:int#int)
                    (\p. inv((z - lattice_point w1 w2 p) pow 3)) /\
                  ((\z. lattice_wp w1 w2 z - inv(z pow 2))
                   has_complex_derivative
                   (lattice_wp_deriv w1 w2 z + Cx(&2) * inv(z pow 3)))
                  (at z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`w1:complex`; `w2:complex`;
    `\p z. inv((z - lattice_point w1 w2 p) pow 2) -
           inv(lattice_point w1 w2 p pow 2)`;
    `\p z. --Cx(&2) * inv((z - lattice_point w1 w2 p) pow 3)`]
   LATTICE_FAMILY_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; IN_DELETE] THEN
      MAP_EVERY X_GEN_TAC [`m:int`; `n:int`; `z:complex`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(z - lattice_point w1 w2 (m,n) = Cx(&0))` MP_TAC THENL
       [ASM_SMT_TAC[COMPLEX_SUB_0; LATTICE_POINT_IN_PERIOD_LATTICE;
         LATTICE_POINT_EQ_0];
        ALL_TAC] THEN
      SPEC_TAC(`lattice_point w1 w2 (m,n)`,`l:complex`) THEN
      GEN_TAC THEN DISCH_TAC THEN COMPLEX_DIFF_TAC THEN
      UNDISCH_TAC `~(z - l = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      X_GEN_TAC `s:complex->bool` THEN
      DISCH_THEN(MP_TAC o MATCH_MP LATTICE_TERMS_BOUND_PAIR o
        CONJ (ASSUME `lattice_basis w1 w2`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `&2 * B` THEN
      ASM_SMT_TAC[COMPLEX_NORM_MUL; NORM_NEG; COMPLEX_NORM_CX; REAL_LE_MUL;
        REAL_LE_INV_EQ; REAL_POW_LE]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "s2") MP_TAC)) THEN
  ASM_REWRITE_TAC[lattice_wp; lattice_wp_deriv;
                  COMPLEX_RING `(a + b) - a:complex = b`] THEN
  SUBGOAL_THEN
   `family_summable ((:int#int) DELETE (&0,&0))
      (\p. inv((z - lattice_point w1 w2 p) pow 3))`
  ASSUME_TAC THENL
   [USE_THEN "s2" (MP_TAC o SPEC `--Cx(&1) / Cx(&2)` o
      MATCH_MP FAMILY_SUMMABLE_COMPLEX_LMUL) THEN
    REWRITE_TAC[COMPLEX_RING `--Cx(&1) / Cx(&2) * --Cx(&2) * x = x`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `family_summable (:int#int)
      (\p. inv((z - lattice_point w1 w2 p) pow 3))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FAMILY_SUMMABLE_DELETE]; ALL_TAC] THEN
  ASM_SIMP_TAC[FAMILY_SUM_COMPLEX_LMUL; FAMILY_SUM_DELETE; IN_UNIV;
    LATTICE_POINT_0; COMPLEX_SUB_RZERO;
    COMPLEX_RING `--Cx(&2) * (a - b):complex = --Cx(&2) * a + Cx(&2) * b`]);;

let LATTICE_ZETA_DERIVATIVE = prove
 (`!w1 w2 z.
        lattice_basis w1 w2 /\ ~(z IN period_lattice w1 w2)
        ==> (lattice_zeta w1 w2 has_complex_derivative
             --(lattice_wp w1 w2 z)) (at z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `lattice_zeta w1 w2 = \z. inv z + (lattice_zeta w1 w2 z - inv z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  SUBGOAL_THEN
   `--(lattice_wp w1 w2 z) =
    --inv(z pow 2) + --(lattice_wp w1 w2 z - inv(z pow 2))`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN
  ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_INV_BASIC; LATTICE_ZETA_FAMILY;
    PERIOD_LATTICE_0]);;

let LATTICE_WP_DERIVATIVE = prove
 (`!w1 w2 z.
        lattice_basis w1 w2 /\ ~(z IN period_lattice w1 w2)
        ==> (lattice_wp w1 w2 has_complex_derivative
             lattice_wp_deriv w1 w2 z) (at z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[PERIOD_LATTICE_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `lattice_wp w1 w2 =
    \z. inv(z pow 2) + (lattice_wp w1 w2 z - inv(z pow 2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  SUBGOAL_THEN
   `lattice_wp_deriv w1 w2 z =
    --Cx(&2) * inv(z pow 3) +
    (lattice_wp_deriv w1 w2 z + Cx(&2) * inv(z pow 3))`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [COMPLEX_DIFF_TAC THEN UNDISCH_TAC `~(z = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ASM_SIMP_TAC[LATTICE_WP_FAMILY; IN_DELETE]]);;

let HOLOMORPHIC_ON_LATTICE_ZETA = prove
 (`!w1 w2. lattice_basis w1 w2
           ==> lattice_zeta w1 w2 holomorphic_on
               ((:complex) DIFF period_lattice w1 w2)`,
  ASM_SMT_TAC[HOLOMORPHIC_ON_OPEN; OPEN_DIFF_PERIOD_LATTICE;
    LATTICE_ZETA_DERIVATIVE]);;

let HOLOMORPHIC_ON_LATTICE_WP = prove
 (`!w1 w2. lattice_basis w1 w2
           ==> lattice_wp w1 w2 holomorphic_on
               ((:complex) DIFF period_lattice w1 w2)`,
  ASM_SMT_TAC[HOLOMORPHIC_ON_OPEN; OPEN_DIFF_PERIOD_LATTICE;
    LATTICE_WP_DERIVATIVE]);;

let LATTICE_ZETA_PRINCIPAL_PART = prove
 (`!w1 w2. lattice_basis w1 w2
           ==> (\z. lattice_zeta w1 w2 z - inv z) holomorphic_on
               ((:complex) DIFF (period_lattice w1 w2 DELETE Cx(&0)))`,
  ASM_SMT_TAC[HOLOMORPHIC_ON_OPEN; OPEN_DIFF_PERIOD_LATTICE;
    LATTICE_ZETA_FAMILY]);;

let LATTICE_WP_PRINCIPAL_PART = prove
 (`!w1 w2. lattice_basis w1 w2
           ==> (\z. lattice_wp w1 w2 z - inv(z pow 2)) holomorphic_on
               ((:complex) DIFF (period_lattice w1 w2 DELETE Cx(&0)))`,
  ASM_SMT_TAC[HOLOMORPHIC_ON_OPEN; OPEN_DIFF_PERIOD_LATTICE;
    LATTICE_WP_FAMILY]);;

let LATTICE_ZETA_0 = prove
 (`!w1 w2. lattice_zeta w1 w2 (Cx(&0)) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[lattice_zeta; COMPLEX_INV_0; COMPLEX_ADD_LID; complex_div;
    COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; COMPLEX_SUB_LZERO; COMPLEX_INV_NEG;
    COMPLEX_ADD_LINV] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; FAMILY_SUM_0]);;

let LATTICE_WP_0 = prove
 (`!w1 w2. lattice_wp w1 w2 (Cx(&0)) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[lattice_wp; COMPLEX_POW_ZERO; ARITH_EQ; COMPLEX_INV_0;
    COMPLEX_ADD_LID; COMPLEX_SUB_LZERO; COMPLEX_POW_NEG; ARITH_EVEN;
    COMPLEX_SUB_REFL] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; FAMILY_SUM_0]);;

(* ------------------------------------------------------------------------- *)
(* Reindexing sums over pairs of integers by negation and by translation.    *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUM_INT_PAIRS_NEG = prove
 (`!f:int#int->real^N.
        family_sum ((:int#int) DELETE (&0,&0)) (\p. f(--FST p,--SND p)) =
        family_sum ((:int#int) DELETE (&0,&0)) f /\
        family_sum (:int#int) (\p. f(--FST p,--SND p)) =
        family_sum (:int#int) f`,
  GEN_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\p:int#int. (--FST p,--SND p)`; `(:int#int) DELETE (&0,&0)`;
      `f:int#int->real^N`] FAMILY_SUM_BIJECTION);
    MP_TAC(ISPECL
     [`\p:int#int. (--FST p,--SND p)`; `(:int#int)`;
      `f:int#int->real^N`] FAMILY_SUM_BIJECTION)] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; EXISTS_UNIQUE_THM; EXISTS_PAIR_THM; IN_DELETE;
              IN_UNIV; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN
  TRY(MAP_EVERY EXISTS_TAC [`--p1:int`; `--p2:int`]) THEN
  ASM_INT_ARITH_TAC);;

let FAMILY_SUM_INT_PAIRS_SHIFT = prove
 (`!(f:int#int->real^N) a b.
        family_sum (:int#int) (\p. f(FST p + a,SND p + b)) =
        family_sum (:int#int) f`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] FAMILY_SUM_BIJECTION) THEN
  REWRITE_TAC[FORALL_PAIR_THM; EXISTS_UNIQUE_THM; EXISTS_PAIR_THM;
              IN_UNIV; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN
  TRY(MAP_EVERY EXISTS_TAC [`p1 - a:int`; `p2 - b:int`]) THEN
  ASM_INT_ARITH_TAC);;

let HAS_COMPLEX_DERIVATIVE_SHIFT = prove
 (`!f f' z a.
        (f has_complex_derivative f') (at (z + a))
        ==> ((\z. f(z + a)) has_complex_derivative f') (at z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z:complex. z + a`; `f:complex->complex`; `Cx(&1)`; `f':complex`;
    `z:complex`] COMPLEX_DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[o_DEF; COMPLEX_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Parity.                                                                   *)
(* ------------------------------------------------------------------------- *)

let LATTICE_WP_NEG = prove
 (`!w1 w2 z. lattice_wp w1 w2 (--z) = lattice_wp w1 w2 z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lattice_wp; COMPLEX_POW_NEG; ARITH_EVEN] THEN
  AP_TERM_TAC THEN
  GEN_REWRITE_TAC RAND_CONV
   [GSYM(CONJUNCT1(SPEC_ALL FAMILY_SUM_INT_PAIRS_NEG))] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; LATTICE_POINT_NEG] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_RING `(z - --l:complex) pow 2 = (--z - l) pow 2`;
              COMPLEX_POW_NEG; ARITH_EVEN]);;

let LATTICE_ZETA_NEG = prove
 (`!w1 w2 z.
        lattice_basis w1 w2 /\ ~(z IN period_lattice w1 w2 DELETE Cx(&0))
        ==> lattice_zeta w1 w2 (--z) = --(lattice_zeta w1 w2 z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[lattice_zeta; COMPLEX_INV_NEG; COMPLEX_NEG_ADD] THEN
  AP_TERM_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:complex` o MATCH_MP LATTICE_ZETA_FAMILY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_NEG) THEN
  GEN_REWRITE_TAC RAND_CONV
   [GSYM(CONJUNCT1(SPEC_ALL FAMILY_SUM_INT_PAIRS_NEG))] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; LATTICE_POINT_NEG] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_RING `--z - l:complex = --(z + l) /\ z - --l = z + l`;
              COMPLEX_INV_NEG; COMPLEX_POW_NEG; ARITH_EVEN; complex_div] THEN
  CONV_TAC COMPLEX_RING);;

let LATTICE_WP_DERIV_NEG = prove
 (`!w1 w2 z.
        lattice_basis w1 w2 /\ ~(z IN period_lattice w1 w2 DELETE Cx(&0))
        ==> lattice_wp_deriv w1 w2 (--z) = --(lattice_wp_deriv w1 w2 z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[lattice_wp_deriv; COMPLEX_RING
   `--Cx(&2) * a = --(--Cx(&2) * b) <=> a = --b`] THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:complex` o MATCH_MP LATTICE_WP_FAMILY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_NEG) THEN
  GEN_REWRITE_TAC RAND_CONV
   [GSYM(CONJUNCT2(SPEC_ALL FAMILY_SUM_INT_PAIRS_NEG))] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; LATTICE_POINT_NEG] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_RING `(--z - l:complex) pow 3 = --((z - --l) pow 3)`;
              COMPLEX_INV_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Periodicity of wp and its derivative, and the quasi-periods of zeta.      *)
(* ------------------------------------------------------------------------- *)

let LATTICE_WP_DERIV_PERIODIC = prove
 (`!w1 w2 z l.
        l IN period_lattice w1 w2
        ==> lattice_wp_deriv w1 w2 (z + l) = lattice_wp_deriv w1 w2 z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_PERIOD_LATTICE; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[lattice_wp_deriv] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`\p. inv((z - lattice_point w1 w2 p) pow 3)`; `--a:int`; `--b:int`]
   FAMILY_SUM_INT_PAIRS_SHIFT) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; GSYM INT_SUB;
              LATTICE_POINT_SUB] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;

let LATTICE_WP_PERIODIC_LEMMA = prove
 (`!w1 w2 l.
        lattice_basis w1 w2 /\ l IN period_lattice w1 w2 /\
        ~(l / Cx(&2) IN period_lattice w1 w2)
        ==> !z. ~(z IN period_lattice w1 w2)
                ==> lattice_wp w1 w2 (z + l) = lattice_wp w1 w2 z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. lattice_wp w1 w2 (z + l) - lattice_wp w1 w2 z`;
    `(:complex) DIFF period_lattice w1 w2`]
   HAS_COMPLEX_DERIVATIVE_ZERO_CONNECTED_CONSTANT) THEN
  ASM_SIMP_TAC[OPEN_DIFF_PERIOD_LATTICE; CONNECTED_DIFF_PERIOD_LATTICE;
               IN_DIFF; IN_UNIV] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `Cx(&0) = lattice_wp_deriv w1 w2 (z + l) - lattice_wp_deriv w1 w2 z`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[LATTICE_WP_DERIV_PERIODIC; COMPLEX_SUB_REFL];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
    ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_SHIFT; LATTICE_WP_DERIVATIVE;
      PERIOD_LATTICE_ADD_EQ; ETA_AX];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
  FIRST_ASSUM(MP_TAC o SPEC `--(l / Cx(&2))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[PERIOD_LATTICE_NEG]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING `--(l / Cx(&2)) + l = l / Cx(&2)`;
              LATTICE_WP_NEG; COMPLEX_SUB_REFL] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let LATTICE_WP_PERIODIC = prove
 (`!w1 w2 z l.
        lattice_basis w1 w2 /\ l IN period_lattice w1 w2 /\
        ~(z IN period_lattice w1 w2)
        ==> lattice_wp w1 w2 (z + l) = lattice_wp w1 w2 z`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `l / Cx(&2) IN period_lattice w1 w2` THENL
   [ALL_TAC; ASM_MESON_TAC[LATTICE_WP_PERIODIC_LEMMA]] THEN
  SUBGOAL_THEN `~((l - w1) / Cx(&2) IN period_lattice w1 w2)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`w1:complex`; `w2:complex`; `l / Cx(&2)`;
                  `(l - w1) / Cx(&2)`] PERIOD_LATTICE_SUB) THEN
    ASM_SIMP_TAC[COMPLEX_RING `l / Cx(&2) - (l - w1) / Cx(&2) = w1 / Cx(&2)`;
      LATTICE_HALF_PERIODS];
    ALL_TAC] THEN
  SUBGOAL_THEN `z + l:complex = (z + w1) + (l - w1)` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SMT_TAC[LATTICE_WP_PERIODIC_LEMMA; PERIOD_LATTICE_BASIS;
    PERIOD_LATTICE_SUB; LATTICE_HALF_PERIODS; PERIOD_LATTICE_ADD_EQ]);;

let lattice_eta = new_definition
 `lattice_eta w1 w2 l =
        lattice_zeta w1 w2 ((w1 + w2) / Cx(&2) + l) -
        lattice_zeta w1 w2 ((w1 + w2) / Cx(&2))`;;

let LATTICE_ZETA_PERIODIC = prove
 (`!w1 w2 z l.
        lattice_basis w1 w2 /\ l IN period_lattice w1 w2 /\
        ~(z IN period_lattice w1 w2)
        ==> lattice_zeta w1 w2 (z + l) =
            lattice_zeta w1 w2 z + lattice_eta w1 w2 l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. lattice_zeta w1 w2 (z + l) - lattice_zeta w1 w2 z`;
    `(:complex) DIFF period_lattice w1 w2`]
   HAS_COMPLEX_DERIVATIVE_ZERO_CONNECTED_CONSTANT) THEN
  ASM_SIMP_TAC[OPEN_DIFF_PERIOD_LATTICE; CONNECTED_DIFF_PERIOD_LATTICE;
               IN_DIFF; IN_UNIV] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `Cx(&0) = --(lattice_wp w1 w2 (x + l)) - --(lattice_wp w1 w2 x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[LATTICE_WP_PERIODIC] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
    ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_SHIFT; LATTICE_ZETA_DERIVATIVE;
      PERIOD_LATTICE_ADD_EQ; ETA_AX];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:complex`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(w1 + w2) / Cx(&2)`) THEN
  ASM_SIMP_TAC[LATTICE_HALF_PERIODS] THEN REWRITE_TAC[lattice_eta] THEN
  CONV_TAC COMPLEX_RING);;

let LATTICE_ETA_0 = prove
 (`!w1 w2. lattice_eta w1 w2 (Cx(&0)) = Cx(&0)`,
  REWRITE_TAC[lattice_eta; COMPLEX_ADD_RID; COMPLEX_SUB_REFL]);;

let LATTICE_ETA_ADD = prove
 (`!w1 w2 l l'.
        lattice_basis w1 w2 /\ l IN period_lattice w1 w2 /\
        l' IN period_lattice w1 w2
        ==> lattice_eta w1 w2 (l + l') =
            lattice_eta w1 w2 l + lattice_eta w1 w2 l'`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [lattice_eta] THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `(w1 + w2) / Cx(&2) + l`;
                `l':complex`] LATTICE_ZETA_PERIODIC) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `(w1 + w2) / Cx(&2)`;
                `l:complex`] LATTICE_ZETA_PERIODIC) THEN
  ASM_SIMP_TAC[LATTICE_HALF_PERIODS; PERIOD_LATTICE_ADD_EQ] THEN
  REWRITE_TAC[COMPLEX_ADD_ASSOC] THEN CONV_TAC COMPLEX_RING);;

let LATTICE_ETA_NEG = prove
 (`!w1 w2 l.
        lattice_basis w1 w2 /\ l IN period_lattice w1 w2
        ==> lattice_eta w1 w2 (--l) = --(lattice_eta w1 w2 l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `l:complex`; `--l:complex`]
    LATTICE_ETA_ADD) THEN
  ASM_REWRITE_TAC[PERIOD_LATTICE_NEG; COMPLEX_ADD_RINV; LATTICE_ETA_0] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The sums of inverse powers of z - l over the nonzero lattice points l,    *)
(* which give the higher derivatives of wp(z) - 1 / z^2 near the origin.     *)
(* ------------------------------------------------------------------------- *)

let lattice_power_sum = new_definition
 `lattice_power_sum w1 w2 k z =
        family_sum ((:int#int) DELETE (&0,&0))
                   (\p. inv((z - lattice_point w1 w2 p) pow k))`;;

let LATTICE_INV_POW_TERMS_BOUND = prove
 (`!w1 w2 s k.
      lattice_basis w1 w2 /\ compact s /\
      (!l. l IN period_lattice w1 w2 /\ ~(l = Cx(&0)) ==> ~(l IN s)) /\
      3 <= k
      ==> ?B. &0 <= B /\
              !z p. z IN s /\ ~(p = (&0,&0))
                    ==> norm(inv((z - lattice_point w1 w2 p) pow k))
                        <= B * inv(max (abs(real_of_int(FST p)))
                                       (abs(real_of_int(SND p))) pow 3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_SHIFT_LOWER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `inv((c:real) pow k)` THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LT_IMP_LE; FORALL_PAIR_THM;
    PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`z:complex`; `m:int`; `n:int`] THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_INV; COMPLEX_NORM_POW] THEN
  TRANS_TAC REAL_LE_TRANS `inv((c:real) pow k) * inv(max (abs(real_of_int m))
    (abs(real_of_int n)) pow k)` THEN
  ASM_SMT_TAC[REAL_INV_POW_LE_LEMMA; REAL_LE_LMUL; REAL_LE_INV_EQ;
    REAL_LE_INV2; REAL_POW_LT; REAL_POW_MONO; INT_PAIR_MAX_GE_1]);;

let LATTICE_POWER_SUM_SUMMABLE = prove
 (`!w1 w2 k z.
      lattice_basis w1 w2 /\ 3 <= k /\
      ~(z IN period_lattice w1 w2 DELETE Cx(&0))
      ==> family_summable ((:int#int) DELETE (&0,&0))
            (\p. inv((z - lattice_point w1 w2 p) pow k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `{z:complex}`; `k:num`]
    LATTICE_INV_POW_TERMS_BOUND) THEN
  ASM_REWRITE_TAC[COMPACT_SING; IN_SING] THEN
  ASM_SMT_TAC[FAMILY_SUMMABLE_SUBSET; FAMILY_SUMMABLE_INT_PAIRS]);;

let HAS_COMPLEX_DERIVATIVE_INV_POW_SUB = prove
 (`!l k z. ~(z = l)
           ==> ((\z. inv((z - l) pow k)) has_complex_derivative
                --Cx(&k) * inv((z - l) pow (k + 1))) (at z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(z - l = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_SUB_0]; ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `j:num` SUBST1_TAC)
   (SPEC `k:num` num_CASES)
  THENL
   [REWRITE_TAC[complex_pow; COMPLEX_NEG_0; COMPLEX_MUL_LZERO;
                HAS_COMPLEX_DERIVATIVE_CONST];
    ALL_TAC] THEN
  COMPLEX_DIFF_TAC THEN
  REWRITE_TAC[SUC_SUB1; GSYM ADD1; complex_pow] THEN
  SUBGOAL_THEN `~((z - l) pow j = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
  UNDISCH_TAC `~(z - l = Cx(&0))` THEN
  SPEC_TAC(`(z - l) pow j`,`t:complex`) THEN
  SPEC_TAC(`z - l:complex`,`w:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

let HAS_COMPLEX_DERIVATIVE_LATTICE_POWER_SUM = prove
 (`!w1 w2 k z.
      lattice_basis w1 w2 /\ 3 <= k /\
      ~(z IN period_lattice w1 w2 DELETE Cx(&0))
      ==> (lattice_power_sum w1 w2 k has_complex_derivative
           --Cx(&k) * lattice_power_sum w1 w2 (k + 1) z) (at z)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV) [GSYM ETA_AX] THEN
  REWRITE_TAC[lattice_power_sum] THEN
  MP_TAC(ISPECL
   [`w1:complex`; `w2:complex`;
    `\p z. inv((z - lattice_point w1 w2 p) pow k)`;
    `\p z. --Cx(&k) * inv((z - lattice_point w1 w2 p) pow (k + 1))`]
   LATTICE_FAMILY_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_INV_POW_SUB;
       LATTICE_POINT_IN_PERIOD_LATTICE; LATTICE_POINT_EQ_0_PAIR];
      X_GEN_TAC `s:complex->bool` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`w1:complex`; `w2:complex`; `s:complex->bool`; `k + 1`]
        LATTICE_INV_POW_TERMS_BOUND) THEN
      MP_TAC(SPEC_ALL LATTICE_INV_POW_TERMS_BOUND) THEN
      ASM_SIMP_TAC[ARITH_RULE `3 <= k ==> 3 <= k + 1`] THEN
      DISCH_THEN(X_CHOOSE_THEN `B1:real` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `B2:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `B1 + &k * B2` THEN
      MAP_EVERY X_GEN_TAC [`x:complex`; `p:int#int`] THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; NORM_NEG; COMPLEX_NORM_CX;
                  REAL_ABS_NUM] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL [`x:complex`; `p:int#int`])) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `&0 <= inv(max (abs(real_of_int(FST(p:int#int))))
                      (abs(real_of_int(SND p))) pow 3)`
      MP_TAC THENL
       [ASM_SMT_TAC[REAL_LE_INV_EQ; REAL_POW_LE];
        ALL_TAC] THEN
      SPEC_TAC(`inv(max (abs(real_of_int(FST(p:int#int))))
                        (abs(real_of_int(SND p))) pow 3)`,`m:real`) THEN
      GEN_TAC THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN
       `&0 <= B1 * m /\ &0 <= &k * B2 * m /\
        &k * norm(inv((x - lattice_point w1 w2 p) pow (k + 1))) <=
        &k * B2 * m`
      MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_LE_LMUL]; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC FAMILY_SUM_COMPLEX_LMUL THEN
  MATCH_MP_TAC LATTICE_POWER_SUM_SUMMABLE THEN
  ASM_SIMP_TAC[ARITH_RULE `3 <= k ==> 3 <= k + 1`]);;

(* ------------------------------------------------------------------------- *)
(* The values at the origin are the Eisenstein sums of the lattice.          *)
(* ------------------------------------------------------------------------- *)

let LATTICE_EISENSTEIN_DELETE = prove
 (`!w1 w2 k.
        lattice_basis w1 w2 /\ 3 <= k
        ==> family_sum ((:int#int) DELETE (&0,&0))
                       (\p. inv(lattice_point w1 w2 p pow k)) =
            lattice_eisenstein w1 w2 k`,
  ASM_SMT_TAC[lattice_eisenstein; FAMILY_SUM_DELETE; LATTICE_INV_POW_SUMMABLE;
    LATTICE_POINT_0; COMPLEX_POW_ZERO; COMPLEX_INV_0;
    COMPLEX_SUB_RZERO]);;

let LATTICE_EISENSTEIN_ODD = prove
 (`!w1 w2 k.
        lattice_basis w1 w2 /\ 3 <= k /\ ODD k
        ==> lattice_eisenstein w1 w2 k = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING `x = --x ==> x = Cx(&0)`) THEN
  GEN_REWRITE_TAC LAND_CONV [lattice_eisenstein] THEN
  MP_TAC(CONJUNCT2(ISPEC `\p. inv(lattice_point w1 w2 p pow k)`
    FAMILY_SUM_INT_PAIRS_NEG)) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[lattice_eisenstein; GSYM FAMILY_SUM_NEG;
    LATTICE_INV_POW_SUMMABLE] THEN
  AP_TERM_TAC THEN
  ASM_REWRITE_TAC[LATTICE_POINT_NEG;
    COMPLEX_POW_NEG; GSYM NOT_ODD; COMPLEX_INV_NEG]);;

let LATTICE_POWER_SUM_0 = prove
 (`!w1 w2 k.
        lattice_basis w1 w2 /\ 3 <= k
        ==> lattice_power_sum w1 w2 k (Cx(&0)) =
            --Cx(&1) pow k * lattice_eisenstein w1 w2 k`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM LATTICE_EISENSTEIN_DELETE;
    lattice_power_sum; COMPLEX_SUB_LZERO] THEN
  MP_TAC(ISPECL
   [`(:int#int) DELETE (&0,&0)`; `\p. inv(lattice_point w1 w2 p pow k)`;
    `--Cx(&1) pow k`] FAMILY_SUM_COMPLEX_LMUL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FAMILY_SUMMABLE_SUBSET; LATTICE_INV_POW_SUMMABLE];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[COMPLEX_POW_NEG; COMPLEX_POW_ONE; COMPLEX_INV_NEG;
    COMPLEX_MUL_LID; COMPLEX_MUL_LNEG]);;

let LATTICE_WP_DERIV_POWER_SUM = prove
 (`!w1 w2 z.
        lattice_basis w1 w2 /\ ~(z IN period_lattice w1 w2 DELETE Cx(&0))
        ==> lattice_wp_deriv w1 w2 z =
            --Cx(&2) * (lattice_power_sum w1 w2 3 z + inv(z pow 3))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lattice_wp_deriv; lattice_power_sum] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`(:int#int)`; `\p. inv((z - lattice_point w1 w2 p) pow 3)`;
    `(&0:int,&0:int)`] FAMILY_SUM_DELETE) THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:complex` o MATCH_MP LATTICE_WP_FAMILY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_UNIV; LATTICE_POINT_0; COMPLEX_SUB_RZERO] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The successive derivatives of wp(z) - 1 / z^2 away from the nonzero       *)
(* lattice points, and its Taylor expansions at the origin.                  *)
(* ------------------------------------------------------------------------- *)

let lattice_wp_higher = new_definition
 `lattice_wp_higher w1 w2 i z =
        if i = 0 then lattice_wp w1 w2 z - inv(z pow 2)
        else (--Cx(&1) pow i * Cx(&(FACT(i + 1)))) *
             lattice_power_sum w1 w2 (i + 2) z`;;

let HAS_COMPLEX_DERIVATIVE_LATTICE_WP_HIGHER = prove
 (`!w1 w2 i z.
        lattice_basis w1 w2 /\ ~(z IN period_lattice w1 w2 DELETE Cx(&0))
        ==> (lattice_wp_higher w1 w2 i has_complex_derivative
             lattice_wp_higher w1 w2 (i + 1) z) (at z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REWRITE_RULE[GSYM FUN_EQ_THM; ETA_AX] lattice_wp_higher;
              ADD_EQ_0; ARITH_EQ] THEN
  ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[] THENL
   [CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[COMPLEX_POW_1] THEN
    FIRST_ASSUM(MP_TAC o SPEC `z:complex` o MATCH_MP LATTICE_WP_FAMILY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[LATTICE_WP_DERIV_POWER_SUM] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`lattice_power_sum w1 w2 (i + 2)`;
    `--Cx(&(i + 2)) * lattice_power_sum w1 w2 ((i + 2) + 1) z`;
    `--Cx(&1) pow i * Cx(&(FACT(i + 1)))`; `z:complex`]
   HAS_COMPLEX_DERIVATIVE_LMUL_AT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_LATTICE_POWER_SUM];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `(i + 2) + 1 = (i + 1) + 2`; FACT;
    GSYM REAL_OF_NUM_MUL; CX_MUL; GSYM ADD1; complex_pow] THEN
  REWRITE_TAC[ARITH_RULE `SUC(SUC i) = i + 2`] THEN
  CONV_TAC COMPLEX_RING);;

let LATTICE_WP_HIGHER_0 = prove
 (`!w1 w2 i.
        lattice_basis w1 w2
        ==> lattice_wp_higher w1 w2 i (Cx(&0)) =
            if i = 0 then Cx(&0)
            else Cx(&(FACT(i + 1))) * lattice_eisenstein w1 w2 (i + 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lattice_wp_higher] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[LATTICE_WP_0; COMPLEX_POW_ZERO; ARITH_EQ; COMPLEX_INV_0;
    COMPLEX_SUB_REFL; LATTICE_POWER_SUM_0;
    ARITH_RULE `3 <= i + 2 <=> ~(i = 0)`; COMPLEX_POW_NEG; COMPLEX_POW_ONE;
    EVEN_ADD; ARITH_EVEN] THEN
  COND_CASES_TAC THEN CONV_TAC COMPLEX_RING);;

let LATTICE_WP_HIGHER_BOUNDED = prove
 (`!w1 w2 i s.
        lattice_basis w1 w2 /\ compact s /\
        (!x. x IN s ==> ~(x IN period_lattice w1 w2 DELETE Cx(&0)))
        ==> ?B. !x. x IN s ==> norm(lattice_wp_higher w1 w2 i x) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`lattice_wp_higher w1 w2 i`; `s:complex->bool`]
    COMPACT_CONTINUOUS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT;
      HAS_COMPLEX_DERIVATIVE_LATTICE_WP_HIGHER];
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[]]);;

let LATTICE_WP_HIGHER_TAYLOR = prove
 (`!w1 w2.
      lattice_basis w1 w2
      ==> ?r. &0 < r /\
              (!z. norm z <= r
                   ==> ~(z IN period_lattice w1 w2 DELETE Cx(&0))) /\
              !k n. ?B. !z. norm z <= r
                            ==> norm(lattice_wp_higher w1 w2 k z -
                                     vsum(0..n)
                                      (\i. lattice_wp_higher w1 w2 (k + i)
                                             (Cx(&0)) *
                                           z pow i / Cx(&(FACT i))))
                                <= B * norm z pow (n + 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
    MATCH_MP PERIOD_LATTICE_DISCRETE) THEN
  EXISTS_TAC `r / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_TAC] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `k + (n + 1)`;
                `cball(Cx(&0),r / &2)`] LATTICE_WP_HIGHER_BOUNDED) THEN
  ASM_REWRITE_TAC[COMPACT_CBALL; IN_CBALL; dist; COMPLEX_SUB_LZERO;
                  NORM_NEG] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  EXISTS_TAC `B / &(FACT n)` THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\i. lattice_wp_higher w1 w2 (k + i)`; `n:num`;
    `cball(Cx(&0),r / &2)`; `B:real`] COMPLEX_TAYLOR) THEN
  REWRITE_TAC[CONVEX_CBALL; ADD_CLAUSES; IN_CBALL; dist; COMPLEX_SUB_LZERO;
              NORM_NEG] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_AT_WITHIN; ADD_ASSOC;
     HAS_COMPLEX_DERIVATIVE_LATTICE_WP_HIGHER];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`Cx(&0)`; `z:complex`]) THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_RZERO; COMPLEX_NORM_0] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Laurent expansions of wp and its derivative at the origin.            *)
(* ------------------------------------------------------------------------- *)

let LATTICE_WP_LAURENT = prove
 (`!w1 w2.
      lattice_basis w1 w2
      ==> ?r B. &0 < r /\
                (!z. norm z <= r
                     ==> ~(z IN period_lattice w1 w2 DELETE Cx(&0))) /\
                !z. norm z <= r
                    ==> norm(lattice_wp w1 w2 z -
                             (inv(z pow 2) +
                              Cx(&3) * lattice_eisenstein w1 w2 4 * z pow 2 +
                              Cx(&5) * lattice_eisenstein w1 w2 6 * z pow 4))
                        <= B * norm z pow 5 /\
                        norm(lattice_wp_deriv w1 w2 z -
                             (--Cx(&2) * inv(z pow 3) +
                              Cx(&6) * lattice_eisenstein w1 w2 4 * z +
                              Cx(&20) * lattice_eisenstein w1 w2 6 * z pow 3))
                        <= B * norm z pow 4`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
    MATCH_MP LATTICE_WP_HIGHER_TAYLOR) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `B1:real` o SPECL [`0`; `4`]) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `B2:real` o SPECL [`1`; `3`]) THEN
  MAP_EVERY EXISTS_TAC [`r:real`; `max B1 B2`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`)) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_VSUM_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[LATTICE_WP_HIGHER_0; ARITH_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[LATTICE_EISENSTEIN_ODD; ARITH] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LATTICE_WP_DERIV_POWER_SUM; lattice_wp_higher; ARITH_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_MP_TAC(TAUT `(a ==> c) /\ (b ==> d) ==> a ==> b ==> c /\ d`) THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `x = y /\ b1 <= b ==> x <= b1 ==> y <= b`) THEN
  (CONJ_TAC THENL
    [AP_TERM_TAC THEN CONV_TAC COMPLEX_FIELD;
     ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE; NORM_POS_LE]]));;

let LIM_AT_ZERO_BOUND_LEMMA = prove
 (`!f B r. &0 < r /\
           (!z. norm z <= r /\ ~(z = Cx(&0)) ==> norm(f z) <= B * norm z)
           ==> (f --> Cx(&0)) (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[LIM_AT; dist; COMPLEX_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `min r (e / (abs B + &1))` THEN
  ASM_SMT_TAC[REAL_LET_TRANS; COMPLEX_NORM_NZ; REAL_LT_RDIV_EQ]);;

let LATTICE_WP_LAURENT_LIMITS = prove
 (`!w1 w2.
      lattice_basis w1 w2
      ==> ((\z. (lattice_wp w1 w2 z -
                 (inv(z pow 2) +
                  Cx(&3) * lattice_eisenstein w1 w2 4 * z pow 2 +
                  Cx(&5) * lattice_eisenstein w1 w2 6 * z pow 4)) / z pow 4)
           --> Cx(&0)) (at (Cx(&0))) /\
          ((\z. (lattice_wp_deriv w1 w2 z -
                 (--Cx(&2) * inv(z pow 3) +
                  Cx(&6) * lattice_eisenstein w1 w2 4 * z +
                  Cx(&20) * lattice_eisenstein w1 w2 6 * z pow 3)) / z pow 3)
           --> Cx(&0)) (at (Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP LATTICE_WP_LAURENT) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "b"))) THEN
  CONJ_TAC THEN MATCH_MP_TAC LIM_AT_ZERO_BOUND_LEMMA THEN
  MAP_EVERY EXISTS_TAC [`B:real`; `r:real`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  REMOVE_THEN "b" (MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(MP_TAC o CONJUNCT1); DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_POW] THEN
  ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_POW_LT; COMPLEX_NORM_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The differential equation of wp.                                          *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_LATTICE_WP_DERIV = prove
 (`!w1 w2 z.
        lattice_basis w1 w2 /\ ~(z IN period_lattice w1 w2)
        ==> (lattice_wp_deriv w1 w2 has_complex_derivative
             Cx(&6) * (lattice_power_sum w1 w2 4 z + inv(z pow 4))) (at z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[PERIOD_LATTICE_0]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC
   [`\z. --Cx(&2) * (lattice_power_sum w1 w2 3 z + inv(z pow 3))`;
    `(:complex) DIFF period_lattice w1 w2`] THEN
  ASM_SIMP_TAC[OPEN_DIFF_PERIOD_LATTICE; IN_DIFF; IN_UNIV] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[LATTICE_WP_DERIV_POWER_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&6) * (lattice_power_sum w1 w2 4 z + inv(z pow 4)) =
    --Cx(&2) * (--Cx(&3) * lattice_power_sum w1 w2 (3 + 1) z +
                --Cx(&3) * inv((z - Cx(&0)) pow (3 + 1)))`
  SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ETA_AX; HAS_COMPLEX_DERIVATIVE_LATTICE_POWER_SUM; IN_DELETE;
      LE_REFL];
    MP_TAC(SPECL [`Cx(&0)`; `3`; `z:complex`]
      HAS_COMPLEX_DERIVATIVE_INV_POW_SUB) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_RZERO]]);;

let HOLOMORPHIC_ON_LATTICE_WP_DERIV = prove
 (`!w1 w2. lattice_basis w1 w2
           ==> lattice_wp_deriv w1 w2 holomorphic_on
               ((:complex) DIFF period_lattice w1 w2)`,
  ASM_SMT_TAC[HOLOMORPHIC_ON_OPEN; OPEN_DIFF_PERIOD_LATTICE;
    HAS_COMPLEX_DERIVATIVE_LATTICE_WP_DERIV]);;

let LATTICE_WP_DIFFERENTIAL_EQUATION_LIMIT = prove
 (`!w1 w2.
      lattice_basis w1 w2
      ==> ((\z. lattice_wp_deriv w1 w2 z pow 2 -
                (Cx(&4) * lattice_wp w1 w2 z pow 3 -
                 lattice_g2 w1 w2 * lattice_wp w1 w2 z - lattice_g3 w1 w2))
           --> Cx(&0)) (at (Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP LATTICE_WP_LAURENT_LIMITS) THEN
  REWRITE_TAC[lattice_g2; lattice_g3] THEN
  ABBREV_TAC `a = lattice_eisenstein w1 w2 4` THEN
  ABBREV_TAC `b = lattice_eisenstein w1 w2 6` THEN
  ABBREV_TAC
   `p = \z. (lattice_wp w1 w2 z -
             (inv(z pow 2) + Cx(&3) * a * z pow 2 + Cx(&5) * b * z pow 4)) /
            z pow 4` THEN
  ABBREV_TAC
   `q = \z. (lattice_wp_deriv w1 w2 z -
             (--Cx(&2) * inv(z pow 3) + Cx(&6) * a * z +
              Cx(&20) * b * z pow 3)) / z pow 3` THEN
  MATCH_MP_TAC LIM_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC
   [`\z. (((--Cx(&4) * q z - Cx(&12) * p z) +
           (z pow 3 * q z + Cx(&6) * a * z + Cx(&20) * b * z pow 3) pow 2) -
          Cx(&12) *
          (z pow 3 * p z + Cx(&3) * a * z + Cx(&5) * b * z pow 3) pow 2) -
         Cx(&4) *
         (z pow 4 * p z + Cx(&3) * a * z pow 2 + Cx(&5) * b * z pow 4)
         pow 3 +
         (Cx(&60) * a) *
         (z pow 4 * p z + Cx(&3) * a * z pow 2 + Cx(&5) * b * z pow 4)`;
    `(:complex)`] THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["p"; "q"] THEN
    SPEC_TAC(`lattice_wp w1 w2 z`,`W:complex`) THEN
    SPEC_TAC(`lattice_wp_deriv w1 w2 z`,`D:complex`) THEN
    REPEAT GEN_TAC THEN UNDISCH_TAC `~(z = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&0) =
    (((--Cx(&4) * Cx(&0) - Cx(&12) * Cx(&0)) +
      (Cx(&0) pow 3 * Cx(&0) + Cx(&6) * a * Cx(&0) +
       Cx(&20) * b * Cx(&0) pow 3) pow 2) -
     Cx(&12) *
     (Cx(&0) pow 3 * Cx(&0) + Cx(&3) * a * Cx(&0) +
      Cx(&5) * b * Cx(&0) pow 3) pow 2) -
    Cx(&4) *
    (Cx(&0) pow 4 * Cx(&0) + Cx(&3) * a * Cx(&0) pow 2 +
     Cx(&5) * b * Cx(&0) pow 4) pow 3 +
    (Cx(&60) * a) *
    (Cx(&0) pow 4 * Cx(&0) + Cx(&3) * a * Cx(&0) pow 2 +
     Cx(&5) * b * Cx(&0) pow 4)`
   (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th])
  THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC LIM_CONST;
    MATCH_ACCEPT_TAC LIM_AT_ID;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC LIM_ADD THEN CONJ_TAC;
    MATCH_MP_TAC LIM_SUB THEN CONJ_TAC;
    MATCH_MP_TAC LIM_COMPLEX_MUL THEN CONJ_TAC;
    MATCH_MP_TAC LIM_COMPLEX_POW]));;

let LATTICE_WP_DIFFERENTIAL_EQUATION = prove
 (`!w1 w2 z.
        lattice_basis w1 w2 /\ ~(z IN period_lattice w1 w2)
        ==> lattice_wp_deriv w1 w2 z pow 2 =
            Cx(&4) * lattice_wp w1 w2 z pow 3 -
            lattice_g2 w1 w2 * lattice_wp w1 w2 z - lattice_g3 w1 w2`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  MP_TAC(ISPECL
   [`\z. lattice_wp_deriv w1 w2 z pow 2 -
         (Cx(&4) * lattice_wp w1 w2 z pow 3 -
          lattice_g2 w1 w2 * lattice_wp w1 w2 z - lattice_g3 w1 w2)`;
    `w1:complex`; `w2:complex`; `Cx(&0)`] ELLIPTIC_LIOUVILLE) THEN
  ASM_SIMP_TAC[LATTICE_WP_DIFFERENTIAL_EQUATION_LIMIT] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT(FIRST
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC;
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC;
        MATCH_MP_TAC HOLOMORPHIC_ON_POW]) THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; ETA_AX; HOLOMORPHIC_ON_LATTICE_WP;
                   HOLOMORPHIC_ON_LATTICE_WP_DERIV];
      ASM_SIMP_TAC[LATTICE_WP_DERIV_PERIODIC; LATTICE_WP_PERIODIC]];
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Legendre's relation. The integral of zeta along a segment whose midpoint  *)
(* is half a lattice point l is eta(l) / 2 times the difference of the       *)
(* endpoints, by the reflection in that midpoint. The three sides of the     *)
(* triangle with vertices w1 + w2 / 2, -w2 / 2, -w1 + w2 / 2 are such        *)
(* segments, and the triangle contains the single lattice point 0, in its    *)
(* interior, so that the integral around it is 2 pi i times its winding      *)
(* number.                                                                   *)
(* ------------------------------------------------------------------------- *)

let IM_CNJ_MUL = prove
 (`!a b. Im(cnj a * b) = Re a * Im b - Im a * Re b`,
  REWRITE_TAC[complex_mul; cnj; RE; IM] THEN REAL_ARITH_TAC);;

let LATTICE_BASIS_IM_CNJ = prove
 (`!w1 w2. lattice_basis w1 w2 ==> ~(Im(cnj w1 * w2) = &0)`,
  REWRITE_TAC[lattice_basis; IM_COMPLEX_DIV_EQ_0] THEN
  MESON_TAC[COMPLEX_MUL_SYM]);;

let LATTICE_BASIS_INDEPENDENT = prove
 (`!w1 w2 a b.
        lattice_basis w1 w2 /\ Cx a * w1 + Cx b * w2 = Cx(&0)
        ==> a = &0 /\ b = &0`,
  REWRITE_TAC[lattice_basis] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Cx a + Cx b * w2 / w1 = Cx(&0)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`Cx a * w1 + Cx b * w2 = Cx(&0)`; `~(w1 = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(AP_TERM `Im` th) THEN MP_TAC(AP_TERM `Re` th)) THEN
  REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_CX; IM_MUL_CX] THEN
  UNDISCH_TAC `~(Im(w2 / w1) = &0)` THEN CONV_TAC REAL_FIELD);;

let LATTICE_ZETA_SEGMENT_INTEGRAL = prove
 (`!w1 w2 p q.
        lattice_basis w1 w2 /\ p + q IN period_lattice w1 w2 /\
        (!z. z IN segment[p,q] ==> ~(z IN period_lattice w1 w2))
        ==> (lattice_zeta w1 w2 has_path_integral
             lattice_eta w1 w2 (p + q) * (q - p) / Cx(&2)) (linepath(p,q))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lattice_zeta w1 w2 path_integrable_on linepath(p,q)`
  MP_TAC THENL
   [MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
    ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
      HOLOMORPHIC_ON_LATTICE_ZETA];
    ALL_TAC] THEN
  REWRITE_TAC[path_integrable_on] THEN
  DISCH_THEN(X_CHOOSE_TAC `i:complex`) THEN
  SUBGOAL_THEN `lattice_eta w1 w2 (p + q) * (q - p) / Cx(&2) = i`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `--i = i - e * d ==> e * d / Cx(&2) = i`) THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`lattice_zeta w1 w2`; `linepath(q:complex,p)`] THEN
  ASM_SIMP_TAC[HAS_PATH_INTEGRAL_REVERSE_LINEPATH] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [HAS_PATH_INTEGRAL_LINEPATH]) THEN
  REWRITE_TAC[HAS_PATH_INTEGRAL_LINEPATH] THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_INTEGRAL_EQ THEN
  EXISTS_TAC
   `\x. lattice_zeta w1 w2 (linepath(p,q) x) * (q - p) -
        lattice_eta w1 w2 (p + q) * (q - p)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ABBREV_TAC `g = linepath(p:complex,q) x` THEN
    SUBGOAL_THEN `~(g IN period_lattice w1 w2)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PATH_IMAGE_LINEPATH; path_image; FUN_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `linepath(q:complex,p) x = --(g - (p + q))` SUBST1_TAC THENL
     [EXPAND_TAC "g" THEN REWRITE_TAC[linepath; COMPLEX_CMUL; CX_SUB] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(SPECL [`w1:complex`; `w2:complex`; `g - (p + q):complex`;
                  `p + q:complex`] LATTICE_ZETA_PERIODIC) THEN
    MP_TAC(SPECL [`w1:complex`; `w2:complex`; `g - (p + q):complex`]
      LATTICE_ZETA_NEG) THEN
    ASM_SIMP_TAC[IN_DELETE; PERIOD_LATTICE_SUB_EQ;
                 COMPLEX_RING `g - l + l:complex = g`] THEN
    CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC HAS_INTEGRAL_SUB THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`vec 0:real^1`; `vec 1:real^1`;
      `lattice_eta w1 w2 (p + q) * (q - p)`] HAS_INTEGRAL_CONST) THEN
    REWRITE_TAC[CONTENT_UNIT_1; VECTOR_MUL_LID]]);;

let LEGENDRE_TRIANGLE_COORDINATES = prove
 (`!w1 w2 x y z.
        lattice_basis w1 w2 /\
        &0 <= x /\ &0 <= y /\ &0 <= z /\ x + y + z = &1 /\
        x % (w1 + w2 / Cx(&2)) + y % --(w2 / Cx(&2)) +
        z % (--w1 + w2 / Cx(&2)) IN period_lattice w1 w2
        ==> x = &1 / &4 /\ y = &1 / &2 /\ z = &1 / &4`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_PERIOD_LATTICE; LATTICE_POINT; COMPLEX_CMUL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:int` (X_CHOOSE_TAC `n:int`)) THEN
  MP_TAC(SPECL
   [`w1:complex`; `w2:complex`; `x - z - real_of_int m`;
    `(x - y + z) / &2 - real_of_int n`] LATTICE_BASIS_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[CX_SUB; CX_ADD; CX_DIV] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[INTEGER_REAL_OF_INT]);;

let LEGENDRE_TRIANGLE_INTERIOR = prove
 (`!w1 w2.
        lattice_basis w1 w2
        ==> Cx(&0) IN
            interior(convex hull
              {w1 + w2 / Cx(&2), --(w2 / Cx(&2)), --w1 + w2 / Cx(&2)})`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INTERIOR_CONVEX_HULL_3_MINIMAL o
    rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COLLINEAR_3_2D; GSYM RE_DEF; GSYM IM_DEF] THEN
    ASM_SMT_TAC[RE_ADD; IM_ADD; RE_NEG; IM_NEG; RE_DIV_CX; IM_DIV_CX;
      LATTICE_BASIS_IM_CNJ; IM_CNJ_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`&1 / &4`; `&1 / &2`; `&1 / &4`] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[COMPLEX_CMUL; CX_DIV] THEN CONV_TAC COMPLEX_FIELD);;

let LEGENDRE_TRIANGLE_LATTICE = prove
 (`!w1 w2.
      lattice_basis w1 w2
      ==> !z. z IN period_lattice w1 w2
              ==> (z IN convex hull
                     {w1 + w2 / Cx(&2), --(w2 / Cx(&2)),
                      --w1 + w2 / Cx(&2)}
                   ==> z = Cx(&0)) /\
                  ~(z IN segment[w1 + w2 / Cx(&2),--(w2 / Cx(&2))]) /\
                  ~(z IN segment[--(w2 / Cx(&2)),--w1 + w2 / Cx(&2)]) /\
                  ~(z IN segment[--w1 + w2 / Cx(&2),w1 + w2 / Cx(&2)])`,
  let seg l =
    DISCH_THEN(X_CHOOSE_THEN `u:real` (X_CHOOSE_THEN `v:real`
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC))) THEN
    MP_TAC(SPECL (`w1:complex`::`w2:complex`::l)
      LEGENDRE_TRIANGLE_COORDINATES) THEN
    ASM_SMT_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_LID; VECTOR_ADD_RID] in
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ISPECL [`--w1 + w2 / Cx(&2)`;
    `w1 + w2 / Cx(&2)`] (CONJUNCT1 SEGMENT_SYM); SEGMENT_CONVEX_HULL;
    CONVEX_HULL_2; CONVEX_HULL_3; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:real` (X_CHOOSE_THEN `y:real`
     (X_CHOOSE_THEN `t:real`
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)))) THEN
    MP_TAC(SPECL [`w1:complex`; `w2:complex`; `x:real`; `y:real`; `t:real`]
      LEGENDRE_TRIANGLE_COORDINATES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
    REWRITE_TAC[COMPLEX_CMUL; CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
    seg [`u:real`; `v:real`; `&0`];
    seg [`&0`; `u:real`; `v:real`];
    seg [`u:real`; `&0`; `v:real`]]);;

let LEGENDRE_RELATION = prove
 (`!w1 w2.
        lattice_basis w1 w2
        ==> lattice_eta w1 w2 w1 * w2 - lattice_eta w1 w2 w2 * w1 =
            if &0 < Im(cnj w1 * w2) then Cx(&2) * Cx pi * ii
            else --(Cx(&2) * Cx pi * ii)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LATTICE_BASIS_IM_CNJ) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LEGENDRE_TRIANGLE_INTERIOR) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LEGENDRE_TRIANGLE_LATTICE) THEN
  SUBGOAL_THEN
   `Im((--(w2 / Cx(&2)) - (w1 + w2 / Cx(&2))) *
       cnj(--(w2 / Cx(&2)) - Cx(&0))) =
    --Im(cnj w1 * w2) / &2`
  MP_TAC THENL
   [REWRITE_TAC[COMPLEX_SUB_RZERO; CNJ_NEG; CNJ_DIV; CNJ_CX] THEN
    SUBGOAL_THEN
     `(--(w2 / Cx(&2)) - (w1 + w2 / Cx(&2))) * --(cnj w2 / Cx(&2)) =
      (w1 * cnj w2 + w2 * cnj w2) / Cx(&2)`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
    REWRITE_TAC[IM_DIV_CX; IM_ADD; COMPLEX_MUL_CNJ; GSYM CX_POW; IM_CX;
                REAL_ADD_RID] THEN
    REWRITE_TAC[complex_mul; cnj; RE; IM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`a = w1 + w2 / Cx(&2)`; `b = --(w2 / Cx(&2))`;
    `c = --w1 + w2 / Cx(&2)`] THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "tri") THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!z. z IN segment[a,b] ==> ~(z IN period_lattice w1 w2)) /\
    (!z. z IN segment[b,c] ==> ~(z IN period_lattice w1 w2)) /\
    (!z. z IN segment[c,a] ==> ~(z IN period_lattice w1 w2))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(lattice_zeta w1 w2 has_path_integral
     lattice_eta w1 w2 w1 * (b - a) / Cx(&2)) (linepath(a,b)) /\
    (lattice_zeta w1 w2 has_path_integral
     --(lattice_eta w1 w2 w1) * (c - b) / Cx(&2)) (linepath(b,c)) /\
    (lattice_zeta w1 w2 has_path_integral
     lattice_eta w1 w2 w2 * (a - c) / Cx(&2)) (linepath(c,a))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`w1:complex`; `w2:complex`; `a:complex`; `b:complex`]
      LATTICE_ZETA_SEGMENT_INTEGRAL) THEN
    MP_TAC(SPECL [`w1:complex`; `w2:complex`; `b:complex`; `c:complex`]
      LATTICE_ZETA_SEGMENT_INTEGRAL) THEN
    MP_TAC(SPECL [`w1:complex`; `w2:complex`; `c:complex`; `a:complex`]
      LATTICE_ZETA_SEGMENT_INTEGRAL) THEN
    SUBGOAL_THEN `a + b:complex = w1 /\ b + c = --w1 /\ c + a = w2`
     (fun th -> REWRITE_TAC[th])
    THENL
     [MAP_EVERY EXPAND_TAC ["a"; "b"; "c"] THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    ASM_SIMP_TAC[PERIOD_LATTICE_NEG; PERIOD_LATTICE_BASIS; LATTICE_ETA_NEG];
    ALL_TAC] THEN
  ABBREV_TAC
   `g = linepath(a:complex,b) ++ linepath(b,c) ++ linepath(c,a)` THEN
  SUBGOAL_THEN
   `valid_path g /\ pathfinish g = pathstart g /\
    path_image g = segment[a,b] UNION segment[b,c] UNION segment[c,a]`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[VALID_PATH_JOIN; VALID_PATH_LINEPATH; PATHSTART_JOIN;
     PATHFINISH_JOIN; PATHSTART_LINEPATH; PATHFINISH_LINEPATH; PATH_IMAGE_JOIN;
     PATH_IMAGE_LINEPATH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(lattice_zeta w1 w2 has_path_integral
     (lattice_eta w1 w2 w1 * (b - a) / Cx(&2) +
      --(lattice_eta w1 w2 w1) * (c - b) / Cx(&2) +
      lattice_eta w1 w2 w2 * (a - c) / Cx(&2))) g`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HAS_PATH_INTEGRAL_JOIN; VALID_PATH_JOIN; VALID_PATH_LINEPATH;
     PATHSTART_LINEPATH; PATHFINISH_LINEPATH];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\w. w * (lattice_zeta w1 w2 w - inv w) + Cx(&1)`;
    `convex hull {a:complex,b,c}`; `g:real^1->complex`; `Cx(&0)`]
   CAUCHY_INTEGRAL_FORMULA_CONVEX_SIMPLE) THEN
  ASM_REWRITE_TAC[CONVEX_CONVEX_HULL] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `(:complex) DIFF (period_lattice w1 w2 DELETE Cx(&0))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN
        REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
        ASM_SIMP_TAC[HOLOMORPHIC_ON_ID; LATTICE_ZETA_PRINCIPAL_PART];
        REWRITE_TAC[SUBSET; IN_DIFF; IN_UNIV; IN_DELETE] THEN
        ASM_MESON_TAC[]];
      REWRITE_TAC[SUBSET; IN_UNION; IN_DELETE] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN MP_TAC) THEN
        SPEC_TAC(`z:complex`,`z:complex`) THEN
        REWRITE_TAC[GSYM SUBSET; SEGMENT_CONVEX_HULL] THEN
        MATCH_MP_TAC HULL_MONO THEN SET_TAC[];
        ASM_MESON_TAC[PERIOD_LATTICE_0]]];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_MUL_RID;
              COMPLEX_SUB_RZERO] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(lattice_zeta w1 w2 has_path_integral
     Cx(&2) * Cx pi * ii * winding_number(g,Cx(&0))) g`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_PATH_INTEGRAL_EQ THEN
    EXISTS_TAC `\w. (w * (lattice_zeta w1 w2 w - inv w) + Cx(&1)) / w` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[IN_UNION] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(z = Cx(&0))` MP_TAC THENL
     [ASM_MESON_TAC[PERIOD_LATTICE_0]; CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:complex`; `b:complex`; `c:complex`; `Cx(&0)`]
    WINDING_NUMBER_TRIANGLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`lattice_zeta w1 w2`;
    `lattice_eta w1 w2 w1 * (b - a) / Cx(&2) +
     --(lattice_eta w1 w2 w1) * (c - b) / Cx(&2) +
     lattice_eta w1 w2 w2 * (a - c) / Cx(&2)`;
    `Cx(&2) * Cx pi * ii * winding_number(g,Cx(&0))`;
    `g:real^1->complex`] HAS_PATH_INTEGRAL_UNIQUE) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < --x / &2 <=> x < &0`] THEN
  SUBGOAL_THEN
   `Im(cnj w1 * w2) < &0 <=> ~(&0 < Im(cnj w1 * w2))`
  SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXPAND_TAC ["a"; "b"; "c"] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The canonical normalisation. The quasi-period map eta is additive on the  *)
(* lattice, and by Legendre's relation it is s2 l + (pi / A) cnj(l), with A  *)
(* the area of a period parallelogram.                                       *)
(* ------------------------------------------------------------------------- *)

let INT_ADDITIVE_LEMMA = prove
 (`!f:int->complex.
        (!m n. f(m + n) = f m + f n)
        ==> !m. f m = Cx(real_of_int m) * f(&1)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:int->complex) (&0) = Cx(&0)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`&0:int`; `&0:int`]) THEN
    REWRITE_TAC[INT_ADD_LID] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. (f:int->complex) (&k) = Cx(&k) * f(&1)` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; GSYM INT_OF_NUM_SUC;
      GSYM REAL_OF_NUM_SUC; CX_ADD] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  GEN_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST1_TAC)
   (SPEC `m:int` INT_IMAGE) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&k:int`; `-- &k:int`]) THEN
  FIRST_ASSUM(SUBST1_TAC o SPEC `k:num`) THEN
  REWRITE_TAC[INT_ADD_RINV; int_neg_th; int_of_num_th; CX_NEG] THEN
  UNDISCH_TAC `(f:int->complex) (&0) = Cx(&0)` THEN CONV_TAC COMPLEX_RING);;

let LATTICE_ETA_LATTICE_POINT = prove
 (`!w1 w2 m n.
        lattice_basis w1 w2
        ==> lattice_eta w1 w2 (lattice_point w1 w2 (m,n)) =
            Cx(real_of_int m) * lattice_eta w1 w2 w1 +
            Cx(real_of_int n) * lattice_eta w1 w2 w2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!m n. lattice_eta w1 w2 (lattice_point w1 w2 (m + n,&0)) =
           lattice_eta w1 w2 (lattice_point w1 w2 (m,&0)) +
           lattice_eta w1 w2 (lattice_point w1 w2 (n,&0))) /\
    (!m n. lattice_eta w1 w2 (lattice_point w1 w2 (&0,m + n)) =
           lattice_eta w1 w2 (lattice_point w1 w2 (&0,m)) +
           lattice_eta w1 w2 (lattice_point w1 w2 (&0,n)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LATTICE_POINT_ADD; LATTICE_ETA_ADD;
     LATTICE_POINT_IN_PERIOD_LATTICE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `m:int`; `&0:int`;
                `&0:int`; `n:int`] LATTICE_POINT_ADD) THEN
  REWRITE_TAC[INT_ADD_LID; INT_ADD_RID] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[LATTICE_ETA_ADD; LATTICE_POINT_IN_PERIOD_LATTICE] THEN
  MP_TAC(ISPEC `\m. lattice_eta w1 w2 (lattice_point w1 w2 (m,&0))`
    INT_ADDITIVE_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SPEC `m:int`) THEN
  MP_TAC(ISPEC `\n. lattice_eta w1 w2 (lattice_point w1 w2 (&0,n))`
    INT_ADDITIVE_LEMMA) THEN
  ASM_SMT_TAC[LATTICE_POINT; int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_MUL_LID;
    COMPLEX_ADD_LID; COMPLEX_ADD_RID]);;

let lattice_s2 = new_definition
 `lattice_s2 w1 w2 =
        (lattice_eta w1 w2 w1 -
         Cx(pi / abs(Im(cnj w1 * w2))) * cnj w1) / w1`;;

let LATTICE_ETA_CANONICAL = prove
 (`!w1 w2 l.
        lattice_basis w1 w2 /\ l IN period_lattice w1 w2
        ==> lattice_eta w1 w2 l =
            lattice_s2 w1 w2 * l +
            Cx(pi / abs(Im(cnj w1 * w2))) * cnj l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_PERIOD_LATTICE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[LATTICE_ETA_LATTICE_POINT; LATTICE_POINT; CNJ_ADD; CNJ_MUL;
    CNJ_CX; lattice_s2] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LATTICE_BASIS_IM_CNJ) THEN
  SUBGOAL_THEN
   `cnj w1 * w2 - w1 * cnj w2 = Cx(&2) * ii * Cx(Im(cnj w1 * w2))`
  MP_TAC THENL
   [REWRITE_TAC[COMPLEX_EQ; RE_SUB; IM_SUB; complex_mul; cnj; ii; CX_DEF; RE;
      IM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(pi / abs(Im(cnj w1 * w2))) * Cx(Im(cnj w1 * w2)) =
    if &0 < Im(cnj w1 * w2) then Cx pi else --Cx pi`
  MP_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG] THEN COND_CASES_TAC THEN
    AP_TERM_TAC THENL
     [ASM_SIMP_TAC[REAL_ARITH `&0 < t ==> abs t = t`];
      ASM_SIMP_TAC[REAL_ARITH
       `~(&0 < t) /\ ~(t = &0) ==> abs t = --t`]] THEN
    UNDISCH_TAC `~(Im(cnj w1 * w2) = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LEGENDRE_RELATION) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP LATTICE_BASIS_NONZERO) THEN
  ASM_CASES_TAC `&0 < Im(cnj w1 * w2)` THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`Cx(pi / abs(Im(cnj w1 * w2)))`,`be:complex`) THEN
  SPEC_TAC(`Cx(Im(cnj w1 * w2))`,`t:complex`) THEN
  SPEC_TAC(`cnj w1`,`c1:complex`) THEN SPEC_TAC(`cnj w2`,`c2:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The scaled lattice.                                                       *)
(* ------------------------------------------------------------------------- *)

let LATTICE_POINT_SCALE = prove
 (`!c w1 w2 p.
        lattice_point (c * w1) (c * w2) p = c * lattice_point w1 w2 p`,
  REWRITE_TAC[FORALL_PAIR_THM; LATTICE_POINT] THEN CONV_TAC COMPLEX_RING);;

let PERIOD_LATTICE_SCALE = prove
 (`!c w1 w2.
        period_lattice (c * w1) (c * w2) =
        IMAGE (\z. c * z) (period_lattice w1 w2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_lattice; GSYM IMAGE_o] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; LATTICE_POINT_SCALE]);;

let LATTICE_SCALE_DIV_LEMMA = prove
 (`!c z l. ~(c = Cx(&0)) ==> (c * z) / (c * l) = z / l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_div; COMPLEX_INV_MUL] THEN
  ONCE_REWRITE_TAC[COMPLEX_RING `(c * z) * ic * il = (c * ic) * z * il`] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RINV; COMPLEX_MUL_LID]);;

let LATTICE_BASIS_SCALE = prove
 (`!c w1 w2.
        ~(c = Cx(&0))
        ==> (lattice_basis (c * w1) (c * w2) <=> lattice_basis w1 w2)`,
  SIMP_TAC[lattice_basis; COMPLEX_ENTIRE; LATTICE_SCALE_DIV_LEMMA]);;
