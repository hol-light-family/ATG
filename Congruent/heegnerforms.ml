(* ========================================================================= *)
(* Heegner points of level 2^k as roots of binary quadratic forms.           *)
(*                                                                           *)
(* Let N be squarefree with N = 7 (mod 8), let n be odd, let                 *)
(* O_n = Z + Z t, t = n (1 + sqrt(-N)) / 2, be the order of conductor n of   *)
(* Q(sqrt(-N)), and pp = (2, t) its prime ideal above 2 (heegner_pp N n). A  *)
(* point z of the upper half-plane represents (O_n, pp^k, c) if there are an *)
(* ideal b of O_n and a complex number a with pp^k b in the class c,         *)
(* pp^k b = a (Z z + Z) and b = a (Z z + Z / 2^k) (heegner_tau N n k c z).   *)
(*                                                                           *)
(* These points are the roots of the forms of discriminant -n^2 N whose      *)
(* first coefficient is divisible by 2^k:                                    *)
(*                                                                           *)
(* - z represents (O_n, pp^k, c) for some class c of the Picard group of O_n *)
(*   exactly if A z^2 + B z + C = 0 for integers A > 0, B, C without common  *)
(*   factor with B^2 - 4 A C = -n^2 N, 2^k | A and, if k > 0, B = -n (mod 4) *)
(*   (HEEGNER_TAU_FORM);                                                     *)
(* - the class c is then the class of the ideal A (Z z + Z) = Z A +          *)
(*   Z (-B + n sqrt(-N)) / 2 (HEEGNER_TAU_FORM_CLASS).                       *)
(*                                                                           *)
(* The congruence on B selects the prime pp: the forms with B = n (mod 4)    *)
(* belong in the same way to the conjugate prime.                            *)
(*                                                                           *)
(* The proof. The root in the upper half-plane of such a form has            *)
(* A z = t - r with the integer r = (B + n) / 2, and the norm                *)
(* r^2 - n r + n^2 (N + 1) / 4 of t - r is A C (HFORM_SETUP). For a > 0      *)
(* dividing that norm the lattice Z a + Z (t - r) is an ideal of O_n         *)
(* (HFORM_IDEAL); if r is even and 2 a divides the norm, its product with pp *)
(* is Z 2 a + Z (t - r) (HFORM_PP_PROD), so that pp^k (Z a + Z (t - r)) =    *)
(* Z 2^k a + Z (t - r) when 2^k a divides the norm (HFORM_POW_PROD). With    *)
(* a = A / 2^k this is pp^k b = A (Z z + Z) for b = A (Z z + Z / 2^k)        *)
(* (HFORM_POINT), and A (Z z + Z) is invertible because its ring of          *)
(* multipliers is O_n (HFORM_INVERTIBLE). Conversely, a point z of           *)
(* (O_n, pp^k, c) with ideals pp^k b = a (Z z + Z), b = a (Z z + Z / 2^k) is *)
(* the root of the form of the invertible ideal a (Z z + Z); as b is an      *)
(* ideal, t (a / 2^k) is in b, that is t is in Z 2^k z + Z, and comparing    *)
(* with t = A z + r gives 2^k | A (HFORM_DIVIDES). For k = 1 the number      *)
(* t (a / 2) is in pp b = a (Z z + Z), so t is in Z 2 z + Z 2 and r is even  *)
(* (HFORM_EVEN); and a point of level 2^k, k > 0, is a point of level 2.     *)
(*                                                                           *)
(* Sources: B. H. Gross, "Heegner points on X_0(N)" (the points attached to  *)
(* an order, an ideal and a class); B. H. Gross, W. Kohnen, D. Zagier,       *)
(* "Heegner points and derivatives of L-series. II" (the points as roots of  *)
(* forms [A, B, C] with the level dividing A and B in a fixed class);        *)
(* D. A. Cox, "Primes of the form x^2 + n y^2" (section 7: forms and         *)
(* invertible ideals of orders).                                             *)
(* ========================================================================= *)

needs "Congruent/heegnertau.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Arithmetic of N = 7 (mod 8) and of t = n (1 + sqrt(-N)) / 2: the order of *)
(* conductor n is Z + Z t, t^2 = n t - 2 n^2 m where N + 1 = 8 m, and the    *)
(* prime above 2 is the lattice Z 2 + Z t.                                   *)
(* ------------------------------------------------------------------------- *)

let HFORM_ARITH = prove
 (`!N n. (N == 7) (mod 8) /\ ODD n
         ==> (N == 3) (mod 4) /\ ~(N = 0) /\ ~(n = 0)`,
  SIMP_TAC[HTAU_MOD4; HTAU_NONZERO]);;

let HFORM_CARRIER = prove
 (`!N n. squarefree N /\ (N == 7) (mod 8) /\ ODD n
         ==> ring_carrier (conductor_order (imq_field N) n) =
             period_lattice (Cx(&1))
               (Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2))`,
  ASM_SMT_TAC[HFORM_ARITH; IMQ_ORDER_CARRIER]);;

let HFORM_PP = prove
 (`!N n. squarefree N /\ (N == 7) (mod 8) /\ ODD n
         ==> ring_ideal (conductor_order (imq_field N) n) (heegner_pp N n) /\
             heegner_pp N n =
             period_lattice (Cx(&2))
               (Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2))`,
  ASM_SMT_TAC[HEEGNER_PP; INVERTIBLE_IDEAL_IMP_RING_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* The root in the upper half-plane of A z^2 + B z + C = 0, A > 0, with      *)
(* B^2 - 4 A C = -n^2 N is z = (-B + n sqrt(-N)) / (2 A). So A z = t - r     *)
(* with r = (B + n) / 2, an integer because B is odd, and the norm           *)
(* r^2 - n r + 2 n^2 m of t - r is A C. The numbers z and 1 are independent  *)
(* over the integers.                                                        *)
(* ------------------------------------------------------------------------- *)

let HFORM_ROOT = prove
 (`!N n (A:int) (B:int) (C:int) z.
        &0 < A /\ z IN upper_halfplane /\
        B pow 2 - &4 * A * C = --(&n pow 2 * &N) /\
        Cx(real_of_int A) * z pow 2 + Cx(real_of_int B) * z +
        Cx(real_of_int C) = Cx(&0)
        ==> Cx(&2) * Cx(real_of_int A) * z =
            --Cx(real_of_int B) + Cx(&n) * ii * Cx(sqrt(&N))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[upper_halfplane; IN_ELIM_THM; int_lt; int_eq; int_of_num_th;
              int_sub_th; int_mul_th; int_pow_th; int_neg_th] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (MP_TAC o AP_TERM `Cx`) MP_TAC))) THEN
  REWRITE_TAC[CX_SUB; CX_MUL; CX_POW; CX_NEG] THEN
  SUBGOAL_THEN `Cx(sqrt(&N)) pow 2 = Cx(&N)` MP_TAC THENL
   [SIMP_TAC[GSYM CX_POW; SQRT_POW_2; REAL_POS];
    ALL_TAC] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th3 ->
    MP_TAC(MATCH_MP (COMPLEX_RING
     `s pow 2 = N /\ a * z pow 2 + b * z + c = Cx(&0) /\
      b pow 2 - Cx(&4) * a * c = --(n pow 2 * N) /\ ii pow 2 = --Cx(&1)
      ==> Cx(&2) * a * z = --b + n * ii * s \/
          Cx(&2) * a * z = --b - n * ii * s`)
     (CONJ th1 (CONJ th2 (CONJ th3 COMPLEX_POW_II_2))))))) THEN
  ASM_SMT_TAC[IM_MUL_CX; IM_SUB; IM_NEG; IM_CX; IM_MUL_II; RE_CX; REAL_LT_MUL;
    REAL_LE_MUL; SQRT_POS_LE]);;

let HFORM_SETUP = prove
 (`!N n (A:int) (B:int) (C:int) z.
        (N == 7) (mod 8) /\ ODD n /\ z IN upper_halfplane /\ &0 < A /\
        B pow 2 - &4 * A * C = --(&n pow 2 * &N) /\
        Cx(real_of_int A) * z pow 2 + Cx(real_of_int B) * z +
        Cx(real_of_int C) = Cx(&0)
        ==> ?m r. N + 1 = 8 * m /\ B + &n = &2 * r /\
                  r pow 2 - &n * r + &2 * &n pow 2 * &m = A * C /\
                  Cx(real_of_int A) * z =
                  Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2) -
                  Cx(real_of_int r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `m:num` o MATCH_MP HTAU_MOD8) THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(&2:int) divides (B + &n)` MP_TAC THENL
   [REWRITE_TAC[INT_2_DIVIDES_ADD] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\x:int. &2 divides x`) THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `EVEN`) THEN
    ASM_SIMP_TAC[INT_2_DIVIDES_SUB; INT_2_DIVIDES_MUL; INT_2_DIVIDES_POW;
      INT_DIVIDES_RNEG; GSYM num_divides; DIVIDES_2; EVEN_ADD; EVEN_MULT;
      ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `r:int` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `&N + &1:int = &8 * &m` MP_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_MUL];
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o
      check (fun th -> is_eq(concl th) &&
                       type_of(lhs(concl th)) = `:int`))) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL HFORM_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `Cx o real_of_int` o
    check (fun th -> is_eq(concl th) && rand(concl th) = `&2 * r:int`)) THEN
  REWRITE_TAC[o_THM; int_add_th; int_mul_th; int_of_num_th; CX_ADD;
              CX_MUL] THEN
  CONV_TAC COMPLEX_FIELD);;

let HFORM_COORD = prove
 (`!z (A:int) (r:int) (p:int) (q:int).
        z IN upper_halfplane /\
        Cx(real_of_int A) * z + Cx(real_of_int r) =
        Cx(real_of_int p) * z + Cx(real_of_int q)
        ==> p = A /\ q = r`,
  REWRITE_TAC[upper_halfplane; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`z:complex`; `Cx(&1)`; `(p:int,q:int)`; `(A:int,r:int)`]
    LATTICE_POINT_INJ) THEN
  ASM_SMT_TAC[lattice_point; COMPLEX_MUL_RID;
    LATTICE_BASIS_SYM; lattice_basis; COMPLEX_DIV_1; CX_INJ]);;

(* ------------------------------------------------------------------------- *)
(* The lattices Z a + Z (t - r). If a > 0 divides the norm                   *)
(* r^2 - n r + 2 n^2 m of t - r then Z a + Z (t - r) is a nonzero ideal of   *)
(* the order: with w = t - r one has w^2 = (n - 2 r) w - a c.                *)
(* ------------------------------------------------------------------------- *)

let HFORM_IDEAL = prove
 (`!N n m (r:int) (a:int) (c:int).
        squarefree N /\ (N == 7) (mod 8) /\ ODD n /\ N + 1 = 8 * m /\
        &0 < a /\ r pow 2 - &n * r + &2 * &n pow 2 * &m = a * c
        ==> lattice_basis
              (Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2) -
               Cx(real_of_int r))
              (Cx(real_of_int a)) /\
            ring_ideal (conductor_order (imq_field N) n)
              (period_lattice
                (Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2) -
                 Cx(real_of_int r))
                (Cx(real_of_int a))) /\
            ~(period_lattice
                (Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2) -
                 Cx(real_of_int r))
                (Cx(real_of_int a)) = {Cx(&0)})`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[int_lt; int_eq; int_of_num_th; int_sub_th; int_add_th;
              int_mul_th; int_pow_th] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o AP_TERM `Cx`)))))) THEN
  REWRITE_TAC[CX_SUB; CX_ADD; CX_MUL; CX_POW] THEN
  DISCH_THEN(LABEL_TAC "ac") THEN
  MP_TAC(SPEC_ALL HTAU_BASIS) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP HTAU_QUADRATIC) THEN
  ABBREV_TAC `t = Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2)` THEN
  DISCH_THEN(LABEL_TAC "tt") THEN
  SUBGOAL_THEN
   `lattice_basis (t - Cx(real_of_int r)) (Cx(real_of_int a))`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[LATTICE_BASIS_SYM] THEN
    UNDISCH_TAC `lattice_basis (Cx(&1)) t` THEN
    ASM_SIMP_TAC[lattice_basis; IM_DIV_CX; IM_SUB; IM_CX; REAL_SUB_RZERO;
      CX_INJ; REAL_DIV_EQ_0; REAL_LT_IMP_NZ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_SIMP_TAC[IMQ_ORDER_IDEAL_LATTICE; COMPLEX_LATTICE_PERIOD_LATTICE; SUBSET;
    IN_PERIOD_LATTICE; lattice_point; HFORM_ARITH; HFORM_CARRIER] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int` SUBST1_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`j * a - i * r:int`; `i:int`] THEN
    REWRITE_TAC[int_mul_th; int_sub_th; CX_MUL; CX_SUB] THEN
    CONV_TAC COMPLEX_RING;
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int` SUBST1_TAC))
     (X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int` SUBST1_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`u * i + v * i * &n + v * (j * a - i * r):int`;
      `u * j + v * j * r - v * i * c:int`] THEN
    REWRITE_TAC[int_mul_th; int_of_num_th; int_add_th; int_sub_th;
                CX_MUL; CX_ADD; CX_SUB] THEN
    USE_THEN "tt" MP_TAC THEN USE_THEN "ac" MP_TAC THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Multiplication by pp = Z 2 + Z t. If r = 2 s is even and 2 a divides the  *)
(* norm of w = t - r then pp (Z a + Z w) = Z 2 a + Z w: the product is       *)
(* generated by 2 w, 2 a, t w = (n - r) w - 2 a c and t a = a w + s (2 a),   *)
(* and n - r is odd. Hence pp^k (Z a + Z w) = Z 2^k a + Z w when 2^k a       *)
(* divides the norm of w and r is even or k = 0.                             *)
(* ------------------------------------------------------------------------- *)

let HFORM_PP_PROD = prove
 (`!N n m (s:int) (a:int) (c:int).
        squarefree N /\ (N == 7) (mod 8) /\ ODD n /\ N + 1 = 8 * m /\
        &0 < a /\
        (&2 * s) pow 2 - &n * (&2 * s) + &2 * &n pow 2 * &m = (&2 * a) * c
        ==> ideal_prod (conductor_order (imq_field N) n) (heegner_pp N n)
              (period_lattice
                (Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2) -
                 Cx(real_of_int(&2 * s)))
                (Cx(real_of_int a))) =
            period_lattice
              (Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2) -
               Cx(real_of_int(&2 * s)))
              (Cx(real_of_int(&2 * a)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HFORM_ARITH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `m:num`; `&2 * s:int`; `a:int`;
                `&2 * c:int`] HFORM_IDEAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN INT_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPEC_ALL HTAU_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPEC_ALL HFORM_PP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP HTAU_QUADRATIC) THEN
  UNDISCH_TAC `ODD n` THEN REWRITE_TAC[ODD_EXISTS; ADD1] THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:num` (ASSUME_TAC o
    REWRITE_RULE[o_THM; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
                 CX_ADD; CX_MUL] o
    AP_TERM `Cx o real_of_num`)) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `Cx o real_of_int`) THEN
  REWRITE_TAC[o_THM; int_sub_th; int_add_th; int_mul_th; int_pow_th;
              int_of_num_th; CX_SUB; CX_ADD; CX_MUL; CX_POW] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[int_mul_th; int_of_num_th; CX_MUL]) THEN
  ABBREV_TAC `t = Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2)` THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[IMQ_ORDER_IDEAL_PROD_GENERATORS; EXTENSION; IN_ELIM_THM;
    IN_PERIOD_LATTICE; lattice_point] THEN
  X_GEN_TAC `x:complex` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int`
     (X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `l:int` SUBST1_TAC)))) THEN
    MAP_EVERY EXISTS_TAC
     [`&2 * i + k * (&n - &2 * s) + l * a:int`;
      `j - k * c + l * s:int`];
    DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int` SUBST1_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`--(p * (&j0 - s)):int`; `p * c + q:int`; `p:int`; `&0:int`]] THEN
  REWRITE_TAC[int_mul_th; int_of_num_th; int_add_th; int_sub_th; int_neg_th;
              CX_MUL; CX_ADD; CX_SUB; CX_NEG] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && type_of(lhs(concl th)) = `:complex` &&
    not(is_var(rhs(concl th)))))) THEN
  CONV_TAC COMPLEX_RING);;

let HFORM_POW_PROD = prove
 (`!N n m (r:int) k (a:int) (c:int).
        squarefree N /\ (N == 7) (mod 8) /\ ODD n /\ N + 1 = 8 * m /\
        &0 < a /\
        r pow 2 - &n * r + &2 * &n pow 2 * &m = (&2 pow k * a) * c /\
        (k = 0 \/ ?s. r = &2 * s)
        ==> ideal_prod (conductor_order (imq_field N) n)
              (ideal_pow (conductor_order (imq_field N) n)
                         (heegner_pp N n) k)
              (period_lattice
                (Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2) -
                 Cx(real_of_int r))
                (Cx(real_of_int a))) =
            period_lattice
              (Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2) -
               Cx(real_of_int r))
              (Cx(real_of_int(&2 pow k * a)))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REPEAT GEN_TAC THENL
   [REWRITE_TAC[ideal_pow; INT_POW; INT_MUL_LID] THEN
   ASM_SMT_TAC[IDEAL_PROD_CARRIER_LEFT; HFORM_IDEAL];
    ALL_TAC] THEN
  REWRITE_TAC[NOT_SUC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s:int` SUBST_ALL_TAC) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `m:num`; `s:int`; `a:int`;
                `&2 pow k * c:int`] HFORM_PP_PROD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_POW] THEN INT_ARITH_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&2 * a:int`; `c:int`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_POW] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow SUC k * a:int = &2 pow k * &2 * a` SUBST1_TAC THENL
   [REWRITE_TAC[INT_POW] THEN INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ideal_pow] THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `m:num`; `&2 * s:int`; `a:int`;
                `&2 pow SUC k * c:int`] HFORM_IDEAL) THEN
  ASM_SMT_TAC[HFORM_PP; IDEAL_PROD_AC; RING_IDEAL_IMP_SUBSET;
    RING_IDEAL_IDEAL_POW]);;

(* ------------------------------------------------------------------------- *)
(* Forms give points. For a form as in the statements, with root z, the      *)
(* lattice b = A (Z z + Z / 2^k) is an ideal of the order and pp^k b is the  *)
(* ideal A (Z z + Z). The latter is invertible: its multipliers are those of *)
(* Z z + Z, which form the order because the form is primitive of the        *)
(* discriminant of the order.                                                *)
(* ------------------------------------------------------------------------- *)

let HFORM_POINT = prove
 (`!N n k z (A:int) (B:int) (C:int).
        squarefree N /\ (N == 7) (mod 8) /\ ODD n /\ z IN upper_halfplane /\
        &0 < A /\ (&2 pow k) divides A /\
        (k = 0 \/ (B == -- &n) (mod &4)) /\
        B pow 2 - &4 * A * C = --(&n pow 2 * &N) /\
        Cx(real_of_int A) * z pow 2 + Cx(real_of_int B) * z +
        Cx(real_of_int C) = Cx(&0)
        ==> ring_ideal (conductor_order (imq_field N) n)
              (period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A))) /\
            ~(period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A)) =
              {Cx(&0)}) /\
            ring_ideal (conductor_order (imq_field N) n)
              (period_lattice (Cx(real_of_int A) * z)
                              (Cx(real_of_int A) / Cx(&(2 EXP k)))) /\
            ideal_prod (conductor_order (imq_field N) n)
              (ideal_pow (conductor_order (imq_field N) n)
                         (heegner_pp N n) k)
              (period_lattice (Cx(real_of_int A) * z)
                              (Cx(real_of_int A) / Cx(&(2 EXP k)))) =
            period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL HFORM_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `r:int`
    STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `((&2:int) pow k) divides A` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `A':int` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `&0:int < A'` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&0:int`; `A':int`; `(&2:int) pow k`] INT_LT_LMUL_EQ) THEN
    ASM_SIMP_TAC[INT_POW_LT; INT_MUL_RZERO; INT_ARITH `&0:int < &2`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(real_of_int(&2 pow k * A')) / Cx(&(2 EXP k)) = Cx(real_of_int A')`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_mul_th; int_pow_th; int_of_num_th; GSYM REAL_OF_NUM_POW;
                GSYM CX_DIV; CX_INJ] THEN
    MATCH_MP_TAC(REAL_FIELD `~(e = &0) ==> (e * a) / e:real = a`) THEN
    REWRITE_TAC[REAL_POW_EQ_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `m:num`; `r:int`; `A':int`;
                `&2 pow k * C:int`] HFORM_IDEAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN INT_ARITH_TAC; STRIP_TAC] THEN
  ASM_SIMP_TAC[HFORM_IDEAL] THEN MATCH_MP_TAC HFORM_POW_PROD THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `C:int`] THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th]) MP_TAC) THEN
  REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN DISJ2_TAC THEN
  EXISTS_TAC `d:int` THEN
  ASM_SMT_TAC[]);;

let HFORM_INVERTIBLE = prove
 (`!N n z (A:int) (B:int) (C:int).
        squarefree N /\ (N == 7) (mod 8) /\ ODD n /\ z IN upper_halfplane /\
        &0 < A /\
        (!d. d divides A /\ d divides B /\ d divides C ==> d divides &1) /\
        B pow 2 - &4 * A * C = --(&n pow 2 * &N) /\
        Cx(real_of_int A) * z pow 2 + Cx(real_of_int B) * z +
        Cx(real_of_int C) = Cx(&0)
        ==> invertible_ideal (conductor_order (imq_field N) n)
              (period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `0`; `z:complex`; `A:int`; `B:int`;
                `C:int`] HFORM_POINT) THEN
  ASM_SIMP_TAC[INT_POW; INT_DIVIDES_1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  ASM_SIMP_TAC[IMQ_ORDER_INVERTIBLE_IDEAL; HFORM_ARITH] THEN
  X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL IMQ_ORDER_MULTIPLIER_FORM) THEN
  ASM_SIMP_TAC[HFORM_ARITH] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`A:int`; `B:int`; `C:int`] THEN
    ASM_SIMP_TAC[INT_MUL_RNEG];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Cx(real_of_int A) * y`) THEN
  SUBGOAL_THEN
   `period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A)) =
    IMAGE (\x. Cx(real_of_int A) * x) (period_lattice z (Cx(&1)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM PERIOD_LATTICE_SCALE; COMPLEX_MUL_RID]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  ANTS_TAC THENL [EXISTS_TAC `y:complex` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y':complex`
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(Cx(real_of_int A) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    SUBST1_TAC(MATCH_MP (COMPLEX_FIELD
     `~(a = Cx(&0)) /\ x * a * y = a * y' ==> x * y = y'`)
     (CONJ th1 th2)))) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Points give forms. Let z be a point with ideals pp^k b = a (Z z + Z) and  *)
(* b = a (Z z + Z / 2^k), and let A z = t - r. As b is an ideal, t (a / 2^k) *)
(* is in b, so t = 2^k i z + j with integers i, j, and A = 2^k i. A point of *)
(* level 2^(k+1) is a point of level 2; and for k = 1 the number t (a / 2)   *)
(* of pp b is in a (Z z + Z), so t = 2 i z + 2 j and r = 2 j.                *)
(* ------------------------------------------------------------------------- *)

let HFORM_DIVIDES = prove
 (`!N n k c z (A:int) (r:int).
        squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
        Cx(real_of_int A) * z =
        Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2) - Cx(real_of_int r) /\
        heegner_tau N n k c z
        ==> (&2 pow k) divides A`,
  REPEAT GEN_TAC THEN REWRITE_TAC[heegner_tau; lattice_pair_tau] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex->bool`
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:complex`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
         SUBST1_TAC))))))) THEN
  MP_TAC(SPEC_ALL HFORM_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t = Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2)` THEN
  DISCH_TAC THEN REWRITE_TAC[ring_ideal; IMQ_ORDER_CLAUSES] THEN
  DISCH_THEN(MP_TAC o SPECL [`t:complex`; `a / Cx(&(2 EXP k))`] o
    last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[PERIOD_LATTICE_BASIS] THEN
  REWRITE_TAC[IN_PERIOD_LATTICE; lattice_point] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_POW; CX_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int` MP_TAC)) THEN
  DISCH_TAC THEN REWRITE_TAC[int_divides] THEN EXISTS_TAC `i:int` THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(SPECL [`z:complex`; `A:int`; `r:int`; `(&2:int) pow k * i`;
                `j:int`] HFORM_COORD) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[int_mul_th; int_pow_th; int_of_num_th; CX_MUL; CX_POW] THEN
  SUBGOAL_THEN `~(Cx(&2) pow k = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `t * a / Cx(&2) pow k =
    Cx(real_of_int i) * a * z + Cx(real_of_int j) * a / Cx(&2) pow k` THEN
  UNDISCH_TAC `~(a = Cx(&0))` THEN
  SPEC_TAC(`Cx(&2) pow k`,`e:complex`) THEN GEN_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

let HFORM_TAU_ONE = prove
 (`!N n c z k.
        squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
        c IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
        heegner_tau N n (SUC k) c z
        ==> heegner_tau N n 1 c z`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [SIMP_TAC[GSYM ONE]; ALL_TAC] THEN
  ASM_SMT_TAC[HEEGNER_TAU_LOWER]);;

let HFORM_EVEN = prove
 (`!N n c z (A:int) (r:int).
        squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
        Cx(real_of_int A) * z =
        Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2) - Cx(real_of_int r) /\
        heegner_tau N n 1 c z
        ==> ?j. r = &2 * j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[heegner_tau; lattice_pair_tau; EXP_1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:complex`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
         SUBST_ALL_TAC))))))) THEN
  MP_TAC(SPEC_ALL HFORM_CARRIER) THEN
  MP_TAC(SPEC_ALL HFORM_PP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t = Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2)` THEN
  ABBREV_TAC `O = conductor_order (imq_field N) n` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ideal_pow O (period_lattice (Cx(&2)) t) 1 = period_lattice (Cx(&2)) t`
  SUBST1_TAC THENL
   [REWRITE_TAC[num_CONV `1`; ideal_pow] THEN
    MATCH_MP_TAC IDEAL_PROD_CARRIER THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`O:complex ring`; `period_lattice (a * z) (a / Cx(&2))`]
   RING_IDEAL_IMP_SUBSET) THEN
  ASM_SIMP_TAC[SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `a / Cx(&2)`) THEN
  ASM_SIMP_TAC[PERIOD_LATTICE_BASIS] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`O:complex ring`; `period_lattice (Cx(&2)) t`;
    `period_lattice (a * z) (a / Cx(&2))`; `t:complex`; `a / Cx(&2)`]
   RING_MUL_IN_IDEAL_PROD) THEN
  ASM_SIMP_TAC[PERIOD_LATTICE_BASIS] THEN EXPAND_TAC "O" THEN
  REWRITE_TAC[IMQ_ORDER_CLAUSES; IN_PERIOD_LATTICE; lattice_point] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int` ASSUME_TAC)) THEN
  EXISTS_TAC `j:int` THEN CONV_TAC SYM_CONV THEN
  MP_TAC(SPECL [`z:complex`; `A:int`; `r:int`; `&2 * i:int`; `&2 * j:int`]
    HFORM_COORD) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
  UNDISCH_TAC
   `t * a / Cx(&2) = Cx(real_of_int i) * a * z + Cx(real_of_int j) * a` THEN
  UNDISCH_TAC `~(a = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The class of a point: for a form as in the statements, the root z         *)
(* represents (O_n, pp^k, c) exactly if the ideal A (Z z + Z) is in c: the   *)
(* ideal pp^k b of a point z is a (Z z + Z) for some a, and is in the class  *)
(* of A (Z z + Z).                                                           *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_TAU_FORM_CLASS = prove
 (`!N n k c z (A:int) (B:int) (C:int).
      squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
      c IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
      z IN upper_halfplane /\
      &0 < A /\ (&2 pow k) divides A /\
      (k = 0 \/ (B == -- &n) (mod &4)) /\
      (!d. d divides A /\ d divides B /\ d divides C ==> d divides &1) /\
      B pow 2 - &4 * A * C = --(&n pow 2 * &N) /\
      Cx(real_of_int A) * z pow 2 + Cx(real_of_int B) * z +
      Cx(real_of_int C) = Cx(&0)
      ==> (heegner_tau N n k c z <=>
           period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A)) IN c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL HFORM_POINT) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(real_of_int A) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[heegner_tau] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `b:complex->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    REWRITE_TAC[lattice_pair_tau] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `a:complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC
       (K ALL_TAC))))) THEN
    MP_TAC(ISPECL
     [`conductor_order (imq_field N) n`; `c:(complex->bool)->bool`;
      `period_lattice (a * z) a`] PICARD_CLASS_MEMBER) THEN
    ASM_SIMP_TAC[IMQ_ORDER_CLAUSES] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    MP_TAC(ISPECL
     [`conductor_order (imq_field N) n`; `period_lattice (a * z) a`]
     INVERTIBLE_IDEAL_IMP_NONZERO) THEN
    ASM_SIMP_TAC[IMQ_ORDER_CLAUSES] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IMQ_ORDER_IDEAL_CLASS; HFORM_ARITH] THEN
    EXISTS_TAC `Cx(real_of_int A) / a` THEN
    REWRITE_TAC[GSYM PERIOD_LATTICE_SCALE] THEN
    SUBGOAL_THEN
     `~(Cx(real_of_int A) / a = Cx(&0)) /\
      Cx(real_of_int A) / a * a * z = Cx(real_of_int A) * z /\
      Cx(real_of_int A) / a * a = Cx(real_of_int A)`
     (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY UNDISCH_TAC
     [`~(a = Cx(&0))`; `~(Cx(real_of_int A) = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ASM_SMT_TAC[lattice_pair_tau]]);;

(* ------------------------------------------------------------------------- *)
(* The dictionary: the points of level 2^k of the classes of the Picard      *)
(* group are the roots of the primitive forms of discriminant -n^2 N with    *)
(* A > 0, 2^k | A and, for k > 0, B = -n (mod 4). The form of a point is     *)
(* that of its invertible ideal a (Z z + Z).                                 *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_TAU_FORM = prove
 (`!N n k z.
      squarefree N /\ (N == 7) (mod 8) /\ ODD n /\ z IN upper_halfplane
      ==> ((?c. c IN group_carrier(picard_group(conductor_order (imq_field N)
                  n)) /\
                heegner_tau N n k c z) <=>
           ?(A:int) (B:int) (C:int).
              &0 < A /\ (&2 pow k) divides A /\
              (k = 0 \/ (B == -- &n) (mod &4)) /\
              (!d. d divides A /\ d divides B /\ d divides C
                   ==> d divides &1) /\
              B pow 2 - &4 * A * C = --(&n pow 2 * &N) /\
              Cx(real_of_int A) * z pow 2 + Cx(real_of_int B) * z +
              Cx(real_of_int C) = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HFORM_ARITH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `A:int` (X_CHOOSE_THEN `B:int`
     (X_CHOOSE_THEN `C:int` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
    MP_TAC(SPEC_ALL HFORM_INVERTIBLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL HFORM_POINT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC
     `ideal_class (conductor_order (imq_field N) n)
       (period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A)))` THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[IDEAL_CLASS_IN_PICARD_GROUP; IMQ_ORDER_CLAUSES];
      DISCH_TAC] THEN
    MP_TAC(SPECL
     [`N:num`; `n:num`; `k:num`;
      `ideal_class (conductor_order (imq_field N) n)
        (period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A)))`;
      `z:complex`; `A:int`; `B:int`; `C:int`] HEEGNER_TAU_FORM_CLASS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IDEAL_CLASS_REFL THEN ASM_REWRITE_TAC[IMQ_ORDER_CLAUSES]] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(complex->bool)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [heegner_tau]) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex->bool`
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[lattice_pair_tau] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `a:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC
     (K ALL_TAC))))) THEN
  MP_TAC(ISPECL
   [`conductor_order (imq_field N) n`; `c:(complex->bool)->bool`;
    `period_lattice (a * z) a`] PICARD_CLASS_MEMBER) THEN
  ASM_REWRITE_TAC[IMQ_ORDER_CLAUSES] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC_ALL IMQ_ORDER_INVERTIBLE_IDEAL_FORM) THEN
  ASM_REWRITE_TAC[INT_MUL_RNEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:int` (X_CHOOSE_THEN `B:int`
   (X_CHOOSE_THEN `C:int` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`A:int`; `B:int`; `C:int`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL HFORM_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `r:int`
    STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[HFORM_DIVIDES];
    ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `k':num` SUBST_ALL_TAC)
   (SPEC `k:num` num_CASES) THEN REWRITE_TAC[NOT_SUC] THEN
  MP_TAC(SPEC_ALL HFORM_EVEN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[HFORM_TAU_ONE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:int` SUBST_ALL_TAC) THEN
  REWRITE_TAC[int_congruent] THEN ASM_SMT_TAC[]);;
