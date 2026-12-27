(* ========================================================================= *)
(* Theta series of a weight on the triples of integers, Poisson summation    *)
(* for a periodic weight, and the finite Fourier transform of the weights    *)
(* of the twisted theta series of Tunnell's ternary form.                    *)
(*                                                                           *)
(* For a complex weight c on the triples of integers and z1, z2, z3 in the   *)
(* upper half-plane,                                                         *)
(*   ternary_theta c z1 z2 z3 = the sum over all (x,y,z) of                  *)
(*       c(x,y,z) exp(2 pi i x^2 z1) exp(2 pi i y^2 z2) exp(2 pi i z^2 z3),  *)
(* the sum of a family in the sense of Multivariate/family_sums.ml; the      *)
(* family is summable when c is bounded (TCU_SUMMABLE). The weight is        *)
(* periodic modulo N (ternary_periodic N c) if it depends on x, y, z modulo  *)
(* N only, and then                                                          *)
(*   ternary_fourier N c (s,t,u) = the sum over the residues x, y, z modulo  *)
(*       N of c(x,y,z) exp(2 pi i (s x + t y + u z) / N)                     *)
(* is its finite Fourier transform, again periodic modulo N                  *)
(* (TCU_FOURIER_PERIODIC).                                                   *)
(*                                                                           *)
(* The general theorems:                                                     *)
(*   TCU_THETA_CLASSES: for a weight periodic modulo N the series is the     *)
(*     sum, over the residues a, b, k modulo N, of c(a,b,k) times the        *)
(*     product of the theta series of the residue classes of a, b, k         *)
(*     (theta_class of Modular/theta_classes.ml) at z1, z2, z3.              *)
(*   TERNARY_THETA_INVERSION (Poisson summation): for a weight periodic      *)
(*     modulo N > 0 and w1, w2, w3 in the upper half-plane,                  *)
(*       ternary_theta c (-1/(4 w1)) (-1/(4 w2)) (-1/(4 w3)) =               *)
(*       sqrt(-2 i w1) sqrt(-2 i w2) sqrt(-2 i w3) / N^3 *                   *)
(*       ternary_theta (ternary_fourier N c) (w1/N^2) (w2/N^2) (w3/N^2),     *)
(*     with the principal square roots. It follows from the inversion        *)
(*     formula for the theta series of a residue class, applied to each of   *)
(*     the three variables.                                                  *)
(*   TERNARY_THETA_SERIES: for a bounded weight and a diagonal form          *)
(*     A1 x^2 + A2 y^2 + A3 z^2 with positive integer coefficients, if the   *)
(*     form takes on the support of the weight only values n(i) of an        *)
(*     injective sequence n, then ternary_theta c (A1 z) (A2 z) (A3 z) is    *)
(*     the sum of the series with the terms                                  *)
(*       (sum of c over the triples of value n(i)) * exp(2 pi i n(i) z)      *)
(*     (the terms of the family are grouped by the value of the form,        *)
(*     TCU_FAMILY_SUMS_FIBRES).                                              *)
(*   TCU_FOURIER_SHIFT_ZERO: if c(x + h1,y + h2,z + h3) = e c(x,y,z) for     *)
(*     all triples, then ternary_fourier N c (s,t,u) = 0 unless              *)
(*     e exp(2 pi i (s h1 + t h2 + u h3) / N) = 1 (the sums over a full      *)
(*     system of residues are invariant under translation,                   *)
(*     TCU_VSUM_BOX_SHIFT).                                                  *)
(*                                                                           *)
(* The cone weight. Q0(x,y,z) = 2 x^2 + y^2 + 8 z^2 is Tunnell's form        *)
(* (Congruent/tunnell.ml), B its bilinear form. For an odd prime p and a     *)
(* base vector w that is a cone vector modulo p,                             *)
(*   cone_weight p w v = cone_class p v w if v is a cone vector modulo p,    *)
(*                       and 0 otherwise;                                    *)
(* it depends on v modulo p only (TCU_CONE_WEIGHT_CONG). By the theorem      *)
(* CONE_FOURIER of Congruent/conefourier.ml its Fourier transform with       *)
(* respect to B vanishes at every vector that is not a cone vector           *)
(* (TCU_CONE_FOURIER). Hence                                                 *)
(*   TCU_FOURIER_CONE: for M prime to p and a weight c periodic modulo M,    *)
(*     ternary_fourier (p M) (c * cone_weight p w) (s,t,u) = 0 unless        *)
(*     (4 s,8 t,u) is a cone vector modulo p, that is, unless p divides      *)
(*     4 s^2 + 8 t^2 + u^2 and not all of s, t, u (the transform is          *)
(*     averaged over the translations by the multiples of 16 M m with        *)
(*     16 M m = 1 modulo p, which act on the residues modulo p as the        *)
(*     translations by all vectors).                                         *)
(*                                                                           *)
(* The weight of the twisted series. For j = 1 or 0, squarefree odd d and a  *)
(* base vector w that is a cone vector at every prime of d,                  *)
(*   tunnell_weight j d w (x,y,z) = [x even] [y odd] (-1)^(j z) *            *)
(*       the product over the primes p dividing d of cone_weight p w (x,y,z) *)
(* has the period 2 d (TCU_WEIGHT_PERIODIC). On the vectors with             *)
(* Q0(v) = d m, m = 1 (mod 8), it is cone_character d v w tunnell_sign v^j,  *)
(* the summand of the twisted sum (j = 1) and of the twisted count (j = 0)   *)
(* (TCU_WEIGHT_LEVEL); it vanishes unless Q0(v) = d (8 i + 1) for some i     *)
(* (TCU_WEIGHT_SUPPORT); and                                                 *)
(*   TCU_FOURIER_SUPPORT: for c prime to d and a weight g periodic modulo c, *)
(*     if the transform modulo c d of g times the product of the cone        *)
(*     weights is not 0 at (s,t,u), then d divides 4 s^2 + 8 t^2 + u^2,      *)
(*     and (s,t,u) is not (0,0,0) if d > 1.                                  *)
(*                                                                           *)
(* Sources: G. Shimura, On modular forms of half integral weight (Annals of  *)
(* Mathematics 97, 1973), section 2, for theta series with a periodic weight *)
(* and their transformation; H. Iwaniec, Topics in Classical Automorphic     *)
(* Forms, chapter 10; J. B. Tunnell, A classical Diophantine problem and     *)
(* modular forms of weight 3/2 (Inventiones mathematicae 72, 1983).          *)
(* ========================================================================= *)
(* Pruned for this repository: 56 of the 57 theorems of this file are kept.  *)

needs "Congruent/conefourier.ml";;
needs "Modular/theta_classes.ml";;
needs "Congruent/tunnelltheta.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Triples as elements of sets written with a pattern; the residues          *)
(* 0, ..., N - 1 as a finite set of integers; sums over them as sums over    *)
(* a numerical segment; the product of three finite sums; exchange of two    *)
(* finite summations in a sum of products.                                   *)
(* ------------------------------------------------------------------------- *)

let TCU_IN_TRIPLE = prove
 (`!P x y z. (x:A,y:B,z:C) IN {(x,y,z) | P x y z} <=> P x y z`,
  REWRITE_TAC[IN_ELIM_TRIPLE_THM]);;

let TCU_FINITE_RESIDUES = prove
 (`!N. FINITE {x:int | &0 <= x /\ x < &N}`,
  ASM_SMT_TAC[FINITE_SUBSET; FINITE_INT_ABS_LE]);;

let TCU_FINITE_BOX = prove
 (`!N. FINITE({x:int | &0 <= x /\ x < &N} CROSS
              {y:int | &0 <= y /\ y < &N} CROSS
              {z:int | &0 <= z /\ z < &N})`,
  SIMP_TAC[FINITE_CROSS; TCU_FINITE_RESIDUES]);;

let TCU_VSUM_RESIDUES_NUMSEG = prove
 (`!N (f:int->complex).
        ~(N = 0)
        ==> vsum {x:int | &0 <= x /\ x < &N} f = vsum (0..N-1) (\i. f(&i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:int | &0 <= x /\ x < &N} = IMAGE (\i. &i) (0..N-1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `x:int` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `num_of_int x` THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[]];
    SIMP_TAC[VSUM_IMAGE; FINITE_NUMSEG; INT_OF_NUM_EQ; o_DEF]]);;

let TCU_VSUM_MUL3 = prove
 (`!(s:A->bool) (t:B->bool) (u:C->bool) (f:A->complex) g h.
        FINITE s /\ FINITE t /\ FINITE u
        ==> vsum (s CROSS t CROSS u) (\(x,y,z). f x * g y * h z) =
            vsum s f * vsum t g * vsum u h`,
  ASM_SIMP_TAC[VSUM_CROSS; FINITE_CROSS; VSUM_COMPLEX_LMUL;
    VSUM_COMPLEX_RMUL]);;

let TCU_VSUM_FOURIER = prove
 (`!(b:A->bool) (c:A->complex) (e:A->A->complex) (t:A->complex) K.
        FINITE b
        ==> vsum b (\v. c v * K * vsum b (\k. e k v * t k)) =
            K * vsum b (\k. vsum b (\v. c v * e k v) * t k)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o rand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* The theta series of a weight on the triples of integers. The family of    *)
(* the products of three exponentials is the product of three summable       *)
(* families; a bounded factor preserves summability.                         *)
(* ------------------------------------------------------------------------- *)

let ternary_theta = new_definition
 `ternary_theta (c:int#int#int->complex) (z1:complex) (z2:complex)
                (z3:complex) =
        family_sum (:int#int#int)
          (\(x,y,z).
              c(x,y,z) *
              cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int x) pow 2 * z1) *
              cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int y) pow 2 * z2) *
              cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int z) pow 2 * z3))`;;

let TCU_FAMILY_SUMS_MUL3 = prove
 (`!(s1:A->bool) (s2:B->bool) (s3:C->bool)
    (f1:A->complex) (f2:B->complex) (f3:C->complex) l1 l2 l3.
        (f1 family_sums l1) s1 /\ (f2 family_sums l2) s2 /\
        (f3 family_sums l3) s3
        ==> ((\(x,y,z). f1 x * f2 y * f3 z) family_sums l1 * l2 * l3)
            (s1 CROSS s2 CROSS s3)`,
  MATCH_ACCEPT_TAC TTH_FAMILY_SUMS_3);;

let TCU_SUMMABLE_BOUNDED_MUL = prove
 (`!(s:A->bool) c (f:A->complex) B.
        family_summable s f /\ (!x. x IN s ==> norm(c x) <= B)
        ==> family_summable s (\x. c x * f x)`,
  MATCH_ACCEPT_TAC TTH_SUMMABLE_BOUNDED_MUL);;

let TCU_SUMMABLE = prove
 (`!c B z1 z2 z3.
        (!v. norm(c v) <= B) /\ &0 < Im z1 /\ &0 < Im z2 /\ &0 < Im z3
        ==> family_summable (:int#int#int)
              (\(x,y,z).
                  c(x,y,z) *
                  cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int x) pow 2 * z1) *
                  cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int y) pow 2 * z2) *
                  cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int z) pow 2 * z3))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(:int#int#int)`; `c:int#int#int->complex`;
    `\(x:int,y:int,z:int).
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int x) pow 2 * z1) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int y) pow 2 * z2) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int z) pow 2 * z3)`;
    `B:real`] TCU_SUMMABLE_BOUNDED_MUL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[family_summable] THEN
    EXISTS_TAC `jacobi_theta z1 * jacobi_theta z2 * jacobi_theta z3` THEN
    ASM_SIMP_TAC[GSYM CROSS_UNIV; TCU_FAMILY_SUMS_MUL3;
      FAMILY_SUMS_JACOBI_THETA];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Periodic weights. A periodic weight is bounded, and its theta series is   *)
(* the combination of the products of three theta series of residue          *)
(* classes with the values of the weight on the residues as coefficients     *)
(* (FAMILY_SUMS_THETA_CLASSES_3 of Congruent/tunnelltheta.ml, with the sums  *)
(* over 0, ..., N - 1 written as one sum over the box of the residues).      *)
(* ------------------------------------------------------------------------- *)

let ternary_periodic = new_definition
 `ternary_periodic (N:num) (c:int#int#int->complex) <=>
        !x y z x' y' z'.
            (x == x') (mod &N) /\ (y == y') (mod &N) /\ (z == z') (mod &N)
            ==> c(x,y,z) = c(x',y',z')`;;

let TCU_REM_IN_RESIDUES = prove
 (`!N x. ~(N = 0) ==> &0 <= x rem &N /\ x rem &N < &N /\
                      (x rem &N == x) (mod &N)`,
  ASM_SMT_TAC[INT_REM_EQ; INT_REM_REM]);;

let TCU_PERIODIC_BOUNDED = prove
 (`!N c. ~(N = 0) /\ ternary_periodic N c ==> ?B. !v. norm(c v) <= B`,
  REWRITE_TAC[ternary_periodic] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC
   `IMAGE (c:int#int#int->complex)
          ({x:int | &0 <= x /\ x < &N} CROSS
           {y:int | &0 <= y /\ y < &N} CROSS
           {z:int | &0 <= z /\ z < &N})` FINITE_IMP_BOUNDED) THEN
  SIMP_TAC[FINITE_IMAGE; TCU_FINITE_BOX; bounded; FORALL_IN_IMAGE;
           FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `z:int`] THEN
  SUBGOAL_THEN
   `(c:int#int#int->complex) (x,y,z) = c(x rem &N,y rem &N,z rem &N)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ONCE_REWRITE_TAC[INT_CONG_SYM] THEN
    ASM_SIMP_TAC[TCU_REM_IN_RESIDUES];
    ASM_SIMP_TAC[TCU_REM_IN_RESIDUES]]);;

let TCU_THETA_CLASSES = prove
 (`!N c z1 z2 z3.
        ~(N = 0) /\ ternary_periodic N c /\
        &0 < Im z1 /\ &0 < Im z2 /\ &0 < Im z3
        ==> ternary_theta c z1 z2 z3 =
            vsum ({x:int | &0 <= x /\ x < &N} CROSS
                  {y:int | &0 <= y /\ y < &N} CROSS
                  {z:int | &0 <= z /\ z < &N})
                 (\(a,b,k). c(a,b,k) * theta_class N a z1 *
                            theta_class N b z2 * theta_class N k z3)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ternary_theta] THEN
  MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  ASM_SIMP_TAC[VSUM_CROSS; FINITE_CROSS; TCU_FINITE_RESIDUES;
    TCU_VSUM_RESIDUES_NUMSEG] THEN
  MATCH_MP_TAC FAMILY_SUMS_THETA_CLASSES_3 THEN
  ASM_REWRITE_TAC[GSYM ternary_periodic]);;

(* ------------------------------------------------------------------------- *)
(* The finite Fourier transform of a periodic weight, and Poisson            *)
(* summation: the inversion formula for the theta series of a residue        *)
(* class, in each of the three variables.                                    *)
(* ------------------------------------------------------------------------- *)

let ternary_fourier = new_definition
 `ternary_fourier (N:num) (c:int#int#int->complex) (s:int,t:int,u:int) =
        vsum ({x:int | &0 <= x /\ x < &N} CROSS
              {y:int | &0 <= y /\ y < &N} CROSS
              {z:int | &0 <= z /\ z < &N})
             (\(x,y,z).
                 c(x,y,z) *
                 cexp(Cx(&2) * Cx pi * ii *
                      Cx(real_of_int(s * x)) / Cx(&N)) *
                 cexp(Cx(&2) * Cx pi * ii *
                      Cx(real_of_int(t * y)) / Cx(&N)) *
                 cexp(Cx(&2) * Cx pi * ii *
                      Cx(real_of_int(u * z)) / Cx(&N)))`;;

let TCU_FOURIER_PERIODIC = prove
 (`!N c. ternary_periodic N (ternary_fourier N c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ternary_periodic; ternary_fourier] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `k:int`] THEN DISCH_TAC THEN
  AP_TERM_TAC THEN BINOP_TAC THENL [ALL_TAC; BINOP_TAC] THEN
  MATCH_MP_TAC CEXP_2PI_II_INT_CONG THEN
  ASM_SIMP_TAC[INT_CONG_RMUL]);;

let TCU_THETA_CLASS_INVERSION = prove
 (`!N r z. ~(N = 0) /\ &0 < Im z
           ==> theta_class N r (--inv(Cx(&4) * z)) =
               csqrt(--(Cx(&2) * ii * z)) / Cx(&N) *
               vsum {s:int | &0 <= s /\ s < &N}
                    (\s. cexp(Cx(&2) * Cx pi * ii *
                              Cx(real_of_int(s * r)) / Cx(&N)) *
                         theta_class N s (z / Cx(&N) pow 2))`,
  SIMP_TAC[TCU_VSUM_RESIDUES_NUMSEG; THETA_CLASS_INVERSION]);;

let TCU_THETA_CLASS_INVERSION3 = prove
 (`!N a b k w1 w2 w3.
        ~(N = 0) /\ &0 < Im w1 /\ &0 < Im w2 /\ &0 < Im w3
        ==> theta_class N a (--inv(Cx(&4) * w1)) *
            theta_class N b (--inv(Cx(&4) * w2)) *
            theta_class N k (--inv(Cx(&4) * w3)) =
            (csqrt(--(Cx(&2) * ii * w1)) * csqrt(--(Cx(&2) * ii * w2)) *
             csqrt(--(Cx(&2) * ii * w3)) / Cx(&N) pow 3) *
            vsum ({x:int | &0 <= x /\ x < &N} CROSS
                  {y:int | &0 <= y /\ y < &N} CROSS
                  {z:int | &0 <= z /\ z < &N})
                 (\(s,t,u).
                     (cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(s * a)) / Cx(&N)) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(t * b)) / Cx(&N)) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(u * k)) / Cx(&N))) *
                     theta_class N s (w1 / Cx(&N) pow 2) *
                     theta_class N t (w2 / Cx(&N) pow 2) *
                     theta_class N u (w3 / Cx(&N) pow 2))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TCU_THETA_CLASS_INVERSION] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(n = Cx(&0)) /\ s1 * s2 * s3 = s
    ==> (c1 / n * s1) * (c2 / n * s2) * (c3 / n * s3) =
        (c1 * c2 * c3 / n pow 3) * s`) THEN
  ASM_SIMP_TAC[CX_INJ; REAL_OF_NUM_EQ; GSYM TCU_VSUM_MUL3;
    TCU_FINITE_RESIDUES] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_MUL_AC]);;

let TCU_IM_NEG_INV = prove
 (`!w. &0 < Im w ==> &0 < Im(--inv(Cx(&4) * w))`,
  REWRITE_TAC[IM_NEG; REAL_NEG_GT0; IM_COMPLEX_INV_LT_0; IM_MUL_CX] THEN
  REAL_ARITH_TAC);;

let TCU_IM_DIV_POW = prove
 (`!N w. ~(N = 0) /\ &0 < Im w ==> &0 < Im(w / Cx(&N) pow 2)`,
  ASM_SMT_TAC[CX_POW; IM_DIV_CX; REAL_LT_DIV; REAL_POW_LT]);;

let TERNARY_THETA_INVERSION = prove
 (`!N c w1 w2 w3.
        ~(N = 0) /\ ternary_periodic N c /\
        &0 < Im w1 /\ &0 < Im w2 /\ &0 < Im w3
        ==> ternary_theta c (--inv(Cx(&4) * w1)) (--inv(Cx(&4) * w2))
                            (--inv(Cx(&4) * w3)) =
            (csqrt(--(Cx(&2) * ii * w1)) * csqrt(--(Cx(&2) * ii * w2)) *
             csqrt(--(Cx(&2) * ii * w3)) / Cx(&N) pow 3) *
            ternary_theta (ternary_fourier N c)
                          (w1 / Cx(&N) pow 2) (w2 / Cx(&N) pow 2)
                          (w3 / Cx(&N) pow 2)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TCU_THETA_CLASSES; TCU_IM_NEG_INV] THEN
  ASM_SIMP_TAC[TCU_THETA_CLASSES; TCU_IM_DIV_POW; TCU_FOURIER_PERIODIC] THEN
  MP_TAC(ISPECL
   [`{x:int | &0 <= x /\ x < &N} CROSS
     {y:int | &0 <= y /\ y < &N} CROSS
     {z:int | &0 <= z /\ z < &N}`;
    `c:int#int#int->complex`;
    `\(s:int,t:int,u:int) (a:int,b:int,k:int).
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(s * a)) / Cx(&N)) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(t * b)) / Cx(&N)) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(u * k)) / Cx(&N))`;
    `\(s:int,t:int,u:int).
        theta_class N s (w1 / Cx(&N) pow 2) *
        theta_class N t (w2 / Cx(&N) pow 2) *
        theta_class N u (w3 / Cx(&N) pow 2)`;
    `csqrt(--(Cx(&2) * ii * w1)) * csqrt(--(Cx(&2) * ii * w2)) *
     csqrt(--(Cx(&2) * ii * w3)) / Cx(&N) pow 3`] TCU_VSUM_FOURIER) THEN
  REWRITE_TAC[TCU_FINITE_BOX] THEN
  MATCH_MP_TAC(MESON[]
   `(a:complex) = a' /\ b = b' ==> a' = b' ==> a = b`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `k:int`] THEN STRIP_TAC THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[TCU_THETA_CLASS_INVERSION3] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM];
    AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; ternary_fourier] THEN
    REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The theta series of a diagonal form as a series in exp(2 pi i z): the     *)
(* terms of a summable family are grouped by the fibres of a map into the    *)
(* natural numbers, here the value of the form.                              *)
(* ------------------------------------------------------------------------- *)

let TCU_FAMILY_SUMS_FIBRES = prove
 (`!(f:A->complex) (q:A->num) (n:num->num).
        family_summable (:A) f /\
        (!m. FINITE {x | q x = m}) /\
        (!i j. n i = n j ==> i = j) /\
        (!x. ~(f x = Cx(&0)) ==> ?i. q x = n i)
        ==> ((\i. vsum {x | q x = n i} f) sums family_sum (:A) f) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:A->num`; `(:A)`; `(:num)`; `f:A->complex`]
    FAMILY_SUMS_PARTITION) THEN
  ASM_SIMP_TAC[IN_UNIV; FAMILY_SUM_FINITE] THEN
  MP_TAC(ISPECL
   [`(:num)`; `IMAGE (n:num->num) (:num)`;
    `\m. vsum {x | (q:A->num) x = m} (f:A->complex)`;
    `family_sum (:A) (f:A->complex)`] FAMILY_SUMS_SUPERSET) THEN
  ASM_SMT_TAC[IN_IMAGE; VSUM_EQ_0; COMPLEX_VEC_0; FAMILY_SUMS_REINDEX;
    FAMILY_SUMS_SERIES; o_DEF; FROM_0]);;

let TCU_CEXP_FORM = prove
 (`!A1 A2 A3 x y t z.
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int x) pow 2 * Cx(&A1) * z) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int y) pow 2 * Cx(&A2) * z) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int t) pow 2 * Cx(&A3) * z) =
        cexp(Cx(&2) * Cx pi * ii *
             Cx(real_of_int(&A1 * x pow 2 + &A2 * y pow 2 + &A3 * t pow 2)) *
             z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_pow_th; int_of_num_th;
              CX_ADD; CX_MUL; CX_POW] THEN
  CONV_TAC COMPLEX_RING);;

let TCU_FINITE_FORM = prove
 (`!A1 A2 A3 m.
        ~(A1 = 0) /\ ~(A2 = 0) /\ ~(A3 = 0)
        ==> FINITE {(x:int,y:int,t:int) |
                    &A1 * x pow 2 + &A2 * y pow 2 + &A3 * t pow 2 = &m}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{x:int | abs x <= &m} CROSS {y:int | abs y <= &m} CROSS
    {t:int | abs t <= &m}` THEN
  SIMP_TAC[FINITE_CROSS; FINITE_INT_ABS_LE; SUBSET; FORALL_PAIR_THM;
    TCU_IN_TRIPLE; IN_CROSS; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `t:int`] THEN DISCH_TAC THEN
  MP_TAC(SPEC `x:int` INT_ABS_LE_POW_2) THEN
  MP_TAC(SPEC `y:int` INT_ABS_LE_POW_2) THEN
  MP_TAC(SPEC `t:int` INT_ABS_LE_POW_2) THEN
  SUBGOAL_THEN
   `&0 <= (&A1 - &1) * (x:int) pow 2 /\
    &0 <= (&A2 - &1) * (y:int) pow 2 /\
    &0 <= (&A3 - &1) * (t:int) pow 2 /\
    &0 <= x pow 2 /\ &0 <= y pow 2 /\ &0 <= t pow 2`
  MP_TAC THENL
   [REWRITE_TAC[INT_LE_POW_2] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC INT_LE_MUL THEN
    REWRITE_TAC[INT_LE_POW_2; INT_SUB_LE; INT_OF_NUM_LE] THEN
    ASM_ARITH_TAC;
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC]);;

let TERNARY_THETA_SERIES = prove
 (`!A1 A2 A3 c n z.
        ~(A1 = 0) /\ ~(A2 = 0) /\ ~(A3 = 0) /\
        (?B. !v. norm(c v) <= B) /\ &0 < Im z /\
        (!i j. n i = n j ==> i = j) /\
        (!x y t. ~(c(x,y,t) = Cx(&0))
                 ==> ?i. &A1 * x pow 2 + &A2 * y pow 2 + &A3 * t pow 2 =
                         &(n i))
        ==> ((\i. vsum {(x:int,y:int,t:int) |
                        &A1 * x pow 2 + &A2 * y pow 2 + &A3 * t pow 2 =
                        &(n i)} c *
                  cexp(Cx(&2) * Cx pi * ii * Cx(&(n i)) * z))
             sums ternary_theta c (Cx(&A1) * z) (Cx(&A2) * z)
                                  (Cx(&A3) * z)) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\(x:int,y:int,t:int).
        (c:int#int#int->complex)(x,y,t) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int x) pow 2 * Cx(&A1) * z) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int y) pow 2 * Cx(&A2) * z) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int t) pow 2 * Cx(&A3) * z)`;
    `\(x:int,y:int,t:int).
        num_of_int(&A1 * x pow 2 + &A2 * y pow 2 + &A3 * t pow 2)`;
    `n:num->num`] TCU_FAMILY_SUMS_FIBRES) THEN
  ASM_REWRITE_TAC[GSYM ternary_theta] THEN
  SUBGOAL_THEN
   `!m. {v | (\(x:int,y:int,t:int).
               num_of_int(&A1 * x pow 2 + &A2 * y pow 2 + &A3 * t pow 2)) v =
             m} =
        {(x:int,y:int,t:int) |
         &A1 * x pow 2 + &A2 * y pow 2 + &A3 * t pow 2 = &m}`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; TCU_IN_TRIPLE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[INT_LE_MUL; INT_LE_POW_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TCU_FINITE_FORM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL
       [`c:int#int#int->complex`; `B:real`; `Cx(&A1) * z`; `Cx(&A2) * z`;
        `Cx(&A3) * z`] TCU_SUMMABLE) THEN
      ASM_SIMP_TAC[IM_MUL_CX; REAL_LT_MUL; REAL_OF_NUM_LT; LT_NZ];
      REWRITE_TAC[FORALL_PAIR_THM; COMPLEX_ENTIRE; DE_MORGAN_THM] THEN
      ASM_SMT_TAC[]];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; TCU_FINITE_FORM] THEN
    MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; TCU_IN_TRIPLE] THEN
    ASM_SMT_TAC[TCU_CEXP_FORM]]);;

(* ------------------------------------------------------------------------- *)
(* Translations. A sum over the residues modulo N of a function of period N  *)
(* in three variables is invariant under translation of the argument. So a   *)
(* weight that is multiplied by e under a translation by h has a Fourier     *)
(* transform supported where e exp(2 pi i k.h / N) = 1.                      *)
(* ------------------------------------------------------------------------- *)

let TCU_VSUM_BOX_SHIFT = prove
 (`!N g h1 h2 h3.
        ~(N = 0) /\ ternary_periodic N g
        ==> vsum ({x:int | &0 <= x /\ x < &N} CROSS
                  {y:int | &0 <= y /\ y < &N} CROSS
                  {z:int | &0 <= z /\ z < &N})
                 (\(x,y,z). g(x + h1,y + h2,z + h3)) =
            vsum ({x:int | &0 <= x /\ x < &N} CROSS
                  {y:int | &0 <= y /\ y < &N} CROSS
                  {z:int | &0 <= z /\ z < &N}) g`,
  REWRITE_TAC[ternary_periodic] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC
   [`\(x:int,y:int,z:int).
        (x + h1) rem &N,(y + h2) rem &N,(z + h3) rem &N`;
    `\(x:int,y:int,z:int).
        (x - h1) rem &N,(y - h2) rem &N,(z - h3) rem &N`] THEN
  SUBGOAL_THEN
   `!a h:int. &0 <= a /\ a < &N
              ==> ((a - h) rem &N + h) rem &N = a /\
                  ((a + h) rem &N - h) rem &N = a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MESON[INT_REM_EQ; INT_REM_LT]
     `(b == a) (mod n) /\ &0 <= a /\ a < n ==> b rem n = a`) THEN
    ASM_REWRITE_TAC[] THENL
     [MP_TAC(SPECL [`a - h:int`; `&N:int`] INT_REM_MOD_SELF);
      MP_TAC(SPECL [`a + h:int`; `&N:int`] INT_REM_MOD_SELF)] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
    TCU_REM_IN_RESIDUES] THEN
  ASM_SMT_TAC[INT_REM_MOD_SELF]);;

let TCU_CEXP_ADD = prove
 (`!N a b. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(a + b)) / Cx(&N)) =
           cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int a) / Cx(&N)) *
           cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int b) / Cx(&N))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM CEXP_ADD; int_add_th; CX_ADD] THEN
  AP_TERM_TAC THEN REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let TCU_FOURIER_TERM_PERIODIC = prove
 (`!N c s t u.
        ternary_periodic N c
        ==> ternary_periodic N
              (\(x,y,z).
                  c(x,y,z) *
                  cexp(Cx(&2) * Cx pi * ii *
                       Cx(real_of_int(s * x)) / Cx(&N)) *
                  cexp(Cx(&2) * Cx pi * ii *
                       Cx(real_of_int(t * y)) / Cx(&N)) *
                  cexp(Cx(&2) * Cx pi * ii *
                       Cx(real_of_int(u * z)) / Cx(&N)))`,
  REWRITE_TAC[ternary_periodic] THEN REPEAT STRIP_TAC THEN
  BINOP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  BINOP_TAC THENL [ALL_TAC; BINOP_TAC] THEN
  MATCH_MP_TAC CEXP_2PI_II_INT_CONG THEN ASM_SIMP_TAC[INT_CONG_LMUL]);;

let TCU_FOURIER_SHIFT = prove
 (`!N c h1 h2 h3 e s t u.
        ~(N = 0) /\ ternary_periodic N c /\
        (!x y z. c(x + h1,y + h2,z + h3) = e * c(x,y,z))
        ==> ternary_fourier N c (s,t,u) =
            (e * cexp(Cx(&2) * Cx pi * ii *
                      Cx(real_of_int(s * h1 + t * h2 + u * h3)) / Cx(&N))) *
            ternary_fourier N c (s,t,u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ternary_fourier] THEN
  MP_TAC(ISPECL
   [`N:num`;
    `\(x:int,y:int,z:int).
        (c:int#int#int->complex)(x,y,z) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(s * x)) / Cx(&N)) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(t * y)) / Cx(&N)) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(u * z)) / Cx(&N))`;
    `h1:int`; `h2:int`; `h3:int`] TCU_VSUM_BOX_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TCU_FOURIER_TERM_PERIODIC];
    REWRITE_TAC[]] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; TCU_FINITE_BOX] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_ADD_LDISTRIB; TCU_CEXP_ADD] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let TCU_FOURIER_SHIFT_ZERO = prove
 (`!N c h1 h2 h3 e s t u.
        ~(N = 0) /\ ternary_periodic N c /\
        (!x y z. c(x + h1,y + h2,z + h3) = e * c(x,y,z)) /\
        ~(e * cexp(Cx(&2) * Cx pi * ii *
                   Cx(real_of_int(s * h1 + t * h2 + u * h3)) / Cx(&N)) =
          Cx(&1))
        ==> ternary_fourier N c (s,t,u) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TCU_FOURIER_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The cone weight modulo an odd prime: the class of a cone vector with      *)
(* respect to the base vector, extended by 0. It is periodic modulo p;       *)
(* scaling a vector by a unit modulo p preserves the cone; and the           *)
(* Fourier transform of the weight with respect to the bilinear form of      *)
(* Q0 vanishes off the cone.                                                 *)
(* ------------------------------------------------------------------------- *)

let cone_weight = new_definition
 `cone_weight (p:num) (w:int#int#int) (v:int#int#int) =
        if cone_vector p v then cone_class p v w else &0`;;

let TCU_CONE_WEIGHT_CONG = prove
 (`!p w x y z x' y' z'.
        prime p /\ ~(p = 2) /\
        (x == x') (mod &p) /\ (y == y') (mod &p) /\ (z == z') (mod &p)
        ==> cone_weight p w (x,y,z) = cone_weight p w (x',y',z')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cone_weight] THEN
  MP_TAC(SPEC_ALL CFR_CONE_VECTOR_CONG) THEN
  ASM_SMT_TAC[CONE_CLASS_CONG]);;

let TCU_CONE_FOURIER = prove
 (`!p u w.
        prime p /\ ~(p = 2) /\ cone_vector p w /\ ~(cone_vector p u)
        ==> vsum ({x:int | &0 <= x /\ x < &p} CROSS
                  {y:int | &0 <= y /\ y < &p} CROSS
                  {z:int | &0 <= z /\ z < &p})
                 (\v. Cx(real_of_int(cone_weight p w v)) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(tunnell_b0 u v)) / Cx(&p))) =
            Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL CONE_FOURIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `{(x:int,y:int,z:int) |
       &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\ &0 <= z /\ z < &p /\
       cone_vector p (x,y,z)} =
    {v | v IN {x:int | &0 <= x /\ x < &p} CROSS
              {y:int | &0 <= y /\ y < &p} CROSS
              {z:int | &0 <= z /\ z < &p} /\
         cone_vector p v}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; TCU_IN_TRIPLE; IN_ELIM_THM;
                IN_CROSS; CONJ_ACI];
    REWRITE_TAC[VSUM_RESTRICT_SET] THEN ASM_SMT_TAC[VSUM_EQ; cone_weight;
      COMPLEX_MUL_LZERO; COMPLEX_VEC_0]]);;

(* ------------------------------------------------------------------------- *)
(* The transform modulo p M of a weight of period M times the cone weight    *)
(* modulo p vanishes at (s,t,u) unless (4 s,8 t,u) is a cone vector.         *)
(* ------------------------------------------------------------------------- *)

let TCU_VSUM_SWAP_ZERO = prove
 (`!(s:A->bool) (t:B->bool) (h:B->complex) (f:A->B->complex).
        FINITE s /\ FINITE t /\
        (!y. y IN t ==> vsum s (\x. f x y) = Cx(&0))
        ==> vsum s (\x. vsum t (\y. h y * f x y)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
  ASM_SIMP_TAC[COMPLEX_VEC_0; VSUM_EQ_0; VSUM_COMPLEX_LMUL;
    COMPLEX_MUL_RZERO]);;

let TCU_CEXP_SHIFT = prove
 (`!p M s x m a.
        ~(p = 0) /\ ~(M = 0)
        ==> cexp(Cx(&2) * Cx pi * ii *
                 Cx(real_of_int(s * (x + &16 * &M * m * a))) /
                 Cx(&(p * M))) =
            cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(s * x)) /
                 Cx(&(p * M))) *
            cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&16 * m * s * a)) /
                 Cx(&p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; CX_ADD; CX_MUL;
              GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `~(Cx(&p) = Cx(&0)) /\ ~(Cx(&M) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

let TCU_B0_ADD = prove
 (`!u a b k x y z.
        tunnell_b0 u (a + x,b + y,k + z) =
        tunnell_b0 u (a,b,k) + tunnell_b0 u (x,y,z)`,
  REWRITE_TAC[FORALL_PAIR_THM; tunnell_b0] THEN INT_ARITH_TAC);;

let TCU_B0_CONG = prove
 (`!p u x y z x' y' z'.
        (x == x') (mod &p) /\ (y == y') (mod &p) /\ (z == z') (mod &p)
        ==> (tunnell_b0 u (x,y,z) == tunnell_b0 u (x',y',z')) (mod &p)`,
  REWRITE_TAC[FORALL_PAIR_THM; tunnell_b0] THEN CONV_TAC INTEGER_RULE);;

let TCU_WEIGHT_PERIODIC_MUL = prove
 (`!p M c w.
        prime p /\ ~(p = 2) /\ ternary_periodic M c
        ==> ternary_periodic (p * M)
              (\v. c v * Cx(real_of_int(cone_weight p w v)))`,
  REWRITE_TAC[ternary_periodic; GSYM INT_OF_NUM_MUL] THEN
  REPEAT STRIP_TAC THEN BINOP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC;
    AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC TCU_CONE_WEIGHT_CONG THEN
    ASM_REWRITE_TAC[]] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  CONV_TAC INTEGER_RULE);;

let TCU_FOURIER_CONE = prove
 (`!p M c w s t u.
        prime p /\ ~(p = 2) /\ ~(M = 0) /\ coprime(p,M) /\
        cone_vector p w /\ ternary_periodic M c /\
        ~(cone_vector p (&4 * s,&8 * t,u))
        ==> ternary_fourier (p * M)
              (\v. c v * Cx(real_of_int(cone_weight p w v))) (s,t,u) =
            Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p * M = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `?m:int. ((&16 * &M) * m == &1) (mod &p)`
   (X_CHOOSE_TAC `m:int`)
  THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `coprime(a:int,p) ==> ?m. (a * m == &1) (mod p)`) THEN
    ASM_SMT_TAC[TNL_COPRIME_PRIME; TNL_ODD_PRIME_DIVIDES; num_divides;
      PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&p divides (m:int))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(&p:int) divides &1` MP_TAC THENL
     [POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
      REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
      ASM_MESON_TAC[PRIME_1]];
    ALL_TAC] THEN
  ABBREV_TAC `u' = (&4 * m * s:int,&8 * m * t:int,m * u:int)` THEN
  SUBGOAL_THEN `~(cone_vector p u')` ASSUME_TAC THENL
   [EXPAND_TAC "u'" THEN
    REWRITE_TAC[INT_ARITH
     `&4 * m * s:int = m * &4 * s /\ &8 * m * t = m * &8 * t`] THEN
    ASM_SIMP_TAC[CFR_CONE_VECTOR_SCALE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y z.
        vsum ({x:int | &0 <= x /\ x < &p} CROSS
              {y:int | &0 <= y /\ y < &p} CROSS
              {z:int | &0 <= z /\ z < &p})
             (\(a,b,k).
                 Cx(real_of_int(cone_weight p w (a + x,b + y,k + z))) *
                 cexp(Cx(&2) * Cx pi * ii *
                      Cx(real_of_int(tunnell_b0 u' (a,b,k))) / Cx(&p))) =
        Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL
     [`p:num`;
      `\v:int#int#int.
          Cx(real_of_int(cone_weight p w v)) *
          cexp(Cx(&2) * Cx pi * ii *
               Cx(real_of_int(tunnell_b0 u' v)) / Cx(&p))`;
      `x:int`; `y:int`; `z:int`] TCU_VSUM_BOX_SHIFT) THEN
    ASM_SIMP_TAC[TCU_CONE_FOURIER] THEN ANTS_TAC THENL
     [REWRITE_TAC[ternary_periodic] THEN REPEAT STRIP_TAC THEN
      BINOP_TAC THENL
       [AP_TERM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC TCU_CONE_WEIGHT_CONG THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC CEXP_2PI_II_INT_CONG THEN
        MATCH_MP_TAC TCU_B0_CONG THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC(SPEC
       `cexp(Cx(&2) * Cx pi * ii *
             Cx(real_of_int(tunnell_b0 u' (x,y,z))) / Cx(&p))`
       (COMPLEX_RING
        `!e. a = b * e /\ ~(e = Cx(&0))
             ==> a = Cx(&0) ==> b = Cx(&0)`)) THEN
      SIMP_TAC[CEXP_NZ; GSYM VSUM_COMPLEX_RMUL; TCU_FINITE_BOX] THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[TCU_B0_ADD; TCU_CEXP_ADD] THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{x:int | &0 <= x /\ x < &p} CROSS
     {y:int | &0 <= y /\ y < &p} CROSS
     {z:int | &0 <= z /\ z < &p}`;
    `{x:int | &0 <= x /\ x < &(p * M)} CROSS
     {y:int | &0 <= y /\ y < &(p * M)} CROSS
     {z:int | &0 <= z /\ z < &(p * M)}`;
    `\(x:int,y:int,z:int).
        (c:int#int#int->complex)(x,y,z) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(s * x)) / Cx(&(p * M))) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(t * y)) / Cx(&(p * M))) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(u * z)) / Cx(&(p * M)))`;
    `\(a:int,b:int,k:int) (x:int,y:int,z:int).
        Cx(real_of_int(cone_weight p w (a + x,b + y,k + z))) *
        cexp(Cx(&2) * Cx pi * ii *
             Cx(real_of_int(tunnell_b0 u' (a,b,k))) / Cx(&p))`]
   TCU_VSUM_SWAP_ZERO) THEN
  REWRITE_TAC[TCU_FINITE_BOX] THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `z:int`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:int`; `y:int`; `z:int`]) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[]
   `s = Cx(&0) ==> !s'. s' = s ==> s' = Cx(&0)`)) THEN
  DISCH_THEN(MP_TAC o SPEC
   `vsum ({x:int | &0 <= x /\ x < &p} CROSS
          {y:int | &0 <= y /\ y < &p} CROSS
          {z:int | &0 <= z /\ z < &p})
         (\v:int#int#int.
            ternary_fourier (p * M)
              (\v. c v * Cx(real_of_int(cone_weight p w v))) (s,t,u))`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `k:int`] THEN DISCH_TAC THEN
    REWRITE_TAC[ternary_fourier] THEN
    MP_TAC(ISPECL
     [`(p:num) * M`; `\v. c v * Cx(real_of_int(cone_weight p w v))`;
      `s:int`; `t:int`; `u:int`] TCU_FOURIER_TERM_PERIODIC) THEN
    ASM_SIMP_TAC[TCU_WEIGHT_PERIODIC_MUL] THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(fun nz ->
      MP_TAC(SPECL
       [`&16 * &M * m * a:int`; `&16 * &M * m * b:int`;
        `&16 * &M * m * k:int`]
       (MATCH_MP TCU_VSUM_BOX_SHIFT (CONJ nz th))))) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `z:int`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(c:int#int#int->complex)
        (x + &16 * &M * m * a,y + &16 * &M * m * b,z + &16 * &M * m * k) =
      c(x,y,z)`
    SUBST1_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ternary_periodic]) THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `cone_weight p w
        (x + &16 * &M * m * a,y + &16 * &M * m * b,z + &16 * &M * m * k) =
      cone_weight p w (a + x,b + y,k + z)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC TCU_CONE_WEIGHT_CONG THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `((&16 * &M) * (m:int) == &1) (mod &p)` THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    ASM_SIMP_TAC[TCU_CEXP_SHIFT] THEN EXPAND_TAC "u'" THEN
    REWRITE_TAC[tunnell_b0; INT_ARITH `&4 * (&4 * m * s) * a + &2 * (&8 * m *
      t) * b + &16 * (m * u) * k:int = &16 * m * s * a + &16 * m * t * b + &16
      * m * u * k`; TCU_CEXP_ADD] THEN REWRITE_TAC[COMPLEX_MUL_AC];
    SIMP_TAC[VSUM_CONST; TCU_FINITE_BOX; COMPLEX_CMUL; COMPLEX_ENTIRE;
             CX_INJ; REAL_OF_NUM_EQ; CARD_EQ_0; CROSS_EQ_EMPTY] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; NOT_FORALL_THM] THEN
    EXISTS_TAC `&0:int` THEN
    ASM_REWRITE_TAC[INT_LE_REFL; INT_OF_NUM_LT; LT_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* Roots of unity: exp(2 pi i a / N) = 1 iff N divides a, and                *)
(* -exp(2 pi i a / (2 N)) = 1 iff a = N (mod 2 N). The square root of a      *)
(* positive multiple; squares of odd integers; integer sums as complex       *)
(* sums.                                                                     *)
(* ------------------------------------------------------------------------- *)

let TCU_CEXP_EQ_1 = prove
 (`!N a. ~(N = 0)
         ==> (cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int a) / Cx(&N)) =
              Cx(&1) <=>
              (a == &0) (mod &N))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `Cx(&2) * Cx pi * ii * Cx(real_of_int a) / Cx(&N) =
    ii * Cx(&2 * (real_of_int a / &N) * pi)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL; CX_DIV] THEN
    SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  SIMP_TAC[CEXP_EQ_1; RE_MUL_II; IM_MUL_II; RE_CX; IM_CX; REAL_NEG_0;
    REAL_EQ_MUL_LCANCEL; REAL_EQ_MUL_RCANCEL; PI_NZ; REAL_OF_NUM_EQ;
    ARITH_EQ] THEN
  SUBGOAL_THEN `~(&N = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[INT_CONG_0_DIVIDES; int_divides] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `int_of_real n` THEN
    ASM_SIMP_TAC[int_eq; int_mul_th; int_of_num_th; REAL_OF_INT_OF_REAL] THEN
    UNDISCH_TAC `real_of_int a / &N = n` THEN
    UNDISCH_TAC `~(&N = &0)` THEN CONV_TAC REAL_FIELD;
    DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST1_TAC) THEN
    EXISTS_TAC `real_of_int k` THEN
    REWRITE_TAC[INTEGER_REAL_OF_INT; int_mul_th; int_of_num_th] THEN
    UNDISCH_TAC `~(&N = &0)` THEN CONV_TAC REAL_FIELD]);;

let TCU_CEXP_EQ_NEG1 = prove
 (`!N a. ~(N = 0)
         ==> (--cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int a) /
                     Cx(&(2 * N))) = Cx(&1) <=>
              (a == &N) (mod &(2 * N)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `--cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int a) / Cx(&(2 * N))) =
    cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(a + &N)) / Cx(&(2 * N)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[TCU_CEXP_ADD] THEN
    SUBGOAL_THEN
     `Cx(&2) * Cx pi * ii * Cx(real_of_int(&N)) / Cx(&(2 * N)) =
      ii * Cx pi`
    SUBST1_TAC THENL
     [REWRITE_TAC[int_of_num_th; GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
      SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
      REWRITE_TAC[CEXP_II_PI] THEN CONV_TAC COMPLEX_RING];
    ASM_SIMP_TAC[TCU_CEXP_EQ_1; MULT_EQ_0; ARITH_EQ; GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INTEGER_RULE]);;

let TCU_CSQRT_MUL_LCX = prove
 (`!c z. &0 < c ==> csqrt(Cx c * z) = Cx(sqrt c) * csqrt z`,
  ASM_SMT_TAC[CSQRT_UNIQUE; COMPLEX_POW_MUL; CSQRT; CX_POW; SQRT_POW_2;
    RE_MUL_CX; IM_MUL_CX; CSQRT_PRINCIPAL; SQRT_POS_LT; REAL_LT_MUL;
    REAL_LE_MUL]);;

let TCU_ODD_SQUARE = prove
 (`!y:int. (y == &1) (mod &2) ==> (y pow 2 == &1) (mod &8)`,
  MATCH_ACCEPT_TAC TTH_ODD_SQUARE);;

let TCU_CX_ISUM = prove
 (`!(f:A->int) s.
        FINITE s
        ==> Cx(real_of_int(isum s f)) = vsum s (\x. Cx(real_of_int(f x)))`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[ISUM_CLAUSES; VSUM_CLAUSES; int_of_num_th; COMPLEX_VEC_0;
           int_add_th; CX_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The weight of the twisted sums (j = 1) and of the twisted counts          *)
(* (j = 0): the parity conditions on x and y, the sign (-1)^(j z) and the    *)
(* product of the cone weights at the primes of d. Its period is 2 d, and    *)
(* the translation z -> z + d multiplies it by (-1)^j.                       *)
(* ------------------------------------------------------------------------- *)

let tunnell_weight = new_definition
 `tunnell_weight (j:num) (d:num) (w:int#int#int) (x:int,y:int,z:int) =
        (if (x == &0) (mod &2) /\ (y == &1) (mod &2)
         then Cx(real_of_int(tunnell_sign (x,y,z) pow j)) else Cx(&0)) *
        Cx(real_of_int(iproduct {p | prime p /\ p divides d}
                                (\p. cone_weight p w (x,y,z))))`;;

let TCU_SIGN_PARITY = prove
 (`!x y z. tunnell_sign (x,y,z) =
           if (z == &0) (mod &2) then &1 else -- &1`,
  REWRITE_TAC[tunnell_sign; TTH_SIGN_PARITY]);;

let TCU_SIGN_SHIFT = prove
 (`!d x y z. ODD d ==> tunnell_sign (x,y,z + &d) = --tunnell_sign (x,y,z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TCU_SIGN_PARITY] THEN
  SUBGOAL_THEN `((z:int) + &d == &0) (mod &2) <=> ~((z == &0) (mod &2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_REM_EQ] THEN
    ONCE_REWRITE_TAC[GSYM INT_ADD_REM] THEN
    ASM_SMT_TAC[INT_OF_NUM_REM];
    ASM_CASES_TAC `((z:int) == &0) (mod &2)` THEN
    ASM_REWRITE_TAC[INT_NEG_NEG]]);;

let TCU_ODD_PRIME_FACTOR = prove
 (`!d p. ODD d /\ prime p /\ p divides d ==> ~(p = 2)`,
  ASM_SMT_TAC[DIVIDES_2]);;

let TCU_CHAR_CONG = prove
 (`!d w x y z x' y' z'.
        ODD d /\
        (x == x') (mod &d) /\ (y == y') (mod &d) /\ (z == z') (mod &d)
        ==> iproduct {p | prime p /\ p divides d}
                     (\p. cone_weight p w (x,y,z)) =
            iproduct {p | prime p /\ p divides d}
                     (\p. cone_weight p w (x',y',z'))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IPRODUCT_EQ THEN
  X_GEN_TAC `p:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC TCU_CONE_WEIGHT_CONG THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[TCU_ODD_PRIME_FACTOR]; ALL_TAC] THEN
  UNDISCH_TAC `p divides d` THEN REWRITE_TAC[num_divides] THEN
  MAP_EVERY UNDISCH_TAC
   [`(z:int == z') (mod &d)`; `(y:int == y') (mod &d)`;
    `(x:int == x') (mod &d)`] THEN
  CONV_TAC INTEGER_RULE);;

let TCU_WEIGHT_PERIODIC = prove
 (`!j d w. ODD d ==> ternary_periodic (2 * d) (tunnell_weight j d w)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ternary_periodic; tunnell_weight; GSYM INT_OF_NUM_MUL] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(((x:int) == &0) (mod &2) <=> (x' == &0) (mod &2)) /\
    (((y:int) == &1) (mod &2) <=> (y' == &1) (mod &2)) /\
    (((z:int) == &0) (mod &2) <=> (z' == &0) (mod &2)) /\
    (x == x') (mod &d) /\ (y == y') (mod &d) /\ (z == z') (mod &d)`
  STRIP_ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    SPEC_TAC(`&2:int`,`m:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[TCU_SIGN_PARITY] THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC TCU_CHAR_CONG THEN
  ASM_REWRITE_TAC[]);;

let TCU_WEIGHT_SHIFT_Z = prove
 (`!j d w x y z.
        ODD d
        ==> tunnell_weight j d w (x,y,z + &d) =
            --Cx(&1) pow j * tunnell_weight j d w (x,y,z)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tunnell_weight; TCU_SIGN_SHIFT] THEN
  SUBGOAL_THEN
   `iproduct {p | prime p /\ p divides d}
             (\p. cone_weight p w (x,y,z + &d)) =
    iproduct {p | prime p /\ p divides d}
             (\p. cone_weight p w (x,y,z))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC TCU_CHAR_CONG THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; INT_POW_NEG;
    COMPLEX_POW_NEG; COMPLEX_POW_ONE] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[int_neg_th; CX_NEG] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* On the vectors of norm d m, m = 1 (mod 8), the weight is the summand      *)
(* of the twisted sum or count; it is supported on the vectors of norm       *)
(* d (8 i + 1).                                                              *)
(* ------------------------------------------------------------------------- *)

let TCU_Q0_POS = prove
 (`!v. &0 <= tunnell_q0 v`,
  MATCH_ACCEPT_TAC TTH_Q0_POS);;

let TCU_WEIGHT_LEVEL = prove
 (`!j d w m x y z.
        squarefree d /\ (d == 1) (mod 8) /\ (m == 1) (mod 8) /\
        (!p. prime p /\ p divides d ==> cone_vector p w) /\
        tunnell_q0 (x,y,z) = &(d * m)
        ==> tunnell_weight j d w (x,y,z) =
            Cx(real_of_int(cone_character d (x,y,z) w *
                           tunnell_sign (x,y,z) pow j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d * m:num`; `x:int`; `y:int`; `z:int`]
    TUNNELL_VECTORS_1_MOD_8) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`(d == 1) (mod 8)`; `(m == 1) (mod 8)`] THEN
    SPEC_TAC(`8`,`n:num`) THEN CONV_TAC NUMBER_RULE;
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[tunnell_weight; cone_character; GSYM CX_MUL;
                  GSYM int_mul_th] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [INT_MUL_SYM] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC IPRODUCT_EQ THEN X_GEN_TAC `p:num` THEN
  ASM_SMT_TAC[cone_weight; TNL_CLASS_ZERO; cone_vector; INT_CONG_0_DIVIDES;
    num_divides; DIVIDES_RMUL]);;

let TCU_WEIGHT_SUPPORT = prove
 (`!j d w x y z.
        squarefree d /\ (d == 1) (mod 8) /\
        ~(tunnell_weight j d w (x,y,z) = Cx(&0))
        ==> ?i. tunnell_q0 (x,y,z) = &(d * (8 * i + 1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tunnell_weight; COMPLEX_ENTIRE;
    DE_MORGAN_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  ASM_SIMP_TAC[IPRODUCT_EQ_0; FINITE_PRIME_FACTORS; NOT_EXISTS_THM;
    IN_ELIM_THM; cone_weight] THEN DISCH_TAC THEN
  X_CHOOSE_TAC `n:num` (REWRITE_RULE[GSYM INT_OF_NUM_EXISTS]
   (SPEC `(x:int,y:int,z:int)` TCU_Q0_POS)) THEN
  SUBGOAL_THEN `(d:num) divides n` MP_TAC THENL
   [ASM_SMT_TAC[SQUAREFREE_DIVIDES; cone_vector; INT_CONG_0_DIVIDES;
     num_divides];
    ASM_SIMP_TAC[TTH_INDEX_SET; INT_CONG_0_DIVIDES; GSYM num_divides]]);;

(* ------------------------------------------------------------------------- *)
(* The transform of a weight of period c times the product of the cone       *)
(* weights at the primes of d, modulo c d with c prime to d: it vanishes     *)
(* at (s,t,u) unless (4 s,8 t,u) is a cone vector at every prime of d, so    *)
(* unless d divides 4 s^2 + 8 t^2 + u^2.                                     *)
(* ------------------------------------------------------------------------- *)

let TCU_FOURIER_CHARACTER_ZERO = prove
 (`!d c g w p s t u.
        squarefree d /\ ODD d /\ ~(c = 0) /\ coprime(c,d) /\
        ternary_periodic c g /\
        (!q. prime q /\ q divides d ==> cone_vector q w) /\
        prime p /\ p divides d /\
        ~(cone_vector p (&4 * s,&8 * t,u))
        ==> ternary_fourier (c * d)
              (\v. g v *
                   Cx(real_of_int(iproduct {q | prime q /\ q divides d}
                                           (\q. cone_weight q w v))))
              (s,t,u) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  SUBGOAL_THEN `~(p = 2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[TCU_ODD_PRIME_FACTOR]; ALL_TAC] THEN
  UNDISCH_TAC `p divides d` THEN GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SQUAREFREE_MUL; COPRIME_RMUL; MULT_EQ_0;
                              DE_MORGAN_THM]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(\v. g v *
         Cx(real_of_int(iproduct {q | prime q /\ q divides p * e}
                                 (\q. cone_weight q w v)))) =
    (\v. (g v *
          Cx(real_of_int(iproduct ({q | prime q /\ q divides p * e} DELETE p)
                                  (\q. cone_weight q w v)))) *
         Cx(real_of_int(cone_weight p w v)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:int#int#int` THEN
    MP_TAC(ISPECL
     [`\q. cone_weight q w (v:int#int#int)`;
      `{q | prime q /\ q divides p * e}`; `p:num`] IPRODUCT_DELETE) THEN
    ASM_SIMP_TAC[FINITE_PRIME_FACTORS; MULT_EQ_0; IN_ELIM_THM;
                 DIVIDES_RMUL; DIVIDES_REFL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[int_mul_th; CX_MUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:num) * p * e = p * c * e` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TCU_FOURIER_CONE THEN
  ASM_SIMP_TAC[MULT_EQ_0; COPRIME_RMUL; DIVIDES_RMUL; DIVIDES_REFL] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[COPRIME_SYM]; ALL_TAC] THEN
  REWRITE_TAC[ternary_periodic; GSYM INT_OF_NUM_MUL] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN BINOP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ternary_periodic]) THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC IPRODUCT_EQ THEN
  X_GEN_TAC `q:num` THEN REWRITE_TAC[IN_ELIM_THM; IN_DELETE] THEN
  STRIP_TAC THEN MATCH_MP_TAC TCU_CONE_WEIGHT_CONG THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TCU_ODD_PRIME_FACTOR];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&q:int) divides &e` MP_TAC THENL
   [ASM_SMT_TAC[num_divides; PRIME_DIVPROD; DIVIDES_PRIME_PRIME];
    MAP_EVERY UNDISCH_TAC
     [`(z:int == z') (mod (&c * &e))`;
      `(y:int == y') (mod (&c * &e))`;
      `(x:int == x') (mod (&c * &e))`] THEN
    CONV_TAC INTEGER_RULE]);;

let TCU_FOURIER_SUPPORT = prove
 (`!d c g w s t u.
        squarefree d /\ ODD d /\ ~(c = 0) /\ coprime(c,d) /\
        ternary_periodic c g /\
        (!q. prime q /\ q divides d ==> cone_vector q w) /\
        ~(ternary_fourier (c * d)
            (\v. g v *
                 Cx(real_of_int(iproduct {q | prime q /\ q divides d}
                                         (\q. cone_weight q w v))))
            (s,t,u) = Cx(&0))
        ==> (?m. &4 * s pow 2 + &8 * t pow 2 + u pow 2 = &(d * m)) /\
            (1 < d ==> ~(s = &0 /\ t = &0 /\ u = &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. prime p /\ p divides d ==> cone_vector p (&4 * s,&8 * t,u)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL TCU_FOURIER_CHARACTER_ZERO) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `?n. &4 * (s:int) pow 2 + &8 * (t:int) pow 2 + (u:int) pow 2 = &n`
     (X_CHOOSE_TAC `n:num`)
    THENL
     [ASM_SMT_TAC[INT_OF_NUM_EXISTS; INT_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `(d:num) divides n` MP_TAC THENL
     [ASM_SIMP_TAC[SQUAREFREE_DIVIDES] THEN X_GEN_TAC `p:num` THEN
      STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
      ASM_REWRITE_TAC[cone_vector; tunnell_q0; INT_CONG_0_DIVIDES] THEN
      ASM_SMT_TAC[TCU_ODD_PRIME_FACTOR; TNL_ODD_PRIME_DIVIDES; num_divides];
      ASM_SMT_TAC[divides]];
    DISCH_TAC THEN
    MP_TAC(SPEC `d:num` PRIME_FACTOR) THEN
    ASM_SMT_TAC[cone_vector; INT_DIVIDES_0]]);;
