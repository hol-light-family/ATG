(* ========================================================================= *)
(* Theta inversion for the kernel of Kudla-Millson type on the lattice of    *)
(* integral binary quadratic forms: the transformation of the kernel under   *)
(* w |-> -1 / w, for one coset of a sublattice and for a periodic weight.    *)
(*                                                                           *)
(* The kernel of Modular/ternary_theta.ml is                                 *)
(*   theta_km_gen m W w z = the sum over all q = (a,b,c) of                  *)
(*                          W q * km_term m q w z,                           *)
(*   km_term m q w z = e(-D w / m) ((4 v / m) (Q - D) - 1 / (2 pi))          *)
(*                     exp(-(4 pi v / m) Q),                                 *)
(* with D = b^2 - 4 a c, Q = |a z^2 + b z + c|^2 / (Im z)^2, v = Im w and    *)
(* e(x) = exp(2 pi i x). Here the scale is m = 4 N d for a level N >= 1 and  *)
(* a modulus d >= 1, and the lattices of forms are                           *)
(*   L' = {N | a},     d L = {N d | a, 2 N d | b, d | c},                    *)
(* with the bilinear form B(q,q') = b b' - 2 a c' - 2 a' c of the            *)
(* discriminant (D(q + q') = D(q) + D(q') + 2 B(q,q')); L' is the dual of    *)
(* d L for the quadratic form -D / (4 N d).                                  *)
(*                                                                           *)
(*   km_dual_weight N d W   the finite Fourier transform of a weight W on    *)
(*                          the forms: at q' = (a',b',c') with N | a' the    *)
(*                          sum over 0 <= a < N d, 0 <= b < 2 N d,           *)
(*                          0 <= c < d of W(a,b,c) e(-B(q,q') / (2 N d)),    *)
(*                          and 0 if N does not divide a'                    *)
(*                                                                           *)
(* Main results (w and z in the upper half-plane; N, d nonzero):             *)
(*   KM_POISSON: for a coset mu + d L, mu = (a0,b0,c0) any three integers,   *)
(*       sum_{q in mu + d L} km_term m q (-1 / w) z =                        *)
(*       e(1/8) csqrt(w)^3 / (sqrt(2 N) sqrt(d)^3) *                         *)
(*       sum_{q in L'} e(-B(mu,q) / (2 N d)) km_term m q w z,                *)
(*     both sides written as theta_km_gen with the indicator of the coset    *)
(*     and with the character of L' as weights.                              *)
(*   THETA_KM_GEN_INVERSION: for every weight W with the periods N d,        *)
(*     2 N d, d in a, b, c,                                                  *)
(*       theta_km_gen m W (-1 / w) z =                                       *)
(*       e(1/8) csqrt(w)^3 / (sqrt(2 N) sqrt(d)^3) *                         *)
(*       theta_km_gen m (km_dual_weight N d W) w z.                          *)
(*     In other words: the kernels of the cosets of d L in L' form a vector  *)
(*     that transforms under w |-> -1 / w, with the factor csqrt(w)^3 of     *)
(*     weight 3/2, by the matrix of S in the Weil representation of the      *)
(*     discriminant group L' / d L (of order 2 N d^3; the form -D / (4 N d)  *)
(*     has the signature (1,2), whence e(1/8)). The terms of the kernel are  *)
(*     even in q, so the formulas hold with either sign of B in the          *)
(*     characters.                                                           *)
(*                                                                           *)
(* Method. No integral and no Poisson summation on R^3: the three            *)
(* coefficients are summed one at a time, with the transformation law of     *)
(* the theta function of one variable in the form of the two lemmas of       *)
(* Modular/ternary_theta_mixed.ml on the "mixed" terms km_mixed (the terms   *)
(* of the kernel after Poisson summation in c alone, where the polynomial    *)
(* of Kudla and Millson is a single square):                                 *)
(*   (1) KM_TERM_MIXED: the sum over c in a progression c0 + g Z of          *)
(*       e(th k) km_term is (y / g) sqrt(m / (4 v)) times a sum of terms     *)
(*       km_mixed over the dual variable;                                    *)
(*   (2) KM_MIXED_INVERSION: the sum over b in b0 + (m / 2) Z of km_mixed    *)
(*       at -1 / w is (w / cnj w) csqrt(i cnj w) / sqrt(m / 2) times a sum   *)
(*       over b in Z of km_mixed at w with a character, the first and the    *)
(*       last argument exchanged.                                            *)
(* For the coset: (1) for the sum over c (g = d), then (2) for the sum over  *)
(* b (2 N d = m / 2); for the right side (1) for the sum over c in Z with    *)
(* the character e(a0 c / (N d)). The two sums of mixed terms over Z^3 that  *)
(* result are carried into each other by (i,j,n) |-> (n,j,-i). All the       *)
(* families are summable over Z^3 (KM_TERM_SUMMABLE of                       *)
(* Modular/ternary_theta_sums.ml, KM_MIXED_SUMMABLE), so every sum over Z^3  *)
(* is an iterated sum in any order. The constant is                          *)
(*   (y / d) sqrt(m / (4 v')) (w / cnj w) csqrt(i cnj w) / sqrt(m / 2)       *)
(* against y sqrt(m / (4 v)), where v' = Im(-1 / w) = v / |w|^2, and         *)
(*   |w| (w / cnj w) csqrt(i cnj w) = e(1/8) csqrt(w)^3                      *)
(* (KM_POISSON_CONSTANT, KM_POISSON_FACTOR). The general theorem follows by  *)
(* linearity: a weight with the three periods is the combination of the      *)
(* indicators of the cosets mu + d L, mu in the box 0 <= a < N d,            *)
(* 0 <= b < 2 N d, 0 <= c < d (KM_POISSON_BOX_PERIODIC, KM_POISSON_COSETS),  *)
(* the kernel is linear in the weight (KM_POISSON_LINEAR), and the same      *)
(* combination of the characters is the dual weight                          *)
(* (KM_POISSON_DUAL_WEIGHT).                                                 *)
(*                                                                           *)
(* General lemmas on the way. On sums of families over triples of integers,  *)
(* in the sense of Multivariate/family_sums.ml:                              *)
(*   FAMILY_SUM_INT_TRIPLES_PROGRESSIONS: a family over three progressions,  *)
(*     extended by zero, is the family of the re-indexed terms over Z^3.     *)
(*   FAMILY_SUM_INT_TRIPLES_ITERATED, FAMILY_SUM_INT_TRIPLES_ROWS: the sum   *)
(*     of a summable family over Z^3 is the iterated sum; its rows are       *)
(*     summable.                                                             *)
(*   FAMILY_SUM_INT_TRIPLES_INNER, FAMILY_SUM_INT_TRIPLES_MIDDLE: two        *)
(*     summable families over Z^3 whose sums over the last, respectively     *)
(*     the middle, index agree up to a constant factor have sums that agree  *)
(*     up to that factor.                                                    *)
(*   FAMILY_SUM_INT_TRIPLES_SWAP, _REVERSE, _QUARTER_TURN: the sum is the    *)
(*     same after (i,j,k) |-> (i,k,j), (k,j,i), (k,j,-i).                    *)
(* Others:                                                                   *)
(*   KM_POISSON_FAMILY_SUM_LMUL: a constant factor comes out of the sum of   *)
(*     a family as soon as the family with the factor is summable.           *)
(*   KM_POISSON_FAMILY_SUM_BIJECTION: a bijection of the index type changes  *)
(*     neither summability nor the sum.                                      *)
(*   KM_POISSON_INT_PERIODIC_REM, KM_POISSON_BOX_PERIODIC: a function on Z   *)
(*     with the period n has the same value at x and at x rem n; a function  *)
(*     on Z^3 with three periods is the sum over the box of its values       *)
(*     times the indicators of the cosets.                                   *)
(*                                                                           *)
(* Sources: S. Kudla and J. Millson, "The theta correspondence and harmonic  *)
(* forms I" (the Schwartz function); J. H. Bruinier and J. Funke, "Traces    *)
(* of CM values of modular functions" (the kernel on the lattice of binary   *)
(* quadratic forms and its transformation law); R. Borcherds, "Automorphic   *)
(* forms with singularities on Grassmannians", Theorem 4.1 (the law of the   *)
(* Siegel theta function with a polynomial under the Weil representation).   *)
(* ========================================================================= *)

needs "Modular/ternary_theta_mixed.ml";;
needs "Modular/ternary_theta_sums.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Two lemmas on sums of families: a constant factor comes out of the sum    *)
(* as soon as the family with the factor is summable, and a bijection of     *)
(* the index type does not change summability or the sum.                    *)
(* ------------------------------------------------------------------------- *)

let KM_POISSON_FAMILY_SUM_LMUL = prove
 (`!s (f:A->complex) c.
        family_summable s (\x. c * f x)
        ==> family_sum s (\x. c * f x) = c * family_sum s f`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `c = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; FAMILY_SUM_0];
    MATCH_MP_TAC FAMILY_SUM_COMPLEX_LMUL THEN
    FIRST_ASSUM(MP_TAC o SPEC `inv c:complex` o
      MATCH_MP FAMILY_SUMMABLE_COMPLEX_LMUL) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID;
                 ETA_AX]]);;

let KM_POISSON_FAMILY_SUM_BIJECTION = prove
 (`!(p:A->A) (f:A->real^N).
        (!y. ?!x. p x = y)
        ==> (family_summable (:A) (f o p) <=> family_summable (:A) f) /\
            family_sum (:A) (f o p) = family_sum (:A) f`,
  ASM_SIMP_TAC[FAMILY_SUMMABLE_BIJECTION; FAMILY_SUM_BIJECTION; IN_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* Families over triples of integers: a family over three arithmetic         *)
(* progressions, extended by zero, against the family of the re-indexed      *)
(* terms.                                                                    *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUM_INT_TRIPLES_PROGRESSIONS = prove
 (`!(f:int#int#int->real^N) a0 b0 c0 sa sb sc.
        ~(sa = &0) /\ ~(sb = &0) /\ ~(sc = &0)
        ==> (family_summable (:int#int#int)
               (\(a,b,c). if (a == a0) (mod sa) /\ (b == b0) (mod sb) /\
                             (c == c0) (mod sc)
                          then f(a,b,c) else vec 0) <=>
             family_summable (:int#int#int)
               (\(i,j,k). f(a0 + sa * i,b0 + sb * j,c0 + sc * k))) /\
            family_sum (:int#int#int)
               (\(a,b,c). if (a == a0) (mod sa) /\ (b == b0) (mod sb) /\
                             (c == c0) (mod sc)
                          then f(a,b,c) else vec 0) =
            family_sum (:int#int#int)
               (\(i,j,k). f(a0 + sa * i,b0 + sb * j,c0 + sc * k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!l. ((\(a,b,c). if (a == a0) (mod sa) /\ (b == b0) (mod sb) /\
                       (c == c0) (mod sc)
                    then (f:int#int#int->real^N)(a,b,c) else vec 0)
         family_sums l) (:int#int#int) <=>
        ((\(i,j,k). f(a0 + sa * i,b0 + sb * j,c0 + sc * k))
         family_sums l) (:int#int#int)`
   (fun th -> REWRITE_TAC[family_summable; family_sum; th]) THEN
  GEN_TAC THEN
  ABBREV_TAC
   `g = \(i:int,j:int,k:int). (a0 + sa * i,b0 + sb * j,c0 + sc * k)` THEN
  SUBGOAL_THEN
   `(\(a,b,c). if (a == a0) (mod sa) /\ (b == b0) (mod sb) /\
                  (c == c0) (mod sc)
               then (f:int#int#int->real^N)(a,b,c) else vec 0) =
    (\x. if x IN IMAGE (g:int#int#int->int#int#int) (:int#int#int)
         then f x else vec 0) /\
    (\(i,j,k). f(a0 + sa * i,b0 + sb * j,c0 + sc * k)) =
    (f:int#int#int->real^N) o (g:int#int#int->int#int#int)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "g" THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; IN_IMAGE; IN_UNIV; o_THM;
      EXISTS_PAIR_THM; PAIR_EQ; int_congruent;
      INT_ARITH `a - a0:int = s <=> a = a0 + s`] THEN
    MESON_TAC[];
    REWRITE_TAC[FAMILY_SUMS_RESTRICT] THEN
    MATCH_MP_TAC FAMILY_SUMS_REINDEX THEN EXPAND_TAC "g" THEN
    ASM_SIMP_TAC[FORALL_PAIR_THM; PAIR_EQ; INT_EQ_ADD_LCANCEL;
                 INT_EQ_MUL_LCANCEL]]);;

(* ------------------------------------------------------------------------- *)
(* The rows of a summable family over triples, and its sum as an iterated    *)
(* sum.                                                                      *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUM_INT_TRIPLES_ROWS = prove
 (`!f:int#int#int->real^N.
        family_summable (:int#int#int) f
        ==> (!i. family_summable (:int#int) (\q. f(i,q))) /\
            (!i j. family_summable (:int) (\k. f(i,j,k))) /\
            (!i k. family_summable (:int) (\j. f(i,j,k)))`,
  ASM_SMT_TAC[FAMILY_SUMMABLE_ROW; CROSS_UNIV; FAMILY_SUMMABLE_COLUMN]);;

let FAMILY_SUM_INT_TRIPLES_ITERATED = prove
 (`!f:int#int#int->real^N.
        family_summable (:int#int#int) f
        ==> family_sum (:int#int#int) f =
            family_sum (:int)
             (\i. family_sum (:int)
                   (\j. family_sum (:int) (\k. f(i,j,k))))`,
  ASM_SIMP_TAC[FAMILY_SUM_FST; CROSS_UNIV; FAMILY_SUM_INT_TRIPLES_ROWS]);;

(* ------------------------------------------------------------------------- *)
(* Three bijections of the triples: the exchange of the last two indices,    *)
(* the exchange of the first and the last, and the quarter turn              *)
(* (i,k) |-> (k,-i) in the first and the last index.                         *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUM_INT_TRIPLES_SWAP = prove
 (`!f:int#int#int->real^N.
        (family_summable (:int#int#int) (\(i,j,k). f(i,k,j)) <=>
         family_summable (:int#int#int) f) /\
        family_sum (:int#int#int) (\(i,j,k). f(i,k,j)) =
        family_sum (:int#int#int) f`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `(\(i,j,k). f(i,k,j)) = (f:int#int#int->real^N) o (\(i,j,k). (i,k,j))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC KM_POISSON_FAMILY_SUM_BIJECTION THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM; FORALL_PAIR_THM; EXISTS_PAIR_THM;
              PAIR_EQ] THEN
  MESON_TAC[]);;

let FAMILY_SUM_INT_TRIPLES_REVERSE = prove
 (`!f:int#int#int->real^N.
        (family_summable (:int#int#int) (\(i,j,k). f(k,j,i)) <=>
         family_summable (:int#int#int) f) /\
        family_sum (:int#int#int) (\(i,j,k). f(k,j,i)) =
        family_sum (:int#int#int) f`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `(\(i,j,k). f(k,j,i)) = (f:int#int#int->real^N) o (\(i,j,k). (k,j,i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC KM_POISSON_FAMILY_SUM_BIJECTION THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM; FORALL_PAIR_THM; EXISTS_PAIR_THM;
              PAIR_EQ] THEN
  MESON_TAC[]);;

let FAMILY_SUM_INT_TRIPLES_QUARTER_TURN = prove
 (`!f:int#int#int->real^N.
        (family_summable (:int#int#int) (\(i,j,k). f(k,j,--i)) <=>
         family_summable (:int#int#int) f) /\
        family_sum (:int#int#int) (\(i,j,k). f(k,j,--i)) =
        family_sum (:int#int#int) f`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `(\(i,j,k). f(k,j,--i)) =
    (f:int#int#int->real^N) o (\(i,j,k). (k,j,--i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC KM_POISSON_FAMILY_SUM_BIJECTION THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM; FORALL_PAIR_THM; EXISTS_PAIR_THM;
              PAIR_EQ; INT_ARITH `--i:int = p <=> i = --p`] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two summable families over triples whose sums over the last index, or     *)
(* over the middle index, agree up to a constant factor have sums that       *)
(* agree up to that factor.                                                  *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUM_INT_TRIPLES_INNER = prove
 (`!(f:int#int#int->complex) g c.
        family_summable (:int#int#int) f /\
        family_summable (:int#int#int) g /\
        (!i j. family_sum (:int) (\k. f(i,j,k)) =
               c * family_sum (:int) (\k. g(i,j,k)))
        ==> family_sum (:int#int#int) f = c * family_sum (:int#int#int) g`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM FAMILY_SUM_COMPLEX_LMUL] THEN
  ASM_SIMP_TAC[FAMILY_SUM_INT_TRIPLES_ITERATED; FAMILY_SUMMABLE_COMPLEX_LMUL;
               FAMILY_SUM_COMPLEX_LMUL; FAMILY_SUM_INT_TRIPLES_ROWS]);;

let FAMILY_SUM_INT_TRIPLES_MIDDLE = prove
 (`!(f:int#int#int->complex) g c.
        family_summable (:int#int#int) f /\
        family_summable (:int#int#int) g /\
        (!i k. family_sum (:int) (\j. f(i,j,k)) =
               c * family_sum (:int) (\j. g(i,j,k)))
        ==> family_sum (:int#int#int) f = c * family_sum (:int#int#int) g`,
  ASM_SMT_TAC[FAMILY_SUM_INT_TRIPLES_INNER; FAMILY_SUM_INT_TRIPLES_SWAP]);;

(* ------------------------------------------------------------------------- *)
(* Periodic functions of integers. A function with the period n has the      *)
(* same value at x and at x rem n. A function of three integers with the     *)
(* periods n1, n2, n3 is the sum over the box 0 <= a < n1, 0 <= b < n2,      *)
(* 0 <= c < n3 of its values there times the indicators of the cosets.       *)
(* ------------------------------------------------------------------------- *)

let KM_POISSON_INT_PERIODIC_REM = prove
 (`!(f:int->A) n. (!x. f(x + n) = f x) ==> !x. f(x rem n) = f x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!m x. (f:int->A)(x + &m * n) = f x` ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_SUC; INT_MUL_LZERO; INT_ADD_RID;
                    INT_ARITH `x + (&m + &1) * n:int = (x + &m * n) + n`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k x. (f:int->A)(x + k * n) = f x` ASSUME_TAC THENL
   [GEN_TAC THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
     (SPEC `k:int` INT_IMAGE) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[INT_DIVISION_SIMP]);;

let KM_POISSON_BOX_FINITE = prove
 (`!n1:int n2:int n3:int.
        FINITE {(a,b,c) | &0 <= a /\ a < n1 /\ &0 <= b /\ b < n2 /\
                          &0 <= c /\ c < n3}`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{a:int | &0 <= a /\ a < n1} CROSS {b:int | &0 <= b /\ b < n2} CROSS
    {c:int | &0 <= c /\ c < n3}` THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_INT_SEG; SUBSET; FORALL_PAIR_THM;
               IN_ELIM_TRIPLE_THM; IN_CROSS; IN_ELIM_THM]);;

let KM_POISSON_BOX_PERIODIC = prove
 (`!(f:int#int#int->real^N) n1 n2 n3.
        &0 < n1 /\ &0 < n2 /\ &0 < n3 /\
        (!a b c. f(a + n1,b,c) = f(a,b,c)) /\
        (!a b c. f(a,b + n2,c) = f(a,b,c)) /\
        (!a b c. f(a,b,c + n3) = f(a,b,c))
        ==> !a b c.
              vsum {(a0,b0,c0) | &0 <= a0 /\ a0 < n1 /\ &0 <= b0 /\ b0 < n2 /\
                                 &0 <= c0 /\ c0 < n3}
                   (\(a0,b0,c0). if (a == a0) (mod n1) /\
                                    (b == b0) (mod n2) /\
                                    (c == c0) (mod n3)
                                 then f(a0,b0,c0) else vec 0) =
              f(a,b,c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n1:int = &0) /\ ~(n2:int = &0) /\ ~(n3:int = &0)`
  STRIP_ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:int#int#int->real^N)(a,b,c) = f(a rem n1,b rem n2,c rem n3)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`\x:int. (f:int#int#int->real^N)(x,b,c)`; `n1:int`]
        KM_POISSON_INT_PERIODIC_REM) THEN
    MP_TAC(ISPECL [`\x:int. (f:int#int#int->real^N)(a rem n1,x,c)`; `n2:int`]
        KM_POISSON_INT_PERIODIC_REM) THEN
    MP_TAC(ISPECL
     [`\x:int. (f:int#int#int->real^N)(a rem n1,b rem n2,x)`; `n3:int`]
        KM_POISSON_INT_PERIODIC_REM) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th]));
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `vsum {(a0,b0,c0) | &0 <= a0 /\ a0 < n1 /\ &0 <= b0 /\ b0
    < n2 /\ &0 <= c0 /\ c0 < n3} (\x. if x = (a rem n1,b rem n2,c rem n3) then
    (f:int#int#int->real^N)(a rem n1,b rem n2,c rem n3) else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_TRIPLE_THM; PAIR_EQ] THEN
    ASM_SMT_TAC[INT_REM_EQ; INT_REM_LT];
    ASM_SIMP_TAC[VSUM_DELTA; IN_ELIM_TRIPLE_THM; INT_REM_POS; INT_LT_REM]]);;

(* ------------------------------------------------------------------------- *)
(* The phases e(x) = exp(2 pi i x), and the constant of the inversion:       *)
(*   |w| (w / cnj w) csqrt(i cnj w) = e(1/8) csqrt(w)^3     (Im w > 0),      *)
(* from csqrt(i cnj w) = e(1/8) cnj(csqrt w); then the quotient of the       *)
(* factors of the two sides, with Im(-1 / w) = Im w / |w|^2.                 *)
(* ------------------------------------------------------------------------- *)

let KM_POISSON_PHASE_NORM = prove
 (`(!x. norm(cexp(Cx(&2) * Cx pi * ii * Cx x)) = &1) /\
   (!x. norm(cexp(--(Cx(&2) * Cx pi * ii * Cx x))) = &1)`,
  REWRITE_TAC[NORM_CEXP; RE_NEG; RE_MUL_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
              REAL_MUL_RZERO; REAL_EXP_0]);;

let KM_POISSON_PHASE_ADD = prove
 (`(!x y. cexp(Cx(&2) * Cx pi * ii * Cx x) *
          cexp(Cx(&2) * Cx pi * ii * Cx y) =
          cexp(Cx(&2) * Cx pi * ii * Cx(x + y))) /\
   (!x. cexp(--(Cx(&2) * Cx pi * ii * Cx x)) =
        cexp(Cx(&2) * Cx pi * ii * Cx(--x)))`,
  REWRITE_TAC[GSYM CEXP_ADD; CX_ADD; CX_NEG] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let KM_POISSON_CONSTANT = prove
 (`!w. &0 < Im w
       ==> Cx(norm w) * w / cnj w * csqrt(ii * cnj w) =
           cexp(Cx pi * ii / Cx(&4)) * csqrt w pow 3`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CSQRT_II_CNJ] THEN
  SUBGOAL_THEN `~(w = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[UPPER_HALF_NZ];
    ALL_TAC] THEN
  MP_TAC(SPEC `w:complex` CSQRT) THEN
  ABBREV_TAC `s = csqrt w` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[COMPLEX_NORM_POW; CX_POW; GSYM COMPLEX_MUL_CNJ; CNJ_POW] THEN
  SUBGOAL_THEN `~(s = Cx(&0)) /\ ~(cnj s = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CNJ_EQ_0] THEN
    UNDISCH_TAC `~(s pow 2 = Cx(&0))` THEN CONV_TAC COMPLEX_RING;
    CONV_TAC COMPLEX_FIELD]);;

let KM_POISSON_FACTOR = prove
 (`!N d w y.
        ~(N = 0) /\ ~(d = 0) /\ &0 < Im w
        ==> Cx(y / &d * sqrt((&4 * &N * &d) / (&4 * Im(--inv w)))) *
            w / cnj w * csqrt(ii * cnj w) / Cx(sqrt((&4 * &N * &d) / &2)) =
            cexp(Cx pi * ii / Cx(&4)) *
            csqrt w pow 3 / Cx(sqrt(&(2 * N)) * sqrt(&d) pow 3) *
            Cx(y / &1 * sqrt((&4 * &N * &d) / (&4 * Im w)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < norm(w:complex)` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_NORM_NZ; IM_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN `Im(--inv w) = Im w / norm w pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[IM_NEG; COMPLEX_INV_CNJ; GSYM CX_POW; IM_DIV_CX; IM_CNJ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sqrt((&4 * &N * &d) / (&4 * Im w / norm w pow 2)) =
    norm w * sqrt((&4 * &N * &d) / (&4 * Im w))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(&4 * &N * &d) / (&4 * Im w / norm w pow 2) =
      norm w pow 2 * (&4 * &N * &d) / (&4 * Im w)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < norm(w:complex)` THEN UNDISCH_TAC `&0 < Im w` THEN
      CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[SQRT_MUL; POW_2_SQRT; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt((&4 * &N * &d) / &2) = sqrt(&(2 * N)) * sqrt(&d)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SQRT_MUL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL KM_POISSON_CONSTANT) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `&d` SQRT_POW_2) THEN REWRITE_TAC[REAL_POS] THEN
  SPEC_TAC(`sqrt(&d)`,`sd:real`) THEN GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[CX_MUL; CX_DIV; CX_POW] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Summability of the terms of the kernel along an injective map of the      *)
(* triples, with a bounded coefficient.                                      *)
(* ------------------------------------------------------------------------- *)

let KM_POISSON_SUMMABLE = prove
 (`!m (c:int#int#int->complex) (g:int#int#int->int#int#int) w z.
        &0 < m /\ (!x y. g x = g y ==> x = y) /\ (!x. norm(c x) <= &1) /\
        w IN upper_halfplane /\ z IN upper_halfplane
        ==> family_summable (:int#int#int) (\x. c x * km_term m (g x) w z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\x:int#int#int. norm(km_term m (g x) w z)` THEN
  REWRITE_TAC[FAMILY_SUMMABLE_NORM; COMPLEX_NORM_MUL] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`g:int#int#int->int#int#int`; `(:int#int#int)`;
      `\q:int#int#int. km_term m q w z`] FAMILY_SUMMABLE_REINDEX) THEN
    REWRITE_TAC[IN_UNIV; o_DEF] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
    EXISTS_TAC `(:int#int#int)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    MP_TAC(SPECL [`m:real`; `\q:int#int#int. Cx(&1)`; `&1`; `w:complex`;
                  `z:complex`] KM_TERM_SUMMABLE) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_NORM_CX] THEN
    DISCH_THEN MATCH_MP_TAC THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The two steps for families over triples. The sum over c: for forms        *)
(* (a,b,c) on three progressions, a character e(th k) in the index of c and  *)
(* a bounded coefficient u(i,j), the sum of the terms of the kernel is       *)
(* (y / g) sqrt(m / (4 v)) times a sum of mixed terms. The sum over b: for   *)
(* mixed terms on three progressions, with the step m / 2 in b, the sum at   *)
(* -1 / w is (w / cnj w) csqrt(i cnj w) / sqrt(m / 2) times a sum of mixed   *)
(* terms at w.                                                               *)
(* ------------------------------------------------------------------------- *)

let KM_POISSON_MIXED_CONG = prove
 (`!m x1 x2 x3 y1 y2 y3 w z.
        x1 = y1 /\ x2 = y2 /\ x3 = y3
        ==> km_mixed m x1 x2 x3 w z = km_mixed m y1 y2 y3 w z`,
  SIMP_TAC[]);;

let KM_POISSON_REAL_OF_INT_EQ_0 = prove
 (`!x. real_of_int x = &0 <=> x = &0`,
  REWRITE_TAC[int_eq; int_of_num_th]);;

let KM_POISSON_INNER = prove
 (`!m a0 sa b0 sb c0 g th (u:int#int->complex) w z.
        &0 < m /\ ~(sa = &0) /\ ~(sb = &0) /\ ~(g = 0) /\
        (!p. norm(u p) <= &1) /\
        w IN upper_halfplane /\ z IN upper_halfplane
        ==> family_sum (:int#int#int)
              (\(i,j,k). u(i,j) *
                         cexp(Cx(&2) * Cx pi * ii * Cx(th * real_of_int k)) *
                         km_term m (a0 + sa * i,b0 + sb * j,c0 + &g * k)
                                 w z) =
            Cx(Im z / &g * sqrt(m / (&4 * Im w))) *
            family_sum (:int#int#int)
              (\(i,j,n). u(i,j) *
                         cexp(Cx(&2) * Cx pi * ii *
                              Cx((real_of_int n - th) / &g *
                                 real_of_int c0)) *
                         km_mixed m (&4 * real_of_int(a0 + sa * i) / m)
                                    (real_of_int(b0 + sb * j))
                                    ((real_of_int n - th) / &g) w z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `family_summable (:int#int#int)
      (\(i,j,k). u(i,j) *
                 cexp(Cx(&2) * Cx pi * ii * Cx(th * real_of_int k)) *
                 km_term m (a0 + sa * i,b0 + sb * j,c0 + &g * k) w z) /\
    family_summable (:int#int#int)
      (\(i,j,n). u(i,j) *
                 cexp(Cx(&2) * Cx pi * ii *
                      Cx((real_of_int n - th) / &g * real_of_int c0)) *
                 km_mixed m (&4 * real_of_int(a0 + sa * i) / m)
                            (real_of_int(b0 + sb * j))
                            ((real_of_int n - th) / &g) w z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`m:real`;
        `\(i:int,j:int,k:int).
            (u:int#int->complex)(i,j) *
            cexp(Cx(&2) * Cx pi * ii * Cx(th * real_of_int k))`;
        `\(i:int,j:int,k:int). (a0 + sa * i,b0 + sb * j,c0 + &g * k)`;
        `w:complex`; `z:complex`] KM_POISSON_SUMMABLE) THEN
      ASM_REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; COMPLEX_NORM_MUL;
                      KM_POISSON_PHASE_NORM; REAL_MUL_RID] THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[INT_EQ_ADD_LCANCEL; INT_EQ_MUL_LCANCEL;
                     INT_OF_NUM_EQ];
        MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; COMPLEX_MUL_ASSOC]];
      MP_TAC(ISPECL
       [`m:real`; `&4 * real_of_int a0 / m`; `&4 * real_of_int sa / m`;
        `real_of_int b0`; `real_of_int sb`; `--th / &g`; `inv(&g)`;
        `w:complex`; `z:complex`;
        `\(i:int,j:int,n:int).
            (u:int#int->complex)(i,j) *
            cexp(Cx(&2) * Cx pi * ii *
                 Cx((real_of_int n - th) / &g * real_of_int c0))`]
        KM_MIXED_SUMMABLE) THEN
      ASM_REWRITE_TAC[FORALL_PAIR_THM; COMPLEX_NORM_MUL;
                      KM_POISSON_PHASE_NORM; REAL_MUL_RID] THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_ENTIRE; real_div; REAL_INV_EQ_0; REAL_OF_NUM_EQ;
                     ARITH_EQ; REAL_LT_IMP_NZ; KM_POISSON_REAL_OF_INT_EQ_0];
        MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; GSYM COMPLEX_MUL_ASSOC] THEN
        ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUM_INT_TRIPLES_INNER THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL [`i:int`; `j:int`] o CONJUNCT1 o
    CONJUNCT2 o MATCH_MP FAMILY_SUM_INT_TRIPLES_ROWS)) THEN
  REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o MATCH_MP KM_POISSON_FAMILY_SUM_LMUL)) THEN
  ASM_SIMP_TAC[KM_TERM_MIXED] THEN
  MATCH_ACCEPT_TAC(COMPLEX_RING `u * k * s = k * u * s:complex`));;

let KM_POISSON_MIDDLE = prove
 (`!m al0 sa b0 k0 sk (u:int#int->complex) w z.
        &0 < m /\ ~(sa = &0) /\ ~(sk = &0) /\ (!p. norm(u p) <= &1) /\
        w IN upper_halfplane /\ z IN upper_halfplane
        ==> family_sum (:int#int#int)
              (\(i,j,n). u(i,n) *
                         km_mixed m (al0 + sa * real_of_int i)
                                    (b0 + m / &2 * real_of_int j)
                                    (k0 + sk * real_of_int n) (--inv w) z) =
            w / cnj w * csqrt(ii * cnj w) / Cx(sqrt(m / &2)) *
            family_sum (:int#int#int)
              (\(i,j,n). u(i,n) *
                         cexp(--(Cx(&2) * Cx pi * ii *
                                 Cx(real_of_int j * b0 / (m / &2)))) *
                         km_mixed m (k0 + sk * real_of_int n) (real_of_int j)
                                    (--(al0 + sa * real_of_int i)) w z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `--inv w IN upper_halfplane` ASSUME_TAC THENL
   [UNDISCH_TAC `w IN upper_halfplane` THEN
    REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_NEG; IM_COMPLEX_INV_LT_0;
                REAL_ARITH `&0 < --x <=> x < &0`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `family_summable (:int#int#int)
      (\(i,j,n). u(i,n) *
                 km_mixed m (al0 + sa * real_of_int i)
                            (b0 + m / &2 * real_of_int j)
                            (k0 + sk * real_of_int n) (--inv w) z) /\
    family_summable (:int#int#int)
      (\(i,j,n). u(i,n) *
                 cexp(--(Cx(&2) * Cx pi * ii *
                         Cx(real_of_int j * b0 / (m / &2)))) *
                 km_mixed m (k0 + sk * real_of_int n) (real_of_int j)
                            (--(al0 + sa * real_of_int i)) w z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`m:real`; `al0:real`; `sa:real`; `b0:real`; `m / &2`; `k0:real`;
        `sk:real`; `--inv w:complex`; `z:complex`;
        `\(i:int,j:int,n:int). (u:int#int->complex)(i,n)`]
        KM_MIXED_SUMMABLE) THEN
      ASM_REWRITE_TAC[FORALL_PAIR_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      MP_TAC(ISPECL
       [`m:real`; `k0:real`; `sk:real`; `&0:real`; `&1:real`; `--al0:real`;
        `--sa:real`; `w:complex`; `z:complex`;
        `\(n:int,j:int,i:int).
            (u:int#int->complex)(i,n) *
            cexp(--(Cx(&2) * Cx pi * ii *
                    Cx(real_of_int j * b0 / (m / &2))))`]
        KM_MIXED_SUMMABLE) THEN
      ASM_REWRITE_TAC[FORALL_PAIR_THM; COMPLEX_NORM_MUL; REAL_NEG_EQ_0;
                      KM_POISSON_PHASE_NORM; REAL_MUL_RID] THEN
      ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV
       [GSYM(CONJUNCT1(SPEC_ALL FAMILY_SUM_INT_TRIPLES_REVERSE))] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
      ASM_SMT_TAC[COMPLEX_MUL_ASSOC]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC FAMILY_SUM_INT_TRIPLES_MIDDLE THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:int`; `n:int`] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL [`i:int`; `n:int`] o CONJUNCT2 o
    CONJUNCT2 o MATCH_MP FAMILY_SUM_INT_TRIPLES_ROWS)) THEN
  REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o MATCH_MP KM_POISSON_FAMILY_SUM_LMUL)) THEN
  ASM_SIMP_TAC[KM_MIXED_INVERSION] THEN
  MATCH_ACCEPT_TAC(COMPLEX_RING `u * a * b * s = (a * b) * u * s:complex`));;

(* ------------------------------------------------------------------------- *)
(* The kernel of a coset mu + d L and the kernel of L' with the character    *)
(* e(-B(mu,q) / (2 N d)), both as sums of mixed terms; then the inversion    *)
(* formula for the coset.                                                    *)
(* ------------------------------------------------------------------------- *)

let KM_POISSON_COSET = prove
 (`!N d a0 b0 c0 w z.
        ~(N = 0) /\ ~(d = 0) /\
        w IN upper_halfplane /\ z IN upper_halfplane
        ==> theta_km_gen (&4 * &N * &d)
              (\(a,b,c). if (a == a0) (mod &(N * d)) /\
                            (b == b0) (mod &(2 * N * d)) /\
                            (c == c0) (mod &d)
                         then Cx(&1) else Cx(&0))
              w z =
            Cx(Im z / &d * sqrt((&4 * &N * &d) / (&4 * Im w))) *
            family_sum (:int#int#int)
              (\(i,j,n). cexp(Cx(&2) * Cx pi * ii *
                              Cx(real_of_int n / &d * real_of_int c0)) *
                         km_mixed (&4 * &N * &d)
                                  (real_of_int a0 / (&N * &d) +
                                   real_of_int i)
                                  (real_of_int b0 +
                                   (&4 * &N * &d) / &2 * real_of_int j)
                                  (real_of_int n / &d) w z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &4 * &N * &d` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; LT_NZ; ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[theta_km_gen] THEN
  MP_TAC(ISPECL
   [`\q:int#int#int. km_term (&4 * &N * &d) q w z`; `a0:int`; `b0:int`;
    `c0:int`; `&(N * d):int`; `&(2 * N * d):int`; `&d:int`]
   FAMILY_SUM_INT_TRIPLES_PROGRESSIONS) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; MULT_EQ_0; ARITH_EQ] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`&4 * &N * &d`; `a0:int`; `&(N * d):int`; `b0:int`; `&(2 * N * d):int`;
    `c0:int`; `d:num`; `&0:real`; `\p:int#int. Cx(&1)`; `w:complex`;
    `z:complex`] KM_POISSON_INNER) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; MULT_EQ_0; ARITH_EQ; COMPLEX_NORM_CX;
                  REAL_ABS_NUM; REAL_LE_REFL; REAL_MUL_LZERO;
                  COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_MUL_LID;
                  REAL_SUB_RZERO] THEN
  MATCH_MP_TAC(MESON[]
   `s = p /\ g = a
    ==> f = k * g ==> p = f ==> s = k * (a:complex)`) THEN
  CONJ_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; COMPLEX_VEC_0] THEN
  REPEAT GEN_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO];
    AP_TERM_TAC THEN MATCH_MP_TAC KM_POISSON_MIXED_CONG THEN
    REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th;
                GSYM REAL_OF_NUM_MUL] THEN
    SUBGOAL_THEN `~(&N = &0) /\ ~(&d = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; CONV_TAC REAL_FIELD]]);;

let KM_POISSON_DUAL = prove
 (`!N d a0 b0 c0 w z.
        ~(N = 0) /\ ~(d = 0) /\
        w IN upper_halfplane /\ z IN upper_halfplane
        ==> theta_km_gen (&4 * &N * &d)
              (\(a,b,c). if (&N:int) divides a
                         then cexp(--(Cx(&2) * Cx pi * ii *
                                      Cx(real_of_int
                                           (b0 * b - &2 * a0 * c -
                                            &2 * a * c0) /
                                         &(2 * N * d))))
                         else Cx(&0))
              w z =
            Cx(Im z / &1 * sqrt((&4 * &N * &d) / (&4 * Im w))) *
            family_sum (:int#int#int)
              (\(i,j,n). cexp(Cx(&2) * Cx pi * ii *
                              Cx(real_of_int i / &d * real_of_int c0)) *
                         cexp(--(Cx(&2) * Cx pi * ii *
                                 Cx(real_of_int j * real_of_int b0 /
                                    ((&4 * &N * &d) / &2)))) *
                         km_mixed (&4 * &N * &d)
                                  (real_of_int i / &d) (real_of_int j)
                                  (real_of_int n -
                                   real_of_int a0 / (&N * &d)) w z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &4 * &N * &d` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; LT_NZ; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&N = &0) /\ ~(&d = &0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[theta_km_gen] THEN
  MP_TAC(ISPECL
   [`\(a:int,b:int,c:int).
        cexp(--(Cx(&2) * Cx pi * ii *
                Cx(real_of_int(b0 * b - &2 * a0 * c - &2 * a * c0) /
                   &(2 * N * d)))) *
        km_term (&4 * &N * &d) (a,b,c) w z`;
    `&0:int`; `&0:int`; `&0:int`; `&N:int`; `&1:int`; `&1:int`]
   FAMILY_SUM_INT_TRIPLES_PROGRESSIONS) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ; INT_CONG_0_DIVIDES;
    INT_DIVIDES_1] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`&4 * &N * &d`; `&0:int`; `&N:int`; `&0:int`; `&1:int`; `&0:int`; `1`;
    `real_of_int a0 / (&N * &d)`;
    `\(i:int,j:int).
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int i / &d * real_of_int c0)) *
        cexp(--(Cx(&2) * Cx pi * ii *
                Cx(real_of_int j * real_of_int b0 / ((&4 * &N * &d) / &2))))`;
    `w:complex`; `z:complex`] KM_POISSON_INNER) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ; FORALL_PAIR_THM; COMPLEX_NORM_MUL;
                  KM_POISSON_PHASE_NORM; REAL_MUL_LID; REAL_LE_REFL] THEN
  MATCH_MP_TAC(MESON[]
   `s = p /\ f' = f /\ g = a
    ==> f = k * g ==> p = f' ==> s = k * (a:complex)`) THEN
  REPEAT CONJ_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; COMPLEX_VEC_0] THEN
  REPEAT GEN_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_LZERO];
    GEN_REWRITE_TAC RAND_CONV [COMPLEX_MUL_ASSOC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[KM_POISSON_PHASE_ADD] THEN
    REPEAT AP_TERM_TAC THEN
    REWRITE_TAC[int_sub_th; int_add_th; int_mul_th; int_of_num_th;
                GSYM REAL_OF_NUM_MUL] THEN
    MAP_EVERY UNDISCH_TAC [`~(&N = &0)`; `~(&d = &0)`] THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[int_of_num_th; REAL_MUL_RZERO; COMPLEX_MUL_RZERO; CEXP_0;
                COMPLEX_MUL_LID; GSYM COMPLEX_MUL_ASSOC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC KM_POISSON_MIXED_CONG THEN
    REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th] THEN
    MAP_EVERY UNDISCH_TAC [`~(&N = &0)`; `~(&d = &0)`] THEN
    CONV_TAC REAL_FIELD]);;

let KM_POISSON = prove
 (`!N d a0 b0 c0 w z.
        ~(N = 0) /\ ~(d = 0) /\
        w IN upper_halfplane /\ z IN upper_halfplane
        ==> theta_km_gen (&4 * &N * &d)
              (\(a,b,c). if (a == a0) (mod &(N * d)) /\
                            (b == b0) (mod &(2 * N * d)) /\
                            (c == c0) (mod &d)
                         then Cx(&1) else Cx(&0))
              (--inv w) z =
            cexp(Cx pi * ii / Cx(&4)) * csqrt w pow 3 /
            Cx(sqrt(&(2 * N)) * sqrt(&d) pow 3) *
            theta_km_gen (&4 * &N * &d)
              (\(a,b,c). if (&N:int) divides a
                         then cexp(--(Cx(&2) * Cx pi * ii *
                                      Cx(real_of_int
                                           (b0 * b - &2 * a0 * c -
                                            &2 * a * c0) /
                                         &(2 * N * d))))
                         else Cx(&0))
              w z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `--inv w IN upper_halfplane /\ &0 < Im w`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `w IN upper_halfplane` THEN
    SIMP_TAC[upper_halfplane; IN_ELIM_THM; IM_NEG; IM_COMPLEX_INV_LT_0;
             REAL_ARITH `&0 < --x <=> x < &0`];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &4 * &N * &d` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; LT_NZ; ARITH];
    ALL_TAC] THEN
  ASM_SIMP_TAC[KM_POISSON_COSET; KM_POISSON_DUAL] THEN
  MP_TAC(ISPECL
   [`&4 * &N * &d`; `real_of_int a0 / (&N * &d)`; `&1:real`;
    `real_of_int b0`; `&0:real`; `inv(&d):real`;
    `\(i:int,n:int).
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n / &d * real_of_int c0))`;
    `w:complex`; `z:complex`] KM_POISSON_MIDDLE) THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM; KM_POISSON_PHASE_NORM; REAL_LE_REFL;
                  REAL_INV_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  MATCH_MP_TAC(MESON[]
   `a = u /\ k1 * k2 * g = r
    ==> u = k2 * g ==> k1 * a = (r:complex)`) THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `d:num`; `w:complex`; `Im z`]
        KM_POISSON_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `g = h
    ==> k1 * a * b = e * q * k3
        ==> k1 * a * b * g = e * q * k3 * (h:complex)`) THEN
  GEN_REWRITE_TAC RAND_CONV
   [GSYM(CONJUNCT2(SPEC_ALL FAMILY_SUM_INT_TRIPLES_QUARTER_TURN))] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The dual weight, and the inversion formula for a weight with the          *)
(* periods N d, 2 N d, d: the kernel is linear in the weight, a periodic     *)
(* weight is a combination of the indicators of the cosets of d L, and the   *)
(* combination of the characters with the same coefficients is the dual      *)
(* weight.                                                                   *)
(* ------------------------------------------------------------------------- *)

let km_dual_weight = new_definition
 `km_dual_weight (N:num) (d:num) (W:int#int#int->complex)
                 (a':int,b':int,c':int) =
        if (&N:int) divides a'
        then vsum {(a:int,b:int,c:int) |
                     &0 <= a /\ a < &(N * d) /\
                     &0 <= b /\ b < &(2 * N * d) /\
                     &0 <= c /\ c < &d}
                  (\(a,b,c).
                       W(a,b,c) *
                       cexp(--(Cx(&2) * Cx pi * ii *
                               Cx(real_of_int
                                    (b * b' - &2 * a * c' - &2 * a' * c) /
                                  &(2 * N * d)))))
        else Cx(&0)`;;

let KM_POISSON_LINEAR = prove
 (`!m (k:A->bool) (c:A->complex) (V:A->int#int#int->complex) w z.
        &0 < m /\ FINITE k /\ (!i q. i IN k ==> norm(V i q) <= &1) /\
        w IN upper_halfplane /\ z IN upper_halfplane
        ==> theta_km_gen m (\q. vsum k (\i. c i * V i q)) w z =
            vsum k (\i. c i * theta_km_gen m (V i) w z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_km_gen] THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> family_summable (:int#int#int)
              (\q. (V:A->int#int#int->complex) i q * km_term m q w z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC KM_TERM_SUMMABLE THEN
    EXISTS_TAC `&1` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; GSYM COMPLEX_MUL_ASSOC; FAMILY_SUM_VSUM;
    FAMILY_SUMMABLE_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[FAMILY_SUM_COMPLEX_LMUL]);;

let KM_POISSON_COSETS = prove
 (`!N d W w z.
        ~(N = 0) /\ ~(d = 0) /\
        (!a b c. W(a + &(N * d),b,c) = W(a,b,c)) /\
        (!a b c. W(a,b + &(2 * N * d),c) = W(a,b,c)) /\
        (!a b c. W(a,b,c + &d) = W(a,b,c)) /\
        w IN upper_halfplane /\ z IN upper_halfplane
        ==> theta_km_gen (&4 * &N * &d) W w z =
            vsum {(a:int,b:int,c:int) |
                    &0 <= a /\ a < &(N * d) /\
                    &0 <= b /\ b < &(2 * N * d) /\
                    &0 <= c /\ c < &d}
                 (\(a0,b0,c0).
                      W(a0,b0,c0) *
                      theta_km_gen (&4 * &N * &d)
                        (\(a,b,c). if (a == a0) (mod &(N * d)) /\
                                      (b == b0) (mod &(2 * N * d)) /\
                                      (c == c0) (mod &d)
                                   then Cx(&1) else Cx(&0))
                        w z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&4 * &N * &d`;
    `{(a:int,b:int,c:int) |
        &0 <= a /\ a < &(N * d) /\ &0 <= b /\ b < &(2 * N * d) /\
        &0 <= c /\ c < &d}`;
    `W:int#int#int->complex`;
    `\(a0:int,b0:int,c0:int) (a:int,b:int,c:int).
        if (a == a0) (mod &(N * d)) /\ (b == b0) (mod &(2 * N * d)) /\
           (c == c0) (mod &d)
        then Cx(&1) else Cx(&0)`;
    `w:complex`; `z:complex`] KM_POISSON_LINEAR) THEN
  ASM_SIMP_TAC[KM_POISSON_BOX_FINITE; REAL_LT_MUL; REAL_OF_NUM_LT; LT_NZ;
    ARITH] THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_SMT_TAC[COMPLEX_NORM_CX];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `x = x' /\ y' = y ==> x' = y' ==> x = (y:complex)`) THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`] THEN
    MP_TAC(ISPECL
     [`W:int#int#int->complex`; `&(N * d):int`; `&(2 * N * d):int`;
      `&d:int`] KM_POISSON_BOX_PERIODIC) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ; MULT_EQ_0; ARITH_EQ] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
    ASM_SMT_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]]);;

let KM_POISSON_DUAL_WEIGHT = prove
 (`!N d W w z.
        ~(N = 0) /\ ~(d = 0) /\
        w IN upper_halfplane /\ z IN upper_halfplane
        ==> theta_km_gen (&4 * &N * &d) (km_dual_weight N d W) w z =
            vsum {(a:int,b:int,c:int) |
                    &0 <= a /\ a < &(N * d) /\
                    &0 <= b /\ b < &(2 * N * d) /\
                    &0 <= c /\ c < &d}
                 (\(a0,b0,c0).
                      W(a0,b0,c0) *
                      theta_km_gen (&4 * &N * &d)
                        (\(a,b,c). if (&N:int) divides a
                                   then cexp(--(Cx(&2) * Cx pi * ii *
                                                Cx(real_of_int
                                                     (b0 * b - &2 * a0 * c -
                                                      &2 * a * c0) /
                                                   &(2 * N * d))))
                                   else Cx(&0))
                        w z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&4 * &N * &d`;
    `{(a:int,b:int,c:int) |
        &0 <= a /\ a < &(N * d) /\ &0 <= b /\ b < &(2 * N * d) /\
        &0 <= c /\ c < &d}`;
    `W:int#int#int->complex`;
    `\(a0:int,b0:int,c0:int) (a:int,b:int,c:int).
        if (&N:int) divides a
        then cexp(--(Cx(&2) * Cx pi * ii *
                     Cx(real_of_int(b0 * b - &2 * a0 * c - &2 * a * c0) /
                        &(2 * N * d))))
        else Cx(&0)`;
    `w:complex`; `z:complex`] KM_POISSON_LINEAR) THEN
  ASM_SIMP_TAC[KM_POISSON_BOX_FINITE; REAL_LT_MUL; REAL_OF_NUM_LT; LT_NZ;
    ARITH] THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_SMT_TAC[COMPLEX_NORM_CX;
     KM_POISSON_PHASE_NORM];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `x = x' /\ y' = y ==> x' = y' ==> x = (y:complex)`) THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; km_dual_weight] THEN
    MAP_EVERY X_GEN_TAC [`a':int`; `b':int`; `c':int`] THEN
    COND_CASES_TAC THENL
     [AP_TERM_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM];
      ASM_SIMP_TAC[COMPLEX_VEC_0; VSUM_EQ_0; FORALL_PAIR_THM;
        COMPLEX_MUL_RZERO]];
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]]);;

let THETA_KM_GEN_INVERSION = prove
 (`!N d W w z.
        ~(N = 0) /\ ~(d = 0) /\
        (!a b c. W(a + &(N * d),b,c) = W(a,b,c)) /\
        (!a b c. W(a,b + &(2 * N * d),c) = W(a,b,c)) /\
        (!a b c. W(a,b,c + &d) = W(a,b,c)) /\
        w IN upper_halfplane /\ z IN upper_halfplane
        ==> theta_km_gen (&4 * &N * &d) W (--inv w) z =
            cexp(Cx pi * ii / Cx(&4)) * csqrt w pow 3 /
            Cx(sqrt(&(2 * N)) * sqrt(&d) pow 3) *
            theta_km_gen (&4 * &N * &d) (km_dual_weight N d W) w z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `--inv w IN upper_halfplane` ASSUME_TAC THENL
   [UNDISCH_TAC `w IN upper_halfplane` THEN
    REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_NEG; IM_COMPLEX_INV_LT_0;
                REAL_ARITH `&0 < --x <=> x < &0`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[KM_POISSON_COSETS; KM_POISSON_DUAL_WEIGHT] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; KM_POISSON_BOX_FINITE] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a0:int`; `b0:int`; `c0:int`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[KM_POISSON] THEN
  MATCH_ACCEPT_TAC(COMPLEX_RING `x * e * q * t = e * q * x * t:complex`));;
