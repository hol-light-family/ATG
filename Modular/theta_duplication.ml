(* ========================================================================= *)
(* Landen's duplication formulas for the theta series.                       *)
(*                                                                           *)
(* In the classical notation, with the three theta constants                 *)
(*                                                                           *)
(*   theta_3(v) = the sum over all integers n of exp(pi i n^2 v),            *)
(*   theta_4(v) = the sum of the (-1)^n exp(pi i n^2 v) = theta_3(v + 1),    *)
(*   theta_2(v) = the sum of the exp(pi i (n + 1/2)^2 v),                    *)
(*                                                                           *)
(* the formulas are                                                          *)
(*                                                                           *)
(*   2 theta_3(2 v)^2 = theta_3(v)^2 + theta_4(v)^2,                         *)
(*   theta_4(2 v)^2 = theta_3(v) theta_4(v),                                 *)
(*   theta_2(v)^2 = 2 theta_2(2 v) theta_3(2 v).                             *)
(*                                                                           *)
(* Here they are stated for jacobi_theta z = theta_3(2 z), the sum of the    *)
(* exp(2 pi i n^2 z) (Modular/theta.ml), at the points z of the upper        *)
(* half-plane, &0 < Im z. Then theta_4(2 z) = jacobi_theta(z + 1/2), and the *)
(* terms of odd index give theta_2(8 z) = jacobi_theta z -                   *)
(* jacobi_theta(4 z):                                                        *)
(*   JACOBI_THETA_DUPLICATION:                                               *)
(*     2 jacobi_theta(2 z)^2 = jacobi_theta(z)^2 + jacobi_theta(z + 1/2)^2.  *)
(*   JACOBI_THETA_HALF_SHIFT_DUPLICATION:                                    *)
(*     jacobi_theta(2 z + 1/2)^2 = jacobi_theta(z) jacobi_theta(z + 1/2).    *)
(*   JACOBI_THETA_ODD_DUPLICATION:                                           *)
(*     (jacobi_theta z - jacobi_theta(4 z))^2 =                              *)
(*     2 (jacobi_theta(2 z) - jacobi_theta(8 z)) jacobi_theta(8 z).          *)
(*                                                                           *)
(* The first two are instances of one identity for two points w and z of the *)
(* upper half-plane:                                                         *)
(*   LANDEN_FAMILY_SUMS: the sum over all pairs (x,y) of integers of the     *)
(*     exp(2 pi i ((x + y)^2 w + (x - y)^2 z)), as the sum of a family over  *)
(*     (:int#int) in the sense of Multivariate/family_sums.ml, is            *)
(*     (jacobi_theta(w) jacobi_theta(z) +                                    *)
(*      jacobi_theta(w + 1/2) jacobi_theta(z + 1/2)) / 2.                    *)
(*   LANDEN_FAMILY_SUMS_MUL: jacobi_theta(w) jacobi_theta(z) is the sum over *)
(*     all pairs (m,n) of the exp(2 pi i (m^2 w + n^2 z)).                   *)
(*   LANDEN_FAMILY_SUMS_REINDEX: a summable family over the pairs (m,n) of   *)
(*     integers whose terms with m + n odd are zero has the same sum as the  *)
(*     family of its terms of index (x + y,x - y) over all pairs (x,y).      *)
(*                                                                           *)
(* Method. The products jacobi_theta(w) jacobi_theta(z) and                  *)
(* jacobi_theta(w + 1/2) jacobi_theta(z + 1/2) are sums over the pairs       *)
(* (m,n), with the terms exp(2 pi i (m^2 w + n^2 z)) and (-1)^(m + n) times  *)
(* these. In the sum of the two families the terms with m + n odd cancel and *)
(* those with m + n even are doubled, and the pairs with m + n even are the  *)
(* (x + y,x - y), each for exactly one pair (x,y). For w = z the identity    *)
(* (x + y)^2 + (x - y)^2 = 2 x^2 + 2 y^2 turns the sum over (x,y) into       *)
(* jacobi_theta(2 z)^2. For the points z and z + 1/2 the second product is   *)
(* jacobi_theta(z + 1/2) jacobi_theta(z + 1), which is the first one by the  *)
(* period 1, and the exponent is 2 pi i (x^2 + y^2) (2 z + 1/2) minus        *)
(* 2 pi i x y, so that the sum over (x,y) is jacobi_theta(2 z + 1/2)^2. The  *)
(* third formula follows from the first two by JACOBI_THETA_HALF_SHIFT at z  *)
(* and at 2 z: with a = jacobi_theta z, c = jacobi_theta(z + 1/2),           *)
(* d = jacobi_theta(2 z) and g = jacobi_theta(2 z + 1/2) it is               *)
(* (a - c)^2 = 2 (d - g) (d + g).                                            *)
(*                                                                           *)
(* Sources: E. T. Whittaker and G. N. Watson, A Course of Modern Analysis,   *)
(* section 21.52 (Landen's type of transformation); J. M. Borwein and        *)
(* P. B. Borwein, Pi and the AGM, section 2.1.                               *)
(* ========================================================================= *)

needs "Modular/theta.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The terms. Adding 1/2 to both points multiplies the term of index (m,n)   *)
(* by (-1)^(m + n): by 1 at the pairs (x + y,x - y), by -1 at the pairs      *)
(* (m,2 k + 1 - m).                                                          *)
(* ------------------------------------------------------------------------- *)

let LANDEN_TERM_EVEN = prove
 (`!x y w z.
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(x + y)) pow 2 *
             (w + Cx(&1 / &2))) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(x - y)) pow 2 *
             (z + Cx(&1 / &2))) =
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(x + y)) pow 2 * w) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(x - y)) pow 2 * z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM CEXP_ADD; CEXP_EQ] THEN
  EXISTS_TAC `real_of_int(x pow 2 + y pow 2)` THEN
  REWRITE_TAC[INTEGER_REAL_OF_INT; int_add_th; int_sub_th; int_pow_th; CX_ADD;
    CX_SUB; CX_POW; CX_MUL; CX_DIV] THEN
  CONV_TAC COMPLEX_FIELD);;

let LANDEN_TERM_ODD = prove
 (`!m k w z.
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int m) pow 2 *
             (w + Cx(&1 / &2))) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&2 * k + &1 - m)) pow 2 *
             (z + Cx(&1 / &2))) =
        --(cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int m) pow 2 * w) *
           cexp(Cx(&2) * Cx pi * ii *
                Cx(real_of_int(&2 * k + &1 - m)) pow 2 * z))`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING `a = b * --Cx(&1) ==> a = --b`) THEN
  REWRITE_TAC[GSYM CEXP_II_PI; GSYM CEXP_ADD; CEXP_EQ] THEN
  EXISTS_TAC
   `real_of_int(m pow 2 + &2 * k pow 2 + &2 * k - &2 * m * k - m)` THEN
  REWRITE_TAC[INTEGER_REAL_OF_INT; int_add_th; int_sub_th; int_mul_th;
    int_pow_th; int_of_num_th; CX_ADD; CX_SUB; CX_POW; CX_MUL; CX_DIV] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The terms of index (x + y,x - y) at the points (z,z) and (z,z + 1/2).     *)
(* ------------------------------------------------------------------------- *)

let LANDEN_TERM_DOUBLE = prove
 (`!x y z.
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(x + y)) pow 2 * z) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(x - y)) pow 2 * z) =
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int x) pow 2 * Cx(&2) * z) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int y) pow 2 * Cx(&2) * z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_add_th; int_sub_th; CX_ADD; CX_SUB] THEN
  CONV_TAC COMPLEX_RING);;

let LANDEN_TERM_HALF_SHIFT = prove
 (`!x y z.
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(x + y)) pow 2 * z) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(x - y)) pow 2 *
             (z + Cx(&1 / &2))) =
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int x) pow 2 *
             (Cx(&2) * z + Cx(&1 / &2))) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int y) pow 2 *
             (Cx(&2) * z + Cx(&1 / &2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM CEXP_ADD; CEXP_EQ] THEN
  EXISTS_TAC `real_of_int(--(x * y))` THEN
  REWRITE_TAC[INTEGER_REAL_OF_INT; int_add_th; int_sub_th; int_mul_th;
    int_neg_th; CX_ADD; CX_SUB; CX_NEG; CX_MUL; CX_DIV] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The change of variables (x,y) |-> (x + y,x - y) on the pairs of integers. *)
(* It is injective, and a pair (m,n) outside its image is (m,2 k + 1 - m)    *)
(* for some k.                                                               *)
(* ------------------------------------------------------------------------- *)

let LANDEN_FAMILY_SUMS_REINDEX = prove
 (`!f:int#int->real^N l.
        (!m k. f(m,&2 * k + &1 - m) = vec 0) /\ (f family_sums l) (:int#int)
        ==> ((\(x,y). f(x + y,x - y)) family_sums l) (:int#int)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\(x:int,y:int). x + y,x - y`; `(:int#int)`; `f:int#int->real^N`;
    `l:real^N`] FAMILY_SUMS_REINDEX) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; IN_UNIV] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:int#int->real^N) o (\(x:int,y:int). x + y,x - y) =
    (\(x,y). f(x + y,x - y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`(:int#int)`; `IMAGE (\(x:int,y:int). x + y,x - y) (:int#int)`;
    `f:int#int->real^N`; `l:real^N`] FAMILY_SUMS_SUPERSET) THEN
  ASM_REWRITE_TAC[SUBSET_UNIV; IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_IMAGE; EXISTS_PAIR_THM; PAIR_EQ;
              IN_UNIV] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?k:int. n = &2 * k + &1 - m` (CHOOSE_THEN SUBST1_TAC) THENL
   [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`m + n:int`; `&2:int`] INT_DIVISION) THEN
  ABBREV_TAC `k:int = (m + n) div &2` THEN
  STRIP_TAC THEN EXISTS_TAC `k:int` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:int`; `m - k:int`] o
    REWRITE_RULE[NOT_EXISTS_THM]) THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The product of the theta series at two points, as a sum over the pairs of *)
(* integers.                                                                 *)
(* ------------------------------------------------------------------------- *)

let LANDEN_FAMILY_SUMS_MUL = prove
 (`!w z. &0 < Im w /\ &0 < Im z
         ==> ((\(m,n). cexp(Cx(&2) * Cx pi * ii *
                            Cx(real_of_int m) pow 2 * w) *
                       cexp(Cx(&2) * Cx pi * ii *
                            Cx(real_of_int n) pow 2 * z))
              family_sums jacobi_theta w * jacobi_theta z) (:int#int)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(:int)`; `(:int)`;
    `\m. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int m) pow 2 * w)`;
    `\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) pow 2 * z)`;
    `jacobi_theta w`; `jacobi_theta z`] FAMILY_SUMS_COMPLEX_MUL) THEN
  ASM_SIMP_TAC[FAMILY_SUMS_JACOBI_THETA; CROSS_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* The identity for two points: the sum of the terms of index (x + y,x - y)  *)
(* is half the sum of the products of the theta series at (w,z) and at       *)
(* (w + 1/2,z + 1/2).                                                        *)
(* ------------------------------------------------------------------------- *)

let LANDEN_FAMILY_SUMS = prove
 (`!w z. &0 < Im w /\ &0 < Im z
         ==> ((\(x,y). cexp(Cx(&2) * Cx pi * ii *
                            Cx(real_of_int(x + y)) pow 2 * w) *
                       cexp(Cx(&2) * Cx pi * ii *
                            Cx(real_of_int(x - y)) pow 2 * z))
              family_sums
              (jacobi_theta w * jacobi_theta z +
               jacobi_theta(w + Cx(&1 / &2)) *
               jacobi_theta(z + Cx(&1 / &2))) / Cx(&2)) (:int#int)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w + Cx(&1 / &2)`; `z + Cx(&1 / &2)`]
    LANDEN_FAMILY_SUMS_MUL) THEN
  MP_TAC(SPEC_ALL LANDEN_FAMILY_SUMS_MUL) THEN
  ASM_REWRITE_TAC[IM_ADD; IM_CX; REAL_ADD_RID; IMP_IMP] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&2)` o MATCH_MP FAMILY_SUMS_COMPLEX_DIV o
    MATCH_MP FAMILY_SUMS_ADD) THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ_ALT] LANDEN_FAMILY_SUMS_REINDEX)) THEN
  REWRITE_TAC[LANDEN_TERM_ODD; LANDEN_TERM_EVEN; COMPLEX_VEC_0;
    COMPLEX_FIELD `(a + --a) / Cx(&2) = Cx(&0)`;
    COMPLEX_FIELD `(a + a) / Cx(&2) = a`]);;

(* ------------------------------------------------------------------------- *)
(* The duplication formulas.                                                 *)
(* ------------------------------------------------------------------------- *)

let JACOBI_THETA_DUPLICATION = prove
 (`!z. &0 < Im z
       ==> Cx(&2) * jacobi_theta(Cx(&2) * z) pow 2 =
           jacobi_theta z pow 2 + jacobi_theta(z + Cx(&1 / &2)) pow 2`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `a * a = (b * b + c * c) / Cx(&2)
    ==> Cx(&2) * a pow 2 = b pow 2 + c pow 2`) THEN
  MATCH_MP_TAC(ISPEC `(:int#int)` FAMILY_SUMS_UNIQUE) THEN
  EXISTS_TAC
   `\(x,y). cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(x + y)) pow 2 * z) *
            cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(x - y)) pow 2 * z)` THEN
  ASM_SIMP_TAC[LANDEN_FAMILY_SUMS; LANDEN_TERM_DOUBLE] THEN
  MATCH_MP_TAC LANDEN_FAMILY_SUMS_MUL THEN
  ASM_SIMP_TAC[IM_MUL_CX; REAL_LT_MUL; REAL_ARITH `&0 < &2`]);;

let JACOBI_THETA_HALF_SHIFT_DUPLICATION = prove
 (`!z. &0 < Im z
       ==> jacobi_theta(Cx(&2) * z + Cx(&1 / &2)) pow 2 =
           jacobi_theta z * jacobi_theta(z + Cx(&1 / &2))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `a * a = (b * c + c * b) / Cx(&2) ==> a pow 2 = b * c`) THEN
  MATCH_MP_TAC(ISPEC `(:int#int)` FAMILY_SUMS_UNIQUE) THEN
  EXISTS_TAC
   `\(x,y). cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(x + y)) pow 2 * z) *
            cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(x - y)) pow 2 *
                 (z + Cx(&1 / &2)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LANDEN_TERM_HALF_SHIFT] THEN
    ASM_SMT_TAC[LANDEN_FAMILY_SUMS_MUL; IM_ADD; IM_CX; IM_MUL_CX];
    MP_TAC(SPECL [`z:complex`; `z + Cx(&1 / &2)`] LANDEN_FAMILY_SUMS) THEN
    ASM_REWRITE_TAC[IM_ADD; IM_CX; REAL_ADD_RID] THEN
    SUBGOAL_THEN
     `jacobi_theta((z + Cx(&1 / &2)) + Cx(&1 / &2)) = jacobi_theta z`
     (fun th -> REWRITE_TAC[th]) THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM JACOBI_THETA_PERIODIC] THEN
    AP_TERM_TAC THEN REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD]);;

let JACOBI_THETA_ODD_DUPLICATION = prove
 (`!z. &0 < Im z
       ==> (jacobi_theta z - jacobi_theta(Cx(&4) * z)) pow 2 =
           Cx(&2) * (jacobi_theta(Cx(&2) * z) - jacobi_theta(Cx(&8) * z)) *
           jacobi_theta(Cx(&8) * z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL JACOBI_THETA_DUPLICATION) THEN
  MP_TAC(SPEC_ALL JACOBI_THETA_HALF_SHIFT_DUPLICATION) THEN
  MP_TAC(SPEC `Cx(&2) * z` JACOBI_THETA_HALF_SHIFT) THEN
  MP_TAC(SPEC_ALL JACOBI_THETA_HALF_SHIFT) THEN
  ASM_SIMP_TAC[IM_MUL_CX; REAL_LT_MUL; REAL_ARITH `&0 < &2`;
    COMPLEX_RING `Cx(&4) * Cx(&2) * z = Cx(&8) * z`] THEN
  CONV_TAC COMPLEX_RING);;
