(* ========================================================================= *)
(* The comparison statement of the genus criterion, from the Heegner points  *)
(* of level 32 on y^2 = x^3 + 4 x to those of level 64 on y^2 = x^3 - x.     *)
(*                                                                           *)
(* Let E be the curve y^2 = x^3 - x and A the curve y^2 = x^3 + 4 x over     *)
(* the complex numbers (tyz_curve complex_ring, curve_a32), and phi the      *)
(* 2-isogeny (x,y) |-> (y^2/x^2, y (x^2 + 1)/x^2) from E to A, a             *)
(* homomorphism of groups with kernel {O, (0,0)} (ec_isog2 complex_ring      *)
(* (Cx(&0),--Cx(&1)); CURVE_A32_ISOGENY of Congruent/modparam.ml). For a     *)
(* squarefree N = 7 (mod 8) and an ideal class a of K = Q(sqrt(-N)),         *)
(* heegner_y0 N a is the Heegner point of level 64 on E and heegner_x0 N a   *)
(* the Heegner point of level 32 on A of the class a                         *)
(* (Congruent/heegnerfamily.ml), and                                         *)
(*                                                                           *)
(*      phi(heegner_y0 N a) = heegner_x0 N a + heegner_x0 N (a [pp]^-1)      *)
(*                                                                           *)
(* for the prime pp of K above 2 of their definition (HEEGNER_Y0_ISOGENY).   *)
(*                                                                           *)
(* The comparison statement for the points x = heegner_x0 of A               *)
(* (HEEGNER_COMPARISON32_X0 of Congruent/comparison.ml): for squarefree      *)
(* d0 d1 with d0 = 7 and d1 = 1 modulo 8, d1 > 1, there are an odd M and an  *)
(* integer l of the parity of tyz1_genus_sum genus_class_number d1 such      *)
(* that in A                                                                 *)
(*       M * (the sum of the chi(a) x (d0 d1) a over the classes a of        *)
(*            Q(sqrt(-d0 d1)), chi the genus character of d1)                *)
(*         - 2^omega(d1) * l * (the sum of the x d0 b over the classes b     *)
(*            of Q(sqrt(-d0)))                                               *)
(* is a point of finite order, omega(d1) being the number of primes of d1.   *)
(* This is the statement heegner_comparison of Congruent/inputs.ml for a     *)
(* family x of points of A in the place of a family of points of E, with     *)
(* the two sums written out. This file has the lemmas on phi by which it is  *)
(* carried to the points heegner_y0 of E; the transfer itself is             *)
(* HEEGNER_COMPARISON_Y0 of Congruent/comparison.ml.                         *)
(*                                                                           *)
(* The theorems:                                                             *)
(*                                                                           *)
(*   HEEGNER_CHARACTER_POINT_ISOGENY   for a divisor d = 1 (mod 8) of N and  *)
(*     the genus character chi of d,                                         *)
(*       phi(the sum of the chi(a) heegner_y0 N a)                           *)
(*         = 2 (the sum of the chi(a) heegner_x0 N a),                       *)
(*     the sums over all classes a of K;                                     *)
(*   HEEGNER_TRACE_ISOGENY   the same without the character:                 *)
(*     phi(heegner_trace heegner_y0 N) = 2 (the sum of the heegner_x0 N a);  *)
(*   HC32_TORSION_PREIMAGE   a point of E whose image under phi has finite   *)
(*     order has finite order.                                               *)
(*                                                                           *)
(* With these, HEEGNER_COMPARISON_Y0 derives heegner_comparison heegner_y0   *)
(* from the statement for heegner_x0 (with the same M and l).                *)
(*                                                                           *)
(* Proofs. chi is a character of the class group with the values 1 and -1,   *)
(* and chi([pp]) = 1 because d = 1 (mod 8) (GENUS_CHARACTER_MUL and          *)
(* GENUS_CHARACTER_PRIME_TWO of ANT/genus_characters.ml). So the sum of the  *)
(* chi(a) x(a [pp]^-1) is the sum of the chi(a) x(a) in another order, and   *)
(* phi maps the sum of the chi(a) y(a) to twice the sum of the chi(a) x(a)   *)
(* (HC32_SUM_TWICE, for a homomorphism of abelian groups and families        *)
(* indexed by a finite group). For N = d0 d1, with X the character sums of   *)
(* d1 and T the traces of d0 on the two curves and an integer c, this gives  *)
(* phi(M X_E - c T_E) = 2 (M X_A - c T_A), a point of finite order if        *)
(* M X_A - c T_A is one; and a point of E whose image under phi has finite   *)
(* order has finite order, the kernel of phi being finite                    *)
(* (HC32_TORSION_PREIMAGE; HC32_FINITE_ORDER_PREIMAGE for a homomorphism of  *)
(* groups whose kernel is a torsion group).                                  *)
(*                                                                           *)
(* The curve A is the modular curve X_0(32), so that the points              *)
(* heegner_x0 N a are Heegner points of the modular curve itself;            *)
(* HEEGNER_COMPARISON_Y0 carries the comparison statement for them to the    *)
(* points of level 64 on E, in the form heegner_comparison from which,       *)
(* together with heegner_points, the genus criterion follows by the          *)
(* induction of Congruent/criterion.ml (TYZ7_GENUS_CRITERION of              *)
(* Congruent/comparison.ml).                                                 *)
(*                                                                           *)
(* Lemmas of general use: HC32_FINITE_ORDER_POW, HC32_FINITE_ORDER_PREIMAGE, *)
(* HC32_DIV_POW, HC32_SUM_TWICE (groups); HC32_GENUS_CHARACTER_DIV (genus    *)
(* characters of an imaginary quadratic field).                              *)
(*                                                                           *)
(* Sources: Y. Tian, X. Yuan, S. Zhang, "Genus periods, genus points and     *)
(* congruent number problem", Asian J. Math. 21 (2017) (the comparison of    *)
(* the character sums with the trace); B. Gross, "Heegner points on          *)
(* X_0(N)", in: Modular forms, Ellis Horwood 1984 (Heegner points and the    *)
(* maps between modular curves of different levels); J. Silverman and        *)
(* J. Tate, "Rational points on elliptic curves", III.4 (the 2-isogeny).     *)
(* ========================================================================= *)

needs "Congruent/heegnerfamily.ml";;
needs "Congruent/galois.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Elements of finite order of a group: a power of one is one, and so is an  *)
(* element whose image under a homomorphism has finite order, if the kernel  *)
(* of the homomorphism is a torsion group.                                   *)
(* ------------------------------------------------------------------------- *)

let HC32_FINITE_ORDER_POW = prove
 (`!(G:A group) x n.
        x IN group_carrier G /\ ~(group_element_order G x = 0)
        ==> ~(group_element_order G (group_pow G x n) = 0)`,
  ASM_SMT_TAC[GROUP_ELEMENT_ORDER_POW_DIVIDES; DIVIDES_ZERO]);;

let HC32_FINITE_ORDER_PREIMAGE = prove
 (`!(G:A group) (H:B group) (f:A->B) x.
        group_homomorphism(G,H) f /\
        (!z. z IN group_carrier G /\ f z = group_id H
             ==> ~(group_element_order G z = 0)) /\
        x IN group_carrier G /\ ~(group_element_order H (f x) = 0)
        ==> ~(group_element_order G x = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:A->B) x IN group_carrier H` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW; GROUP_POW; GROUP_POW_EQ_ID; DIVIDES_REFL;
    GROUP_ELEMENT_ORDER_POW_GEN; DIV_0]);;

(* ------------------------------------------------------------------------- *)
(* In an abelian group, (x^n)^m / (t^n)^c = (x^m / t^c)^n for natural        *)
(* numbers n, m and an integer c.                                            *)
(* ------------------------------------------------------------------------- *)

let HC32_DIV_POW = prove
 (`!(G:A group) x t n m c.
        abelian_group G /\ x IN group_carrier G /\ t IN group_carrier G
        ==> group_div G (group_pow G (group_pow G x n) m)
                        (group_zpow G (group_pow G t n) c) =
            group_pow G (group_div G (group_pow G x m) (group_zpow G t c)) n`,
  ASM_SMT_TAC[GROUP_NPOW; ABELIAN_GROUP_DIV_ZPOW; GROUP_ZPOW;
    GROUP_ZPOW_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Sums over a finite group C. Let f be a homomorphism of abelian groups     *)
(* from G to H, p an element of C, and y, x families of elements of G and    *)
(* of H indexed by C with f(y a) = x a + x(a p) (written additively); let    *)
(* chi be an integer-valued function on C with chi(a p) = chi a. Then f      *)
(* maps the sum of the chi(a) y a to twice the sum of the chi(a) x a.        *)
(* ------------------------------------------------------------------------- *)

let HC32_SUM_TWICE = prove
 (`!(G:A group) (H:B group) (C:K group) (f:A->B) (y:K->A) (x:K->B)
    (chi:K->int) (p:K).
        abelian_group G /\ abelian_group H /\
        FINITE(group_carrier C) /\ p IN group_carrier C /\
        group_homomorphism(G,H) f /\
        (!a. a IN group_carrier C ==> y a IN group_carrier G) /\
        (!a. a IN group_carrier C ==> x a IN group_carrier H) /\
        (!a. a IN group_carrier C ==> chi(group_mul C a p) = chi a) /\
        (!a. a IN group_carrier C
             ==> f(y a) = group_mul H (x a) (x(group_mul C a p)))
        ==> f(group_sum G (group_carrier C)
                (\a. group_zpow G (y a) (chi a))) =
            group_pow H
              (group_sum H (group_carrier C)
                (\a. group_zpow H (x a) (chi a))) 2`,
  REPEAT STRIP_TAC THEN SIMP_TAC[GROUP_POW_2; GROUP_SUM] THEN
  MP_TAC(ISPECL
   [`H:B group`; `C:K group`; `\a:K. group_zpow H ((x:K->B) a) (chi a)`;
    `p:K`] HGA_GROUP_SUM_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
  MATCH_MP_TAC HYF_SUM_HOMOMORPHISM_MUL THEN
  ASM_SIMP_TAC[GROUP_ZPOW; GROUP_MUL; GROUP_HOMOMORPHISM_ZPOW;
               ABELIAN_GROUP_MUL_ZPOW]);;

(* ------------------------------------------------------------------------- *)
(* Genus characters of an imaginary quadratic field: chi_d(a b^-1) =         *)
(* chi_d(a) for a class b with chi_d(b) = 1. In Q(sqrt(-N)), N = 7 (mod 8),  *)
(* a prime ideal above 2 has a class, at which chi_d is 1 for the divisors   *)
(* d = 1 (mod 8) of N.                                                       *)
(* ------------------------------------------------------------------------- *)

let HC32_GENUS_CHARACTER_DIV = prove
 (`!(k:A ring) x n d a b.
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &n) /\
        squarefree n /\ d divides n /\ ODD d /\
        a IN group_carrier(class_group(ring_of_integers k)) /\
        b IN group_carrier(class_group(ring_of_integers k)) /\
        genus_character k d b = &1
        ==> genus_character k d
              (group_mul (class_group(ring_of_integers k)) a
                (group_inv (class_group(ring_of_integers k)) b)) =
            genus_character k d a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x:A`; `n:num`; `d:num`;
    `group_mul (class_group(ring_of_integers k)) a
       (group_inv (class_group(ring_of_integers k)) b):(A->bool)->bool`;
    `b:(A->bool)->bool`] GENUS_CHARACTER_MUL) THEN
  ASM_SMT_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
    GROUP_MUL_RID]);;

let HC32_CONG_1_MOD_8 = prove
 (`!d. (d == 1) (mod 8) ==> (d == 1) (mod 4) /\ ODD d`,
  GEN_TAC THEN REWRITE_TAC[CONG; ODD_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`d:num`; `4`; `2`] MOD_MOD) THEN
  MP_TAC(SPECL [`d:num`; `2`; `4`] MOD_MOD) THEN
  ASM_SMT_TAC[]);;

let HC32_PRIME_TWO_CLASS = prove
 (`!N d P.
        squarefree N /\ (N == 7) (mod 8) /\
        d divides N /\ (d == 1) (mod 8) /\
        prime_ideal (ring_of_integers(imq_field N)) P /\ Cx(&2) IN P
        ==> ideal_class (ring_of_integers(imq_field N)) P IN
            group_carrier(class_group(ring_of_integers(imq_field N))) /\
            genus_character (imq_field N) d
              (ideal_class (ring_of_integers(imq_field N)) P) = &1`,
  ASM_SMT_TAC[IMQ_FIELD; HC32_CONG_1_MOD_8; IDEAL_CLASS_IN_CLASS_GROUP;
    DEDEKIND_RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS;
    HGA_IMQ_OPS; CX_INJ; GENUS_CHARACTER_PRIME_TWO]);;

(* ------------------------------------------------------------------------- *)
(* The 2-isogeny on the sums of the Heegner points: it maps the sum of the   *)
(* chi(a) heegner_y0 N a, chi the genus character of a divisor d = 1         *)
(* (mod 8) of N, to twice the sum of the chi(a) heegner_x0 N a, and the      *)
(* trace of the heegner_y0 N a to twice the trace of the heegner_x0 N a.     *)
(* ------------------------------------------------------------------------- *)

let HC32_POINTS = prove
 (`!N c. squarefree N /\ (N == 7) (mod 8) /\
         c IN group_carrier(class_group(ring_of_integers(imq_field N)))
         ==> heegner_y0 N c IN
             group_carrier(ec_group(tyz_curve complex_ring)) /\
             heegner_x0 N c IN group_carrier(ec_group curve_a32)`,
  ASM_SMT_TAC[HEEGNER_Y0_CURVE; IMQ_TYZ_GROUP; CURVE_A32_GROUP; IN]);;

let HEEGNER_CHARACTER_POINT_ISOGENY = prove
 (`!N d. squarefree N /\ (N == 7) (mod 8) /\ d divides N /\ (d == 1) (mod 8)
        ==> ec_isog2 complex_ring (Cx(&0),--Cx(&1))
              (heegner_character_point heegner_y0 N d) =
            group_pow (ec_group curve_a32)
              (group_sum (ec_group curve_a32)
                (group_carrier(class_group(ring_of_integers(imq_field N))))
                (\a. group_zpow (ec_group curve_a32) (heegner_x0 N a)
                                (genus_character (imq_field N) d a)))
              2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IMQ_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HC32_CONG_1_MOD_8) THEN
  MP_TAC(SPECL [`N:num`; `d:num`; `heegner_pp N 1`] HC32_PRIME_TWO_CLASS) THEN
  ASM_SIMP_TAC[HEEGNER_PP_PRIME_1] THEN STRIP_TAC THEN
  REWRITE_TAC[heegner_character_point] THEN
  MATCH_MP_TAC HC32_SUM_TWICE THEN ASM_SMT_TAC[IMQ_TYZ_GROUP; CURVE_A32_GROUP;
    CURVE_A32_ISOGENY; MODPARAM_A32_OPERATIONS; GROUP_INV; FINITE_CLASS_GROUP;
    HC32_POINTS; HEEGNER_Y0_ISOGENY; HC32_GENUS_CHARACTER_DIV]);;

let HEEGNER_TRACE_ISOGENY = prove
 (`!N. squarefree N /\ (N == 7) (mod 8)
      ==> ec_isog2 complex_ring (Cx(&0),--Cx(&1))
            (heegner_trace heegner_y0 N) =
          group_pow (ec_group curve_a32)
            (group_sum (ec_group curve_a32)
              (group_carrier(class_group(ring_of_integers(imq_field N))))
              (heegner_x0 N))
            2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IMQ_FIELD) THEN
  MP_TAC(SPECL [`N:num`; `1`] HEEGNER_CHARACTER_POINT_ISOGENY) THEN
  ASM_REWRITE_TAC[DIVIDES_1; CONG_REFL; heegner_character_point;
    heegner_trace] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
   [AP_TERM_TAC; AP_THM_TAC THEN AP_TERM_TAC] THEN
  ASM_SMT_TAC[GROUP_SUM_EQ; GENUS_CHARACTER_1; GROUP_ZPOW_1; HC32_POINTS]);;

(* ------------------------------------------------------------------------- *)
(* For the transfer of the comparison statement (HEEGNER_COMPARISON_Y0 of    *)
(* Congruent/comparison.ml). A point of E whose image under the 2-isogeny    *)
(* has finite order has finite order: the kernel {O, (0,0)} consists of      *)
(* points killed by 2.                                                       *)
(* ------------------------------------------------------------------------- *)

let HC32_TORSION_PREIMAGE = prove
 (`!u. u IN group_carrier(ec_group(tyz_curve complex_ring)) /\
       ~(group_element_order (ec_group curve_a32)
           (ec_isog2 complex_ring (Cx(&0),--Cx(&1)) u) = 0)
       ==> ~(group_element_order (ec_group(tyz_curve complex_ring)) u = 0)`,
  ASM_SMT_TAC[HC32_FINITE_ORDER_PREIMAGE; CURVE_A32_ISOGENY;
    MODPARAM_A32_OPERATIONS; GROUP_POW_EQ_ID; TYZ_CURVE_TWO_TORSION;
    IMQ_TYZ_GROUP; DIVIDES_ZERO]);;
