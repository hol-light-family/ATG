(* ========================================================================= *)
(* The theta series of Tunnell's ternary form, twisted by a cone character.  *)
(*                                                                           *)
(* Q0(x,y,z) = 2 x^2 + y^2 + 8 z^2 is the form tunnell_q0 of                 *)
(* Congruent/tunnell.ml. For a natural number d and a base vector w the      *)
(* twisted sums                                                              *)
(*   tunnell_twisted_sum d w m   = the sum over the integer vectors v with   *)
(*                                 Q0(v) = d m of                            *)
(*                                 cone_character d v w * tunnell_sign v,    *)
(*   tunnell_twisted_count d w m = the same sum without the sign             *)
(* have the generating series, for z in the upper half-plane,                *)
(*   tunnell_series d w z       = sum_{k >= 0} tunnell_twisted_sum d w       *)
(*                                (8 k + 1) * exp(2 pi i (8 k + 1) z / 8),   *)
(*   tunnell_count_series d w z = the same with tunnell_twisted_count.       *)
(* For d = 1 the coefficients are the signed and the plain numbers of        *)
(* representations of 8 k + 1 by Q0: tunnell_sum (8 k + 1), which Tunnell's  *)
(* theorem relates to the congruent number problem, and the number of the    *)
(* vectors v with Q0(v) = 8 k + 1.                                           *)
(*                                                                           *)
(* The series:                                                               *)
(*   TUNNELL_SERIES_SUMS: both series converge for every d and w, and the    *)
(*     two functions are their sums.                                         *)
(*   TUNNELL_SERIES_HOLOMORPHIC: both are holomorphic on the upper           *)
(*     half-plane.                                                           *)
(*   TUNNELL_SERIES_THETA: for d = 1, with theta = jacobi_theta, the sum of  *)
(*     the exp(2 pi i n^2 z) over all integers n,                            *)
(*       tunnell_series 1 w z       = psi(z) theta(z) theta(z + 1/2),        *)
(*       tunnell_count_series 1 w z = psi(z) theta(z)^2,                     *)
(*     where psi(z) = theta(z / 8) - theta(z / 2) is the sum of the          *)
(*     exp(2 pi i y^2 z / 8) over the odd integers y.                        *)
(*                                                                           *)
(* The series as a sum over the triples of integers, for d = 1 (mod 8). A    *)
(* vector v has Q0(v) = d (8 k + 1) for some k iff v = (2 a,b,c) with b odd  *)
(* and d | Q0(v) (TTH_INDEX_SET), and then                                   *)
(* Q0(v) / (8 d) = a^2 / d + b^2 / (8 d) + c^2 / d. So                       *)
(*   TTH_SERIES_REINDEX: for a coefficient function C with values of         *)
(*     absolute value at most 1, the series of the sums of C over the        *)
(*     vectors with Q0(v) = d (8 k + 1) is the sum of the family, over the   *)
(*     triples (a,b,c) of integers with b odd and d | Q0(2 a,b,c), of        *)
(*       C(2 a,b,c) exp(2 pi i a^2 z / d) exp(2 pi i b^2 z / (8 d))          *)
(*                  exp(2 pi i c^2 z / d).                                   *)
(*                                                                           *)
(* Method. The exponentials exp(2 pi i Q0(v) t), Im t > 0, form a summable   *)
(* family over the triples of integers (a product of three theta families),  *)
(* and the coefficients have absolute value at most 1; grouping the family   *)
(* over the vectors with Q0(v) = d (8 k + 1) by k (FAMILY_SUMS_PARTITION     *)
(* of Multivariate/family_sums.ml) gives the series, since the fibres are    *)
(* finite (TUNNELL_VECTORS_FINITE of Congruent/tunnell.ml). This proves the  *)
(* convergence for d > 0 (for d = 0 the coefficients do not depend on k and  *)
(* the series is geometric) and expresses the series as the sum of a family  *)
(* (TTH_SERIES_FAMILY), which is then reindexed by x = 2 a                   *)
(* (TTH_SERIES_REINDEX). For d = 1 the three one-variable families are       *)
(* summed directly: all integers, the odd integers (all minus the even ones) *)
(* and all integers with the sign (-1)^n = exp(2 pi i n^2 / 2).              *)
(*                                                                           *)
(* Sources: J. B. Tunnell, A classical Diophantine problem and modular forms *)
(* of weight 3/2 (Inventiones mathematicae 72, 1983); N. Koblitz,            *)
(* Introduction to Elliptic Curves and Modular Forms, chapter IV.            *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 34 theorems of this file are kept.  *)

needs "Congruent/tunnell.ml";;
needs "Modular/theta_classes.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The two generating series.                                                *)
(* ------------------------------------------------------------------------- *)

let tunnell_series = new_definition
 `tunnell_series (d:num) (w:int#int#int) (z:complex) =
        infsum (from 0)
         (\k. Cx(real_of_int(tunnell_twisted_sum d w (8 * k + 1))) *
              cexp(Cx(&2) * Cx pi * ii * Cx(&(8 * k + 1) / &8) * z))`;;

let tunnell_count_series = new_definition
 `tunnell_count_series (d:num) (w:int#int#int) (z:complex) =
        infsum (from 0)
         (\k. Cx(real_of_int(tunnell_twisted_count d w (8 * k + 1))) *
              cexp(Cx(&2) * Cx pi * ii * Cx(&(8 * k + 1) / &8) * z))`;;

(* ------------------------------------------------------------------------- *)
(* The coefficients: a cone character is a product of Jacobi symbols, so it  *)
(* is 0, 1 or -1 (for d = 0 as well), and the sign is 1 or -1.               *)
(* ------------------------------------------------------------------------- *)

let TTH_CONE_CHARACTER_BOUND = prove
 (`!d v w. abs(cone_character d v w) <= &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cone_character] THEN
  MP_TAC(ISPECL
   [`\x:int. abs x <= &1`; `\p:num. cone_class p v w`;
    `{p | prime p /\ p divides d}`] IPRODUCT_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[INT_ABS_NUM; INT_LE_REFL; INT_ABS_MUL] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM INT_MUL_LID] THEN
    MATCH_MP_TAC INT_LE_MUL2 THEN ASM_REWRITE_TAC[INT_ABS_POS];
    REWRITE_TAC[cone_class] THEN ASM_SMT_TAC[INT_JACOBI_BOUND]]);;

let TTH_SIGN_ABS = prove
 (`!v. abs(tunnell_sign v) = &1`,
  REWRITE_TAC[FORALL_PAIR_THM; tunnell_sign; INT_ABS_POW; INT_ABS_NEG;
              INT_ABS_NUM; INT_POW_ONE]);;

(* ------------------------------------------------------------------------- *)
(* Families over triples: the product of three summable families, a summable *)
(* family with bounded multipliers, and the family of the exponentials       *)
(* exp(2 pi i Q0(v) t) with coefficients of absolute value at most 1.        *)
(* ------------------------------------------------------------------------- *)

let TTH_FAMILY_SUMS_3 = prove
 (`!(s1:A->bool) (s2:B->bool) (s3:C->bool)
    (f1:A->complex) (f2:B->complex) (f3:C->complex) l1 l2 l3.
        (f1 family_sums l1) s1 /\ (f2 family_sums l2) s2 /\
        (f3 family_sums l3) s3
        ==> ((\(x,y,z). f1 x * f2 y * f3 z) family_sums l1 * l2 * l3)
            (s1 CROSS s2 CROSS s3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s1:A->bool`; `(s2:B->bool) CROSS (s3:C->bool)`; `f1:A->complex`;
    `\(y:B,z:C). (f2:B->complex) y * (f3:C->complex) z`;
    `l1:complex`; `l2 * l3:complex`] FAMILY_SUMS_COMPLEX_MUL) THEN
  ASM_SIMP_TAC[FAMILY_SUMS_COMPLEX_MUL; FORALL_PAIR_THM]);;

let TTH_SUMMABLE_BOUNDED_MUL = prove
 (`!(s:A->bool) (c:A->complex) (f:A->complex) B.
        family_summable s f /\ (!x. x IN s ==> norm(c x) <= B)
        ==> family_summable s (\x. c x * f x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\x:A. abs B * norm(f x:complex)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[LIFT_CMUL; FAMILY_SUMMABLE_CMUL; FAMILY_SUMMABLE_NORM];
    ASM_SMT_TAC[COMPLEX_NORM_MUL; REAL_LE_RMUL; NORM_POS_LE]]);;

let TTH_CEXP_Q0 = prove
 (`!x y z t.
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(tunnell_q0 (x,y,z))) * t) =
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int x) pow 2 * Cx(&2) * t) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int y) pow 2 * t) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int z) pow 2 * Cx(&8) * t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tunnell_q0; GSYM CEXP_ADD; int_add_th; int_mul_th; int_pow_th;
              int_of_num_th; CX_ADD; CX_MUL; CX_POW] THEN
  AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let TTH_SUMMABLE_Q0 = prove
 (`!c t. (!v. abs(c v) <= &1) /\ &0 < Im t
         ==> family_summable (:int#int#int)
              (\v. Cx(real_of_int(c v)) *
                   cexp(Cx(&2) * Cx pi * ii *
                        Cx(real_of_int(tunnell_q0 v)) * t))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TTH_SUMMABLE_BOUNDED_MUL THEN
  EXISTS_TAC `&1` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`(:int)`; `(:int)`; `(:int)`;
      `\x. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int x) pow 2 *
                Cx(&2) * t)`;
      `\y. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int y) pow 2 * t)`;
      `\z. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int z) pow 2 *
                Cx(&8) * t)`;
      `jacobi_theta(Cx(&2) * t)`; `jacobi_theta t`;
      `jacobi_theta(Cx(&8) * t)`] TTH_FAMILY_SUMS_3) THEN
    REWRITE_TAC[CROSS_UNIV] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[FAMILY_SUMS_JACOBI_THETA; IM_MUL_CX];
      DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SUMMABLE) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; TTH_CEXP_Q0]];
    ASM_SMT_TAC[COMPLEX_NORM_CX]]);;

(* ------------------------------------------------------------------------- *)
(* The series as the sum of a family over the vectors v with                 *)
(* Q0(v) = d (8 k + 1) for some k: the vectors are grouped by k, and each    *)
(* group is finite. Here c is any coefficient function with values of        *)
(* absolute value at most 1, and d > 0.                                      *)
(* ------------------------------------------------------------------------- *)

let TTH_SERIES_FAMILY = prove
 (`!d c z.
        ~(d = 0) /\ (!v. abs(c v) <= &1) /\ &0 < Im z
        ==> ?l. ((\v. Cx(real_of_int(c v)) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(tunnell_q0 v)) * z / Cx(&(8 * d))))
                 family_sums l)
                {v | ?k. tunnell_q0 v = &(d * (8 * k + 1))} /\
                ((\k. Cx(real_of_int
                          (isum {v | tunnell_q0 v = &(d * (8 * k + 1))} c)) *
                      cexp(Cx(&2) * Cx pi * ii * Cx(&(8 * k + 1) / &8) * z))
                 sums l) (from 0)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `f = \v. Cx(real_of_int(c v)) *
            cexp(Cx(&2) * Cx pi * ii *
                 Cx(real_of_int(tunnell_q0 v)) * z / Cx(&(8 * d)))` THEN
  SUBGOAL_THEN
   `family_summable {v | ?k. tunnell_q0 v = &(d * (8 * k + 1))}
                    (f:int#int#int->complex)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FAMILY_SUMMABLE_SUBSET; TTH_SUMMABLE_Q0; IM_DIV_CX;
      REAL_LT_DIV];
    ALL_TAC] THEN
  EXISTS_TAC
   `family_sum {v | ?k. tunnell_q0 v = &(d * (8 * k + 1))}
               (f:int#int#int->complex)` THEN
  ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM; FROM_0] THEN
  MATCH_MP_TAC FAMILY_SUMS_SERIES THEN
  ABBREV_TAC `p = \v. @k. tunnell_q0 v = &(d * (8 * k + 1))` THEN
  SUBGOAL_THEN
   `!v k. tunnell_q0 v = &(d * (8 * k + 1))
          ==> (p:int#int#int->num) v = k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "p" THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `j:num` THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; EQ_MULT_LCANCEL] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:int#int#int->num`;
    `{v | ?k. tunnell_q0 v = &(d * (8 * k + 1))}`; `(:num)`;
    `f:int#int#int->complex`] FAMILY_SUMS_PARTITION) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  X_GEN_TAC `k:num` THEN DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{x | x IN {v | ?k. tunnell_q0 v = &(d * (8 * k + 1))} /\
         (p:int#int#int->num) x = k} =
    {v | tunnell_q0 v = &(d * (8 * k + 1))}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SIMP_TAC[FAMILY_SUM_FINITE; TUNNELL_VECTORS_FINITE; int_isum; GSYM VSUM_CX;
    GSYM VSUM_COMPLEX_RMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `v:int#int#int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN EXPAND_TAC "f" THEN
  ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_of_num_th; GSYM REAL_OF_NUM_MUL; CX_MUL; CX_DIV] THEN
  SUBGOAL_THEN `~(Cx(&d) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Convergence and holomorphy. A term is exp(2 pi i z / 8) times a power of  *)
(* exp(2 pi i z), so the series is exp(2 pi i z / 8) times a q-series.       *)
(* ------------------------------------------------------------------------- *)

let TTH_CEXP_NOME = prove
 (`!k z. cexp(Cx(&2) * Cx pi * ii * Cx(&(8 * k + 1) / &8) * z) =
         nome (&8) z * nome (&1) z pow k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NOME_POW; nome; GSYM CEXP_ADD] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL; CX_ADD; CX_MUL;
              CX_DIV] THEN
  CONV_TAC COMPLEX_FIELD);;

let TTH_SUMMABLE_CONST = prove
 (`!c z. &0 < Im z
         ==> summable (from 0)
              (\k. c * cexp(Cx(&2) * Cx pi * ii * Cx(&(8 * k + 1) / &8) * z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TTH_CEXP_NOME; COMPLEX_MUL_ASSOC] THEN
  ASM_SMT_TAC[SUMMABLE_COMPLEX_LMUL; SUMMABLE_GP; NORM_NOME_LT_1]);;

let TUNNELL_SERIES_SUMS = prove
 (`!d w z. &0 < Im z
           ==> ((\k. Cx(real_of_int(tunnell_twisted_sum d w (8 * k + 1))) *
                     cexp(Cx(&2) * Cx pi * ii * Cx(&(8 * k + 1) / &8) * z))
                sums tunnell_series d w z) (from 0) /\
               ((\k. Cx(real_of_int(tunnell_twisted_count d w (8 * k + 1))) *
                     cexp(Cx(&2) * Cx pi * ii * Cx(&(8 * k + 1) / &8) * z))
                sums tunnell_count_series d w z) (from 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tunnell_series; tunnell_count_series; SUMS_INFSUM;
    tunnell_twisted_sum; tunnell_twisted_count] THEN
  ASM_CASES_TAC `d = 0` THENL
   [ASM_SIMP_TAC[MULT_CLAUSES; TTH_SUMMABLE_CONST]; ALL_TAC] THEN
  REWRITE_TAC[summable] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`d:num`; `\v. cone_character d v w * tunnell_sign v`; `z:complex`]
     TTH_SERIES_FAMILY);
    MP_TAC(ISPECL
     [`d:num`; `\v. cone_character d v w`; `z:complex`]
     TTH_SERIES_FAMILY)] THEN
  ASM_REWRITE_TAC[INT_ABS_MUL; TTH_SIGN_ABS; INT_MUL_RID;
                  TTH_CONE_CHARACTER_BOUND] THEN
  MESON_TAC[]);;

let TTH_HOLOMORPHIC = prove
 (`!a f. (!z. &0 < Im z
              ==> ((\k. a k * cexp(Cx(&2) * Cx pi * ii *
                                   Cx(&(8 * k + 1) / &8) * z))
                   sums f z) (from 0))
         ==> f holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z. inv(nome (&8) z) * f z) holomorphic_on upper_halfplane`
  ASSUME_TAC THENL
   [REWRITE_TAC[upper_halfplane] THEN
    MATCH_MP_TAC QSERIES_IMP_HOLOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`&1`; `a:num->complex`] THEN
    REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `inv(nome (&8) z)` o
      MATCH_MP SERIES_COMPLEX_LMUL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; TTH_CEXP_NOME] THEN GEN_TAC THEN
    MP_TAC(SPECL [`&8`; `z:complex`] NOME_NZ) THEN CONV_TAC COMPLEX_FIELD;
    SUBGOAL_THEN
     `f = \z. nome (&8) z * (\z. inv(nome (&8) z) * f z) z`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `u:complex` THEN
      MP_TAC(SPECL [`&8`; `u:complex`] NOME_NZ) THEN CONV_TAC COMPLEX_FIELD;
      ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; ETA_AX; HOLOMORPHIC_ON_NOME]]]);;

let TUNNELL_SERIES_HOLOMORPHIC = prove
 (`!d w. tunnell_series d w holomorphic_on upper_halfplane /\
         tunnell_count_series d w holomorphic_on upper_halfplane`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC TTH_HOLOMORPHIC THENL
   [EXISTS_TAC `\k. Cx(real_of_int(tunnell_twisted_sum d w (8 * k + 1)))`;
    EXISTS_TAC `\k. Cx(real_of_int(tunnell_twisted_count d w (8 * k + 1)))`
   ] THEN
  SIMP_TAC[TUNNELL_SERIES_SUMS]);;

(* ------------------------------------------------------------------------- *)
(* The index set for d = 1 (mod 8): Q0(x,y,z) = d (8 k + 1) for some k iff x *)
(* is even, y is odd and d divides Q0(x,y,z) (an odd square is 1 modulo 8).  *)
(* With x = 2 a the family of TTH_SERIES_FAMILY becomes a family over the    *)
(* triples (a,b,c) with b odd and d | Q0(2 a,b,c), and the exponential of    *)
(* 2 pi i Q0(2 a,b,c) z / (8 d) is the product of the exponentials of        *)
(* 2 pi i a^2 z / d, 2 pi i b^2 z / (8 d) and 2 pi i c^2 z / d.              *)
(* ------------------------------------------------------------------------- *)

let TTH_ODD_SQUARE = prove
 (`!y:int. (y == &1) (mod &2) ==> (y pow 2 == &1) (mod &8)`,
  MESON_TAC[INT_ODD_SQUARE_MOD8; INT_DIVIDES_ONE;
    INT_ARITH `~(&2:int = &1) /\ ~(&2:int = -- &1)`; INTEGER_RULE
     `!y a n:int. (y == a) (mod n) /\ n divides y ==> n divides a`]);;

let TTH_Q0_POS = prove
 (`!v. &0 <= tunnell_q0 v`,
  REWRITE_TAC[FORALL_PAIR_THM; tunnell_q0] THEN
  ASM_SMT_TAC[INT_LE_POW_2]);;

let TTH_INDEX_SET = prove
 (`!d x y z.
        (d == 1) (mod 8)
        ==> ((?k. tunnell_q0 (x,y,z) = &(d * (8 * k + 1))) <=>
             (x == &0) (mod &2) /\ (y == &1) (mod &2) /\
             (tunnell_q0 (x,y,z) == &0) (mod &d))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
    MP_TAC(SPECL [`d * (8 * k + 1)`; `x:int`; `y:int`; `z:int`]
      TUNNELL_VECTORS_1_MOD_8) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [UNDISCH_TAC `(d == 1) (mod 8)` THEN SPEC_TAC(`8`,`n:num`) THEN
      CONV_TAC NUMBER_RULE;
      STRIP_TAC THEN ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
      CONV_TAC INTEGER_RULE];
    STRIP_TAC THEN
    SUBGOAL_THEN `(tunnell_q0 (x,y,z) == &1) (mod &8)` ASSUME_TAC THENL
     [UNDISCH_TAC `(y:int == &1) (mod &2)` THEN
      DISCH_THEN(MP_TAC o MATCH_MP TTH_ODD_SQUARE) THEN
      UNDISCH_TAC `(x:int == &0) (mod &2)` THEN
      REWRITE_TAC[tunnell_q0; INT_CONG; int_divides; INT_SUB_RZERO] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:int` SUBST1_TAC) THEN
      DISCH_THEN(X_CHOOSE_TAC `c:int`) THEN
      EXISTS_TAC `(a:int) pow 2 + c + z pow 2` THEN
      POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `tunnell_q0 (x,y,z)` INT_OF_NUM_OF_INT) THEN
    REWRITE_TAC[TTH_Q0_POS] THEN
    ABBREV_TAC `N = num_of_int(tunnell_q0 (x,y,z))` THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM num_congruent]) THEN
    UNDISCH_TAC `(N == 0) (mod d)` THEN
    REWRITE_TAC[CONG_0_DIVIDES; divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `(m == 1) (mod 8)` MP_TAC THENL
     [UNDISCH_TAC `(d * m == 1) (mod 8)` THEN
      UNDISCH_TAC `(d == 1) (mod 8)` THEN SPEC_TAC(`8`,`n:num`) THEN
      CONV_TAC NUMBER_RULE;
      REWRITE_TAC[CONG_TO_1; ARITH_EQ] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
      EXISTS_TAC `k:num` THEN AP_TERM_TAC THEN ARITH_TAC]]);;

let TTH_INDEX_IMAGE_LEMMA_1 = prove
 (`!x:int. (x == &0) (mod &2) <=> ?a. x = &2 * a`,
  REWRITE_TAC[INT_CONG_0_DIVIDES; int_divides]);;

let TTH_INDEX_IMAGE = prove
 (`!d. (d == 1) (mod 8)
       ==> {v | ?k. tunnell_q0 v = &(d * (8 * k + 1))} =
           IMAGE (\(x,y,z). (&2 * x,y,z))
                 {(x,y,z) | (y == &1) (mod &2) /\
                            (tunnell_q0 (&2 * x,y,z) == &0) (mod &d)}`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EXTENSION; FORALL_PAIR_THM; IN_IMAGE; EXISTS_PAIR_THM;
    IN_ELIM_THM; PAIR_EQ; TTH_INDEX_SET; TTH_INDEX_IMAGE_LEMMA_1] THEN
  MESON_TAC[]);;

let TTH_SERIES_REINDEX = prove
 (`!d c z.
        (d == 1) (mod 8) /\ (!v. abs(c v) <= &1) /\ &0 < Im z
        ==> ?l. ((\(x,y,z').
                    Cx(real_of_int(c(&2 * x,y,z'))) *
                    cexp(Cx(&2) * Cx pi * ii *
                         Cx(real_of_int x) pow 2 * z / Cx(&d)) *
                    cexp(Cx(&2) * Cx pi * ii *
                         Cx(real_of_int y) pow 2 * z / Cx(&(8 * d))) *
                    cexp(Cx(&2) * Cx pi * ii *
                         Cx(real_of_int z') pow 2 * z / Cx(&d)))
                 family_sums l)
                {(x,y,z') | (y == &1) (mod &2) /\
                            (tunnell_q0 (&2 * x,y,z') == &0) (mod &d)} /\
                ((\k. Cx(real_of_int
                          (isum {v | tunnell_q0 v = &(d * (8 * k + 1))} c)) *
                      cexp(Cx(&2) * Cx pi * ii * Cx(&(8 * k + 1) / &8) * z))
                 sums l) (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CONG_TO_1];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TTH_SERIES_FAMILY) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:complex` THEN
  MATCH_MP_TAC MONO_AND THEN ASM_SIMP_TAC[TTH_INDEX_IMAGE] THEN
  MP_TAC(ISPECL
   [`\(x:int,y:int,z':int). (&2 * x,y,z')`;
    `{(x,y,z') | (y == &1) (mod &2) /\
                 (tunnell_q0 (&2 * x,y,z') == &0) (mod &d)}`;
    `\v. Cx(real_of_int(c v)) *
         cexp(Cx(&2) * Cx pi * ii *
              Cx(real_of_int(tunnell_q0 v)) * z / Cx(&(8 * d)))`;
    `l:complex`] FAMILY_SUMS_REINDEX) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FORALL_PAIR_THM; PAIR_EQ; INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ;
      ARITH_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM; TTH_CEXP_Q0] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM CEXP_ADD] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL; GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `~(Cx(&d) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The case d = 1. The cone character is 1, the family is a product of       *)
(* three families in one variable: all integers x, the odd integers y (all   *)
(* integers minus the even ones 2 m, whose terms are those of the theta      *)
(* series at 4 t) and all integers z, with the sign (-1)^z or without it.    *)
(* ------------------------------------------------------------------------- *)

let TTH_FAMILY_SUMS_ODD = prove
 (`!t. &0 < Im t
       ==> ((\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) pow 2 * t))
            family_sums (jacobi_theta t - jacobi_theta(Cx(&4) * t)))
           {n | (n == &1) (mod &2)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{n:int | (n == &1) (mod &2)} = (:int) DIFF IMAGE (\m. &2 * m) (:int)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_IMAGE] THEN
    ASM_SMT_TAC[int_divides; INT_REM_EQ_0; INT_REM_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUMS_DIFF THEN
  ASM_SIMP_TAC[FAMILY_SUMS_JACOBI_THETA; SUBSET_UNIV; FAMILY_SUMS_REINDEX;
    INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ; ARITH_EQ] THEN
  MP_TAC(SPEC `Cx(&4) * t` FAMILY_SUMS_JACOBI_THETA) THEN
  REWRITE_TAC[IM_MUL_CX] THEN ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; int_mul_th; int_of_num_th; CX_MUL] THEN
  GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let TTH_FAMILY_SUMS_ALT = prove
 (`!t. &0 < Im t
       ==> ((\n. Cx(real_of_int(--(&1:int) pow num_of_int(abs n))) *
                 cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) pow 2 * t))
            family_sums jacobi_theta(t + Cx(&1 / &2))) (:int)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `t + Cx(&1 / &2)` FAMILY_SUMS_JACOBI_THETA) THEN
  ASM_REWRITE_TAC[IM_ADD; IM_CX; REAL_ADD_RID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:int` THEN
  REWRITE_TAC[JACOBI_THETA_TERM] THEN
  SUBGOAL_THEN
   `nome (&1) (t + Cx(&1 / &2)) = --nome (&1) t`
  SUBST1_TAC THENL
   [REWRITE_TAC[nome; COMPLEX_DIV_1; COMPLEX_ADD_LDISTRIB; CEXP_ADD] THEN
    SUBGOAL_THEN `Cx(&2) * Cx pi * ii * Cx(&1 / &2) = ii * Cx pi`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[CEXP_II_PI] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  REWRITE_TAC[int_pow_th; int_neg_th; int_of_num_th; CX_POW; CX_NEG;
    COMPLEX_POW_NEG; EVEN_EXP; ARITH_EQ; COMPLEX_POW_ONE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let TTH_CONE_CHARACTER_1 = prove
 (`!v w. cone_character 1 v w = &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cone_character; DIVIDES_ONE] THEN
  SUBGOAL_THEN `{p | prime p /\ p = 1} = {}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    MESON_TAC[PRIME_1];
    REWRITE_TAC[IPRODUCT_CLAUSES]]);;

let TTH_SERIES_1 = prove
 (`!c s l z.
        (!v. abs(c v) <= &1) /\
        (!x y z'. Cx(real_of_int(c(&2 * x,y,z'))) = s z') /\
        &0 < Im z /\
        ((\n. s n * cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) pow 2 * z))
         family_sums l) (:int)
        ==> ((\k. Cx(real_of_int(isum {v | tunnell_q0 v = &(8 * k + 1)} c)) *
                  cexp(Cx(&2) * Cx pi * ii * Cx(&(8 * k + 1) / &8) * z))
             sums (jacobi_theta(z / Cx(&8)) - jacobi_theta(z / Cx(&2))) *
                  jacobi_theta z * l) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`1`; `c:int#int#int->int`; `z:complex`]
    TTH_SERIES_REINDEX) THEN
  ASM_REWRITE_TAC[CONG_REFL; MULT_CLAUSES; INT_CONG_MOD_1;
                  COMPLEX_DIV_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `l0:complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(jacobi_theta(z / Cx(&8)) - jacobi_theta(z / Cx(&2))) *
    jacobi_theta z * l = l0`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    FAMILY_SUMS_UNIQUE)) THEN
  MP_TAC(ISPECL
   [`(:int)`; `{y:int | (y == &1) (mod &2)}`; `(:int)`;
    `\x. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int x) pow 2 * z)`;
    `\y. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int y) pow 2 *
              z / Cx(&8))`;
    `\n. (s:int->complex) n *
         cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) pow 2 * z)`;
    `jacobi_theta z`;
    `jacobi_theta(z / Cx(&8)) - jacobi_theta(Cx(&4) * z / Cx(&8))`;
    `l:complex`] TTH_FAMILY_SUMS_3) THEN
  ASM_SIMP_TAC[FAMILY_SUMS_JACOBI_THETA; TTH_FAMILY_SUMS_ODD; IM_DIV_CX;
               REAL_LT_DIV; REAL_OF_NUM_LT; ARITH] THEN
  MATCH_MP_TAC EQ_IMP THEN MK_COMB_TAC THENL
   [MK_COMB_TAC THENL
     [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
      REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING;
      SUBGOAL_THEN `Cx(&4) * z / Cx(&8) = z / Cx(&2)` SUBST1_TAC THENL
       [CONV_TAC COMPLEX_FIELD; CONV_TAC COMPLEX_RING]];
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_UNIV; IN_ELIM_THM;
                PAIR_EQ] THEN
    MESON_TAC[]]);;

let TUNNELL_SERIES_THETA = prove
 (`!w z. &0 < Im z
         ==> tunnell_series 1 w z =
             (jacobi_theta(z / Cx(&8)) - jacobi_theta(z / Cx(&2))) *
             jacobi_theta z * jacobi_theta(z + Cx(&1 / &2)) /\
             tunnell_count_series 1 w z =
             (jacobi_theta(z / Cx(&8)) - jacobi_theta(z / Cx(&2))) *
             jacobi_theta z pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`1`; `w:int#int#int`; `z:complex`] TUNNELL_SERIES_SUMS) THEN
  ASM_REWRITE_TAC[tunnell_twisted_sum; tunnell_twisted_count;
                  MULT_CLAUSES] THEN
  MATCH_MP_TAC MONO_AND THEN CONJ_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] SERIES_UNIQUE) THENL
   [MP_TAC(ISPECL
     [`\v. cone_character 1 v w * tunnell_sign v`;
      `\n. Cx(real_of_int(--(&1:int) pow num_of_int(abs n)))`;
      `jacobi_theta(z + Cx(&1 / &2))`; `z:complex`] TTH_SERIES_1) THEN
    ASM_SMT_TAC[TTH_FAMILY_SUMS_ALT; TTH_CONE_CHARACTER_1; TTH_SIGN_ABS;
      tunnell_sign];
    REWRITE_TAC[COMPLEX_POW_2] THEN
    MP_TAC(ISPECL
     [`\v. cone_character 1 v w`; `\n:int. Cx(&1)`;
      `jacobi_theta z`; `z:complex`] TTH_SERIES_1) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LID; FAMILY_SUMS_JACOBI_THETA] THEN
    ASM_SMT_TAC[TTH_CONE_CHARACTER_1]]);;

(* ------------------------------------------------------------------------- *)
(* Theta series with a periodic weight in three variables. A family over a   *)
(* set u is the sum of its subfamilies over the residue classes modulo N of  *)
(* an integer coordinate p; applied to the three coordinates of a triple,    *)
(* this splits the sum over all triples into the sums over the products of   *)
(* three residue classes, on which the weight is constant.                   *)
(* ------------------------------------------------------------------------- *)

let TTH_FAMILY_SUMS_RESIDUES = prove
 (`!N (p:A->int) u (f:A->real^M) l.
        ~(N = 0) /\
        (!i. i < N
             ==> (f family_sums l i) {x | x IN u /\ (p x == &i) (mod &N)})
        ==> (f family_sums vsum (0..N-1) l) u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:A->bool`; `0..N-1`;
    `\i x. if ((p:A->int) x == &i) (mod &N) then (f:A->real^M) x
           else vec 0`;
    `l:num->real^M`] FAMILY_SUMS_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`u:A->bool`; `{x | x IN u /\ ((p:A->int) x == &i) (mod &N)}`;
      `\x. if ((p:A->int) x == &i) (mod &N) then (f:A->real^M) x
           else vec 0`;
      `(l:num->real^M) i`] FAMILY_SUMS_SUPERSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `vsum (0..N-1)
      (\i. if i = num_of_int((p:A->int) x rem &N) then (f:A->real^M) x
           else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `i:num`; `(p:A->int) x`]
      INT_CONG_NUM_OF_INT_REM) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[EQ_SYM_EQ];
    REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0] THEN
    SUBGOAL_THEN `num_of_int((p:A->int) x rem &N) <= N - 1`
     (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC(ARITH_RULE `a < N ==> a <= N - 1`) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT_REM] THEN MATCH_MP_TAC INT_LT_REM THEN
    REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC]);;

let FAMILY_SUMS_THETA_CLASSES_3 = prove
 (`!N1 N2 N3 (c:int#int#int->complex) t1 t2 t3.
        ~(N1 = 0) /\ ~(N2 = 0) /\ ~(N3 = 0) /\
        (!x y z x' y' z'.
            (x == x') (mod &N1) /\ (y == y') (mod &N2) /\
            (z == z') (mod &N3)
            ==> c(x,y,z) = c(x',y',z')) /\
        &0 < Im t1 /\ &0 < Im t2 /\ &0 < Im t3
        ==> ((\(x,y,z).
                c(x,y,z) *
                cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int x) pow 2 * t1) *
                cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int y) pow 2 * t2) *
                cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int z) pow 2 * t3))
             family_sums
             vsum (0..N1-1) (\i. vsum (0..N2-1) (\j. vsum (0..N3-1) (\k.
                c(&i,&j,&k) * theta_class N1 (&i) t1 *
                theta_class N2 (&j) t2 * theta_class N3 (&k) t3))))
            (:int#int#int)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`N1:num`; `FST:int#int#int->int`]
    TTH_FAMILY_SUMS_RESIDUES) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`N2:num`; `\v:int#int#int. FST(SND v)`]
    TTH_FAMILY_SUMS_RESIDUES) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`N3:num`; `\v:int#int#int. SND(SND v)`]
    TTH_FAMILY_SUMS_RESIDUES) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  W(fun (_,w) -> SUBGOAL_THEN
     (mk_eq(rand w,
       `{x:int | (x == &i) (mod &N1)} CROSS
        {y:int | (y == &j) (mod &N2)} CROSS
        {z:int | (z == &k) (mod &N3)}`))
     SUBST1_TAC) THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{x:int | (x == &i) (mod &N1)}`; `{y:int | (y == &j) (mod &N2)}`;
    `{z:int | (z == &k) (mod &N3)}`;
    `\x. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int x) pow 2 * t1)`;
    `\y. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int y) pow 2 * t2)`;
    `\z. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int z) pow 2 * t3)`;
    `theta_class N1 (&i) t1`; `theta_class N2 (&j) t2`;
    `theta_class N3 (&k) t3`] TTH_FAMILY_SUMS_3) THEN
  ASM_SIMP_TAC[FAMILY_SUMS_THETA_CLASS] THEN
  DISCH_THEN(MP_TAC o SPEC `(c:int#int#int->complex)(&i,&j,&k)` o
    MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The periods of the weight: the cone character of an odd d depends on the  *)
(* vector modulo d, the sign on z modulo 2, the conditions on y modulo 2 and *)
(* on the vector modulo d. So the series are combinations of products of     *)
(* three theta series of residue classes modulo d, 2 d and 2 d.              *)
(* ------------------------------------------------------------------------- *)

let TTH_SIGN_PARITY = prove
 (`!z. --(&1:int) pow num_of_int(abs z) =
       if (z == &0) (mod &2) then &1 else -- &1`,
  GEN_TAC THEN
  REWRITE_TAC[INT_POW_NEG; INT_POW_ONE; GSYM DIVIDES_2; num_divides;
              INT_CONG_0_DIVIDES] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_DIVIDES_RABS]);;

let TTH_CONG_NZ = prove
 (`!d. (d == 1) (mod 8) ==> ~(d = 0) /\ ODD d`,
  GEN_TAC THEN REWRITE_TAC[CONG_TO_1; ARITH_EQ] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH] THEN ARITH_TAC);;
