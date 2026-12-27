(* ========================================================================= *)
(* The sums of the theta kernel of Kudla-Millson type over the binary        *)
(* quadratic forms of one discriminant: the forms with a <> 0 and the        *)
(* isotropic slice a = 0.                                                    *)
(*                                                                           *)
(* A form is q = (a,b,c), of discriminant D = form_disc q = b^2 - 4 a c; at  *)
(* a point z = x + i y of the upper half-plane Q = form_qz q z =             *)
(* |a z^2 + b z + c|^2 / y^2, and E = 2 Q - D = 2 A^2 + B^2 + 2 C^2 in the   *)
(* coordinates A = a y, B = 2 a x + b, C = (a x^2 + b x + c) / y             *)
(* (FORM_QZ_MAJORANT). The sums km_coeff W D t z and sg_coeff W D t z of     *)
(* Modular/ternary_theta.ml run over the forms of discriminant D, with a     *)
(* bounded weight W and the functions km_schwartz t q z =                    *)
(* ((t / pi) (Q - D) - 1 / (2 pi)) exp(-t Q) and exp(-t Q).                  *)
(*                                                                           *)
(* The forms with a <> 0:                                                    *)
(*   GAUSS_SUM_A: for c1 > 0 and k there is K such that for every finite set *)
(*     s of forms with a <> 0, every c0 >= c1 and every z with Im z >= 1/2   *)
(*       sum_{q in s} (1 + E)^k exp(-c0 E) <= K y^2 exp(-c0 y^2).            *)
(*     (E >= y^2 + E1 and E <= 2 E1 for E1 = A^2 + B^2 + 2 C^2, and          *)
(*     exp(-c E1) is a Gaussian in triangular coordinates of (a,b,c):        *)
(*     GAUSSIAN_SUM_INT_TRIPLES_BOUND of Multivariate/gaussian_sums.ml.)     *)
(*                                                                           *)
(* The two parts of a sum:                                                   *)
(*   KM_COEFF_SPLIT, SG_COEFF_SPLIT: km_coeff W D t z, sg_coeff W D t z and  *)
(*     the Wirtinger derivative wirtinger_dz (sg_coeff W D t) z are the sums *)
(*     of the same expressions for the weights                               *)
(*     (\q. if FST q = &0 then Cx(&0) else W q) and                          *)
(*     (\q. if FST q = &0 then W q else Cx(&0)).                             *)
(*                                                                           *)
(* The slice a = 0. The forms (0,b,c) of discriminant D are the lines        *)
(* c |-> (0,b,c) with b^2 = D (at most two), and on such a line              *)
(* Q = b^2 + C^2 with C = (b x + c) / y:                                     *)
(*   KM_COEFF_SLICE: for a bounded weight that vanishes on the forms with    *)
(*     a <> 0, km_coeff W D t z is the sum over the b with b^2 = D of the    *)
(*     sums over the lines (which are summable).                             *)
(*   KM_COEFF_DEGENERATE, SG_COEFF_DEGENERATE, SG_COEFF_DZ_DEGENERATE: if    *)
(*     moreover W(0,b,c) has the period N in c, then Poisson summation on    *)
(*     the arithmetic progressions (POISSON_PROGRESSION of                   *)
(*     Modular/theta_progression.ml) gives the three sums exactly:           *)
(*       km_coeff W D t z = exp(-t D) sum_{b^2 = D} (y / N) sum_n            *)
(*         What_b(n) (-(pi sqrt pi / (t sqrt t))) (n y / N)^2                *)
(*         exp(-pi^2 (n y / N)^2 / t) e(n b x / N),                          *)
(*     with What_b(n) = sum_{j < N} W(0,b,j) e(n j / N), e(u) =              *)
(*     exp(2 pi i u), the finite Fourier transform of the weight on the      *)
(*     line; the same for sg_coeff with the factor (y / N) sqrt(pi / t) and  *)
(*     without the polynomial, and for its Wirtinger derivative with the     *)
(*     factor -i / N sqrt(pi / t) and the polynomial                         *)
(*     1/2 - pi^2 (n y / N)^2 / t - b pi (n y / N). The term n = 0 of the    *)
(*     first sum vanishes: the Kudla-Millson function has integral 0 along   *)
(*     an isotropic line.                                                    *)
(*                                                                           *)
(* Lemmas on the way:                                                        *)
(*   TSL_FAMILY_SUM_SLICE: a family that is summable over the forms of       *)
(*     discriminant D and vanishes on the forms with a <> 0 has the sum      *)
(*     sum_{b^2 = D} sum_c f(0,b,c); TSL_LINE_SUMMABLE: the family is        *)
(*     summable on every line.                                               *)
(*   TSL_POISSON_MOMENTS: Poisson summation on an arithmetic progression     *)
(*     with a periodic weight for a Gaussian times a polynomial of degree at *)
(*     most 2 with complex coefficients.                                     *)
(*   TSL_KM_LINE, TSL_SG_LINE, TSL_DZ_LINE: the three sums over one line     *)
(*     c |-> (0,b,c), for any b.                                             *)
(*                                                                           *)
(* The bound for the forms with a <> 0 and the Poisson summation on the      *)
(* isotropic lines are the two halves of the proof that the theta kernel     *)
(* decays like exp(-C y^2) at the cusps: J. Funke, "Heegner divisors and     *)
(* nonholomorphic modular forms"; J. H. Bruinier and J. Funke, "Traces of CM *)
(* values of modular functions". For the function see S. Kudla and           *)
(* J. Millson, "The theta correspondence and harmonic forms. I".             *)
(* ========================================================================= *)

needs "Modular/ternary_theta.ml";;
needs "Multivariate/gaussian_sums.ml";;
needs "Modular/ternary_theta_sums.ml";;
needs "Modular/ternary_theta_heat.ml";;
needs "Modular/theta_progression.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The forms with a <> 0. With A = a y, B = 2 a x + b, C = (a x^2 + b x +    *)
(* c) / y and E1 = A^2 + B^2 + 2 C^2 one has E = A^2 + E1 and y^2 <= A^2 <=  *)
(* E1, so that (1 + E)^k exp(-c0 E) <= 2^k (1 + E1)^k exp(-c0 y^2)           *)
(* exp(-c1 E1), and (1 + E1)^k exp(-c1 E1 / 2) <= k! (2 / c1)^k exp(c1 / 2). *)
(* ------------------------------------------------------------------------- *)

let TSL_REAL_TERM = prove
 (`!c1 c0 k A B C Y.
        &0 < c1 /\ c1 <= c0 /\ &0 <= Y /\ Y <= A /\ &0 <= B /\ &0 <= C
        ==> (&1 + (&2 * A + B + &2 * C)) pow k *
            exp(--(c0 * (&2 * A + B + &2 * C))) <=
            (&2 pow k * &(FACT k) * (&2 / c1) pow k * exp(c1 / &2) *
             exp(--(c0 * Y))) *
            exp(--(c1 / &2 * (A + B + &2 * C)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `E1 = A + B + &2 * C` THEN
  SUBGOAL_THEN `&2 * A + B + &2 * C = A + E1` SUBST1_TAC THENL
   [EXPAND_TAC "E1" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&1 + E1) pow k * exp(--(c1 / &2 * E1)) <=
    &(FACT k) * (&2 / c1) pow k * exp(c1 / &2)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:num`; `c1 / &2 * (&1 + E1)`] REAL_POW_EXP_BOUND) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL; REAL_ARITH
     `--(c * (&1 + e)) = --c + --(c * e)`; REAL_EXP_ADD] THEN
    DISCH_THEN(MP_TAC o SPEC `(&2 / c1) pow k * exp(c1 / &2)` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_LMUL)) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_EXP_POS_LE; REAL_LE_DIV;
        REAL_POW_LE; REAL_LT_IMP_LE; REAL_POS];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
     [ONCE_REWRITE_TAC[REAL_ARITH
       `(a * e) * (b * p) * e' * g = (a * b) * (e * e') * p * g`] THEN
      REWRITE_TAC[GSYM REAL_POW_MUL; REAL_EXP_NEG_MUL] THEN
      SUBGOAL_THEN `&2 / c1 * c1 / &2 = &1` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < c1` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      REWRITE_TAC[REAL_POW_ONE] THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(&2 pow k * (&1 + E1) pow k) * (exp(--(c0 * Y)) *
    exp(--(c1 / &2 * E1)) * exp(--(c1 / &2 * E1)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[REAL_POW_MUL; REAL_POW_LE2];
      REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
      MP_TAC(SPECL [`c0:real`; `Y:real`; `A:real`] REAL_LE_LMUL) THEN
      MP_TAC(SPECL [`c1:real`; `c0:real`; `E1:real`] REAL_LE_RMUL) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[REAL_ARITH
   `(t * p) * h * g * g' = (t * h * g') * (p * g)`] THEN
  ONCE_REWRITE_TAC[REAL_ARITH
   `(t * f * r * e * h) * g = (t * h * g) * (f * r * e)`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE;
    REAL_POS; REAL_EXP_POS_LE]);;

let TSL_INT_NZ_SQUARE = prove
 (`!a:int. ~(a = &0) ==> &1 <= real_of_int a pow 2`,
  ASM_SMT_TAC[REAL_LE_SQUARE_ABS]);;

let TSL_GAUSS_TERM = prove
 (`!c1 c0 k a b c z.
        &0 < c1 /\ c1 <= c0 /\ &1 / &2 <= Im z /\ ~(a = &0)
        ==> (&1 + &2 * form_qz (a,b,c) z -
             real_of_int(form_disc(a,b,c))) pow k *
            exp(--(c0 * (&2 * form_qz (a,b,c) z -
                         real_of_int(form_disc(a,b,c))))) <=
            (&2 pow k * &(FACT k) * (&2 / c1) pow k * exp(c1 / &2) *
             exp(--(c0 * Im z pow 2))) *
            exp(--((c1 * Im z pow 2 / &2) * (real_of_int a + &0) pow 2 +
                   c1 / &2 *
                   (real_of_int b + &2 * Re z * real_of_int a) pow 2 +
                   c1 / Im z pow 2 *
                   (real_of_int c +
                    (real_of_int a * Re z pow 2 + real_of_int b * Re z))
                   pow 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[FORM_QZ_MAJORANT] THEN
  SUBGOAL_THEN
   `(c1 * Im z pow 2 / &2) * (real_of_int a + &0) pow 2 +
    c1 / &2 * (real_of_int b + &2 * Re z * real_of_int a) pow 2 +
    c1 / Im z pow 2 *
    (real_of_int c + (real_of_int a * Re z pow 2 + real_of_int b * Re z))
    pow 2 =
    c1 / &2 *
    ((real_of_int a * Im z) pow 2 +
     (&2 * real_of_int a * Re z + real_of_int b) pow 2 +
     &2 * ((real_of_int a * Re z pow 2 + real_of_int b * Re z +
            real_of_int c) / Im z) pow 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_DIV; real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TSL_REAL_TERM THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2; REAL_POW_MUL] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  ASM_SIMP_TAC[REAL_LE_RMUL; TSL_INT_NZ_SQUARE; REAL_LE_POW_2]);;

let GAUSS_SUM_A = prove
 (`!c1 k. &0 < c1
         ==> ?K. !c0 z (s:int#int#int->bool).
                    c1 <= c0 /\ &1 / &2 <= Im z /\ FINITE s /\
                    (!a b c. (a,b,c) IN s ==> ~(a = &0))
                    ==> sum s (\q. (&1 + &2 * form_qz q z -
                                    real_of_int(form_disc q)) pow k *
                                   exp(--(c0 * (&2 * form_qz q z -
                                                real_of_int(form_disc q))))) <=
                        K * Im z pow 2 * exp(--(c0 * Im z pow 2))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `(&2 pow k * &(FACT k) * (&2 / c1) pow k * exp(c1 / &2)) *
    (&2 + &16 / c1) * (&2 + &4 / c1) * (&8 + &2 / c1)` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 / &4 <= Im z pow 2` ASSUME_TAC THENL
   [SUBST1_TAC(SYM(REAL_RAT_REDUCE_CONV `(&1 / &2) pow 2`)) THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Im z pow 2` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum (s:int#int#int->bool) (\q. (&2 pow k * &(FACT k)
    * (&2 / c1) pow k * exp(c1 / &2) * exp(--(c0 * Im z pow 2))) * (\(i,j,k).
    exp(--((c1 * Im z pow 2 / &2) * (real_of_int i + &0) pow 2 + c1 / &2 *
    (real_of_int j + &2 * Re z * real_of_int i) pow 2 + c1 / Im z pow 2 *
    (real_of_int k + (real_of_int i * Re z pow 2 + real_of_int j * Re z)) pow
    2))) q)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SUM_LE; FORALL_PAIR_THM; TSL_GAUSS_TERM];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL; ETA_AX] THEN
  MP_TAC(ISPECL
   [`c1 * Im z pow 2 / &2`; `c1 / &2`; `c1 / Im z pow 2`; `&0`;
    `\i:int. &2 * Re z * real_of_int i`;
    `\(i:int) (j:int). real_of_int i * Re z pow 2 + real_of_int j * Re z`;
    `s:int#int#int->bool`] GAUSSIAN_SUM_INT_TRIPLES_BOUND) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH] THEN
  DISCH_TAC THEN TRANS_TAC REAL_LE_TRANS `(&2 pow k * &(FACT k) * (&2 / c1) pow
    k * exp(c1 / &2) * exp(--(c0 * Im z pow 2))) * (&2 + &16 / c1) * (&2 + &4 /
    c1) * (&8 + &2 / c1) * Im z pow 2` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_POW_LE; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    REAL_LE_TRANS)) THEN
  SUBGOAL_THEN
   `&2 / (c1 * Im z pow 2 / &2) <= &16 / c1 /\
    &2 / (c1 / &2) = &4 / c1 /\
    &2 / (c1 / Im z pow 2) = &2 / c1 * Im z pow 2 /\
    &0 <= &2 / (c1 * Im z pow 2 / &2) /\ &0 <= &2 / c1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LT_MUL; REAL_LT_DIV; REAL_OF_NUM_LT;
                 ARITH; REAL_LT_IMP_LE] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `&16 / c1 * c1 * Im z pow 2 / &2 = &8 * Im z pow 2`
      SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < c1` THEN CONV_TAC REAL_FIELD;
        ASM_REAL_ARITH_TAC];
      UNDISCH_TAC `&0 < c1` THEN CONV_TAC REAL_FIELD;
      CONV_TAC REAL_FIELD;
      ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_MUL]];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL2; REAL_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The parts a <> 0 and a = 0 of a sum over the forms of one discriminant.   *)
(* ------------------------------------------------------------------------- *)

let TSL_SPLIT_BOUND = prove
 (`!(W:int#int#int->complex) B.
        (!q. norm(W q) <= B)
        ==> (!q. norm(if FST q = &0 then Cx(&0) else W q) <= B) /\
            (!q. norm(if FST q = &0 then W q else Cx(&0)) <= B)`,
  ASM_SMT_TAC[NORM_POS_LE; COMPLEX_NORM_0]);;

let KM_COEFF_SPLIT = prove
 (`!W D t z.
        (?B. !q. norm(W q) <= B) /\ &0 < t /\ &0 < Im z
        ==> km_coeff W D t z =
            km_coeff (\q. if FST q = &0 then Cx(&0) else W q) D t z +
            km_coeff (\q. if FST q = &0 then W q else Cx(&0)) D t z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `B:real`) STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TSL_SPLIT_BOUND) THEN
  REWRITE_TAC[km_coeff] THEN
  W(MP_TAC o PART_MATCH (rand o rand) FAMILY_SUM_ADD o rand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC KM_COEFF_SUMMABLE THEN EXISTS_TAC `B:real` THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SMT_TAC[FAMILY_SUM_EQ; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
    COMPLEX_ADD_RID]);;

let SG_COEFF_SPLIT = prove
 (`!W D t z.
        (?B. !q. norm(W q) <= B) /\ &0 < t /\ &0 < Im z
        ==> sg_coeff W D t z =
            sg_coeff (\q. if FST q = &0 then Cx(&0) else W q) D t z +
            sg_coeff (\q. if FST q = &0 then W q else Cx(&0)) D t z /\
            wirtinger_dz (sg_coeff W D t) z =
            wirtinger_dz
              (sg_coeff (\q. if FST q = &0 then Cx(&0) else W q) D t) z +
            wirtinger_dz
              (sg_coeff (\q. if FST q = &0 then W q else Cx(&0)) D t) z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `B:real`) STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TSL_SPLIT_BOUND) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[sg_coeff] THEN
    W(MP_TAC o PART_MATCH (rand o rand) FAMILY_SUM_ADD o rand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SG_COEFF_SUMMABLE THEN
      EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[IN_UPPER_HALFPLANE];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SMT_TAC[FAMILY_SUM_EQ; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
      COMPLEX_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`\q:int#int#int. if FST q = &0 then W q else Cx(&0)`;
    `B:real`; `D:int`; `t:real`; `z:complex`] SG_COEFF_WIRTINGER_DZ) THEN
  MP_TAC(SPECL
   [`\q:int#int#int. if FST q = &0 then Cx(&0) else W q`;
    `B:real`; `D:int`; `t:real`; `z:complex`] SG_COEFF_WIRTINGER_DZ) THEN
  MP_TAC(SPEC_ALL SG_COEFF_WIRTINGER_DZ) THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  DISCH_THEN(fun th0 -> DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_UNIQUE) th0) THEN
    MP_TAC(MATCH_MP FAMILY_SUMS_ADD (CONJ th1 th2))))) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_SMT_TAC[COMPLEX_MUL_LZERO;
    COMPLEX_ADD_LID; COMPLEX_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* The slice a = 0: the forms (0,b,c) have the discriminant b^2, so those of *)
(* discriminant D are the lines c |-> (0,b,c) with b^2 = D, and a summable   *)
(* family that vanishes on the forms with a <> 0 is summed line by line.     *)
(* An integer D has at most two square roots b.                              *)
(* ------------------------------------------------------------------------- *)

let TTC_SQUARE_ROOTS = prove
 (`!D:int. FINITE {b:int | b pow 2 = D} /\ CARD {b:int | b pow 2 = D} <= 2`,
  GEN_TAC THEN ASM_CASES_TAC `&0:int <= D` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST1_TAC o
      REWRITE_RULE[GSYM INT_OF_NUM_EXISTS]) THEN
    ASM_SMT_TAC[CARD_INT_SQUARE_ROOTS];
    SUBGOAL_THEN `{b:int | b pow 2 = D} = {}` SUBST1_TAC THENL
     [ASM_SMT_TAC[INT_LE_POW_2];
      REWRITE_TAC[FINITE_EMPTY; CARD_CLAUSES; LE_0]]]);;

let TSL_FINITE_INT_SQUARE = prove
 (`!D:int. FINITE {b:int | b pow 2 = D}`,
  REWRITE_TAC[TTC_SQUARE_ROOTS]);;

let TSL_FORM_DISC_SLICE = prove
 (`!b c:int. form_disc(&0,b,c) = b pow 2`,
  REWRITE_TAC[form_disc] THEN INT_ARITH_TAC);;

let TSL_LINE_SUMMABLE = prove
 (`!(f:int#int#int->real^N) b.
        family_summable {q | form_disc q = b pow 2} f
        ==> family_summable (:int) (\c. f(&0,b,c))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\c:int. (&0:int,b:int,c)`; `(:int)`; `f:int#int#int->real^N`]
   FAMILY_SUMMABLE_REINDEX) THEN
  SIMP_TAC[PAIR_EQ; o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    FAMILY_SUMMABLE_SUBSET)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
              TSL_FORM_DISC_SLICE]);;

let TSL_FAMILY_SUM_SLICE = prove
 (`!(f:int#int#int->real^N) D.
        family_summable {q | form_disc q = D} f /\
        (!a b c. ~(a = &0) ==> f(a,b,c) = vec 0)
        ==> family_sum {q | form_disc q = D} f =
            vsum {b:int | b pow 2 = D}
                 (\b. family_sum (:int) (\c. f(&0,b,c)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\p:int#int. (&0:int,FST p,SND p))
          ({b:int | b pow 2 = D} CROSS (:int)) SUBSET
    {q:int#int#int | form_disc q = D} /\
    (!x. x IN {q:int#int#int | form_disc q = D} /\
         ~(x IN IMAGE (\p:int#int. (&0:int,FST p,SND p))
                      ({b:int | b pow 2 = D} CROSS (:int)))
         ==> (f:int#int#int->real^N) x = vec 0)`
  MP_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                IN_ELIM_THM; IN_UNIV; TSL_FORM_DISC_SLICE; IN_IMAGE;
                EXISTS_PAIR_THM; PAIR_EQ] THEN
    ASM_SMT_TAC[TSL_FORM_DISC_SLICE];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBST1_TAC(MATCH_MP FAMILY_SUM_SUPERSET th) THEN
    FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [MATCH_MP FAMILY_SUMMABLE_SUPERSET th])) THEN
  MP_TAC(ISPECL
   [`\p:int#int. (&0:int,FST p,SND p)`;
    `{b:int | b pow 2 = D} CROSS (:int)`;
    `f:int#int#int->real^N`] FAMILY_SUM_REINDEX) THEN
  MP_TAC(ISPECL
   [`\p:int#int. (&0:int,FST p,SND p)`;
    `{b:int | b pow 2 = D} CROSS (:int)`;
    `f:int#int#int->real^N`] FAMILY_SUMMABLE_REINDEX) THEN
  SIMP_TAC[PAIR_EQ] THEN
  DISCH_THEN(K ALL_TAC) THEN DISCH_THEN(K ALL_TAC) THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_FST) THEN
  ASM_SIMP_TAC[FAMILY_SUM_FINITE; TSL_FINITE_INT_SQUARE; o_DEF]);;

let KM_COEFF_SLICE = prove
 (`!W D t z.
        (?B. !q. norm(W q) <= B) /\
        (!a b c. ~(a = &0) ==> W(a,b,c) = Cx(&0)) /\
        &0 < t /\ &0 < Im z
        ==> (!b. family_summable (:int)
                   (\c. W(&0,b,c) * Cx(km_schwartz t (&0,b,c) z))) /\
            km_coeff W D t z =
            vsum {b:int | b pow 2 = D}
                 (\b. family_sum (:int)
                        (\c. W(&0,b,c) * Cx(km_schwartz t (&0,b,c) z)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `B:real`) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!D. family_summable {q:int#int#int | form_disc q = D}
                        (\q. W q * Cx(km_schwartz t q z))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[KM_COEFF_SUMMABLE; IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`\q:int#int#int. W q * Cx(km_schwartz t q z)`; `b:int`]
     TSL_LINE_SUMMABLE) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[km_coeff; TSL_FAMILY_SUM_SLICE; COMPLEX_MUL_LZERO;
      COMPLEX_VEC_0]]);;

(* ------------------------------------------------------------------------- *)
(* The terms on the slice: for the form (0,b,c) and C = (b x + c) / y,       *)
(* Q = b^2 + C^2 and D = b^2; so the Gaussian is exp(-t b^2) exp(-t C^2),    *)
(* the Kudla-Millson function is ((t / pi) C^2 - 1 / (2 pi)) times it, and   *)
(* the term of the Wirtinger derivative d/dz of the Gaussian,                *)
(* -t i (b x + c) cnj(b z + c) / y^3 times the Gaussian, is                  *)
(* -(t / y) (i C^2 + b C) times it (cnj(b z + c) = y (C - i b)).             *)
(* ------------------------------------------------------------------------- *)

let TSL_FORM_QZ_SLICE = prove
 (`!b c z.
        &0 < Im z
        ==> form_qz (&0,b,c) z =
            real_of_int b pow 2 +
            ((real_of_int b * Re z + real_of_int c) / Im z) pow 2`,
  ASM_SMT_TAC[FORM_QZ; int_of_num_th]);;

let TSL_SG_SLICE = prove
 (`!t b c z.
        &0 < Im z
        ==> exp(--(t * form_qz (&0,b,c) z)) =
            exp(--(t * real_of_int b pow 2)) *
            exp(--(t * ((real_of_int b * Re z + real_of_int c) / Im z)
                       pow 2))`,
  ASM_SMT_TAC[TSL_FORM_QZ_SLICE; REAL_EXP_ADD]);;

let TSL_KM_SCHWARTZ_SLICE = prove
 (`!t b c z.
        &0 < Im z
        ==> km_schwartz t (&0,b,c) z =
            exp(--(t * real_of_int b pow 2)) *
            (t / pi *
             ((real_of_int b * Re z + real_of_int c) / Im z) pow 2 -
             inv(&2 * pi)) *
            exp(--(t * ((real_of_int b * Re z + real_of_int c) / Im z)
                       pow 2))`,
  ASM_SMT_TAC[km_schwartz; TSL_SG_SLICE; TSL_FORM_QZ_SLICE;
    TSL_FORM_DISC_SLICE]);;

let TSL_DZ_SLICE = prove
 (`!t b c z.
        &0 < Im z
        ==> --(Cx t * ii * Cx(real_of_int b * Re z + real_of_int c) *
               cnj(Cx(real_of_int b) * z + Cx(real_of_int c)) /
               Cx(Im z pow 3)) *
            Cx(exp(--(t * form_qz (&0,b,c) z))) =
            --Cx(t / Im z) *
            (ii * Cx(((real_of_int b * Re z + real_of_int c) / Im z) pow 2) +
             Cx(real_of_int b *
                (real_of_int b * Re z + real_of_int c) / Im z)) *
            Cx(exp(--(t * real_of_int b pow 2)) *
               exp(--(t * ((real_of_int b * Re z + real_of_int c) / Im z)
                          pow 2)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TSL_SG_SLICE; CNJ_ADD; CNJ_MUL;
    CNJ_CX] THEN
  SUBGOAL_THEN `cnj z = Cx(Re z) - ii * Cx(Im z)` SUBST1_TAC THENL
   [ASM_SMT_TAC[COMPLEX_EQ; RE_CNJ; IM_CNJ; RE_SUB; IM_SUB; RE_CX; IM_CX;
     RE_MUL_II; IM_MUL_II];
    ALL_TAC] THEN
  REWRITE_TAC[CX_ADD; CX_MUL; CX_DIV; CX_POW] THEN
  SUBGOAL_THEN `~(Cx(Im z) = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Linear combinations of three summable families, and the combination of    *)
(* the three moments of Poisson summation on a progression: for complex      *)
(* a0, a1, a2 and a weight U of period N, with u_c = (x + c) / y and         *)
(* xi_n = n y / N,                                                           *)
(*   sum_c U(c) (a0 + a1 u_c + a2 u_c^2) exp(-t u_c^2) =                     *)
(*   (y / N) sqrt(pi / t) sum_n Uhat(n) (a0 - a1 i pi xi_n / t +             *)
(*      a2 (1 / (2 t) - pi^2 xi_n^2 / t^2)) exp(-pi^2 xi_n^2 / t)            *)
(*      e(n x / N),                                                          *)
(* and both families are summable.                                           *)
(* ------------------------------------------------------------------------- *)

let TSL_MOMENTS_COMB = prove
 (`!(s:A->bool) (s':B->bool) (u:A->complex) (C:A->real) (E:A->real)
    (h:B->complex) (v:B->real) (g:B->real) (e:B->complex) K t a0 a1 a2.
        family_summable s (\c. u c * Cx(E c)) /\
        family_summable s (\c. u c * Cx(C c * E c)) /\
        family_summable s (\c. u c * Cx(C c pow 2 * E c)) /\
        family_summable s' (\n. h n * Cx(g n) * e n) /\
        family_summable s' (\n. h n * Cx(v n * g n) * e n) /\
        family_summable s' (\n. h n * Cx(v n pow 2 * g n) * e n) /\
        family_sum s (\c. u c * Cx(E c)) =
        K * family_sum s' (\n. h n * Cx(g n) * e n) /\
        family_sum s (\c. u c * Cx(C c * E c)) =
        K * family_sum s'
              (\n. h n * (--ii * Cx(pi * v n / t)) * Cx(g n) * e n) /\
        family_sum s (\c. u c * Cx(C c pow 2 * E c)) =
        K * family_sum s'
              (\n. h n *
                   Cx(inv(&2 * t) - pi pow 2 * v n pow 2 / t pow 2) *
                   Cx(g n) * e n)
        ==> family_summable s
              (\c. u c * (a0 + a1 * Cx(C c) + a2 * Cx(C c pow 2)) *
                   Cx(E c)) /\
            family_summable s'
              (\n. h n *
                   (a0 + a1 * (--ii * Cx(pi * v n / t)) +
                    a2 * Cx(inv(&2 * t) - pi pow 2 * v n pow 2 / t pow 2)) *
                   Cx(g n) * e n) /\
            family_sum s
              (\c. u c * (a0 + a1 * Cx(C c) + a2 * Cx(C c pow 2)) *
                   Cx(E c)) =
            K * family_sum s'
                  (\n. h n *
                       (a0 + a1 * (--ii * Cx(pi * v n / t)) +
                        a2 * Cx(inv(&2 * t) -
                                pi pow 2 * v n pow 2 / t pow 2)) *
                       Cx(g n) * e n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `family_summable s'
      (\n:B. h n * (--ii * Cx(pi * v n / t)) * Cx(g n) * e n) /\
    family_summable s'
      (\n:B. h n * Cx(inv(&2 * t) - pi pow 2 * v n pow 2 / t pow 2) *
             Cx(g n) * e n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`s':B->bool`; `\n:B. h n * Cx(g n) * e n`;
        `\n:B. h n * Cx(v n * g n) * e n`;
        `\n:B. h n * Cx(v n pow 2 * g n) * e n`;
        `Cx(&0)`; `--ii * Cx(pi / t)`; `Cx(&0)`] THCH_LINCOMB);
      MP_TAC(ISPECL
       [`s':B->bool`; `\n:B. h n * Cx(g n) * e n`;
        `\n:B. h n * Cx(v n * g n) * e n`;
        `\n:B. h n * Cx(v n pow 2 * g n) * e n`;
        `Cx(inv(&2 * t))`; `Cx(&0)`; `Cx(--(pi pow 2 / t pow 2))`]
       THCH_LINCOMB)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    REWRITE_TAC[CX_MUL; CX_DIV; CX_SUB; CX_POW; CX_NEG; CX_INV] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:A->bool`; `\c:A. u c * Cx(E c)`; `\c:A. u c * Cx(C c * E c)`;
    `\c:A. u c * Cx(C c pow 2 * E c)`;
    `a0:complex`; `a1:complex`; `a2:complex`] THCH_LINCOMB) THEN
  MP_TAC(ISPECL
   [`s':B->bool`; `\n:B. h n * Cx(g n) * e n`;
    `\n:B. h n * (--ii * Cx(pi * v n / t)) * Cx(g n) * e n`;
    `\n:B. h n * Cx(inv(&2 * t) - pi pow 2 * v n pow 2 / t pow 2) *
           Cx(g n) * e n`;
    `a0:complex`; `a1:complex`; `a2:complex`] THCH_LINCOMB) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\x:B. a0 * h x * Cx(g x) * e x +
           a1 * h x * (--ii * Cx(pi * v x / t)) * Cx(g x) * e x +
           a2 * h x * Cx(inv(&2 * t) - pi pow 2 * v x pow 2 / t pow 2) *
           Cx(g x) * e x) =
    (\n. h n *
         (a0 + a1 * (--ii * Cx(pi * v n / t)) +
          a2 * Cx(inv(&2 * t) - pi pow 2 * v n pow 2 / t pow 2)) *
         Cx(g n) * e n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:A. a0 * u x * Cx(E x) + a1 * u x * Cx(C x * E x) +
           a2 * u x * Cx(C x pow 2 * E x)) =
    (\c. u c * (a0 + a1 * Cx(C c) + a2 * Cx(C c pow 2)) * Cx(E c))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; CX_MUL] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let TSL_POISSON_MOMENTS = prove
 (`!N t x y (U:int->complex) a0 a1 a2.
        ~(N = 0) /\ &0 < t /\ &0 < y /\ (!c. U(c + &N) = U c)
        ==> family_summable (:int)
              (\c. U c *
                   (a0 + a1 * Cx((x + real_of_int c) / y) +
                    a2 * Cx(((x + real_of_int c) / y) pow 2)) *
                   Cx(exp(--(t * ((x + real_of_int c) / y) pow 2)))) /\
            family_summable (:int)
              (\n. vsum (0..N-1)
                        (\j. U(&j:int) *
                             cexp(Cx(&2) * Cx pi * ii *
                                  Cx(real_of_int n * &j / &N))) *
                   (a0 +
                    a1 * (--ii * Cx(pi * (real_of_int n * y / &N) / t)) +
                    a2 * Cx(inv(&2 * t) -
                            pi pow 2 * (real_of_int n * y / &N) pow 2 /
                            t pow 2)) *
                   Cx(exp(--(pi pow 2 * (real_of_int n * y / &N) pow 2 / t))) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n * x / &N))) /\
            family_sum (:int)
              (\c. U c *
                   (a0 + a1 * Cx((x + real_of_int c) / y) +
                    a2 * Cx(((x + real_of_int c) / y) pow 2)) *
                   Cx(exp(--(t * ((x + real_of_int c) / y) pow 2)))) =
            Cx(y / &N * sqrt(pi / t)) *
            family_sum (:int)
              (\n. vsum (0..N-1)
                        (\j. U(&j:int) *
                             cexp(Cx(&2) * Cx pi * ii *
                                  Cx(real_of_int n * &j / &N))) *
                   (a0 +
                    a1 * (--ii * Cx(pi * (real_of_int n * y / &N) / t)) +
                    a2 * Cx(inv(&2 * t) -
                            pi pow 2 * (real_of_int n * y / &N) pow 2 /
                            t pow 2)) *
                   Cx(exp(--(pi pow 2 * (real_of_int n * y / &N) pow 2 / t))) *
                   cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n * x / &N)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC TSL_MOMENTS_COMB THEN
  MP_TAC(SPECL [`N:num`; `t:real`; `x:real`; `y:real`; `U:int->complex`]
    POISSON_PROGRESSION) THEN
  MP_TAC(SPECL [`N:num`; `t:real`; `x:real`; `y:real`; `U:int->complex`;
                `0`] POISSON_PROGRESSION_SUMMABLE) THEN
  MP_TAC(SPECL [`N:num`; `t:real`; `x:real`; `y:real`; `U:int->complex`;
                `1`] POISSON_PROGRESSION_SUMMABLE) THEN
  MP_TAC(SPECL [`N:num`; `t:real`; `x:real`; `y:real`; `U:int->complex`;
                `2`] POISSON_PROGRESSION_SUMMABLE) THEN
  ASM_SIMP_TAC[real_pow; REAL_POW_1; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The sums over one line c |-> (0,b,c) for a weight of period N in c.       *)
(* ------------------------------------------------------------------------- *)

let TSL_KM_LINE = prove
 (`!N (W:int#int#int->complex) t z b.
        ~(N = 0) /\ (!c. W(&0,b,c + &N) = W(&0,b,c)) /\
        &0 < t /\ &0 < Im z
        ==> family_sum (:int)
              (\c. W(&0,b,c) * Cx(km_schwartz t (&0,b,c) z)) =
            Cx(exp(--(t * real_of_int b pow 2))) *
            Cx(Im z / &N) *
            family_sum (:int)
             (\n. vsum (0..N-1)
                    (\j. W(&0,b,&j) *
                         cexp(Cx(&2) * Cx pi * ii *
                              Cx(real_of_int n * &j / &N))) *
                  Cx(--(pi * sqrt pi / (t * sqrt t)) *
                     (real_of_int n * Im z / &N) pow 2 *
                     exp(--(pi pow 2 *
                            (real_of_int n * Im z / &N) pow 2 / t))) *
                  cexp(Cx(&2) * Cx pi * ii *
                       Cx(real_of_int n * real_of_int b * Re z / &N)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `t:real`; `real_of_int b * Re z`; `Im z`;
    `\c:int. (W:int#int#int->complex)(&0,b,c)`]
   POISSON_PROGRESSION_KM) THEN
  ASM_REWRITE_TAC[REAL_ARITH
   `real_of_int n * (real_of_int b * x) / y =
    real_of_int n * real_of_int b * x / y`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`N:num`; `t:real`; `real_of_int b * Re z`; `Im z`;
    `\c:int. (W:int#int#int->complex)(&0,b,c)`;
    `Cx(--inv(&2 * pi))`; `Cx(&0)`; `Cx(t / pi)`]
   TSL_POISSON_MOMENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(exp(--(t * real_of_int b pow 2)))` o
    MATCH_MP FAMILY_SUM_COMPLEX_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `c:int` THEN
    ASM_SIMP_TAC[TSL_KM_SCHWARTZ_SLICE; CX_MUL; CX_SUB; CX_NEG; CX_POW] THEN
    CONV_TAC COMPLEX_RING;
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `c:int` THEN
    REWRITE_TAC[CX_MUL; CX_SUB; CX_NEG; CX_POW] THEN
    CONV_TAC COMPLEX_RING]);;

let TSL_SG_LINE = prove
 (`!N (W:int#int#int->complex) t z b.
        ~(N = 0) /\ (!c. W(&0,b,c + &N) = W(&0,b,c)) /\
        &0 < t /\ &0 < Im z
        ==> family_sum (:int)
              (\c. W(&0,b,c) * Cx(exp(--(t * form_qz (&0,b,c) z)))) =
            Cx(exp(--(t * real_of_int b pow 2))) *
            Cx(Im z / &N * sqrt(pi / t)) *
            family_sum (:int)
             (\n. vsum (0..N-1)
                    (\j. W(&0,b,&j) *
                         cexp(Cx(&2) * Cx pi * ii *
                              Cx(real_of_int n * &j / &N))) *
                  Cx(exp(--(pi pow 2 *
                            (real_of_int n * Im z / &N) pow 2 / t))) *
                  cexp(Cx(&2) * Cx pi * ii *
                       Cx(real_of_int n * real_of_int b * Re z / &N)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `t:real`; `real_of_int b * Re z`; `Im z`;
    `\c:int. (W:int#int#int->complex)(&0,b,c)`]
   POISSON_PROGRESSION) THEN
  ASM_REWRITE_TAC[REAL_ARITH
   `real_of_int n * (real_of_int b * x) / y =
    real_of_int n * real_of_int b * x / y`] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`N:num`; `t:real`; `real_of_int b * Re z`; `Im z`;
    `\c:int. (W:int#int#int->complex)(&0,b,c)`; `0`]
   POISSON_PROGRESSION_SUMMABLE) THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(exp(--(t * real_of_int b pow 2)))` o
    MATCH_MP FAMILY_SUM_COMPLEX_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `c:int` THEN
  ASM_SIMP_TAC[TSL_SG_SLICE; CX_MUL] THEN CONV_TAC COMPLEX_RING);;

let TSL_DZ_ALGEBRA = prove
 (`!t y r v g (w:complex) e.
        &0 < t /\ &0 < y
        ==> w * Cx((&1 / &2 - pi pow 2 * v pow 2 / t - r * pi * v) * g) * e =
            (ii * Cx y) *
            w *
            (Cx(&0) +
             --(Cx(t / y) * Cx r) * (--ii * Cx(pi * v / t)) +
             --(Cx(t / y) * ii) *
             Cx(inv(&2 * t) - pi pow 2 * v pow 2 / t pow 2)) *
            Cx g * e`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CX_MUL; CX_SUB; CX_DIV; CX_POW; CX_INV] THEN
  SUBGOAL_THEN `~(Cx t = Cx(&0)) /\ ~(Cx y = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let TSL_DZ_LINE = prove
 (`!N (W:int#int#int->complex) t z b.
        ~(N = 0) /\ (!c. W(&0,b,c + &N) = W(&0,b,c)) /\
        &0 < t /\ &0 < Im z
        ==> family_sum (:int)
              (\c. W(&0,b,c) *
                   --(Cx t * ii *
                      Cx(real_of_int b * Re z + real_of_int c) *
                      cnj(Cx(real_of_int b) * z + Cx(real_of_int c)) /
                      Cx(Im z pow 3)) *
                   Cx(exp(--(t * form_qz (&0,b,c) z)))) =
            Cx(exp(--(t * real_of_int b pow 2))) *
            --(ii * Cx(inv(&N) * sqrt(pi / t))) *
            family_sum (:int)
             (\n. vsum (0..N-1)
                    (\j. W(&0,b,&j) *
                         cexp(Cx(&2) * Cx pi * ii *
                              Cx(real_of_int n * &j / &N))) *
                  Cx((&1 / &2 -
                      pi pow 2 * (real_of_int n * Im z / &N) pow 2 / t -
                      real_of_int b * pi * (real_of_int n * Im z / &N)) *
                     exp(--(pi pow 2 *
                            (real_of_int n * Im z / &N) pow 2 / t))) *
                  cexp(Cx(&2) * Cx pi * ii *
                       Cx(real_of_int n * real_of_int b * Re z / &N)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `t:real`; `real_of_int b * Re z`; `Im z`;
    `\c:int. (W:int#int#int->complex)(&0,b,c)`;
    `Cx(&0)`; `--(Cx(t / Im z) * Cx(real_of_int b))`;
    `--(Cx(t / Im z) * ii)`]
   TSL_POISSON_MOMENTS) THEN
  ASM_REWRITE_TAC[REAL_ARITH
   `real_of_int n * (real_of_int b * x) / y =
    real_of_int n * real_of_int b * x / y`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ps")
   (CONJUNCTS_THEN2 (LABEL_TAC "ds") (LABEL_TAC "eq"))) THEN
  USE_THEN "ps" (MP_TAC o SPEC `Cx(exp(--(t * real_of_int b pow 2)))` o
    MATCH_MP FAMILY_SUM_COMPLEX_LMUL) THEN
  USE_THEN "eq" SUBST1_TAC THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `c:int` THEN
    ASM_SIMP_TAC[TSL_DZ_SLICE; CX_MUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING
   `!c:complex. t' = c * t /\ k = k' * c ==> k * t = k' * t'`) THEN
  EXISTS_TAC `ii * Cx(Im z)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[FAMILY_SUM_COMPLEX_LMUL; TSL_DZ_ALGEBRA];
    REWRITE_TAC[CX_MUL; CX_DIV; CX_INV] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The exact Poisson form of the three sums for a weight that is supported   *)
(* on the slice a = 0 and has the period N in c there.                       *)
(* ------------------------------------------------------------------------- *)

let KM_COEFF_DEGENERATE = prove
 (`!N W D t z.
        ~(N = 0) /\ (!q. norm(W q) <= &1) /\
        (!a b c. ~(a = &0) ==> W(a,b,c) = Cx(&0)) /\
        (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\
        &0 < t /\ &0 < Im z
        ==> km_coeff W D t z =
            Cx(exp(--(t * real_of_int D))) *
            vsum {b:int | b pow 2 = D}
              (\b. Cx(Im z / &N) *
                   family_sum (:int)
                    (\n. vsum (0..N-1)
                           (\j. W(&0,b,&j) *
                                cexp(Cx(&2) * Cx pi * ii *
                                     Cx(real_of_int n * &j / &N))) *
                         Cx(--(pi * sqrt pi / (t * sqrt t)) *
                            (real_of_int n * Im z / &N) pow 2 *
                            exp(--(pi pow 2 *
                                   (real_of_int n * Im z / &N) pow 2 / t))) *
                         cexp(Cx(&2) * Cx pi * ii *
                              Cx(real_of_int n * real_of_int b * Re z /
                                 &N))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL KM_COEFF_SLICE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; TSL_FINITE_INT_SQUARE] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[int_pow_th] THEN MATCH_MP_TAC TSL_KM_LINE THEN
  ASM_REWRITE_TAC[]);;

let SG_COEFF_DEGENERATE = prove
 (`!N W D t z.
        ~(N = 0) /\ (!q. norm(W q) <= &1) /\
        (!a b c. ~(a = &0) ==> W(a,b,c) = Cx(&0)) /\
        (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\
        &0 < t /\ &0 < Im z
        ==> sg_coeff W D t z =
            Cx(exp(--(t * real_of_int D))) *
            vsum {b:int | b pow 2 = D}
              (\b. Cx(Im z / &N * sqrt(pi / t)) *
                   family_sum (:int)
                    (\n. vsum (0..N-1)
                           (\j. W(&0,b,&j) *
                                cexp(Cx(&2) * Cx pi * ii *
                                     Cx(real_of_int n * &j / &N))) *
                         Cx(exp(--(pi pow 2 *
                                   (real_of_int n * Im z / &N) pow 2 / t))) *
                         cexp(Cx(&2) * Cx pi * ii *
                              Cx(real_of_int n * real_of_int b * Re z /
                                 &N))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sg_coeff] THEN
  MP_TAC(ISPECL
   [`\q:int#int#int. W q * Cx(exp(--(t * form_qz q z)))`; `D:int`]
   TSL_FAMILY_SUM_SLICE) THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[SG_COEFF_SUMMABLE; IN_UPPER_HALFPLANE];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; TSL_FINITE_INT_SQUARE] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[int_pow_th] THEN MATCH_MP_TAC TSL_SG_LINE THEN
  ASM_REWRITE_TAC[]);;

let SG_COEFF_DZ_DEGENERATE = prove
 (`!N W D t z.
        ~(N = 0) /\ (!q. norm(W q) <= &1) /\
        (!a b c. ~(a = &0) ==> W(a,b,c) = Cx(&0)) /\
        (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\
        &0 < t /\ &0 < Im z
        ==> wirtinger_dz (sg_coeff W D t) z =
            Cx(exp(--(t * real_of_int D))) *
            vsum {b:int | b pow 2 = D}
              (\b. --(ii * Cx(inv(&N) * sqrt(pi / t))) *
                   family_sum (:int)
                    (\n. vsum (0..N-1)
                           (\j. W(&0,b,&j) *
                                cexp(Cx(&2) * Cx pi * ii *
                                     Cx(real_of_int n * &j / &N))) *
                         Cx((&1 / &2 -
                             pi pow 2 *
                             (real_of_int n * Im z / &N) pow 2 / t -
                             real_of_int b * pi *
                             (real_of_int n * Im z / &N)) *
                            exp(--(pi pow 2 *
                                   (real_of_int n * Im z / &N) pow 2 / t))) *
                         cexp(Cx(&2) * Cx pi * ii *
                              Cx(real_of_int n * real_of_int b * Re z /
                                 &N))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`W:int#int#int->complex`; `&1`; `D:int`; `t:real`; `z:complex`]
   SG_COEFF_WIRTINGER_DZ) THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_UNIQUE) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP FAMILY_SUMS_SUMMABLE) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    TSL_FAMILY_SUM_SLICE)) THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[int_of_num_th; REAL_MUL_LZERO; REAL_ADD_LID; COMPLEX_MUL_LZERO;
    COMPLEX_ADD_LID; GSYM VSUM_COMPLEX_LMUL; TSL_FINITE_INT_SQUARE] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[int_pow_th] THEN MATCH_MP_TAC TSL_DZ_LINE THEN
  ASM_REWRITE_TAC[]);;
