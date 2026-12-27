(* ========================================================================= *)
(* Heegner points of level 32 and binary quadratic forms.                    *)
(*                                                                           *)
(* Let N be squarefree with N = 7 (mod 8), O the ring of integers of         *)
(* K = Q(sqrt(-N)) (imq_field N), Cl its class group and                     *)
(* pp = (2, (1 + sqrt(-N))/2) the prime above 2 of Congruent/heegnertau.ml.  *)
(* A point of level 2^k of a class c is a point z of the upper half-plane    *)
(* that represents (O, pp^k, c) (heegner_tau N 1 k c z). A form [A,B,C] is   *)
(* A x^2 + B x y + C y^2 with integers A, B, C; here A > 0 and               *)
(* B^2 - 4 A C = -N. Its root is the point z of the upper half-plane with    *)
(* A z^2 + B z + C = 0, and its ideal is                                     *)
(* A (Z z + Z) = Z A + Z (-B + sqrt(-N))/2                                   *)
(* (period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A))).             *)
(*                                                                           *)
(* The family heegner_x0 (level 32, on A : y^2 = x^3 + 4 x) of               *)
(* Congruent/heegnerfamily.ml in terms of forms:                             *)
(*                                                                           *)
(* - HEEGNER_X0_FORM: the root z of a form with 32 | A and B = 3 (mod 4) is  *)
(*   a point of level 32 of the class c of the ideal of the form, and        *)
(*   x032_point z = heegner_x0 N c;                                          *)
(* - HEEGNER_X0_FORM_EXISTS: conversely, every point of level 32 of a class  *)
(*   c is the root of such a form, whose ideal lies in c;                    *)
(* - HEEGNER_FORM_BETA: for a form with 32 | A the condition B = 3 (mod 4)   *)
(*   says that B = b (mod 64), where b is the solution of                    *)
(*   b^2 = -N (mod 128) with b = 3 (mod 4);                                  *)
(* - HEEGNER_FORM_GENUS_CHARACTER: for a divisor d of N, the genus character *)
(*   of d (genus_character (imq_field N) d) at the class of the ideal of a   *)
(*   form is the Jacobi symbol (n / d) of every number                       *)
(*   n = A x^2 + B x y + C y^2, x and y integers, that is prime to d.        *)
(*                                                                           *)
(* So the points of level 32 are the roots of the forms of discriminant -N   *)
(* with 32 | A whose middle coefficient is b modulo 64, b the square root of *)
(* -N modulo 128 with b = 3 (mod 4); the class of a point is the class of    *)
(* the ideal of its form; and the genus characters of Cl are, on the forms,  *)
(* the characters defined by the symbols of the represented numbers.         *)
(*                                                                           *)
(* Proofs. A form of squarefree discriminant is primitive (HFM_PRIMITIVE),   *)
(* so the first two statements are the dictionary HEEGNER_TAU_FORM,          *)
(* HEEGNER_TAU_FORM_CLASS of Congruent/heegnerforms.ml for the maximal       *)
(* order, at every level 2^k (HFM_TAU_FORM, HFM_TAU_FORM_EXISTS), with the   *)
(* values of the family at the points of a class (HEEGNER_X0_TAU). If 32 | A *)
(* then B^2 = -N = b^2 (mod 128); for B and b both 3 (mod 4) the number      *)
(* B + b is 2 (mod 4), so 64 divides B - b.                                  *)
(*                                                                           *)
(* The character. The ideal a of the form is a nonzero ideal of O of norm A  *)
(* (HFM_FORM_IDEAL; a form with A > 0 is determined by its root and its      *)
(* discriminant, HFM_ROOT_COEFF). The number al = A (x - y z) lies in a,     *)
(* and |al|^2 = A n for n = A x^2 + B x y + C y^2 (HFM_ROOT_NORM). If n is   *)
(* not 0, the principal ideal (al) is a j with an ideal j of norm n, whose   *)
(* class is inverse to the class of a (HFM_FORM_REPRESENTS). The genus       *)
(* character of the divisor d of N, which is odd, takes the value (n / d)    *)
(* at the class of j if n is prime to d (GENUS_CHARACTER_VALUE of            *)
(* ANT/genus_characters.ml), and the same value at the inverse class,        *)
(* because it is a homomorphism of Cl to {1,-1}                              *)
(* (HFM_GENUS_CHARACTER_INVERSE). If n = 0 then d = 1.                       *)
(*                                                                           *)
(* Sources: B. H. Gross, W. Kohnen, D. Zagier, "Heegner points and           *)
(* derivatives of L-series. II", Math. Ann. 278 (1987) (the Heegner points   *)
(* of level M as roots of the forms [A,B,C] with M | A and B in a fixed      *)
(* class modulo 2 M; the genus character of a form by the numbers it         *)
(* represents); D. A. Cox, "Primes of the form x^2 + n y^2" (section 7:      *)
(* forms and ideals, the numbers represented by a form as norms of ideals;   *)
(* sections 3 and 6: genus theory, the assigned characters).                 *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 13 theorems of this file are kept.  *)

needs "Congruent/heegnerforms.ml";;
needs "Congruent/heegnerfamily.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A form of squarefree discriminant is primitive: a common divisor d of     *)
(* A, B, C has d^2 | B^2 - 4 A C.                                            *)
(* ------------------------------------------------------------------------- *)

let HFM_PRIMITIVE = prove
 (`!N (A:int) (B:int) (C:int).
        squarefree N /\ B pow 2 - &4 * A * C = -- &N
        ==> !d. d divides A /\ d divides B /\ d divides C ==> d divides &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[squarefree] THEN STRIP_TAC THEN
  X_GEN_TAC `d:int` THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
   `(d:int) divides A /\ d divides B /\ d divides C
    ==> (d pow 2) divides (B pow 2 - &4 * A * C)`)) THEN
  ASM_REWRITE_TAC[INT_DIVIDES_RNEG] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int(abs d)`) THEN
  ASM_SIMP_TAC[num_divides; GSYM INT_OF_NUM_POW; GSYM INT_OF_NUM_EQ;
    INT_OF_NUM_OF_INT; INT_ABS_POS; INT_POW2_ABS; INT_DIVIDES_ONE] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The dictionary for the maximal order at level 2^k: the root of a form     *)
(* [A,B,C] of discriminant -N with A > 0, 2^k | A and, for k > 0,            *)
(* B = 3 (mod 4) is a point of level 2^k of the class of the ideal of the    *)
(* form, and every point of level 2^k of a class c is the root of such a     *)
(* form, whose ideal lies in c.                                              *)
(* ------------------------------------------------------------------------- *)

let HFM_TAU_FORM = prove
 (`!N k (A:int) (B:int) (C:int) z.
        squarefree N /\ (N == 7) (mod 8) /\ z IN upper_halfplane /\
        &0 < A /\ (&2 pow k) divides A /\
        (k = 0 \/ (B == -- &1) (mod &4)) /\
        B pow 2 - &4 * A * C = -- &N /\
        Cx(real_of_int A) * z pow 2 + Cx(real_of_int B) * z +
        Cx(real_of_int C) = Cx(&0)
        ==> ?c. c IN group_carrier
                      (class_group(ring_of_integers(imq_field N))) /\
                period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A))
                IN c /\
                heegner_tau N 1 k c z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP IMQ_ORDER_MAXIMAL) THEN
  MP_TAC(SPECL [`N:num`; `1`; `k:num`; `z:complex`] HEEGNER_TAU_FORM) THEN
  ASM_SIMP_TAC[ARITH; INT_POW_ONE; INT_MUL_LID] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`A:int`; `B:int`; `C:int`] THEN
    ASM_SIMP_TAC[HFM_PRIMITIVE];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:(complex->bool)->bool` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL
   [`N:num`; `1`; `k:num`; `c:(complex->bool)->bool`; `z:complex`;
    `A:int`; `B:int`; `C:int`] HEEGNER_TAU_FORM_CLASS) THEN
  ASM_SIMP_TAC[ARITH; INT_POW_ONE; INT_MUL_LID; HFM_PRIMITIVE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[HFM_PRIMITIVE]);;

let HFM_TAU_FORM_EXISTS = prove
 (`!N k c z.
        squarefree N /\ (N == 7) (mod 8) /\
        c IN group_carrier(class_group(ring_of_integers(imq_field N))) /\
        heegner_tau N 1 k c z
        ==> ?(A:int) (B:int) (C:int).
               &0 < A /\ (&2 pow k) divides A /\
               (k = 0 \/ (B == -- &1) (mod &4)) /\
               B pow 2 - &4 * A * C = -- &N /\
               Cx(real_of_int A) * z pow 2 + Cx(real_of_int B) * z +
               Cx(real_of_int C) = Cx(&0) /\
               period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A))
               IN c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HEEGNER_TAU_IN_UPPER_HALFPLANE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP IMQ_ORDER_MAXIMAL) THEN
  MP_TAC(SPECL [`N:num`; `1`; `k:num`; `z:complex`] HEEGNER_TAU_FORM) THEN
  ASM_REWRITE_TAC[ARITH; INT_POW_ONE; INT_MUL_LID] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [EXISTS_TAC `c:(complex->bool)->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`N:num`; `1`; `k:num`; `c:(complex->bool)->bool`; `z:complex`;
    `A:int`; `B:int`; `C:int`] HEEGNER_TAU_FORM_CLASS) THEN
  ASM_REWRITE_TAC[ARITH; INT_POW_ONE; INT_MUL_LID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Level 32: the roots of the forms are the points of the family             *)
(* heegner_x0.                                                               *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_X0_FORM = prove
 (`!N (A:int) (B:int) (C:int) z.
      squarefree N /\ (N == 7) (mod 8) /\ z IN upper_halfplane /\
      &0 < A /\ &32 divides A /\ (B == -- &1) (mod &4) /\
      B pow 2 - &4 * A * C = -- &N /\
      Cx(real_of_int A) * z pow 2 + Cx(real_of_int B) * z +
      Cx(real_of_int C) = Cx(&0)
      ==> ?c. c IN group_carrier
                    (class_group(ring_of_integers(imq_field N))) /\
              period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A))
              IN c /\
              heegner_tau N 1 5 c z /\
              x032_point z = heegner_x0 N c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `5`; `A:int`; `B:int`; `C:int`; `z:complex`]
    HFM_TAU_FORM) THEN
  ASM_SMT_TAC[HEEGNER_X0_TAU]);;

let HEEGNER_X0_FORM_EXISTS = prove
 (`!N c z. squarefree N /\ (N == 7) (mod 8) /\
           c IN group_carrier(class_group(ring_of_integers(imq_field N))) /\
           heegner_tau N 1 5 c z
           ==> ?(A:int) (B:int) (C:int).
                  &0 < A /\ &32 divides A /\ (B == -- &1) (mod &4) /\
                  B pow 2 - &4 * A * C = -- &N /\
                  Cx(real_of_int A) * z pow 2 + Cx(real_of_int B) * z +
                  Cx(real_of_int C) = Cx(&0) /\
                  period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A))
                  IN c`,
  ASM_SMT_TAC[HFM_TAU_FORM_EXISTS]);;

(* ------------------------------------------------------------------------- *)
(* The class of B modulo 64. If 32 | A then B^2 = -N (mod 128). Let          *)
(* b^2 = -N (mod 128) and b = 3 (mod 4). If B = 3 (mod 4), write             *)
(* B = 4 u - 1, b = 4 v - 1: then 8 (u - v) (2 (u + v) - 1) = B^2 - b^2 is   *)
(* divisible by 128, and 2 (u + v) - 1 is odd, so 16 | u - v.                *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_FORM_BETA = prove
 (`!N (A:int) (B:int) (C:int) (b:int).
      &32 divides A /\ B pow 2 - &4 * A * C = -- &N /\
      (b pow 2 == -- &N) (mod &128) /\ (b == -- &1) (mod &4)
      ==> ((B == -- &1) (mod &4) <=> (B == b) (mod &64))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_congruent; int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `a:int`)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_TAC `w:int`) (X_CHOOSE_TAC `v:int`)))) THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_TAC `u:int`) THEN
    SUBGOAL_THEN `(&16:int) divides (u - v)` MP_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!m:int. coprime(m,d) /\ d divides x * m ==> d divides x`) THEN
      EXISTS_TAC `&2 * (u + v) - &1:int` THEN CONJ_TAC THENL
       [SUBST1_TAC(SYM(INT_REDUCE_CONV `(&2:int) pow 4`)) THEN
        REWRITE_TAC[INT_COPRIME_RPOW] THEN DISJ1_TAC THEN
        REWRITE_TAC[int_coprime] THEN
        MAP_EVERY EXISTS_TAC [`-- &1:int`; `u + v:int`] THEN INT_ARITH_TAC;
        REWRITE_TAC[int_divides] THEN EXISTS_TAC `a * C - w:int` THEN
        REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
        CONV_TAC INT_RING];
      REWRITE_TAC[int_divides] THEN MATCH_MP_TAC MONO_EXISTS THEN
      GEN_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      INT_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_TAC `q:int`) THEN EXISTS_TAC `v + &16 * q:int` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The root of a form with real coefficients. A form [A,B,C] with A > 0 is   *)
(* determined by its discriminant and its root z in the upper half-plane,    *)
(* since 2 A Re z = -B and (2 A Im z)^2 = 4 A C - B^2. For real x, y the     *)
(* number al = A (x - y z) has |al|^2 = A (A x^2 + B x y + C y^2).           *)
(* ------------------------------------------------------------------------- *)

let HFM_ROOT_COEFF = prove
 (`!a b c a' b' c' z.
        &0 < Im z /\ &0 < a /\ &0 < a' /\
        b pow 2 - &4 * a * c = b' pow 2 - &4 * a' * c' /\
        Cx a * z pow 2 + Cx b * z + Cx c = Cx(&0) /\
        Cx a' * z pow 2 + Cx b' * z + Cx c' = Cx(&0)
        ==> a' = a /\ b' = b /\ c' = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL IMQP_FORM_RE_IM) THEN
  MP_TAC(SPECL [`a':real`; `b':real`; `c':real`; `z:complex`]
    IMQP_FORM_RE_IM) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `a':real = a` SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `(a' - a) * (a' + a) * Im z pow 2 = &0` MP_TAC THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      CONV_TAC REAL_RING;
      REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; ARITH_EQ] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `b':real = b` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  UNDISCH_TAC `b pow 2 - &4 * a * c = b pow 2 - &4 * a * c'` THEN
  UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD);;

let HFM_ROOT_NORM = prove
 (`!a b c x y z.
        ~(Im z = &0) /\ Cx a * z pow 2 + Cx b * z + Cx c = Cx(&0)
        ==> norm(Cx x * Cx a - Cx y * Cx a * z) pow 2 =
            a * (a * x pow 2 + b * x * y + c * y pow 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP IMQP_FORM_RE_IM) THEN
  REWRITE_TAC[COMPLEX_SQNORM; RE_SUB; IM_SUB; RE_MUL_CX; IM_MUL_CX; RE_CX;
              IM_CX] THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* The ideal of a form [A,B,C] of discriminant -N with A > 0 is a nonzero    *)
(* ideal of the ring of integers, of norm A: it is an invertible ideal       *)
(* a (Z z + Z) with a = A, whose norm n satisfies n A' = |a|^2 for the form  *)
(* [A',B',C'] of discriminant -N with the root z, and A' = A.                *)
(* ------------------------------------------------------------------------- *)

let HFM_FORM_IDEAL = prove
 (`!N (A:int) (B:int) (C:int) z.
        squarefree N /\ (N == 7) (mod 8) /\ z IN upper_halfplane /\
        &0 < A /\ B pow 2 - &4 * A * C = -- &N /\
        Cx(real_of_int A) * z pow 2 + Cx(real_of_int B) * z +
        Cx(real_of_int C) = Cx(&0)
        ==> ring_ideal (ring_of_integers(imq_field N))
              (period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A))) /\
            ~(period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A)) =
              {Cx(&0)}) /\
            &(ideal_norm (ring_of_integers(imq_field N))
               (period_lattice (Cx(real_of_int A) * z)
                               (Cx(real_of_int A)))):int = A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IMQ_ORDER_MAXIMAL) THEN
  MP_TAC(SPECL [`N:num`; `0`; `A:int`; `B:int`; `C:int`; `z:complex`]
    HFM_TAU_FORM) THEN
  ASM_REWRITE_TAC[INT_POW; INT_DIVIDES_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(complex->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`conductor_order (imq_field N) 1`; `c:(complex->bool)->bool`;
    `period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A))`]
   PICARD_CLASS_MEMBER) THEN
  ASM_REWRITE_TAC[IMQ_ORDER_CLAUSES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < real_of_int A /\ &0 < Im z` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `&0:int < A` THEN UNDISCH_TAC `z IN upper_halfplane` THEN
    SIMP_TAC[IN_UPPER_HALFPLANE; int_lt; int_of_num_th];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `1`] HFORM_ARITH) THEN
  ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `1`; `Cx(real_of_int A)`; `z:complex`]
    IMQ_ORDER_INVERTIBLE_IDEAL_FORM) THEN
  ASM_SIMP_TAC[ARITH_EQ; CX_INJ; REAL_LT_IMP_NZ; INT_POW_ONE; INT_MUL_LID;
               COMPLEX_NORM_CX; REAL_POW2_ABS] THEN
  DISCH_THEN(X_CHOOSE_THEN `A':int` (X_CHOOSE_THEN `B':int`
   (X_CHOOSE_THEN `C':int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `real_of_int A' = real_of_int A` ASSUME_TAC THENL
   [ASM_SMT_TAC[HFM_ROOT_COEFF];
    ALL_TAC] THEN
  UNDISCH_TAC
   `&(ideal_norm (ring_of_integers (imq_field N))
       (period_lattice (Cx (real_of_int A) * z) (Cx (real_of_int A)))) *
    real_of_int A' = real_of_int A pow 2` THEN
  ASM_REWRITE_TAC[int_eq; int_of_num_th] THEN
  UNDISCH_TAC `&0 < real_of_int A` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The numbers represented by a form are norms of ideals. Let a be the ideal *)
(* of the form [A,B,C] and n = A x^2 + B x y + C y^2 with integers x, y, not *)
(* 0. The number al = A x - y (A z) of a has |al|^2 = A n, so the principal  *)
(* ideal (al), which a contains and therefore divides, is a j for an ideal j *)
(* of norm n; the classes of a and j are inverse to each other.              *)
(* ------------------------------------------------------------------------- *)

let HFM_FORM_REPRESENTS = prove
 (`!N (A:int) (B:int) (C:int) z (x:int) (y:int).
        squarefree N /\ (N == 7) (mod 8) /\ z IN upper_halfplane /\
        &0 < A /\ B pow 2 - &4 * A * C = -- &N /\
        Cx(real_of_int A) * z pow 2 + Cx(real_of_int B) * z +
        Cx(real_of_int C) = Cx(&0) /\
        ~(A * x pow 2 + B * x * y + C * y pow 2 = &0)
        ==> ?j. ring_ideal (ring_of_integers(imq_field N)) j /\
                ~(j = {Cx(&0)}) /\
                &(ideal_norm (ring_of_integers(imq_field N)) j):int =
                A * x pow 2 + B * x * y + C * y pow 2 /\
                group_mul (class_group(ring_of_integers(imq_field N)))
                  (ideal_class (ring_of_integers(imq_field N))
                    (period_lattice (Cx(real_of_int A) * z)
                                    (Cx(real_of_int A))))
                  (ideal_class (ring_of_integers(imq_field N)) j) =
                group_id (class_group(ring_of_integers(imq_field N)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IMQ_ORDER_MAXIMAL) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP IMQ_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `ring_0(ring_of_integers(imq_field N)) = Cx(&0)`
  ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS; HGP_IMQ_OPS]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL HFM_FORM_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `a = period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A))` THEN
  ABBREV_TAC `n:int = A * x pow 2 + B * x * y + C * y pow 2` THEN
  ABBREV_TAC `O = ring_of_integers(imq_field N)` THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `al = Cx(real_of_int x) * Cx(real_of_int A) -
         Cx(real_of_int y) * Cx(real_of_int A) * z` THEN
  SUBGOAL_THEN `(al:complex) IN a` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["al"; "a"] THEN
    REWRITE_TAC[IN_PERIOD_LATTICE; lattice_point] THEN
    MAP_EVERY EXISTS_TAC [`--y:int`; `x:int`] THEN
    REWRITE_TAC[int_neg_th; CX_NEG] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < real_of_int A /\ &0 < Im z /\ ~(real_of_int n = &0)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`&0:int < A`; `z IN upper_halfplane`; `~(n:int = &0)`] THEN
    SIMP_TAC[IN_UPPER_HALFPLANE; int_lt; int_eq; int_of_num_th];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(al:complex) pow 2 = real_of_int A * real_of_int n`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["al"; "n"] THEN
    REWRITE_TAC[int_mul_th; int_add_th; int_pow_th] THEN
    MATCH_MP_TAC HFM_ROOT_NORM THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(al = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_NORM_0; REAL_ENTIRE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(al:complex) IN ring_carrier O` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ideal_generated O {al:complex} = {Cx(&0)})` ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_GENERATED_INC; SING_SUBSET; IN_SING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:complex ring`; `ideal_generated O {al:complex}`; `a:complex->bool`]
   DEDEKIND_IDEAL_SUBSET_IFF_DIVIDES) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[SING_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:complex->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`O:complex ring`; `a:complex->bool`; `j:complex->bool`]
    IDEAL_PROD_EQ_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`N:num`; `1`; `al:complex`]
      IMQ_ORDER_IDEAL_NORM_PRINCIPAL) THEN
    MP_TAC(SPECL [`N:num`; `1`; `a:complex->bool`; `j:complex->bool`]
      IMQ_ORDER_IDEAL_NORM_MUL) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    UNDISCH_TAC
     `&(ideal_norm (O:complex ring) (a:complex->bool)):int = A` THEN
    REWRITE_TAC[int_eq; int_of_num_th] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `&0 < real_of_int A` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[CLASS_GROUP_MUL; IDEAL_CLASS_EQ_ID; principal_ideal] THEN
    EXISTS_TAC `al:complex` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A genus character, being a homomorphism of the class group to {1,-1},     *)
(* has the same value at two classes that are inverse to each other (in any  *)
(* field Q(sqrt(-n)), n squarefree, for an odd divisor d of n). The divisors *)
(* of a number N = 7 (mod 8) are odd.                                        *)
(* ------------------------------------------------------------------------- *)

let HFM_GENUS_CHARACTER_INVERSE = prove
 (`!(k:A ring) x n d a b.
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &n) /\
        squarefree n /\ d divides n /\ ODD d /\
        a IN group_carrier(class_group(ring_of_integers k)) /\
        b IN group_carrier(class_group(ring_of_integers k)) /\
        group_mul (class_group(ring_of_integers k)) a b =
        group_id (class_group(ring_of_integers k))
        ==> genus_character k d a = genus_character k d b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL GENUS_CHARACTER_MUL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x:A`; `n:num`; `d:num`;
    `group_id(class_group(ring_of_integers(k:A ring)))`;
    `group_id(class_group(ring_of_integers(k:A ring)))`]
   GENUS_CHARACTER_MUL) THEN
  ASM_SMT_TAC[GROUP_ID; GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The genus characters on forms: the character of a divisor d of N at the   *)
(* class c of the ideal of a form is the Jacobi symbol (n / d) of every      *)
(* number n prime to d that the form represents. If n is not 0 it is the     *)
(* norm of an ideal of the class inverse to c; if n = 0 then d = 1.          *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_FORM_GENUS_CHARACTER = prove
 (`!N d (A:int) (B:int) (C:int) z c (x:int) (y:int).
      squarefree N /\ (N == 7) (mod 8) /\ d divides N /\
      z IN upper_halfplane /\ &0 < A /\
      B pow 2 - &4 * A * C = -- &N /\
      Cx(real_of_int A) * z pow 2 + Cx(real_of_int B) * z +
      Cx(real_of_int C) = Cx(&0) /\
      c IN group_carrier(class_group(ring_of_integers(imq_field N))) /\
      period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A)) IN c /\
      coprime(A * x pow 2 + B * x * y + C * y pow 2,&d)
      ==> genus_character (imq_field N) d c =
          jacobi(num_of_int(A * x pow 2 + B * x * y + C * y pow 2),d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IMQ_FIELD) THEN
  ASM_CASES_TAC `(A:int) * x pow 2 + B * x * y + C * y pow 2 = &0` THENL
   [UNDISCH_TAC
     `coprime((A:int) * x pow 2 + B * x * y + C * y pow 2,&d)` THEN
    ASM_SIMP_TAC[GSYM num_coprime; COPRIME_0; JACOBI_1;
      GENUS_CHARACTER_1];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IMQ_ORDER_MAXIMAL) THEN
  MP_TAC(ISPECL
   [`conductor_order (imq_field N) 1`; `c:(complex->bool)->bool`;
    `period_lattice (Cx(real_of_int A) * z) (Cx(real_of_int A))`]
   PICARD_CLASS_MEMBER) THEN
  ASM_REWRITE_TAC[IMQ_ORDER_CLAUSES] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPEC_ALL HFM_FORM_REPRESENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:complex->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC)))) THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [GSYM num_coprime]) THEN
  MP_TAC(ISPECL
   [`imq_field N`; `ii * Cx(sqrt(&N))`; `N:num`; `d:num`;
    `j:complex->bool`] GENUS_CHARACTER_VALUE) THEN
  ASM_SIMP_TAC[CONJUNCT1 HGP_IMQ_OPS; TZH_CONG8_ODD] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC HFM_GENUS_CHARACTER_INVERSE THEN
  MAP_EVERY EXISTS_TAC [`ii * Cx(sqrt(&N))`; `N:num`] THEN
  ASM_SIMP_TAC[TZH_CONG8_ODD; IDEAL_CLASS_IN_CLASS_GROUP;
    DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS; HGP_IMQ_OPS]);;
