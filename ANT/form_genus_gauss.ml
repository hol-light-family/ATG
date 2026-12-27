(* ========================================================================= *)
(* The finite Fourier transform of the generalized genus character on        *)
(* integral binary quadratic forms. A form is a triple (a,b,c) of integers,  *)
(* standing for a x^2 + b x y + c y^2; the discriminant b^2 - 4 a c has the  *)
(* polar form B((a,b,c),(a',b',c')) = 2 b b' - 4 a c' - 4 a' c; (x / d) is   *)
(* the Jacobi symbol. For an odd squarefree d the character chi_d =          *)
(* form_genus_character d of ANT/form_genus_character.ml is, up to the       *)
(* factor d and a quadratic Gauss sum, its own Fourier transform on the      *)
(* forms modulo d:                                                           *)
(*                                                                           *)
(*   FGS_FOURIER_NESTED             for every integer t, the iterated sum    *)
(*                                  over 0 <= a, b, c < d of                 *)
(*                                    chi_d(a,b,c) exp(2 pi i t B / d),      *)
(*                                  B = B((a,b,c),(a',b',c')), is            *)
(*                                    d chi_d(a',b',c') G(t),                *)
(*                                  G(t) the sum over 0 <= x < d of          *)
(*                                    (x / d) exp(-2 pi i t x / d)           *)
(*   FGS_FOURIER_PRIME              the same at an odd prime p, with any     *)
(*                                  function of period p on the integers in  *)
(*                                  the place of n -> exp(2 pi i t n / p)    *)
(*                                                                           *)
(* Auxiliary results of general use: a sum of a function of period n over an *)
(* arithmetic progression of n terms whose difference is prime to n          *)
(* (FGS_VSUM_AFFINE, FGS_VSUM_SCALE), and over one residue class             *)
(* (FGS_VSUM_DELTA); the Chinese remainder theorem for sums (FGS_VSUM_CRT,   *)
(* FGS_VSUM_CRT_3); the number 1 + (z / p) of square roots of z modulo an    *)
(* odd prime p (FGS_SQRT_COUNT); the sum of ((n^2 - e) / p) over n modulo p  *)
(* (FGS_JACOBI_QUADRATIC); the sum of the symbols of the values of a binary  *)
(* form over the projective line modulo p (FGS_JACOBI_LINE); the sum of a    *)
(* periodic function twisted by the Legendre symbol (FGS_TWIST_PRIME); the   *)
(* multiplicativity of the quadratic Gauss sum (FGS_GAUSS_MUL); the          *)
(* exponential exp(2 pi i a / n) as a function of a modulo n (FGS_CEXP_CONG, *)
(* FGS_CEXP_CRT); sums over the integers of an interval in a residue class   *)
(* and over triples (FGS_VSUM_PROGRESSION, FGS_VSUM_SEGMENT, FGS_VSUM_BOX).  *)
(*                                                                           *)
(* Proofs. Modulo an odd prime p the forms with a nonzero character are the  *)
(* unit multiples of squares of linear forms: a (1,2 m,m^2) with a prime to  *)
(* p, where chi_p = (a / p), and (0,0,c) with c prime to p, where chi_p =    *)
(* (c / p). On them B takes the values -4 a (a' m^2 - b' m + c') and         *)
(* -4 a' c. The sum over a (over c) is the Gauss sum G(t) times the symbol   *)
(* of the value of the form (a',b',c') at the point (m,-1) (at (1,0)) of the *)
(* projective line, and the sum of these p + 1 symbols is p chi_p(a',b',c'): *)
(* complete the square and use that the sum of ((n^2 - e) / p) over n is     *)
(* p - 1 if p divides e and -1 if not. The latter is the count of the        *)
(* solutions of y^2 = n^2 - e: with u = n - y they are the solutions of      *)
(* u (2 n - u) = e, one for each u prime to p. For d = p e the forms modulo  *)
(* d are the e u + p w with u modulo p and w modulo e; there the character   *)
(* is (e / p) (p / e) chi_p(u) chi_e(w), the exponential is the product of   *)
(* the exponentials for p and e, and the Gauss sum G(t) splits in the same   *)
(* way; induction on d.                                                      *)
(*                                                                           *)
(* Sources: J. H. Bruinier and K. Ono, "Heegner divisors, L-functions and    *)
(* harmonic weak Maass forms", Proposition 4.2, who derive the transform     *)
(* from an identity of N.-P. Skoruppa, "Explicit formulas for the Fourier    *)
(* coefficients of Jacobi and elliptic modular forms"; B. Gross, W. Kohnen   *)
(* and D. Zagier, "Heegner points and derivatives of L-series. II", section  *)
(* I.2 (the character). The proof given here is direct.                      *)
(*                                                                           *)
(* Uses: ANT/form_genus_character.ml (the character: its value at a prime,   *)
(* its multiplicativity, congruences, scaling), Library/jacobi.ml            *)
(* (int_jacobi) and Multivariate/transcendentals.ml (the complex             *)
(* exponential, sums of complex numbers).                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 46 of the 48 theorems of this file are kept.  *)

needs "ANT/form_genus_character.ml";;
needs "Multivariate/transcendentals.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* An odd prime p and the Legendre symbol int_jacobi(a,&p): it is 0 exactly  *)
(* for the multiples of p and its square is 1 otherwise; the symbol of 4 a   *)
(* is that of a (for every odd modulus).                                     *)
(* ------------------------------------------------------------------------- *)

let FGS_COPRIME = prove
 (`!p a:int. prime p /\ ~(&p divides a) ==> coprime(a,&p)`,
  ASM_SMT_TAC[INT_COPRIME_SYM; INT_PRIME_COPRIME_EQ; INT_PRIME]);;

let FGS_DIVIDES_2 = prove
 (`!p. prime p /\ ~(p = 2) ==> ~((&p:int) divides &2)`,
  REWRITE_TAC[GSYM num_divides] THEN
  MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2]);;

let FGS_DIVIDES_MUL_2 = prove
 (`!p a:int. prime p /\ ~(p = 2) ==> (&p divides &2 * a <=> &p divides a)`,
  SIMP_TAC[PRIME_INT_DIVPROD_EQ; FGS_DIVIDES_2]);;

let FGS_COPRIME_2 = prove
 (`!p a:int. prime p /\ ~(p = 2) /\ ~(&p divides a) ==> coprime(&2 * a,&p)`,
  ASM_SMT_TAC[FGS_COPRIME; FGS_DIVIDES_MUL_2]);;

let FGS_JACOBI_EQ_0 = prove
 (`!p a. prime p ==> (int_jacobi(a,&p) = &0 <=> &p divides a)`,
  ASM_SMT_TAC[INT_JACOBI_EQ_0; PRIME_IMP_NZ; INT_COPRIME_SYM;
    INT_PRIME_COPRIME_EQ; INT_PRIME]);;

let FGS_JACOBI_SQ = prove
 (`!p a. prime p /\ ~(&p divides a)
         ==> int_jacobi(a,&p) * int_jacobi(a,&p) = &1`,
  ASM_SMT_TAC[FGS_JACOBI_EQ_0; INT_JACOBI_CASES]);;

let FGS_JACOBI_4 = prove
 (`!d a. ODD d ==> int_jacobi(&4 * a,&d) = int_jacobi(a,&d)`,
  ASM_SMT_TAC[INT_JACOBI_LMUL; INT_JACOBI_SQUARED; num_coprime; COPRIME_2]);;

let FGS_PRIME_ODD = prove
 (`!p. prime p /\ ~(p = 2) ==> ODD p /\ ~(p = 0)`,
  MESON_TAC[PRIME_ODD; PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* Sums over a complete system of residues. For b prime to n the map         *)
(* s -> a + s b permutes the residues modulo n, so the sum of a function of  *)
(* period n over the n terms of an arithmetic progression with difference b  *)
(* is its sum over 0, ..., n - 1. A sum over 0, ..., n - 1 that is           *)
(* restricted to one residue class has one term.                             *)
(* ------------------------------------------------------------------------- *)

let FGS_RESIDUE = prove
 (`!n c:int. ~(n = 0)
             ==> num_of_int(c rem &n) IN 0..n-1 /\
                 &(num_of_int(c rem &n)):int = c rem &n /\
                 (&(num_of_int(c rem &n)) == c) (mod &n)`,
  ASM_SMT_TAC[INT_OF_NUM_OF_INT; INT_CONG_LREM; INT_CONG_REFL; IN_NUMSEG]);;

let FGS_RESIDUE_UNIQUE = prove
 (`!n s t. ~(n = 0) /\ s IN 0..n-1 /\ t IN 0..n-1 /\
           (&s:int == &t) (mod &n)
           ==> s = t`,
  REWRITE_TAC[IN_NUMSEG; LE_0; GSYM num_congruent] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let FGS_AFFINE_IMAGE = prove
 (`!n a b:int.
        ~(n = 0) /\ coprime(b,&n)
        ==> (!s t. s IN 0..n-1 /\ t IN 0..n-1 /\
                   num_of_int((a + &s * b) rem &n) =
                   num_of_int((a + &t * b) rem &n)
                   ==> s = t) /\
            IMAGE (\s. num_of_int((a + &s * b) rem &n)) (0..n-1) = 0..n-1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC FGS_RESIDUE_UNIQUE THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `int_of_num`) THEN
    ASM_SIMP_TAC[FGS_RESIDUE; INT_REM_EQ] THEN
    UNDISCH_TAC `coprime(b:int,&n)` THEN CONV_TAC INTEGER_RULE;
    DISCH_TAC THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
    REWRITE_TAC[FINITE_NUMSEG; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[FGS_RESIDUE; CARD_IMAGE_INJ; FINITE_NUMSEG]]);;

let FGS_ISUM_AFFINE = prove
 (`!n a b (f:int->int).
        ~(n = 0) /\ coprime(b,&n) /\
        (!i j. (i == j) (mod &n) ==> f i = f j)
        ==> isum (0..n-1) (\s. f(a + &s * b)) = isum (0..n-1) (\s. f(&s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL FGS_AFFINE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP ISUM_IMAGE th]) THEN
  ASM_SMT_TAC[ISUM_EQ; o_THM; FGS_RESIDUE]);;

let FGS_VSUM_AFFINE = prove
 (`!n a b (f:int->complex).
        ~(n = 0) /\ coprime(b,&n) /\
        (!i j. (i == j) (mod &n) ==> f i = f j)
        ==> vsum (0..n-1) (\s. f(a + &s * b)) = vsum (0..n-1) (\s. f(&s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL FGS_AFFINE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP VSUM_IMAGE
     (CONJ (SPECL [`0`; `n - 1`] FINITE_NUMSEG) th)]) THEN
  ASM_SMT_TAC[VSUM_EQ; o_THM; FGS_RESIDUE]);;

let FGS_VSUM_SCALE = prove
 (`!n b (f:int->complex).
        ~(n = 0) /\ coprime(b,&n) /\
        (!i j. (i == j) (mod &n) ==> f i = f j)
        ==> vsum (0..n-1) (\s. f(&s * b)) = vsum (0..n-1) (\s. f(&s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `&0:int`; `b:int`; `f:int->complex`]
    FGS_VSUM_AFFINE) THEN
  ASM_REWRITE_TAC[INT_ADD_LID]);;

let FGS_RESIDUE_EQ = prove
 (`!n c s. ~(n = 0) /\ s IN 0..n-1
           ==> ((&s == c) (mod &n) <=> s = num_of_int(c rem &n))`,
  ASM_SMT_TAC[FGS_RESIDUE_UNIQUE; FGS_RESIDUE; INT_CONG_RREM]);;

let FGS_ISUM_DELTA = prove
 (`!n c (g:int->int).
        ~(n = 0) /\ (!i j. (i == j) (mod &n) ==> g i = g j)
        ==> isum (0..n-1) (\s. if (&s == c) (mod &n) then g(&s) else &0) =
            g c`,
  ASM_SIMP_TAC[FGS_RESIDUE_EQ; FGS_RESIDUE; ISUM_DELTA]);;

let FGS_VSUM_DELTA = prove
 (`!n c (g:int->complex).
        ~(n = 0) /\ (!i j. (i == j) (mod &n) ==> g i = g j)
        ==> vsum (0..n-1)
                 (\s. if (&s == c) (mod &n) then g(&s) else Cx(&0)) =
            g c`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum (0..n-1)
         (\s. if s = num_of_int(c rem &n) then (g:int->complex) c
              else vec 0)` THEN
  ASM_SMT_TAC[VSUM_EQ; FGS_RESIDUE_EQ; COMPLEX_VEC_0; FGS_RESIDUE;
    VSUM_DELTA]);;

(* ------------------------------------------------------------------------- *)
(* Sums of Legendre symbols modulo an odd prime p. The sum over all residues *)
(* is 0, also along an arithmetic progression; a linear congruence with a    *)
(* unit coefficient has one solution; the number of square roots of z        *)
(* modulo p is 1 + (z/p).                                                    *)
(* ------------------------------------------------------------------------- *)

let FGS_JACOBI_SUM = prove
 (`!p. prime p /\ ~(p = 2) ==> isum (0..p-1) (\s. int_jacobi(&s,&p)) = &0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPEC `p:num` JACOBI_SUM_RESIDUES) THEN
  ASM_REWRITE_TAC[NUMSEG_LT; INT_JACOBI_NUMS]);;

let FGS_JACOBI_SUM_AFFINE = prove
 (`!p a b. prime p /\ ~(p = 2) /\ ~(&p divides b)
           ==> isum (0..p-1) (\s. int_jacobi(a + &s * b,&p)) = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `a:int`; `b:int`; `\m:int. int_jacobi(m,&p)`]
        FGS_ISUM_AFFINE) THEN
  ASM_SMT_TAC[FGS_JACOBI_SUM; FGS_COPRIME; PRIME_IMP_NZ; INT_JACOBI_CONG]);;

let FGS_LINEAR_COUNT = prove
 (`!p a b c. prime p /\ ~(&p divides a)
             ==> isum (0..p-1)
                      (\s. if (b + &s * a == c) (mod &p) then &1 else &0) =
                 &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`p:num`; `b:int`; `a:int`;
                 `\x:int. if (x == c) (mod &p) then &1:int else &0`]
        FGS_ISUM_AFFINE) THEN
  ASM_SIMP_TAC[FGS_COPRIME] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[FGS_ISUM_DELTA]);;

let FGS_JACOBI_SQUARE = prove
 (`!p y z. prime p /\ ~(&p divides z) /\ (y pow 2 == z) (mod &p)
           ==> int_jacobi(z,&p) = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP INT_JACOBI_CONG) THEN
  SUBGOAL_THEN `coprime(y:int,&p)`
   (fun th -> ASM_REWRITE_TAC[th; INT_JACOBI_SQUARED; INT_OF_NUM_EQ]) THEN
  MATCH_MP_TAC FGS_COPRIME THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN UNDISCH_TAC `~((&p:int) divides z)` THEN REWRITE_TAC[] THEN
  UNDISCH_TAC `((y:int) pow 2 == z) (mod &p)` THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

let FGS_JACOBI_EQ_1 = prove
 (`!p z. prime p /\ int_jacobi(z,&p) = &1
         ==> ?y:int. (y pow 2 == z) (mod &p)`,
  ASM_SMT_TAC[int_jacobi; JACOBI_PRIME; num_congruent; INT_OF_NUM_POW;
    INT_CONG_RREM]);;

let FGS_SQRT_COUNT = prove
 (`!p z. prime p /\ ~(p = 2)
         ==> isum (0..p-1)
                  (\s. if (&s pow 2 == z) (mod &p) then &1 else &0) =
             &1 + int_jacobi(z,&p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_CASES_TAC `(&p:int) divides z` THENL
   [SUBGOAL_THEN `int_jacobi(z,&p) = &0` SUBST1_TAC THENL
     [ASM_SIMP_TAC[FGS_JACOBI_EQ_0]; ALL_TAC] THEN
    REWRITE_TAC[INT_ADD_RID] THEN
    TRANS_TAC EQ_TRANS
     `isum (0..p-1) (\s. if (&s:int == &0) (mod &p) then &1 else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `s:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[INT_CONG_0_DIVIDES] THEN
      TRANS_TAC EQ_TRANS `(&p:int) divides &s * &s` THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM INT_POW_2] THEN
        UNDISCH_TAC `(&p:int) divides z` THEN CONV_TAC INTEGER_RULE;
        ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ]];
      ASM_SIMP_TAC[FGS_ISUM_DELTA]];
    ALL_TAC] THEN
  ASM_CASES_TAC `?y:int. (y pow 2 == z) (mod &p)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `y:int`) THEN
    ASM_SIMP_TAC[FGS_JACOBI_SQUARE] THEN
    TRANS_TAC EQ_TRANS
     `isum (0..p-1)
           (\s. (if (&s == y:int) (mod &p) then &1 else &0) +
                (if (&s == --y:int) (mod &p) then &1 else &0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `s:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(((&s:int) pow 2 == z) (mod &p) <=>
         (&s == y:int) (mod &p) \/ (&s == --y:int) (mod &p)) /\
        ~((&s == y:int) (mod &p) /\ (&s == --y:int) (mod &p))`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [TRANS_TAC EQ_TRANS `(&p:int) divides (&s - y) * (&s - --y)` THEN
          CONJ_TAC THENL
           [UNDISCH_TAC `((y:int) pow 2 == z) (mod &p)` THEN
            SPEC_TAC(`&s:int`,`x:int`) THEN CONV_TAC INTEGER_RULE;
            ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ; INT_CONG]];
          DISCH_TAC THEN UNDISCH_TAC `~((&p:int) divides z)` THEN
          REWRITE_TAC[] THEN
          SUBGOAL_THEN `(&p:int) divides y` MP_TAC THENL
           [MP_TAC(SPECL [`p:num`; `y:int`] FGS_DIVIDES_MUL_2) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
            POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
            UNDISCH_TAC `((y:int) pow 2 == z) (mod &p)` THEN
            CONV_TAC INTEGER_RULE]];
        ASM_SMT_TAC[]];
      ASM_SIMP_TAC[ISUM_ADD_NUMSEG; FGS_ISUM_DELTA]];
    ASM_SMT_TAC[FGS_JACOBI_EQ_0; FGS_JACOBI_EQ_1; INT_JACOBI_CASES;
      ISUM_EQ_0_NUMSEG]]);;

(* ------------------------------------------------------------------------- *)
(* The sum of the symbols ((n^2 - e)/p) over n modulo p is p - 1 if p        *)
(* divides e and -1 otherwise: the number of solutions of y^2 = n^2 - e is   *)
(* the number of pairs (u,n) with u (2 n - u) = e, u = n - y, and for every  *)
(* u prime to p there is one n.                                              *)
(* ------------------------------------------------------------------------- *)

let FGS_NONZERO_COUNT = prove
 (`!p. ~(p = 0)
       ==> isum (0..p-1)
                (\s. if (&s:int == &0) (mod &p) then &0 else &1) =
           &p - &1`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `isum (0..p-1)
         (\s. &1 - (if (&s:int == &0) (mod &p) then &1 else &0))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ISUM_EQ_NUMSEG];
    ASM_SIMP_TAC[ISUM_SUB_NUMSEG; ISUM_CONST_NUMSEG; FGS_ISUM_DELTA; SUB_0;
      SUB_ADD; LE_1; INT_MUL_RID]]);;

let FGS_JACOBI_QUADRATIC = prove
 (`!p e. prime p /\ ~(p = 2)
         ==> isum (0..p-1) (\n. int_jacobi(&n pow 2 - e,&p)) =
             if &p divides e then &p - &1 else -- &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[GSYM FGS_NONZERO_COUNT] THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `int_jacobi(&n pow 2,&p)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC INT_JACOBI_CONG THEN
      UNDISCH_TAC `(&p:int) divides e` THEN
      SPEC_TAC(`&n:int`,`x:int`) THEN CONV_TAC INTEGER_RULE;
      ASM_SMT_TAC[INT_JACOBI_SQUARED; INT_COPRIME_SYM;
        INT_PRIME_COPRIME_EQ; INT_PRIME; INT_CONG_0_DIVIDES]];
    ALL_TAC] THEN
  MATCH_MP_TAC(INT_ARITH `&p + x:int = &p - &1 ==> x = -- &1`) THEN
  TRANS_TAC EQ_TRANS
   `isum (0..p-1) (\n. &1 + int_jacobi(&n pow 2 - e,&p))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ISUM_ADD_NUMSEG; ISUM_CONST_NUMSEG; SUB_0; SUB_ADD; LE_1;
      INT_MUL_RID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM FGS_SQRT_COUNT] THEN
  TRANS_TAC EQ_TRANS
   `isum (0..p-1)
     (\n. isum (0..p-1)
       (\s. if ((&s pow 2 + e) + &n * (-- &2 * &s) == &0:int) (mod &p)
            then &1 else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`p:num`; `&n:int`; `-- &1:int`;
      `\y:int. if (y pow 2 == &n pow 2 - e) (mod &p) then &1:int else &0`]
     FGS_ISUM_AFFINE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      POP_ASSUM MP_TAC THEN SPEC_TAC(`&n:int`,`x:int`) THEN
      CONV_TAC INTEGER_RULE;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SMT_TAC[ISUM_EQ_NUMSEG; INT_CONG];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_SWAP o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM FGS_NONZERO_COUNT] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `s:num` THEN STRIP_TAC THEN
  REWRITE_TAC[INT_CONG_0_DIVIDES] THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC ISUM_EQ_0_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `~((&p:int) divides e)` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    POP_ASSUM MP_TAC THEN UNDISCH_TAC `(&p:int) divides &s` THEN
    SPEC_TAC(`&s:int`,`x:int`) THEN SPEC_TAC(`&n:int`,`y:int`) THEN
    CONV_TAC INTEGER_RULE;
    REWRITE_TAC[GSYM INT_CONG_0_DIVIDES] THEN
    MATCH_MP_TAC FGS_LINEAR_COUNT THEN ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ;
      INT_DIVIDES_RNEG; FGS_DIVIDES_2]]);;

(* ------------------------------------------------------------------------- *)
(* The sum of the symbols of a binary form over the projective line: for     *)
(* the form (a,b,c) the sum of ((a m^2 - b m + c)/p) over m modulo p plus    *)
(* (a/p) is p times the character of the form (completing the square if p    *)
(* does not divide a; a linear polynomial if it does).                       *)
(* ------------------------------------------------------------------------- *)

let FGS_JACOBI_LINE = prove
 (`!p a b c.
        prime p /\ ~(p = 2)
        ==> isum (0..p-1) (\m. int_jacobi(a * &m pow 2 - b * &m + c,&p)) +
            int_jacobi(a,&p) =
            &p * form_genus_character p (a,b,c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_SIMP_TAC[FGCH_PRIME] THEN
  ASM_CASES_TAC `(&p:int) divides a` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `int_jacobi(a,&p) = &0` SUBST1_TAC THENL
     [ASM_SIMP_TAC[FGS_JACOBI_EQ_0]; ALL_TAC] THEN
    REWRITE_TAC[INT_ADD_RID] THEN
    TRANS_TAC EQ_TRANS
     `isum (0..p-1) (\m. int_jacobi(c + &m * --b,&p))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC INT_JACOBI_CONG THEN
      UNDISCH_TAC `(&p:int) divides a` THEN SPEC_TAC(`&m:int`,`x:int`) THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(&p:int) divides (b pow 2 - &4 * a * c) <=> &p divides b`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `(&p:int) divides b * b` THEN CONJ_TAC THENL
       [UNDISCH_TAC `(&p:int) divides a` THEN CONV_TAC INTEGER_RULE;
        ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ]];
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [TRANS_TAC EQ_TRANS `isum (0..p-1) (\m. int_jacobi(c,&p))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `m:num` THEN
        STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC INT_JACOBI_CONG THEN
        UNDISCH_TAC `(&p:int) divides b` THEN CONV_TAC INTEGER_RULE;
        ASM_SIMP_TAC[ISUM_CONST_NUMSEG; SUB_0; SUB_ADD; LE_1]];
      ASM_SIMP_TAC[INT_MUL_RZERO; FGS_JACOBI_SUM_AFFINE; INT_DIVIDES_RNEG]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. int_jacobi(a * &m pow 2 - b * &m + c,&p) =
        int_jacobi(a,&p) *
        int_jacobi((--b + &m * (&2 * a)) pow 2 -
                   (b pow 2 - &4 * a * c),&p)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `(--b + &m * (&2 * a)) pow 2 - (b pow 2 - &4 * a * c):int =
      &4 * (a * (a * &m pow 2 - b * &m + c))`
    SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[FGS_JACOBI_4; FGS_PRIME_ODD; INT_JACOBI_LMUL; INT_MUL_ASSOC;
      FGS_JACOBI_SQ; INT_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[ISUM_LMUL] THEN
  MP_TAC(ISPECL
   [`p:num`; `--b:int`; `&2 * a:int`;
    `\x:int. int_jacobi(x pow 2 - (b pow 2 - &4 * a * c),&p)`]
   FGS_ISUM_AFFINE) THEN
  ASM_SIMP_TAC[FGS_COPRIME_2] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_JACOBI_CONG THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[FGS_JACOBI_QUADRATIC]);;

(* ------------------------------------------------------------------------- *)
(* A function g of period p on the integers, twisted by the Legendre symbol: *)
(* the sum of (x/p) g(u x) is (u/p) times the sum of (x/p) g(x), for every   *)
(* integer u (for u prime to p replace x by u x; for p | u both sides are    *)
(* 0). The second form is the one used below.                                *)
(* ------------------------------------------------------------------------- *)

let FGS_TWIST_PRIME = prove
 (`!p (g:int->complex) u.
        prime p /\ ~(p = 2) /\ (!i j. (i == j) (mod &p) ==> g i = g j)
        ==> vsum (0..p-1)
                 (\x. Cx(real_of_int(int_jacobi(&x,&p))) * g(u * &x)) =
            Cx(real_of_int(int_jacobi(u,&p))) *
            vsum (0..p-1) (\x. Cx(real_of_int(int_jacobi(&x,&p))) * g(&x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_CASES_TAC `(&p:int) divides u` THENL
   [SUBGOAL_THEN `int_jacobi(u,&p) = &0` SUBST1_TAC THENL
     [ASM_SIMP_TAC[FGS_JACOBI_EQ_0]; ALL_TAC] THEN
    REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO] THEN
    TRANS_TAC EQ_TRANS
     `vsum (0..p-1)
           (\x. Cx(real_of_int(int_jacobi(&x,&p))) *
                (g:int->complex)(&0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `x:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(&p:int) divides u` THEN CONV_TAC INTEGER_RULE;
      SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
      ASM_SMT_TAC[VSUM_CX; int_isum; FGS_JACOBI_SUM; COMPLEX_MUL_LZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `&0:int`; `u:int`;
    `\y:int. Cx(real_of_int(int_jacobi(y,&p))) * (g:int->complex) y`]
   FGS_VSUM_AFFINE) THEN
  ASM_SIMP_TAC[FGS_COPRIME] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[INT_JACOBI_CONG];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SIMP_TAC[INT_ADD_LID; INT_JACOBI_LMUL; GSYM VSUM_COMPLEX_LMUL;
    FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `x:num` THEN STRIP_TAC THEN
  REWRITE_TAC[int_mul_th; CX_MUL] THEN
  SUBST1_TAC(SPECL [`&x:int`; `u:int`] INT_MUL_SYM) THEN
  MP_TAC(SPECL [`p:num`; `u:int`] FGS_JACOBI_SQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\i. Cx(real_of_int i)`) THEN
  REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
  CONV_TAC COMPLEX_RING);;

let FGS_TWIST_PRIME_NEG = prove
 (`!p (g:int->complex) u.
        prime p /\ ~(p = 2) /\ (!i j. (i == j) (mod &p) ==> g i = g j)
        ==> vsum (0..p-1)
                 (\x. Cx(real_of_int(int_jacobi(&x,&p))) *
                      g(--(&4 * u * &x))) =
            Cx(real_of_int(int_jacobi(u,&p))) *
            vsum (0..p-1)
                 (\x. Cx(real_of_int(int_jacobi(&x,&p))) * g(--(&x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `\y:int. (g:int->complex)(--y)`; `&4 * u:int`]
    FGS_TWIST_PRIME) THEN
  ASM_SIMP_TAC[FGS_JACOBI_4; FGS_PRIME_ODD; GSYM INT_MUL_ASSOC] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The transform at an odd prime p, for any function g of period p in the    *)
(* place of the exponential. The forms with a nonzero character are the      *)
(* (0,0,c) with (c/p) and, for a prime to p, the (a,2 a m,a m^2) with (a/p). *)
(* The bilinear form 2 b b' - 4 a c' - 4 a' c takes the values -4 a' c and   *)
(* -4 a (a' m^2 - b' m + c') there, so the sum over (a,b,c) is the twisted   *)
(* sum of g times the sum over the projective line.                          *)
(* ------------------------------------------------------------------------- *)

let FGS_CHARACTER_PRIME_0 = prove
 (`!p a b c.
        prime p /\ ~(p = 2) /\ &p divides a
        ==> form_genus_character p (a,b,c) =
            if &p divides b then int_jacobi(c,&p) else &0`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FGCH_PRIME] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS `(&p:int) divides b * b` THEN CONJ_TAC THENL
   [UNDISCH_TAC `(&p:int) divides a` THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ]]);;

let FGS_CHARACTER_PRIME_1 = prove
 (`!p a m c.
        prime p /\ ~(p = 2) /\ ~(&p divides a)
        ==> form_genus_character p (a,&0 + m * (&2 * a),c) =
            if (c == a * m pow 2) (mod &p) then int_jacobi(a,&p) else &0`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FGCH_PRIME] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(&0 + m * (&2 * a)) pow 2 - &4 * a * c:int =
    (&2 * &2 * a) * (a * m pow 2 - c)`
  SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ; FGS_DIVIDES_2] THEN
  CONV_TAC INTEGER_RULE);;

let FGS_FOURIER_INNER_0 = prove
 (`!p (g:int->complex) a a' b' c'.
        prime p /\ ~(p = 2) /\ (!i j. (i == j) (mod &p) ==> g i = g j) /\
        &p divides a
        ==> vsum (0..p-1)
             (\b. vsum (0..p-1)
               (\c. Cx(real_of_int(form_genus_character p (a,&b,&c))) *
                    g(&2 * &b * b' - &4 * a * c' - &4 * a' * &c))) =
            Cx(real_of_int(int_jacobi(a',&p))) *
            vsum (0..p-1)
                 (\x. Cx(real_of_int(int_jacobi(&x,&p))) * g(--(&x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_SIMP_TAC[FGS_CHARACTER_PRIME_0] THEN
  MP_TAC(ISPECL
   [`p:num`; `&0:int`;
    `\y:int. vsum (0..p-1)
               (\c. Cx(real_of_int(int_jacobi(&c,&p))) *
                    (g:int->complex)
                    (&2 * y * b' - &4 * a * c' - &4 * a' * &c))`]
   FGS_VSUM_DELTA) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    X_GEN_TAC `c:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(i:int == j) (mod &p)` THEN SPEC_TAC(`&c:int`,`z:int`) THEN
    CONV_TAC INTEGER_RULE;
    DISCH_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum (0..p-1)
         (\c. Cx(real_of_int(int_jacobi(&c,&p))) *
              (g:int->complex)
              (&2 * &0 * b' - &4 * a * c' - &4 * a' * &c))` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    X_GEN_TAC `b:num` THEN STRIP_TAC THEN
    REWRITE_TAC[INT_CONG_0_DIVIDES] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum (0..p-1)
         (\x. Cx(real_of_int(int_jacobi(&x,&p))) *
              (g:int->complex)(--(&4 * a' * &x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `c:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(&p:int) divides a` THEN SPEC_TAC(`&c:int`,`z:int`) THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC FGS_TWIST_PRIME_NEG THEN ASM_REWRITE_TAC[]]);;

let FGS_FOURIER_INNER_1 = prove
 (`!p (g:int->complex) a a' b' c'.
        prime p /\ ~(p = 2) /\ (!i j. (i == j) (mod &p) ==> g i = g j) /\
        ~(&p divides a)
        ==> vsum (0..p-1)
             (\b. vsum (0..p-1)
               (\c. Cx(real_of_int(form_genus_character p (a,&b,&c))) *
                    g(&2 * &b * b' - &4 * a * c' - &4 * a' * &c))) =
            vsum (0..p-1)
                 (\m. Cx(real_of_int(int_jacobi(a,&p))) *
                      g(--(&4 * (a' * &m pow 2 - b' * &m + c') * a)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL
   [`p:num`; `&0:int`; `&2 * a:int`;
    `\y:int. vsum (0..p-1)
               (\c. Cx(real_of_int(form_genus_character p (a,y,&c))) *
                    (g:int->complex)
                    (&2 * y * b' - &4 * a * c' - &4 * a' * &c))`]
   FGS_VSUM_AFFINE) THEN
  ASM_SIMP_TAC[FGS_COPRIME_2] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    X_GEN_TAC `c:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    BINOP_TAC THENL
     [AP_TERM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC FORM_GENUS_CHARACTER_CONG THEN
      ASM_REWRITE_TAC[INT_CONG_REFL];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(i:int == j) (mod &p)` THEN
      SPEC_TAC(`&c:int`,`z:int`) THEN CONV_TAC INTEGER_RULE];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FGS_CHARACTER_PRIME_1] THEN
  MP_TAC(ISPECL
   [`p:num`; `(a:int) * &m pow 2`;
    `\z:int. Cx(real_of_int(int_jacobi(a,&p))) *
             (g:int->complex)
             (&2 * (&0 + &m * (&2 * a)) * b' - &4 * a * c' - &4 * a' * z)`]
   FGS_VSUM_DELTA) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_SMT_TAC[VSUM_EQ_NUMSEG; COMPLEX_MUL_LZERO]);;

let FGS_FOURIER_PRIME = prove
 (`!p (g:int->complex) a' b' c'.
        prime p /\ ~(p = 2) /\ (!i j. (i == j) (mod &p) ==> g i = g j)
        ==> vsum (0..p-1)
             (\a. vsum (0..p-1)
               (\b. vsum (0..p-1)
                 (\c. Cx(real_of_int(form_genus_character p (&a,&b,&c))) *
                      g(&2 * &b * b' - &4 * &a * c' - &4 * a' * &c)))) =
            Cx(&p) * Cx(real_of_int(form_genus_character p (a',b',c'))) *
            vsum (0..p-1)
                 (\x. Cx(real_of_int(int_jacobi(&x,&p))) * g(--(&x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ABBREV_TAC
   `G = vsum (0..p-1)
             (\x. Cx(real_of_int(int_jacobi(&x,&p))) *
                  (g:int->complex)(--(&x)))` THEN
  TRANS_TAC EQ_TRANS
   `vsum (0..p-1)
     (\a. (if (&a:int == &0) (mod &p)
           then Cx(real_of_int(int_jacobi(a',&p))) * G else Cx(&0)) +
          vsum (0..p-1)
           (\m. Cx(real_of_int(int_jacobi(&a,&p))) *
                (g:int->complex)
                (--(&4 * (a' * &m pow 2 - b' * &m + c') * &a))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    REWRITE_TAC[INT_CONG_0_DIVIDES] THEN COND_CASES_TAC THENL
     [MP_TAC(ISPECL
       [`p:num`; `g:int->complex`; `&a:int`; `a':int`; `b':int`; `c':int`]
       FGS_FOURIER_INNER_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `int_jacobi(&a,&p) = &0` SUBST1_TAC THENL
       [ASM_SIMP_TAC[FGS_JACOBI_EQ_0]; ALL_TAC] THEN
      REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
      REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ADD_RID];
      MP_TAC(ISPECL
       [`p:num`; `g:int->complex`; `&a:int`; `a':int`; `b':int`; `c':int`]
       FGS_FOURIER_INNER_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_ADD_LID]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_ADD_NUMSEG; FGS_VSUM_DELTA] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o rand o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!u. vsum (0..p-1)
             (\x. Cx(real_of_int(int_jacobi(&x,&p))) *
                  (g:int->complex)(--(&4 * u * &x))) =
        Cx(real_of_int(int_jacobi(u,&p))) * G`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SMT_TAC[FGS_TWIST_PRIME_NEG];
    ALL_TAC] THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
  ASM_SMT_TAC[VSUM_CX; int_isum; FGS_JACOBI_LINE; CX_ADD; CX_MUL;
    COMPLEX_MUL_ASSOC; COMPLEX_ADD_RDISTRIB]);;

(* ------------------------------------------------------------------------- *)
(* The Chinese remainder theorem for sums: for coprime m and n the numbers   *)
(* n u + m w (u modulo m, w modulo n) are a complete system of residues      *)
(* modulo m n, so a sum of a function of period m n over 0, ..., m n - 1 is  *)
(* a double sum; the same for a function of three variables.                 *)
(* ------------------------------------------------------------------------- *)

let FGS_VSUM_CRT = prove
 (`!m n (f:int->complex).
        ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        (!i j. (i == j) (mod &(m * n)) ==> f i = f j)
        ==> vsum (0..m*n-1) (\x. f(&x)) =
            vsum (0..m-1)
                 (\u. vsum (0..n-1) (\w. f(&n * &u + &m * &w)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `h = \z:num#num.
          num_of_int((&n * &(FST z) + &m * &(SND z)) rem &(m * n))` THEN
  SUBGOAL_THEN
   `(!y z. y IN (0..m-1) CROSS (0..n-1) /\ z IN (0..m-1) CROSS (0..n-1) /\
           (h:num#num->num) y = h z
           ==> y = z) /\
    IMAGE (h:num#num->num) ((0..m-1) CROSS (0..n-1)) = 0..m*n-1`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "h" THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`u:num`; `w:num`; `u':num`; `w':num`] THEN
      STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o AP_TERM `int_of_num`) THEN
      ASM_SIMP_TAC[FGS_RESIDUE; INT_REM_EQ; MULT_EQ_0;
        GSYM INT_OF_NUM_MUL] THEN DISCH_TAC THEN
      CONJ_TAC THEN MATCH_MP_TAC FGS_RESIDUE_UNIQUE THENL
       [EXISTS_TAC `m:num`; EXISTS_TAC `n:num`] THEN
      ASM_SIMP_TAC[] THEN POP_ASSUM MP_TAC THEN
      UNDISCH_TAC `coprime(m:num,n)` THEN REWRITE_TAC[num_coprime] THEN
      CONV_TAC INTEGER_RULE;
      DISCH_TAC THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN EXPAND_TAC "h" THEN
        ASM_SIMP_TAC[FGS_RESIDUE; MULT_EQ_0];
        MP_TAC(ISPECL [`h:num#num->num`; `(0..m-1) CROSS (0..n-1)`]
          CARD_IMAGE_INJ) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG]];
          DISCH_THEN SUBST1_TAC] THEN
        ASM_SIMP_TAC[CARD_CROSS; FINITE_NUMSEG; CARD_NUMSEG; SUB_ADD; LE_1;
          SUB_0; MULT_EQ_0]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG]; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[VSUM_CROSS; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN ASM_SMT_TAC[VSUM_EQ_NUMSEG; o_THM; FST; SND;
    FGS_RESIDUE; MULT_EQ_0]);;

let FGS_VSUM_CRT_3 = prove
 (`!m n (f:int->int->int->complex).
        ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        (!a b c a1 b1 c1.
            (a == a1) (mod &(m * n)) /\ (b == b1) (mod &(m * n)) /\
            (c == c1) (mod &(m * n))
            ==> f a b c = f a1 b1 c1)
        ==> vsum (0..m*n-1)
             (\a. vsum (0..m*n-1)
               (\b. vsum (0..m*n-1) (\c. f (&a) (&b) (&c)))) =
            vsum (0..m-1)
             (\u1. vsum (0..n-1)
               (\w1. vsum (0..m-1)
                 (\u2. vsum (0..n-1)
                   (\w2. vsum (0..m-1)
                     (\u3. vsum (0..n-1)
                       (\w3. f (&n * &u1 + &m * &w1)
                               (&n * &u2 + &m * &w2)
                               (&n * &u3 + &m * &w3)))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`;
    `\a:int. vsum (0..m*n-1)
               (\b. vsum (0..m*n-1)
                 (\c. (f:int->int->int->complex) a (&b) (&c)))`]
   FGS_VSUM_CRT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
           REWRITE_TAC[]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[INT_CONG_REFL];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `u1:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `w1:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`;
    `\b:int. vsum (0..m*n-1)
               (\c. (f:int->int->int->complex)
                    (&n * &u1 + &m * &w1) b (&c))`]
   FGS_VSUM_CRT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[INT_CONG_REFL];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `u2:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `w2:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC FGS_VSUM_CRT THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[INT_CONG_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The exponential exp(2 pi i a / n) depends on the integer a modulo n only, *)
(* and exp(2 pi i (n x + m y) / (m n)) is the product of exp(2 pi i x / m)   *)
(* and exp(2 pi i y / n).                                                    *)
(* ------------------------------------------------------------------------- *)

let FGS_CEXP_CONG = prove
 (`!n a b. (a == b) (mod &n)
           ==> cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int a / &n)) =
               cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int b / &n))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_SIMP_TAC[INT_CONG_MOD_0]; ALL_TAC] THEN
  REWRITE_TAC[int_congruent] THEN DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
  REWRITE_TAC[CEXP_EQ] THEN EXISTS_TAC `real_of_int k` THEN
  REWRITE_TAC[INTEGER_REAL_OF_INT] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `real_of_int`) THEN
  REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP
   (REAL_ARITH `a - b:real = c ==> a = b + c`)) THEN
  REWRITE_TAC[CX_ADD; CX_MUL; CX_DIV] THEN
  SUBGOAL_THEN `~(Cx(&n) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

let FGS_CEXP_CRT = prove
 (`!m n x y.
        ~(m = 0) /\ ~(n = 0)
        ==> cexp(Cx(&2) * Cx pi * ii *
                 Cx(real_of_int(&n * x + &m * y) / &(m * n))) =
            cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int x / &m)) *
            cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int y / &n))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM CEXP_ADD; GSYM COMPLEX_ADD_LDISTRIB; GSYM CX_ADD] THEN
  REPEAT AP_TERM_TAC THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th;
              GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `~(&m = &0) /\ ~(&n = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Multiplicativity. For odd m and n with m n squarefree the character of    *)
(* m n at the form n u + m w is (n/m) (m/n) times the product of the         *)
(* character of m at u and of n at w; the Jacobi symbol behaves in the same  *)
(* way. So the transform modulo m n is (n/m) (m/n) times the product of the  *)
(* transforms modulo m and modulo n, and so is the Gauss sum.                *)
(* ------------------------------------------------------------------------- *)

let FGS_CHARACTER_CRT = prove
 (`!m n u1 u2 u3 w1 w2 w3.
        ODD m /\ ODD n /\ squarefree(m * n)
        ==> form_genus_character (m * n)
              (&n * u1 + &m * w1,&n * u2 + &m * w2,&n * u3 + &m * w3) =
            (int_jacobi(&n,&m) * int_jacobi(&m,&n)) *
            form_genus_character m (u1,u2,u3) *
            form_genus_character n (w1,w2,w3)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SQUAREFREE_MUL]) THEN
  ASM_SIMP_TAC[FORM_GENUS_CHARACTER_MUL] THEN
  SUBGOAL_THEN
   `form_genus_character m
      (&n * u1 + &m * w1,&n * u2 + &m * w2,&n * u3 + &m * w3) =
    int_jacobi(&n,&m) * form_genus_character m (u1,u2,u3) /\
    form_genus_character n
      (&n * u1 + &m * w1,&n * u2 + &m * w2,&n * u3 + &m * w3) =
    int_jacobi(&m,&n) * form_genus_character n (w1,w2,w3)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `form_genus_character m (&n * u1,&n * u2,&n * u3)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FORM_GENUS_CHARACTER_CONG THEN CONV_TAC INTEGER_RULE;
        MATCH_MP_TAC FORM_GENUS_CHARACTER_SCALE THEN ASM_REWRITE_TAC[]];
      TRANS_TAC EQ_TRANS
       `form_genus_character n (&m * w1,&m * w2,&m * w3)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FORM_GENUS_CHARACTER_CONG THEN CONV_TAC INTEGER_RULE;
        MATCH_MP_TAC FORM_GENUS_CHARACTER_SCALE THEN ASM_REWRITE_TAC[]]];
    INT_ARITH_TAC]);;

let FGS_JACOBI_CRT = prove
 (`!m n u w.
        int_jacobi(&n * u + &m * w,&(m * n)) =
        (int_jacobi(&n,&m) * int_jacobi(&m,&n)) *
        int_jacobi(u,&m) * int_jacobi(w,&n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_JACOBI_RMUL] THEN
  SUBGOAL_THEN
   `int_jacobi(&n * u + &m * w,&m) = int_jacobi(&n * u,&m) /\
    int_jacobi(&n * u + &m * w,&n) = int_jacobi(&m * w,&n)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_JACOBI_CONG THEN CONV_TAC INTEGER_RULE;
    REWRITE_TAC[INT_JACOBI_LMUL] THEN INT_ARITH_TAC]);;

let FGS_SUMMAND_CONG = prove
 (`!d t a' b' c' a b c a1 b1 c1.
        (a == a1) (mod &d) /\ (b == b1) (mod &d) /\ (c == c1) (mod &d)
        ==> Cx(real_of_int(form_genus_character d (a,b,c))) *
            cexp(Cx(&2) * Cx pi * ii *
                 Cx(real_of_int
                     (t * (&2 * b * b' - &4 * a * c' - &4 * a' * c)) / &d)) =
            Cx(real_of_int(form_genus_character d (a1,b1,c1))) *
            cexp(Cx(&2) * Cx pi * ii *
                 Cx(real_of_int
                     (t * (&2 * b1 * b' - &4 * a1 * c' - &4 * a' * c1)) /
                    &d))`,
  REPEAT STRIP_TAC THEN BINOP_TAC THENL
   [AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC FORM_GENUS_CHARACTER_CONG THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FGS_CEXP_CONG THEN REPEAT(POP_ASSUM MP_TAC) THEN
    CONV_TAC INTEGER_RULE]);;

let FGS_FOURIER_MUL = prove
 (`!m n t a' b' c'.
        ODD m /\ ODD n /\ squarefree(m * n)
        ==> vsum (0..m*n-1)
             (\a. vsum (0..m*n-1)
               (\b. vsum (0..m*n-1)
                 (\c. Cx(real_of_int
                          (form_genus_character (m * n) (&a,&b,&c))) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int
                               (t * (&2 * &b * b' - &4 * &a * c' -
                                     &4 * a' * &c)) / &(m * n)))))) =
            Cx(real_of_int(int_jacobi(&n,&m) * int_jacobi(&m,&n))) *
            vsum (0..m-1)
             (\a. vsum (0..m-1)
               (\b. vsum (0..m-1)
                 (\c. Cx(real_of_int(form_genus_character m (&a,&b,&c))) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int
                               (t * (&2 * &b * b' - &4 * &a * c' -
                                     &4 * a' * &c)) / &m))))) *
            vsum (0..n-1)
             (\a. vsum (0..n-1)
               (\b. vsum (0..n-1)
                 (\c. Cx(real_of_int(form_genus_character n (&a,&b,&c))) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int
                               (t * (&2 * &b * b' - &4 * &a * c' -
                                     &4 * a' * &c)) / &n)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SQUAREFREE_MUL]) THEN
  SUBGOAL_THEN `~(m = 0) /\ ~(n = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ODD]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`;
    `\(a:int) (b:int) (c:int).
        Cx(real_of_int(form_genus_character (m * n) (a,b,c))) *
        cexp(Cx(&2) * Cx pi * ii *
             Cx(real_of_int
                 (t * (&2 * b * b' - &4 * a * c' - &4 * a' * c)) /
                &(m * n)))`]
   FGS_VSUM_CRT_3) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[FGS_SUMMAND_CONG];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[FGS_CHARACTER_CRT; INT_ARITH `t * (&2 * (&n * u2 + &m * w2) * b'
    - &4 * (&n * u1 + &m * w1) * c' - &4 * a' * (&n * u3 + &m * w3)):int = &n *
    (t * (&2 * u2 * b' - &4 * u1 * c' - &4 * a' * u3)) + &m * (t * (&2 * w2 *
    b' - &4 * w1 * c' - &4 * a' * w3))`; FGS_CEXP_CRT] THEN
  REWRITE_TAC[int_mul_th; CX_MUL] THEN
  REWRITE_TAC[COMPLEX_RING
   `((j1 * j2) * x * y) * e1 * e2:complex =
    (j1 * j2) * (x * e1) * (y * e2)`] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; VSUM_COMPLEX_RMUL; FINITE_NUMSEG]);;

let FGS_GAUSS_MUL = prove
 (`!m n t.
        ~(m = 0) /\ ~(n = 0) /\ coprime(m,n)
        ==> vsum (0..m*n-1)
                 (\x. Cx(real_of_int(int_jacobi(&x,&(m * n)))) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(t * -- &x) / &(m * n)))) =
            Cx(real_of_int(int_jacobi(&n,&m) * int_jacobi(&m,&n))) *
            vsum (0..m-1)
                 (\x. Cx(real_of_int(int_jacobi(&x,&m))) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(t * -- &x) / &m))) *
            vsum (0..n-1)
                 (\x. Cx(real_of_int(int_jacobi(&x,&n))) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(t * -- &x) / &n)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`;
    `\x:int. Cx(real_of_int(int_jacobi(x,&(m * n)))) *
             cexp(Cx(&2) * Cx pi * ii *
                  Cx(real_of_int(t * --x) / &(m * n)))`]
   FGS_VSUM_CRT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN BINOP_TAC THENL
     [ASM_SMT_TAC[INT_JACOBI_CONG];
      MATCH_MP_TAC FGS_CEXP_CONG THEN POP_ASSUM MP_TAC THEN
      CONV_TAC INTEGER_RULE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[FGS_JACOBI_CRT; INT_ARITH `t * --(&n * u + &m * w):int = &n * (t
    * --u) + &m * (t * --w)`; FGS_CEXP_CRT] THEN
  REWRITE_TAC[int_mul_th; CX_MUL] THEN
  REWRITE_TAC[COMPLEX_RING
   `((j1 * j2) * x * y) * e1 * e2:complex =
    (j1 * j2) * (x * e1) * (y * e2)`] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; VSUM_COMPLEX_RMUL; FINITE_NUMSEG]);;

(* ------------------------------------------------------------------------- *)
(* Sums over the integers of an interval that lie in a residue class, as     *)
(* sums over 0, ..., d - 1; sums over triples as iterated sums.              *)
(* ------------------------------------------------------------------------- *)

let FGS_VSUM_PROGRESSION = prove
 (`!M d q (f:int->complex).
        ~(M = 0) /\ ~(d = 0)
        ==> FINITE {b:int | &0 <= b /\ b < &(M * d) /\ (b == q) (mod &M)} /\
            vsum {b:int | &0 <= b /\ b < &(M * d) /\ (b == q) (mod &M)} f =
            vsum (0..d-1) (\j. f(q rem &M + &j * &M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{b:int | &0 <= b /\ b < &(M * d) /\ (b == q) (mod &M)} =
    IMAGE (\j. q rem &M + &j * &M) (0..d-1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `b:int` THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `num_of_int(b div &M)` THEN
      ASM_SMT_TAC[INT_LE_DIV_EQ; INT_DIV_LT_EQ; INT_REM_EQ];
      DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 SUBST1_TAC
        ASSUME_TAC)) THEN
      REWRITE_TAC[GSYM INT_REM_EQ; INT_REM_MUL_ADD; INT_REM_REM] THEN
      SUBGOAL_THEN `&M * (&j + &1):int <= &M * &d` MP_TAC THENL
       [ASM_SMT_TAC[INT_LE_LMUL];
        ALL_TAC] THEN
      ASM_SMT_TAC[INT_OF_NUM_MUL]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; VSUM_IMAGE; o_DEF;
    INT_EQ_ADD_LCANCEL; INT_EQ_MUL_RCANCEL; INT_OF_NUM_EQ]);;

let FGS_VSUM_SEGMENT = prove
 (`!d (f:int->complex).
        ~(d = 0)
        ==> FINITE {c:int | &0 <= c /\ c < &d} /\
            vsum {c:int | &0 <= c /\ c < &d} f = vsum (0..d-1) (\j. f(&j))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`1`; `d:num`; `&0:int`; `f:int->complex`]
    FGS_VSUM_PROGRESSION) THEN
  ASM_REWRITE_TAC[ARITH_EQ; MULT_CLAUSES; INT_CONG_MOD_1; INT_REM_1;
                  INT_MUL_RID; INT_ADD_LID]);;

let FGS_VSUM_BOX = prove
 (`!P Q R (f:A#B#C->real^N).
        FINITE {a | P a} /\ FINITE {b | Q b} /\ FINITE {c | R c}
        ==> vsum {(a,b,c) | P a /\ Q b /\ R c} f =
            vsum {a | P a}
                 (\a. vsum {b | Q b} (\b. vsum {c | R c} (\c. f(a,b,c))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{(a:A,b:B,c:C) | P a /\ Q b /\ R c} =
    {a | P a} CROSS {b | Q b} CROSS {c | R c}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_TRIPLE_THM;
                IN_ELIM_THM];
    ASM_SIMP_TAC[VSUM_CROSS; FINITE_CROSS]]);;

(* ------------------------------------------------------------------------- *)
(* The transform modulo an odd squarefree d: induction on d, splitting off   *)
(* a prime factor. It holds for every integer t.                             *)
(* ------------------------------------------------------------------------- *)

let FGS_FOURIER_NESTED = prove
 (`!d t a' b' c'.
        ODD d /\ squarefree d
        ==> vsum (0..d-1)
             (\a. vsum (0..d-1)
               (\b. vsum (0..d-1)
                 (\c. Cx(real_of_int(form_genus_character d (&a,&b,&c))) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int
                               (t * (&2 * &b * b' - &4 * &a * c' -
                                     &4 * a' * &c)) / &d))))) =
            Cx(&d) * Cx(real_of_int(form_genus_character d (a',b',c'))) *
            vsum (0..d-1)
                 (\x. Cx(real_of_int(int_jacobi(&x,&d))) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(t * -- &x) / &d)))`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `d = 1` THENL
   [ASM_SMT_TAC[VSUM_SING_NUMSEG; FGCH_ONE; INT_JACOBI_1; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ODD_MULT]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SQUAREFREE_MUL]) THEN
  SUBGOAL_THEN `~(p = 2) /\ ~(e = 0) /\ e < p * e` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_GE_2];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPECL [`p:num`; `e:num`; `t:int`; `a':int`; `b':int`; `c':int`]
    FGS_FOURIER_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`p:num`; `e:num`; `t:int`] FGS_GAUSS_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[FORM_GENUS_CHARACTER_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`t:int`; `a':int`; `b':int`; `c':int`]) THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`p:num`;
    `\y:int. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(t * y) / &p))`;
    `a':int`; `b':int`; `c':int`]
   FGS_FOURIER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FGS_CEXP_CONG THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; int_mul_th] THEN
  CONV_TAC COMPLEX_RING);;
