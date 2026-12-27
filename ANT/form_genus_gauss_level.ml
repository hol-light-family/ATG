(* ========================================================================= *)
(* The Gauss sum of the generalized genus character at a level N: the        *)
(* finite Fourier transform of chi_d = form_genus_character d on the classes *)
(* of the lattice of the forms (a,b,c) with N | a modulo d times its         *)
(* sublattice {N | a, 2 N | b}, restricted to the forms with b = r h         *)
(* (mod 2 N). Here d is odd and squarefree, N >= 1 is prime to d, and        *)
(* r^2 = s d (mod 4 N) with s = 1 if d = 1 (mod 4) and s = -1 otherwise;     *)
(* B((a,b,c),(a',b',c')) = 2 b b' - 4 a c' - 4 a' c is the polar form of the *)
(* discriminant and (x / d) the Jacobi symbol.                               *)
(*                                                                           *)
(*   FORM_GENUS_GAUSS_SUM   for a form (a',b',c') with N | a' and b' = r h'  *)
(*                          (mod 2 N), the sum over the forms (a,b,c) with   *)
(*                          0 <= a < N d, N | a, 0 <= b < 2 N d, b = r h     *)
(*                          (mod 2 N), 0 <= c < d of                         *)
(*                            chi_d(a,b,c) exp(2 pi i B / (4 N d))           *)
(*                          is                                               *)
(*                            (N / d) d G exp(2 pi i s h h' / (2 N))         *)
(*                            chi_d(a',b',c'),                               *)
(*                          G the sum over 0 <= x < d of                     *)
(*                            (x / d) exp(-2 pi i x / d)                     *)
(*   FGS_GAUSS_SUM_GEN      the same for any integers r and s with           *)
(*                          r^2 = s d (mod 4 N)                              *)
(*   FGS_GAUSS_TWIST        for u t = 1 (mod d), the sum of                  *)
(*                          (x / d) exp(-2 pi i t x / d) over x modulo d is  *)
(*                          (u / d) times the sum for t = 1                  *)
(*                                                                           *)
(* Proof. Choose integers u, t with d u + 4 N t = 1. Then B / (4 N d) =      *)
(* u B / (4 N) + t B / d, and for the forms in question B = 2 b b' =         *)
(* 2 r^2 h h' (mod 4 N), so that u B = 2 s h h' (mod 4 N): the first factor  *)
(* of the exponential is exp(2 pi i s h h' / (2 N)). The second factor       *)
(* depends on (a,b,c) modulo d only, the forms (N i,r h + 2 N j,k) with      *)
(* 0 <= i, j, k < d are a complete system of forms modulo d, and the         *)
(* transform modulo d (FGS_FOURIER_NESTED of ANT/form_genus_gauss.ml) gives  *)
(* d chi_d(a',b',c') times the sum of (x / d) exp(-2 pi i t x / d). The      *)
(* substitution x -> 4 N x turns that sum into (N / d) G, since 4 N t = 1    *)
(* (mod d) and (4 / d) = 1.                                                  *)
(*                                                                           *)
(* Source: J. H. Bruinier and K. Ono, "Heegner divisors, L-functions and     *)
(* harmonic weak Maass forms", Proposition 4.2 (the complex conjugate        *)
(* identity, for a fundamental discriminant s d and with the Gauss sum       *)
(* evaluated).                                                               *)
(*                                                                           *)
(* Uses: ANT/form_genus_gauss.ml.                                            *)
(* ========================================================================= *)

needs "ANT/form_genus_gauss.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The multiples of N in an interval; N and 2 N are prime to an odd d that   *)
(* is prime to N, and d is prime to 4 N.                                     *)
(* ------------------------------------------------------------------------- *)

let FGS_VSUM_MULTIPLES = prove
 (`!N d (f:int->complex).
        ~(N = 0) /\ ~(d = 0)
        ==> FINITE {a:int | &0 <= a /\ a < &(N * d) /\ &N divides a} /\
            vsum {a:int | &0 <= a /\ a < &(N * d) /\ &N divides a} f =
            vsum (0..d-1) (\j. f(&j * &N))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`N:num`; `d:num`; `&0:int`; `f:int->complex`]
    FGS_VSUM_PROGRESSION) THEN
  ASM_REWRITE_TAC[INT_CONG_0_DIVIDES; INT_REM_ZERO; INT_ADD_LID]);;

let FGS_COPRIME_LEVEL = prove
 (`!N d. ODD d /\ coprime(N,d)
         ==> coprime(&N:int,&d) /\ coprime(&(2 * N):int,&d) /\
             coprime(&d:int,&(4 * N))`,
  ASM_SMT_TAC[num_coprime; COPRIME_RMUL; COPRIME_2; COPRIME_SYM]);;

(* ------------------------------------------------------------------------- *)
(* A sum over three complete systems of residues modulo d: the multiples     *)
(* i m of a number m prime to d, an arithmetic progression q + j n with n    *)
(* prime to d, and 0, ..., d - 1 can be replaced by 0, ..., d - 1 each.      *)
(* ------------------------------------------------------------------------- *)

let FGS_LEVEL_REINDEX = prove
 (`!d m n q (f:int->int->int->complex).
        ~(d = 0) /\ coprime(m,&d) /\ coprime(n,&d) /\
        (!a b c a1 b1 c1.
            (a == a1) (mod &d) /\ (b == b1) (mod &d) /\ (c == c1) (mod &d)
            ==> f a b c = f a1 b1 c1)
        ==> vsum (0..d-1)
             (\i. vsum (0..d-1)
               (\j. vsum (0..d-1) (\k. f (&i * m) (q + &j * n) (&k)))) =
            vsum (0..d-1)
             (\i. vsum (0..d-1)
               (\j. vsum (0..d-1) (\k. f (&i) (&j) (&k))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`d:num`; `m:int`;
    `\a:int. vsum (0..d-1)
              (\j. vsum (0..d-1)
                (\k. (f:int->int->int->complex) a (q + &j * n) (&k)))`]
   FGS_VSUM_SCALE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
           REWRITE_TAC[]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[INT_CONG_REFL];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`d:num`; `q:int`; `n:int`;
    `\b:int. vsum (0..d-1)
              (\k. (f:int->int->int->complex) (&i) b (&k))`]
   FGS_VSUM_AFFINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[VSUM_EQ_NUMSEG; INT_CONG_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The quadratic Gauss sum with the exponential exp(-2 pi i t x / d): for    *)
(* u t = 1 (mod d) it is (u / d) times the sum for t = 1 (replace x by       *)
(* u x).                                                                     *)
(* ------------------------------------------------------------------------- *)

let FGS_GAUSS_TWIST = prove
 (`!d t u.
        ~(d = 0) /\ (u * t == &1) (mod &d)
        ==> vsum (0..d-1)
                 (\x. Cx(real_of_int(int_jacobi(&x,&d))) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(t * -- &x) / &d))) =
            Cx(real_of_int(int_jacobi(u,&d))) *
            vsum (0..d-1)
                 (\x. Cx(real_of_int(int_jacobi(&x,&d))) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(-- &x) / &d)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`d:num`; `u:int`;
    `\y:int. Cx(real_of_int(int_jacobi(y,&d))) *
             cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(t * --y) / &d))`]
   FGS_VSUM_SCALE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(u * t:int == &1) (mod &d)` THEN CONV_TAC INTEGER_RULE;
      REPEAT STRIP_TAC THEN BINOP_TAC THENL
       [ASM_SMT_TAC[INT_JACOBI_CONG];
        MATCH_MP_TAC FGS_CEXP_CONG THEN POP_ASSUM MP_TAC THEN
        CONV_TAC INTEGER_RULE]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `x:num` THEN STRIP_TAC THEN
  REWRITE_TAC[INT_JACOBI_LMUL] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [int_mul_th] THEN
  REWRITE_TAC[CX_MUL] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `e:complex = e' ==> (x * u) * e = u * x * e'`) THEN
  MATCH_MP_TAC FGS_CEXP_CONG THEN
  UNDISCH_TAC `(u * t:int == &1) (mod &d)` THEN
  SPEC_TAC(`&x:int`,`y:int`) THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The exponential at the level N. With d u + 4 N t = 1 the number           *)
(* B / (4 N d), B = 2 b b' - 4 a c' - 4 a' c, is u B / (4 N) + t B / d, and  *)
(* u B = 2 s h h' (mod 4 N) for forms with N | a, N | a', b = r h and        *)
(* b' = r h' (mod 2 N), r^2 = s d (mod 4 N).                                 *)
(* ------------------------------------------------------------------------- *)

let FGS_LEVEL_CEXP = prove
 (`!N d r s h h' u t a b c a' b' c'.
        ~(N = 0) /\ ~(d = 0) /\ &d * u + &(4 * N) * t = &1 /\
        (r pow 2 == s * &d) (mod &(4 * N)) /\
        &N divides a /\ (b == r * h) (mod &(2 * N)) /\
        &N divides a' /\ (b' == r * h') (mod &(2 * N))
        ==> cexp(Cx(&2) * Cx pi * ii *
                 Cx(real_of_int(&2 * b * b' - &4 * a * c' - &4 * a' * c) /
                    &(4 * N * d))) =
            cexp(Cx(&2) * Cx pi * ii *
                 Cx(real_of_int(s * h * h') / &(2 * N))) *
            cexp(Cx(&2) * Cx pi * ii *
                 Cx(real_of_int
                     (t * (&2 * b * b' - &4 * a * c' - &4 * a' * c)) / &d))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `B:int = &2 * b * b' - &4 * a * c' - &4 * a' * c` THEN
  SUBGOAL_THEN `(u * B:int == &2 * (s * h * h')) (mod &(4 * N))`
  ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN
    MAP_EVERY UNDISCH_TAC
     [`&d * u + &(4 * N) * t:int = &1`;
      `((r:int) pow 2 == s * &d) (mod &(4 * N))`;
      `(&N:int) divides a`; `(b:int == r * h) (mod &(2 * N))`;
      `(&N:int) divides a'`; `(b':int == r * h') (mod &(2 * N))`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(u * B) / &(4 * N))) *
    cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(t * B) / &d))` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`4 * N`; `d:num`; `u * B:int`; `t * B:int`]
      FGS_CEXP_CRT) THEN
    ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM MULT_ASSOC] THEN
    REPEAT AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN
    UNDISCH_TAC `&d * u + &(4 * N) * t:int = &1` THEN CONV_TAC INT_RING;
    AP_THM_TAC THEN AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `cexp(Cx(&2) * Cx pi * ii *
           Cx(real_of_int(&2 * (s * h * h')) / &(4 * N)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FGS_CEXP_CONG THEN ASM_REWRITE_TAC[];
      REPEAT AP_TERM_TAC THEN
      REWRITE_TAC[int_mul_th; int_of_num_th; GSYM REAL_OF_NUM_MUL] THEN
      SUBGOAL_THEN `~(&N = &0)` MP_TAC THENL
       [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; CONV_TAC REAL_FIELD]]]);;

(* ------------------------------------------------------------------------- *)
(* The Gauss sum at the level N.                                             *)
(* ------------------------------------------------------------------------- *)

let FGS_GAUSS_SUM_GEN = prove
 (`!N d r s h h' a' b' c'.
        ~(N = 0) /\ ODD d /\ squarefree d /\ coprime(N,d) /\
        (r pow 2 == s * &d) (mod &(4 * N)) /\
        (&N:int) divides a' /\ (b' == r * h') (mod &(2 * N))
        ==> vsum {(a:int,b:int,c:int) |
                    &0 <= a /\ a < &(N * d) /\ (&N:int) divides a /\
                    &0 <= b /\ b < &(2 * N * d) /\
                    (b == r * h) (mod &(2 * N)) /\
                    &0 <= c /\ c < &d}
                 (\(a,b,c).
                      Cx(real_of_int(form_genus_character d (a,b,c))) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int
                               (&2 * b * b' - &4 * a * c' - &4 * a' * c) /
                              &(4 * N * d)))) =
            Cx(real_of_int(int_jacobi(&N,&d))) * Cx(&d) *
            vsum (0..d - 1)
                 (\x. Cx(real_of_int(jacobi(x,d))) *
                      cexp(--(Cx(&2) * Cx pi * ii * Cx(&x) / Cx(&d)))) *
            cexp(Cx(&2) * Cx pi * ii *
                 Cx(real_of_int(s * h * h') / &(2 * N))) *
            Cx(real_of_int(form_genus_character d (a',b',c')))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ODD]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL FGS_COPRIME_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [int_coprime]) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_TAC `t:int`)) THEN
  MP_TAC(ISPECL
   [`\a:int. &0 <= a /\ a < &(N * d) /\ &N divides a`;
    `\b:int. &0 <= b /\ b < &((2 * N) * d) /\ (b == r * h) (mod &(2 * N))`;
    `\c:int. &0 <= c /\ c < &d`;
    `\(a:int,b:int,c:int).
        Cx(real_of_int(form_genus_character d (a,b,c))) *
        cexp(Cx(&2) * Cx pi * ii *
             Cx(real_of_int(&2 * b * b' - &4 * a * c' - &4 * a' * c) /
                &(4 * N * d)))`]
   FGS_VSUM_BOX) THEN
  ASM_SIMP_TAC[FGS_VSUM_SEGMENT; FGS_VSUM_MULTIPLES; FGS_VSUM_PROGRESSION;
    MULT_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC; GSYM MULT_ASSOC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `q:int = (r * h) rem &(2 * N)` THEN
  SUBGOAL_THEN `(q:int == r * h) (mod &(2 * N))` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(s * h * h') / &(2 * N))) *
    vsum (0..d-1)
     (\i. vsum (0..d-1)
       (\j. vsum (0..d-1)
         (\k. Cx(real_of_int
                  (form_genus_character d
                     (&i * &N,q + &j * &(2 * N),&k))) *
              cexp(Cx(&2) * Cx pi * ii *
                   Cx(real_of_int
                       (t * (&2 * (q + &j * &(2 * N)) * b' -
                             &4 * (&i * &N) * c' - &4 * a' * &k)) /
                      &d)))))` THEN
  CONJ_TAC THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL
     [`N:num`; `d:num`; `r:int`; `s:int`; `h:int`; `h':int`; `u:int`;
      `t:int`; `&i * &N:int`; `q + &j * &(2 * N):int`; `&k:int`;
      `a':int`; `b':int`; `c':int`]
     FGS_LEVEL_CEXP) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [CONV_TAC INTEGER_RULE;
        UNDISCH_TAC `(q:int == r * h) (mod &(2 * N))` THEN
        CONV_TAC INTEGER_RULE];
      DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`d:num`; `&N:int`; `&(2 * N):int`; `q:int`;
    `\(a:int) (b:int) (c:int).
        Cx(real_of_int(form_genus_character d (a,b,c))) *
        cexp(Cx(&2) * Cx pi * ii *
             Cx(real_of_int
                 (t * (&2 * b * b' - &4 * a * c' - &4 * a' * c)) / &d))`]
   FGS_LEVEL_REINDEX) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[FGS_SUMMAND_CONG];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[FGS_FOURIER_NESTED] THEN
  MP_TAC(SPECL [`d:num`; `t:int`; `&(4 * N):int`] FGS_GAUSS_TWIST) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `&d * u + &(4 * N) * t:int = &1` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_MUL; FGS_JACOBI_4] THEN
  ASM_REWRITE_TAC[INT_JACOBI_NUMS; int_neg_th; int_of_num_th; real_div;
                  REAL_MUL_LNEG; CX_NEG; CX_MUL; CX_INV; complex_div;
                  COMPLEX_MUL_RNEG] THEN
  CONV_TAC COMPLEX_RING);;

let FORM_GENUS_GAUSS_SUM = prove
 (`!N d r h h' a' b' c'.
        ~(N = 0) /\ ODD d /\ squarefree d /\ coprime(N,d) /\
        (r pow 2 == (if (d == 1) (mod 4) then &d else -- &d))
        (mod &(4 * N)) /\
        (&N:int) divides a' /\ (b' == r * h') (mod &(2 * N))
        ==> vsum {(a:int,b:int,c:int) |
                    &0 <= a /\ a < &(N * d) /\ (&N:int) divides a /\
                    &0 <= b /\ b < &(2 * N * d) /\
                    (b == r * h) (mod &(2 * N)) /\
                    &0 <= c /\ c < &d}
                 (\(a,b,c).
                      Cx(real_of_int(form_genus_character d (a,b,c))) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int
                               (&2 * b * b' - &4 * a * c' - &4 * a' * c) /
                              &(4 * N * d)))) =
            Cx(real_of_int(int_jacobi(&N,&d))) * Cx(&d) *
            vsum (0..d - 1)
                 (\x. Cx(real_of_int(jacobi(x,d))) *
                      cexp(--(Cx(&2) * Cx pi * ii * Cx(&x) / Cx(&d)))) *
            cexp(Cx(&2) * Cx pi * ii *
                 Cx(real_of_int(if (d == 1) (mod 4) then h * h'
                                else --(h * h')) / &(2 * N))) *
            Cx(real_of_int(form_genus_character d (a',b',c')))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(if (d == 1) (mod 4) then &1 else -- &1) * &d:int =
    (if (d == 1) (mod 4) then &d else -- &d) /\
    (if (d == 1) (mod 4) then &1 else -- &1) * h * h':int =
    (if (d == 1) (mod 4) then h * h' else --(h * h'))`
  STRIP_ASSUME_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL
   [`N:num`; `d:num`; `r:int`;
    `if (d == 1) (mod 4) then &1:int else -- &1`;
    `h:int`; `h':int`; `a':int`; `b':int`; `c':int`]
   FGS_GAUSS_SUM_GEN) THEN
  ASM_REWRITE_TAC[]);;
