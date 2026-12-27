(* ========================================================================= *)
(* The law of the theta kernel of level 32 under w |-> -1 / w.               *)
(*                                                                           *)
(* Let d0 be squarefree with d0 = 7 (mod 8) and r^2 = -d0 (mod 128). The     *)
(* kernel of Congruent/kmkernel.ml is                                        *)
(*   theta_km d0 r h w z = the sum over the forms q = (a,b,c) with 32 | a    *)
(*                         and b = r h (mod 64) of chi(q) km_term m q w z,   *)
(* where m = 128 d0, chi = form_genus_character d0 is the genus character    *)
(* of the discriminant -d0 on the integral binary quadratic forms, km_term   *)
(* is the term of Kudla and Millson (Modular/ternary_theta.ml), w and z are  *)
(* points of the upper half-plane and h is an index modulo 64; the weight    *)
(* of the form q in this sum is km_weight d0 r h q. With e(x) = exp(2 pi i   *)
(* x):                                                                       *)
(*                                                                           *)
(*   KM_WEIGHT_PERIODS   the weight km_weight d0 r h has the periods 32 d0,  *)
(*                       64 d0, d0 in a, b, c (for all d0, r, h)             *)
(*   KM_FINITE_SUM       its finite Fourier transform km_dual_weight 32 d0   *)
(*                       (Modular/ternary_theta_inversion.ml) is, at every   *)
(*                       form q,                                             *)
(*                         i sqrt(d0) d0 *                                   *)
(*                         sum_{j = 0}^{63} e(h j / 64) km_weight d0 r j q   *)
(*   THETA_KM_INVERSION  theta_km d0 r h (-1 / w) z =                        *)
(*                       csqrt(w)^3 (S (\j. theta_km d0 r j w z)) h          *)
(*                                                                           *)
(* Here S = dweil_s 32 is the operator of the Weil representation of Z/64    *)
(* with the form x^2 / 128 at the inversion,                                 *)
(* (S v) h = e(-1/8) / 8 * sum_{j = 0}^{63} e(-j h / 64) v(j)                *)
(* (Modular/weil_representation.ml).                                         *)
(*                                                                           *)
(* The finite sum. Let q = (a',b',c'). If 32 does not divide a' both sides   *)
(* vanish. Otherwise the transform is the sum over the box 0 <= a < 32 d0,   *)
(* 0 <= b < 64 d0, 0 <= c < d0 of                                            *)
(*   km_weight d0 r h (a,b,c) e(-(b b' - 2 a c' - 2 a' c) / (64 d0)),        *)
(* that is, the sum over the forms of the box with 32 | a and b = r h        *)
(* (mod 64) of chi(a,b,c) e(-(2 b b' - 4 a c' - 4 a' c) / (128 d0)): the     *)
(* Gauss sum of the genus character at the level 32, which is                *)
(*   i sqrt(d0) d0 e(h h' / 64) chi(q)       if b' = r h' (mod 64)           *)
(* (HEEGNER_GAUSS_SUM_CNJ of Congruent/heegnertraces.ml). The number r is    *)
(* odd (KMSLAW_COPRIME_64), so there is exactly one j0 among 0, ..., 63      *)
(* with b' = r j0 (mod 64) (KMSLAW_RESIDUE), and the sum over j on the right *)
(* consists of the one term j = j0, which is e(h j0 / 64) chi(q).            *)
(*                                                                           *)
(* The inversion. The scale is m = 4 N d with the level N = 32 and the       *)
(* modulus d = d0, and the weight has the periods N d, 2 N d, d, so by the   *)
(* inversion theorem of the kernel with a periodic weight                    *)
(* (THETA_KM_GEN_INVERSION of Modular/ternary_theta_inversion.ml)            *)
(*   theta_km d0 r h (-1 / w) z =                                            *)
(*   e(1/8) csqrt(w)^3 / (sqrt(64) sqrt(d0)^3) *                             *)
(*   theta_km_gen m (km_dual_weight 32 d0 (km_weight d0 r h)) w z.           *)
(* The kernel is linear in the weight (KM_POISSON_LINEAR; the weights are    *)
(* bounded by 1), so by the finite sum the last factor is                    *)
(*   i sqrt(d0) d0 sum_{j = 0}^{63} e(h j / 64) theta_km d0 r j w z          *)
(*   = i sqrt(d0) d0 sqrt(64) e(1/8) (S theta)(-h),                          *)
(* where theta is the vector j |-> theta_km d0 r j w z. The operator S       *)
(* commutes with the reflection of the index (DWEIL_S_REFLECT) and the       *)
(* kernel is odd in the index (THETA_KM_NEG), so (S theta)(-h) =             *)
(* -(S theta)(h), and the constant is -i e(1/8)^2 = -i^2 = 1.                *)
(*                                                                           *)
(* The other laws of the kernel, the period 64 in the index and the law      *)
(* under w |-> w + 1, are THETA_KM_PERIODIC and THETA_KM_TRANSLATION of      *)
(* Congruent/kmkernel.ml.                                                    *)
(*                                                                           *)
(* General lemmas on the way:                                                *)
(*   KMSLAW_RESIDUE: for r prime to n > 0 and every integer b there is       *)
(*     exactly one j among 0, ..., n - 1 with b = r j (mod n).               *)
(*   KMSLAW_DWEIL_S_NEG: S (-v) = -(S v).                                    *)
(*                                                                           *)
(* Sources: J. H. Bruinier and K. Ono, "Heegner divisors, L-functions and    *)
(* harmonic weak Maass forms" (the theta kernel twisted by the genus         *)
(* character; Proposition 4.2 for the finite sum); C. Alfes and S. Ehlen,    *)
(* "Twisted traces of CM values of weak Maass forms" (the twisted kernel of  *)
(* Kudla and Millson as a vector valued form of weight 3/2); J. H. Bruinier  *)
(* and J. Funke, "Traces of CM values of modular functions" (the kernel on   *)
(* the lattice of binary quadratic forms and its transformation law);        *)
(* R. E. Borcherds, "Automorphic forms with singularities on                 *)
(* Grassmannians", section 4 (the Weil representation and the law of theta   *)
(* functions with polynomials under it).                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 12 theorems of this file are kept.  *)

needs "Modular/ternary_theta_inversion.ml";;
needs "Congruent/kmkernel.ml";;
needs "Congruent/heegnertraces.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The weight of the kernel has the three periods: the conditions 32 | a     *)
(* and b = r h (mod 64) do not change, and the genus character depends on    *)
(* the coefficients modulo d0 only.                                          *)
(* ------------------------------------------------------------------------- *)

let KMSLAW_PERIOD_LEMMA = INTEGER_RULE
 `!n a b d x:int.
        (n divides (a + n * d) <=> n divides a) /\
        ((b + n * d == x) (mod n) <=> (b == x) (mod n))`;;

let KM_WEIGHT_PERIODS = prove
 (`!d0 r h a b c.
        km_weight d0 r h (a + &(32 * d0),b,c) = km_weight d0 r h (a,b,c) /\
        km_weight d0 r h (a,b + &(2 * 32 * d0),c) = km_weight d0 r h (a,b,c) /\
        km_weight d0 r h (a,b,c + &d0) = km_weight d0 r h (a,b,c)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[km_weight; GSYM INT_OF_NUM_MUL;
    INT_ARITH `&2 * &32 * d:int = &64 * d`; KMSLAW_PERIOD_LEMMA] THEN
  REPEAT CONJ_TAC THEN
  MATCH_MP_TAC(MESON[]
   `x = y ==> (if p then x else z) = (if p then y else z:int)`) THEN
  MATCH_MP_TAC FORM_GENUS_CHARACTER_CONG THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Residues. Multiplication by a number r prime to n permutes the residues   *)
(* modulo n: every b is r j for exactly one j among 0, ..., n - 1. A square  *)
(* root r of -d0 modulo 128 with d0 odd is odd, hence prime to 64.           *)
(* ------------------------------------------------------------------------- *)

let KMSLAW_CANCEL = INTEGER_RULE
 `!r x b j n:int.
        coprime(r,n) /\ (r * x == b) (mod n)
        ==> ((b == r * j) (mod n) <=> (x == j) (mod n))`;;

let KMSLAW_RESIDUE = prove
 (`!(n:num) (r:int) (b:int).
        ~(n = 0) /\ coprime(r,&n)
        ==> ?j0. j0 < n /\
                 !j. j < n ==> ((b == r * &j) (mod &n) <=> j = j0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:int`; `b:int`; `&n:int`] INT_CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `x:int`) THEN
  SUBGOAL_THEN `?j0. x rem &n = &j0` (X_CHOOSE_TAC `j0:num`) THENL
   [ASM_SMT_TAC[INT_OF_NUM_EXISTS];
    ALL_TAC] THEN
  EXISTS_TAC `j0:num` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`x:int`; `&n:int`] INT_LT_REM) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[KMSLAW_CANCEL] THEN
  ASM_SMT_TAC[INT_REM_EQ; INT_OF_NUM_REM; MOD_LT]);;

let KMSLAW_ODD_ROOT = INTEGER_RULE
 `!r d k p:int. (r pow 2 == --d) (mod (p * k)) /\ coprime(d,p)
                ==> coprime(r,p)`;;

let KMSLAW_COPRIME_64 = prove
 (`!d0 r:int. ODD d0 /\ (r pow 2 == -- &d0) (mod &128)
              ==> coprime(r,&64)`,
  REPEAT STRIP_TAC THEN
  SUBST1_TAC(SYM(INT_REDUCE_CONV `(&2:int) pow 6`)) THEN
  REWRITE_TAC[INT_COPRIME_RPOW] THEN DISJ1_TAC THEN
  MATCH_MP_TAC KMSLAW_ODD_ROOT THEN
  MAP_EVERY EXISTS_TAC [`&d0:int`; `&64:int`] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  ASM_REWRITE_TAC[GSYM num_coprime; COPRIME_2]);;

(* ------------------------------------------------------------------------- *)
(* The finite sum: the transform of the weight of the kernel is the Gauss    *)
(* sum of the genus character at the level 32. The exponents agree:          *)
(* (b b' - 2 a c' - 2 a' c) / (64 d0) =                                      *)
(* (2 b b' - 4 a c' - 4 a' c) / (128 d0).                                    *)
(* ------------------------------------------------------------------------- *)

let KMSLAW_PHASE = prove
 (`!(d:num) (a:int) (b:int) (c:int) (a':int) (b':int) (c':int).
        real_of_int(b * b' - &2 * a * c' - &2 * a' * c) / &(2 * 32 * d) =
        real_of_int(&2 * b * b' - &4 * a * c' - &4 * a' * c) / &(128 * d)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; GSYM REAL_OF_NUM_MUL;
              real_div; REAL_INV_MUL] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

let KM_FINITE_SUM = prove
 (`!d0 r h q.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128)
        ==> km_dual_weight 32 d0 (\q. Cx(real_of_int(km_weight d0 r h q))) q =
            ii * Cx(sqrt(&d0)) * Cx(&d0) *
            vsum (0..63)
                 (\j. cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(h * &j) / &64)) *
                      Cx(real_of_int(km_weight d0 r (&j) q)))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`d0:num`; `r:int`; `h:int`; `a':int`; `b':int`; `c':int`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HTRACE_7_MOD_8) THEN
  REWRITE_TAC[km_dual_weight; km_weight] THEN
  ASM_CASES_TAC `(&32:int) divides a'` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    REWRITE_TAC[int_of_num_th; COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]] THEN
  MP_TAC(SPECL [`64`; `r:int`; `b':int`] KMSLAW_RESIDUE) THEN
  REWRITE_TAC[ARITH_EQ; ARITH_RULE `j < 64 <=> j <= 63`] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[KMSLAW_COPRIME_64];
    DISCH_THEN(X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPECL [`d0:num`; `r:int`; `h:int`; `&j0:int`; `a':int`; `b':int`;
                `c':int`] HEEGNER_GAUSS_SUM_CNJ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `j0:num`) THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  TRANS_TAC EQ_TRANS `ii * Cx(sqrt(&d0)) * Cx(&d0) * cexp(Cx(&2) * Cx pi * ii *
    Cx(real_of_int(h * &j0) / &64)) * Cx(real_of_int(form_genus_character d0
    (a',b',c')))` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ARITH_RULE `64 * d = 2 * 32 * d`] THEN
    TRANS_TAC EQ_TRANS `vsum {(a:int,b:int,c:int) | &0 <= a /\ a < &(32 * d0)
      /\ (&32:int) divides a /\ &0 <= b /\ b < &(2 * 32 * d0) /\ (b == r * h)
      (mod &64) /\ &0 <= c /\ c < &d0} (\(a,b,c). Cx(real_of_int (if (&32:int)
      divides a /\ (b == r * h) (mod &64) then form_genus_character d0 (a,b,c)
      else &0)) * cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(b * b' - &2 * a
      * c' - &2 * a' * c) / &(2 * 32 * d0)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_TRIPLE_THM] THEN
      ASM_SMT_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
      MATCH_MP_TAC VSUM_EQ THEN
      ASM_SIMP_TAC[FORALL_PAIR_THM; IN_ELIM_TRIPLE_THM; KMSLAW_PHASE]];
    REPEAT AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS `vsum (0..63) (\j. if j = j0 then cexp(Cx(&2) * Cx pi *
      ii * Cx(real_of_int(h * &j0) / &64)) *
      Cx(real_of_int(form_genus_character d0 (a',b',c'))) else vec 0)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[VSUM_EQ_NUMSEG; COMPLEX_MUL_RZERO;
       COMPLEX_VEC_0];
      ASM_REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0]]]);;

(* ------------------------------------------------------------------------- *)
(* The inversion: the general theorem for the level 32 and the modulus d0,   *)
(* linearity of the kernel in the weight, the finite sum, and the            *)
(* reflection of the index.                                                  *)
(* ------------------------------------------------------------------------- *)

let KMSLAW_3_MOD_4 = prove
 (`!d. (d == 7) (mod 8) ==> (d == 3) (mod 4)`,
  GEN_TAC THEN REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN MP_TAC(SPECL [`d:num`; `4`; `2`] MOD_MOD) THEN
  ASM_SMT_TAC[]);;

let KMSLAW_DWEIL_S_NEG = prove
 (`!N v h. dweil_s N (\j. --(v j)) h = --(dweil_s N v h)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`N:num`; `--Cx(&1)`; `v:int->complex`; `h:int`]
    DWEIL_S_CMUL) THEN
  REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]);;

let THETA_KM_INVERSION = prove
 (`!d0 r h w z.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\
        w IN upper_halfplane /\ z IN upper_halfplane
        ==> theta_km d0 r h (--inv w) z =
            csqrt w pow 3 * dweil_s 32 (\j. theta_km d0 r j w z) h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HTRACE_7_MOD_8) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP KMSLAW_3_MOD_4) THEN
  SUBGOAL_THEN `&0 < &d0` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dweil_s 32 (\j. theta_km d0 r j w z) h =
    --(dweil_s 32 (\j. theta_km d0 r j w z) (--h))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`32`; `\j:int. theta_km d0 r j w z`; `h:int`]
      DWEIL_S_REFLECT) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[THETA_KM_PERIODIC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[THETA_KM_NEG; KMSLAW_DWEIL_S_NEG; COMPLEX_NEG_NEG];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [theta_km] THEN
  REWRITE_TAC[REAL_ARITH `&128 * x = &4 * &32 * x`] THEN
  MP_TAC(ISPECL
   [`32`; `d0:num`; `\q:int#int#int. Cx(real_of_int(km_weight d0 r h q))`;
    `w:complex`; `z:complex`] THETA_KM_GEN_INVERSION) THEN
  ASM_REWRITE_TAC[ARITH_EQ; KM_WEIGHT_PERIODS] THEN ANTS_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `ODD 0` THEN REWRITE_TAC[ODD];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `km_dual_weight 32 d0 (\q. Cx(real_of_int(km_weight d0 r h q))) =
    (\q. vsum (0..63)
              (\j. (ii * Cx(sqrt(&d0)) * Cx(&d0) *
                    cexp(Cx(&2) * Cx pi * ii *
                         Cx(real_of_int(h * &j) / &64))) *
                   Cx(real_of_int(km_weight d0 r (&j) q))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `q:int#int#int` THEN
    ASM_SIMP_TAC[KM_FINITE_SUM; GSYM COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL;
      FINITE_NUMSEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&4 * &32 * &d0`; `0..63`;
    `\j:num. ii * Cx(sqrt(&d0)) * Cx(&d0) *
             cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(h * &j) / &64))`;
    `\(j:num) (q:int#int#int). Cx(real_of_int(km_weight d0 r (&j) q))`;
    `w:complex`; `z:complex`] KM_POISSON_LINEAR) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; KM_WEIGHT_BOUND] THEN ANTS_TAC THENL
   [UNDISCH_TAC `&0 < &d0` THEN REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[dweil_s; theta_km; REAL_ARITH `&128 * x = &4 * &32 * x`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[GSYM DWEIL_CEXP_NEG; INT_ARITH `--(j * --h):int = h * j`;
    GSYM COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  SPEC_TAC
   (`vsum (0..63)
          (\j. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(h * &j) / &64)) *
               theta_km_gen (&4 * &32 * &d0)
                 (\q. Cx(real_of_int(km_weight d0 r (&j) q))) w z)`,
    `s:complex`) THEN
  GEN_TAC THEN
  SUBGOAL_THEN
   `Cx(sqrt(&d0)) pow 2 = Cx(&d0) /\ ~(Cx(sqrt(&d0)) = Cx(&0))`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM CX_POW; CX_INJ; SQRT_EQ_0; SQRT_POW_2; REAL_LT_IMP_LE;
      REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(SPEC `32` DWEIL_SQRT_2N) THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC DWEIL_CEXP_PI4 THEN MP_TAC COMPLEX_POW_II_2 THEN
  REWRITE_TAC[CEXP_NEG; CX_MUL; CX_POW] THEN CONV_TAC COMPLEX_FIELD);;
