(* ========================================================================= *)
(* The unary theta series as a vector valued modular form of weight 1/2 for  *)
(* the Weil representation of (Z/2N, x^2/4N), and the Gauss sum of this      *)
(* quadratic module.                                                         *)
(*                                                                           *)
(* Let e(x) = exp(2 pi i x), and let dweil_t N and dweil_s N be the          *)
(* operators T and S of Modular/weil_representation.ml on the functions      *)
(* v:int->complex of period 2N,                                              *)
(*   (T v)(h) = e(h^2 / 4N) v(h),                                            *)
(*   (S v)(h) = e(-1/8) / sqrt(2N) * sum_{j = 0}^{2N - 1} e(-j h / 2N) v(j). *)
(* The theta vector of the lattice Z with the quadratic form N x^2 has the   *)
(* components                                                                *)
(*   th_h(z) = sum_{x = h (mod 2N)} e(x^2 z / 4N)                            *)
(*           = theta_class (2 * N) h (z / Cx(&(4 * N)))                      *)
(* in the notation of Modular/theta_classes.ml.                              *)
(*                                                                           *)
(* The theta vector (N > 0, z in the upper half-plane):                      *)
(*   DWTH_THETA_TRANSLATION: th_h(z + 1) = e(h^2 / 4N) th_h(z).              *)
(*   DWTH_THETA_INVERSION: th_h(-1 / z) = csqrt(z) (S th(z))(h), with the    *)
(*     principal square root.                                                *)
(*   DWTH_THETA_AUTOMORPHIC: so the theta vector has the two laws of a       *)
(*     vector valued form of weight 1/2, dweil_automorphic N (&1) th.        *)
(*                                                                           *)
(* The Gauss sum (N > 0):                                                    *)
(*   DWTH_S_T_S: for every v:int->complex and every integer h,               *)
(*       (S (T (S v)))(h) =                                                  *)
(*       (e(-1/8) / sqrt(2N) * G) * e(-h^2 / 4N) *                           *)
(*       (S (j |-> e(-j^2 / 4N) v(j)))(h),                                   *)
(*     where G is the sum of the e(j^2 / 4N) over j = 0, ..., 2N - 1.        *)
(*   DWEIL_GAUSS_SUM: G = e(1/8) sqrt(2N), that is                           *)
(*       sum_{j = 0}^{2N - 1} exp(2 pi i j^2 / 4N) =                         *)
(*       exp(pi i / 4) sqrt(2N)                                              *)
(*     (the formula of Milgram for the lattice Z with the form N x^2).       *)
(*                                                                           *)
(* General lemmas on the way:                                                *)
(*   DWTH_VSUM_RESIDUES: let f be a function on the integers with the period *)
(*     n > 0, s a finite set with n elements and g a map from s to the       *)
(*     integers whose values are pairwise incongruent modulo n (a complete   *)
(*     system of residues indexed by s). Then the sum of the f(g i) over i   *)
(*     in s is the sum of f over 0, ..., n - 1.                              *)
(*   DWTH_SQUARE_CONG: m = n (mod 2N) implies m^2 = n^2 (mod 4N).            *)
(*   DWTH_CSQRT: csqrt(-2 i x z) = e(-1/8) sqrt(2 x) csqrt(z) for x > 0 and  *)
(*     z in the upper half-plane.                                            *)
(*   DWTH_COMPLETE_SQUARE: for all integers h and k the sum over             *)
(*     j = 0, ..., 2N - 1 of e(-j h / 2N) e(j^2 / 4N) e(-k j / 2N) is        *)
(*     e(-(h + k)^2 / 4N) G, in the form                                     *)
(*     e(-h^2 / 4N) e(-k h / 2N) e(-k^2 / 4N) G.                             *)
(*   DWTH_THETA_COMBINATION: the sum of the e(-j^2 / 4N) th_j(z) over        *)
(*     j = 0, ..., 2N - 1 is jacobi_theta((z - 1) / 4N).                     *)
(*                                                                           *)
(* Method. The law under T holds term by term, since x^2 = h^2 (mod 4N) for  *)
(* x = h (mod 2N). The law under S is THETA_CLASS_INVERSION of               *)
(* Modular/theta_classes.ml (Poisson summation) for the modulus 2N at the    *)
(* point N z, together with csqrt(-2 i N z) = e(-1/8) sqrt(2N) csqrt(z); the *)
(* sign of the exponent is that of S because the series of the classes of h  *)
(* and of -h agree.                                                          *)
(*                                                                           *)
(* For the Gauss sum, write S T S v as a double sum and complete the square: *)
(* the inner sum is the sum over a = 0, ..., 2N - 1 of e((a - h - k)^2 / 4N) *)
(* times e(-(h + k)^2 / 4N), and the function a |-> e(a^2 / 4N) has the      *)
(* period 2N, so that its sum over a complete system of residues modulo 2N   *)
(* is G. This is DWTH_S_T_S, for every v. On the other hand a vector f with  *)
(* the two laws satisfies S T S f(z) = T^-1 S T^-1 f(z) with no Gauss sum    *)
(* (DWEIL_AUTOMORPHIC_S_T_S of Modular/weil_representation.ml: the value of  *)
(* f at -z / (z - 1) is computed in two ways). For the theta vector at the   *)
(* index 0 and at z = i the two sides differ by the factor                   *)
(* e(-1/8) / sqrt(2N) * G, and what remains is e(-1/8) / sqrt(2N) times      *)
(*   sum_j e(-j^2 / 4N) th_j(i) = jacobi_theta((i - 1) / 4N),                *)
(* which is not 0 by the product formula for the theta series                *)
(* (JACOBI_THETA_NONZERO of Modular/theta_constants.ml). So the factor is 1. *)
(* This is the value of G.                                                   *)
(*                                                                           *)
(* Sources: R. E. Borcherds, Automorphic forms with singularities on         *)
(* Grassmannians (Inventiones mathematicae 132, 1998), section 4, for the    *)
(* theta series of a lattice as a vector valued form for the Weil            *)
(* representation; G. Shimura, On modular forms of half integral weight      *)
(* (Annals of Mathematics 97, 1973), for the transformation formula of the   *)
(* theta series of a residue class; J. Milnor and D. Husemoller, Symmetric   *)
(* Bilinear Forms (Springer, 1973), appendix 4, for the formula of Milgram   *)
(* on the Gauss sum of a discriminant form.                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 12 theorems of this file are kept.  *)

needs "Modular/theta_classes.ml";;
needs "Modular/theta_constants.ml";;
needs "Modular/weil_representation.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Functions on the integers with the period n, and their sums over a        *)
(* complete system of residues modulo n.                                     *)
(* ------------------------------------------------------------------------- *)

let DWTH_VSUM_RESIDUES = prove
 (`!n (f:int->real^M) (g:A->int) s.
        FINITE s /\ CARD s = n /\ ~(n = 0) /\
        (!x. f(x + &n) = f x) /\
        (!i j. i IN s /\ j IN s /\ (g i == g j) (mod &n) ==> i = j)
        ==> vsum s (\i. f(g i)) = vsum (0..n - 1) (\j. f(&j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `0..n - 1 = IMAGE (\i:A. num_of_int(g i rem &n)) s`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
    REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG; LE_0] THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[CARD_IMAGE_INJ; INT_REM_EQ]];
    ALL_TAC] THEN
  ASM_SMT_TAC[VSUM_IMAGE; VSUM_EQ; o_THM; DWEIL_PERIODIC_CONG;
    INT_REM_MOD_SELF; INT_REM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The theta vector under z |-> z + 1: the law of T, term by term.           *)
(* ------------------------------------------------------------------------- *)

let DWTH_SQUARE_CONG = prove
 (`!N m n:int. (m == n) (mod &(2 * N))
               ==> (m pow 2 == n pow 2) (mod &(4 * N))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_CONG; int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` MP_TAC) THEN DISCH_TAC THEN
  EXISTS_TAC `d * (n + &N * d):int` THEN POP_ASSUM MP_TAC THEN
  CONV_TAC INT_RING);;

let DWTH_THETA_TRANSLATION = prove
 (`!N h z. ~(N = 0) /\ z IN upper_halfplane
           ==> theta_class (2 * N) h ((z + Cx(&1)) / Cx(&(4 * N))) =
               cexp(Cx(&2) * Cx pi * ii *
                    Cx(real_of_int(h pow 2) / &(4 * N))) *
               theta_class (2 * N) h (z / Cx(&(4 * N)))`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &(4 * N) /\ ~(Cx(&(4 * N)) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`{n:int | (n == h) (mod &(2 * N))}`;
    `\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) pow 2 *
              (z + Cx(&1)) / Cx(&(4 * N)))`]
   FAMILY_SUMS_UNIQUE) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FAMILY_SUMS_THETA_CLASS; IM_DIV_CX; IM_ADD; IM_CX;
     REAL_LT_DIV];
    ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  EXISTS_TAC
   `\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(h pow 2) / &(4 * N))) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) pow 2 *
             z / Cx(&(4 * N)))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`4 * N`; `(n:int) pow 2`; `(h:int) pow 2`]
      CEXP_2PI_II_INT_CONG) THEN
    ASM_SIMP_TAC[DWTH_SQUARE_CONG; CX_DIV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[int_pow_th; CX_POW] THEN
    UNDISCH_TAC `~(Cx(&(4 * N)) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN
    ASM_SMT_TAC[FAMILY_SUMS_THETA_CLASS; IM_DIV_CX; REAL_LT_DIV]]);;

(* ------------------------------------------------------------------------- *)
(* The theta vector under z |-> -1 / z: the law of S, from the inversion     *)
(* formula of the series of the residue classes modulo 2N at the point N z.  *)
(* ------------------------------------------------------------------------- *)

let DWTH_CSQRT = prove
 (`!x z. &0 < x /\ &0 < Im z
         ==> csqrt(--(Cx(&2) * ii * Cx x * z)) =
             cexp(--(Cx pi * ii / Cx(&4))) * Cx(sqrt(&2 * x)) * csqrt z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `--(Cx(&2) * ii * Cx x * z) = --ii * Cx(&2 * x) * z`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * x` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[CSQRT_NEG_II_MUL; IM_MUL_CX; REAL_LT_MUL] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[CSQRT_UNIQUE; COMPLEX_POW_MUL; CSQRT; RE_MUL_CX;
    IM_MUL_CX; CX_POW; SQRT_POW_2; SQRT_POS_LT; REAL_LE_MUL_EQ; REAL_ENTIRE;
    CSQRT_PRINCIPAL]);;

let DWTH_THETA_INVERSION = prove
 (`!N h z. ~(N = 0) /\ z IN upper_halfplane
           ==> theta_class (2 * N) h (--inv z / Cx(&(4 * N))) =
               csqrt z *
               dweil_s N (\j. theta_class (2 * N) j (z / Cx(&(4 * N)))) h`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &N /\ ~(Cx(&N) = Cx(&0)) /\ ~(z = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CX_INJ; IM_CX];
    ALL_TAC] THEN
  MP_TAC(SPECL [`2 * N`; `--h:int`; `Cx(&N) * z`] THETA_CLASS_INVERSION) THEN
  ASM_SIMP_TAC[IM_MUL_CX; REAL_LT_MUL; MULT_EQ_0; ARITH_EQ; THETA_CLASS_NEG;
    dweil_s] THEN
  SUBGOAL_THEN
   `--inv(Cx(&4) * Cx(&N) * z) = --inv z / Cx(&(4 * N)) /\
    (Cx(&N) * z) / Cx(&(2 * N)) pow 2 = z / Cx(&(4 * N))`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
    MAP_EVERY UNDISCH_TAC [`~(Cx(&N) = Cx(&0))`; `~(z = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[DWTH_CSQRT; REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN
   `!s. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&s * --h)) /
             Cx(&(2 * N))) =
        cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(&s * h) / &(2 * N))))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[int_mul_th; int_neg_th; CX_DIV; CX_MUL; CX_NEG;
                complex_div] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(sqrt(&(2 * N))) / Cx(&(2 * N)) = inv(Cx(sqrt(&(2 * N))))`
  MP_TAC THENL
   [MP_TAC(SPEC `&(2 * N)` SQRT_POW_2) THEN REWRITE_TAC[REAL_POS] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[CX_POW] THEN
    SUBGOAL_THEN `~(Cx(sqrt(&(2 * N))) = Cx(&0))` MP_TAC THENL
     [ASM_SMT_TAC[CX_INJ; SQRT_POS_LT];
      CONV_TAC COMPLEX_FIELD];
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP (COMPLEX_FIELD
     `a / b = inv a
      ==> !e c V. (e * a * c) / b * V = c * e / a * V`) th])]);;

(* ------------------------------------------------------------------------- *)
(* The theta vector has the two laws of a vector valued form of weight 1/2.  *)
(* ------------------------------------------------------------------------- *)

let DWTH_THETA_AUTOMORPHIC = prove
 (`!N. ~(N = 0)
       ==> dweil_automorphic N (&1)
             (\h z. theta_class (2 * N) h (z / Cx(&(4 * N))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dweil_automorphic; COMPLEX_ZPOW_1] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `theta_class (2 * N) (h + &(2 * N)) = theta_class (2 * N) h`
     (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC THETA_CLASS_CONG THEN CONV_TAC INTEGER_RULE;
    ASM_SMT_TAC[dweil_t; DWTH_THETA_TRANSLATION];
    ASM_SMT_TAC[DWTH_THETA_INVERSION]]);;

(* ------------------------------------------------------------------------- *)
(* S T S on an arbitrary vector: completing the square in the double sum     *)
(* leaves the Gauss sum G of the e(j^2 / 4N) as a factor.                    *)
(* ------------------------------------------------------------------------- *)

let DWTH_COMPLETE_SQUARE = prove
 (`!N h k.
        ~(N = 0)
        ==> vsum (0..2 * N - 1)
              (\j. cexp(--(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(&j * h) / &(2 * N)))) *
                   cexp(Cx(&2) * Cx pi * ii *
                        Cx(real_of_int(&j pow 2) / &(4 * N))) *
                   cexp(--(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(k * &j) / &(2 * N))))) =
            (cexp(--(Cx(&2) * Cx pi * ii *
                     Cx(real_of_int(h pow 2) / &(4 * N)))) *
             cexp(--(Cx(&2) * Cx pi * ii *
                     Cx(real_of_int(k * h) / &(2 * N)))) *
             cexp(--(Cx(&2) * Cx pi * ii *
                     Cx(real_of_int(k pow 2) / &(4 * N))))) *
            vsum (0..2 * N - 1)
                 (\j. cexp(Cx(&2) * Cx pi * ii *
                           Cx(&(j EXP 2) / &(4 * N))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`2 * N`;
    `\x:int. cexp(Cx(&2) * Cx pi * ii *
                  Cx(real_of_int(x pow 2) / &(4 * N)))`;
    `--(h + k):int`] DWEIL_VSUM_SHIFT) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:int` THEN REWRITE_TAC[CX_DIV] THEN
    MATCH_MP_TAC CEXP_2PI_II_INT_CONG THEN
    MATCH_MP_TAC DWTH_SQUARE_CONG THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[int_pow_th; int_of_num_th; REAL_OF_NUM_POW] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_neg_th; int_of_num_th;
              CX_ADD; CX_MUL; CX_NEG; CX_DIV; CX_POW;
              GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
  UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let DWTH_S_T_S = prove
 (`!N v h. ~(N = 0)
           ==> dweil_s N (dweil_t N (dweil_s N v)) h =
               (cexp(--(Cx pi * ii / Cx(&4))) / Cx(sqrt(&(2 * N))) *
                vsum (0..2 * N - 1)
                     (\j. cexp(Cx(&2) * Cx pi * ii *
                               Cx(&(j EXP 2) / &(4 * N))))) *
               cexp(--(Cx(&2) * Cx pi * ii *
                       Cx(real_of_int(h pow 2) / &(4 * N)))) *
               dweil_s N
                 (\j. cexp(--(Cx(&2) * Cx pi * ii *
                              Cx(real_of_int(j pow 2) / &(4 * N)))) * v j) h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dweil_s; dweil_t] THEN
  ABBREV_TAC `c = cexp(--(Cx pi * ii / Cx(&4))) / Cx(sqrt(&(2 * N)))` THEN
  ABBREV_TAC
   `G = vsum (0..2 * N - 1)
             (\j. cexp(Cx(&2) * Cx pi * ii * Cx(&(j EXP 2) / &(4 * N))))` THEN
  TRANS_TAC EQ_TRANS
   `c * c *
    vsum (0..2 * N - 1)
     (\k. v(&k:int) *
          vsum (0..2 * N - 1)
           (\j. cexp(--(Cx(&2) * Cx pi * ii *
                        Cx(real_of_int(&j * h) / &(2 * N)))) *
                cexp(Cx(&2) * Cx pi * ii *
                     Cx(real_of_int(&j pow 2) / &(4 * N))) *
                cexp(--(Cx(&2) * Cx pi * ii *
                        Cx(real_of_int(&k * &j) / &(2 * N))))))` THEN
  CONJ_TAC THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[DWTH_COMPLETE_SQUARE] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The Gauss sum: compare DWTH_S_T_S with the relation that the two laws     *)
(* give for the theta vector at the index 0, where the common factor is a    *)
(* value of the theta series.                                                *)
(* ------------------------------------------------------------------------- *)

let DWTH_THETA_COMBINATION = prove
 (`!N z. ~(N = 0) /\ z IN upper_halfplane
         ==> vsum (0..2 * N - 1)
               (\j. cexp(--(Cx(&2) * Cx pi * ii *
                            Cx(real_of_int(&j pow 2) / &(4 * N)))) *
                    theta_class (2 * N) (&j) (z / Cx(&(4 * N)))) =
             jacobi_theta((z - Cx(&1)) / Cx(&(4 * N)))`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &(4 * N) /\ ~(Cx(&(4 * N)) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`2 * N`;
    `\n:int. cexp(--(Cx(&2) * Cx pi * ii *
                     Cx(real_of_int(n pow 2) / &(4 * N))))`;
    `z / Cx(&(4 * N))`] FAMILY_SUMS_THETA_CLASSES) THEN
  ASM_SIMP_TAC[MULT_EQ_0; ARITH_EQ; IM_DIV_CX; REAL_LT_DIV] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[CEXP_NEG; CX_DIV; CEXP_2PI_II_INT_CONG; DWTH_SQUARE_CONG];
    ALL_TAC] THEN
  MP_TAC(SPEC `(z - Cx(&1)) / Cx(&(4 * N))` FAMILY_SUMS_JACOBI_THETA) THEN
  ASM_SIMP_TAC[IM_DIV_CX; IM_SUB; IM_CX; REAL_SUB_RZERO; REAL_LT_DIV] THEN
  MATCH_MP_TAC(MESON[FAMILY_SUMS_UNIQUE]
   `f = g
    ==> ((f:int->complex) family_sums a) s
        ==> (g family_sums b) s ==> b = a`) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:int` THEN
  REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_pow_th; CX_POW; CX_DIV] THEN
  UNDISCH_TAC `~(Cx(&(4 * N)) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let DWEIL_GAUSS_SUM = prove
 (`!N. ~(N = 0)
       ==> vsum (0..2 * N - 1)
                (\j. cexp(Cx(&2) * Cx pi * ii * Cx(&(j EXP 2) / &(4 * N)))) =
           cexp(Cx pi * ii / Cx(&4)) * Cx(sqrt(&(2 * N)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`N:num`; `&1:int`;
    `\h z. theta_class (2 * N) h (z / Cx(&(4 * N)))`; `&0:int`; `ii`]
   DWEIL_AUTOMORPHIC_S_T_S) THEN
  ASM_SIMP_TAC[DWTH_THETA_AUTOMORPHIC; II_IN_UPPER_HALFPLANE; DWTH_S_T_S;
    dweil_s; INT_MUL_RZERO; INT_POW_ZERO; ARITH_EQ; int_of_num_th;
    REAL_ARITH `&0 / x = &0`; COMPLEX_MUL_RZERO; COMPLEX_NEG_0; CEXP_0;
    COMPLEX_MUL_LID; DWTH_THETA_COMBINATION] THEN
  REWRITE_TAC[CEXP_NEG] THEN
  SUBGOAL_THEN
   `~(cexp(Cx pi * ii / Cx(&4)) = Cx(&0)) /\
    ~(Cx(sqrt(&(2 * N))) = Cx(&0)) /\
    ~(jacobi_theta((ii - Cx(&1)) / Cx(&(4 * N))) = Cx(&0))`
  MP_TAC THENL
   [ASM_SMT_TAC[CEXP_NZ; SQRT_POS_LT; JACOBI_THETA_NONZERO; IM_DIV_CX;
     IM_SUB; IM_II; IM_CX; REAL_LT_DIV];
    SPEC_TAC(`jacobi_theta((ii - Cx(&1)) / Cx(&(4 * N)))`,`t:complex`) THEN
    SPEC_TAC(`vsum (0..2 * N - 1)
               (\j. cexp(Cx(&2) * Cx pi * ii * Cx(&(j EXP 2) / &(4 * N))))`,
             `g:complex`) THEN
    SPEC_TAC(`Cx(sqrt(&(2 * N)))`,`s:complex`) THEN
    SPEC_TAC(`cexp(Cx pi * ii / Cx(&4))`,`a:complex`) THEN
    CONV_TAC COMPLEX_FIELD]);;
