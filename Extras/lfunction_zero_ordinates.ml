(* ========================================================================= *)
(* After the Riemann-von Mangoldt formula for Dirichlet L-functions: the     *)
(* zeros of the L-function of a primitive character in short intervals.      *)
(*                                                                           *)
(*   GRH_LFUNCTION_ZEROS_UNIT_INTERVAL                                       *)
(*     |- ?C. !q c T.                                                        *)
(*            primitive_character q c /\ ~(c = chi_0 q) /\ &2 <= T           *)
(*            ==> sum {t | T < abs t /\ abs t <= T + &1 /\                   *)
(*                         dirichlet_lfunction q c                           *)
(*                           (Cx(&1 / &2) + ii * Cx t) = Cx(&0)}             *)
(*                    (\t. &(minimal k.                                      *)
(*                             ~(higher_complex_derivative k                 *)
(*                                 (dirichlet_lfunction q c)                 *)
(*                                 (Cx(&1 / &2) + ii * Cx t) =               *)
(*                               Cx(&0))))                                   *)
(*                <= C * log(&q * T)                                         *)
(*   GRH_LFUNCTION_ZERO_GAP_BOUNDED                                          *)
(*     |- ?C. !q c T.                                                        *)
(*            primitive_character q c /\ ~(c = chi_0 q) /\ C <= T            *)
(*            ==> ?t. T < abs t /\ abs t <= T + C /\                         *)
(*                    dirichlet_lfunction q c                                *)
(*                      (Cx(&1 / &2) + ii * Cx t) = Cx(&0)                   *)
(*                                                                           *)
(* In the usual notation. Let chi be a primitive character modulo q > 1, and *)
(* let N(T, chi) be the number of the zeros 1/2 + i t of L(s, chi) on the    *)
(* critical line with |t| <= T, a zero of order m counted m times: the sum   *)
(* of GRH_LFUNCTION_ZERO_COUNT_LINE (Extras/lfunction_zero_counting.ml). The *)
(* real numbers t with L(1/2 + i t, chi) = 0 are called ordinates here, and  *)
(* the order of the zero 1/2 + i t is written in the first statement as the  *)
(* least k such that the k-th derivative of L(s, chi) at 1/2 + i t is not 0. *)
(* Then, in each of the two statements with a constant C that is the same    *)
(* for all moduli q, all primitive characters chi modulo q and all T,        *)
(*   N(T + 1, chi) - N(T, chi) <= C log(q T) for T >= 2;                     *)
(*   for T >= C there is an ordinate t with T < |t| <= T + C (one constant   *)
(*     C serves as the threshold and as the length).                         *)
(* The ordinates are taken on both sides of the real axis, as                *)
(* GRH_LFUNCTION_ZERO_COUNT_LINE counts them: the first statement is about   *)
(* the ordinates in (T, T + 1] and in [-T - 1, -T) together, and the second  *)
(* gives an ordinate in (T, T + C] or in [-T - C, -T) and does not say in    *)
(* which of the two. For a character chi that is not real the zeros of       *)
(* L(s, chi) need not lie symmetrically to the real axis.                    *)
(*                                                                           *)
(* These are companions of the Riemann-von Mangoldt formula for L(s, chi),   *)
(* for which see H. Davenport, Multiplicative number theory, chapter 16, and *)
(* H. L. Montgomery and R. C. Vaughan, Multiplicative number theory I,       *)
(* chapter 14. For the zeta function they are ZETA_ZEROS_UNIT_INTERVAL and   *)
(* ZETA_ZERO_GAP_BOUNDED of Extras/zero_ordinates.ml.                        *)
(*                                                                           *)
(* The statements have no hypothesis. They are about the zeros on the        *)
(* critical line, as GRH_LFUNCTION_ZERO_COUNT_LINE is, and they are derived  *)
(* from that theorem, whose proof in this repository uses the generalized    *)
(* Riemann hypothesis for Dirichlet L-functions (ERH_GRH_DIRICHLET_L_ZEROS   *)
(* of RH/grh_lfun.ml, in the form GRH_LFUNCTION_ZERO_HALF of                 *)
(* Extras/grh_character_sums.ml): by it the zeros of L(s, chi) in the        *)
(* critical strip are the points 1/2 + i t. The finiteness of the sets of    *)
(* ordinates rests on it as well, through LZC_ZEROS_FINITE of                *)
(* Extras/lfunction_zero_counting.ml. The classical theorems, which need no  *)
(* hypothesis, are the same statements for the ordinates of all the zeros    *)
(* in the critical strip. For the zeros on the line alone, the first         *)
(* statement is a consequence of the classical one, and the second is a      *)
(* consequence of the generalized Riemann hypothesis. In the statements:     *)
(*                                                                           *)
(* - primitive_character q c (Sieve/characters.ml of HOL Light) says that    *)
(*   c:num->complex is a Dirichlet character modulo q that is induced by no  *)
(*   character of a smaller modulus, and chi_0 q (100/dirichlet.ml) is the   *)
(*   principal character modulo q: for a primitive character c,              *)
(*   ~(c = chi_0 q) says q > 1. dirichlet_lfunction q c                      *)
(*   (Multivariate/zeta.ml) is the L-function of c, which is entire for a    *)
(*   character c other than chi_0 q. The head of                             *)
(*   Extras/lfunction_zero_counting.ml says more on these.                   *)
(* - Cx embeds the real numbers in the complex numbers, ii is the imaginary  *)
(*   unit and & embeds the natural numbers in the real numbers; minimal k.   *)
(*   P k is the least natural number k with P k, and                         *)
(*   higher_complex_derivative k f z is the k-th derivative of f at z.       *)
(* - The set of the first statement is finite                                *)
(*   (GRH_LFUNCTION_ZERO_ORDINATES_FINITE), so that its sum is a sum over    *)
(*   the ordinates.                                                          *)
(* - log is the natural logarithm, and the constants C are absolute.         *)
(*                                                                           *)
(* The proofs, in the order of the file. Both are real analysis on           *)
(* GRH_LFUNCTION_ZERO_COUNT_LINE: with a constant B and                      *)
(*   M(T) = (T / pi) log(q T / (2 pi)) - T / pi,                             *)
(* |N(T, chi) - M(T)| <= B log(q T) for T >= 2. The main term of that        *)
(* theorem, which is written there as one logarithm, is M(T)                 *)
(* (LZC_MAIN_TERM of Extras/lfunction_zero_counting.ml).                     *)
(*                                                                           *)
(* The counting function. The ordinates t with |t| <= b are finitely many    *)
(* (GRH_LFUNCTION_ZERO_ORDINATES_FINITE): the points 1/2 + i t are zeros of  *)
(* L(s, chi) in the half-plane Re s > 0 with |Im z| < b + 1, and these are   *)
(* finitely many (LZC_ZEROS_FINITE of Extras/lfunction_zero_counting.ml). So *)
(* a sum over the ordinates with a < |t| <= b is the difference of the sums  *)
(* over those with |t| <= b and over those with |t| <= a, for a <= b         *)
(* (GRH_LFUNCTION_ZERO_COUNT_WINDOW). The two lemmas are stated for every    *)
(* character other than the principal one, and the second for an arbitrary   *)
(* summand; the theorems use it with the order of the zero.                  *)
(*                                                                           *)
(* The unit interval. N(T + 1, chi) - N(T, chi) is at most                   *)
(* M(T + 1) - M(T) + B log(q (T + 1)) + B log(q T). The main term moves by   *)
(* at most log q + 6 log T <= 6 log(q T) (RVM_MAIN_TERM_STEP of              *)
(* Extras/zero_counting.ml with Q = q), and each of the two remainders is    *)
(* at most 3 |B| log(q T) (RVM_ABSORB of the same file). So C = 6 |B| + 6    *)
(* serves.                                                                   *)
(*                                                                           *)
(* The gap. The function F(x) = x log x - x lies above its tangents:         *)
(* (y - x) log x <= F(y) - F(x) for x, y > 0 (ZETA_ZERO_MAIN_TERM_STEP of    *)
(* Extras/zero_ordinates.ml). As                                             *)
(*   M(T) = F(T / pi) + (T / pi) (log q + log pi - log(2 pi)),               *)
(* this gives at x = T / pi and y = (T + C) / pi                             *)
(*   M(T + C) - M(T) >= (C / pi) (log q + log T - log(2 pi))                 *)
(*                    = (C / pi) log(q T / (2 pi)).                          *)
(* Let C = 24 |B| + 64 and T >= C. Then 2 log(2 pi) <= log T and             *)
(* log(T + C) <= 2 log T (ZETA_ZERO_GAP_LOG_BOUNDS of the same file), so     *)
(* that log(q T / (2 pi)) >= (log(q T)) / 2 and                              *)
(* log(q (T + C)) <= 2 log(q T); and C / pi >= C / 4. Hence                  *)
(*   N(T + C, chi) - N(T, chi) >= (C / 8 - 3 |B|) log(q T) = 8 log(q T) > 0, *)
(* while a sum over an empty set of ordinates is 0.                          *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   GRH_LFUNCTION_ZERO_ORDINATES_FINITE  the ordinates t with |t| <= b are  *)
(*                                        finitely many                      *)
(*   GRH_LFUNCTION_ZERO_COUNT_WINDOW      a sum over the ordinates with      *)
(*                                        a < |t| <= b is the difference of  *)
(*                                        the sums over |t| <= b and over    *)
(*                                        |t| <= a                           *)
(*                                                                           *)
(* Needs: Extras/lfunction_zero_counting.ml (GRH_LFUNCTION_ZERO_COUNT_LINE,  *)
(* LZC_ZEROS_FINITE, LZC_MAIN_TERM), Extras/zero_ordinates.ml                *)
(* (ZETA_ZERO_MAIN_TERM_STEP, ZETA_ZERO_GAP_LOG_BOUNDS) and                  *)
(* Extras/zero_counting.ml (RVM_MAIN_TERM_STEP, RVM_ABSORB). Of HOL Light,   *)
(* all in that load: 100/dirichlet.ml (dirichlet_character, chi_0),          *)
(* ANT/algmisc.ml (REAL_LE_LMUL_ABS), Multivariate/transcendentals.ml (log   *)
(* with LOG_MUL, LOG_DIV and LOG_POS; PI_APPROX_32), Multivariate/zeta.ml    *)
(* (dirichlet_lfunction), Sieve/characters.ml (primitive_character,          *)
(* PRIMITIVE_CHARACTER_IMP_NZ) and the core (SUM_DIFF, FINITE_SUBSET,        *)
(* FINITE_IMAGE, REAL_LE_MUL2).                                              *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/lfunction_zero_counting.ml";;
type_invention_error := false;;
needs "Extras/zero_ordinates.ml";;
type_invention_error := false;;
needs "Extras/zero_counting.ml";;
type_invention_error := false;;
needs "100/dirichlet.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "Sieve/characters.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The ordinates up to a height are finitely many, for every character c     *)
(* modulo q other than chi_0 q. If L(1/2 + i t, c) = 0 and |t| <= b, then    *)
(* z = 1/2 + i t is a zero of the L-function with Re z > 0 and               *)
(* |Im z| < b + 1. These zeros are finitely many (LZC_ZEROS_FINITE of        *)
(* Extras/lfunction_zero_counting.ml), and t is the imaginary part of z.     *)
(* ------------------------------------------------------------------------- *)

let GRH_LFUNCTION_ZERO_ORDINATES_FINITE = prove
 (`!q c b. dirichlet_character q c /\ ~(c = chi_0 q)
           ==> FINITE {t | abs t <= b /\
                           dirichlet_lfunction q c (Cx(&1 / &2) + ii * Cx t) =
                           Cx(&0)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE Im {z | dirichlet_lfunction q c z = Cx(&0) /\ &0 < Re z /\
                  abs(Im z) < b + &1}` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; LZC_ZEROS_FINITE] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `t:real` THEN
  STRIP_TAC THEN EXISTS_TAC `Cx(&1 / &2) + ii * Cx t` THEN
  ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Sums over the ordinates, for an arbitrary summand f. For a <= b the       *)
(* ordinates with |t| <= b that are not among those with |t| <= a are those  *)
(* with a < |t| <= b, so that the sum over the ordinates with a < |t| <= b   *)
(* is the difference of the sums over those with |t| <= b and over those     *)
(* with |t| <= a (SUM_DIFF).                                                 *)
(* ------------------------------------------------------------------------- *)

let GRH_LFUNCTION_ZERO_COUNT_WINDOW = prove
 (`!q c f a b.
        dirichlet_character q c /\ ~(c = chi_0 q) /\ a <= b
        ==> sum {t | a < abs t /\ abs t <= b /\
                     dirichlet_lfunction q c (Cx(&1 / &2) + ii * Cx t) =
                     Cx(&0)} f =
            sum {t | abs t <= b /\
                     dirichlet_lfunction q c (Cx(&1 / &2) + ii * Cx t) =
                     Cx(&0)} f -
            sum {t | abs t <= a /\
                     dirichlet_lfunction q c (Cx(&1 / &2) + ii * Cx t) =
                     Cx(&0)} f`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) SUM_DIFF o rand o snd) THEN
  ASM_SIMP_TAC[GRH_LFUNCTION_ZERO_ORDINATES_FINITE] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_DIFF; IN_ELIM_THM] THEN X_GEN_TAC `t:real` THEN
  ASM_CASES_TAC
   `dirichlet_lfunction q c (Cx(&1 / &2) + ii * Cx t) = Cx(&0)` THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The zeros 1/2 + i t of the L-function of a primitive character c modulo   *)
(* q > 1 with T < |t| <= T + 1, counted with their orders, are O(log(q T)),  *)
(* with one constant for all q, c and T >= 2. Let B be a constant of         *)
(* GRH_LFUNCTION_ZERO_COUNT_LINE and                                         *)
(*   M(T) = (T / pi) log(q T / (2 pi)) - T / pi,                             *)
(* the main term of that theorem (LZC_MAIN_TERM). The modulus of a primitive *)
(* character is not 0 (PRIMITIVE_CHARACTER_IMP_NZ of Sieve/characters.ml),   *)
(* so that log q >= 0 and log(q T) = log q + log T. The sum is               *)
(* N(T + 1) - N(T) (GRH_LFUNCTION_ZERO_COUNT_WINDOW), which is at most       *)
(* M(T + 1) - M(T) + B log(q (T + 1)) + B log(q T). By RVM_MAIN_TERM_STEP of *)
(* Extras/zero_counting.ml with Q = q, M(T + 1) - M(T) is at most            *)
(* log q + 6 log T <= 6 log(q T). By RVM_ABSORB of the same file, with       *)
(* m = 0 and K = q, B (log q + log u) <= 3 |B| (log q + log T) for           *)
(* 1 <= u <= T + 3: here for u = T + 1 and for u = T. So C = 6 |B| + 6       *)
(* serves.                                                                   *)
(* ------------------------------------------------------------------------- *)

let GRH_LFUNCTION_ZEROS_UNIT_INTERVAL = prove
 (`?C. !q c T.
        primitive_character q c /\ ~(c = chi_0 q) /\ &2 <= T
        ==> sum {t | T < abs t /\ abs t <= T + &1 /\
                     dirichlet_lfunction q c (Cx(&1 / &2) + ii * Cx t) =
                     Cx(&0)}
                (\t. &(minimal k. ~(higher_complex_derivative k
                                     (dirichlet_lfunction q c)
                                     (Cx(&1 / &2) + ii * Cx t) =
                                    Cx(&0))))
            <= C * log(&q * T)`,
  X_CHOOSE_TAC `B:real` GRH_LFUNCTION_ZERO_COUNT_LINE THEN
  EXISTS_TAC `&6 * abs B + &6` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `b:real`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMITIVE_CHARACTER_IMP_NZ) THEN
  SUBGOAL_THEN `1 <= q /\ &0 < &q /\ &1 <= &q /\ &0 <= log(&q)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS; REAL_OF_NUM_LE; REAL_OF_NUM_LT; LE_1]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < b /\ &0 < b + &1 /\ b <= b + &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GRH_LFUNCTION_ZERO_COUNT_WINDOW] THEN
  MP_TAC(SPECL [`B:real`; `&0`; `0`; `&q`; `b:real`; `b + &1`] RVM_ABSORB) THEN
  MP_TAC(SPECL [`B:real`; `&0`; `0`; `&q`; `b:real`; `b:real`] RVM_ABSORB) THEN
  MP_TAC(SPECL [`&q`; `b:real`; `b + &1`] RVM_MAIN_TERM_STEP) THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`q:num`; `c:num->complex`; `b + &1`] th) THEN
    MP_TAC(SPECL [`q:num`; `c:num->complex`; `b:real`] th)) THEN
  ASM_SIMP_TAC[LZC_MAIN_TERM; LOG_MUL] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A zero 1/2 + i t with T < |t| <= T + C for every T >= C, with one         *)
(* constant C for all q and c. Let B and M be as above, C = 24 |B| + 64 and  *)
(* T >= C. With F(x) = x log x - x,                                          *)
(*   M(u) = F(u / pi) + (u / pi) (log q + log pi - log(2 pi))   for u > 0,   *)
(* and by ZETA_ZERO_MAIN_TERM_STEP of Extras/zero_ordinates.ml at            *)
(* x = T / pi and y = (T + C) / pi,                                          *)
(*   F((T + C) / pi) - F(T / pi) >= (C / pi) (log T - log pi).               *)
(* So M(T + C) - M(T) >= (C / pi) (log q + log T - log(2 pi)), which is at   *)
(* least (C / 4) (log q + log T) / 2 = (C / 8) log(q T): for pi <= 4, and    *)
(* 2 log(2 pi) <= log T. Also log(T + C) <= 2 log T, so that the two         *)
(* remainders B log(q (T + C)) and B log(q T) are together at most           *)
(* 3 |B| log(q T) (REAL_LE_LMUL_ABS of ANT/algmisc.ml). The two bounds for   *)
(* logarithms are in ZETA_ZERO_GAP_LOG_BOUNDS of Extras/zero_ordinates.ml,   *)
(* at b = T and c = C. Hence                                                 *)
(*   N(T + C) - N(T) >= (C / 8 - 3 |B|) log(q T) = 8 log(q T) > 0,           *)
(* and N(T + C) - N(T) is the sum of the orders over the ordinates with      *)
(* T < |t| <= T + C (GRH_LFUNCTION_ZERO_COUNT_WINDOW), which would be 0 if   *)
(* there were none.                                                          *)
(* ------------------------------------------------------------------------- *)

let GRH_LFUNCTION_ZERO_GAP_BOUNDED = prove
 (`?C. !q c T.
        primitive_character q c /\ ~(c = chi_0 q) /\ C <= T
        ==> ?t. T < abs t /\ abs t <= T + C /\
                dirichlet_lfunction q c (Cx(&1 / &2) + ii * Cx t) = Cx(&0)`,
  X_CHOOSE_TAC `B:real` GRH_LFUNCTION_ZERO_COUNT_LINE THEN
  EXISTS_TAC `&24 * abs B + &64` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`; `b:real`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIMITIVE_CHARACTER_IMP_NZ) THEN
  SUBGOAL_THEN `1 <= q /\ &0 < &q /\ &0 <= log(&q)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS; REAL_OF_NUM_LE; REAL_OF_NUM_LT; LE_1]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:num`; `c:num->complex`;
    `\t. &(minimal k. ~(higher_complex_derivative k
                          (dirichlet_lfunction q c)
                          (Cx(&1 / &2) + ii * Cx t) = Cx(&0)))`;
    `b:real`; `b + &24 * abs B + &64`] GRH_LFUNCTION_ZERO_COUNT_WINDOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC
   `{t | b < abs t /\ abs t <= b + &24 * abs B + &64 /\
         dirichlet_lfunction q c (Cx(&1 / &2) + ii * Cx t) = Cx(&0)} = {}`
  THENL
   [ALL_TAC;
    DISCH_THEN(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM]] THEN
  ASM_REWRITE_TAC[SUM_CLAUSES] THEN
  MATCH_MP_TAC(REAL_ARITH `a < b ==> &0 = b - a ==> p`) THEN
  ABBREV_TAC `h = &24 * abs B + &64` THEN
  SUBGOAL_THEN
   `&0 < pi /\ pi <= &4 /\ &0 < &2 * pi /\ &0 < b /\ &0 < b + h`
  STRIP_ASSUME_TAC THENL
   [MP_TAC PI_APPROX_32 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`b:real`; `h:real`] ZETA_ZERO_GAP_LOG_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`b / pi`; `(b + h) / pi`] ZETA_ZERO_MAIN_TERM_STEP) THEN
  MP_TAC(SPECL
   [`&6 * abs B + &16`; `h / pi`; `(log(&q) + log b) / &2`;
    `log(&q) + log b - log(&2 * pi)`] REAL_LE_MUL2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    MP_TAC(SPECL [`&6 * abs B + &16`; `pi`; `&4`] REAL_LE_LMUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`B:real`; `log(&q * (b + h)) + log(&q * b)`; `&3 * log(&q * b)`]
   REAL_LE_LMUL_ABS) THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`q:num`; `c:num->complex`; `b + h`] th) THEN
    MP_TAC(SPECL [`q:num`; `c:num->complex`; `b:real`] th)) THEN
  ASM_SIMP_TAC[LZC_MAIN_TERM; LOG_MUL; LOG_DIV; REAL_LT_DIV] THEN
  ASM_REAL_ARITH_TAC);;

prioritize_real();;
prioritize_num();;
