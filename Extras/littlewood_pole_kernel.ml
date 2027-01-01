(* ========================================================================= *)
(* The explicit formula for a kernel with a simple pole, for an entire       *)
(* function of polynomial growth whose zeros in Re s > 0 lie on the critical *)
(* line: for a function k holomorphic in Re s > 0 and a point p to the right *)
(* of the critical line, the integral of -f'/f(s) k(s)/(s - p) from 2 - i Th *)
(* to 2 + i Th is 2 pi i times -f'/f(p) k(p) minus the sum of the            *)
(* m(z) k(z)/(z - p) over the zeros z of f with |Im z| < Th, up to the       *)
(* contribution of the line Re s = 9/20, at heights Th beyond every bound.   *)
(* This is the first step to Littlewood's theorems of 1924 near the critical *)
(* line.                                                                     *)
(*                                                                           *)
(*   LWK_POLE_RESIDUES                                                       *)
(*     |- !m K f k p Th.                                                     *)
(*          vk_admissible m K f /\                                           *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\            *)
(*          k holomorphic_on {s | Re s > &0} /\ &0 < Th /\                   *)
(*          &1 / &2 < Re p /\ Re p < &2 /\ abs(Im p) < Th /\                 *)
(*          (!u. &9 / &20 <= u /\ u <= &2                                    *)
(*               ==> ~(f(Cx u + ii * Cx Th) = Cx(&0)) /\                     *)
(*                   ~(f(Cx u - ii * Cx Th) = Cx(&0)))                       *)
(*          ==> ((\s. --(complex_derivative f s / f s) * k s / (s - p))      *)
(*               has_path_integral                                           *)
(*               Cx(&2) * Cx pi * ii *                                       *)
(*               (--(complex_derivative f p / f p) * k p -                   *)
(*                vsum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}     *)
(*                     (\z. Cx(&(vk_order f z)) * k z / (z - p))))           *)
(*              (rh_rectangle_path (&9 / &20) (&2) (--Th) Th)                *)
(*   LWK_POLE_LEFT                                                           *)
(*     |- ?C. !m K f.                                                        *)
(*          vk_admissible m K f /\                                           *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)               *)
(*          ==> !k p A N Th.                                                 *)
(*                k holomorphic_on {s | Re s > &0} /\ &9 / &20 < Re p /\     *)
(*                &0 <= A /\ &1 <= N /\ &0 <= Th /\                          *)
(*                (!t. norm(k(Cx(&9 / &20) + ii * Cx t) /                    *)
(*                          ((Cx(&9 / &20) + ii * Cx t) - p))                *)
(*                     <= A * N / (N + abs t) pow 2)                         *)
(*                ==> norm(path_integral                                     *)
(*                          (linepath(Cx(&9 / &20) + ii * Cx Th,             *)
(*                                    Cx(&9 / &20) + ii * Cx(--Th)))         *)
(*                          (\s. --(complex_derivative f s / f s) *          *)
(*                               k s / (s - p)))                             *)
(*                    <= C * A * (log K + (&m + &1) * log(N + &1))           *)
(*   LWK_POLE_EXPLICIT                                                       *)
(*     |- ?C. !m K f k p A N R.                                              *)
(*          vk_admissible m K f /\                                           *)
(*          (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\            *)
(*          k holomorphic_on {s | Re s > &0} /\                              *)
(*          &1 / &2 < Re p /\ Re p < &2 /\ &0 <= A /\ &1 <= N /\             *)
(*          (!t. norm(k(Cx(&9 / &20) + ii * Cx t) /                          *)
(*                    ((Cx(&9 / &20) + ii * Cx t) - p))                      *)
(*               <= A * N / (N + abs t) pow 2) /\                            *)
(*          (!s. &9 / &20 <= Re s /\ Re s <= &2 /\                           *)
(*               abs(Im p) + &1 <= abs(Im s)                                 *)
(*               ==> norm(k s / (s - p)) <= R / norm s pow 2)                *)
(*          ==> !d T0.                                                       *)
(*                &0 < d                                                     *)
(*                ==> ?Th. T0 <= Th /\ abs(Im p) < Th /\                     *)
(*                         norm(path_integral                                *)
(*                               (linepath(Cx(&2) + ii * Cx(--Th),           *)
(*                                         Cx(&2) + ii * Cx Th))             *)
(*                               (\s. --(complex_derivative f s / f s) *     *)
(*                                    k s / (s - p)) -                       *)
(*                              Cx(&2) * Cx pi * ii *                        *)
(*                              (--(complex_derivative f p / f p) * k p -    *)
(*                               vsum {z | f z = Cx(&0) /\ &0 < Re z /\      *)
(*                                         abs(Im z) < Th}                   *)
(*                                    (\z. Cx(&(vk_order f z)) *             *)
(*                                         k z / (z - p))))                  *)
(*                         <= C * A * (log K + (&m + &1) * log(N + &1)) + d  *)
(*                                                                           *)
(* In the three theorems f is an admissible function in the sense of         *)
(* Extras/von_koch_zeta.ml (vk_admissible m K f: f is entire,                *)
(* |f(s)| <= K (|s| + 1)^m for Re s >= 1/10, K >= 1, and |f(2 + i u)| >= 1/4 *)
(* for all real u) whose zeros in Re s > 0 have the real part 1/2, and       *)
(* vk_order f z is the order m(z) of the zero z; k is a function holomorphic *)
(* in Re s > 0, and p a point to the right of the critical line. The         *)
(* function -f'/f(s) k(s)/(s - p) has a simple pole at p with the residue    *)
(* -f'/f(p) k(p), and at a zero z of f a pole with the residue               *)
(* -m(z) k(z)/(z - p). The first theorem is the residue theorem for it on    *)
(* the boundary of the rectangle [9/20,2] x [-Th,Th] (rh_rectangle_path of   *)
(* RH/rh_rectangle.ml), if p is inside and no zero of f is on the two        *)
(* horizontal sides. The second bounds its integral over the left side, the  *)
(* segment of the line Re s = 9/20 from the height Th to the height -Th: if  *)
(* k(s)/(s - p) is at most A N / (N + |t|)^2 at the points 9/20 + i t of     *)
(* that line, then the integral is at most C A (log K + (m + 1) log(N + 1)), *)
(* and C does not depend on f, m, K, k, p, A, N or Th. The third is the      *)
(* explicit formula: if moreover k(s)/(s - p) is at most R / |s|^2 in the    *)
(* strip 9/20 <= Re s <= 2 at the heights |Im s| >= |Im p| + 1, then for     *)
(* every d > 0 and every T0 there is a height Th >= T0 above |Im p| at which *)
(* the integral over the right side, from 2 - i Th to 2 + i Th, is 2 pi i    *)
(* times the sum of the residues inside, up to                               *)
(* C A (log K + (m + 1) log(N + 1)) + d. The number R does not occur in the  *)
(* bound.                                                                    *)
(*                                                                           *)
(* The theorems of Extras/von_koch_contour.ml and Extras/von_koch_cesaro.ml  *)
(* (VK_LD_RESIDUES, VK_LD_LEFT_DECAY, and VON_KOCH_GENERAL_KERNEL made from  *)
(* them) say this of a kernel that is holomorphic in Re s > 0. A kernel with *)
(* a pole at p is what the inequality of Selberg's type needs                *)
(* (Extras/littlewood_selberg.ml): there the residue at p is the logarithmic *)
(* derivative of f at p itself, the kernel has quadratic decay at the zeros, *)
(* and the sum over the zeros is kept, to be bounded by the logarithmic      *)
(* derivative again. That inequality bounds f'/f at the distance             *)
(* 1 / log log |t| from the critical line, where the bounds of               *)
(* Extras/lindelof_hypothesis.ml lose a factor, and Littlewood's theorems    *)
(* follow from it (Extras/littlewood_critical_line.ml).                      *)
(*                                                                           *)
(* All three are statements about a function f, a kernel k, a point p and    *)
(* numbers m, K, A, N, R, Th, with the hypotheses written out, and their     *)
(* proofs use no proof of a Riemann hypothesis. The zeta function is the     *)
(* case f = Z, Z(s) = (s - 1) zeta(s), m = 2, K = 12 (VK_XI_ADMISSIBLE of    *)
(* Extras/von_koch_zeta.ml), in which the hypothesis on the zeros is the     *)
(* Riemann hypothesis, the theorem RH_MAIN_RIEMANN_HYPOTHESIS of             *)
(* RH/riemann_hypothesis.ml (VK_XI_ZERO_HALF).                               *)
(*                                                                           *)
(* The theorems that this file serves are due to J. E. Littlewood, "On the   *)
(* zeros of the Riemann zeta-function", Proceedings of the Cambridge         *)
(* Philosophical Society 22 (1924); see E. C. Titchmarsh, The theory of the  *)
(* Riemann zeta-function, chapter XIV. The formula with a kernel that has a  *)
(* pole at the point where zeta'/zeta is wanted is the device of A. Selberg  *)
(* ("On the remainder in the formula for N(T), the number of zeros of        *)
(* zeta(s) in the strip 0 < t < T", Avh. Norske Vid. Akad. Oslo, 1944), in   *)
(* the form of H. L. Montgomery and R. C. Vaughan, Multiplicative number     *)
(* theory I, chapter 13. In the books the line of integration is moved to    *)
(* the far left, over the trivial zeros, with the functional equation. Here  *)
(* the contour stays in the half-plane Re s > 0, as in the files of von      *)
(* Koch's theorem: the left side is the line Re s = 9/20, and no functional  *)
(* equation is used.                                                         *)
(*                                                                           *)
(* Notation. m(z) = vk_order f z; Th is the height of the rectangle; the     *)
(* integrand is -f'/f(s) k(s)/(s - p).                                       *)
(*                                                                           *)
(* The route.                                                                *)
(* - residue theorem (LWK_POLE_RESIDUES). As Re p > 1/2, f(p) is not 0. The  *)
(*   function ph(s) = (1 - f(s)/f(p))/(s - p), with the value -f'(p)/f(p) at *)
(*   p, is entire (LWK_POLE_FACTOR, from POLE_LEMMA_OPEN), so that k ph is a *)
(*   kernel holomorphic in Re s > 0; at a zero z of f its value is           *)
(*   k(z)/(z - p). So VK_LD_RESIDUES, with e = 0, gives the integral of      *)
(*   -f'/f k ph over the boundary as -2 pi i times the sum of the            *)
(*   m(z) k(z)/(z - p). At a point s of the boundary                         *)
(*   -f'/f(s) k(s)/(s - p) = -f'/f(s) k(s) ph(s) -                           *)
(*   k(s) f'(s)/(s - p) / f(p), and the integral of k(s) f'(s)/(s - p) over  *)
(*   the boundary is 2 pi i k(p) f'(p) by Cauchy's integral formula for the  *)
(*   function k f', which is holomorphic in the half-plane Re s > 0.         *)
(* - left side (LWK_POLE_LEFT). For l > 0 the function                       *)
(*   kl(s) = k(s) (1 - exp(l (s - p)))/(s - p) is holomorphic in             *)
(*   Re s > 0 (LWK_POLE_DAMP). On the line Re s = 9/20 the modulus of        *)
(*   exp(l (s - p)) is exp(-l a), where a = Re p - 9/20 > 0, so that kl is   *)
(*   at most twice k(s)/(s - p) there, and VK_LD_LEFT_DECAY bounds the       *)
(*   integral of -f'/f kl over the left side by                              *)
(*   2 C A (log K + (m + 1) log(N + 1)). The integrand -f'/f(s) k(s)/(s - p) *)
(*   is continuous on the left side (VK_LD_CONTINUOUS_LEFT), so at most some *)
(*   M0 there, and it differs from -f'/f kl by itself times exp(l (s - p)):  *)
(*   the two integrals differ by at most 2 Th M0 exp(-l a). This holds for   *)
(*   every l > 0, and so the bound holds for the integral itself             *)
(*   (LWK_EXP_LIMIT).                                                        *)
(* - explicit formula (LWK_POLE_EXPLICIT). At a height Th without zeros on   *)
(*   the horizontal sides the first theorem and the four sides of the        *)
(*   rectangle (VK_RECTANGLE_SIDES) give the integral over the right side as *)
(*   2 pi i times the sum of the residues minus the three other sides. The   *)
(*   left side is the second theorem. On the horizontal sides |f'/f| is at   *)
(*   most B = C1 (log K + (m + 1) log(T1 + 2))^2 at a good height Th in      *)
(*   [T1,T1 + 1] (VK_LD_GOOD_HEIGHT of Extras/von_koch_zeta.ml), and         *)
(*   k(s)/(s - p) is at most R'/Th^2 for an R' >= R, so that each of them is *)
(*   at most 2 (B + 1) R'/Th^2 (VK_LD_HORIZONTAL_EDGE). With                 *)
(*   R' = |R| + d (|T0| + |Im p| + 7), VKC_LARGE_HEIGHT gives a T1 such that *)
(*   R'/Th + 4 (B + 1) R'/Th^2 <= d for all Th >= T1; then the two           *)
(*   horizontal sides are at most d together, and R'/Th <= d says that       *)
(*   Th >= |T0| + |Im p| + 7, so that the height is beyond T0 and beyond     *)
(*   |Im p| + 1.                                                             *)
(*                                                                           *)
(* The file needs Extras/von_koch_cesaro.ml (VK_LD_LEFT_DECAY,               *)
(* VKC_LARGE_HEIGHT), Extras/von_koch_zeta.ml (vk_admissible, vk_order,      *)
(* VK_LD_GOOD_HEIGHT), Extras/von_koch_contour.ml (VK_LD_RESIDUES,           *)
(* VK_RECTANGLE_SIDES, VK_LD_HORIZONTAL_EDGE, VK_LD_CONTINUOUS_LEFT) and     *)
(* RH/rh_rectangle.ml (rh_rectangle_path, RH_RECTANGLE_PATH). Of HOL Light   *)
(* it uses POLE_LEMMA_OPEN, CAUCHY_INTEGRAL_FORMULA_CONVEX_SIMPLE,           *)
(* WINDING_NUMBER_RECTANGLE, IN_INTERVAL_CX_II and the lemmas on path        *)
(* integrals of Multivariate/cauchy.ml, and SEGMENT_COMPONENTS and           *)
(* SIDE_INTEGRAL_BOUND (Sieve/perron.ml). All of these are read by the load  *)
(* of Extras/von_koch_cesaro.ml, which reads the proof of the Riemann        *)
(* hypothesis first.                                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/von_koch_cesaro.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "RH/rh_rectangle.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Sieve/perron.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The factor that removes the pole. For an entire function f and a point p  *)
(* with f(p) not 0 the function (1 - f(s)/f(p))/(s - p), with the value      *)
(* -f'(p)/f(p) at p, is entire: it is -1/f(p) times the difference quotient  *)
(* of f at p, which is holomorphic by POLE_LEMMA_OPEN of                     *)
(* Multivariate/cauchy.ml.                                                   *)
(* ------------------------------------------------------------------------- *)

let LWK_POLE_FACTOR = prove
 (`!f p. f holomorphic_on (:complex) /\ ~(f p = Cx(&0))
         ==> (\s. if s = p then --(complex_derivative f p / f p)
                  else (Cx(&1) - f s / f p) / (s - p))
             holomorphic_on (:complex)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `(:complex)`; `p:complex`]
    POLE_LEMMA_OPEN) THEN
  ASM_REWRITE_TAC[OPEN_UNIV] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\s. --inv(f p) *
         (if s = p then complex_derivative f p else (f s - f p) / (s - p)))
    holomorphic_on (:complex)`
  MP_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:complex` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `~((f:complex->complex) p = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    UNDISCH_TAC `~((f:complex->complex) p = Cx(&0))` THEN
    UNDISCH_TAC `~(s:complex = p)` THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The residue theorem for the kernel k(s)/(s - p), on the boundary of the   *)
(* rectangle [9/20,2] x [-Th,Th] with p inside and no zero of f on the two   *)
(* horizontal sides. VK_LD_RESIDUES of Extras/von_koch_contour.ml is the     *)
(* residue theorem for (e/(s - 1) - f'/f(s)) k(s) with a kernel k that is    *)
(* holomorphic in Re s > 0, and k(s)/(s - p) is not such a kernel. Let ph be *)
(* the function of LWK_POLE_FACTOR; f(p) is not 0, as Re p > 1/2. The kernel *)
(* k ph is holomorphic in Re s > 0, and at a zero z of f its value is        *)
(* k(z)/(z - p): VK_LD_RESIDUES with e = 0 gives the integral of -f'/f k ph  *)
(* as -2 pi i times the sum of the m(z) k(z)/(z - p). The function k f' is   *)
(* holomorphic in the convex half-plane Re s > 0, and the rectangle has the  *)
(* winding number 1 about p (WINDING_NUMBER_RECTANGLE): the integral of      *)
(* k(s) f'(s)/(s - p) is 2 pi i k(p) f'(p)                                   *)
(* (CAUCHY_INTEGRAL_FORMULA_CONVEX_SIMPLE, used as in LW_POLE_CAUCHY of      *)
(* Extras/littlewood_cesaro.ml). At a point s of the boundary s is not p and *)
(* f(s) is not 0 (on the horizontal sides by the hypothesis, on the vertical *)
(* sides as Re s is not 1/2), and there                                      *)
(* -f'/f(s) k(s)/(s - p) = -f'/f(s) k(s) ph(s) - k(s) f'(s)/(s - p) / f(p).  *)
(* ------------------------------------------------------------------------- *)

let LWK_POLE_RESIDUES = prove
 (`!m K f k p Th.
         vk_admissible m K f /\
         (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
         k holomorphic_on {s | Re s > &0} /\ &0 < Th /\
         &1 / &2 < Re p /\ Re p < &2 /\ abs(Im p) < Th /\
         (!u. &9 / &20 <= u /\ u <= &2
              ==> ~(f(Cx u + ii * Cx Th) = Cx(&0)) /\
                  ~(f(Cx u - ii * Cx Th) = Cx(&0)))
         ==> ((\s. --(complex_derivative f s / f s) * k s / (s - p))
              has_path_integral
              Cx(&2) * Cx pi * ii *
              (--(complex_derivative f p / f p) * k p -
               vsum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}
                    (\z. Cx(&(vk_order f z)) * k z / (z - p))))
             (rh_rectangle_path (&9 / &20) (&2) (--Th) Th)`,
  REPEAT GEN_TAC THEN INTRO_TAC "adm zh k th p1 p2 p3 nz" THEN
  USE_THEN "adm" (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  SUBGOAL_THEN `~((f:complex->complex) p = Cx(&0))` ASSUME_TAC THENL
   [DISCH_TAC THEN USE_THEN "zh" (MP_TAC o SPEC `p:complex`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&9 / &20 < Re p /\ Re p < &2 /\ --Th < Im p /\ Im p < Th`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `ph = \s. if s = p then --(complex_derivative f p / f p)
             else (Cx(&1) - f s / f p) / (s - p)` THEN
  SUBGOAL_THEN `(ph:complex->complex) holomorphic_on (:complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ph" THEN MATCH_MP_TAC LWK_POLE_FACTOR THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\s. k s * ph s) holomorphic_on {s | Re s > &0}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[ETA_AX] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. --(complex_derivative f s / f s) * (k s * ph s))
     has_path_integral
     Cx(&2) * Cx pi * ii *
     --(vsum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < Th}
             (\z. Cx(&(vk_order f z)) * k z / (z - p))))
    (rh_rectangle_path (&9 / &20) (&2) (--Th) Th)`
  (LABEL_TAC "A1") THENL
   [MP_TAC(ISPECL [`m:num`; `K:real`; `f:complex->complex`; `&0`;
                   `\s:complex. (k:complex->complex) s * ph s`; `Th:real`]
      VK_LD_RESIDUES) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_SUB_LZERO];
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_SUB_LZERO] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      EXPAND_TAC "ph" THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO;
                      COMPLEX_MUL_LID]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&9 / &20`; `&2`; `--Th:real`; `Th:real`]
    RH_RECTANGLE_PATH) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `((\w. (k w * complex_derivative f w) / (w - p)) has_path_integral
     Cx(&2) * Cx pi * ii * (k p * complex_derivative f p))
    (rh_rectangle_path (&9 / &20) (&2) (--Th) Th)`
  (LABEL_TAC "A2") THENL
   [MP_TAC(ISPECL
     [`\w. (k:complex->complex) w * complex_derivative f w`;
      `{s | Re s > &0}`;
      `rh_rectangle_path (&9 / &20) (&2) (--Th) Th`; `p:complex`]
     CAUCHY_INTEGRAL_FORMULA_CONVEX_SIMPLE) THEN
    ASM_REWRITE_TAC[CONVEX_HALFSPACE_RE_GT] THEN
    SIMP_TAC[INTERIOR_OPEN; OPEN_HALFSPACE_RE_GT] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[ETA_AX] THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
        REWRITE_TAC[SUBSET_UNIV] THEN
        MATCH_MP_TAC HOLOMORPHIC_COMPLEX_DERIVATIVE THEN
        ASM_REWRITE_TAC[OPEN_UNIV];
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
         `(P:complex->bool) SUBSET s DIFF t
          ==> s SUBSET u /\ z IN t ==> P SUBSET u DELETE z`)) THEN
        REWRITE_TAC[IN_INTERVAL_CX_II; SUBSET; IN_ELIM_THM] THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
      ASM_SIMP_TAC[rh_rectangle_path; WINDING_NUMBER_RECTANGLE;
                   COMPLEX_MUL_LID]];
    ALL_TAC] THEN
  USE_THEN "A2" (MP_TAC o SPEC `inv((f:complex->complex) p)` o
    MATCH_MP HAS_PATH_INTEGRAL_COMPLEX_LMUL) THEN
  USE_THEN "A1" MP_TAC THEN REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_PATH_INTEGRAL_SUB) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    SPEC `\s. --(complex_derivative f s / f s) * k s / (s - p)` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] HAS_PATH_INTEGRAL_EQ)) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:complex` o MATCH_MP (SET_RULE
     `(P:complex->bool) SUBSET s ==> !x:complex. x IN P ==> x IN s`)) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_DIFF; IN_INTERVAL_CX_II] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(x:complex = p)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~((f:complex->complex) x = Cx(&0))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `Re x = &1 / &2` ASSUME_TAC THENL
       [USE_THEN "zh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `x = Cx(Re x) + ii * Cx Th \/ x = Cx(Re x) - ii * Cx Th`
      MP_TAC THENL
       [REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_SUB; IM_SUB; RE_CX; IM_CX;
                    RE_MUL_II; IM_MUL_II] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      USE_THEN "nz" (MP_TAC o SPEC `Re x`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "ph" THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((f:complex->complex) x = Cx(&0))` THEN
    UNDISCH_TAC `~((f:complex->complex) p = Cx(&0))` THEN
    UNDISCH_TAC `~(x:complex = p)` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `~((f:complex->complex) p = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* A bound that holds up to m exp(-l a) for every l > 0 holds: if a > 0 and  *)
(* x <= y + m exp(-l a) for all l > 0, then x <= y. For if y < x, let        *)
(* t = (|m| + 1)/(x - y) and l = t/a; then m exp(-t) <= |m|/t < x - y, as    *)
(* exp(-t) < 1/t (REAL_EXP_LE_X).                                            *)
(* ------------------------------------------------------------------------- *)

let LWK_EXP_LIMIT = prove
 (`!x y m a. &0 < a /\ (!l. &0 < l ==> x <= y + m * exp(--(l * a)))
             ==> x <= y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ABBREV_TAC `t = (abs m + &1) / (x - y)` THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(t:real) / a`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_DIV_RMUL; REAL_LT_IMP_NZ] THEN
  REWRITE_TAC[REAL_NOT_LE] THEN
  MATCH_MP_TAC(REAL_ARITH `(m:real) * e < x - y ==> y + m * e < x`) THEN
  TRANS_TAC REAL_LET_TRANS `abs m * exp(--t)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--t) < inv t` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_NEG] THEN MATCH_MP_TAC REAL_LT_INV2 THEN
    ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `t:real` REAL_EXP_LE_X) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LET_TRANS `abs m * inv t` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  EXPAND_TAC "t" THEN REWRITE_TAC[REAL_INV_DIV] THEN
  SUBGOAL_THEN `&0 < x - y` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `m:real` REAL_ABS_POS) THEN
  SPEC_TAC(`x - y:real`,`d:real`) THEN SPEC_TAC(`abs m`,`am:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `am * d / (am + &1) = d * (am / (am + &1))` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_ARITH `&0 <= am ==> &0 < am + &1`] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The damped kernel. For a real number l the function                       *)
(* k(s) (1 - exp(l (s - p)))/(s - p) is holomorphic in Re s > 0. It is       *)
(* written with the difference quotient of exp(l (s - p)) at p, as           *)
(* POLE_LEMMA_OPEN gives it; the value at p is of no importance.             *)
(* ------------------------------------------------------------------------- *)

let LWK_POLE_DAMP = prove
 (`!k p l. k holomorphic_on {s | Re s > &0}
           ==> (\s. k s *
                    --(if s = p
                       then complex_derivative (\s. cexp(Cx l * (s - p))) p
                       else (cexp(Cx l * (s - p)) - cexp(Cx l * (p - p))) /
                            (s - p)))
               holomorphic_on {s | Re s > &0}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_NEG THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
  REWRITE_TAC[SUBSET_UNIV] THEN
  MP_TAC(ISPECL [`\s. cexp(Cx l * (s - p))`; `(:complex)`; `p:complex`]
    POLE_LEMMA_OPEN) THEN
  REWRITE_TAC[OPEN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE THEN
  SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID;
           HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_CEXP]);;

(* ------------------------------------------------------------------------- *)
(* The left side for the kernel k(s)/(s - p), where Re p > 9/20.             *)
(* VK_LD_LEFT_DECAY of Extras/von_koch_cesaro.ml bounds the integral of      *)
(* (e/(s - 1) - f'/f(s)) k(s) over the segment of the line Re s = 9/20 from  *)
(* the height Th to the height -Th by C A (log K + (m + 1) log(N + 1)), if k *)
(* is holomorphic in Re s > 0 and at most A N / (N + |t|)^2 at the points    *)
(* 9/20 + i t. It is used with e = 0 for the damped kernel kl of             *)
(* LWK_POLE_DAMP, for every l > 0: on that line                              *)
(* kl(s) = k(s)/(s - p) (1 - exp(l (s - p))) and the modulus of              *)
(* exp(l (s - p)) is exp(-l a) <= 1, where a = Re p - 9/20 > 0, so that kl   *)
(* has the bound with 2 A. The function G(s) = -f'/f(s) k(s) is continuous   *)
(* on the segment (VK_LD_CONTINUOUS_LEFT), and s is not p there:             *)
(* G(s)/(s - p) is continuous on the segment and so at most some M0 in       *)
(* modulus. As G(s)/(s - p) - G(s) kl(s) = G(s)/(s - p) exp(l (s - p)), the  *)
(* integrals of G(s)/(s - p) and of G kl differ by at most M0 exp(-l a)      *)
(* times the length of the segment (SIDE_INTEGRAL_BOUND of Sieve/perron.ml). *)
(* So the integral of G(s)/(s - p) is at most                                *)
(* 2 |C| A (log K + (m + 1) log(N + 1)) up to a multiple of exp(-l a), for   *)
(* every l > 0, and LWK_EXP_LIMIT gives the bound. The constant is 2 |C|.    *)
(* ------------------------------------------------------------------------- *)

let LWK_POLE_LEFT = prove
 (`?C. !m K f.
         vk_admissible m K f /\
         (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
         ==> !k p A N Th.
               k holomorphic_on {s | Re s > &0} /\ &9 / &20 < Re p /\
               &0 <= A /\ &1 <= N /\ &0 <= Th /\
               (!t. norm(k(Cx(&9 / &20) + ii * Cx t) /
                         ((Cx(&9 / &20) + ii * Cx t) - p))
                    <= A * N / (N + abs t) pow 2)
               ==> norm(path_integral
                         (linepath(Cx(&9 / &20) + ii * Cx Th,
                                   Cx(&9 / &20) + ii * Cx(--Th)))
                         (\s. --(complex_derivative f s / f s) *
                              k s / (s - p)))
                   <= C * A * (log K + (&m + &1) * log(N + &1))`,
  X_CHOOSE_TAC `C0:real` VK_LD_LEFT_DECAY THEN
  EXISTS_TAC `&2 * abs C0` THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `K:real`; `f:complex->complex`] THEN
  INTRO_TAC "adm zh" THEN
  MAP_EVERY X_GEN_TAC
   [`k:complex->complex`; `p:complex`; `A:real`; `N:real`; `Th:real`] THEN
  INTRO_TAC "k p a n th kb" THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`; `&0`]) THEN
  ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_POS] THEN
  DISCH_THEN(LABEL_TAC "decay") THEN
  USE_THEN "adm" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [vk_admissible]) THEN
  ABBREV_TAC `L = log K + (&m + &1) * log(N + &1)` THEN
  SUBGOAL_THEN `&0 <= L` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC `a = Re p - &9 / &20` THEN
  SUBGOAL_THEN `&0 < a` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `P = Cx(&9 / &20) + ii * Cx Th` THEN
  ABBREV_TAC `Q = Cx(&9 / &20) + ii * Cx(--Th)` THEN
  SUBGOAL_THEN `Re P = &9 / &20 /\ Re Q = &9 / &20` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "Q"] THEN
    REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. s IN segment[P,Q] ==> Re s = &9 / &20 /\ ~(s = p)`
  (LABEL_TAC "seg") THENL
   [X_GEN_TAC `s:complex` THEN
    DISCH_THEN(MP_TAC o MATCH_MP SEGMENT_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `Re s = &9 / &20` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `G = \s. (Cx(&0) / (s - Cx(&1)) - complex_derivative f s / f s) * k s` THEN
  SUBGOAL_THEN `(G:complex->complex) continuous_on segment[P,Q]`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN MATCH_MP_TAC VK_LD_CONTINUOUS_LEFT THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\s. --(complex_derivative f s / f s) * k s / (s - p)) =
    (\s. G s / (s - p))`
  SUBST1_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_SUB_LZERO;
                COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\s. G s / (s - p)) continuous_on segment[P,Q]`
  (LABEL_TAC "Tc") THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN
    ASM_REWRITE_TAC[ETA_AX; COMPLEX_SUB_0] THEN
    SIMP_TAC[CONTINUOUS_ON_SUB; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?M0. &0 < M0 /\ !s. s IN segment[P,Q] ==> norm(G s / (s - p)) <= M0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\s:complex. G s / (s - p)`; `segment[P:complex,Q]`]
      COMPACT_CONTINUOUS_IMAGE) THEN
    ASM_REWRITE_TAC[COMPACT_SEGMENT] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC LWK_EXP_LIMIT THEN
  MAP_EVERY EXISTS_TAC [`M0 * norm(Q - P:complex)`; `a:real`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:real` THEN DISCH_TAC THEN
  ABBREV_TAC
   `kl = \s. k s *
             --(if s = p
                then complex_derivative (\s. cexp(Cx l * (s - p))) p
                else (cexp(Cx l * (s - p)) - cexp(Cx l * (p - p))) /
                     (s - p))` THEN
  SUBGOAL_THEN `(kl:complex->complex) holomorphic_on {s | Re s > &0}`
  ASSUME_TAC THENL
   [EXPAND_TAC "kl" THEN MATCH_MP_TAC LWK_POLE_DAMP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. Re s = &9 / &20
        ==> kl s = k s / (s - p) * (Cx(&1) - cexp(Cx l * (s - p))) /\
            norm(cexp(Cx l * (s - p))) = exp(--(l * a))`
  (LABEL_TAC "kl") THENL
   [X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(s:complex = p)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "kl" THEN
      ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_RZERO; CEXP_0] THEN
      UNDISCH_TAC `~(s:complex = p)` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[NORM_CEXP; RE_MUL_CX; RE_SUB] THEN AP_TERM_TAC THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "a" THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "decay" (MP_TAC o SPECL
   [`kl:complex->complex`; `&2 * A`; `N:real`; `Th:real`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN
    USE_THEN "kl" (MP_TAC o SPEC `Cx(&9 / &20) + ii * Cx t`) THEN
    REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0; REAL_ADD_RID] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `&2 * x = x * &2`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(a:complex) = &1 /\ norm(e:complex) <= &1
      ==> norm(a - e) <= &2`) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> --x <= &0`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "damped") THEN
  SUBGOAL_THEN
   `(\s. (Cx(&0) / (s - Cx(&1)) - complex_derivative f s / f s) * kl s)
    path_integrable_on linepath(P,Q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
    MATCH_MP_TAC VK_LD_CONTINUOUS_LEFT THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `K:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\s. G s / (s - p)) path_integrable_on linepath(P,Q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_LINEPATH THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(path_integral (linepath(P,Q)) (\s. G s / (s - p)) -
         path_integral (linepath(P,Q))
          (\s. (Cx(&0) / (s - Cx(&1)) - complex_derivative f s / f s) * kl s))
    <= (M0 * norm(Q - P:complex)) * exp(--(l * a))`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM PATH_INTEGRAL_SUB] THEN
    MATCH_MP_TAC SIDE_INTEGRAL_BOUND THEN
    EXISTS_TAC `M0 * exp(--(l * a))` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC PATH_INTEGRABLE_SUB THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_EXP_POS_LE; REAL_LT_IMP_LE];
      X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
      USE_THEN "seg" (MP_TAC o SPEC `s:complex`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "kl" (MP_TAC o SPEC `s:complex`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `G s / (s - p) -
        (Cx(&0) / (s - Cx(&1)) - complex_derivative f s / f s) *
        k s / (s - p) * (Cx(&1) - cexp(Cx l * (s - p))) =
        G s / (s - p) * cexp(Cx l * (s - p))`
      SUBST1_TAC THENL
       [EXPAND_TAC "G" THEN REWRITE_TAC[complex_div] THEN
        CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_EXP_POS_LE];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "damped" MP_TAC THEN
  SUBGOAL_THEN `C0 * (&2 * A) * L <= (&2 * abs C0) * A * L` MP_TAC THENL
   [REWRITE_TAC[REAL_ARITH `C0 * (&2 * A) * L = (&2 * C0) * A * L`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_ACCEPT_TAC(NORM_ARITH
   `(x1:real) <= y1
    ==> norm(b:complex) <= x1
        ==> norm(a - b) <= z ==> norm a <= y1 + z`));;

(* ------------------------------------------------------------------------- *)
(* The explicit formula for the kernel k(s)/(s - p), at large good heights,  *)
(* with the sum over the zeros kept. The proof is the assembly of            *)
(* VON_KOCH_GENERAL_KERNEL of Extras/von_koch_cesaro.ml, with                *)
(* LWK_POLE_RESIDUES and LWK_POLE_LEFT in the places of VK_LD_RESIDUES and   *)
(* VK_LD_LEFT_DECAY, and without the bound for the sum over the zeros. Let   *)
(* R' = |R| + d (|T0| + |Im p| + 7). VKC_LARGE_HEIGHT gives a T1 >= 6 with   *)
(* R'/Th + 4 (B + 1) R'/Th^2 <= d for all Th >= T1, where                    *)
(* B = C1 (log K + (m + 1) log(T1 + 2))^2 and C1 is the constant of          *)
(* VK_LD_GOOD_HEIGHT of Extras/von_koch_zeta.ml; that lemma gives a height   *)
(* Th in [T1,T1 + 1] with no zero of f on the two horizontal sides of the    *)
(* rectangle [9/20,2] x [-Th,Th] and |f'/f| <= B there. As R'/Th <= d, the   *)
(* height Th is at least |T0| + |Im p| + 7. So Th >= T0, the point p is      *)
(* inside the rectangle, and on the horizontal sides, where                  *)
(* |Im s| = Th >= |Im p| + 1 and |s| >= Th, the hypothesis on the strip      *)
(* gives |k(s)/(s - p)| <= R/|s|^2 <= R'/Th^2. By LWK_POLE_RESIDUES and      *)
(* VK_RECTANGLE_SIDES the integral over the right side is 2 pi i times the   *)
(* sum of the residues minus the integrals over the lower, the upper and the *)
(* left side. The lower and the upper side are at most 2 (B + 1) R'/Th^2     *)
(* each (VK_LD_HORIZONTAL_EDGE of Extras/von_koch_contour.ml, with e = 0),   *)
(* together at most d; the left side is LWK_POLE_LEFT. The constant is the   *)
(* absolute value of the constant of LWK_POLE_LEFT.                          *)
(* ------------------------------------------------------------------------- *)

let LWK_POLE_EXPLICIT = prove
 (`?C. !m K f k p A N R.
         vk_admissible m K f /\
         (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2) /\
         k holomorphic_on {s | Re s > &0} /\
         &1 / &2 < Re p /\ Re p < &2 /\ &0 <= A /\ &1 <= N /\
         (!t. norm(k(Cx(&9 / &20) + ii * Cx t) /
                   ((Cx(&9 / &20) + ii * Cx t) - p))
              <= A * N / (N + abs t) pow 2) /\
         (!s. &9 / &20 <= Re s /\ Re s <= &2 /\ abs(Im p) + &1 <= abs(Im s)
              ==> norm(k s / (s - p)) <= R / norm s pow 2)
         ==> !d T0. &0 < d
                    ==> ?Th. T0 <= Th /\ abs(Im p) < Th /\
                             norm(path_integral
                                   (linepath(Cx(&2) + ii * Cx(--Th),
                                             Cx(&2) + ii * Cx Th))
                                   (\s. --(complex_derivative f s / f s) *
                                        k s / (s - p)) -
                                  Cx(&2) * Cx pi * ii *
                                  (--(complex_derivative f p / f p) * k p -
                                   vsum {z | f z = Cx(&0) /\ &0 < Re z /\
                                             abs(Im z) < Th}
                                        (\z. Cx(&(vk_order f z)) *
                                             k z / (z - p))))
                             <= C * A * (log K + (&m + &1) * log(N + &1)) + d`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "good") VK_LD_GOOD_HEIGHT THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "left") LWK_POLE_LEFT THEN
  EXISTS_TAC `abs C2` THEN REPEAT GEN_TAC THEN
  INTRO_TAC "adm zer holo p1 p2 A N line strip" THEN
  MAP_EVERY X_GEN_TAC [`d:real`; `T0:real`] THEN DISCH_TAC THEN
  USE_THEN "adm" (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  ABBREV_TAC `c = &m + &1` THEN
  ABBREV_TAC `L = log K + c * log(N + &1)` THEN
  SUBGOAL_THEN `&1 <= c /\ &0 <= L` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["L"; "c"] THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC `R' = abs R + d * (abs T0 + abs(Im p) + &7)` THEN
  SUBGOAL_THEN `&0 <= R' /\ R <= R' /\ d * (abs T0 + abs(Im p) + &7) <= R'`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R'" THEN
    SUBGOAL_THEN `&0 <= d * (abs T0 + abs(Im p) + &7)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`C1:real`; `c:real`; `K:real`; `R':real`; `d:real`]
    VKC_LARGE_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `T1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "height"))) THEN
  REMOVE_THEN "good" (MP_TAC o SPECL
   [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `T1:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Th:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&2 <= Th /\ &6 <= Th /\ &0 < Th /\ &0 <= Th`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `B = C1 * (log K + c * log(T1 + &2)) pow 2` THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `&2`) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MESON_TAC[NORM_POS_LE; REAL_LE_TRANS];
    ALL_TAC] THEN
  REMOVE_THEN "height" (MP_TAC o SPEC `Th:real`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= R' / Th pow 2 /\ &0 <= R' / Th` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 * (B + &1) * R' / Th pow 2 <= d /\ R' / Th <= d`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= &4 * (B + &1) * R' / Th pow 2` MP_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs T0 + abs(Im p) + &7 <= Th` ASSUME_TAC THENL
   [SUBGOAL_THEN `d * (abs T0 + abs(Im p) + &7) <= d * Th` MP_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `R':real` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `R' / Th <= d` THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ];
      ASM_SIMP_TAC[REAL_LE_LMUL_EQ]];
    ALL_TAC] THEN
  EXISTS_TAC `Th:real` THEN
  REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  ABBREV_TAC
   `TT = \s. --(complex_derivative f s / f s) * k s / (s - p)` THEN
  SUBGOAL_THEN
   `TT = \s. (Cx(&0) / (s - Cx(&1)) - complex_derivative f s / f s) *
             k s / (s - p)`
  (LABEL_TAC "TT") THENL
   [EXPAND_TAC "TT" THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_SUB_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. &9 / &20 <= Re s /\ Re s <= &2 /\ abs(Im s) = Th
        ==> norm((k:complex->complex) s / (s - p)) <= R' / Th pow 2`
  (LABEL_TAC "hor") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `R / norm(s:complex) pow 2` THEN CONJ_TAC THENL
     [USE_THEN "strip" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `R' / norm(s:complex) pow 2` THEN CONJ_TAC THENL
     [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_POW_LE THEN
      REWRITE_TAC[NORM_POS_LE];
      ALL_TAC] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_SIMP_TAC[REAL_POW_LT] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    MP_TAC(SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `K:real`; `f:complex->complex`; `k:complex->complex`;
    `p:complex`; `Th:real`] LWK_POLE_RESIDUES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `u:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP VK_RECTANGLE_SIDES) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(NORM_ARITH
   `!y. norm ib <= &2 * y /\ norm it <= &2 * y /\ &4 * y <= d /\ norm il <= z
        ==> norm(ir - (ib + ir + it + il):complex) <= z + d`) THEN
  EXISTS_TAC `(B + &1) * R' / Th pow 2` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`f:complex->complex`; `&0`; `\s. (k:complex->complex) s / (s - p)`;
      `Th:real`; `B:real`; `(R':real) / Th pow 2`; `--Th:real`;
      `&9 / &20`; `&2`] VK_LD_HORIZONTAL_EDGE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_POS] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `u:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CX_NEG; COMPLEX_MUL_RNEG; GSYM complex_sub] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hor" MATCH_MP_TAC THEN
    REWRITE_TAC[RE_ADD; RE_SUB; IM_ADD; IM_SUB; RE_CX; IM_CX; RE_MUL_II;
                IM_MUL_II] THEN
    ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL
     [`f:complex->complex`; `&0`; `\s. (k:complex->complex) s / (s - p)`;
      `Th:real`; `B:real`; `(R':real) / Th pow 2`; `Th:real`;
      `&2`; `&9 / &20`] VK_LD_HORIZONTAL_EDGE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_POS] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `u:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hor" MATCH_MP_TAC THEN
    REWRITE_TAC[RE_ADD; RE_SUB; IM_ADD; IM_SUB; RE_CX; IM_CX; RE_MUL_II;
                IM_MUL_II] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    REMOVE_THEN "left" (MP_TAC o SPECL
     [`m:num`; `K:real`; `f:complex->complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`k:complex->complex`; `p:complex`; `A:real`; `N:real`; `Th:real`]) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `(a:real) <= b ==> n <= a ==> n <= b`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]]);;

prioritize_real();;
prioritize_num();;
