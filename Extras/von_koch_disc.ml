(* ========================================================================= *)
(* Holomorphic functions on a disc: the Borel-Caratheodory theorem, the      *)
(* factorization by Blaschke factors with Jensen's inequality for the number *)
(* of zeros, and the local formula for the logarithmic derivative.           *)
(*                                                                           *)
(* This is the function theory that the proof of von Koch's theorem          *)
(* (Extras/von_koch.ml) needs for the zeta function near the critical line;  *)
(* Extras/von_koch_zeta.ml applies it there. The file has no number theory   *)
(* in it. The theorems are the lemmas of section 6.1 of H. L. Montgomery and *)
(* R. C. Vaughan, Multiplicative Number Theory I (compare section 3.9 of     *)
(* E. C. Titchmarsh, The Theory of the Riemann Zeta-function), with explicit *)
(* constants.                                                                *)
(*                                                                           *)
(*   BOREL_CARATHEODORY                                                      *)
(*     |- !f R A z. &0 < R /\ f holomorphic_on ball(Cx(&0),R) /\             *)
(*                  f(Cx(&0)) = Cx(&0) /\                                    *)
(*                  (!w. w IN ball(Cx(&0),R) ==> Re(f w) <= A) /\            *)
(*                  norm z < R                                               *)
(*                  ==> norm(f z) <= &2 * A * norm z / (R - norm z)          *)
(*   BOREL_CARATHEODORY_DERIVATIVE                                           *)
(*     |- !f R A r z. &0 < r /\ r < R /\ f holomorphic_on ball(Cx(&0),R) /\  *)
(*                    f(Cx(&0)) = Cx(&0) /\                                  *)
(*                    (!w. w IN ball(Cx(&0),R) ==> Re(f w) <= A) /\          *)
(*                    norm z <= r                                            *)
(*                    ==> norm(complex_derivative f z)                       *)
(*                        <= &8 * A * R / (R - r) pow 2                      *)
(*                                                                           *)
(* If f is holomorphic on the disc |z| < R with f(0) = 0 and Re f <= A       *)
(* there, then |f(z)| <= 2 A |z| / (R - |z|) in the disc, and                *)
(* |f'(z)| <= 8 A R / (R - r)^2 for |z| <= r < R: an upper bound for the     *)
(* real part alone bounds the function and its derivative.                   *)
(*                                                                           *)
(*   HOLOMORPHIC_BLASCHKE_FACTORIZATION                                      *)
(*     |- !f s M R.                                                          *)
(*          open s /\ cball(Cx(&0),&1) SUBSET s /\ f holomorphic_on s /\     *)
(*          ~(f(Cx(&0)) = Cx(&0)) /\                                         *)
(*          (!z. norm z = &1 ==> norm(f z) <= M * norm(f(Cx(&0)))) /\        *)
(*          &0 < R /\ R < &1                                                 *)
(*          ==> ?n w g.                                                      *)
(*                (!i. 1 <= i /\ i <= n ==> norm(w i) <= R) /\               *)
(*                inv R pow n <= M /\                                        *)
(*                g holomorphic_on (s INTER ball(Cx(&0),inv R)) /\           *)
(*                (!z. z IN s INTER ball(Cx(&0),inv R)                       *)
(*                     ==> f z = cproduct(1..n)                              *)
(*                                (\i. moebius_function (&0) (w i) z) *      *)
(*                               g z) /\                                     *)
(*                (!z. norm z <= R ==> ~(g z = Cx(&0))) /\                   *)
(*                (!z. norm z <= &1 ==> norm(g z) <= M * norm(f(Cx(&0)))) /\ *)
(*                norm(f(Cx(&0))) <= norm(g(Cx(&0)))                         *)
(*                                                                           *)
(* Let f be holomorphic on an open set that contains the closed unit disc,   *)
(* f(0) <> 0, |f| <= M |f(0)| on the unit circle, and 0 < R < 1. Then        *)
(* f = b_1 ... b_n g, where b_i(z) = (z - w_i) / (1 - cnj(w_i) z) is the     *)
(* Blaschke factor of a point w_i with |w_i| <= R (it is                     *)
(* moebius_function (&0) (w i) of Multivariate/cauchy.ml) and g is           *)
(* holomorphic, without zeros in the disc |z| <= R and bounded by M |f(0)|   *)
(* on the unit disc. So w_1, ..., w_n are the zeros of f in |z| <= R, each   *)
(* as often as its order, and their number satisfies (1/R)^n <= M: this is   *)
(* Jensen's inequality (the formula of Jensen is not needed for it). The     *)
(* factors have their poles at the points 1 / cnj(w_i), outside the disc     *)
(* |z| < 1/R, which is why the factorization is stated on the part of s in   *)
(* that disc.                                                                *)
(*                                                                           *)
(*   LOG_DERIVATIVE_LOCAL                                                    *)
(*     |- !f s M r R.                                                        *)
(*          open s /\ cball(Cx(&0),&1) SUBSET s /\ f holomorphic_on s /\     *)
(*          ~(f(Cx(&0)) = Cx(&0)) /\                                         *)
(*          (!z. norm z = &1 ==> norm(f z) <= M * norm(f(Cx(&0)))) /\        *)
(*          &0 < r /\ r < R /\ R < &1                                        *)
(*          ==> ?n w.                                                        *)
(*                (!i. 1 <= i /\ i <= n                                      *)
(*                     ==> norm(w i) <= R /\ f(w i) = Cx(&0)) /\             *)
(*                &n * log(inv R) <= log M /\                                *)
(*                (!z. norm z <= R /\ f z = Cx(&0)                           *)
(*                     ==> ?i. 1 <= i /\ i <= n /\ w i = z) /\               *)
(*                (!z. norm z <= r /\ ~(f z = Cx(&0))                        *)
(*                     ==> norm(complex_derivative f z / f z -               *)
(*                              vsum(1..n) (\i. inv(z - w i)))               *)
(*                         <= (&8 / (R - r) pow 2 +                          *)
(*                             inv((&1 - R) * log(inv R))) * log M) /\       *)
(*                (!p. norm p <= r                                           *)
(*                     ==> ((\z. (z - p) * complex_derivative f z / f z) --> *)
(*                          Cx(&(CARD {i | 1 <= i /\ i <= n /\ w i = p})))   *)
(*                         (at p))                                           *)
(*                                                                           *)
(* With f and M as before and 0 < r < R < 1 there is a list w_1, ..., w_n of *)
(* zeros of f in the disc |z| <= R that contains every zero of f in that     *)
(* disc, with n log(1/R) <= log M, such that for |z| <= r, f(z) <> 0,        *)
(*                                                                           *)
(*     | f'(z)/f(z) - sum 1/(z - w_i) |                                      *)
(*       <= (8 / (R - r)^2 + 1 / ((1 - R) log(1/R))) log M.                  *)
(*                                                                           *)
(* The last clause says that for |p| <= r the number of the i with w_i = p   *)
(* is the order of f at p, in the form of a residue: (z - p) f'(z)/f(z)      *)
(* tends to that number as z tends to p.                                     *)
(*                                                                           *)
(*   LOG_DERIVATIVE_LOCAL_DISC                                               *)
(*     |- !f a d M r R.                                                      *)
(*          f holomorphic_on (:complex) /\ &0 < d /\ ~(f a = Cx(&0)) /\      *)
(*          (!z. norm(z - a) = d ==> norm(f z) <= M * norm(f a)) /\          *)
(*          &0 < r /\ r < R /\ R < &1                                        *)
(*          ==> ?n w.                                                        *)
(*                (!i. 1 <= i /\ i <= n                                      *)
(*                     ==> norm(w i - a) <= R * d /\ f(w i) = Cx(&0)) /\     *)
(*                &n * log(inv R) <= log M /\                                *)
(*                (!z. norm(z - a) <= R * d /\ f z = Cx(&0)                  *)
(*                     ==> ?i. 1 <= i /\ i <= n /\ w i = z) /\               *)
(*                (!z. norm(z - a) <= r * d /\ ~(f z = Cx(&0))               *)
(*                     ==> norm(complex_derivative f z / f z -               *)
(*                              vsum(1..n) (\i. inv(z - w i)))               *)
(*                         <= (&8 / (R - r) pow 2 +                          *)
(*                             inv((&1 - R) * log(inv R))) * log M / d) /\   *)
(*                (!p. norm(p - a) <= r * d                                  *)
(*                     ==> ((\z. (z - p) * complex_derivative f z / f z) --> *)
(*                          Cx(&(CARD {i | 1 <= i /\ i <= n /\ w i = p})))   *)
(*                         (at p))                                           *)
(*                                                                           *)
(* The same formula on the disc of radius d about a point a, for an entire   *)
(* function f with f(a) <> 0 and |f| <= M |f(a)| on the circle |z - a| = d:  *)
(* the list has the zeros of f in the disc |z - a| <= R d, the formula       *)
(* holds in the disc |z - a| <= r d, and its bound is the bound above        *)
(* divided by d. Extras/von_koch_zeta.ml applies the formula in this form.   *)
(*                                                                           *)
(* The route.                                                                *)
(* - Borel-Caratheodory. If Re u < A and 0 < A, then |u| < |2 A - u|         *)
(*   (VK_BOREL_CARATHEODORY_NORM). So if Re f < A on the disc, the function  *)
(*   w |-> f(R w) / (2 A - f(R w)) maps the unit disc into itself and 0 to   *)
(*   0, and by Schwarz's lemma (SCHWARZ_LEMMA) its modulus is at most |w|:   *)
(*   this is |f(z)| (R - |z|) <= 2 A |z| (VK_BOREL_CARATHEODORY_STRICT). If  *)
(*   only Re f <= A, this holds with A + e for every e > 0, hence with A.    *)
(*   For the derivative, the theorem bounds f by 4 A R / (R - r) on the      *)
(*   circle of radius (R - r) / 2 about a point z with |z| <= r, and         *)
(*   Cauchy's inequality (CAUCHY_INEQUALITY) divides by the radius.          *)
(* - The factorization. Call a stage a representation f = b_1 ... b_n g on   *)
(*   u = s INTER ball(0,1/R) with |w_i| <= R and g holomorphic on u (the     *)
(*   denominator 1 - cnj w z does not vanish where |w| |z| < 1,              *)
(*   VK_MOEBIUS_DENOMINATOR). A Blaschke factor has modulus 1 on the unit    *)
(*   circle (VK_MOEBIUS_NORM_CIRCLE, VK_BLASCHKE_NORM_CIRCLE), so there      *)
(*   |g| = |f| <= M |f(0)|, and by the maximum principle                     *)
(*   (MAXIMUM_MODULUS_FRONTIER) this bound holds for g on the closed unit    *)
(*   disc. At 0 the factors have the moduli |w_i| <= R                       *)
(*   (VK_BLASCHKE_NORM_ZERO), so |f(0)| <= R^n |g(0)| <= R^n M |f(0)|, that  *)
(*   is (1/R)^n <= M (VK_BLASCHKE_STAGE). Hence the numbers n of the stages  *)
(*   are bounded.                                                            *)
(*   There is a stage with n = 0 (g = f), and a stage whose g has a zero p   *)
(*   with |p| <= R gives a stage with n + 1 factors: g(z) = (z - p) q(z)     *)
(*   with q holomorphic on u (POLE_THEOREM_OPEN_0), the new factor is b_p    *)
(*   and the new g is (1 - cnj p z) q(z) (VK_BLASCHKE_PEEL). So in a stage   *)
(*   with the largest n the function g has no zero in |z| <= R.              *)
(* - The local formula. Take the factorization. At a point z of the disc     *)
(*   |z| < R that is none of the w_i                                         *)
(*       f'/f = sum 1/(z - w_i) + sum cnj(w_i) / (1 - cnj(w_i) z) + g'/g     *)
(*   (VK_BLASCHKE_LOG_DERIVATIVE: the logarithmic derivative of a finite     *)
(*   product, VK_CPRODUCT_LOG_DERIVATIVE, of a Blaschke factor,              *)
(*   VK_MOEBIUS_LOG_DERIVATIVE, and of a product of two functions,           *)
(*   VK_LOG_DERIVATIVE_MUL). Each term of the second sum is at most          *)
(*   1 / (1 - R) in modulus (VK_MOEBIUS_REFLECTED_BOUND), and                *)
(*   n <= log M / log(1/R) by Jensen's inequality. For the last term: g has  *)
(*   no zero in the disc |z| < R and |g| <= M |f(0)| <= M |g(0)| there, so   *)
(*   g = exp h with h holomorphic on that disc                               *)
(*   (CONTRACTIBLE_IMP_HOLOMORPHIC_LOG); h - h(0) is 0 at 0 and its real     *)
(*   part log |g / g(0)| is at most log M, and g'/g = h'. So                 *)
(*   |g'/g| <= 8 R log M / (R - r)^2 for |z| <= r by the theorem of Borel    *)
(*   and Caratheodory for the derivative (VK_ZERO_FREE_LOG_DERIVATIVE).      *)
(*   For the last clause: the second sum and g'/g are holomorphic on         *)
(*   |z| < R, hence continuous at p, and (z - p) / (z - w_i) tends at p to   *)
(*   1 if w_i = p and to 0 otherwise (VK_SIMPLE_POLES_LIMIT).                *)
(* - The formula on the disc of radius d about a (LOG_DERIVATIVE_LOCAL_DISC) *)
(*   is LOG_DERIVATIVE_LOCAL for the function g(u) = f(a + d u), whose       *)
(*   derivative is d f'(a + d u) (COMPLEX_DIFF_CHAIN_AT). If w_1, ..., w_n   *)
(*   is the list for g, the list for f is a + d w_1, ..., a + d w_n, and     *)
(*   for z = a + d u                                                         *)
(*       f'(z)/f(z) - sum 1/(z - (a + d w_i))                                *)
(*         = (g'(u)/g(u) - sum 1/(u - w_i)) / d.                             *)
(*   The limit at p is the limit for g at (p - a) / d, composed with the     *)
(*   map z |-> (z - a) / d (LIM_COMPOSE_AT).                                 *)
(*                                                                           *)
(* The file needs Multivariate/cauchy.ml of HOL Light and what that file     *)
(* loads. It uses SCHWARZ_LEMMA, CAUCHY_INEQUALITY,                          *)
(* MAXIMUM_MODULUS_FRONTIER, POLE_THEOREM_OPEN_0 and the Blaschke factor     *)
(* moebius_function of Multivariate/cauchy.ml,                               *)
(* CONTRACTIBLE_IMP_HOLOMORPHIC_LOG of Multivariate/moretop.ml, the          *)
(* derivatives and holomorphic functions of Multivariate/canal.ml, the       *)
(* finite products of complex numbers (cproduct) of                          *)
(* Multivariate/complex_algebra.ml, the limits of Multivariate/topology.ml,  *)
(* and the complex exponential and the real logarithm of                     *)
(* Multivariate/transcendentals.ml.                                          *)
(* ========================================================================= *)

needs "Multivariate/cauchy.ml";;

prioritize_num();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Borel-Caratheodory theorem. If Re u < A and 0 < A, then u is nearer   *)
(* to 0 than to 2 A; so f / (2 A - f) maps the disc into the unit disc and   *)
(* Schwarz's lemma applies to it. This gives the theorem with a strict       *)
(* bound for the real part, and the bound A is the limit of the bounds       *)
(* A + e.                                                                    *)
(* ------------------------------------------------------------------------- *)

let VK_BOREL_CARATHEODORY_NORM = prove
 (`!A u. Re u < A /\ &0 < A ==> norm u < norm(Cx(&2 * A) - u)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `2` THEN
  REWRITE_TAC[NORM_POS_LE; COMPLEX_SQNORM; RE_SUB; IM_SUB; RE_CX; IM_CX] THEN
  SUBGOAL_THEN `&0 < A * (A - Re u)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let VK_BOREL_CARATHEODORY_STRICT = prove
 (`!f R A z. &0 < R /\ f holomorphic_on ball(Cx(&0),R) /\
             f(Cx(&0)) = Cx(&0) /\
             (!w. norm w < R ==> Re(f w) < A) /\ norm z < R
             ==> norm(f z) * (R - norm z) <= &2 * A * norm z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < A` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&0)`) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_0; RE_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. norm w < &1
        ==> norm(Cx R * w) < R /\
            norm(f(Cx R * w)) < norm(Cx(&2 * A) - f(Cx R * w))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < R ==> abs R = R`] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      ASM_SIMP_TAC[REAL_LT_LMUL_EQ];
      DISCH_TAC THEN MATCH_MP_TAC VK_BOREL_CARATHEODORY_NORM THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `\w. f(Cx R * w) / (Cx(&2 * A) - f(Cx R * w))`
    SCHWARZ_LEMMA) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; complex_div; COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[GSYM complex_div] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
      REWRITE_TAC[COMPLEX_IN_BALL_0] THEN
      SUBGOAL_THEN `(\w. f(Cx R * w)) holomorphic_on ball(Cx(&0),&1)`
      ASSUME_TAC THENL
       [ONCE_REWRITE_TAC[GSYM o_DEF] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
        EXISTS_TAC `ball(Cx(&0),R)` THEN
        ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
                     HOLOMORPHIC_ON_ID; COMPLEX_IN_BALL_0];
        ALL_TAC] THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_CONST] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM COMPLEX_NORM_NZ] THEN CONV_TAC NORM_ARITH;
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_DIV] THEN
      SUBGOAL_THEN `&0 < norm(Cx(&2 * A) - f(Cx R * w))` ASSUME_TAC THENL
       [POP_ASSUM MP_TAC THEN CONV_TAC NORM_ARITH; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LID]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z / Cx R` o CONJUNCT1) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z / Cx R`) THEN
  ASM_SIMP_TAC[COMPLEX_DIV_LMUL; CX_INJ; REAL_LT_IMP_NZ; COMPLEX_NORM_DIV;
               COMPLEX_NORM_CX; REAL_ARITH `&0 < R ==> abs R = R`;
               REAL_LT_LDIV_EQ; REAL_MUL_LID] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < norm(Cx(&2 * A) - f(z:complex))` ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC NORM_ARITH; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `(a:real) / b * c = (a * c) / b`;
               REAL_LE_RDIV_EQ] THEN
  MP_TAC(ISPECL [`Cx(&2 * A)`; `(f:complex->complex) z`]
   (NORM_ARITH `!x y:complex. norm(x - y) <= norm x + norm y`)) THEN
  REWRITE_TAC[COMPLEX_NORM_CX] THEN DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `!d. x * R <= nz * d /\ nz * d <= nz * (&2 * A + x)
        ==> x * (R - nz) <= &2 * A * nz`) THEN
  EXISTS_TAC `norm(Cx(&2 * A) - f(z:complex))` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[NORM_POS_LE] THEN ASM_REAL_ARITH_TAC);;

let BOREL_CARATHEODORY = prove
 (`!f R A z. &0 < R /\ f holomorphic_on ball(Cx(&0),R) /\
             f(Cx(&0)) = Cx(&0) /\
             (!w. w IN ball(Cx(&0),R) ==> Re(f w) <= A) /\ norm z < R
             ==> norm(f z) <= &2 * A * norm z / (R - norm z)`,
  let lemma = prove
   (`!c x y. (!e. &0 < e ==> x <= y + c * e) ==> x <= y`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `&0 < c` THENL
     [REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(x - y) / (&2 * c)`) THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_SUB_LT;
                   REAL_ARITH `&0 < c ==> &0 < &2 * c`] THEN
      ASM_SIMP_TAC[REAL_FIELD
       `&0 < c ==> c * (x - y) / (&2 * c) = (x - y) / &2`] THEN
      ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `&1`) THEN ASM_REAL_ARITH_TAC]) in
  REWRITE_TAC[COMPLEX_IN_BALL_0] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `&2 * A * (x:real) / y = (&2 * A * x) / y`;
               REAL_LE_RDIV_EQ; REAL_SUB_LT] THEN
  MATCH_MP_TAC(SPEC `&2 * norm(z:complex)` lemma) THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `R:real`; `(A:real) + e`; `z:complex`]
    VK_BOREL_CARATHEODORY_STRICT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The same for the derivative: on the circle of radius (R - r) / 2 about a  *)
(* point z with |z| <= r the theorem bounds f by 4 A R / (R - r), and        *)
(* Cauchy's inequality bounds f'(z) by that over the radius.                 *)
(* ------------------------------------------------------------------------- *)

let BOREL_CARATHEODORY_DERIVATIVE = prove
 (`!f R A r z. &0 < r /\ r < R /\ f holomorphic_on ball(Cx(&0),R) /\
               f(Cx(&0)) = Cx(&0) /\
               (!w. w IN ball(Cx(&0),R) ==> Re(f w) <= A) /\ norm z <= r
               ==> norm(complex_derivative f z) <= &8 * A * R / (R - r) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < R` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= A` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&0)`) THEN
    ASM_REWRITE_TAC[COMPLEX_IN_BALL_0; COMPLEX_NORM_0; RE_CX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `z:complex`; `(R:real - r) / &2`;
                 `&2 * A * (R:real) / ((R - r) / &2)`; `1`]
    CAUCHY_INEQUALITY) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `cball(z,(R - r) / &2) SUBSET ball(Cx(&0),R)`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_CBALL; COMPLEX_IN_BALL_0; dist] THEN
      UNDISCH_TAC `norm(z:complex) <= r` THEN UNDISCH_TAC `r < R` THEN
      CONV_TAC NORM_ARITH;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET];
      ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_TRANS; BALL_SUBSET_CBALL];
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `norm(x:complex) <= (R + r) / &2` ASSUME_TAC THENL
       [POP_ASSUM MP_TAC THEN UNDISCH_TAC `norm(z:complex) <= r` THEN
        CONV_TAC NORM_ARITH;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&2 * A * norm(x:complex) / (R - norm x)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC BOREL_CARATHEODORY THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
        REWRITE_TAC[NORM_POS_LE; REAL_LE_INV_EQ] THEN
        REPEAT CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]]];
    REWRITE_TAC[HIGHER_COMPLEX_DERIVATIVE_1] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN UNDISCH_TAC `r < R` THEN
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The Blaschke factor of a point w of the open unit disc,                   *)
(* moebius_function (&0) w z = (z - w) / (1 - cnj w * z): its denominator    *)
(* does not vanish where |w| |z| < 1, and it has modulus 1 on the unit       *)
(* circle. Hence a finite product of such factors has modulus 1 there; and   *)
(* at 0 the product of n factors with |w i| <= R has modulus at most R^n.    *)
(* ------------------------------------------------------------------------- *)

let VK_MOEBIUS_DENOMINATOR = prove
 (`!w z. norm w * norm z < &1 ==> ~(Cx(&1) - cnj w * z = Cx(&0))`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[COMPLEX_SUB_0; REAL_NOT_LT] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX] THEN
  REAL_ARITH_TAC);;

let VK_MOEBIUS_NORM_CIRCLE = prove
 (`!w z. norm w < &1 /\ norm z = &1
         ==> norm(moebius_function (&0) w z) = &1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MOEBIUS_FUNCTION_SIMPLE; COMPLEX_NORM_DIV] THEN
  SUBGOAL_THEN `Cx(&1) - cnj w * z = (cnj z - cnj w) * z` SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_CNJ] THEN CONV_TAC COMPLEX_RING;
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; GSYM CNJ_SUB; COMPLEX_NORM_CNJ;
                    REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_DIV_REFL THEN
    REWRITE_TAC[COMPLEX_NORM_ZERO; COMPLEX_SUB_0] THEN DISCH_TAC THEN
    UNDISCH_TAC `norm(w:complex) < &1` THEN
    UNDISCH_TAC `norm(z:complex) = &1` THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC]);;

let VK_BLASCHKE_NORM_CIRCLE = prove
 (`!w n z. (!i. 1 <= i /\ i <= n ==> norm(w i) < &1) /\ norm z = &1
           ==> norm(cproduct(1..n) (\i. moebius_function (&0) (w i) z)) = &1`,
  REPEAT STRIP_TAC THEN SIMP_TAC[NORM_CPRODUCT; FINITE_NUMSEG] THEN
  MATCH_MP_TAC PRODUCT_EQ_1_NUMSEG THEN
  ASM_SIMP_TAC[VK_MOEBIUS_NORM_CIRCLE]);;

let VK_BLASCHKE_NORM_ZERO = prove
 (`!R w n. (!i. 1 <= i /\ i <= n ==> norm(w i) <= R)
           ==> norm(cproduct(1..n)
                     (\i. moebius_function (&0) (w i) (Cx(&0)))) <= R pow n`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[NORM_CPRODUCT; FINITE_NUMSEG; MOEBIUS_FUNCTION_SIMPLE] THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; COMPLEX_DIV_1;
              COMPLEX_SUB_LZERO; NORM_NEG] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM PRODUCT_CONST_NUMSEG_1] THEN
  MATCH_MP_TAC PRODUCT_LE_NUMSEG THEN ASM_SIMP_TAC[NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* A stage of the factorization: f is the product of n Blaschke factors      *)
(* with |w i| <= R and of a function g, on a set u that contains the closed  *)
(* unit disc and on which g is holomorphic. On the unit circle |g| = |f|,    *)
(* so the maximum principle bounds g on the disc by the bound M |f(0)| of f  *)
(* on the circle; and |f(0)| <= R^n |g(0)|. Together: (1/R)^n <= M, which    *)
(* is Jensen's inequality for the number of the factors.                     *)
(* ------------------------------------------------------------------------- *)

let VK_BLASCHKE_STAGE = prove
 (`!f g u M R n w.
       cball(Cx(&0),&1) SUBSET u /\ g holomorphic_on u /\
       &0 < R /\ R < &1 /\
       (!i. 1 <= i /\ i <= n ==> norm(w i) <= R) /\
       (!z. z IN u
            ==> f z = cproduct(1..n) (\i. moebius_function (&0) (w i) z) *
                      g z) /\
       (!z. norm z = &1 ==> norm(f z) <= M * norm(f(Cx(&0)))) /\
       ~(f(Cx(&0)) = Cx(&0))
       ==> (!z. norm z <= &1 ==> norm(g z) <= M * norm(f(Cx(&0)))) /\
           norm(f(Cx(&0))) <= R pow n * norm(g(Cx(&0))) /\
           inv R pow n <= M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z:complex. norm z <= &1 ==> z IN u` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; COMPLEX_IN_CBALL_0]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`g:complex->complex`; `cball(Cx(&0),&1)`;
                   `M * norm((f:complex->complex)(Cx(&0)))`]
      MAXIMUM_MODULUS_FRONTIER) THEN
    REWRITE_TAC[BOUNDED_CBALL; INTERIOR_CBALL; CLOSURE_CBALL; FRONTIER_CBALL;
                IN_CBALL; IN_SPHERE; dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `u:complex->bool` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[SUBSET_TRANS; BALL_SUBSET_CBALL];
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `u:complex->bool` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `norm((g:complex->complex) z) = norm(f z:complex)`
      SUBST1_TAC THENL
       [SUBGOAL_THEN `(z:complex) IN u` ASSUME_TAC THENL
         [ASM_SIMP_TAC[REAL_LE_REFL]; ALL_TAC] THEN
        ASM_SIMP_TAC[COMPLEX_NORM_MUL] THEN
        MP_TAC(ISPECL [`w:num->complex`; `n:num`; `z:complex`]
          VK_BLASCHKE_NORM_CIRCLE) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[REAL_LET_TRANS];
          SIMP_TAC[REAL_MUL_LID]];
        ASM_SIMP_TAC[]]];
    SUBGOAL_THEN `Cx(&0) IN u` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_0; REAL_POS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[NORM_POS_LE] THEN MATCH_MP_TAC VK_BLASCHKE_NORM_ZERO THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `Cx(&0)`) ASSUME_TAC) THEN
    REWRITE_TAC[COMPLEX_NORM_0; REAL_POS] THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_POW_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `inv x = &1 / x`; REAL_LE_LDIV_EQ;
                 REAL_POW_LT] THEN
    SUBGOAL_THEN `&0 < norm((f:complex->complex)(Cx(&0)))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `&1 * norm((f:complex->complex)(Cx(&0))) <=
      (M * R pow n) * norm(f(Cx(&0)))`
    MP_TAC THENL
     [REWRITE_TAC[REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `R pow n * norm((g:complex->complex)(Cx(&0)))` THEN
      ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[REAL_ARITH
       `(M * r) * x:real = r * (M * x)`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
      ASM_SIMP_TAC[REAL_LE_RMUL_EQ]]]);;

(* ------------------------------------------------------------------------- *)
(* The step from a stage to the next: a zero p of g is taken out of g as     *)
(* one more Blaschke factor (the pole theorem gives the quotient             *)
(* g(z) / (z - p), and the denominator 1 - cnj p * z goes to the new g).     *)
(* ------------------------------------------------------------------------- *)

let VK_BLASCHKE_PEEL = prove
 (`!f g u n w p.
       open u /\ g holomorphic_on u /\ g p = Cx(&0) /\
       (!z. z IN u ==> norm p * norm z < &1) /\
       (!z. z IN u
            ==> f z = cproduct(1..n) (\i. moebius_function (&0) (w i) z) *
                      g z)
       ==> ?h. h holomorphic_on u /\
               !z. z IN u
                   ==> f z = cproduct(1..SUC n)
                              (\i. moebius_function (&0)
                                     (if i = SUC n then p else w i) z) *
                             h z`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\z. (Cx(&1) - cnj p * z) *
        (if z = p then complex_derivative g p else g z / (z - p))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
             HOLOMORPHIC_ON_ID] THEN
    MATCH_MP_TAC POLE_THEOREM_OPEN_0 THEN
    MAP_EVERY EXISTS_TAC [`g:complex->complex`; `p:complex`] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[] THEN CONV_TAC COMPLEX_FIELD;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
    SUBGOAL_THEN
     `cproduct(1..n)
       (\i. moebius_function (&0) (if i = SUC n then p else w i) z) =
      cproduct(1..n) (\i. moebius_function (&0) (w i) z)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `i <= n ==> ~(i = SUC n)`];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    AP_TERM_TAC THEN REWRITE_TAC[MOEBIUS_FUNCTION_SIMPLE] THEN
    SUBGOAL_THEN `~(Cx(&1) - cnj p * z = Cx(&0))` MP_TAC THENL
     [MATCH_MP_TAC VK_MOEBIUS_DENOMINATOR THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `z:complex = p` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[COMPLEX_SUB_REFL; complex_div; COMPLEX_MUL_LZERO];
      UNDISCH_TAC `~(z:complex = p)` THEN CONV_TAC COMPLEX_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* The factorization. By Jensen's inequality the number of factors of a      *)
(* stage is bounded, so there is a stage with the largest number, and its    *)
(* function g has no zero in the disc |z| <= R: such a zero would give one   *)
(* more stage.                                                               *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_BLASCHKE_FACTORIZATION = prove
 (`!f s M R.
       open s /\ cball(Cx(&0),&1) SUBSET s /\ f holomorphic_on s /\
       ~(f(Cx(&0)) = Cx(&0)) /\
       (!z. norm z = &1 ==> norm(f z) <= M * norm(f(Cx(&0)))) /\
       &0 < R /\ R < &1
       ==> ?n w g.
               (!i. 1 <= i /\ i <= n ==> norm(w i) <= R) /\
               inv R pow n <= M /\
               g holomorphic_on (s INTER ball(Cx(&0),inv R)) /\
               (!z. z IN s INTER ball(Cx(&0),inv R)
                    ==> f z = cproduct(1..n)
                               (\i. moebius_function (&0) (w i) z) * g z) /\
               (!z. norm z <= R ==> ~(g z = Cx(&0))) /\
               (!z. norm z <= &1 ==> norm(g z) <= M * norm(f(Cx(&0)))) /\
               norm(f(Cx(&0))) <= norm(g(Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `u = s INTER ball(Cx(&0),inv R)` THEN
  SUBGOAL_THEN `&1 < inv R` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INV_1_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `open(u:complex->bool) /\ cball(Cx(&0),&1) SUBSET u /\
    (!z. z IN u ==> norm z < inv R)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL; SUBSET_INTER; IN_INTER;
                 COMPLEX_IN_BALL_0] THEN
    REWRITE_TAC[SUBSET; COMPLEX_IN_CBALL_0; COMPLEX_IN_BALL_0] THEN
    GEN_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `\n. ?w g. (!i. 1 <= i /\ i <= n ==> norm(w i) <= R) /\
              g holomorphic_on u /\
              (!z. z IN u
                   ==> f z = cproduct(1..n)
                              (\i. moebius_function (&0) (w i) z) * g z)`
   num_MAX) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`0`; `(\i. Cx(&0)):num->complex`; `f:complex->complex`] THEN
      REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; ARITH_EQ; COMPLEX_MUL_LID;
                  ARITH_RULE `~(1 <= i /\ i <= 0)`] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `s:complex->bool` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "u" THEN REWRITE_TAC[INTER_SUBSET];
      MP_TAC(SPECL [`inv R:real`; `M:real`] REAL_ARCH_POW) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `N:num` THEN DISCH_TAC THEN X_GEN_TAC `k:num` THEN
      DISCH_THEN(X_CHOOSE_THEN `w:num->complex`
       (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC)) THEN
      MP_TAC(ISPECL
       [`f:complex->complex`; `g:complex->complex`; `u:complex->bool`;
        `M:real`; `R:real`; `k:num`; `w:num->complex`] VK_BLASCHKE_STAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`N:num`; `k:num`; `inv R:real`] REAL_POW_MONO) THEN
      ASM_SIMP_TAC[LT_IMP_LE; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "max"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->complex`
   (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `w:num->complex`; `g:complex->complex`] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `g:complex->complex`; `u:complex->bool`;
    `M:real`; `R:real`; `n:num`; `w:num->complex`] VK_BLASCHKE_STAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `p:complex` THEN DISCH_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "max" (MP_TAC o SPEC `SUC n`) THEN
    REWRITE_TAC[ARITH_RULE `~(SUC n <= n)`] THEN
    MP_TAC(ISPECL
     [`f:complex->complex`; `g:complex->complex`; `u:complex->bool`;
      `n:num`; `w:num->complex`; `p:complex`] VK_BLASCHKE_PEEL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `R * norm(z:complex)` THEN
      ASM_SIMP_TAC[REAL_LE_RMUL; NORM_POS_LE] THEN
      SUBGOAL_THEN `&1 = R * inv R` SUBST1_TAC THENL
       [ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ];
        ASM_SIMP_TAC[REAL_LT_LMUL_EQ]];
      DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC
       [`\i. if i = SUC n then p else (w:num->complex) i`;
        `h:complex->complex`] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `R pow n * norm((g:complex->complex)(Cx(&0)))` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Logarithmic derivatives. If each b i has the derivative b i z * c i at z, *)
(* the product of the b i has the derivative (product) * (sum of the c i)    *)
(* there; no factor needs to be nonzero in this form. For a Blaschke factor  *)
(* c is 1 / (z - w) + cnj w / (1 - cnj w * z). And if f = b g near z with    *)
(* b' = b c at z and b(z), g(z) nonzero, then f'/f = c + g'/g at z.          *)
(* Together: the logarithmic derivative of a stage of the factorization.     *)
(* ------------------------------------------------------------------------- *)

let VK_CPRODUCT_LOG_DERIVATIVE = prove
 (`!b c z n.
       (!i. 1 <= i /\ i <= n
            ==> (b i has_complex_derivative b i z * c i) (at z))
       ==> ((\z. cproduct(1..n) (\i. b i z)) has_complex_derivative
            cproduct(1..n) (\i. b i z) * vsum(1..n) c) (at z)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; VSUM_CLAUSES_NUMSEG; ARITH_EQ;
              ARITH_RULE `1 <= SUC n`] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO;
              HAS_COMPLEX_DERIVATIVE_CONST] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z. cproduct(1..n) (\i. (b:num->complex->complex) i z)`;
    `cproduct(1..n) (\i. (b:num->complex->complex) i z) * vsum(1..n) c`;
    `(b:num->complex->complex) (SUC n)`;
    `(b:num->complex->complex) (SUC n) z * c(SUC n)`; `z:complex`]
   HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_RING]);;

let VK_MOEBIUS_LOG_DERIVATIVE = prove
 (`!w z. ~(z = w) /\ ~(Cx(&1) - cnj w * z = Cx(&0))
         ==> (moebius_function (&0) w has_complex_derivative
              moebius_function (&0) w z *
              (inv(z - w) + cnj w / (Cx(&1) - cnj w * z))) (at z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MOEBIUS_FUNCTION_SIMPLE] THEN
  SUBGOAL_THEN
   `moebius_function (&0) w = \z. (z - w) / (Cx(&1) - cnj w * z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; MOEBIUS_FUNCTION_SIMPLE]; ALL_TAC] THEN
  COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_FIELD);;

let VK_LOG_DERIVATIVE_MUL = prove
 (`!f b g u c z.
       open u /\ z IN u /\ (!x. x IN u ==> f x = b x * g x) /\
       (b has_complex_derivative b z * c) (at z) /\
       g complex_differentiable at z /\
       ~(b z = Cx(&0)) /\ ~(g z = Cx(&0))
       ==> ~(f z = Cx(&0)) /\
           complex_derivative f z / f z = c + complex_derivative g z / g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((f:complex->complex) has_complex_derivative
     (b z * complex_derivative g z + (b z * c) * g z)) (at z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`\x. (b:complex->complex) x * g x`; `u:complex->bool`] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_MUL_AT THEN
    ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE];
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
    ASM_SIMP_TAC[COMPLEX_ENTIRE] THEN
    UNDISCH_TAC `~((g:complex->complex) z = Cx(&0))` THEN
    UNDISCH_TAC `~((b:complex->complex) z = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD]);;

let VK_BLASCHKE_LOG_DERIVATIVE = prove
 (`!f g u w n z.
       open u /\ z IN u /\ g holomorphic_on u /\
       (!x. x IN u
            ==> f x = cproduct(1..n) (\i. moebius_function (&0) (w i) x) *
                      g x) /\
       ~(g z = Cx(&0)) /\
       (!i. 1 <= i /\ i <= n
            ==> ~(z = w i) /\ ~(Cx(&1) - cnj(w i) * z = Cx(&0)))
       ==> ~(f z = Cx(&0)) /\
           complex_derivative f z / f z =
           vsum(1..n) (\i. inv(z - w i)) +
           vsum(1..n) (\i. cnj(w i) / (Cx(&1) - cnj(w i) * z)) +
           complex_derivative g z / g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`;
    `\x. cproduct(1..n) (\i. moebius_function (&0) (w i) x)`;
    `g:complex->complex`; `u:complex->bool`;
    `vsum(1..n)
      (\i. inv(z - w i) + cnj(w i) / (Cx(&1) - cnj(w i) * z))`;
    `z:complex`] VK_LOG_DERIVATIVE_MUL) THEN
  ASM_REWRITE_TAC[VSUM_ADD_NUMSEG; COMPLEX_ADD_ASSOC] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM VSUM_ADD_NUMSEG] THEN
    MP_TAC(ISPECL
     [`\i. moebius_function (&0) ((w:num->complex) i)`;
      `\i. inv(z - (w:num->complex) i) +
           cnj(w i) / (Cx(&1) - cnj(w i) * z)`;
      `z:complex`; `n:num`] VK_CPRODUCT_LOG_DERIVATIVE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC VK_MOEBIUS_LOG_DERIVATIVE THEN ASM_SIMP_TAC[];
    ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT];
    SIMP_TAC[CPRODUCT_EQ_0; FINITE_NUMSEG; IN_NUMSEG;
             MOEBIUS_FUNCTION_SIMPLE; COMPLEX_DIV_EQ_0] THEN
    ASM_MESON_TAC[COMPLEX_SUB_0]]);;

(* ------------------------------------------------------------------------- *)
(* The second term of the logarithmic derivative of a Blaschke factor,       *)
(* cnj w / (1 - cnj w * z): for |w| <= R < 1 and |z| <= 1 its modulus is at  *)
(* most 1 / (1 - R).                                                         *)
(* ------------------------------------------------------------------------- *)

let VK_MOEBIUS_REFLECTED_BOUND = prove
 (`!R w z. R < &1 /\ norm w <= R /\ norm z <= &1
           ==> norm(cnj w / (Cx(&1) - cnj w * z)) <= inv(&1 - R)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CNJ] THEN
  SUBGOAL_THEN `&1 - R <= norm(Cx(&1) - cnj w * z)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Cx(&1)`; `cnj w * z`] NORM_TRIANGLE_SUB) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX] THEN
    SUBGOAL_THEN `norm(w:complex) * norm(z:complex) <= R * &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[NORM_POS_LE; REAL_LE_INV_EQ] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A function g without zeros in the disc |z| < R, with |g| <= M |g(0)|      *)
(* there: on the disc g = exp h with h holomorphic, h - h(0) vanishes at 0   *)
(* and has real part log|g / g(0)| <= log M, and g'/g = h'. So the           *)
(* Borel-Caratheodory theorem bounds g'/g in a smaller disc.                 *)
(* ------------------------------------------------------------------------- *)

let VK_ZERO_FREE_LOG_DERIVATIVE = prove
 (`!g M r R.
       &0 < r /\ r < R /\ g holomorphic_on ball(Cx(&0),R) /\
       (!z. norm z < R
            ==> ~(g z = Cx(&0)) /\ norm(g z) <= M * norm(g(Cx(&0))))
       ==> !z. norm z <= r
               ==> norm(complex_derivative g z / g z)
                   <= &8 * log M * R / (R - r) pow 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "g")))) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < R /\ norm(z:complex) < R` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < M` ASSUME_TAC THENL
   [REMOVE_THEN "g" (MP_TAC o SPEC `Cx(&0)`) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN
    REWRITE_TAC[GSYM COMPLEX_NORM_NZ] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `&0 * norm((g:complex->complex)(Cx(&0))) < M * norm(g(Cx(&0)))`
    MP_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LT_RMUL_EQ]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `ball(Cx(&0),R)` CONTRACTIBLE_IMP_HOLOMORPHIC_LOG) THEN
  SIMP_TAC[CONVEX_IMP_CONTRACTIBLE; CONVEX_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `g:complex->complex`) THEN
  ASM_SIMP_TAC[COMPLEX_IN_BALL_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h"))) THEN
  SUBGOAL_THEN
   `(h has_complex_derivative complex_derivative h z) (at z)`
  ASSUME_TAC THENL
   [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `ball(Cx(&0),R)` THEN
    ASM_REWRITE_TAC[OPEN_BALL; COMPLEX_IN_BALL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `complex_derivative g z / g z =
    complex_derivative (\z. h z - h(Cx(&0))) z`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `complex_derivative (\z. h z - h(Cx(&0))) z = complex_derivative h z /\
      complex_derivative g z = g z * complex_derivative h z`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THENL
       [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
         [GSYM COMPLEX_SUB_RZERO] THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
        ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST];
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
        MAP_EVERY EXISTS_TAC
         [`\z. cexp((h:complex->complex) z)`; `ball(Cx(&0),R)`] THEN
        ASM_SIMP_TAC[OPEN_BALL; COMPLEX_IN_BALL_0] THEN
        MP_TAC(ISPECL
         [`h:complex->complex`; `cexp`; `complex_derivative h z`;
          `cexp((h:complex->complex) z)`; `z:complex`]
         COMPLEX_DIFF_CHAIN_AT) THEN
        ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CEXP; o_DEF]];
      REMOVE_THEN "h" (MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(SPEC `(h:complex->complex) z` CEXP_NZ) THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC BOREL_CARATHEODORY_DERIVATIVE THEN
  ASM_SIMP_TAC[COMPLEX_SUB_REFL; HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_CONST;
               COMPLEX_IN_BALL_0; RE_SUB] THEN
  X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE] THEN
  ASM_SIMP_TAC[EXP_LOG; REAL_EXP_SUB; REAL_LE_LDIV_EQ; REAL_EXP_POS_LT] THEN
  REWRITE_TAC[GSYM NORM_CEXP] THEN
  REMOVE_THEN "h" (fun th ->
    MP_TAC(SPEC `x:complex` th) THEN MP_TAC(SPEC `Cx(&0)` th)) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A sum of simple poles 1 / (z - w i) and a function continuous at p,       *)
(* multiplied by z - p, tends at p to the number of the i with w i = p.      *)
(* ------------------------------------------------------------------------- *)

let VK_SIMPLE_POLES_LIMIT = prove
 (`!w n p h.
       h continuous at p
       ==> ((\z. (z - p) * (vsum(1..n) (\i. inv(z - w i)) + h z)) -->
            Cx(&(CARD {i | 1 <= i /\ i <= n /\ w i = p}))) (at p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `Cx(&(CARD {i | 1 <= i /\ i <= n /\ (w:num->complex) i = p})) =
    vsum(1..n) (\i. Cx(if w i = p then &1 else &0)) + (p - p) * h p`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `{i | 1 <= i /\ i <= n /\ (w:num->complex) i = p} =
      {i | i IN 1..n /\ w i = p}`
    SUBST1_TAC THENL [REWRITE_TAC[IN_NUMSEG; CONJ_ASSOC]; ALL_TAC] THEN
    SIMP_TAC[CARD_EQ_SUM; FINITE_RESTRICT; FINITE_NUMSEG; SUM_RESTRICT_SET;
             VSUM_CX] THEN
    REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_ADD_LDISTRIB] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LIM_TRANSFORM_WITHIN_OPEN THEN
      MAP_EVERY EXISTS_TAC [`(\z. Cx(&1)):complex->complex`; `(:complex)`] THEN
      REWRITE_TAC[OPEN_UNIV; IN_UNIV; LIM_CONST] THEN
      SIMP_TAC[COMPLEX_MUL_RINV; COMPLEX_SUB_0];
      SUBGOAL_THEN `Cx(&0) = (p - p) * inv(p - (w:num->complex) i)`
      SUBST1_TAC THENL
       [REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO]; ALL_TAC] THEN
      MATCH_MP_TAC LIM_COMPLEX_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_AT_ID; LIM_CONST];
        MATCH_MP_TAC LIM_COMPLEX_INV THEN
        ASM_REWRITE_TAC[COMPLEX_SUB_0] THEN
        MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_AT_ID; LIM_CONST]]];
    MATCH_MP_TAC LIM_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_AT_ID; LIM_CONST];
      ASM_REWRITE_TAC[GSYM CONTINUOUS_AT]]]);;

(* ------------------------------------------------------------------------- *)
(* The local formula for the logarithmic derivative. From the factorization  *)
(* f = b_1 ... b_n g: Jensen's inequality in the form n log(1/R) <= log M;   *)
(* f(w i) = 0; the bound for g'/g on |z| <= r; the logarithmic derivative    *)
(* of f at the points of |z| < R other than the w i. The bound of the        *)
(* theorem adds n terms of size 1 / (1 - R) to the bound for g'/g. For the   *)
(* limit at p, the formula holds near p except at p: on the open set that    *)
(* is left of the disc |z| < R when the w i other than p are taken out.      *)
(* ------------------------------------------------------------------------- *)

let LOG_DERIVATIVE_LOCAL = prove
 (`!f s M r R.
       open s /\ cball(Cx(&0),&1) SUBSET s /\ f holomorphic_on s /\
       ~(f(Cx(&0)) = Cx(&0)) /\
       (!z. norm z = &1 ==> norm(f z) <= M * norm(f(Cx(&0)))) /\
       &0 < r /\ r < R /\ R < &1
       ==> ?n w. (!i. 1 <= i /\ i <= n
                      ==> norm(w i) <= R /\ f(w i) = Cx(&0)) /\
                 &n * log(inv R) <= log M /\
                 (!z. norm z <= R /\ f z = Cx(&0)
                      ==> ?i. 1 <= i /\ i <= n /\ w i = z) /\
                 (!z. norm z <= r /\ ~(f z = Cx(&0))
                      ==> norm(complex_derivative f z / f z -
                               vsum(1..n) (\i. inv(z - w i)))
                          <= (&8 / (R - r) pow 2 +
                              inv((&1 - R) * log(inv R))) * log M) /\
                 (!p. norm p <= r
                      ==> ((\z. (z - p) * complex_derivative f z / f z) -->
                           Cx(&(CARD {i | 1 <= i /\ i <= n /\ w i = p})))
                          (at p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < R /\ &1 < inv R` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INV_1_LT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(inv R)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `s:complex->bool`; `M:real`; `R:real`]
    HOLOMORPHIC_BLASCHKE_FACTORIZATION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `u = s INTER ball(Cx(&0),inv R)` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:num->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `open(u:complex->bool) /\ (!z. norm z <= &1 ==> z IN u)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL; IN_INTER; COMPLEX_IN_BALL_0] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[COMPLEX_IN_CBALL_0];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i z. 1 <= i /\ i <= n /\ norm z <= &1
          ==> ~(Cx(&1) - cnj(w i) * z = Cx(&0))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC VK_MOEBIUS_DENOMINATOR THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `(R:real) * &1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= M` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `&1 * norm((f:complex->complex)(Cx(&0))) <= M * norm(f(Cx(&0)))`
    MP_TAC THENL
     [REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm((g:complex->complex)(Cx(&0)))` THEN
      ASM_SIMP_TAC[COMPLEX_NORM_0; REAL_POS];
      ASM_SIMP_TAC[REAL_LE_RMUL_EQ; COMPLEX_NORM_NZ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&n * log(inv R) <= log M` ASSUME_TAC THENL
   [MP_TAC(SPECL [`inv(R:real) pow n`; `M:real`] LOG_MONO_LE_IMP) THEN
    ASM_SIMP_TAC[LOG_POW; REAL_POW_LT; REAL_LT_INV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= n ==> (f:complex->complex)(w i) = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:num->complex) i IN u` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `R:real` THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_ENTIRE; CPRODUCT_EQ_0; FINITE_NUMSEG; IN_NUMSEG] THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[MOEBIUS_FUNCTION_EQ_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `g holomorphic_on ball(Cx(&0),R)` ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `u:complex->bool` THEN
    ASM_REWRITE_TAC[SUBSET; COMPLEX_IN_BALL_0] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. norm z <= r
        ==> norm(complex_derivative g z / g z)
            <= &8 * log M * R / (R - r) pow 2`
  (LABEL_TAC "gbound") THENL
   [MATCH_MP_TAC VK_ZERO_FREE_LOG_DERIVATIVE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `M * norm((f:complex->complex)(Cx(&0)))` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. norm z < R /\ (!i. 1 <= i /\ i <= n ==> ~(z = w i))
        ==> ~(f z = Cx(&0)) /\
            complex_derivative f z / f z =
            vsum(1..n) (\i. inv(z - w i)) +
            vsum(1..n) (\i. cnj(w i) / (Cx(&1) - cnj(w i) * z)) +
            complex_derivative g z / g z`
  (LABEL_TAC "formula") THENL
   [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    MATCH_MP_TAC VK_BLASCHKE_LOG_DERIVATIVE THEN
    EXISTS_TAC `u:complex->bool` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `norm(z:complex) <= &1 /\ norm z <= R` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `norm(z:complex) <= &1` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `(f:complex->complex) z = Cx(&0)` THEN
    ASM_SIMP_TAC[COMPLEX_ENTIRE; CPRODUCT_EQ_0; FINITE_NUMSEG; IN_NUMSEG;
                 MOEBIUS_FUNCTION_SIMPLE; COMPLEX_DIV_EQ_0] THEN
    ASM_MESON_TAC[COMPLEX_SUB_0];
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    USE_THEN "formula" (MP_TAC o SPEC `z:complex`) THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_MESON_TAC[]]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[COMPLEX_RING `(a + b + c) - a = b + c`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&n * inv(&1 - R) + &8 * log M * R / (R - r) pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(NORM_ARITH
       `norm b <= x /\ norm c <= y ==> norm(b + c) <= x + y`) THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL
       [`1..n`; `\i. cnj((w:num->complex) i) / (Cx(&1) - cnj(w i) * z)`;
        `\i:num. inv(&1 - R:real)`] VSUM_NORM_LE) THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; SUM_CONST_NUMSEG; ADD_SUB] THEN
      DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC VK_MOEBIUS_REFLECTED_BOUND THEN ASM_SIMP_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= d /\ b <= c ==> a + b <= c + d`) THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN
         `inv((&1 - R) * log(inv R)) * log M =
          (log M / log(inv R)) * inv(&1 - R)`
        SUBST1_TAC THENL
         [REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC;
          ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN
        ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_INV_EQ] THEN
        ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN
         `&8 * log M * R / (R - r) pow 2 =
          R * (&8 / (R - r) pow 2 * log M)`
        SUBST1_TAC THENL
         [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[LOG_POS] THEN
        MATCH_MP_TAC REAL_LE_DIV THEN
        REWRITE_TAC[REAL_POS; REAL_LE_POW_2]]];
    X_GEN_TAC `p:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC LIM_TRANSFORM_WITHIN_OPEN THEN
    EXISTS_TAC
     `\z. (z - p) *
          (vsum(1..n) (\i. inv(z - (w:num->complex) i)) +
           (vsum(1..n) (\i. cnj(w i) / (Cx(&1) - cnj(w i) * z)) +
            complex_derivative g z / g z))` THEN
    EXISTS_TAC
     `ball(Cx(&0),R) DIFF (IMAGE (w:num->complex) (1..n) DELETE p)` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_DIFF THEN REWRITE_TAC[OPEN_BALL] THEN
      MATCH_MP_TAC FINITE_IMP_CLOSED THEN
      SIMP_TAC[FINITE_DELETE; FINITE_IMAGE; FINITE_NUMSEG];
      REWRITE_TAC[IN_DIFF; IN_DELETE; COMPLEX_IN_BALL_0] THEN
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `z:complex` THEN
      REWRITE_TAC[IN_DIFF; IN_DELETE; IN_IMAGE; IN_NUMSEG;
                  COMPLEX_IN_BALL_0] THEN
      STRIP_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "formula" (MP_TAC o SPEC `z:complex`) THEN ANTS_TAC THENL
       [ASM_MESON_TAC[]; SIMP_TAC[]];
      MATCH_MP_TAC VK_SIMPLE_POLES_LIMIT THEN
      MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `ball(Cx(&0),R)` THEN
      REWRITE_TAC[OPEN_BALL; COMPLEX_IN_BALL_0] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
        REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
        SIMP_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_SUB;
                 HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_ID;
                 COMPLEX_IN_BALL_0] THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
        ASM_SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_BALL; ETA_AX;
                     COMPLEX_IN_BALL_0] THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* The local formula for a logarithmic derivative on the disc of radius d    *)
(* about a, for an entire function f: it is LOG_DERIVATIVE_LOCAL for the     *)
(* function z |-> f(a + d z). The list w has the zeros of f in the disc of   *)
(* radius R d, each as often as its order, and the formula holds in the disc *)
(* of radius r d.                                                            *)
(* ------------------------------------------------------------------------- *)

let LOG_DERIVATIVE_LOCAL_DISC = prove
 (`!f a d M r R.
      f holomorphic_on (:complex) /\ &0 < d /\ ~(f a = Cx(&0)) /\
      (!z. norm(z - a) = d ==> norm(f z) <= M * norm(f a)) /\
      &0 < r /\ r < R /\ R < &1
      ==> ?n w. (!i. 1 <= i /\ i <= n
                     ==> norm(w i - a) <= R * d /\ f(w i) = Cx(&0)) /\
                &n * log(inv R) <= log M /\
                (!z. norm(z - a) <= R * d /\ f z = Cx(&0)
                     ==> ?i. 1 <= i /\ i <= n /\ w i = z) /\
                (!z. norm(z - a) <= r * d /\ ~(f z = Cx(&0))
                     ==> norm(complex_derivative f z / f z -
                              vsum(1..n) (\i. inv(z - w i)))
                         <= (&8 / (R - r) pow 2 +
                             inv((&1 - R) * log(inv R))) * log M / d) /\
                (!p. norm(p - a) <= r * d
                     ==> ((\z. (z - p) * complex_derivative f z / f z) -->
                          Cx(&(CARD {i | 1 <= i /\ i <= n /\ w i = p})))
                         (at p))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `g = \z. (f:complex->complex)(a + Cx d * z)` THEN
  SUBGOAL_THEN
   `!z. (g has_complex_derivative
         complex_derivative f (a + Cx d * z) * Cx d) (at z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN EXPAND_TAC "g" THEN
    MP_TAC(ISPECL
     [`\z. a + Cx d * z`; `f:complex->complex`; `Cx d`;
      `complex_derivative f (a + Cx d * z)`; `z:complex`]
     COMPLEX_DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_UNIV;
                    IN_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. complex_derivative g z =
         complex_derivative f (a + Cx d * z) * Cx d) /\
    (!z. (g:complex->complex) z = f(a + Cx d * z)) /\
    g holomorphic_on (:complex)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[HAS_COMPLEX_DERIVATIVE_DERIVATIVE];
      EXPAND_TAC "g" THEN REWRITE_TAC[];
      SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UNIV; IN_UNIV] THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx d = Cx(&0)) /\ abs d = d /\
    (!z. a + Cx d * (z - a) / Cx d = z) /\
    (!z. norm((z - a) / Cx d) = norm(z - a) / d)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ b /\ (a ==> c) /\ (b ==> d)
                       ==> a /\ b /\ c /\ d`) THEN
    REWRITE_TAC[CX_INJ; COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD;
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`g:complex->complex`; `(:complex)`; `M:real`; `r:real`; `R:real`]
   LOG_DERIVATIVE_LOCAL) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; COMPLEX_MUL_RZERO;
                  COMPLEX_ADD_RID] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_RING `(a + b) - a:complex = b`;
                    COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_MUL_RID];
    ALL_TAC] THEN
  INTRO_TAC "@n w. w1 w2 w3 w4 w5" THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `\i. a + Cx d * (w:num->complex) i`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[COMPLEX_RING `(a + b) - a:complex = b`; COMPLEX_NORM_MUL;
                COMPLEX_NORM_CX] THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[REAL_LE_RMUL; REAL_LT_IMP_LE];
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    REMOVE_THEN "w3" (MP_TAC o SPEC `(z - a) / Cx d`) THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    REMOVE_THEN "w4" (MP_TAC o SPEC `(z - a) / Cx d`) THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN
     `!i. (z - a) / Cx d - (w:num->complex) i =
          (z - (a + Cx d * w i)) / Cx d`
     (fun th -> REWRITE_TAC[th; COMPLEX_INV_DIV])
    THENL
     [GEN_TAC THEN UNDISCH_TAC `~(Cx d = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[complex_div] THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    REWRITE_TAC[COMPLEX_RING
     `(x * c) * y - c * v:complex = c * (x * y - v)`] THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    REWRITE_TAC[REAL_ARITH `a * b / c:real = (a * b) / c`] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC;
    X_GEN_TAC `p:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "w5" (MP_TAC o SPEC `(p - a) / Cx d`) THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{i | 1 <= i /\ i <= n /\ a + Cx d * (w:num->complex) i = p} =
      {i | 1 <= i /\ i <= n /\ w i = (p - a) / Cx d}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN GEN_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `~(Cx d = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o
      ISPECL [`at (p:complex)`; `\z:complex. (z - a) / Cx d`] o
      MATCH_MP (ONCE_REWRITE_RULE
       [TAUT `a /\ b /\ c ==> d <=> c ==> a /\ b ==> d`] LIM_COMPOSE_AT)) THEN
    ASM_REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[complex_div] THEN MATCH_MP_TAC LIM_COMPLEX_RMUL THEN
        MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_AT_ID; LIM_CONST];
        REWRITE_TAC[EVENTUALLY_AT] THEN EXISTS_TAC `&1` THEN
        REWRITE_TAC[REAL_LT_01; GSYM DIST_NZ] THEN X_GEN_TAC `z:complex` THEN
        MATCH_MP_TAC(TAUT `(c ==> a) ==> ~a /\ b ==> c ==> d`) THEN
        UNDISCH_TAC `~(Cx d = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
      REWRITE_TAC[complex_div; COMPLEX_MUL_ASSOC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `~(Cx d = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD]]);;

prioritize_real();;
prioritize_num();;
