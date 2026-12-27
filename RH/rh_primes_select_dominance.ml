(* ========================================================================= *)
(* Selection sublemma for the weighted excess (dominance and phase part):    *)
(* a finite sum of terms C(z) exp(phase c T u z), z in S, has real part at   *)
(* least exp(B T) on regularly spaced windows of u in [a T, b T], once one   *)
(* point of S has a score above B. The general version, for a finite family  *)
(* of coefficient functions C g (g IN G), gives a member g of the family     *)
(* (ERH_PRIMES_SELECTION_DOMINANT_WINDOWS): at a real leading point the      *)
(* coefficients sum to zero over the family, so some member has a positive   *)
(* real coefficient there (ERH_PRIMES_SELECTION_CHOOSE_COEFFICIENT). The     *)
(* case K = Q (RH_PRIMES_SELECTION_DOMINANT_WINDOWS) is its instance at a    *)
(* one-point family.                                                         *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - K = Q: there is a single coefficient function C, and no point of S is  *)
(*    real (~(Im z = &0) on S); in the general version, with a family of     *)
(*    coefficient functions, the coefficients sum to zero at a real point    *)
(*    instead. The good-phase windows for a nonzero frequency are            *)
(*    RH_PRIMES_SELECTION_COS_INTERVAL_POS; the real case is added in        *)
(*    ERH_PRIMES_SELECTION_PHASE_WINDOWS.                                    *)
(*  - The index set of the family is a FINITE carrier set G:A->bool; the     *)
(*    sum over the family is vsum G and the chosen g satisfies g IN G.       *)
(*  - A window is a closed interval, written out: x <= u /\ u <= x + l.      *)
(*  - RH_PRIMES_SELECTION_LEADING_SCORE is proved with explicit bounds (the  *)
(*    scores are affine in v); its gap is m / 4 for the explicit minimal     *)
(*    lead m.                                                                *)
(*  - For all sufficiently large T is written ?T0. !tt. T0 <= tt ==> ...     *)
(*    (tt is the log scale T).                                               *)
(*  - The argument of a complex number is the HOL Arg (in [0, 2 pi)).        *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/transcendentals.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Avoiding a finite set in an open interval.                                *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_SELECTION_AVOID = prove
 (`!s x y. FINITE s /\ x < y ==> ?z. x < z /\ z < y /\ ~(z IN s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{z:real | x < z /\ z < y}`; `s:real->bool`] FINITE_SUBSET) THEN
  ASM_REWRITE_TAC[FINITE_REAL_INTERVAL; GSYM REAL_NOT_LT; SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The exponent of the explicit formula and its real part divided by T.      *)
(* ------------------------------------------------------------------------- *)

let rh_primes_selection_phase = new_definition
 `rh_primes_selection_phase (c:real) (tt:real) (u:real) (z:complex) =
        (z - Cx(&1)) * (Cx tt - Cx u) +
        Cx c * Cx tt / Cx(&2) * (z - Cx(&1)) pow 2`;;

let rh_primes_selection_score = new_definition
 `rh_primes_selection_score (c:real) (z:complex) (v:real) =
        (Re z - &1) * (&1 - v) + c / &2 * ((Re z - &1) pow 2 - Im z pow 2)`;;

let RH_PRIMES_SELECTION_RE_PHASE = prove
 (`!c tt u z. ~(tt = &0)
              ==> Re(rh_primes_selection_phase c tt u z) =
                  rh_primes_selection_score c z (u / tt) * tt`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_primes_selection_phase; rh_primes_selection_score; GSYM CX_SUB; GSYM CX_DIV] THEN
  REWRITE_TAC[RE_ADD; RE_MUL_CX; COMPLEX_POW_2; complex_mul; RE; RE_SUB;
              IM_SUB; RE_CX; IM_CX] THEN
  UNDISCH_TAC `~(tt = &0)` THEN CONV_TAC REAL_FIELD);;

let RH_PRIMES_SELECTION_IM_PHASE = prove
 (`!c tt u z. Im(rh_primes_selection_phase c tt u z) =
              Im(rh_primes_selection_phase c tt (&0) z) - Im z * u`,
  ASM_SMT_TAC[rh_primes_selection_phase; IM_ADD; complex_mul; IM; RE_SUB; IM_SUB;
    RE_CX; IM_CX]);;

let RH_PRIMES_SELECTION_PHASE_CNJ = prove
 (`!c tt u z. rh_primes_selection_phase c tt u (cnj z) =
              cnj(rh_primes_selection_phase c tt u z)`,
  REWRITE_TAC[rh_primes_selection_phase; CNJ_ADD; CNJ_MUL; CNJ_SUB; CNJ_CX;
              CNJ_DIV; CNJ_POW]);;

let RH_PRIMES_SELECTION_SCORE_AFFINE = prove
 (`!c z v. rh_primes_selection_score c z v =
           rh_primes_selection_score c z (&0) - (Re z - &1) * v`,
  REWRITE_TAC[rh_primes_selection_score] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* For generic small positive v the scores distinguish all the given points  *)
(* except conjugates.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_SELECTION_SCORES_TIE = prove
 (`!c S y0.
        &0 < c /\ FINITE S /\ &0 < y0
        ==> ?y. &0 < y /\ y < y0 /\
                !z w. z IN S /\ w IN S /\
                      rh_primes_selection_score c z y =
                      rh_primes_selection_score c w y
                      ==> z = w \/ z = cnj w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`IMAGE (\p:complex#complex.
       (rh_primes_selection_score c (FST p) (&0) -
        rh_primes_selection_score c (SND p) (&0)) / (Re(FST p) - Re(SND p)))
      ((S:complex->bool) CROSS S)`; `&0`; `y0:real`]
    RH_PRIMES_SELECTION_AVOID) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:real` THEN
  REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `Re z = Re w` THENL
   [UNDISCH_TAC `rh_primes_selection_score c z y =
                 rh_primes_selection_score c w y` THEN
    ASM_REWRITE_TAC[rh_primes_selection_score; REAL_ARITH `a + c * (b - x) = a + c * (b - y) <=> c *
      (x - y) = &0`] THEN
    ASM_SMT_TAC[REAL_ENTIRE; REAL_SUB_0; REAL_EQ_SQUARE_ABS; COMPLEX_EQ; RE_CNJ;
      IM_CNJ];
    FIRST_X_ASSUM(MP_TAC o SPECL [`z:complex`; `w:complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `rh_primes_selection_score c z y =
                 rh_primes_selection_score c w y` THEN
    ONCE_REWRITE_TAC[RH_PRIMES_SELECTION_SCORE_AFFINE] THEN
    DISCH_TAC THEN MATCH_MP_TAC(TAUT `a ==> ~a ==> b`) THEN
    POP_ASSUM MP_TAC THEN UNDISCH_TAC `~(Re z = Re w)` THEN
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Finite maxima and positive minima.                                        *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_SELECTION_ARGMAX = prove
 (`!s:A->bool f. FINITE s /\ ~(s = {})
                 ==> ?z. z IN s /\ !w. w IN s ==> f w <= f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (f:A->real) s` SUP_FINITE) THEN
  ASM_SMT_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE]);;

let RH_PRIMES_SELECTION_FINITE_POS_MIN = prove
 (`!s:A->bool f. FINITE s /\ (!x. x IN s ==> &0 < f x)
                 ==> ?m. &0 < m /\ !x. x IN s ==> m <= f x`,
  MATCH_ACCEPT_TAC LOWER_BOUND_FINITE_SET_REAL_POS);;

(* ------------------------------------------------------------------------- *)
(* A leader with a strict lead on a whole interval of v.                     *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_SELECTION_LEADING_SCORE = prove
 (`!c B radius S rho.
        &0 < c /\ &0 < radius /\ FINITE S /\ rho IN S /\
        B < rh_primes_selection_score c rho (&0)
        ==> ?z a b gap.
              z IN S /\ &0 < a /\ a < b /\ b < radius /\ &0 < gap /\
              !v. a <= v /\ v <= b
                  ==> B + gap <= rh_primes_selection_score c z v /\
                      !w. w IN S /\ ~(w = z) /\ ~(w = cnj z)
                          ==> rh_primes_selection_score c w v + gap <=
                              rh_primes_selection_score c z v`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `K0 = sum S (\z. abs(Re z - &1)) + &1` THEN
  SUBGOAL_THEN `!z. z IN S ==> abs(Re z - &1) <= K0 - &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_POS_BOUND]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= K0` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z v y. z IN S
            ==> abs(rh_primes_selection_score c z v -
                    rh_primes_selection_score c z y) <= (K0 - &1) * abs(v - y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[RH_PRIMES_SELECTION_SCORE_AFFINE] THEN
    ASM_SIMP_TAC[REAL_ARITH `(a - x * v) - (a - x * y) = --(x * (v - y))`; REAL_ABS_NEG;
      REAL_ABS_MUL; REAL_LE_RMUL; REAL_ABS_POS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:real`; `S:complex->bool`;
                `min (radius / &2)
                     ((rh_primes_selection_score c rho (&0) - B) / K0)`]
    RH_PRIMES_SELECTION_SCORES_TIE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV];
    REWRITE_TAC[REAL_LT_MIN] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:real` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `B < rh_primes_selection_score c rho y` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`rho:complex`; `y:real`; `&0`]) THEN
    UNDISCH_TAC `y < (rh_primes_selection_score c rho (&0) - B) / K0` THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_ARITH `&1 <= K0 ==> &0 < K0`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:complex->bool`; `\z. rh_primes_selection_score c z y`]
    RH_PRIMES_SELECTION_ARGMAX) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`{w | w IN S /\ ~(w = z) /\ ~(w = cnj z)}`;
    `\w. rh_primes_selection_score c z y - rh_primes_selection_score c w y`]
    RH_PRIMES_SELECTION_FINITE_POS_MIN) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:real` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC `m = min m1 (rh_primes_selection_score c z y - B)` THEN
  SUBGOAL_THEN `&0 < m` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `eta_r = min (radius / &2) (m / (&4 * K0))` THEN
  SUBGOAL_THEN `&0 < eta_r /\ eta_r <= radius / &2 /\ K0 * eta_r <= m / &4`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "eta_r" THEN REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `K0 * m / (&4 * K0)` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_LE_LMUL];
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&1 <= K0` THEN
        CONV_TAC REAL_FIELD]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`z:complex`; `y + eta_r / &2`; `y + eta_r`; `m / &4`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `v:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(K0 - &1) * abs(v - y) <= m / &4` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `K0 * eta_r` THEN
    ASM_SMT_TAC[REAL_LE_MUL2];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`z:complex`; `v:real`; `y:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`w:complex`; `v:real`; `y:real`]) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Good-phase windows and the leading term.                                  *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_SELECTION_COS_SHIFT = prove
 (`!n s. integer n ==> cos(--((&2 * pi) * n) - s) = cos s`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `--a - s = --(a + s)`; COS_NEG; COS_ADD; COS_INTEGER_2PI;
    SIN_INTEGER_2PI] THEN REAL_ARITH_TAC);;

let RH_PRIMES_SELECTION_COS_INTERVAL_POS_LEMMA = prove
 (`!gm. &0 < gm
           ==> !theta t. ?x. t <= x /\
                             x + pi / (&3 * gm) <=
                             t + (&2 * pi / gm + pi / (&3 * gm)) /\
                             !u. x <= u /\ u <= x + pi / (&3 * gm)
                                 ==> &1 / &2 <= cos(theta - gm * u)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `n = floor((gm * t - theta) / (&2 * pi)) + &1` THEN
  SUBGOAL_THEN
   `integer n /\ (gm * t - theta) / (&2 * pi) < n /\
    n <= (gm * t - theta) / (&2 * pi) + &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FLOOR; INTEGER_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * pi` ASSUME_TAC THENL
   [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `(theta + (&2 * pi) * n) / gm` THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN
  UNDISCH_TAC `(gm * t - theta) / (&2 * pi) < n` THEN
  UNDISCH_TAC `n <= (gm * t - theta) / (&2 * pi) + &1` THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LE_RDIV_EQ;
               REAL_ARITH `n <= x + &1 <=> n - &1 <= x`] THEN
  REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_ARITH `a + c <= t + d + c <=> a <= t + d`; REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `(t + &2 * pi / gm) * gm = t * gm + &2 * pi` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < gm` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `gm * u <= theta + (&2 * pi) * n + pi / &3` ASSUME_TAC THENL
     [UNDISCH_TAC `u <= (theta + (&2 * pi) * n) / gm + pi / (&3 * gm)` THEN
      SUBGOAL_THEN `(theta + (&2 * pi) * n) / gm + pi / (&3 * gm) =
                    (theta + (&2 * pi) * n + pi / &3) / gm` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < gm` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `theta - gm * u =
                  --((&2 * pi) * n) - (gm * u - theta - (&2 * pi) * n)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[RH_PRIMES_SELECTION_COS_SHIFT; COS_PI3; COS_MONO_LE]]);;

let RH_PRIMES_SELECTION_COS_INTERVAL_POS = prove
 (`!gm. ~(gm = &0)
        ==> ?L l. &0 < L /\ &0 < l /\
                  !theta t. ?x. t <= x /\ x + l <= t + L /\
                                !u. x <= u /\ u <= x + l
                                    ==> &1 / &2 <= cos(theta - gm * u)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `&2 * pi / abs gm + pi / (&3 * abs gm)` THEN
  EXISTS_TAC `pi / (&3 * abs gm)` THEN
  SUBGOAL_THEN `&0 < abs gm` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * pi / abs gm /\ &0 < pi / (&3 * abs gm)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; PI_POS; REAL_ARITH `&0 < &2`;
                 REAL_ARITH `&0 < &3`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_ADD] THEN
  MP_TAC(SPEC `abs gm` RH_PRIMES_SELECTION_COS_INTERVAL_POS_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `&0 < gm` THENL
   [SUBGOAL_THEN `abs gm = gm` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                                          REWRITE_TAC[th]) THENL
     [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs gm = --gm` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                                          REWRITE_TAC[th]) THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`--theta`; `t:real`]) THEN
  ASM_SMT_TAC[COS_NEG]);;

let RH_PRIMES_SELECTION_LEADING_TERM = prove
 (`!A e. &1 / &2 <= cos(Arg A + Im e)
         ==> norm A / &2 * exp(Re e) <= Re(A * cexp e)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV) [CONJUNCT2(CONJUNCT2(SPEC_ALL ARG))] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; GSYM CEXP_ADD; RE_MUL_CX; RE_CEXP; IM_ADD; RE_ADD; IM_MUL_II;
    RE_MUL_II; RE_CX; IM_CX; REAL_NEG_0; REAL_ADD_LID;
    REAL_ARITH `n / &2 * e <= n * e * c <=> &0 <= (n * e) * (c - &1 / &2)`] THEN
  ASM_SMT_TAC[REAL_LE_MUL; NORM_POS_LE; REAL_EXP_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* Strict dominance of the score gives the lower bound for good phases.      *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_SELECTION_SUM_LOWER_BOUND = prove
 (`!c S z C B gap.
        FINITE S /\ z IN S /\ ~(C z = Cx(&0)) /\ C(cnj z) = cnj(C z) /\
        &0 < gap
        ==> ?T0. !tt u.
              T0 <= tt /\
              B + gap <= rh_primes_selection_score c z (u / tt) /\
              (!w. w IN S /\ ~(w = z) /\ ~(w = cnj z)
                   ==> rh_primes_selection_score c w (u / tt) + gap <=
                       rh_primes_selection_score c z (u / tt)) /\
              &1 / &2 <= cos(Arg(C z) + Im(rh_primes_selection_phase c tt u z))
              ==> exp(B * tt) <=
                  sum S (\w. Re(C w * cexp(rh_primes_selection_phase c tt u w)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `K = sum (S DELETE z) (\w. norm((C:complex->complex) w))` THEN
  EXISTS_TAC `max (&1) ((&2 * (&1 + K)) / (norm((C:complex->complex) z) * gap))` THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < tt` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= exp(rh_primes_selection_score c z (u / tt) * tt) /\ &0 <= exp(--gap * tt) * exp(rh_primes_selection_score c z (u / tt) * tt)` STRIP_ASSUME_TAC THENL
   [SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + K) * exp(--gap * tt) <= norm((C:complex->complex) z) / &2`
  ASSUME_TAC THENL
   [SIMP_TAC[REAL_EXP_NEG; REAL_MUL_LNEG; GSYM real_div; REAL_LE_LDIV_EQ; REAL_EXP_POS_LT] THEN
    TRANS_TAC REAL_LE_TRANS `norm((C:complex->complex) z) / &2 * (&1 + gap * tt)` THEN
    ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_LT_MUL; REAL_LE_LMUL; REAL_EXP_LE_X; COMPLEX_NORM_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. s + gap <= rh_primes_selection_score c z (u / tt)
                    ==> exp(s * tt) <= exp(--gap * tt) * exp(rh_primes_selection_score c z (u / tt) * tt)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
    MP_TAC(SPECL [`s + gap`; `rh_primes_selection_score c z (u / tt)`; `tt:real`]
      REAL_LE_RMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `--(K * (exp(--gap * tt) * exp(rh_primes_selection_score c z (u / tt) * tt))) <=
    sum (S DELETE z)
      (\w. Re((C:complex->complex) w * cexp(rh_primes_selection_phase c tt u w)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[GSYM SUM_RMUL; GSYM SUM_NEG] THEN
    MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN
    X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
    ASM_CASES_TAC `w = cnj z` THENL
     [ASM_SMT_TAC[RH_PRIMES_SELECTION_PHASE_CNJ; CNJ_CEXP; CNJ_MUL; RE_CNJ; REAL_LE_MUL;
        NORM_POS_LE; RH_PRIMES_SELECTION_RE_PHASE;
          RH_PRIMES_SELECTION_LEADING_TERM];
      TRANS_TAC REAL_LE_TRANS `--norm((C:complex->complex) w * cexp(rh_primes_selection_phase c tt u
        w))` THEN
      ASM_SMT_TAC[REAL_LE_NEG2; COMPLEX_NORM_MUL; NORM_CEXP; REAL_LE_LMUL;
        RH_PRIMES_SELECTION_RE_PHASE; COMPLEX_NORM_GE_RE_IM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\w. Re((C:complex->complex) w * cexp(rh_primes_selection_phase c tt u w))`;
    `S:complex->bool`; `z:complex`] SUM_DELETE) THEN
  MP_TAC(SPECL [`(&1 + K) * exp(--gap * tt)`; `norm((C:complex->complex) z) / &2`;
                `exp(rh_primes_selection_score c z (u / tt) * tt)`] REAL_LE_RMUL) THEN
  ASM_SMT_TAC[RH_PRIMES_SELECTION_RE_PHASE; RH_PRIMES_SELECTION_LEADING_TERM]);;

(* ------------------------------------------------------------------------- *)
(* Good-phase windows of positive length in every block, including the real  *)
(* case.                                                                     *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_SELECTION_PHASE_WINDOWS = prove
 (`!(c:real) (z:complex) (A:complex).
        (Im z = &0 ==> Arg A = &0)
        ==> ?L l. &0 < L /\ &0 < l /\
                  !tt t. ?x. t <= x /\ x + l <= t + L /\
                             !u. x <= u /\ u <= x + l
                                 ==> &1 / &2 <=
                                     cos(Arg A +
                                         Im(rh_primes_selection_phase c tt u z))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `Im z = &0` THENL
   [EXISTS_TAC `&1` THEN EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN
    REPEAT GEN_TAC THEN EXISTS_TAC `t:real` THEN
    REWRITE_TAC[REAL_LE_REFL] THEN X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `Im(rh_primes_selection_phase c tt u z) = &0` SUBST1_TAC THENL
     [SUBGOAL_THEN `z = Cx(Re z)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX];
        REWRITE_TAC[rh_primes_selection_phase; GSYM CX_SUB; GSYM CX_MUL;
                    GSYM CX_DIV; GSYM CX_POW; GSYM CX_ADD; IM_CX]];
      ASM_SIMP_TAC[REAL_ADD_RID; COS_0] THEN REAL_ARITH_TAC];
    MP_TAC(SPEC `Im z` RH_PRIMES_SELECTION_COS_INTERVAL_POS) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `L:real` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:real` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`Arg A + Im(rh_primes_selection_phase c tt (&0) z)`; `t:real`]) THEN
    ASM_SMT_TAC[RH_PRIMES_SELECTION_IM_PHASE]]);;

(* ------------------------------------------------------------------------- *)
(* Choice of a member with a usable coefficient.                             *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_SELECTION_CHOOSE_COEFFICIENT = prove
 (`!(G:A->bool) (C:A->complex->complex) (z:complex).
        FINITE G /\
        (?g. g IN G /\ ~(C g z = Cx(&0))) /\
        (!g. g IN G ==> C g (cnj z) = cnj(C g z)) /\
        (Im z = &0 ==> vsum G (\g. C g z) = Cx(&0))
        ==> ?g. g IN G /\ ~(C g z = Cx(&0)) /\
                (Im z = &0 ==> Arg(C g z) = &0)`,
  ASM_SMT_TAC[real; REAL_CNJ; ARG_EQ_0; RE_CX; SUM_POS_EQ_0; SUM_NEG; RE_VSUM]);;

(* ------------------------------------------------------------------------- *)
(* Regularly spaced good windows (a finite family of weights).               *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_SELECTION_DOMINANT_WINDOWS = prove
 (`!(c:real) (B:real) (radius:real) (S:complex->bool) (rho:complex)
    (G:A->bool) (C:A->complex->complex).
        &0 < c /\ &0 < radius /\ FINITE S /\ rho IN S /\
        B < rh_primes_selection_score c rho (&0) /\ FINITE G /\
        (!z. z IN S ==> ?g. g IN G /\ ~(C g z = Cx(&0))) /\
        (!z g. z IN S /\ g IN G ==> C g (cnj z) = cnj(C g z)) /\
        (!z. z IN S /\ Im z = &0 ==> vsum G (\g. C g z) = Cx(&0))
        ==> ?g a b L l.
              g IN G /\ &0 < a /\ a < b /\ b < radius /\ &0 < L /\ &0 < l /\
              ?T0. !tt. T0 <= tt
                ==> !t. a * tt <= t /\ t + L <= b * tt
                    ==> ?x. t <= x /\ x + l <= t + L /\
                            !u. x <= u /\ u <= x + l
                                ==> exp(B * tt) <=
                                    sum S (\z. Re(C g z *
                                      cexp(rh_primes_selection_phase c tt u z)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PRIMES_SELECTION_LEADING_SCORE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` (X_CHOOSE_THEN `a:real`
    (X_CHOOSE_THEN `b:real` (X_CHOOSE_THEN `gap:real` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPEC_ALL ERH_PRIMES_SELECTION_CHOOSE_COEFFICIENT) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:real`; `z:complex`; `(C:A->complex->complex) g z`]
    ERH_PRIMES_SELECTION_PHASE_WINDOWS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:real` (X_CHOOSE_THEN `l:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "win"))))) THEN
  MP_TAC(ISPECL [`c:real`; `S:complex->bool`; `z:complex`;
                 `(C:A->complex->complex) g`; `B:real`; `gap:real`]
    RH_PRIMES_SELECTION_SUM_LOWER_BOUND) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `T1:real`) THEN
  MAP_EVERY EXISTS_TAC [`g:A`; `a:real`; `b:real`; `L:real`; `l:real`] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `max T1 (&1)` THEN
  X_GEN_TAC `tt:real` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  USE_THEN "win" (MP_TAC o SPECL [`tt:real`; `t:real`]) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Regularly spaced good windows (single weight): the family of one member   *)
(* without real points.                                                      *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_SELECTION_DOMINANT_WINDOWS = prove
 (`!c B radius S rho C.
        &0 < c /\ &0 < radius /\ FINITE S /\ rho IN S /\
        B < rh_primes_selection_score c rho (&0) /\
        (!z. z IN S ==> ~(C z = Cx(&0))) /\
        (!z. z IN S ==> C(cnj z) = cnj(C z)) /\
        (!z. z IN S ==> ~(Im z = &0))
        ==> ?a b L l. &0 < a /\ a < b /\ b < radius /\ &0 < L /\ &0 < l /\
              ?T0. !tt. T0 <= tt
                ==> !t. a * tt <= t /\ t + L <= b * tt
                    ==> ?x. t <= x /\ x + l <= t + L /\
                            !u. x <= u /\ u <= x + l
                                ==> exp(B * tt) <=
                                    sum S (\z. Re(C z *
                                      cexp(rh_primes_selection_phase c tt u z)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:real`; `B:real`; `radius:real`; `S:complex->bool`;
                 `rho:complex`; `(:1)`; `\g:1. (C:complex->complex)`]
    ERH_PRIMES_SELECTION_DOMINANT_WINDOWS) THEN
  ASM_SIMP_TAC[FINITE_1; IN_UNIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]);;
