(* ========================================================================= *)
(* The theta kernel of Kudla-Millson type on the lattice of integral binary  *)
(* quadratic forms: the Gaussian majorant, absolute and locally uniform      *)
(* convergence of the sums, the expansion over the discriminants, and        *)
(* continuity.                                                               *)
(*                                                                           *)
(* For a form q = (a,b,c) and a point z = x + i y of the upper half-plane    *)
(* put Q = form_qz q z = |a z^2 + b z + c|^2 / y^2, D = form_disc q =        *)
(* b^2 - 4 a c and                                                           *)
(*                                                                           *)
(*   A = a y,   B = 2 a x + b,   C = (a x^2 + b x + c) / y.                  *)
(*                                                                           *)
(* Then Q = (A - C)^2 + B^2, Q - D = (A + C)^2, and                          *)
(*                                                                           *)
(*   E = 2 Q - D = 2 A^2 + B^2 + 2 C^2                                       *)
(*                                                                           *)
(* is the majorant of Siegel: a positive definite quadratic form in (a,b,c)  *)
(* whose coefficients depend continuously on z. For a bounded weight W the   *)
(* terms of the kernel theta_km_gen m W w z and of the sums km_coeff W D t z *)
(* and sg_coeff W D t z over the forms of one discriminant are at most       *)
(* K (1 + E)^n exp(-c E) in absolute value, where K and c > 0 depend         *)
(* continuously on the parameters. Everything here follows from that.        *)
(*                                                                           *)
(* Main results:                                                             *)
(*   FORM_QZ_MAJORANT_COMPACT: on a compact subset of the upper half-plane   *)
(*     e (a^2 + b^2 + c^2) <= E with one e > 0.                              *)
(*   KM_GAUSS_BOUND_COMPACT: on such a set (1 + E)^n exp(-c0 E) is at most   *)
(*     K exp(-c (a^2 + b^2 + c^2)).                                          *)
(*   KM_NORMALLY_SUMMABLE: a family of functions g q on a parameter space    *)
(*     with |g q p| <= K(p) (1 + E)^n exp(-c(p) E) at z = z(p), for          *)
(*     continuous K, c > 0 and z into the upper half-plane, is normally      *)
(*     summable (every point has a neighbourhood with a summable majorant).  *)
(*   KM_TERM_SUMMABLE, KM_COEFF_SUMMABLE, SG_COEFF_SUMMABLE,                 *)
(*   KM_SCHWARTZ_SUMMABLE: the sums converge absolutely at every point.      *)
(*   THETA_KM_GEN_EXPANSION: the kernel is the sum over the discriminants D  *)
(*     of e(-D w / m) km_coeff W D (4 pi Im w / m) z, e(x) = exp(2 pi i x).  *)
(*   CONTINUOUS_ON_FORM_QZ: Q is continuous in z.                            *)
(*   THETA_KM_GEN_CONTINUOUS, KM_COEFF_CONTINUOUS: the kernel is jointly     *)
(*     continuous in (w,z), and the sum km_coeff W D t z over the forms of   *)
(*     one discriminant is jointly continuous in (t,z), t > 0.               *)
(*   KMLIM_COEFF_CONTINUOUS: km_coeff W D t is continuous in z, t > 0 fixed. *)
(*                                                                           *)
(* Sources: C. L. Siegel, Indefinite quadratische Formen und                 *)
(* Funktionentheorie I (the majorant); S. Kudla, J. Millson, The theta       *)
(* correspondence and harmonic forms I; J. H. Bruinier, J. Funke, Traces of  *)
(* CM values of modular functions (the kernel and its convergence).          *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 33 theorems of this file are kept.  *)

needs "Modular/ternary_theta.ml";;
needs "Multivariate/gaussian_sums.ml";;
needs "Modular/family_derivatives.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The coefficients of a form against its coordinates A = a y,               *)
(* B = 2 a x + b, C = (a x^2 + b x + c) / y at a point x + i y with          *)
(* Y <= y <= R and |x| <= R: a = A / y, b = B - 2 x a, c = y C - x b - x^2 a *)
(* give a^2 <= E / (2 Y^2), b^2 <= 2 E + 8 R^2 a^2 and                       *)
(* c^2 <= 3 (R^2 E / 2 + R^2 b^2 + R^4 a^2) for E = 2 A^2 + B^2 + 2 C^2.     *)
(* ------------------------------------------------------------------------- *)

let KMS_COEFF_BOUND = prove
 (`!Y R. &0 < Y
         ==> ?K. &0 < K /\
                 !a b c x (y:real).
                    Y <= y /\ y <= R /\ abs x <= R
                    ==> a pow 2 + b pow 2 + c pow 2 <=
                        K * (&2 * (a * y) pow 2 + (&2 * a * x + b) pow 2 +
                             &2 * ((a * x pow 2 + b * x + c) / y) pow 2)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `ka = inv(&2 * Y pow 2)` THEN
  ABBREV_TAC `kb = &2 + &8 * R pow 2 * ka` THEN
  ABBREV_TAC `kc = &3 * (R pow 2 / &2 + R pow 2 * kb + R pow 4 * ka)` THEN
  SUBGOAL_THEN `&0 < &2 * Y pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT; REAL_OF_NUM_LT; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ka` ASSUME_TAC THENL
   [EXPAND_TAC "ka" THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= R pow 2 /\ &0 <= R pow 4` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < kb` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= kc` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  EXISTS_TAC `ka + kb + kc:real` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `C = (a * x pow 2 + b * x + c) / y` THEN
  SUBGOAL_THEN `c = y * C - b * x - a * x pow 2` SUBST1_TAC THENL
   [EXPAND_TAC "C" THEN
    SUBGOAL_THEN `~(y = &0)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC
   `E = &2 * (a * y) pow 2 + (&2 * a * x + b) pow 2 + &2 * C pow 2` THEN
  SUBGOAL_THEN
   `&0 <= E /\ &2 * (a * y) pow 2 <= E /\ (&2 * a * x + b) pow 2 <= E /\
    C pow 2 <= E / &2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Y pow 2 <= y pow 2 /\ y pow 2 <= R pow 2 /\ x pow 2 <= R pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_SQUARE_ABS];
    ALL_TAC] THEN
  SUBGOAL_THEN `x pow 4 <= R pow 4` ASSUME_TAC THENL
   [SUBST1_TAC(REAL_ARITH `x pow 4 = (x pow 2) pow 2`) THEN
    SUBST1_TAC(REAL_ARITH `R pow 4 = (R pow 2) pow 2`) THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= a pow 2 /\ &0 <= b pow 2 /\ &0 <= C pow 2 /\
    &0 <= x pow 2 /\ &0 <= x pow 4 /\ &0 <= y pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `a pow 2 <= ka * E` ASSUME_TAC THENL
   [EXPAND_TAC "ka" THEN
    ASM_SIMP_TAC[REAL_ARITH `inv x * y = y / x`; REAL_LE_RDIV_EQ] THEN
    MP_TAC(SPECL [`a pow 2`; `Y pow 2`; `y pow 2`] REAL_LE_LMUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `b pow 2 <= kb * E` ASSUME_TAC THENL
   [MP_TAC(SPECL [`x pow 2`; `R pow 2`; `a pow 2`; `ka * E:real`]
      REAL_LE_MUL2) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "kb" THEN
    MP_TAC(SPEC `b + &4 * a * x` REAL_LE_POW_2) THEN
    UNDISCH_TAC `(&2 * a * x + b) pow 2 <= E` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(y * C - b * x - a * x pow 2) pow 2 <= kc * E`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`y pow 2`; `R pow 2`; `C pow 2`; `E / &2`]
      REAL_LE_MUL2) THEN
    MP_TAC(SPECL [`x pow 2`; `R pow 2`; `b pow 2`; `kb * E:real`]
      REAL_LE_MUL2) THEN
    MP_TAC(SPECL [`x pow 4`; `R pow 4`; `a pow 2`; `ka * E:real`]
      REAL_LE_MUL2) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "kc" THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t REAL_LE_POW_2))
     [`y * C + b * x`; `y * C + a * x pow 2`; `a * x pow 2 - b * x`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The majorant 2 Q - D = 2 A^2 + B^2 + 2 C^2 is a positive definite form in *)
(* the coefficients (a,b,c), uniformly on compact subsets of the upper       *)
(* half-plane.                                                               *)
(* ------------------------------------------------------------------------- *)

let FORM_QZ_MAJORANT_COMPACT = prove
 (`!k. compact k /\ k SUBSET upper_halfplane
       ==> ?e. &0 < e /\
               !a b c z.
                   z IN k
                   ==> e * (real_of_int a pow 2 + real_of_int b pow 2 +
                            real_of_int c pow 2)
                       <= &2 * form_qz (a,b,c) z -
                          real_of_int(form_disc(a,b,c))`,
  GEN_TAC THEN ASM_CASES_TAC `k:complex->bool = {}` THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_UPPER_HALFPLANE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Im`; `k:complex->bool`] CONTINUOUS_ATTAINS_INF) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[o_DEF; IM_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT THEN
    REWRITE_TAC[DIMINDEX_2] THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[bounded] THEN DISCH_THEN(X_CHOOSE_TAC `R:real`) THEN
  MP_TAC(SPECL [`Im z0`; `R:real`] KMS_COEFF_BOUND) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `inv K` THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[REAL_ARITH `inv K * x = x / K`] THEN
  ASM_SMT_TAC[REAL_LE_LDIV_EQ; FORM_QZ_MAJORANT; COMPLEX_NORM_GE_RE_IM]);;

(* ------------------------------------------------------------------------- *)
(* A power of 1 + E against the Gaussian in E = 2 Q - D: on a compact subset *)
(* of the upper half-plane (1 + E)^n exp(-c0 E) is at most a constant times  *)
(* a Gaussian in the coefficients, by x^n exp(-x) <= n! at                   *)
(* x = (c0 / 2) (1 + E).                                                     *)
(* ------------------------------------------------------------------------- *)

let KM_GAUSS_BOUND_COMPACT = prove
 (`!k c0 n.
        compact k /\ k SUBSET upper_halfplane /\ &0 < c0
        ==> ?K c. &0 <= K /\ &0 < c /\
                  !a b c' z.
                      z IN k
                      ==> (&1 + &2 * form_qz (a,b,c') z -
                           real_of_int(form_disc(a,b,c'))) pow n *
                          exp(--(c0 * (&2 * form_qz (a,b,c') z -
                                       real_of_int(form_disc(a,b,c')))))
                          <= K * exp(--(c * (real_of_int a pow 2 +
                                             real_of_int b pow 2 +
                                             real_of_int c' pow 2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL FORM_QZ_MAJORANT_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`&(FACT n) * (&2 / c0) pow n * exp(c0 / &2)`; `c0 / &2 * e`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_EXP_POS_LE; REAL_LE_DIV;
     REAL_POW_LE];
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:int`; `b:int`; `c':int`; `z:complex`]) THEN
  ABBREV_TAC `S = real_of_int a pow 2 + real_of_int b pow 2 +
                  real_of_int c' pow 2` THEN
  ABBREV_TAC `E = &2 * form_qz (a,b,c') z -
                  real_of_int(form_disc(a,b,c'))` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(&1 + E) pow n * exp(--(c0 * E)) =
    ((&2 / c0) pow n * exp(c0 / &2)) *
    ((c0 / &2 * (&1 + E)) pow n * exp(--(c0 / &2 * (&1 + E)))) *
    exp(--(c0 / &2 * E))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(&1 + E) pow n = (&2 / c0) pow n * (c0 / &2 * (&1 + E)) pow n /\
      exp(--(c0 * E)) =
      exp(c0 / &2) * exp(--(c0 / &2 * (&1 + E))) * exp(--(c0 / &2 * E))`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[GSYM REAL_POW_MUL; GSYM REAL_EXP_ADD] THEN CONJ_TAC THENL
       [AP_THM_TAC THEN AP_TERM_TAC THEN UNDISCH_TAC `&0 < c0` THEN
        CONV_TAC REAL_FIELD;
        AP_TERM_TAC THEN REAL_ARITH_TAC];
      REWRITE_TAC[REAL_MUL_AC]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(f * p * q) * g:real = (p * q) * f * g`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SMT_TAC[REAL_LE_MUL; REAL_EXP_POS_LE;
    REAL_LE_DIV; REAL_POW_LE; REAL_LE_MUL2;
    REAL_POW_EXP_BOUND; REAL_EXP_MONO_LE; REAL_LE_NEG2; REAL_MUL_ASSOC;
      REAL_LE_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* Q, Q - D and the majorant 2 Q - D are not negative.                       *)
(* ------------------------------------------------------------------------- *)

let KMS_FORM_QZ_POS = prove
 (`!q z. &0 < Im z
         ==> &0 <= form_qz q z /\
             &0 <= form_qz q z - real_of_int(form_disc q) /\
             &0 <= &2 * form_qz q z - real_of_int(form_disc q)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  ASM_SMT_TAC[FORM_QZ_SUB_DISC; REAL_LE_POW_2; FORM_QZ]);;

(* ------------------------------------------------------------------------- *)
(* The master lemma of the sums: a family of functions g q on a parameter    *)
(* space, indexed by forms q, with                                           *)
(*   |g q p| <= K(p) (1 + E)^n exp(-c(p) E),   E = 2 Q(q,z(p)) - D(q),       *)
(* for continuous z (into the upper half-plane), c > 0 and K, is normally    *)
(* summable: near a point p0 the point z(p) stays in a closed disc of the    *)
(* upper half-plane, c(p) >= c(p0) / 2 and K(p) <= |K(p0)| + 1, and the      *)
(* terms are bounded by a Gaussian in the coefficients of q.                 *)
(* ------------------------------------------------------------------------- *)

let KM_NORMALLY_SUMMABLE = prove
 (`!(g:int#int#int->real^N->complex) k s (zz:real^N->complex) c K n.
        zz continuous_on s /\ (!p. p IN s ==> zz p IN upper_halfplane) /\
        (\p. lift(c p)) continuous_on s /\ (!p. p IN s ==> &0 < c p) /\
        (\p. lift(K p)) continuous_on s /\
        (!q p. q IN k /\ p IN s
               ==> norm(g q p) <=
                   K p *
                   (&1 + &2 * form_qz q (zz p) - real_of_int(form_disc q))
                   pow n *
                   exp(--(c p * (&2 * form_qz q (zz p) -
                                 real_of_int(form_disc q)))))
        ==> normally_summable k s g`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  INTRO_TAC "!g k s zz c K n; zc zu cc cp kc bd" THEN
  REWRITE_TAC[normally_summable] THEN
  X_GEN_TAC `p0:real^N` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < Im(zz(p0:real^N)) /\ &0 < c p0` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`cball(zz(p0:real^N):complex,Im(zz p0) / &2)`;
                `c(p0:real^N) / &2`; `n:num`] KM_GAUSS_BOUND_COMPACT) THEN
  REWRITE_TAC[COMPACT_CBALL] THEN
  SUBGOAL_THEN
   `!z'. dist(zz(p0:real^N),z') <= Im(zz p0) / &2 ==> &0 < Im z'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[dist; COMPLEX_NORM_GE_RE_IM; IM_SUB];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBSET; IN_CBALL; IN_UPPER_HALFPLANE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IN_CBALL] THEN
  DISCH_THEN(X_CHOOSE_THEN `K1:real` (X_CHOOSE_THEN `c1:real`
    STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "zc" (MP_TAC o SPEC `p0:real^N` o
    REWRITE_RULE[continuous_on]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Im(zz(p0:real^N)) / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "cc" (MP_TAC o SPEC `p0:real^N` o
    REWRITE_RULE[continuous_on; DIST_LIFT]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c(p0:real^N) / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "kc" (MP_TAC o SPEC `p0:real^N` o
    REWRITE_RULE[continuous_on; DIST_LIFT]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `&1`) THEN REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_THEN `d3:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ball(p0:real^N,min d1 (min d2 d3))` THEN
  EXISTS_TAC
   `\q:int#int#int.
       ((abs(K(p0:real^N)) + &1) * K1) *
       exp(--(c1 * (real_of_int(FST q) pow 2 +
                    real_of_int(FST(SND q)) pow 2 +
                    real_of_int(SND(SND q)) pow 2)))` THEN
  ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL; REAL_LT_MIN] THEN
  REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\q:int#int#int.
         lift(((abs(K(p0:real^N)) + &1) * K1) *
              exp(--(c1 * (real_of_int(FST q) pow 2 +
                           real_of_int(FST(SND q)) pow 2 +
                           real_of_int(SND(SND q)) pow 2))))`;
      `k:int#int#int->bool`; `(abs(K(p0:real^N)) + &1) * K1`;
      `c1:real`; `c1:real`; `c1:real`; `&0`; `\i:int. &0`;
      `\(i:int) (j:int). &0`] FAMILY_SUMMABLE_GAUSSIAN_INT_TRIPLES) THEN
    ASM_SMT_TAC[NORM_LIFT; REAL_LE_MUL;
      REAL_EXP_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c':int`; `p:real^N`] THEN
  ONCE_REWRITE_TAC[DIST_SYM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPECL [`a:int`; `b:int`; `c':int`; `(zz:real^N->complex) p`]) THEN
  ANTS_TAC THENL
   [ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REMOVE_THEN "bd"
   (MP_TAC o SPECL [`(a,b,c'):int#int#int`; `p:real^N`]) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC `E = &2 * form_qz (a,b,c') ((zz:real^N->complex) p) -
                  real_of_int(form_disc(a,b,c'))` THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MATCH_MP_TAC(MATCH_MP (REAL_ARITH
     `x <= y ==> y <= z ==> x <= z`) th1) THEN
    TRANS_TAC REAL_LE_TRANS `(abs(K(p0:real^N)) + &1) * (&1 + E) pow n *
      exp(--(c(p:real^N) * E))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL; REAL_EXP_POS_LE; REAL_POW_LE;
        KMS_FORM_QZ_POS];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(MATCH_MP (REAL_ARITH
     `v <= z ==> u <= v ==> u <= z`) th2))) THEN
  ASM_SMT_TAC[REAL_POW_LE; REAL_EXP_MONO_LE; REAL_LE_NEG2;
    REAL_LE_RMUL; KMS_FORM_QZ_POS]);;

(* ------------------------------------------------------------------------- *)
(* The terms against the majorant. With E = 2 Q - D and 0 <= Q - D <= E:     *)
(*   |W q km_term m q w z| <= B (4 v / m + 1 / (2 pi)) (1 + E)               *)
(*                            exp(-(2 pi v / m) E),          v = Im w,       *)
(* and on the forms of discriminant D, where exp(-t Q) =                     *)
(* exp(-t D / 2) exp(-(t / 2) E):                                            *)
(*   |W q km_schwartz t q z| <= B (t / pi + 1 / (2 pi)) exp(-t D / 2)        *)
(*                              (1 + E) exp(-(t / 2) E),                     *)
(*   |W q exp(-t Q)| <= B exp(-t D / 2) exp(-(t / 2) E).                     *)
(* ------------------------------------------------------------------------- *)

let KMS_REAL_BOUND = prove
 (`!n B t i Q D (r:real).
        &0 <= n /\ n <= B /\ &0 <= t /\ &0 <= i /\
        &0 <= Q /\ &0 <= Q - D /\ &0 <= r
        ==> n * abs(t * (Q - D) - i) * r <=
            (B * (t + i)) * (&1 + &2 * Q - D) pow 1 * r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_POW_1; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  MP_TAC(SPECL [`t:real`; `Q - D:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`t:real`; `Q:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`i:real`; `Q:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`i:real`; `Q - D:real`] REAL_LE_MUL) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let KMS_KM_TERM_BOUND = prove
 (`!m W B q w z.
        &0 < m /\ (!q. norm(W q) <= B) /\ &0 < Im w /\ &0 < Im z
        ==> norm(W q * km_term m q w z) <=
            (B * (&4 * Im w / m + inv(&2 * pi))) *
            (&1 + &2 * form_qz q z - real_of_int(form_disc q)) pow 1 *
            exp(--((&2 * pi * Im w / m) *
                   (&2 * form_qz q z - real_of_int(form_disc q))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; KM_TERM_NORM] THEN
  ASM_SMT_TAC[KMS_FORM_QZ_POS; KMS_REAL_BOUND; NORM_POS_LE; REAL_EXP_POS_LE;
    REAL_LE_INV_EQ; REAL_LE_DIV; PI_POS_LE; REAL_MUL_ASSOC]);;

let KMS_EXP_SPLIT = prove
 (`!q D t z.
        form_disc q = D
        ==> exp(--(t * form_qz q z)) =
            exp(--(t * real_of_int D / &2)) *
            exp(--(t / &2 * (&2 * form_qz q z - real_of_int(form_disc q))))`,
  ASM_SMT_TAC[REAL_EXP_ADD]);;

let KMS_KM_COEFF_BOUND = prove
 (`!W B D q t z.
        (!q. norm(W q) <= B) /\ form_disc q = D /\ &0 < t /\ &0 < Im z
        ==> norm(W q * Cx(km_schwartz t q z)) <=
            (B * (t / pi + inv(&2 * pi)) * exp(--(t * real_of_int D / &2))) *
            (&1 + &2 * form_qz q z - real_of_int(form_disc q)) pow 1 *
            exp(--(t / &2 *
                   (&2 * form_qz q z - real_of_int(form_disc q))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; km_schwartz; REAL_ABS_MUL;
              REAL_ABS_EXP] THEN
  MP_TAC(SPEC_ALL KMS_FORM_QZ_POS) THEN
  MP_TAC(SPECL
   [`norm((W:int#int#int->complex) q)`; `B:real`; `t / pi`;
    `inv(&2 * pi)`; `form_qz q z`; `real_of_int(form_disc q)`;
    `exp(--(t * form_qz q z))`]
   KMS_REAL_BOUND) THEN
  ASM_SIMP_TAC[NORM_POS_LE; REAL_EXP_POS_LE; REAL_LE_INV_EQ; REAL_LE_DIV;
    REAL_LE_MUL; REAL_LT_IMP_LE; REAL_POS; PI_POS_LE; KMS_EXP_SPLIT;
    REAL_MUL_AC]);;

let KMS_SG_COEFF_BOUND = prove
 (`!W B D q t z.
        (!q. norm(W q) <= B) /\ form_disc q = D
        ==> norm(W q * Cx(exp(--(t * form_qz q z)))) <=
            (B * exp(--(t * real_of_int D / &2))) *
            (&1 + &2 * form_qz q z - real_of_int(form_disc q)) pow 0 *
            exp(--(t / &2 *
                   (&2 * form_qz q z - real_of_int(form_disc q))))`,
  ASM_SMT_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_EXP; real_pow;
    REAL_MUL_LID; KMS_EXP_SPLIT; REAL_MUL_ASSOC; REAL_LE_RMUL]);;

(* ------------------------------------------------------------------------- *)
(* Summability at a point: a family of complex numbers indexed by forms with *)
(* |f q| <= K (1 + E)^n exp(-c E) at a point z, c > 0, is summable. Hence    *)
(* the sum of the kernel and the sums over the forms of one discriminant     *)
(* converge absolutely for a bounded weight.                                 *)
(* ------------------------------------------------------------------------- *)

let KMS_SUMMABLE = prove
 (`!(f:int#int#int->complex) k z K c n.
        z IN upper_halfplane /\ &0 < c /\
        (!q. q IN k
             ==> norm(f q) <=
                 K * (&1 + &2 * form_qz q z - real_of_int(form_disc q)) pow n *
                 exp(--(c * (&2 * form_qz q z - real_of_int(form_disc q)))))
        ==> family_summable k f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\(q:int#int#int) (p:real^1). (f q:complex)`; `k:int#int#int->bool`;
    `(:real^1)`; `\p:real^1. z:complex`; `\p:real^1. c:real`;
    `\p:real^1. K:real`; `n:num`] KM_NORMALLY_SUMMABLE) THEN
  ASM_SMT_TAC[CONTINUOUS_ON_CONST; NORMALLY_SUMMABLE_IMP_SUMMABLE;
    ETA_AX]);;

let KMS_PARAMETER_POS = prove
 (`!m w. &0 < m /\ &0 < Im w
         ==> &0 < &2 * pi * Im w / m /\ &0 < &4 * pi * Im w / m`,
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_OF_NUM_LT; PI_POS; ARITH]);;

let KM_TERM_SUMMABLE = prove
 (`!m W B w z.
        &0 < m /\ (!q. norm(W q) <= B) /\
        w IN upper_halfplane /\ z IN upper_halfplane
        ==> family_summable (:int#int#int) (\q. W q * km_term m q w z)`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC KMS_SUMMABLE THEN
  MAP_EVERY EXISTS_TAC
   [`z:complex`; `B * (&4 * Im w / m + inv(&2 * pi))`;
    `&2 * pi * Im w / m`; `1`] THEN
  ASM_SIMP_TAC[IN_UPPER_HALFPLANE; KMS_PARAMETER_POS; KMS_KM_TERM_BOUND]);;

let KM_COEFF_SUMMABLE = prove
 (`!W B D t z.
        (!q. norm(W q) <= B) /\ &0 < t /\ z IN upper_halfplane
        ==> family_summable {q:int#int#int | form_disc q = D}
                            (\q. W q * Cx(km_schwartz t q z))`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC KMS_SUMMABLE THEN
  MAP_EVERY EXISTS_TAC
   [`z:complex`;
    `B * (t / pi + inv(&2 * pi)) * exp(--(t * real_of_int D / &2))`;
    `t / &2`; `1`] THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IN_ELIM_THM; REAL_HALF] THEN
  ASM_SIMP_TAC[KMS_KM_COEFF_BOUND]);;

let SG_COEFF_SUMMABLE = prove
 (`!W B D t z.
        (!q. norm(W q) <= B) /\ &0 < t /\ z IN upper_halfplane
        ==> family_summable {q:int#int#int | form_disc q = D}
                            (\q. W q * Cx(exp(--(t * form_qz q z))))`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC KMS_SUMMABLE THEN
  MAP_EVERY EXISTS_TAC
   [`z:complex`; `B * exp(--(t * real_of_int D / &2))`; `t / &2`; `0`] THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IN_ELIM_THM; REAL_HALF] THEN
  ASM_SIMP_TAC[KMS_SG_COEFF_BOUND]);;

let KM_SCHWARTZ_SUMMABLE = prove
 (`!D t z.
        &0 < t /\ z IN upper_halfplane
        ==> family_summable {q:int#int#int | form_disc q = D}
                            (\q. Cx(km_schwartz t q z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`\q:int#int#int. Cx(&1)`; `&1`; `D:int`; `t:real`;
                `z:complex`] KM_COEFF_SUMMABLE) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL;
                  COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The expansion of the kernel over the discriminants: the family of all     *)
(* forms is grouped by the discriminant D, and on the forms of discriminant  *)
(* D the term is e(-D w / m) times the term of km_coeff at the Gaussian      *)
(* parameter 4 pi Im w / m.                                                  *)
(* ------------------------------------------------------------------------- *)

let THETA_KM_GEN_EXPANSION = prove
 (`!m W B w z.
        &0 < m /\ (!q. norm(W q) <= B) /\
        w IN upper_halfplane /\ z IN upper_halfplane
        ==> ((\D. cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int D / m) * w)) *
                  km_coeff W D (&4 * pi * Im w / m) z)
             family_sums theta_km_gen m W w z) (:int)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`form_disc`; `(:int#int#int)`; `(:int)`;
                 `\q:int#int#int. W q * km_term m q w z`]
    FAMILY_SUMS_PARTITION) THEN
  REWRITE_TAC[IN_UNIV; GSYM theta_km_gen] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[KM_TERM_SUMMABLE];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `D:int` THEN
  REWRITE_TAC[km_coeff] THEN
  MP_TAC(ISPECL
   [`{q:int#int#int | form_disc q = D}`;
    `\q:int#int#int. W q * Cx(km_schwartz (&4 * pi * Im w / m) q z)`;
    `cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int D / m) * w))`]
   FAMILY_SUM_COMPLEX_LMUL) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC KM_COEFF_SUMMABLE THEN EXISTS_TAC `B:real` THEN
    ASM_SIMP_TAC[KMS_PARAMETER_POS; GSYM IN_UPPER_HALFPLANE];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SMT_TAC[FAMILY_SUM_EQ; km_term; COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* Continuity of Q(q,z) in z, and of the functions of one form built from    *)
(* it, along continuous maps into the upper half-plane.                      *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_ON_FORM_QZ = prove
 (`!q. (\z. Cx(form_qz q z)) continuous_on upper_halfplane`,
  REWRITE_TAC[FORALL_PAIR_THM; form_qz; CX_DIV; CX_POW] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
    REWRITE_TAC[CONTINUOUS_ON_CX_LIFT] THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_CONST;
                 CONTINUOUS_ON_COMPLEX_MUL; CONTINUOUS_ON_ID;
                 CONTINUOUS_ON_COMPLEX_POW];
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
    REWRITE_TAC[REWRITE_RULE[o_DEF] CONTINUOUS_ON_CX_IM];
    REWRITE_TAC[IN_UPPER_HALFPLANE; COMPLEX_POW_EQ_0; CX_INJ] THEN
    REAL_ARITH_TAC]);;

let KMS_CONTINUOUS_ON_FORM_QZ = prove
 (`!q (zz:real^N->complex) s.
        zz continuous_on s /\ (!p. p IN s ==> zz p IN upper_halfplane)
        ==> (\p. Cx(form_qz q (zz p))) continuous_on s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`zz:real^N->complex`; `\z. Cx(form_qz q z)`;
                 `s:real^N->bool`] CONTINUOUS_ON_COMPOSE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `upper_halfplane` THEN
  REWRITE_TAC[CONTINUOUS_ON_FORM_QZ] THEN ASM SET_TAC[]);;

let KMS_CONTINUOUS_ON_CEXP = prove
 (`!(f:real^N->complex) s.
        f continuous_on s ==> (\p. cexp(f p)) continuous_on s`,
  ASM_SMT_TAC[CONTINUOUS_ON_COMPOSE; o_DEF; CONTINUOUS_ON_CEXP]);;

let KMS_CONTINUOUS_ON_CX_IM = prove
 (`!(f:real^N->complex) s.
        f continuous_on s ==> (\p. Cx(Im(f p))) continuous_on s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^N->complex`; `Cx o Im`; `s:real^N->bool`]
    CONTINUOUS_ON_COMPOSE) THEN
  ASM_REWRITE_TAC[o_DEF; CONTINUOUS_ON_CX_IM]);;

(* A tactic for the continuity of a complex function on a product space that *)
(* is built from the two projections and from functions known to be          *)
(* continuous by sums, products, cexp, Cx o Im and Cx o drop.                *)

let KMS_CONTINUOUS_TAC =
  let fst_th = prove
   (`!s. (\p:real^(M,N)finite_sum. fstcart p) continuous_on s /\
         (fstcart:real^(M,N)finite_sum->real^M) continuous_on s`,
    SIMP_TAC[ETA_AX; LINEAR_CONTINUOUS_ON; LINEAR_FSTCART])
  and snd_th = prove
   (`!s. (\p:real^(M,N)finite_sum. sndcart p) continuous_on s /\
         (sndcart:real^(M,N)finite_sum->real^N) continuous_on s`,
    SIMP_TAC[ETA_AX; LINEAR_CONTINUOUS_ON; LINEAR_SNDCART]) in
  fun ths ->
    REPEAT(FIRST
     [MATCH_ACCEPT_TAC CONTINUOUS_ON_CONST;
      MATCH_ACCEPT_TAC(CONJUNCT1(SPEC_ALL fst_th));
      MATCH_ACCEPT_TAC(CONJUNCT2(SPEC_ALL fst_th));
      MATCH_ACCEPT_TAC(CONJUNCT1(SPEC_ALL snd_th));
      MATCH_ACCEPT_TAC(CONJUNCT2(SPEC_ALL snd_th));
      FIRST(map MATCH_ACCEPT_TAC ths);
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_ON_NEG;
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC;
      MATCH_MP_TAC KMS_CONTINUOUS_ON_CEXP;
      MATCH_MP_TAC KMS_CONTINUOUS_ON_CX_IM;
      MATCH_MP_TAC CONTINUOUS_ON_CX_DROP]);;

(* The same for a real function p |-> lift(f p), through Cx(f p). *)

let KMS_LIFT_CONTINUOUS_TAC =
  REWRITE_TAC[GSYM CONTINUOUS_ON_CX_LIFT; CX_MUL; CX_ADD; CX_DIV; CX_NEG;
              CX_EXP; complex_div] THEN
  KMS_CONTINUOUS_TAC[];;

let KMS_CONTINUOUS_ON_KM_SCHWARTZ = prove
 (`!q (t:real^N->real) (zz:real^N->complex) s.
        (\p. Cx(t p)) continuous_on s /\ zz continuous_on s /\
        (!p. p IN s ==> zz p IN upper_halfplane)
        ==> (\p. Cx(km_schwartz (t p) q (zz p))) continuous_on s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL KMS_CONTINUOUS_ON_FORM_QZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[km_schwartz; CX_MUL; CX_SUB; CX_DIV; CX_NEG; CX_EXP;
              complex_div] THEN
  KMS_CONTINUOUS_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Normal summability on the parameter spaces: of the terms of the kernel as *)
(* functions of (w,z), and of the terms of the sum km_coeff over the forms   *)
(* of one discriminant as functions of (t,z), t > 0. The constants K and c   *)
(* of the bounds above are continuous functions of w, respectively of t.     *)
(* ------------------------------------------------------------------------- *)

let KMS_KM_TERM_NORMALLY_SUMMABLE = prove
 (`!m W B. &0 < m /\ (!q. norm(W q) <= B)
           ==> normally_summable (:int#int#int)
                 (upper_halfplane PCROSS upper_halfplane)
                 (\q p. W q * km_term m q (fstcart p) (sndcart p))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC KM_NORMALLY_SUMMABLE THEN
  MAP_EVERY EXISTS_TAC
   [`sndcart:real^(2,2)finite_sum->complex`;
    `\p:real^(2,2)finite_sum. &2 * pi * Im(fstcart p) / m`;
    `\p:real^(2,2)finite_sum. B * (&4 * Im(fstcart p) / m + inv(&2 * pi))`;
    `1`] THEN
  REWRITE_TAC[FORALL_PASTECART; PASTECART_IN_PCROSS; FSTCART_PASTECART;
              SNDCART_PASTECART; IN_UPPER_HALFPLANE; IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [KMS_CONTINUOUS_TAC[];
    SIMP_TAC[];
    KMS_LIFT_CONTINUOUS_TAC;
    ASM_SIMP_TAC[KMS_PARAMETER_POS];
    KMS_LIFT_CONTINUOUS_TAC;
    ASM_SIMP_TAC[KMS_KM_TERM_BOUND]]);;

let KMS_KM_COEFF_NORMALLY_SUMMABLE = prove
 (`!W B D.
        (!q. norm(W q) <= B)
        ==> normally_summable {q:int#int#int | form_disc q = D}
              ({u | &0 < drop u} PCROSS upper_halfplane)
              (\q p. W q * Cx(km_schwartz (drop(fstcart p)) q (sndcart p)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC KM_NORMALLY_SUMMABLE THEN
  MAP_EVERY EXISTS_TAC
   [`sndcart:real^(1,2)finite_sum->complex`;
    `\p:real^(1,2)finite_sum. drop(fstcart p) / &2`;
    `\p:real^(1,2)finite_sum.
        B * (drop(fstcart p) / pi + inv(&2 * pi)) *
        exp(--(drop(fstcart p) * real_of_int D / &2))`;
    `1`] THEN
  REWRITE_TAC[FORALL_PASTECART; PASTECART_IN_PCROSS; FSTCART_PASTECART;
              SNDCART_PASTECART; IN_UPPER_HALFPLANE; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [KMS_CONTINUOUS_TAC[];
    SIMP_TAC[];
    KMS_LIFT_CONTINUOUS_TAC;
    REAL_ARITH_TAC;
    KMS_LIFT_CONTINUOUS_TAC;
    ASM_SIMP_TAC[KMS_KM_COEFF_BOUND]]);;

(* ------------------------------------------------------------------------- *)
(* Joint continuity of the sums: the terms are continuous and the families   *)
(* are normally summable.                                                    *)
(* ------------------------------------------------------------------------- *)

let THETA_KM_GEN_CONTINUOUS = prove
 (`!m W B.
        &0 < m /\ (!q. norm(W q) <= B)
        ==> (\p. theta_km_gen m W (fstcart p) (sndcart p)) continuous_on
            (upper_halfplane PCROSS upper_halfplane)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_km_gen] THEN
  MATCH_MP_TAC CONTINUOUS_ON_FAMILY_SUM THEN REWRITE_TAC[IN_UNIV] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `q:int#int#int` THEN REWRITE_TAC[km_term] THEN
    REPEAT(MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC) THENL
     [KMS_CONTINUOUS_TAC[];
      KMS_CONTINUOUS_TAC[];
      MATCH_MP_TAC KMS_CONTINUOUS_ON_KM_SCHWARTZ THEN
      SIMP_TAC[FORALL_PASTECART; PASTECART_IN_PCROSS; SNDCART_PASTECART;
        CX_MUL; CX_DIV; complex_div] THEN
      CONJ_TAC THEN KMS_CONTINUOUS_TAC[]];
    ASM_MESON_TAC[KMS_KM_TERM_NORMALLY_SUMMABLE]]);;

let KM_COEFF_CONTINUOUS = prove
 (`!W B D.
        (!q. norm(W q) <= B)
        ==> (\p. km_coeff W D (drop(fstcart p)) (sndcart p)) continuous_on
            ({u | &0 < drop u} PCROSS upper_halfplane)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[km_coeff] THEN
  MATCH_MP_TAC CONTINUOUS_ON_FAMILY_SUM THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `q:int#int#int` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC KMS_CONTINUOUS_ON_KM_SCHWARTZ THEN
    SIMP_TAC[FORALL_PASTECART; PASTECART_IN_PCROSS; SNDCART_PASTECART] THEN
    CONJ_TAC THEN KMS_CONTINUOUS_TAC[];
    ASM_MESON_TAC[KMS_KM_COEFF_NORMALLY_SUMMABLE]]);;

let KMLIM_COEFF_CONTINUOUS = prove
 (`!W B D t.
        (!q. norm(W q) <= B) /\ &0 < t
        ==> km_coeff W D t continuous_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `km_coeff W D t =
    (\p. km_coeff W D (drop(fstcart p)) (sndcart p)) o
    (\z:complex. pastecart (lift t) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART;
                LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
  SIMP_TAC[CONTINUOUS_ON_PASTECART; CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `{u | &0 < drop u} PCROSS upper_halfplane` THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; PASTECART_IN_PCROSS; IN_ELIM_THM;
               LIFT_DROP] THEN
  ASM_MESON_TAC[KM_COEFF_CONTINUOUS]);;
