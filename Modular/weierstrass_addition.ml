(* ========================================================================= *)
(* The addition theorems of the Weierstrass functions and uniformisation.    *)
(*                                                                           *)
(* For a lattice with basis w1, w2 and the functions of                      *)
(* Modular/weierstrass.ml and Modular/weierstrass_sigma.ml.                  *)
(*                                                                           *)
(* The second derivative: wp'' = 6 wp^2 - g2 / 2 off the lattice             *)
(* (LATTICE_WP_SECOND_DERIVATIVE), by differentiating the differential       *)
(* equation where wp' is not zero and by continuity at the half periods; wp' *)
(* vanishes exactly at the points z off the lattice with 2 z in it           *)
(* (LATTICE_WP_DERIV_EQ_0, from the duplication formula of sigma).           *)
(*                                                                           *)
(* The addition theorems, for u, v, u + v and u - v off the lattice: zeta(u  *)
(* + v) = zeta(u) + zeta(v) + (wp'(u) - wp'(v)) / (2 (wp(u) - wp(v)))        *)
(* (LATTICE_ZETA_ADDITION), from the logarithmic derivatives in u and in v   *)
(* of the addition formula of sigma, and wp(u + v) = ((wp'(u) - wp'(v)) /    *)
(* (wp(u) - wp(v)))^2 / 4 - wp(u) - wp(v) (LATTICE_WP_ADDITION), from the    *)
(* derivative of the first in u.                                             *)
(*                                                                           *)
(* Uniformisation: wp takes every value (LATTICE_WP_SURJECTIVE: otherwise 1  *)
(* / (wp - x) would be an elliptic function without poles that tends to 0 at *)
(* the origin), so every point of the cubic y^2 = 4 x^3 - g2 x - g3 is       *)
(* (wp(z), wp'(z)) for some z off the lattice (LATTICE_WP_UNIFORMIZATION).   *)
(*                                                                           *)
(* Homogeneity under scaling of the lattice, for the Eisenstein sums, g2     *)
(* and g3 (LATTICE_EISENSTEIN_SCALE, LATTICE_G2_SCALE, LATTICE_G3_SCALE).    *)
(*                                                                           *)
(* Independence of the basis: the sums over pairs of integers are sums over  *)
(* the lattice (FAMILY_SUM_LATTICE_POINTS, LATTICE_WP_ALT, LATTICE_ZETA_ALT, *)
(* LATTICE_WP_DERIV_ALT, LATTICE_EISENSTEIN_ALT), so wp, zeta, wp', the      *)
(* Eisenstein sums, g2 and g3 are the same for two bases of one lattice      *)
(* (LATTICE_FUNCTIONS_BASIS_INDEPENDENT). Every lattice is a (Z tau + Z)     *)
(* with a not zero and tau in the upper half-plane (LATTICE_NORMAL_FORM).    *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 31 theorems of this file are kept.  *)

needs "Modular/weierstrass_sigma.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The zeros of wp', and the second derivative wp'' = 6 wp^2 - g2 / 2.       *)
(* ------------------------------------------------------------------------- *)

let LATTICE_WP_DERIV_EQ_0 = prove
 (`!w1 w2 z.
        lattice_basis w1 w2 /\ ~(z IN period_lattice w1 w2)
        ==> (lattice_wp_deriv w1 w2 z = Cx(&0) <=>
             Cx(&2) * z IN period_lattice w1 w2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_SIGMA_DUPLICATION) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`] LATTICE_SIGMA_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[GSYM th] THEN MP_TAC(SPEC `z:complex` th)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD);;

let LATTICE_NEAR_LEMMA = prove
 (`!w1 w2 z.
        lattice_basis w1 w2 /\ ~(z IN period_lattice w1 w2)
        ==> ?d. &0 < d /\
                !x. dist(x,z) < d ==> ~(x IN period_lattice w1 w2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `(:complex) DIFF period_lattice w1 w2` OPEN_CONTAINS_BALL) THEN
  ASM_SIMP_TAC[OPEN_DIFF_PERIOD_LATTICE] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[IN_DIFF; IN_UNIV; SUBSET; IN_BALL] THEN
  MESON_TAC[DIST_SYM]);;

let HAS_COMPLEX_DERIVATIVE_TRANSFORM_OPEN_ALT = prove
 (`!f f' z.
        (f has_complex_derivative f') (at z)
        ==> !g s. open s /\ z IN s /\ (!w. w IN s ==> f w = g w)
                  ==> (g has_complex_derivative f') (at z)`,
  MESON_TAC[HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN]);;

let HOLOMORPHIC_ON_LATTICE_POWER_SUM = prove
 (`!w1 w2 k.
        lattice_basis w1 w2 /\ 3 <= k
        ==> lattice_power_sum w1 w2 k holomorphic_on
            ((:complex) DIFF (period_lattice w1 w2 DELETE Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_DIFF_PERIOD_LATTICE; IN_DIFF;
    IN_UNIV] THEN
  ASM_MESON_TAC[HAS_COMPLEX_DERIVATIVE_LATTICE_POWER_SUM]);;

let LATTICE_WP_DERIV_SECOND_LEMMA = prove
 (`!w1 w2 z.
        lattice_basis w1 w2 /\ ~(z IN period_lattice w1 w2)
        ==> lattice_wp_deriv w1 w2 z *
            (Cx(&2) *
             Cx(&6) * (lattice_power_sum w1 w2 4 z + inv(z pow 4)) -
             (Cx(&12) * lattice_wp w1 w2 z pow 2 - lattice_g2 w1 w2)) =
            Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_WP_DERIVATIVE) THEN
  MP_TAC(SPEC_ALL HAS_COMPLEX_DERIVATIVE_LATTICE_WP_DERIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "d2") THEN DISCH_THEN(LABEL_TAC "d1") THEN
  USE_THEN "d2" (fun th ->
    MP_TAC(SPEC `2` (MATCH_MP HAS_COMPLEX_DERIVATIVE_POW_AT th))) THEN
  USE_THEN "d1" (fun th ->
    MP_TAC(MATCH_MP HAS_COMPLEX_DERIVATIVE_SUB (CONJ
     (MATCH_MP HAS_COMPLEX_DERIVATIVE_SUB (CONJ
       (SPEC `Cx(&4)` (MATCH_MP HAS_COMPLEX_DERIVATIVE_LMUL_AT
         (SPEC `3` (MATCH_MP HAS_COMPLEX_DERIVATIVE_POW_AT th))))
       (SPEC `lattice_g2 w1 w2`
         (MATCH_MP HAS_COMPLEX_DERIVATIVE_LMUL_AT th))))
     (ISPECL [`lattice_g3 w1 w2`; `at (z:complex)`]
       HAS_COMPLEX_DERIVATIVE_CONST)))) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\x. lattice_wp_deriv w1 w2 x pow 2`;
    `(:complex) DIFF period_lattice w1 w2`] o
   MATCH_MP HAS_COMPLEX_DERIVATIVE_TRANSFORM_OPEN_ALT) THEN
  ASM_SIMP_TAC[OPEN_DIFF_PERIOD_LATTICE; IN_DIFF; IN_UNIV;
    LATTICE_WP_DIFFERENTIAL_EQUATION; IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_RING);;

let LATTICE_WP_SECOND_DERIVATIVE = prove
 (`!w1 w2 z.
        lattice_basis w1 w2 /\ ~(z IN period_lattice w1 w2)
        ==> (lattice_wp_deriv w1 w2 has_complex_derivative
             Cx(&6) * lattice_wp w1 w2 z pow 2 - lattice_g2 w1 w2 / Cx(&2))
            (at z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL HAS_COMPLEX_DERIVATIVE_LATTICE_WP_DERIV) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `Cx(&2) * a - (Cx(&12) * w pow 2 - g) = Cx(&0)
    ==> a = Cx(&6) * w pow 2 - g / Cx(&2)`) THEN
  ASM_CASES_TAC `Cx(&2) * z IN period_lattice w1 w2` THENL
   [ALL_TAC;
    MP_TAC(SPEC_ALL LATTICE_WP_DERIV_SECOND_LEMMA) THEN
    ASM_SIMP_TAC[LATTICE_WP_DERIV_EQ_0; COMPLEX_ENTIRE]] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
    MATCH_MP PERIOD_LATTICE_DISCRETE) THEN
  MATCH_MP_TAC(ISPEC `at (z:complex)` LIM_UNIQUE) THEN
  EXISTS_TAC
   `\x. Cx(&2) * Cx(&6) * (lattice_power_sum w1 w2 4 x + inv(x pow 4)) -
        (Cx(&12) * lattice_wp w1 w2 x pow 2 - lattice_g2 w1 w2)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\x. Cx(&2) * Cx(&6) * (lattice_power_sum w1 w2 4 x + inv(x pow 4)) -
           (Cx(&12) * lattice_wp w1 w2 x pow 2 - lattice_g2 w1 w2))
      continuous at z`
    MP_TAC THENL [ALL_TAC; REWRITE_TAC[CONTINUOUS_AT]] THEN
    SUBGOAL_THEN
     `(\x. Cx(&2) * Cx(&6) * (lattice_power_sum w1 w2 4 x + inv(x pow 4)) -
           (Cx(&12) * lattice_wp w1 w2 x pow 2 - lattice_g2 w1 w2))
      holomorphic_on ((:complex) DIFF period_lattice w1 w2)`
    MP_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
               REWRITE_TAC[HOLOMORPHIC_ON_CONST]) THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
         [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
          EXISTS_TAC
           `(:complex) DIFF (period_lattice w1 w2 DELETE Cx(&0))` THEN
          ASM_SIMP_TAC[HOLOMORPHIC_ON_LATTICE_POWER_SUM; ARITH] THEN
          SET_TAC[];
          MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
          SIMP_TAC[HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_ID; COMPLEX_POW_EQ_0;
                   IN_DIFF; IN_UNIV; ARITH_EQ] THEN
          MESON_TAC[PERIOD_LATTICE_0]];
        MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
        ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_MUL;
          HOLOMORPHIC_ON_POW; ETA_AX; HOLOMORPHIC_ON_LATTICE_WP]];
      DISCH_THEN(MP_TAC o MATCH_MP HOLOMORPHIC_ON_IMP_CONTINUOUS_ON) THEN
      ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_DIFF_PERIOD_LATTICE;
                   IN_DIFF; IN_UNIV]];
    MATCH_MP_TAC LIM_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`\x:complex. Cx(&0)`;
      `((:complex) DIFF period_lattice w1 w2) INTER ball(z,r / &2)`] THEN
    ASM_SIMP_TAC[OPEN_INTER; OPEN_DIFF_PERIOD_LATTICE; OPEN_BALL; LIM_CONST;
                 IN_INTER; IN_DIFF; IN_UNIV; CENTRE_IN_BALL; REAL_HALF] THEN
    X_GEN_TAC `x:complex` THEN REWRITE_TAC[IN_BALL] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(SPECL [`w1:complex`; `w2:complex`; `x:complex`]
      LATTICE_WP_DERIV_SECOND_LEMMA) THEN
    MP_TAC(SPECL [`w1:complex`; `w2:complex`; `x:complex`]
      LATTICE_WP_DERIV_EQ_0) THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE] THEN
    SUBGOAL_THEN `~(Cx(&2) * x IN period_lattice w1 w2)`
     (fun th -> SIMP_TAC[th]) THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&2) * x - Cx(&2) * z`) THEN
    ASM_SIMP_TAC[PERIOD_LATTICE_SUB; NOT_IMP; GSYM COMPLEX_SUB_LDISTRIB;
      COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_SUB_0] THEN CONJ_TAC THENL
     [UNDISCH_TAC `dist(z:complex,x) < r / &2` THEN
      REWRITE_TAC[dist; REAL_ABS_NUM] THEN CONV_TAC NORM_ARITH;
      UNDISCH_TAC `~(x:complex = z)` THEN CONV_TAC COMPLEX_RING]]);;

(* ------------------------------------------------------------------------- *)
(* The addition theorems of zeta and wp, by differentiating the addition     *)
(* formula of sigma.                                                         *)
(* ------------------------------------------------------------------------- *)

let LATTICE_ZETA_ADDITION_LEMMA = prove
 (`!w1 w2 u v.
        lattice_basis w1 w2 /\
        ~(u IN period_lattice w1 w2) /\ ~(v IN period_lattice w1 w2) /\
        ~(u + v IN period_lattice w1 w2) /\ ~(u - v IN period_lattice w1 w2)
        ==> (lattice_wp w1 w2 u - lattice_wp w1 w2 v) *
            (lattice_zeta w1 w2 (u + v) + lattice_zeta w1 w2 (u - v)) =
            Cx(&2) * lattice_zeta w1 w2 u *
            (lattice_wp w1 w2 u - lattice_wp w1 w2 v) +
            lattice_wp_deriv w1 w2 u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_SIGMA_ADDITION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\u. lattice_sigma w1 w2 (u + v) * lattice_sigma w1 w2 (u + --v))
     has_complex_derivative
     lattice_sigma w1 w2 (u + v) *
     lattice_sigma w1 w2 (u + --v) * lattice_zeta w1 w2 (u + --v) +
     (lattice_sigma w1 w2 (u + v) * lattice_zeta w1 w2 (u + v)) *
     lattice_sigma w1 w2 (u + --v)) (at u) /\
    ((\u. --(lattice_sigma w1 w2 u pow 2 * lattice_sigma w1 w2 v pow 2 *
            (lattice_wp w1 w2 u - lattice_wp w1 w2 v)))
     has_complex_derivative
     --((Cx(&2) * lattice_sigma w1 w2 u pow (2 - 1) *
         lattice_sigma w1 w2 u * lattice_zeta w1 w2 u) *
        lattice_sigma w1 w2 v pow 2 *
        (lattice_wp w1 w2 u - lattice_wp w1 w2 v) +
        lattice_sigma w1 w2 u pow 2 *
        lattice_sigma w1 w2 v pow 2 * lattice_wp_deriv w1 w2 u)) (at u)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_MUL_AT THEN
     ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_SHIFT;
       HAS_COMPLEX_DERIVATIVE_LATTICE_SIGMA; complex_sub];
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_NEG THEN
      MP_TAC(ISPECL
       [`\u. lattice_sigma w1 w2 u pow 2`;
        `Cx(&2) * lattice_sigma w1 w2 u pow (2 - 1) *
         lattice_sigma w1 w2 u * lattice_zeta w1 w2 u`;
        `\u. lattice_sigma w1 w2 v pow 2 *
             (lattice_wp w1 w2 u - lattice_wp w1 w2 v)`;
        `lattice_sigma w1 w2 v pow 2 * lattice_wp_deriv w1 w2 u`;
        `u:complex`] HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_POW_AT; ETA_AX;
            HAS_COMPLEX_DERIVATIVE_LATTICE_SIGMA];
          MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
          GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
           [GSYM COMPLEX_SUB_RZERO] THEN
          ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_SUB;
            HAS_COMPLEX_DERIVATIVE_CONST; ETA_AX; LATTICE_WP_DERIVATIVE]];
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        CONV_TAC COMPLEX_RING]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\u. lattice_sigma w1 w2 (u + v) * lattice_sigma w1 w2 (u + --v)`;
    `(:complex) DIFF period_lattice w1 w2`] o
   MATCH_MP HAS_COMPLEX_DERIVATIVE_TRANSFORM_OPEN_ALT) THEN
  ASM_SIMP_TAC[OPEN_DIFF_PERIOD_LATTICE; IN_DIFF; IN_UNIV] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[LATTICE_SIGMA_ADDITION; complex_sub];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
  UNDISCH_TAC
   `lattice_sigma w1 w2 (u + v) * lattice_sigma w1 w2 (u - v) =
    --(lattice_sigma w1 w2 u pow 2 * lattice_sigma w1 w2 v pow 2 *
       (lattice_wp w1 w2 u - lattice_wp w1 w2 v))` THEN
  REWRITE_TAC[complex_sub] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`] LATTICE_SIGMA_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `u:complex` th) THEN MP_TAC(SPEC `v:complex` th)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD);;

let LATTICE_ZETA_ADDITION = prove
 (`!w1 w2 u v.
        lattice_basis w1 w2 /\
        ~(u IN period_lattice w1 w2) /\ ~(v IN period_lattice w1 w2) /\
        ~(u + v IN period_lattice w1 w2) /\ ~(u - v IN period_lattice w1 w2)
        ==> lattice_zeta w1 w2 (u + v) =
            lattice_zeta w1 w2 u + lattice_zeta w1 w2 v +
            (lattice_wp_deriv w1 w2 u - lattice_wp_deriv w1 w2 v) /
            (Cx(&2) * (lattice_wp w1 w2 u - lattice_wp w1 w2 v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_ZETA_ADDITION_LEMMA) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `v:complex`; `u:complex`]
    LATTICE_ZETA_ADDITION_LEMMA) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `u - v:complex`]
    LATTICE_ZETA_NEG) THEN
  MP_TAC(SPEC_ALL LATTICE_WP_EQ) THEN
  SUBGOAL_THEN `v + u:complex = u + v /\ v - u = --(u - v)`
   (fun th -> REWRITE_TAC[th])
  THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_DELETE; PERIOD_LATTICE_NEG] THEN
  CONV_TAC COMPLEX_FIELD);;

let LATTICE_WP_ADDITION = prove
 (`!w1 w2 u v.
        lattice_basis w1 w2 /\
        ~(u IN period_lattice w1 w2) /\ ~(v IN period_lattice w1 w2) /\
        ~(u + v IN period_lattice w1 w2) /\ ~(u - v IN period_lattice w1 w2)
        ==> lattice_wp w1 w2 (u + v) =
            ((lattice_wp_deriv w1 w2 u - lattice_wp_deriv w1 w2 v) /
             (lattice_wp w1 w2 u - lattice_wp w1 w2 v)) pow 2 / Cx(&4) -
            lattice_wp w1 w2 u - lattice_wp w1 w2 v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?d. &0 < d /\
        !x. dist(x,u) < d
            ==> ~(x IN period_lattice w1 w2) /\
                ~(x + v IN period_lattice w1 w2) /\
                ~(x - v IN period_lattice w1 w2)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`w1:complex`; `w2:complex`; `u:complex`]
      LATTICE_NEAR_LEMMA) THEN
    MP_TAC(SPECL [`w1:complex`; `w2:complex`; `u + v:complex`]
      LATTICE_NEAR_LEMMA) THEN
    MP_TAC(SPECL [`w1:complex`; `w2:complex`; `u - v:complex`]
      LATTICE_NEAR_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "m"))) THEN
    DISCH_THEN(X_CHOOSE_THEN `d2:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "p"))) THEN
    DISCH_THEN(X_CHOOSE_THEN `d3:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "z"))) THEN
    EXISTS_TAC `min d1 (min d2 d3)` THEN
    ASM_REWRITE_TAC[REAL_LT_MIN] THEN X_GEN_TAC `x:complex` THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [REMOVE_THEN "z" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REMOVE_THEN "p" MATCH_MP_TAC THEN
      UNDISCH_TAC `dist(x:complex,u) < d2` THEN CONV_TAC NORM_ARITH;
      REMOVE_THEN "m" MATCH_MP_TAC THEN
      UNDISCH_TAC `dist(x:complex,u) < d1` THEN CONV_TAC NORM_ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(lattice_wp w1 w2 u = lattice_wp w1 w2 v)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LATTICE_WP_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\u. lattice_zeta w1 w2 (u + v)) has_complex_derivative
     --(lattice_wp w1 w2 (u + v))) (at u) /\
    ((\u. lattice_zeta w1 w2 u + lattice_zeta w1 w2 v +
          (lattice_wp_deriv w1 w2 u - lattice_wp_deriv w1 w2 v) /
          (Cx(&2) * (lattice_wp w1 w2 u - lattice_wp w1 w2 v)))
     has_complex_derivative
     --(lattice_wp w1 w2 u) +
     ((Cx(&6) * lattice_wp w1 w2 u pow 2 - lattice_g2 w1 w2 / Cx(&2)) *
      (Cx(&2) * (lattice_wp w1 w2 u - lattice_wp w1 w2 v)) -
      (lattice_wp_deriv w1 w2 u - lattice_wp_deriv w1 w2 v) *
      (Cx(&2) * lattice_wp_deriv w1 w2 u)) /
     (Cx(&2) * (lattice_wp w1 w2 u - lattice_wp w1 w2 v)) pow 2) (at u)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_SHIFT; LATTICE_ZETA_DERIVATIVE];
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[ETA_AX; LATTICE_ZETA_DERIVATIVE];
        ALL_TAC] THEN
      GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM COMPLEX_ADD_LID] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DIV_AT THEN
      ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ;
                      COMPLEX_SUB_0] THEN
      CONJ_TAC THENL
       [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
           [GSYM COMPLEX_SUB_RZERO] THEN
        ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_SUB; HAS_COMPLEX_DERIVATIVE_CONST;
          ETA_AX; LATTICE_WP_SECOND_DERIVATIVE];
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
        GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
           [GSYM COMPLEX_SUB_RZERO] THEN
        ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_SUB; HAS_COMPLEX_DERIVATIVE_CONST;
          ETA_AX; LATTICE_WP_DERIVATIVE]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u. lattice_zeta w1 w2 u + lattice_zeta w1 w2 v +
         (lattice_wp_deriv w1 w2 u - lattice_wp_deriv w1 w2 v) /
         (Cx(&2) * (lattice_wp w1 w2 u - lattice_wp w1 w2 v))`;
    `--(lattice_wp w1 w2 u) +
     ((Cx(&6) * lattice_wp w1 w2 u pow 2 - lattice_g2 w1 w2 / Cx(&2)) *
      (Cx(&2) * (lattice_wp w1 w2 u - lattice_wp w1 w2 v)) -
      (lattice_wp_deriv w1 w2 u - lattice_wp_deriv w1 w2 v) *
      (Cx(&2) * lattice_wp_deriv w1 w2 u)) /
     (Cx(&2) * (lattice_wp w1 w2 u - lattice_wp w1 w2 v)) pow 2`;
    `\u. lattice_zeta w1 w2 (u + v)`; `u:complex`; `d:real`]
   HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[LATTICE_ZETA_ADDITION];
    ALL_TAC] THEN
  UNDISCH_TAC
   `((\u. lattice_zeta w1 w2 (u + v)) has_complex_derivative
     --(lattice_wp w1 w2 (u + v))) (at u)` THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `u:complex`]
    LATTICE_WP_DIFFERENTIAL_EQUATION) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `v:complex`]
    LATTICE_WP_DIFFERENTIAL_EQUATION) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(lattice_wp w1 w2 u = lattice_wp w1 w2 v)` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* wp takes every value, and every point of the cubic                        *)
(* y^2 = 4 x^3 - g2 x - g3 is (wp z, wp' z).                                 *)
(* ------------------------------------------------------------------------- *)

let LATTICE_WP_SURJECTIVE = prove
 (`!w1 w2 x.
        lattice_basis w1 w2
        ==> ?z. ~(z IN period_lattice w1 w2) /\ lattice_wp w1 w2 z = x`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(~p /\ q) <=> ~p ==> ~q`]) THEN
  MP_TAC(ISPECL
   [`\z. inv(lattice_wp w1 w2 z - x)`; `w1:complex`; `w2:complex`;
    `Cx(&0)`] ELLIPTIC_LIOUVILLE) THEN
  ASM_REWRITE_TAC[NOT_IMP] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_INV; IN_DIFF; COMPLEX_SUB_0;
      HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_CONST; ETA_AX;
      HOLOMORPHIC_ON_LATTICE_WP];
    ASM_SIMP_TAC[LATTICE_WP_PERIODIC];
    MATCH_MP_TAC LIM_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [`\z. z pow 2 /
           (Cx(&1) +
            z pow 2 * ((lattice_wp w1 w2 z - inv(z pow 2)) - x))`;
      `(:complex) DIFF (period_lattice w1 w2 DELETE Cx(&0))`] THEN
    ASM_SIMP_TAC[OPEN_DIFF_PERIOD_LATTICE; IN_DIFF; IN_UNIV; IN_DELETE] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(lattice_wp w1 w2 z = x)` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `Cx(&0) =
      Cx(&0) pow 2 / (Cx(&1) + Cx(&0) pow 2 * (Cx(&0) - x))`
     (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th])
    THENL [CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC LIM_COMPLEX_DIV THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LIM_COMPLEX_POW THEN REWRITE_TAC[LIM_AT_ID];
      MATCH_MP_TAC LIM_ADD THEN ASM_SIMP_TAC[LIM_CONST; LIM_COMPLEX_MUL;
        LIM_COMPLEX_POW; LIM_AT_ID; LIM_SUB; LIM_LATTICE_WP_REGULAR_0];
      CONV_TAC COMPLEX_FIELD];
    ASM_SMT_TAC[COMPLEX_INV_EQ_0; COMPLEX_SUB_0;
      LATTICE_HALF_PERIODS]]);;

let LATTICE_WP_UNIFORMIZATION = prove
 (`!w1 w2 x y.
        lattice_basis w1 w2 /\
        y pow 2 = Cx(&4) * x pow 3 - lattice_g2 w1 w2 * x - lattice_g3 w1 w2
        ==> ?z. ~(z IN period_lattice w1 w2) /\
                lattice_wp w1 w2 z = x /\ lattice_wp_deriv w1 w2 z = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_WP_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL LATTICE_WP_DIFFERENTIAL_EQUATION) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `y pow 2 =
    Cx(&4) * x pow 3 - lattice_g2 w1 w2 * x - lattice_g3 w1 w2` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[COMPLEX_RING
   `a pow 2 = b pow 2 <=> a = b \/ a = --b`] THEN
  ASM_SMT_TAC[PERIOD_LATTICE_NEG; LATTICE_WP_NEG; LATTICE_WP_DERIV_NEG;
    COMPLEX_NEG_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Homogeneity of the Eisenstein sums, g2 and g3.                            *)
(* ------------------------------------------------------------------------- *)

let LATTICE_EISENSTEIN_SCALE = prove
 (`!c w1 w2 k.
        lattice_basis w1 w2 /\ 3 <= k
        ==> lattice_eisenstein (c * w1) (c * w2) k =
            inv(c pow k) * lattice_eisenstein w1 w2 k`,
  ASM_SIMP_TAC[lattice_eisenstein; LATTICE_POINT_SCALE; COMPLEX_POW_MUL;
    COMPLEX_INV_MUL; FAMILY_SUM_COMPLEX_LMUL; LATTICE_INV_POW_SUMMABLE]);;

let LATTICE_G2_SCALE = prove
 (`!c w1 w2.
        lattice_basis w1 w2
        ==> lattice_g2 (c * w1) (c * w2) = inv(c pow 4) * lattice_g2 w1 w2`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[lattice_g2; LATTICE_EISENSTEIN_SCALE; ARITH] THEN
  CONV_TAC COMPLEX_RING);;

let LATTICE_G3_SCALE = prove
 (`!c w1 w2.
        lattice_basis w1 w2
        ==> lattice_g3 (c * w1) (c * w2) = inv(c pow 6) * lattice_g3 w1 w2`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[lattice_g3; LATTICE_EISENSTEIN_SCALE; ARITH] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The sums as sums over the lattice: wp, zeta, wp' and the Eisenstein sums  *)
(* do not depend on the basis.                                               *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUM_LATTICE_POINTS = prove
 (`!w1 w2 (f:complex->real^N).
        lattice_basis w1 w2
        ==> family_sum (:int#int) (\p. f(lattice_point w1 w2 p)) =
            family_sum (period_lattice w1 w2) f /\
            family_sum ((:int#int) DELETE (&0,&0))
                       (\p. f(lattice_point w1 w2 p)) =
            family_sum (period_lattice w1 w2 DELETE Cx(&0)) f`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[period_lattice];
    SUBGOAL_THEN
     `period_lattice w1 w2 DELETE Cx(&0) =
      IMAGE (lattice_point w1 w2) ((:int#int) DELETE (&0,&0))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[period_lattice; IN_IMAGE; LATTICE_POINT_EQ_0_PAIR];
      ALL_TAC]] THEN
  ASM_SMT_TAC[FAMILY_SUM_REINDEX; o_DEF; LATTICE_POINT_INJ]);;

let LATTICE_EISENSTEIN_ALT = prove
 (`!w1 w2 k.
        lattice_basis w1 w2
        ==> lattice_eisenstein w1 w2 k =
            family_sum (period_lattice w1 w2) (\l. inv(l pow k))`,
  ASM_SMT_TAC[lattice_eisenstein; FAMILY_SUM_LATTICE_POINTS]);;

let LATTICE_WP_ALT = prove
 (`!w1 w2 z.
        lattice_basis w1 w2
        ==> lattice_wp w1 w2 z =
            inv(z pow 2) +
            family_sum (period_lattice w1 w2 DELETE Cx(&0))
                       (\l. inv((z - l) pow 2) - inv(l pow 2))`,
  ASM_SMT_TAC[lattice_wp; FAMILY_SUM_LATTICE_POINTS]);;

let LATTICE_ZETA_ALT = prove
 (`!w1 w2 z.
        lattice_basis w1 w2
        ==> lattice_zeta w1 w2 z =
            inv z +
            family_sum (period_lattice w1 w2 DELETE Cx(&0))
                       (\l. inv(z - l) + inv l + z / l pow 2)`,
  ASM_SMT_TAC[lattice_zeta; FAMILY_SUM_LATTICE_POINTS]);;

let LATTICE_WP_DERIV_ALT = prove
 (`!w1 w2 z.
        lattice_basis w1 w2
        ==> lattice_wp_deriv w1 w2 z =
            --Cx(&2) *
            family_sum (period_lattice w1 w2) (\l. inv((z - l) pow 3))`,
  ASM_SMT_TAC[lattice_wp_deriv; FAMILY_SUM_LATTICE_POINTS]);;

let LATTICE_FUNCTIONS_BASIS_INDEPENDENT = prove
 (`!w1 w2 v1 v2.
        lattice_basis w1 w2 /\ lattice_basis v1 v2 /\
        period_lattice v1 v2 = period_lattice w1 w2
        ==> lattice_wp v1 v2 = lattice_wp w1 w2 /\
            lattice_zeta v1 v2 = lattice_zeta w1 w2 /\
            lattice_wp_deriv v1 v2 = lattice_wp_deriv w1 w2 /\
            lattice_eisenstein v1 v2 = lattice_eisenstein w1 w2 /\
            lattice_g2 v1 v2 = lattice_g2 w1 w2 /\
            lattice_g3 v1 v2 = lattice_g3 w1 w2`,
  ASM_SMT_TAC[FUN_EQ_THM; LATTICE_WP_ALT; LATTICE_ZETA_ALT;
    LATTICE_WP_DERIV_ALT; LATTICE_EISENSTEIN_ALT; lattice_g2; lattice_g3]);;

(* ------------------------------------------------------------------------- *)
(* Changes of basis by swapping and by signs; every lattice is               *)
(* a (Z tau + Z) with tau in the upper half-plane.                           *)
(* ------------------------------------------------------------------------- *)

let LATTICE_BASIS_EQ_IM_CNJ = prove
 (`!w1 w2. lattice_basis w1 w2 <=> ~(Im(cnj w1 * w2) = &0)`,
  ASM_SMT_TAC[lattice_basis; IM_COMPLEX_DIV_EQ_0; CNJ_CX; IM_CX;
    COMPLEX_MUL_LZERO; COMPLEX_MUL_SYM]);;

let LATTICE_BASIS_SYM = prove
 (`!w1 w2. lattice_basis w2 w1 <=> lattice_basis w1 w2`,
  REWRITE_TAC[LATTICE_BASIS_EQ_IM_CNJ; IM_CNJ_MUL] THEN REAL_ARITH_TAC);;

let LATTICE_BASIS_NEG = prove
 (`!w1 w2. (lattice_basis (--w1) w2 <=> lattice_basis w1 w2) /\
           (lattice_basis w1 (--w2) <=> lattice_basis w1 w2)`,
  REWRITE_TAC[LATTICE_BASIS_EQ_IM_CNJ; CNJ_NEG; COMPLEX_MUL_LNEG;
              COMPLEX_MUL_RNEG; IM_NEG; REAL_NEG_EQ_0]);;

let PERIOD_LATTICE_NEG_BASIS = prove
 (`!w1 w2. period_lattice (--w1) w2 = period_lattice w1 w2 /\
           period_lattice w1 (--w2) = period_lattice w1 w2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EXTENSION; IN_PERIOD_LATTICE; LATTICE_POINT] THEN
  CONJ_TAC THEN X_GEN_TAC `z:complex` THEN EQ_TAC THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THENL
   [MAP_EVERY EXISTS_TAC [`--m:int`; `n:int`];
    MAP_EVERY EXISTS_TAC [`--m:int`; `n:int`];
    MAP_EVERY EXISTS_TAC [`m:int`; `--n:int`];
    MAP_EVERY EXISTS_TAC [`m:int`; `--n:int`]] THEN
  REWRITE_TAC[int_neg_th; CX_NEG] THEN CONV_TAC COMPLEX_RING);;

let LATTICE_NORMAL_FORM = prove
 (`!w1 w2.
        lattice_basis w1 w2
        ==> ?a t. ~(a = Cx(&0)) /\ &0 < Im t /\
                    lattice_basis (a * t) a /\
                    period_lattice (a * t) a = period_lattice w1 w2`,
  ASM_SMT_TAC[lattice_basis; COMPLEX_DIV_LMUL; LATTICE_BASIS_SYM;
    COMPLEX_MUL_RNEG; IM_NEG; LATTICE_BASIS_NEG;
    PERIOD_LATTICE_NEG_BASIS]);;
