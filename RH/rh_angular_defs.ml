(* ========================================================================= *)
(* Two measures on the momentum plane. The angular measure (mu) is half arc  *)
(* length on the unit circle; the radial measure (Lambda) is the angular     *)
(* measure times the measure dr/r^2 of the distance r > 0 from the origin    *)
(* (the ray measure), in polar coordinates.                                  *)
(*                                                                           *)
(* Encoding of measures. No type of measures is used; as for the             *)
(* Gaussian measures of                                                      *)
(* Tensor/oai_linear_algebra_spectral_books_gaussian_absolute.ml, a measure  *)
(* mu is represented by two constants for real-valued functions f:           *)
(*   rh_MU_integrable f   f is integrable against mu;                        *)
(*   rh_MU_integral f     the integral of f against mu, which is 0 when f    *)
(*                        is not integrable.                                 *)
(* The measure of a measurable set s is finite iff the indicator             *)
(* (\x. if x IN s then &1 else &0) is integrable, and then it is its         *)
(* integral; integrals over a set s integrate f times the indicator;         *)
(* almost-everywhere statements are statements up to null sets of the        *)
(* defining parametrization or density below (all densities are positive     *)
(* off a null set).                                                          *)
(*   The angular measure: the pushforward of dt / 2 on [0, 2 pi] under       *)
(*     t |-> (cos t, sin t), the unit circle in real^2.                      *)
(*     rh_angular_integrable f: t |-> f(cos t, sin t) is absolutely real     *)
(*     integrable on [0, 2 pi]; rh_angular_integral f is half its integral.  *)
(*   The ray measure: Lebesgue measure on the open half line r > 0 with      *)
(*     density inv(r pow 2): rh_ray_measure_integrable,                      *)
(*     rh_ray_measure_integral.                                              *)
(*   The radial measure: defined here by its density inv(2 norm(x) pow 3)    *)
(*     with respect to Lebesgue measure on real^2 (rh_radial_integrable,     *)
(*     rh_radial_integral). That it is the image of the product of the       *)
(*     angular measure and the ray measure under (u,r) |-> r u is the        *)
(*     theorem RH_RADIAL_DEF: the change of variables to the parameters      *)
(*     (r,t) with density inv(2 r pow 2) on r > 0, 0 <= t <= 2 pi (the       *)
(*     product of the two parametrized measures; parameters ordered as in    *)
(*     the polar coordinates of Multivariate/transcendentals.ml, z$1 = r,    *)
(*     z$2 = t). RH_RADIAL_FUBINI and RH_RADIAL_TONELLI give the iterated    *)
(*     forms in terms of the angular and ray integrals.                      *)
(* Only real-valued integrands are treated (vector-valued ones               *)
(* componentwise). That the angular measure is finite is not stated here     *)
(* (its total mass, pi, is given by RH_ANGULAR_INTEGRAL_CONST of             *)
(* RH/rh_angular_basic.ml).                                                  *)
(* Arithmetic priority: real (prioritize_real).                              *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 22 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/transcendentals.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Half arc length on the unit circle.                                       *)
(* ------------------------------------------------------------------------- *)

let rh_angular_integrable = new_definition
 `rh_angular_integrable (f:real^2->real) <=>
    (\t. f(vector[cos t; sin t])) absolutely_real_integrable_on
    real_interval[&0,&2 * pi]`;;

let rh_angular_integral = new_definition
 `rh_angular_integral (f:real^2->real) =
    if rh_angular_integrable f
    then real_integral (real_interval[&0,&2 * pi])
           (\t. f(vector[cos t; sin t])) / &2
    else &0`;;

(* ------------------------------------------------------------------------- *)
(* The distance measure dr / r^2 on r > 0.                                   *)
(* ------------------------------------------------------------------------- *)

let rh_ray_measure_integrable = new_definition
 `rh_ray_measure_integrable (f:real->real) <=>
    (\r. inv(r pow 2) * f r) absolutely_real_integrable_on {r | &0 < r}`;;

let rh_ray_measure_integral = new_definition
 `rh_ray_measure_integral (f:real->real) =
    if rh_ray_measure_integrable f
    then real_integral {r | &0 < r} (\r. inv(r pow 2) * f r)
    else &0`;;

(* ------------------------------------------------------------------------- *)
(* The radial measure.                                                       *)
(* ------------------------------------------------------------------------- *)

let rh_radial_integrable = new_definition
 `rh_radial_integrable (f:real^2->real) <=>
    (\x. lift(inv(&2 * norm x pow 3) * f x)) absolutely_integrable_on
    (:real^2)`;;

let rh_radial_integral = new_definition
 `rh_radial_integral (f:real^2->real) =
    if rh_radial_integrable f
    then drop(integral (:real^2) (\x. lift(inv(&2 * norm x pow 3) * f x)))
    else &0`;;

let RH_ANGULAR_POLAR_POINT = prove
 (`!r t. Cx r * cexp(ii * Cx t) = r % vector[cos t; sin t]`,
  REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; COMPLEX_EQ] THEN
  ASM_SMT_TAC[RE_MUL_CX; IM_MUL_CX; RE_ADD; IM_ADD; RE_MUL_II; IM_MUL_II;
    RE_CX; IM_CX; RE_DEF; IM_DEF; VECTOR_MUL_COMPONENT; VECTOR_2]);;

let RH_ANGULAR_POLAR_INTEGRAND = prove
 (`!(f:real^2->real) (z:real^2).
     &0 <= Re z
     ==> Re z % lift(inv(&2 * norm(Cx(Re z) * cexp(ii * Cx(Im z))) pow 3) *
                     f(Cx(Re z) * cexp(ii * Cx(Im z)))) =
         lift(inv(&2 * z$1 pow 2) * f(z$1 % vector[cos(z$2); sin(z$2)]))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; NORM_CEXP; RE_MUL_II; IM_CX;
    REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID; RH_ANGULAR_POLAR_POINT; real_abs;
    GSYM LIFT_CMUL; LIFT_EQ; RE_DEF; IM_DEF] THEN
  ASM_CASES_TAC `(z:real^2)$1 = &0` THEN ASM_REWRITE_TAC[] THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD);;

let RH_ANGULAR_POLAR = prove
 (`!g:complex->real^1.
     (g absolutely_integrable_on (:complex) <=>
      (\z. Re z % g(Cx(Re z) * cexp(ii * Cx(Im z)))) absolutely_integrable_on
      {z | &0 <= Re z /\ &0 <= Im z /\ Im z <= &2 * pi}) /\
     (g absolutely_integrable_on (:complex)
      ==> integral (:complex) g =
          integral {z | &0 <= Re z /\ &0 <= Im z /\ Im z <= &2 * pi}
                   (\z. Re z % g(Cx(Re z) * cexp(ii * Cx(Im z)))))`,
  ASM_SMT_TAC[HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_POLAR]);;

let RH_RADIAL_DEF = prove
 (`!f:real^2->real.
     (rh_radial_integrable f <=>
      (\z:real^2. lift(inv(&2 * z$1 pow 2) *
                       f(z$1 % vector[cos(z$2); sin(z$2)])))
      absolutely_integrable_on
      {z:real^2 | &0 < z$1 /\ &0 <= z$2 /\ z$2 <= &2 * pi}) /\
     rh_radial_integral f =
     (if rh_radial_integrable f
      then drop(integral {z:real^2 | &0 < z$1 /\ &0 <= z$2 /\ z$2 <= &2 * pi}
                  (\z. lift(inv(&2 * z$1 pow 2) *
                            f(z$1 % vector[cos(z$2); sin(z$2)]))))
      else &0)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `negligible({z:real^2 | &0 <= Re z /\ &0 <= Im z /\ Im z <= &2 * pi} DIFF
               {z:real^2 | &0 < z$1 /\ &0 <= z$2 /\ z$2 <= &2 * pi} UNION
               {z:real^2 | &0 < z$1 /\ &0 <= z$2 /\ z$2 <= &2 * pi} DIFF
               {z:real^2 | &0 <= Re z /\ &0 <= Im z /\ Im z <= &2 * pi})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{z:real^2 | z$1 = &0}` THEN
    REWRITE_TAC[NEGLIGIBLE_STANDARD_HYPERPLANE; SUBSET; IN_DIFF; IN_UNION;
      IN_ELIM_THM; RE_DEF; IM_DEF] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `\x:real^2. lift(inv(&2 * norm x pow 3) * (f:real^2->real) x)`
         RH_ANGULAR_POLAR) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z:real^2. z IN {z:real^2 | &0 <= Re z /\ &0 <= Im z /\ Im z <= &2 * pi}
     ==> Re z % lift(inv(&2 * norm(Cx(Re z) * cexp(ii * Cx(Im z))) pow 3) *
                     (f:real^2->real)(Cx(Re z) * cexp(ii * Cx(Im z)))) =
         lift(inv(&2 * z$1 pow 2) * f(z$1 % vector[cos(z$2); sin(z$2)]))`
  ASSUME_TAC THENL
   [SIMP_TAC[IN_ELIM_THM; RH_ANGULAR_POLAR_INTEGRAND]; ALL_TAC] THEN
  ABBREV_TAC `PR
    = {z:real^2 | &0 <= Re z /\ &0 <= Im z /\ Im z <= &2 * pi}` THEN
  ABBREV_TAC `MR = {z:real^2 | &0 < z$1 /\ &0 <= z$2 /\ z$2 <= &2 * pi}` THEN
  ABBREV_TAC `h = \z:real^2. lift(inv(&2 * z$1 pow 2) *
                       (f:real^2->real)(z$1 %
                         vector[cos(z$2); sin(z$2)]))` THEN
  ABBREV_TAC `h1 = \z:real^2. Re z %
     lift(inv(&2 * norm(Cx(Re z) * cexp(ii * Cx(Im z))) pow 3) *
          (f:real^2->real)(Cx(Re z) * cexp(ii * Cx(Im z))))` THEN
  SUBGOAL_THEN `!z:real^2. z IN PR ==> (h1:real^2->real^1) z = h z`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h"; "h1"] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((h1:real^2->real^1) absolutely_integrable_on PR <=>
     (h:real^2->real^1) absolutely_integrable_on MR) /\
    integral PR (h1:real^2->real^1) = integral MR (h:real^2->real^1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `(h:real^2->real^1) absolutely_integrable_on PR` THEN
      ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_EQ;
        ABSOLUTELY_INTEGRABLE_SPIKE_SET_EQ];
      TRANS_TAC EQ_TRANS `integral PR (h:real^2->real^1)` THEN
      ASM_SMT_TAC[INTEGRAL_EQ; INTEGRAL_SPIKE_SET]];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_radial_integrable; rh_radial_integral]);;

let RH_ANGULAR_ABS_REAL_LMUL_EQ = prove
 (`!f:real->real s c.
        ~(c = &0)
        ==> ((\x. c * f x) absolutely_real_integrable_on s <=>
             f absolutely_real_integrable_on s)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  SIMP_TAC[ABSOLUTELY_REAL_INTEGRABLE_LMUL] THEN
  DISCH_THEN(MP_TAC o SPEC `inv c:real` o MATCH_MP
    ABSOLUTELY_REAL_INTEGRABLE_LMUL) THEN
  ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX]);;

let RH_RADIAL_RAY_BRIDGE = prove
 (`!g:real->real.
     ((\x:real^1. if &0 < drop x then lift(inv(&2 * drop x pow 2) * g(drop x))
                  else vec 0)
      absolutely_integrable_on (:real^1) <=>
      rh_ray_measure_integrable g) /\
     (rh_ray_measure_integrable g
      ==> integral (:real^1)
            (\x. if &0 < drop x then lift(inv(&2 * drop x pow 2) * g(drop x))
                 else vec 0) =
          lift(rh_ray_measure_integral g / &2))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `(\x:real^1. if &0 < drop x then lift(inv(&2 * drop x pow 2) * g(drop x))
                else vec 0) =
    (\x. if x IN IMAGE lift {r | &0 < r}
         then (lift o (\r. inv(&2) * (inv(r pow 2) * g r)) o drop) x
         else vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[IN_IMAGE_LIFT_DROP; IN_ELIM_THM; o_THM;
                REAL_INV_MUL; REAL_MUL_ASSOC];
    ALL_TAC] THEN
  REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV; INTEGRAL_RESTRICT_UNIV;
    ETA_AX; GSYM ABSOLUTELY_REAL_INTEGRABLE_ON; rh_ray_measure_integrable;
    rh_ray_measure_integral] THEN
  ASM_SMT_TAC[RH_ANGULAR_ABS_REAL_LMUL_EQ;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE; REAL_INTEGRAL; LIFT_DROP;
      REAL_INTEGRAL_LMUL]);;

let RH_ANGULAR_INTERVAL_BRIDGE = prove
 (`!g:real->real.
     ((\y:real^1. if &0 <= drop y /\ drop y <= &2
       * pi then lift(g(drop y) / &2)
                  else vec 0) absolutely_integrable_on (:real^1) <=>
      g absolutely_real_integrable_on real_interval[&0,&2 * pi]) /\
     (g absolutely_real_integrable_on real_interval[&0,&2 * pi]
      ==> integral (:real^1)
            (\y. if &0 <= drop y /\ drop y <= &2 * pi then lift(g(drop y) / &2)
                 else vec 0) =
          lift(real_integral (real_interval[&0,&2 * pi]) g / &2))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `(\y:real^1. if &0 <= drop y /\ drop y <= &2 * pi then lift(g(drop y) / &2)
                else vec 0) =
    (\y. if y IN IMAGE lift (real_interval[&0,&2 * pi])
         then (lift o (\t. inv(&2) * g t) o drop) y
         else vec 0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE_LIFT_DROP; IN_REAL_INTERVAL; o_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV; INTEGRAL_RESTRICT_UNIV;
    ABSOLUTELY_REAL_INTEGRABLE_ON; RH_ANGULAR_ABS_REAL_LMUL_EQ;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE; REAL_INTEGRAL; LIFT_DROP;
      REAL_INTEGRAL_LMUL]);;

let RH_RADIAL_LAMBDA_COMPONENTS = prove
 (`!p:real^(1,1)finite_sum.
        ((lambda i. p$i):real^2)$1 = drop(fstcart p) /\
        ((lambda i. p$i):real^2)$2 = drop(sndcart p)`,
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; drop; fstcart; sndcart;
           DIMINDEX_1]);;

let RH_RADIAL_TWIZZLE = prove
 (`!H:real^2->real^1.
        (H absolutely_integrable_on (:real^2) <=>
         (\p:real^(1,1)finite_sum. H(lambda i. p$i)) absolutely_integrable_on
         (:real^(1,1)finite_sum)) /\
        integral (:real^2) H =
        integral (:real^(1,1)finite_sum) (\p. H(lambda i. p$i))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\x:real^(1,1)finite_sum. (lambda i. x$i):real^2) UNIV = UNIV`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `z:real^2` THEN
    EXISTS_TAC `(lambda i. (z:real^2)$i):real^(1,1)finite_sum` THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_2;
             DIMINDEX_1; ARITH];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ; INTEGRAL_TWIZZLE_EQ;
    PERMUTES_ID; DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2]);;

let RH_RADIAL_PARAM = prove
 (`!f:real^2->real.
     (rh_radial_integrable f <=>
      (\p:real^(1,1)finite_sum.
          if &0 < drop(fstcart p) /\ &0 <= drop(sndcart p) /\
             drop(sndcart p) <= &2 * pi
          then lift(inv(&2 * drop(fstcart p) pow 2) *
                    f(drop(fstcart p) %
                      vector[cos(drop(sndcart p)); sin(drop(sndcart p))]))
          else vec 0) absolutely_integrable_on (:real^(1,1)finite_sum)) /\
     (rh_radial_integrable f
      ==> rh_radial_integral f =
          drop(integral (:real^(1,1)finite_sum)
                 (\p. if &0 < drop(fstcart p) /\ &0 <= drop(sndcart p) /\
                         drop(sndcart p) <= &2 * pi
                      then lift(inv(&2 * drop(fstcart p) pow 2) *
                                f(drop(fstcart p) %
                                  vector[cos(drop(sndcart p));
                                         sin(drop(sndcart p))]))
                      else vec 0)))`,
  GEN_TAC THEN
  MP_TAC(ONCE_REWRITE_RULE[GSYM ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV;
                           GSYM INTEGRAL_RESTRICT_UNIV]
          (SPEC_ALL RH_RADIAL_DEF)) THEN
  ASM_SIMP_TAC[RH_RADIAL_TWIZZLE; IN_ELIM_THM; RH_RADIAL_LAMBDA_COMPONENTS]);;

let RH_RADIAL_FUBINI = prove
 (`!f:real^2->real.
     rh_radial_integrable f
     ==> rh_angular_integrable (\u. rh_ray_measure_integral (\r. f(r % u))) /\
         rh_radial_integral f =
         rh_angular_integral (\u. rh_ray_measure_integral (\r. f(r % u)))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_RADIAL_PARAM) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FUBINI_HAS_ABSOLUTE_INTEGRAL_ALT) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ABBREV_TAC `ph = \t. rh_ray_measure_integral
                          (\r. (f:real^2->real)(r %
                            vector[cos t; sin t]))` THEN
  SUBGOAL_THEN
   `!y:real^1.
      (\x:real^1. if &0 < drop x /\ &0 <= drop y /\ drop y <= &2 * pi
                  then lift(inv(&2 * drop x pow 2) *
                            (f:real^2->real)(drop x %
                              vector[cos(drop y); sin(drop y)]))
                  else vec 0) absolutely_integrable_on (:real^1)
      ==> integral (:real^1)
            (\x. if &0 < drop x /\ &0 <= drop y /\ drop y <= &2 * pi
                 then lift(inv(&2 * drop x pow 2) *
                           f(drop x % vector[cos(drop y); sin(drop y)]))
                 else vec 0) =
          (if &0 <= drop y /\ drop y <= &2 * pi then lift(ph(drop y) / &2)
           else vec 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real^1` THEN
    ASM_CASES_TAC `&0 <= drop y /\ drop y <= &2 * pi` THEN
    ASM_REWRITE_TAC[INTEGRAL_0] THEN
    ASM_SMT_TAC[RH_RADIAL_RAY_BRIDGE];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(\y:real^1. if &0 <= drop y /\ drop y <= &2 * pi then lift(ph(drop y) / &2)
                else vec 0) absolutely_integrable_on (:real^1) /\
    integral (:real^1)
     (\y:real^1. if &0 <= drop y /\ drop y <= &2
       * pi then lift(ph(drop y) / &2)
                 else vec 0) =
    integral (:real^1)
     (\y. integral (:real^1)
           (\x. if &0 < drop x /\ &0 <= drop y /\ drop y <= &2 * pi
                then lift(inv(&2 * drop x pow 2) *
                          (f:real^2->real)(drop x %
                            vector[cos(drop y); sin(drop y)]))
                else vec 0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] ABSOLUTELY_INTEGRABLE_SPIKE) THEN
      EXISTS_TAC
       `\y. integral (:real^1)
           (\x. if &0 < drop x /\ &0 <= drop y /\ drop y <= &2 * pi
                then lift(inv(&2 * drop x pow 2) *
                          (f:real^2->real)(drop x %
                            vector[cos(drop y); sin(drop y)]))
                else vec 0)`;
      MATCH_MP_TAC(GSYM INTEGRAL_SPIKE)] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_ANGULAR_INTERVAL_BRIDGE; rh_angular_integrable;
    rh_angular_integral; LIFT_DROP]);;

let RH_RADIAL_POLAR_MEASURABLE = prove
 (`!f:real^2->real.
     (\x. lift(f x)) measurable_on (:real^2)
     ==> (\z:real^2.
            if z IN {z:real^2 | &0 < z$1 /\ &0 <= z$2 /\ z$2 <= &2 * pi}
            then lift(inv(&2 * z$1 pow 2) *
                      f(z$1 % vector[cos(z$2); sin(z$2)]))
            else vec 0) measurable_on (:real^2)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[MEASURABLE_ON_UNIV] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] MEASURABLE_ON_SPIKE_SET) THEN
  EXISTS_TAC `{z:real^2 | &0 < Re z /\ &0 < Im z /\ Im z < &2 * pi}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `{z:real^2 | Im z = &0} UNION {z:real^2 | Im z = &2 * pi}` THEN
    REWRITE_TAC[IM_DEF; RE_DEF; NEGLIGIBLE_UNION_EQ;
      NEGLIGIBLE_STANDARD_HYPERPLANE; SUBSET; IN_ELIM_THM; IN_DIFF;
      IN_UNION] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lebesgue_measurable {z:real^2 | &0 < Re z /\ &0 < Im z /\ Im z < &2 * pi}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SET_RULE `{x:real^2 | P x /\ Q x}
     = {x | P x} INTER {x | Q x}`] THEN
    REPEAT(MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN CONJ_TAC) THEN
    MATCH_MP_TAC LEBESGUE_MEASURABLE_CONVEX THEN
    REWRITE_TAC[IM_DEF; RE_DEF; CONVEX_HALFSPACE_COMPONENT_LT;
                REWRITE_RULE[real_gt] CONVEX_HALFSPACE_COMPONENT_GT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z:real^2. lift(inv(&2 * z$1 pow 2) *
                     (f:real^2->real)(z$1 % vector[cos(z$2); sin(z$2)]))) =
    (\z. inv(&2 * Re z pow 2) %
         ((\x. lift(f x)) o (\w. Cx(Re w) * cexp(ii * Cx(Im w)))) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[o_THM; RH_ANGULAR_POLAR_POINT; RE_DEF; IM_DEF;
                LIFT_CMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURABLE_ON_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\z:real^2. lift(inv(&2 * Re z pow 2))) =
      lift o inv o (\z. &2 * Re z pow 2)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_INV THEN
    SIMP_TAC[IN_ELIM_THM; REAL_LT_IMP_NZ; REAL_POW_LT; REAL_LT_MUL;
      REAL_ARITH `&0 < &2`; o_DEF; LIFT_CMUL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
    REWRITE_TAC[RE_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT THEN
    REWRITE_TAC[DIMINDEX_2] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC MEASURABLE_ON_CONTINUOUS_COMPOSE THEN
  EXISTS_TAC `(:complex)` THEN
  ASM_REWRITE_TAC[LEBESGUE_MEASURABLE_UNIV; SUBSET_UNIV] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[DIFFERENTIABLE_IMP_CONTINUOUS_ON;
     DIFFERENTIABLE_AT_IMP_DIFFERENTIABLE_ON; differentiable;
     HAS_DERIVATIVE_POLAR];
    X_GEN_TAC `k:complex->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC NEGLIGIBLE_IMP_LEBESGUE_MEASURABLE THEN
    MATCH_MP_TAC NEGLIGIBLE_DIFFERENTIABLE_PREIMAGE THEN
    EXISTS_TAC
     `\z h. (vector[vector[cos(Im z); --Re(z) * sin(Im z)];
                 vector[sin(Im z); Re z * cos(Im z)]]:real^2^2) ** h` THEN
    ASM_REWRITE_TAC[RANK_EQ_FULL_DET; MATRIX_OF_MATRIX_VECTOR_MUL] THEN
    REWRITE_TAC[DET_2; VECTOR_2; SIN_CIRCLE; REAL_MUL_RID; REAL_ARITH
      `c * r * c - (--r * s) * s:real = r * (s pow 2 + c pow 2)`] THEN
    ASM_SMT_TAC[HAS_DERIVATIVE_AT_WITHIN;
      HAS_DERIVATIVE_POLAR]]);;

let RH_RADIAL_SECTION = prove
 (`!(f:real^2->real) y.
     ((\x:real^1. if &0 < drop x /\ &0 <= drop y /\ drop y <= &2 * pi
                  then lift(inv(&2 * drop x pow 2) *
                            f(drop x % vector[cos(drop y); sin(drop y)]))
                  else vec 0) absolutely_integrable_on (:real^1) <=>
      (&0 <= drop y /\ drop y <= &2 * pi
       ==> rh_ray_measure_integrable
             (\r. f(r % vector[cos(drop y); sin(drop y)])))) /\
     ((\x:real^1. if &0 < drop x /\ &0 <= drop y /\ drop y <= &2 * pi
                  then lift(inv(&2 * drop x pow 2) *
                            f(drop x % vector[cos(drop y); sin(drop y)]))
                  else vec 0) absolutely_integrable_on (:real^1)
      ==> integral (:real^1)
            (\x. if &0 < drop x /\ &0 <= drop y /\ drop y <= &2 * pi
                 then lift(inv(&2 * drop x pow 2) *
                           f(drop x % vector[cos(drop y); sin(drop y)]))
                 else vec 0) =
          (if &0 <= drop y /\ drop y <= &2 * pi
           then lift(rh_ray_measure_integral
                       (\r. f(r % vector[cos(drop y); sin(drop y)])) / &2)
           else vec 0))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `&0 <= drop y /\ drop y <= &2 * pi` THEN
  ASM_SIMP_TAC[INTEGRAL_0; ABSOLUTELY_INTEGRABLE_0; RH_RADIAL_RAY_BRIDGE]);;

let RH_RADIAL_PARAM_MEASURABLE = prove
 (`!f:real^2->real.
     (\x. lift(f x)) measurable_on (:real^2)
     ==> (\p:real^(1,1)finite_sum.
            if &0 < drop(fstcart p) /\ &0 <= drop(sndcart p) /\
               drop(sndcart p) <= &2 * pi
            then lift(inv(&2 * drop(fstcart p) pow 2) *
                      f(drop(fstcart p) %
                        vector[cos(drop(sndcart p)); sin(drop(sndcart p))]))
            else vec 0) measurable_on (:real^(1,1)finite_sum)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RH_RADIAL_POLAR_MEASURABLE) THEN
  MP_TAC(ISPECL
   [`\x:real^(1,1)finite_sum. (lambda i. x$i):real^2`;
    `\z:real^2.
        if z IN {z:real^2 | &0 < z$1 /\ &0 <= z$2 /\ z$2 <= &2 * pi}
        then lift(inv(&2 * z$1 pow 2) *
                  (f:real^2->real)(z$1 % vector[cos(z$2); sin(z$2)]))
        else vec 0`;
    `(:real^(1,1)finite_sum)`] MEASURABLE_ON_LINEAR_IMAGE_EQ_GEN) THEN
  ANTS_TAC THENL
   [SIMP_TAC[linear; CART_EQ; LAMBDA_BETA; DIMINDEX_2; DIMINDEX_FINITE_SUM;
             DIMINDEX_1; ARITH; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x:real^(1,1)finite_sum. (lambda i. x$i):real^2) UNIV = UNIV`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `z:real^2` THEN
    EXISTS_TAC `(lambda i. (z:real^2)$i):real^(1,1)finite_sum` THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_2;
             DIMINDEX_1; ARITH];
    ALL_TAC] THEN
  ASM_SIMP_TAC[o_DEF; IN_ELIM_THM; RH_RADIAL_LAMBDA_COMPONENTS]);;

let RH_RADIAL_TONELLI = prove
 (`!f:real^2->real.
     (\x. lift(f x)) measurable_on (:real^2) /\ (!x. &0 <= f x)
     ==> (rh_radial_integrable f <=>
          real_negligible
            {t | t IN real_interval[&0,&2 * pi] /\
                 ~rh_ray_measure_integrable
                   (\r. f(r % vector[cos t; sin t]))} /\
          rh_angular_integrable (\u. rh_ray_measure_integral (\r. f(r % u))))`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{y:real^1 |
     ~((\x:real^1. if &0 < drop x /\ &0 <= drop y /\ drop y <= &2 * pi
                  then lift(inv(&2 * drop x pow 2) *
                            (f:real^2->real)(drop x %
                              vector[cos(drop y); sin(drop y)]))
                  else vec 0) absolutely_integrable_on (:real^1))} =
    IMAGE lift {t | t IN real_interval[&0,&2 * pi] /\
                    ~rh_ray_measure_integrable
                      (\r. f(r % vector[cos t; sin t]))}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RADIAL_SECTION; IN_IMAGE_LIFT_DROP;
     IN_REAL_INTERVAL];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN ASM_SIMP_TAC[RH_RADIAL_FUBINI] THEN
    MP_TAC(SPEC_ALL RH_RADIAL_PARAM) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FUBINI_HAS_ABSOLUTE_INTEGRAL_ALT o
      CONJUNCT1) THEN
    ASM_SIMP_TAC[FSTCART_PASTECART; SNDCART_PASTECART; real_negligible];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RADIAL_PARAM) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FUBINI_TONELLI_ALT o
              MATCH_MP RH_RADIAL_PARAM_MEASURABLE) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[GSYM real_negligible]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. lift(norm(if &0 < drop x /\ &0 <= drop y /\ drop y <= &2 * pi
                   then lift(inv(&2 * drop x pow 2) *
                             (f:real^2->real)(drop x %
                               vector[cos(drop y); sin(drop y)]))
                   else vec 0)) =
          (if &0 < drop x /\ &0 <= drop y /\ drop y <= &2 * pi
           then lift(inv(&2 * drop x pow 2) *
                     f(drop x % vector[cos(drop y); sin(drop y)]))
           else vec 0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[LIFT_NUM; NORM_LIFT; REAL_LE_MUL; REAL_LE_INV_EQ;
     REAL_LE_POW_2];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] INTEGRABLE_SPIKE) THEN
  EXISTS_TAC
   `\y:real^1. if &0 <= drop y /\ drop y <= &2 * pi
               then lift(rh_ray_measure_integral
                     (\r. (f:real^2->real)(r %
                       vector[cos(drop y); sin(drop y)])) / &2)
               else vec 0` THEN
  ASM_SMT_TAC[real_negligible; RH_RADIAL_SECTION;
    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; RH_ANGULAR_INTERVAL_BRIDGE;
    rh_angular_integrable]);;
