(* ========================================================================= *)
(* Tate's thesis for the trivial character.                                  *)
(*                                                                           *)
(* For a number field k and the trivial Hecke character, the zeta integral   *)
(* of the standard function f0 (the Gaussian at the infinite places times    *)
(* the indicator of the integral finite adeles) has the continuation         *)
(*                                                                           *)
(*   Z(s) = E(s) + V (cf / vol) g0(0) / (s - 1) - V f0(0) / s                *)
(*                                                                           *)
(* with E entire, V > 0 the constant of the norm integrals over a            *)
(* fundamental domain of the principal ideles (FLT/idelefundomain.ml),       *)
(* vol the measure of the adelic box and cf the constant of the Fourier      *)
(* transform f0^ = cf g0: the polar terms that TATE_ZETA_POLAR_ZERO          *)
(* (FLT/tateglobal_zeta.ml) kills for nontrivial characters. With the        *)
(* Euler product of the standard zeta integral this gives the L-function of  *)
(* the trivial character with its simple pole at 1, and with the dual side   *)
(* of the standard function (FLT/tateglobal_standard.ml) and the             *)
(* functional equation, the symmetry s -> 1 - s of the zeros of the          *)
(* Dedekind zeta continuation in the critical strip.                         *)
(*                                                                           *)
(* Main theorems (ERH_TATE_POLAR_L_EXISTS is used in                         *)
(* RH/erh_hecke_theory.ml and RH/erh_hecke_land.ml,                          *)
(* ERH_TATE_CONTINUATION_REFLECTS in RH/erh_hecke_zeta.ml):                  *)
(*   ERH_TATE_POLAR_L_EXISTS      for a trivial finite-order character om,   *)
(*       an f with erh_hecke_is_l k om {} f and order -1 at 1 (the trivial   *)
(*       cases of ERH_HECKE_L_EXISTS and ERH_HECKE_L_ORDER_ONE, S = {}).     *)
(*   ERH_TATE_CONTINUATION_REFLECTS   exactly the statement of               *)
(*       ERH_HECKE_CONTINUATION_REFLECTS.                                    *)
(*   ERH_TATE_POLAR_TRIVIAL_DATA_GROWTH   the continuation of                *)
(*       (s - 1) zeta_k(s) with the functional equation and the growth of    *)
(*       its factor Zt (used in Extras/dedekind_zeta_growth.ml).             *)
(*                                                                           *)
(* Auxiliary lemmas, in the order of the file (the first two stand in        *)
(* FLT/tateglobal_zeta.ml, above their corollary TATE_ZETA_LOWER):           *)
(*   ERH_TATE_POLAR_INTEGRABLE, _LOWER   the lower part of the zeta integral *)
(*       for a given fundamental domain dom with the two polar terms kept    *)
(*       (integrals over dom), for any unitary character;                    *)
(*   ERH_TATE_POLAR_CUT_INTEGRAL, _NORM_INTEGRAL   for Re s > 0 the integral *)
(*       over dom of |x|^s on |x| < 1 (and on |x| <= 1) is V / s, V > 0      *)
(*       (real s by the norm integral formula                                *)
(*       EXISTS_IDELE_FUNDAMENTAL_DOMAIN_NORM_INTEGRAL_EQ_MUL, then          *)
(*       holomorphy in s and analytic continuation);                         *)
(*   ERH_TATE_POLAR_UPPER_BOUNDED   the upper part of the zeta integral      *)
(*       (over the ideles of norm >= 1) is bounded on every half-plane       *)
(*       Re s <= b;                                                          *)
(*   ERH_TATE_POLAR_ZETA_FE   the functional equation of the zeta integral   *)
(*       for the trivial character: entire Ef, Eg and V > 0 with             *)
(*       Z_f(s) = Ef(s) + V (cf/vol g(0)/(s - 1) - f(0)/s), the same for g,  *)
(*       vol Ef(1 - s) = cf Eg(s), cf cg = vol^2; Ef and Eg are bounded in   *)
(*       every vertical strip;                                               *)
(*   ERH_TATE_POLAR_STANDARD_FE   the same for the standard pair of          *)
(*       FLT/artinfe.ml;                                                     *)
(*   ERH_TATE_POLAR_EULER_DEDEKIND   the Euler product of the trivial        *)
(*       character is the Dedekind zeta function (family product against the *)
(*       sequential one);                                                    *)
(*   ERH_GRH_SHARP_EQ_EULER   a continuation equals every entire h with      *)
(*       h(s) / (s - 1) that Euler product on Re s > 1 (uniqueness);         *)
(*   ERH_TATE_POLAR_ONE_FACTS, _GAMMA_ZERO   the trivial character has no    *)
(*       odd real place and conductor exponents 0; its Gamma factor vanishes *)
(*       at 0;                                                               *)
(*   ERH_TATE_POLAR_TRIVIAL_DATA   the continuation h = Q Zt (h entire,      *)
(*       h(s)/(s - 1) the Euler product, Q = 1/(s Gamma factor) nonzero on   *)
(*       Re s > 0, cv Zt(1 - s) = cw(s) Zt(s) with cv not 0), a part of      *)
(*       ERH_TATE_POLAR_TRIVIAL_DATA_ENTIRE, which says also that Q and Zt   *)
(*       are entire and gives the formula for Q off 0. Both are parts of     *)
(*       ERH_TATE_POLAR_TRIVIAL_DATA_GROWTH, which has the factor of the     *)
(*       functional equation, cv Zt(1 - s) = cd D^s Zt(s) with D the         *)
(*       absolute value of the discriminant of k, and the growth of Zt,      *)
(*       |Zt(s)| <= B (|s| + 1)^2 in every vertical strip. That form is      *)
(*       proved from ERH_TATE_POLAR_ALGEBRA_EXPLICIT (the algebra, with the  *)
(*       formulas for Zt and for the factor; ERH_TATE_POLAR_ALGEBRA_ENTIRE   *)
(*       is its part without them), the Euler product                        *)
(*       ERH_TATE_EULER_STANDARD_PRODUCT (RH/erh_tate_euler.ml), the Gamma   *)
(*       factor of RH/erh_tate_arch.ml, ERH_TATE_POLAR_STANDARD_FE and       *)
(*       TATE_ZETA_STANDARD_DUAL, in which the finite idele 1 has the        *)
(*       norm 1.                                                             *)
(*                                                                           *)
(* The reflection uses the dual side of the standard function                *)
(* (TATE_ZETA_STANDARD_DUAL: the zeta integral of the transform is a         *)
(* constant times N^s times the standard one); only the implication (a       *)
(* zero of the standard integral is a zero of the dual one) is used, so      *)
(* the constant need not be known to be nonzero.                             *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 18 theorems of this file are kept;  *)
(* ERH_TATE_POLAR_UPPER_BOUNDED, ERH_TATE_POLAR_ALGEBRA_EXPLICIT and         *)
(* ERH_TATE_POLAR_TRIVIAL_DATA_GROWTH were added to them.                    *)

type_invention_error := false;;
needs "FLT/tateglobal_zeta.ml";;
needs "FLT/tateglobal_standard.ml";;
needs "FLT/tateglobal_euler.ml";;
needs "FLT/artinfe.ml";;
needs "RH/erh_hecke_l.ml";;
needs "RH/erh_dedekind_zeta.ml";;
needs "RH/erh_tate_arch.ml";;
needs "RH/erh_tate_euler.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The polar integrals: for a cut vl of the norms below 1 whose real         *)
(* integrals against dy / y are those of the cut at 1, the integral over a   *)
(* fundamental domain of |x|^s on the norms in vl is V / s for Re s > 0      *)
(* (first for real s by the norm integral formula, then by analytic          *)
(* continuation in s).                                                       *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_POLAR_CUT_INTEGRAL = prove
 (`!(k:A ring) mi dom vl V.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     dom IN measure_sets mi /\
     {x | ring_unit (adele_ring k) x /\ idele_norm k x IN vl}
     IN measure_sets mi /\
     (!r. &0 < r /\ r IN vl ==> r <= &1) /\
     (!a. &0 < a
          ==> ((\y. (if y IN vl then y rpow a else &0) * inv y)
               has_real_integral inv a) {y | &0 < y}) /\
     (!f. (!y. &0 < y ==> &0 <= f y) /\
          (\y. f y * inv y) real_integrable_on {y | &0 < y}
          ==> measure_real_integrable (restrict_measure mi dom)
                (\x. f(idele_norm k x)) /\
              measure_real_integral (restrict_measure mi dom)
                (\x. f(idele_norm k x)) =
              V * real_integral {y | &0 < y} (\y. f y * inv y))
     ==> !s. &0 < Re s
             ==> measure_integrable (restrict_measure mi dom)
                   (\x. if idele_norm k x IN vl
                        then Cx(idele_norm k x) cpow s else Cx(&0)) /\
                 measure_integral (restrict_measure mi dom)
                   (\x. if idele_norm k x IN vl
                        then Cx(idele_norm k x) cpow s else Cx(&0)) =
                 Cx V / s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cut")
    (LABEL_TAC "nif"))))))) THEN
  ABBREV_TAC `mu = restrict_measure (mi:adele measure_space) dom` THEN
  SUBGOAL_THEN
   `measure_carrier (mu:adele measure_space) = dom /\
    (!x:adele. x IN dom
                ==> ring_unit (adele_ring k) x /\ &0 < idele_norm k x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "mu" THEN ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
    MP_TAC(ISPECL [`mi:adele measure_space`; `dom:adele->bool`]
      MEASURE_SETS_SUBSET_CARRIER) THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP IDELE_HAAR_MEASURE_CARRIER) THEN
    ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; IDELE_NORM_POS];
    ALL_TAC] THEN
  (* The real integrals. *)
  SUBGOAL_THEN
   `!a. &0 < a
        ==> measure_real_integrable mu
              (\x. if idele_norm (k:A ring) x IN vl
                   then idele_norm k x rpow a else &0) /\
            measure_real_integral mu
              (\x. if idele_norm (k:A ring) x IN vl
                   then idele_norm k x rpow a else &0) = V * inv a`
  (LABEL_TAC "re") THENL
   [X_GEN_TAC `a:real` THEN DISCH_TAC THEN
    USE_THEN "cut" (ASSUME_TAC o C MP (ASSUME `&0 < a`) o SPEC `a:real`) THEN
    USE_THEN "nif"
     (MP_TAC o SPEC `\y:real. if y IN vl then y rpow a else &0`) THEN
    ASM_SMT_TAC[RPOW_POS_LE; real_integrable_on;
      REAL_INTEGRAL_UNIQUE];
    ALL_TAC] THEN
  (* Measurability, the domination and holomorphy in s. *)
  SUBGOAL_THEN
   `!z. measure_measurable mu
          (\x. if idele_norm (k:A ring) x IN vl
               then Cx(idele_norm k x) cpow z else Cx(&0))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN EXPAND_TAC "mu" THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT_IMP; IDELE_NORM_CASES_MEASURABLE;
      CONTINUOUS_MAP_IDELE_NORM_CPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z w x. &0 < Re w /\ Re w <= Re z /\ x IN dom
            ==> norm(if idele_norm (k:A ring) x IN vl
                     then Cx(idele_norm k x) cpow z else Cx(&0)) <=
                (if idele_norm (k:A ring) x IN vl
                 then idele_norm k x rpow (Re w) else &0)`
  (LABEL_TAC "bd") THENL
   [ASM_SMT_TAC[NORM_CPOW; REAL_CX; RE_CX;
     COMPLEX_NORM_CX; RPOW_MONO_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. measure_integral mu
          (\x. if idele_norm (k:A ring) x IN vl
               then Cx(idele_norm k x) cpow z else Cx(&0)))
    holomorphic_on {z | Re z > &0}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MEASURE_INTEGRAL_OF_LOCALLY_DOMINATED THEN
    ASM_REWRITE_TAC[OPEN_HALFSPACE_RE_GT] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_CPOW_RIGHT;
       HOLOMORPHIC_ON_ID];
      ALL_TAC] THEN
    X_GEN_TAC `z0:complex` THEN REWRITE_TAC[IN_ELIM_THM; real_gt] THEN
    DISCH_TAC THEN EXISTS_TAC `Re z0 / &2` THEN
    EXISTS_TAC `\x. if idele_norm (k:A ring) x IN vl
                    then idele_norm k x rpow (Re z0 / &2) else &0` THEN
    ASM_SIMP_TAC[REAL_HALF] THEN
    MAP_EVERY X_GEN_TAC [`z:complex`; `x:adele`] THEN
    REWRITE_TAC[IN_BALL] THEN STRIP_TAC THEN
    USE_THEN "bd"
     (MP_TAC o SPECL [`z:complex`; `Cx(Re z0 / &2)`; `x:adele`]) THEN
    ASM_SMT_TAC[RE_CX; COMPLEX_NORM_GE_RE_IM; dist; RE_SUB];
    ALL_TAC] THEN
  (* Integrability. *)
  SUBGOAL_THEN
   `!s. &0 < Re s
        ==> measure_integrable mu
             (\x. if idele_norm (k:A ring) x IN vl
                  then Cx(idele_norm k x) cpow s else Cx(&0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_INTEGRABLE_NORM_DOMINATED];
    ALL_TAC] THEN
  (* The identity theorem from the real half-line. *)
  SUBGOAL_THEN
   `!s. s IN {z | Re z > &0}
        ==> (\z. measure_integral mu
                  (\x. if idele_norm (k:A ring) x IN vl
                       then Cx(idele_norm k x) cpow z else Cx(&0)) -
                 Cx V / z) s = Cx(&0)`
  MP_TAC THENL
   [MATCH_MP_TAC ANALYTIC_CONTINUATION THEN
    EXISTS_TAC `{z:complex | real z /\ &0 < Re z}` THEN
    EXISTS_TAC `Cx(&1)` THEN
    REWRITE_TAC[OPEN_HALFSPACE_RE_GT] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[CONVEX_CONNECTED; CONVEX_HALFSPACE_RE_GT];
      MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID; IN_ELIM_THM;
                  real_gt] THEN
      ASM_SMT_TAC[RE_CX];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; real_gt] THEN MESON_TAC[];
      REWRITE_TAC[IN_ELIM_THM; RE_CX; real_gt; REAL_LT_01];
      REWRITE_TAC[LIMPT_APPROACHABLE; IN_ELIM_THM] THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      EXISTS_TAC `Cx(&1 + e / &2)` THEN
      REWRITE_TAC[REAL_CX; RE_CX; CX_INJ; dist; GSYM CX_SUB;
                  COMPLEX_NORM_CX] THEN
      ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[CX_RE_OF_REAL; COMPLEX_SUB_0;
        RSEB_INTEGRAL_EQ_ON; CPOW_REAL_REAL; REAL_CX; RE_CX; rpow;
        MEASURE_INTEGRAL_CX; CX_MUL; CX_INV; complex_div]];
    ASM_SIMP_TAC[IN_ELIM_THM; real_gt; COMPLEX_SUB_0]]);;

let ERH_TATE_POLAR_NORM_INTEGRAL = prove
 (`!(k:A ring) mi dom.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) mi dom
     ==> ?V. &0 < V /\
             !s. &0 < Re s
                 ==> measure_integrable (restrict_measure mi dom)
                       (\x. if idele_norm k x < &1
                            then Cx(idele_norm k x) cpow s else Cx(&0)) /\
                     measure_integral (restrict_measure mi dom)
                       (\x. if idele_norm k x < &1
                            then Cx(idele_norm k x) cpow s else Cx(&0)) =
                     Cx V / s /\
                     measure_integrable (restrict_measure mi dom)
                       (\x. if idele_norm k x <= &1
                            then Cx(idele_norm k x) cpow s else Cx(&0)) /\
                     measure_integral (restrict_measure mi dom)
                       (\x. if idele_norm k x <= &1
                            then Cx(idele_norm k x) cpow s else Cx(&0)) =
                     Cx V / s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`; `dom:adele->bool`]
    EXISTS_IDELE_FUNDAMENTAL_DOMAIN_NORM_INTEGRAL_EQ_MUL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `V:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(dom:adele->bool) IN measure_sets mi` ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`; `dom:adele->bool`;
                 `{r:real | r < &1}`; `V:real`]
    ERH_TATE_POLAR_CUT_INTEGRAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`; `dom:adele->bool`;
                 `{r:real | r <= &1}`; `V:real`]
    ERH_TATE_POLAR_CUT_INTEGRAL) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; IDELE_NORM_SET_MEASURABLE; REAL_OPEN_HALFSPACE_LT;
               REAL_CLOSED_HALFSPACE_LE; REAL_LT_IMP_LE;
               HAS_REAL_INTEGRAL_RPOW_CUTOFF_INV] THEN
  DISCH_TAC THEN ANTS_TAC THENL
   [X_GEN_TAC `a:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE THEN
    ASM_SMT_TAC[HAS_REAL_INTEGRAL_RPOW_CUTOFF_INV; REAL_NEGLIGIBLE_SING];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The upper part of the zeta integral (over the ideles whose norm lies in   *)
(* a set u of numbers >= 1) is bounded on every half-plane Re s <= b: it is  *)
(* dominated there by the integral of the absolute values at s = b.          *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_POLAR_UPPER_BOUNDED = prove
 (`!(k:A ring) mi (om:adele->complex) (f:adele->complex) c hh u b.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     unitary_hecke_character k om /\ f IN adelic_schwartz_bruhat k /\
     &0 < c /\ (!y. &0 <= hh y) /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(hh y)) /\
     (!x. x IN ring_carrier(adele_ring k)
          ==> norm(f x) <=
              exp(--c * sum (complex_embeddings k)
                            (\e. norm(FST x e) pow 2)) * hh(SND x)) /\
     {x | ring_unit (adele_ring k) x /\ idele_norm k x IN u}
     IN measure_sets mi /\
     (!r. &0 < r /\ r IN u ==> &1 <= r)
     ==> ?B. !s. Re s <= b
                 ==> norm(measure_integral mi
                           (\x. if idele_norm k x IN u
                                then f x * om x * Cx(idele_norm k x) cpow s
                                else Cx(&0))) <= B`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `measure_real_integral mi
     (\x:adele. norm(if idele_norm (k:A ring) x IN u
                     then (f:adele->complex) x * om x *
                          Cx(idele_norm k x) cpow Cx b
                     else Cx(&0)))` THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_NORM_LE_DOMINATED THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TATE_ZETA_UPPER_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC [`c:real`; `hh:finite_adele->real`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_NORM_OF_INTEGRABLE THEN
    MATCH_MP_TAC TATE_ZETA_UPPER_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC [`c:real`; `hh:finite_adele->real`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `idele_norm (k:A ring) a IN u` THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    SUBGOAL_THEN `&0 < idele_norm (k:A ring) a /\ &1 <= idele_norm k a`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
       [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP IDELE_HAAR_MEASURE_CARRIER) THEN
        UNDISCH_TAC `(a:adele) IN measure_carrier mi` THEN SET_TAC[];
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE]) THEN
    ASM_SIMP_TAC[NORM_CPOW; REAL_CX; RE_CX; COMPLEX_NORM_CX;
                 REAL_ARITH `&0 < x ==> abs x = x`] THEN
    MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The functional equation of Tate's zeta integral for the trivial           *)
(* character, with the polar terms (which vanish, by TATE_ZETA_POLAR_ZERO    *)
(* of FLT/tateglobal_zeta.ml, for characters that are not 1 at some idele    *)
(* of norm 1).                                                               *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_POLAR_ONE_UNITARY = prove
 (`!k:A ring. unitary_hecke_character k (\x:adele. Cx(&1))`,
  REWRITE_TAC[unitary_hecke_character; HECKE_CHARACTER_TRIVIAL;
              COMPLEX_NORM_CX; REAL_ABS_NUM]);;

let ERH_TATE_POLAR_CPOW_SHIFT = prove
 (`!r s. &0 < r ==> Cx r cpow s * Cx(inv r) = Cx r cpow (s - Cx(&1))`,
  ASM_SMT_TAC[cpow; CX_INJ; COMPLEX_SUB_RDISTRIB;
    COMPLEX_MUL_LID; CEXP_SUB; CX_LOG; CX_EXP; EXP_LOG; CX_INV; complex_div]);;

let ERH_TATE_POLAR_ZETA_FE = prove
 (`!(k:A ring) (wb:num->A) m mi (psi:adele->complex)
    (f:adele->complex) (g:adele->complex) (cf:complex) (cg:complex)
    (c:real) (hh:finite_adele->real).
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) wb /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     f IN adelic_schwartz_bruhat k /\ g IN adelic_schwartz_bruhat k /\
     &0 < c /\ (!y. &0 <= hh y) /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(hh y)) /\
     (!x. x IN ring_carrier(adele_ring k)
          ==> norm(f x) <=
              exp(--c * sum (complex_embeddings k)
                            (\e. norm(FST x e) pow 2)) * hh(SND x) /\
              norm(g x) <=
              exp(--c * sum (complex_embeddings k)
                            (\e. norm(FST x e) pow 2)) * hh(SND x)) /\
     (!w. w IN ring_carrier(adele_ring k)
          ==> measure_integral m
                (\v. psi(ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) v w)) * f v) =
              cf * g w /\
              measure_integral m
                (\v. psi(ring_neg (adele_ring k)
                           (ring_mul (adele_ring k) v w)) * g v) =
              cg * f(ring_neg (adele_ring k) w)) /\
     ~(family_sum (ring_carrier k) (\a. f(adele_map k a)) = Cx(&0))
     ==> ~(Cx(measure_value m (adelic_box k wb)) = Cx(&0)) /\
         cf * cg = Cx(measure_value m (adelic_box k wb)) pow 2 /\
         ?Ef Eg V.
           Ef holomorphic_on (:complex) /\ Eg holomorphic_on (:complex) /\
           &0 < V /\
           (!s. Cx(measure_value m (adelic_box k wb)) * Ef(Cx(&1) - s) =
                cf * Eg s) /\
           (!b. ?B. !s. abs(Re s) <= b
                        ==> norm(Ef s) <= B /\ norm(Eg s) <= B) /\
           (!s. &1 < Re s
                ==> measure_integrable mi
                      (\x. f x * Cx(idele_norm k x) cpow s) /\
                    measure_integrable mi
                      (\x. g x * Cx(idele_norm k x) cpow s) /\
                    measure_integral mi
                      (\x. f x * Cx(idele_norm k x) cpow s) =
                    Ef s +
                    Cx V * (cf * inv(Cx(measure_value m (adelic_box k wb))) *
                            g(ring_0(adele_ring k)) / (s - Cx(&1)) -
                            f(ring_0(adele_ring k)) / s) /\
                    measure_integral mi
                      (\x. g x * Cx(idele_norm k x) cpow s) =
                    Eg s +
                    Cx V * (cg * inv(Cx(measure_value m (adelic_box k wb))) *
                            f(ring_0(adele_ring k)) / (s - Cx(&1)) -
                            g(ring_0(adele_ring k)) / s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TATE_GLOBAL_FOURIER_CONSTANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `vol = Cx(measure_value m (adelic_box (k:A ring) wb))` THEN
  MP_TAC(SPEC_ALL IDELE_NORM_CUT_MEASURABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASSUME_TAC(SPEC_ALL ERH_TATE_POLAR_ONE_UNITARY) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 (adele_ring (k:A ring)):adele`]
    ADELE_MAP_UNITS_MUL) THEN
  ASM_SIMP_TAC[RING_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!r. &0 < r /\ inv r < &1 ==> &1 <= r) /\
    (!r. &0 < r /\ &1 <= inv r ==> r <= &1)`
  STRIP_ASSUME_TAC THENL
   [MESON_TAC[REAL_INV_CUT_1; REAL_LT_IMP_LE]; ALL_TAC] THEN
  (* A fundamental domain and the constant V of its norm integrals. *)
  MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`]
    EXISTS_FUNDAMENTAL_DOMAIN_PRINCIPAL_IDELES_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dom:adele->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL ERH_TATE_POLAR_NORM_INTEGRAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pol"))) THEN
  (* The upper parts are entire. *)
  MAP_EVERY (fun (l,u,vl) ->
    MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`; `\x:adele. Cx(&1)`; u;
      `c:real`; `hh:finite_adele->real`; vl] TATE_ZETA_UPPER_HOLOMORPHIC) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; COMPLEX_MUL_LID] THEN
    DISCH_THEN(fun th -> LABEL_TAC l th THEN ASSUME_TAC(REWRITE_RULE[]
      (MATCH_MP ERH_TATE_EULER_HOLOMORPHIC_REFLECT th))))
   ["hf",`f:adele->complex`,`{r:real | &1 <= r}`;
    "hg",`g:adele->complex`,`{r:real | inv r < &1}`] THEN
  EXISTS_TAC
   `\s. measure_integral mi
          (\x:adele. if &1 <= idele_norm (k:A ring) x
                      then (f:adele->complex) x * Cx(idele_norm k x) cpow s
                      else Cx(&0)) +
        cf * inv vol *
        measure_integral mi
          (\x:adele. if inv(idele_norm k x) < &1
                      then (g:adele->complex) x *
                           Cx(idele_norm k x) cpow (Cx(&1) - s)
                      else Cx(&0))` THEN
  EXISTS_TAC
   `\s. measure_integral mi
          (\x:adele. if inv(idele_norm (k:A ring) x) < &1
                      then (g:adele->complex) x * Cx(idele_norm k x) cpow s
                      else Cx(&0)) +
        cg * inv vol *
        measure_integral mi
          (\x:adele. if &1 <= idele_norm k x
                      then (f:adele->complex) x *
                           Cx(idele_norm k x) cpow (Cx(&1) - s)
                      else Cx(&0))` THEN
  EXISTS_TAC `V:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST];
    ASM_SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST];
    X_GEN_TAC `s:complex` THEN
    REWRITE_TAC[COMPLEX_RING `Cx(&1) - (Cx(&1) - s) = s`] THEN
    UNDISCH_TAC `cf * cg = vol pow 2` THEN UNDISCH_TAC `~(vol = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    (* The two upper parts are bounded on Re s <= b + 1. *)
    X_GEN_TAC `b:real` THEN
    MAP_EVERY (fun (l,u,vl,B) ->
      MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`; `\x:adele. Cx(&1)`;
        u; `c:real`; `hh:finite_adele->real`; vl; `b + &1`]
       ERH_TATE_POLAR_UPPER_BOUNDED) THEN
      ASM_SIMP_TAC[IN_ELIM_THM; COMPLEX_MUL_LID] THEN
      DISCH_THEN(X_CHOOSE_THEN B (LABEL_TAC l)))
     ["bf",`f:adele->complex`,`{r:real | &1 <= r}`,`Bf:real`;
      "bg",`g:adele->complex`,`{r:real | inv r < &1}`,`Bg:real`] THEN
    EXISTS_TAC `(Bf + Bg) + (norm(cf:complex) * norm(inv vol) * Bg +
                             norm(cg:complex) * norm(inv vol) * Bf)` THEN
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `Re s <= b + &1 /\ Re(Cx(&1) - s) <= b + &1`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RE_SUB; RE_CX] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY (fun l -> REMOVE_THEN l (fun th ->
      MP_TAC(SPEC `s:complex` th) THEN MP_TAC(SPEC `Cx(&1) - s` th)))
     ["bf"; "bg"] THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= Bf /\ &0 <= Bg` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
       `n <= b ==> &0 <= n ==> &0 <= b`)) THEN
      REWRITE_TAC[NORM_POS_LE];
      ALL_TAC] THEN
    CONJ_TAC THEN
    W(MP_TAC o PART_MATCH lhand NORM_TRIANGLE o lhand o snd) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH `u <= v ==> n <= u ==> n <= v`) THENL
     [MATCH_MP_TAC(REAL_ARITH
       `a <= x /\ c <= y /\ &0 <= x' /\ &0 <= y'
        ==> a + c <= (x + x') + (y + y')`);
      MATCH_MP_TAC(REAL_ARITH
       `a <= x' /\ c <= y' /\ &0 <= x /\ &0 <= y
        ==> a + c <= (x + x') + (y + y')`)] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LE_MUL; NORM_POS_LE];
    ALL_TAC] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < Re s /\ &0 < Re(s - Cx(&1))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RE_SUB; RE_CX] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* The upper integrals at s. *)
  MAP_EVERY (fun (l,u,vl) ->
    MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`; `\x:adele. Cx(&1)`; u;
      `c:real`; `hh:finite_adele->real`; vl; `s:complex`]
     TATE_ZETA_UPPER_INTEGRABLE) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; COMPLEX_MUL_LID] THEN DISCH_THEN(LABEL_TAC l))
   ["i1",`f:adele->complex`,`{r:real | &1 <= r}`;
    "i2",`g:adele->complex`,`{r:real | inv r < &1}`] THEN
  (* The lower parts of f and of g, with their polar terms. *)
  MAP_EVERY (fun (u,v,cu,a,vl,li,le) ->
    MP_TAC(ISPECL [`k:A ring`; `wb:num->A`; `m:adele measure_space`;
      `mi:adele measure_space`; `dom:adele->bool`; `psi:adele->complex`;
      `\x:adele. Cx(&1)`; u; v; cu; a; `c:real`; `hh:finite_adele->real`; vl;
      `s:complex`] ERH_TATE_POLAR_LOWER) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; REAL_INV_INV; COMPLEX_MUL_LID; COMPLEX_INV_1;
                 ADELE_MAP_UNITS_MUL; REAL_LT_IMP_LE] THEN
    DISCH_THEN(fun th -> LABEL_TAC li (CONJUNCT1 th) THEN
                         LABEL_TAC le (last(CONJUNCTS th))))
   [`f:adele->complex`,`g:adele->complex`,`cf:complex`,
    `ring_1 (k:A ring)`,`{r:real | r < &1}`,"i3","e3";
    `g:adele->complex`,`f:adele->complex`,`cg:complex`,
    `ring_neg k (ring_1 (k:A ring))`,`{r:real | &1 <= inv r}`,"i4","e4"] THEN
  (* The polar integrals. *)
  MP_TAC(SPEC_ALL RSEB_DOM_UNITS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:adele. x IN dom ==> &0 < idele_norm (k:A ring) x`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IDELE_NORM_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral (restrict_measure mi dom)
     (\x:adele. if idele_norm (k:A ring) x < &1
                 then Cx(idele_norm k x) cpow s * Cx(inv(idele_norm k x))
                 else Cx(&0)) =
    measure_integral (restrict_measure mi dom)
     (\x:adele. if idele_norm (k:A ring) x < &1
                 then Cx(idele_norm k x) cpow (s - Cx(&1)) else Cx(&0)) /\
    measure_integral (restrict_measure mi dom)
     (\x:adele. if &1 <= inv(idele_norm (k:A ring) x)
                 then Cx(idele_norm k x) cpow s * Cx(inv(idele_norm k x))
                 else Cx(&0)) =
    measure_integral (restrict_measure mi dom)
     (\x:adele. if idele_norm (k:A ring) x <= &1
                 then Cx(idele_norm k x) cpow (s - Cx(&1)) else Cx(&0)) /\
    measure_integral (restrict_measure mi dom)
     (\x:adele. if &1 <= inv(idele_norm (k:A ring) x)
                 then Cx(idele_norm k x) cpow s else Cx(&0)) =
    measure_integral (restrict_measure mi dom)
     (\x:adele. if idele_norm (k:A ring) x <= &1
                 then Cx(idele_norm k x) cpow s else Cx(&0))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SMT_TAC[RSEB_INTEGRAL_EQ_ON; REAL_INV_CUT_1;
     ERH_TATE_POLAR_CPOW_SHIFT];
    ALL_TAC] THEN
  USE_THEN "pol" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE
    [MP (SPEC `s - Cx(&1)` th) (ASSUME `&0 < Re(s - Cx(&1))`);
     MP (SPEC `s:complex` th) (ASSUME `&0 < Re s`)])) THEN
  (* The two integrands are the sums of their two parts. *)
  USE_THEN "i1" (fun th1 -> USE_THEN "i3" (fun th3 ->
    MP_TAC(MATCH_MP ERH_TATE_EULER_INTEGRAL_SPLIT (CONJ th1 th3)))) THEN
  USE_THEN "i2" (fun th2 -> USE_THEN "i4" (fun th4 ->
    MP_TAC(MATCH_MP ERH_TATE_EULER_INTEGRAL_SPLIT (CONJ th2 th4)))) THEN
  REWRITE_TAC[REAL_NOT_LE; REAL_NOT_LT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `cf * cg = vol pow 2` THEN UNDISCH_TAC `~(vol = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The standard pair of the trivial character (the library standard          *)
(* function f0 and its dual g0 of FLT/artinfe.ml, for the standard           *)
(* additive character): the functional equation with the polar terms.        *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_POLAR_STANDARD_FE = prove
 (`!(k:A ring) mi (psi:adele->complex) (d:finite_adele)
    (f0:adele->complex) (g0:adele->complex).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e))))) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     (!x. f0 x =
          Cx(exp(--pi * sum (complex_embeddings k)
                            (\e. norm(FST x e) pow 2))) *
          (if ?z. z IN integral_finite_adeles (ring_of_integers k) /\
                  SND x =
                  ring_add (finite_adele_ring(ring_of_integers k))
                   (ring_1 (finite_adele_ring(ring_of_integers k)))
                   (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
           then Cx(&1) else Cx(&0))) /\
     (!x. g0 x =
          Cx(exp(--pi * sum (complex_embeddings k)
                            (\e. norm(FST x e) pow 2))) *
          (if !z. z IN integral_finite_adeles (ring_of_integers k)
                  ==> psi(ring_0(infinite_adele_ring k),
                          ring_mul (finite_adele_ring(ring_of_integers k))
                           (ring_mul (finite_adele_ring(ring_of_integers k))
                             d (SND x)) z) = Cx(&1)
           then psi(ring_0(infinite_adele_ring k),
                    ring_neg (finite_adele_ring(ring_of_integers k)) (SND x))
           else Cx(&0)))
     ==> ?Ef Eg V cv c1 c2.
           Ef holomorphic_on (:complex) /\ Eg holomorphic_on (:complex) /\
           &0 < V /\ ~(cv = Cx(&0)) /\ &0 < c1 /\ &0 < c2 /\
           Cx c1 * Cx c2 = cv pow 2 /\
           (!s. cv * Ef(Cx(&1) - s) = Cx c1 * Eg s) /\
           (!b. ?B. !s. abs(Re s) <= b
                        ==> norm(Ef s) <= B /\ norm(Eg s) <= B) /\
           (!s. &1 < Re s
                ==> measure_integrable mi
                      (\x. f0 x * Cx(idele_norm k x) cpow s) /\
                    measure_integrable mi
                      (\x. g0 x * Cx(idele_norm k x) cpow s) /\
                    measure_integral mi
                      (\x. f0 x * Cx(idele_norm k x) cpow s) =
                    Ef s +
                    Cx V * (Cx c1 * inv cv * g0(ring_0(adele_ring k)) /
                            (s - Cx(&1)) -
                            f0(ring_0(adele_ring k)) / s) /\
                    measure_integral mi
                      (\x. g0 x * Cx(idele_norm k x) cpow s) =
                    Eg s +
                    Cx V * (Cx c2 * inv cv * f0(ring_0(adele_ring k)) /
                            (s - Cx(&1)) -
                            g0(ring_0(adele_ring k)) / s))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o GSYM) (ASSUME_TAC o GSYM)))))))) THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_FREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `wb:num->A`) THEN
  MP_TAC(SPEC_ALL ADELE_RING_HAAR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:adele measure_space`) THEN
  MP_TAC(SPEC_ALL TATE_STANDARD_PAIR_FOURIER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `c2:real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL TATE_STANDARD_PAIR_SCHWARTZ_BRUHAT) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TATE_STANDARD_PAIR_MAJORANT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `hh:finite_adele->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL TATE_STANDARD_SUM_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `wb:num->A`; `m:adele measure_space`;
    `mi:adele measure_space`; `psi:adele->complex`;
    `f0:adele->complex`; `g0:adele->complex`; `Cx c1`; `Cx c2`; `pi`;
    `hh:finite_adele->real`] ERH_TATE_POLAR_ZETA_FE) THEN
  ASM_SMT_TAC[PI_POS]);;

(* ------------------------------------------------------------------------- *)
(* The Euler product of the trivial character is the Dedekind zeta           *)
(* function (the family product against the sequential product of            *)
(* DEDEKIND_ZETA_EULER_PRODUCT).                                             *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_POLAR_EULER_DEDEKIND = prove
 (`!(k:A ring) s z.
        number_field k /\ &1 < Re s /\
        ((\P. inv(erh_hecke_euler_den k (\x. Cx(&1)) P s))
         family_products z) (tr_arith_fin_place k)
        ==> z = dedekind_zeta k s`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
  EXISTS_TAC
   `\n. cproduct {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                      ~(P = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) P <= n}
                 (\P. inv(Cx(&1) -
                          inv(Cx(&(ideal_norm (ring_of_integers k) P))
                              cpow s)))` THEN
  ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; DEDEKIND_ZETA_EULER_PRODUCT] THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place (k:A ring)`;
    `\P. inv(erh_hecke_euler_den (k:A ring) (\x. Cx(&1)) P s)`;
    `z:complex`;
    `\n. {P | prime_ideal (ring_of_integers (k:A ring)) P /\
              ~(P = {ring_0 k}) /\
              ideal_norm (ring_of_integers k) P <= n}`]
   FAMILY_PRODUCTS_SEQUENTIALLY) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_FINITE_PRIME_IDEALS_BOUNDED_NORM] THEN
  REWRITE_TAC[erh_hecke_euler_den; ERH_HECKE_EULER_ONE; COMPLEX_MUL_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[tr_arith_fin_place; SUBSET; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A continuation is every entire h whose quotient by s - 1 is the Euler     *)
(* product of the trivial character on Re s > 1.                             *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_SHARP_EQ_EULER = prove
 (`!(k:A ring) g h.
        number_field k /\ erh_is_continuation k g /\
        h holomorphic_on (:complex) /\
        (!s. &1 < Re s
             ==> ((\P. inv(erh_hecke_euler_den k (\x. Cx(&1)) P s))
                  family_products (h s / (s - Cx(&1))))
                 (tr_arith_fin_place k))
        ==> g = h`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ERH_IS_CONTINUATION_EQ_OF_AGREES THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:complex`;
                 `(h:complex->complex) w / (w - Cx(&1))`]
    ERH_TATE_POLAR_EULER_DEDEKIND) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `~(w - Cx(&1) = Cx(&0))` MP_TAC THENL
   [ASM_SMT_TAC[RE_SUB; RE_CX];
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The trivial character: no odd real place, the even Gaussian, conductor    *)
(* exponents 0 (the finite idele 1 has the conductor valuations).            *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_POLAR_ONE_FACTS = prove
 (`!k:A ring.
        number_field k
        ==> erh_tate_arch_odd k (\x. Cx(&1)) = {} /\
            (!z. erh_tate_arch_gauss k {} z =
                 Cx(exp(--pi * sum (complex_embeddings k)
                                   (\e. norm(z e) pow 2)))) /\
            ring_unit (finite_adele_ring(ring_of_integers k))
                      (ring_1(finite_adele_ring(ring_of_integers k))) /\
            (!P. P IN tr_arith_fin_place k
                 ==> finite_adele_valuation (ring_of_integers k) P
                       (ring_1(finite_adele_ring(ring_of_integers k))) =
                     &(local_character_conductor (ring_of_integers k) P
                         (hecke_local_character k (\x. Cx(&1)) P)))`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; erh_tate_arch_odd; hecke_arch_character;
                IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[RE_NEG; RE_CX];
    REWRITE_TAC[erh_tate_arch_gauss; PRODUCT_CLAUSES; COMPLEX_MUL_LID];
    REWRITE_TAC[RING_UNIT_1];
    REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `local_character_conductor (ring_of_integers k) P
        (hecke_local_character (k:A ring) (\x. Cx(&1)) P) = 0`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[local_character_conductor; hecke_local_character; MINIMAL];
      MATCH_MP_TAC FINITE_ADELE_VALUATION_1 THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]]]);;

(* ------------------------------------------------------------------------- *)
(* The Gamma factor of the trivial character vanishes at 0 (a number field   *)
(* has an infinite place, and Gamma has a pole at 0).                        *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_POLAR_GAMMA_ZERO = prove
 (`!k:A ring.
        number_field k ==> erh_tate_arch_gamma k {} (Cx(&0)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cgamma(Cx(&0)) = Cx(&0)` ASSUME_TAC THENL
   [MP_TAC(SPEC `0` CGAMMA_POLES) THEN REWRITE_TAC[COMPLEX_NEG_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[erh_tate_arch_gamma; erh_tate_arch_gamma_r; NOT_IN_EMPTY;
    COMPLEX_ADD_LID; complex_div; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
    COMPLEX_ENTIRE] THEN
  ASM_SMT_TAC[ERH_TATE_ARCH_REAL_EMBEDDINGS; CPRODUCT_EQ_0; COMPLEX_POW_EQ_0;
    CARD_EQ_0; FINITE_INFINITE_PLACES; complex_infinite_places;
    real_infinite_places; infinite_places; IMAGE_EQ_EMPTY;
    COMPLEX_EMBEDDINGS_NONEMPTY]);;

(* ------------------------------------------------------------------------- *)
(* The algebra of the continuation: from the polar functional equation, the  *)
(* dual relation and the Euler product with its Gamma factor to an entire    *)
(* h = Q Zt with h(s) / (s - 1) the Euler product, Q nonzero on Re s > 0 and *)
(* Zt(1 - s) a multiple of Zt(s) (the integrals are abstracted as Zf, Zg).   *)
(* The first form gives Zt and the factor of its functional equation,        *)
(* c1 cd N^s, as formulas; the second is its part without the formulas: Q    *)
(* and Zt are entire, Q s = 1 / (c0 s G(s)) off 0, and                       *)
(* cv Zt(1 - s) = cw(s) Zt(s).                                               *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_POLAR_ALGEBRA_EXPLICIT = prove
 (`!(Ef:complex->complex) (Eg:complex->complex) (Zf:complex->complex)
    (Zg:complex->complex) (G:complex->complex) V cv c1 c2 f00 g00 c0 cd N
    (fam:complex->B->complex) (X:B->bool).
     Ef holomorphic_on (:complex) /\ Eg holomorphic_on (:complex) /\
     &0 < V /\ ~(cv = Cx(&0)) /\ &0 < c1 /\ Cx c1 * Cx c2 = cv pow 2 /\
     ~(g00 = Cx(&0)) /\ &0 < c0 /\
     (!s. cv * Ef(Cx(&1) - s) = Cx c1 * Eg s) /\
     (!s. &1 < Re s
          ==> Zf s = Ef s + Cx V * (Cx c1 * inv cv * g00 / (s - Cx(&1)) -
                                    f00 / s) /\
              Zg s = Eg s + Cx V * (Cx c2 * inv cv * f00 / (s - Cx(&1)) -
                                    g00 / s) /\
              Zg s = cd * Cx N cpow s * Zf s /\
              ?w. (fam s family_products w) X /\ Zf s = Cx c0 * G s * w) /\
     (\s. inv(G s)) holomorphic_on (:complex) /\ G(Cx(&0)) = Cx(&0) /\
     (!s. &0 < Re s ==> ~(G s = Cx(&0)))
     ==> ?(h:complex->complex) (Q:complex->complex) (Zt:complex->complex).
           h holomorphic_on (:complex) /\
           Q holomorphic_on (:complex) /\
           Zt holomorphic_on (:complex) /\
           (!s. h s = Q s * Zt s) /\
           ~(h(Cx(&1)) = Cx(&0)) /\
           (!s. &0 < Re s ==> ~(Q s = Cx(&0))) /\
           (!s. ~(s = Cx(&0)) ==> Q s = inv(Cx c0 * G s) / s) /\
           (!s. &1 < Re s
                ==> (fam s family_products (h s / (s - Cx(&1)))) X) /\
           (!s. cv * Zt(Cx(&1) - s) = (Cx c1 * cd) * Cx N cpow s * Zt s) /\
           (!s. Zt s = s * (s - Cx(&1)) * Ef s +
                       Cx V * (Cx c1 * inv cv * g00 * s -
                               f00 * (s - Cx(&1))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fe") (CONJUNCTS_THEN2 (LABEL_TAC "re")
   STRIP_ASSUME_TAC)))))))))) THEN
  (* The reciprocal of the Gamma factor and its divided version. *)
  SUBGOAL_THEN
   `?Q:complex->complex.
        Q holomorphic_on (:complex) /\
        (!s. ~(s = Cx(&0)) ==> Q s = inv(Cx c0 * G s) / s)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\s. if s = Cx(&0)
          then complex_derivative (\s. inv(Cx c0) * inv(G s)) (Cx(&0))
          else ((\s. inv(Cx c0) * inv(G s:complex)) s -
                (\s. inv(Cx c0) * inv(G s)) (Cx(&0))) / (s - Cx(&0))` THEN
    ASM_SIMP_TAC[POLE_LEMMA_OPEN; OPEN_UNIV; HOLOMORPHIC_ON_MUL;
      HOLOMORPHIC_ON_CONST; COMPLEX_INV_0; COMPLEX_MUL_RZERO;
      COMPLEX_SUB_RZERO; COMPLEX_INV_MUL];
    ALL_TAC] THEN
  ABBREV_TAC
   `Zt = \s:complex. s * (s - Cx(&1)) * Ef s +
                     Cx V * (Cx c1 * inv cv * g00 * s -
                             f00 * (s - Cx(&1)))` THEN
  ABBREV_TAC
   `Zgt = \s:complex. s * (s - Cx(&1)) * Eg s +
                      Cx V * (Cx c2 * inv cv * f00 * s -
                              g00 * (s - Cx(&1)))` THEN
  SUBGOAL_THEN `(Zt:complex->complex) holomorphic_on (:complex) /\
                (Zgt:complex->complex) holomorphic_on (:complex)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Zt"; "Zgt"] THEN
    REPEAT((MATCH_MP_TAC HOLOMORPHIC_ON_ADD ORELSE
            MATCH_MP_TAC HOLOMORPHIC_ON_SUB ORELSE
            MATCH_MP_TAC HOLOMORPHIC_ON_MUL ORELSE CONJ_TAC) THEN
           TRY CONJ_TAC) THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID];
    ALL_TAC] THEN
  (* The dual relation on all of C. *)
  SUBGOAL_THEN `!s. Zgt s = cd * Cx N cpow s * (Zt:complex->complex) s`
  (LABEL_TAC "dual") THENL
   [ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
    MP_TAC(ISPECL [`\s:complex. Zgt s - cd * Cx N cpow s * Zt s`;
                   `(:complex)`; `{s:complex | Re s > &1}`; `Cx(&2)`]
      ANALYTIC_CONTINUATION) THEN
    REWRITE_TAC[IN_UNIV; OPEN_UNIV; CONNECTED_UNIV; SUBSET_UNIV] THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL;
        HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_CPOW_RIGHT; HOLOMORPHIC_ON_ID];
      MATCH_MP_TAC LIMPT_OF_OPEN THEN
      REWRITE_TAC[IN_ELIM_THM; RE_CX; OPEN_HALFSPACE_RE_GT] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[IN_ELIM_THM; real_gt] THEN X_GEN_TAC `s:complex` THEN
      DISCH_TAC THEN
      USE_THEN "re" (MP_TAC o CONJUNCT1 o REWRITE_RULE[CONJ_ASSOC] o
        C MP (ASSUME `&1 < Re s`) o SPEC `s:complex`) THEN
      SUBGOAL_THEN `~(s = Cx(&0)) /\ ~(s - Cx(&1) = Cx(&0))` MP_TAC THENL
       [ASM_SMT_TAC[RE_SUB; RE_CX];
        ALL_TAC] THEN
      MAP_EVERY EXPAND_TAC ["Zt"; "Zgt"] THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx c0 = Cx(&0))` (LABEL_TAC "c0") THENL
   [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\s:complex. (Q:complex->complex) s * Zt s`; `Q:complex->complex`;
    `Zt:complex->complex`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[RE_CX; COMPLEX_SUB_REFL; COMPLEX_ADD_LID;
      COMPLEX_SUB_RZERO; COMPLEX_DIV_1; COMPLEX_ENTIRE; COMPLEX_INV_EQ_0];
    ASM_SMT_TAC[COMPLEX_DIV_EQ_0; COMPLEX_INV_EQ_0; COMPLEX_ENTIRE];
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    USE_THEN "re"
     (MP_TAC o C MP (ASSUME `&1 < Re s`) o SPEC `s:complex`) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zf")
     (X_CHOOSE_THEN `w:complex` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zw")) o
      CONJUNCT2 o CONJUNCT2)) THEN
    SUBGOAL_THEN `~(s = Cx(&0)) /\ ~(s - Cx(&1) = Cx(&0)) /\
                  ~(G(s:complex) = Cx(&0))`
    (LABEL_TAC "nz") THENL
     [ASM_SMT_TAC[RE_SUB; RE_CX];
      ALL_TAC] THEN
    SUBGOAL_THEN `((Q:complex->complex) s * Zt s) / (s - Cx(&1)) = w`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "Zt" THEN
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["zw"; "zf"; "c0"; "nz"] THEN
    CONV_TAC COMPLEX_FIELD;
    X_GEN_TAC `s:complex` THEN
    USE_THEN "fe" (MP_TAC o SPEC `s:complex`) THEN
    USE_THEN "dual" (MP_TAC o SPEC `s:complex`) THEN
    MAP_EVERY EXPAND_TAC ["Zt"; "Zgt"] THEN
    UNDISCH_TAC `Cx c1 * Cx c2 = cv pow 2` THEN
    UNDISCH_TAC `~(cv = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    GEN_TAC THEN EXPAND_TAC "Zt" THEN REWRITE_TAC[]]);;

let ERH_TATE_POLAR_ALGEBRA_ENTIRE = prove
 (`!(Ef:complex->complex) (Eg:complex->complex) (Zf:complex->complex)
    (Zg:complex->complex) (G:complex->complex) V cv c1 c2 f00 g00 c0 cd N
    (fam:complex->B->complex) (X:B->bool).
     Ef holomorphic_on (:complex) /\ Eg holomorphic_on (:complex) /\
     &0 < V /\ ~(cv = Cx(&0)) /\ &0 < c1 /\ Cx c1 * Cx c2 = cv pow 2 /\
     ~(g00 = Cx(&0)) /\ &0 < c0 /\
     (!s. cv * Ef(Cx(&1) - s) = Cx c1 * Eg s) /\
     (!s. &1 < Re s
          ==> Zf s = Ef s + Cx V * (Cx c1 * inv cv * g00 / (s - Cx(&1)) -
                                    f00 / s) /\
              Zg s = Eg s + Cx V * (Cx c2 * inv cv * f00 / (s - Cx(&1)) -
                                    g00 / s) /\
              Zg s = cd * Cx N cpow s * Zf s /\
              ?w. (fam s family_products w) X /\ Zf s = Cx c0 * G s * w) /\
     (\s. inv(G s)) holomorphic_on (:complex) /\ G(Cx(&0)) = Cx(&0) /\
     (!s. &0 < Re s ==> ~(G s = Cx(&0)))
     ==> ?(h:complex->complex) (Q:complex->complex) (Zt:complex->complex)
          (cw:complex->complex).
           h holomorphic_on (:complex) /\
           Q holomorphic_on (:complex) /\
           Zt holomorphic_on (:complex) /\
           (!s. h s = Q s * Zt s) /\
           ~(h(Cx(&1)) = Cx(&0)) /\
           (!s. &0 < Re s ==> ~(Q s = Cx(&0))) /\
           (!s. ~(s = Cx(&0)) ==> Q s = inv(Cx c0 * G s) / s) /\
           (!s. &1 < Re s
                ==> (fam s family_products (h s / (s - Cx(&1)))) X) /\
           (!s. cv * Zt(Cx(&1) - s) = cw s * Zt s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP ERH_TATE_POLAR_ALGEBRA_EXPLICIT) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  EXISTS_TAC `\s:complex. (Cx c1 * cd) * Cx N cpow s` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The continuation data of the trivial character: the standard pair for     *)
(* the standard additive character and the conductor idele 1, its Euler      *)
(* product (ERH_TATE_EULER_STANDARD_PRODUCT), the polar functional equation  *)
(* and the dual side (TATE_ZETA_STANDARD_DUAL), through the algebra lemma.   *)
(* The first form has the factor of the functional equation, cd D^s with D   *)
(* the absolute value of the discriminant of k, and the growth of Zt in      *)
(* vertical strips, from the bound of Ef in ERH_TATE_POLAR_STANDARD_FE. The  *)
(* second has Q and Zt entire and Q s = 1 / (c0 s G(s)) off 0 with           *)
(* G = erh_tate_arch_gamma k {} and c0 > 0; the third is its part without    *)
(* these.                                                                    *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_POLAR_TRIVIAL_DATA_GROWTH = prove
 (`!k:A ring.
        number_field k
        ==> ?(h:complex->complex) (Q:complex->complex) (Zt:complex->complex)
             (cv:complex) (cd:complex) (c0:real).
              h holomorphic_on (:complex) /\
              Q holomorphic_on (:complex) /\
              Zt holomorphic_on (:complex) /\
              (!s. h s = Q s * Zt s) /\
              ~(h(Cx(&1)) = Cx(&0)) /\
              (!s. &0 < Re s ==> ~(Q s = Cx(&0))) /\
              &0 < c0 /\
              (!s. ~(s = Cx(&0))
                   ==> Q s = inv(Cx c0 * erh_tate_arch_gamma k {} s) / s) /\
              (!s. &1 < Re s
                   ==> ((\P. inv(erh_hecke_euler_den k (\x. Cx(&1)) P s))
                        family_products (h s / (s - Cx(&1))))
                       (tr_arith_fin_place k)) /\
              ~(cv = Cx(&0)) /\
              (!s. cv * Zt(Cx(&1) - s) =
                   cd * Cx(abs(real_of_int(number_field_discriminant k)))
                        cpow s * Zt s) /\
              (!b. ?B. !s. abs(Re s) <= b
                           ==> norm(Zt s) <= B * (norm s + &1) pow 2)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_TATE_POLAR_ONE_FACTS) THEN
  MP_TAC(SPEC_ALL EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `mi:adele measure_space`) THEN
  MP_TAC(SPEC_ALL ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x0:adele` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPEC `k:A ring` STANDARD_ADELIC_CHARACTER_INFINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(!x. x IN ring_carrier(adele_ring k)
          ==> standard_adelic_character (k:A ring) x = Cx(&1))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  (* The standard pair f0, g0 and its polar functional equation. *)
  MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`;
    `standard_adelic_character (k:A ring)`;
    `ring_1(finite_adele_ring(ring_of_integers (k:A ring)))`]
   ERH_TATE_POLAR_STANDARD_FE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[]
   `(!(f:adele->complex) (g:adele->complex).
        (!x. f x = u x) /\ (!x. g x = v x) ==> P f g)
    ==> ?f g. (!x. u x = f x) /\ (!x. v x = g x) /\ P f g`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:adele->complex`
   (X_CHOOSE_THEN `g0:adele->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "f0") (CONJUNCTS_THEN2 (LABEL_TAC "g0")
   (X_CHOOSE_THEN `Ef:complex->complex`
   (X_CHOOSE_THEN `Eg:complex->complex` (X_CHOOSE_THEN `V:real`
   (X_CHOOSE_THEN `cv:complex` (X_CHOOSE_THEN `c1:real`
   (X_CHOOSE_THEN `c2:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fe") (CONJUNCTS_THEN2 MP_TAC
   (LABEL_TAC "zf")))))))))))))))))))) THEN
  (* The Euler product. *)
  MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`; `\x:adele. Cx(&1)`;
    `ring_1(finite_adele_ring(ring_of_integers (k:A ring)))`]
   ERH_TATE_EULER_STANDARD_PRODUCT) THEN
  ASM_REWRITE_TAC[ERH_HECKE_FINITE_ORDER_ONE; erh_tate_euler_ind;
                  COMPLEX_MUL_LID] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ep"))) THEN
  (* The dual side: the finite idele 1 has the norm 1, so the factor of the *)
  (* dual relation is the absolute value of the discriminant to the s.     *)
  SUBGOAL_THEN
   `finite_idele_norm (ring_of_integers (k:A ring))
      (ring_1(finite_adele_ring(ring_of_integers k))) = &1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_IDELE_NORM_INTEGRAL_UNITS THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
    MESON_TAC[RING_UNIT_1; SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`;
    `standard_adelic_character (k:A ring)`; `\x:adele. Cx(&1)`;
    `ring_1(finite_adele_ring(ring_of_integers (k:A ring)))`]
   TATE_ZETA_STANDARD_DUAL) THEN
  ASM_REWRITE_TAC[HECKE_CHARACTER_TRIVIAL; COMPLEX_MUL_LID; REAL_DIV_1] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_THEN `cd:complex` (LABEL_TAC "dual"))] THEN
  (* The dual standard function at 0. *)
  SUBGOAL_THEN
   `~((g0:adele->complex) (ring_0(adele_ring (k:A ring))) = Cx(&0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[adele_ring; PROD_RING; COMPLEX_ENTIRE; CX_INJ; REAL_EXP_NZ;
     adelic_additive_character; INTEGRAL_FINITE_ADELES_SUBRING; subring_of;
     RING_MUL_RZERO; RING_NEG_0; RING_MUL_LZERO];
    ALL_TAC] THEN
  (* The algebra. *)
  MP_TAC(ISPECL
   [`Ef:complex->complex`; `Eg:complex->complex`;
    `\s. measure_integral mi
          (\x:adele. f0 x * Cx(idele_norm (k:A ring) x) cpow s)`;
    `\s. measure_integral mi
          (\x:adele. g0 x * Cx(idele_norm (k:A ring) x) cpow s)`;
    `erh_tate_arch_gamma (k:A ring) {}`; `V:real`; `cv:complex`;
    `c1:real`; `c2:real`;
    `(f0:adele->complex) (ring_0(adele_ring (k:A ring)))`;
    `(g0:adele->complex) (ring_0(adele_ring (k:A ring)))`;
    `c0:real`; `cd:complex`;
    `abs(real_of_int(number_field_discriminant (k:A ring)))`;
    `\s P. inv(erh_hecke_euler_den (k:A ring) (\x. Cx(&1)) P s)`;
    `tr_arith_fin_place (k:A ring)`] ERH_TATE_POLAR_ALGEBRA_EXPLICIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN ASM_SMT_TAC[ERH_TATE_ARCH_GAMMA_INV_HOLOMORPHIC;
     ERH_TATE_POLAR_GAMMA_ZERO; ERH_TATE_ARCH_GAMMA_NONZERO];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex`
   (X_CHOOSE_THEN `Q:complex->complex` (X_CHOOSE_THEN `Zt:complex->complex`
     STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(LABEL_TAC "bd") THEN
  MAP_EVERY EXISTS_TAC
   [`h:complex->complex`; `Q:complex->complex`; `Zt:complex->complex`;
    `cv:complex`; `Cx c1 * cd`; `c0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  (* The growth of Zt, from the bound of Ef in vertical strips. *)
  MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
   [`(g0:adele->complex) (ring_0(adele_ring (k:A ring)))`,`g00:complex`;
    `(f0:adele->complex) (ring_0(adele_ring (k:A ring)))`,`f00:complex`] THEN
  MAP_EVERY X_GEN_TAC [`f00:complex`; `g00:complex`; `b:real`] THEN
  USE_THEN "bd" (X_CHOOSE_THEN `B:real` (LABEL_TAC "B") o SPEC `b:real`) THEN
  EXISTS_TAC `B + norm(Cx V * Cx c1 * inv cv * g00) + norm(Cx V * f00)` THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  USE_THEN "B" (MP_TAC o CONJUNCT1 o C MP (ASSUME `abs(Re s) <= b`) o
    SPEC `s:complex`) THEN
  SPEC_TAC(`(Ef:complex->complex) s`,`e:complex`) THEN GEN_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `norm(s:complex) <= norm s + &1 /\ norm(s - Cx(&1)) <= norm s + &1 /\
    norm s <= (norm s + &1) pow 2 /\
    norm(s - Cx(&1)) <= (norm s + &1) pow 2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `norm(s:complex)` REAL_LE_SQUARE) THEN
    MP_TAC(ISPEC `s:complex` NORM_POS_LE) THEN
    MP_TAC(NORM_ARITH `norm(s - Cx(&1)) <= norm s + norm(Cx(&1))`) THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
   [COMPLEX_SUB_LDISTRIB] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm x <= a /\ norm y <= b /\ norm z <= c
    ==> norm(x + (y - z):complex) <= a + b + c`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; GSYM REAL_MUL_ASSOC] THEN
  REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[REAL_RING `(b:real) * m pow 2 = m * m * b`] THEN
    ASM_SIMP_TAC[REAL_LE_MUL2; REAL_LE_MUL; NORM_POS_LE];
    ALL_TAC; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE]) THEN
  ASM_REWRITE_TAC[]);;

let ERH_TATE_POLAR_TRIVIAL_DATA_ENTIRE = prove
 (`!k:A ring.
        number_field k
        ==> ?(h:complex->complex) (Q:complex->complex) (Zt:complex->complex)
             (cv:complex) (cw:complex->complex) (c0:real).
              h holomorphic_on (:complex) /\
              Q holomorphic_on (:complex) /\
              Zt holomorphic_on (:complex) /\
              (!s. h s = Q s * Zt s) /\
              ~(h(Cx(&1)) = Cx(&0)) /\
              (!s. &0 < Re s ==> ~(Q s = Cx(&0))) /\
              &0 < c0 /\
              (!s. ~(s = Cx(&0))
                   ==> Q s = inv(Cx c0 * erh_tate_arch_gamma k {} s) / s) /\
              (!s. &1 < Re s
                   ==> ((\P. inv(erh_hecke_euler_den k (\x. Cx(&1)) P s))
                        family_products (h s / (s - Cx(&1))))
                       (tr_arith_fin_place k)) /\
              ~(cv = Cx(&0)) /\
              (!s. cv * Zt(Cx(&1) - s) = cw s * Zt s)`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP ERH_TATE_POLAR_TRIVIAL_DATA_GROWTH) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `cd:complex` (X_CHOOSE_THEN `c0:real`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`\s. cd * Cx(abs(real_of_int(number_field_discriminant (k:A ring))))
              cpow s`; `c0:real`] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

let ERH_TATE_POLAR_TRIVIAL_DATA = prove
 (`!k:A ring.
        number_field k
        ==> ?(h:complex->complex) (Q:complex->complex) (Zt:complex->complex)
             (cv:complex) (cw:complex->complex).
              h holomorphic_on (:complex) /\
              (!s. h s = Q s * Zt s) /\
              ~(h(Cx(&1)) = Cx(&0)) /\
              (!s. &0 < Re s ==> ~(Q s = Cx(&0))) /\
              (!s. &1 < Re s
                   ==> ((\P. inv(erh_hecke_euler_den k (\x. Cx(&1)) P s))
                        family_products (h s / (s - Cx(&1))))
                       (tr_arith_fin_place k)) /\
              ~(cv = Cx(&0)) /\
              (!s. cv * Zt(Cx(&1) - s) = cw s * Zt s)`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP ERH_TATE_POLAR_TRIVIAL_DATA_ENTIRE) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The L-function of the trivial character: continuation with a simple pole  *)
(* at 1 (the trivial cases of ERH_HECKE_L_EXISTS and ERH_HECKE_L_ORDER_ONE). *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_POLAR_L_EXISTS = prove
 (`!(k:A ring) om.
        number_field k /\ finite_order_hecke_character k om /\
        erh_hecke_trivial k om
        ==> ?f. erh_hecke_is_l k om {} f /\
                erh_hecke_mero_order f (Cx(&1)) = --(&1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `erh_hecke_is_l (k:A ring) om {} =
                erh_hecke_is_l k (\x. Cx(&1)) {}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ERH_HECKE_IS_L_EULER_EQ THEN
    ASM_SIMP_TAC[ERH_HECKE_EULER_ONE; ERH_HECKE_EULER_TRIVIAL];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `h:complex->complex`
   (X_CHOOSE_THEN `Q:complex->complex` (X_CHOOSE_THEN `Zt:complex->complex`
   (X_CHOOSE_THEN `cv:complex` (X_CHOOSE_THEN `cw:complex->complex`
     STRIP_ASSUME_TAC)))) o MATCH_MP ERH_TATE_POLAR_TRIVIAL_DATA) THEN
  SUBGOAL_THEN `!z. (h:complex->complex) analytic_on {z}` ASSUME_TAC THENL
   [ASM_SMT_TAC[ANALYTIC_ON_SUBSET; ANALYTIC_ON_OPEN; OPEN_UNIV];
    ALL_TAC] THEN
  EXISTS_TAC `\s. (h:complex->complex) s / (s - Cx(&1))` THEN
  REWRITE_TAC[erh_hecke_is_l; NOT_IN_EMPTY] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ANALYTIC_ON_DIV; IN_SING; COMPLEX_SUB_0; ANALYTIC_ON_SUB;
      ANALYTIC_ON_ID; ANALYTIC_ON_CONST];
    REWRITE_TAC[erh_hecke_mero_nf] THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`--(&1):int`; `h:complex->complex`; `&1:real`] THEN
    ASM_REWRITE_TAC[REAL_LT_01; COMPLEX_ZPOW_NEG; COMPLEX_ZPOW_1; complex_div;
      COMPLEX_MUL_SYM];
    ASM_SIMP_TAC[];
    MATCH_MP_TAC ERH_HECKE_MERO_ORDER_SIMPLE_POLE THEN
    EXISTS_TAC `h:complex->complex` THEN
    ASM_REWRITE_TAC[EVENTUALLY_TRUE]]);;

(* ------------------------------------------------------------------------- *)
(* The symmetry of the strip zeros of the Dedekind zeta continuation         *)
(* (exactly ERH_HECKE_CONTINUATION_REFLECTS).                                *)
(* ------------------------------------------------------------------------- *)

let ERH_TATE_CONTINUATION_REFLECTS = prove
 (`!(k:A ring) g s.
        number_field k /\ erh_is_continuation k g /\
        &0 < Re s /\ Re s < &1 /\ g s = Cx(&0)
        ==> g(Cx(&1) - s) = Cx(&0)`,
  ASM_SMT_TAC[ERH_TATE_POLAR_TRIVIAL_DATA; ERH_GRH_SHARP_EQ_EULER;
    COMPLEX_ENTIRE]);;

