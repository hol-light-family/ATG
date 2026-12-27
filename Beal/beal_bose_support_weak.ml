(* ========================================================================= *)
(* Support file of Beal/beal_bose_weak.ml: the facts of real analysis that   *)
(* it uses and that are not in Beal/beal_lib_meas.ml, said in the density    *)
(* vocabulary of that file (a measure on the line is a density rho with      *)
(* beal_meas rho; Lebesgue measure is the density \r. &1; the interval       *)
(* integral from a to b, a <= b, is the integral over                        *)
(* {r | a < r /\ r <= b}).                                                   *)
(*                                                                           *)
(*   BEAL_BOSE_SUPPORT_CC_DENSE                                              *)
(*       continuous functions with compact support are dense in L1           *)
(*   BEAL_BOSE_SUPPORT_CC_UNIFORMLY_CONTINUOUS                               *)
(*       a continuous function with compact support is uniformly             *)
(*       continuous                                                          *)
(*   BEAL_BOSE_SUPPORT_LEBESGUE_IOC                                          *)
(*       the Lebesgue measure of {r | a < r /\ r <= b} is max (b - a) (&0)   *)
(*   BEAL_BOSE_SUPPORT_INTEGRAL_BOUND                                        *)
(*       the integral over s of a function bounded by c on s is at most      *)
(*       c times the measure of s                                            *)
(*   BEAL_BOSE_SUPPORT_INTEGRAL_ADJACENT                                     *)
(*       the integrals over adjacent intervals add                           *)
(*   BEAL_BOSE_SUPPORT_INTEGRAL_SUPPORT                                      *)
(*       the integral over a set outside which the function vanishes is      *)
(*       the integral over the line                                          *)
(*   BEAL_BOSE_SUPPORT_MEASURABLE_IOC                                        *)
(*       the sets {r | a < r /\ r <= b} are measurable                       *)
(*   BEAL_BOSE_SUPPORT_BELOW_LEBESGUE                                        *)
(*       what a measure below Lebesgue measure inherits: integrability and   *)
(*       the bound of the measure of an interval                             *)
(*   (The monotonicity of the integral in the measure, the integral of a     *)
(*   difference and of a constant, and the bound of an integral by the       *)
(*   integral of the absolute value are in Beal/beal_lib_meas.ml:            *)
(*   BEAL_MEAS_LE_INTEGRAL, BEAL_MEAS_INTEGRAL_SUB, _INTEGRAL_CONST,         *)
(*   _INTEGRAL_ABS_LE.)                                                      *)
(*                                                                           *)
(* The Stieltjes measures. Beal/beal_bose_weak.ml itself uses no Stieltjes   *)
(* measure and no layer cake formula (they are in                            *)
(* Beal/beal_bose_measure.ml): its theorem BEAL_LM_BOSE_IMPL_WEAK_OF_IOC is  *)
(* about any measures nu i, rho below Lebesgue measure. The Stieltjes        *)
(* measures enter where it is applied (Beal/beal_bose_zoom.ml,               *)
(* BEAL_LM_BOSE_IMPL_TENDS_LOG: nu i is the Stieltjes measure of             *)
(* y |-> F' (b * exp y), F' the derivative of F, and rho a multiple of       *)
(* Lebesgue measure). What is needed so that it can be applied there is      *)
(* the last statement of this file,                                          *)
(*   BEAL_BOSE_SUPPORT_STIELTJES: a nondecreasing function G with            *)
(*   G y - G x <= y - x for x <= y has a Stieltjes measure WITH A DENSITY    *)
(*   nu: beal_meas nu, nu below Lebesgue measure, and the measure of         *)
(*   {r | x < r /\ r <= y} is G y - G x.                                     *)
(* It is an interface statement: no proof of Beal/beal_bose_weak.ml uses     *)
(* it; Beal/beal_bose_support_stieltjes.ml rests on it for its density. A    *)
(* TRAP in this matter: real_derivative G x is an unspecified real number    *)
(* where G has no derivative, possibly negative, and beal_meas asks          *)
(* nonnegativity EVERYWHERE; a density defined by a derivative must be       *)
(* guarded (0 where there is no derivative) or chosen by @ from an           *)
(* existence statement such as this one.                                     *)
(*                                                                           *)
(* Encoding. A function f has compact support (the closure of the support    *)
(* is compact) when, on the line, real_bounded {x | ~(f x = &0)}; f is       *)
(* integrable for Lebesgue measure when                                      *)
(* beal_meas_integrable_on (\r. &1) (:real) f, that is                       *)
(* f absolutely_real_integrable_on (:real) (BEAL_MEAS_INTEGRAL_LEBESGUE).    *)
(* Junk: BEAL_BOSE_SUPPORT_INTEGRAL_BOUND holds also when f is not           *)
(* integrable (the integral is then 0); BEAL_BOSE_SUPPORT_LEBESGUE_IOC holds *)
(* for b < a (empty set, max (b - a) (&0) = &0).                             *)
(* Inputs: Beal/beal_lib_meas.ml.                                            *)
(* Used in Beal/beal_bose_weak.ml (its theorems are proved from the          *)
(* statements listed above; BEAL_BOSE_SUPPORT_LEBESGUE_IOC and               *)
(* _MEASURABLE_IOC enter through _BELOW_LEBESGUE) and                        *)
(* Beal/beal_bose_support_stieltjes.ml (BEAL_BOSE_SUPPORT_STIELTJES).        *)
(* The proofs. BEAL_BOSE_SUPPORT_CC_DENSE: the integral of abs f outside     *)
(* [-B,B] is small (HAS_REAL_INTEGRAL_ALT), the restriction of f to [-B,B]   *)
(* is approximated on [-B-1,B+1] by a continuous g0                          *)
(* (ABSOLUTELY_INTEGRABLE_APPROXIMATE_CONTINUOUS in its real form of         *)
(* 100/fourier.ml, the one bound to the name here), and g0 is                *)
(* multiplied by the cutoff max 0 (min 1 (B + 1 - abs x)).                   *)
(* BEAL_BOSE_SUPPORT_STIELTJES: the density is the derivative of G where G   *)
(* is differentiable and 0 elsewhere                                         *)
(* (REAL_LEBESGUE_DIFFERENTIATION_THEOREM_INCREASING,                        *)
(* LIPSCHITZ_IMP_ABSOLUTELY_CONTINUOUS,                                      *)
(* FUNDAMENTAL_THEOREM_OF_CALCULUS_ABSOLUTELY_CONTINUOUS).                   *)
(* The lemmas for them: BEAL_BOSE_SUPPORT_TAIL, _CUTOFF, _LIP_QUOT,          *)
(* _LIP_DERIV, _LIP_NEGLIGIBLE, _LIP_MEASURABLE, _LIP_FTC.                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_lib_meas.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Continuous functions with compact support.                                *)
(* ------------------------------------------------------------------------- *)

(* the integral of an integrable function outside a large interval is small  *)
let BEAL_BOSE_SUPPORT_TAIL = prove
 (`!g e. g absolutely_real_integrable_on (:real) /\ &0 < e
         ==> ?B. &0 < B /\
                 real_integral (:real) (\x. abs(g x)) -
                 real_integral (real_interval[--B,B]) (\x. abs(g x)) < e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE o
    MATCH_MP ABSOLUTELY_REAL_INTEGRABLE_ABS) THEN
  REWRITE_TAC[HAS_REAL_INTEGRAL_INTEGRAL] THEN
  GEN_REWRITE_TAC LAND_CONV [HAS_REAL_INTEGRAL_ALT] THEN
  REWRITE_TAC[IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`--B:real`; `B:real`]) THEN
  REWRITE_TAC[SUBSET; IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; REAL_ARITH_TAC]);;

(* a continuous cutoff: 1 on [-B,B], 0 outside [-B-1,B+1], between 0 and 1   *)
let BEAL_BOSE_SUPPORT_CUTOFF = prove
 (`!B. (\x. max (&0) (min (&1) (B + &1 - abs x))) real_continuous_on (:real) /\
       (!x. &0 <= max (&0) (min (&1) (B + &1 - abs x)) /\
            max (&0) (min (&1) (B + &1 - abs x)) <= &1) /\
       (!x. x IN real_interval[--B,B]
            ==> max (&0) (min (&1) (B + &1 - abs x)) = &1) /\
       (!x. ~(x IN real_interval[--(B + &1),B + &1])
            ==> max (&0) (min (&1) (B + &1 - abs x)) = &0)`,
  GEN_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MP_TAC(ISPECL [`\x:real. &0`; `\x:real. min (&1) (B + &1 - abs x)`;
                 `(:real)`] REAL_CONTINUOUS_ON_MAX) THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
  MATCH_MP_TAC(TAUT `a ==> (a ==> c) ==> c`) THEN
  MP_TAC(ISPECL [`\x:real. &1`; `\x:real. B + &1 - abs x`; `(:real)`]
    REAL_CONTINUOUS_ON_MIN) THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
  MATCH_MP_TAC(TAUT `a ==> (a ==> c) ==> c`) THEN
  MP_TAC(ISPECL [`\x:real. B:real`; `\x:real. &1 - abs x`; `(:real)`]
    REAL_CONTINUOUS_ON_ADD) THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
  MATCH_MP_TAC(TAUT `a ==> (a ==> c) ==> c`) THEN
  MP_TAC(ISPECL [`\x:real. &1`; `\x:real. abs x`; `(:real)`]
    REAL_CONTINUOUS_ON_SUB) THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
  MATCH_MP_TAC(TAUT `a ==> (a ==> c) ==> c`) THEN
  MP_TAC(ISPECL [`\x:real. x`; `(:real)`] REAL_CONTINUOUS_ON_ABS) THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_ID]);;

(* Continuous functions with compact support are dense in L1, for Lebesgue   *)
(* measure on the line                                                       *)
let BEAL_BOSE_SUPPORT_CC_DENSE = prove
 (`!f e. beal_meas_integrable_on (\r. &1) (:real) f /\ &0 < e
         ==> ?g. real_bounded {x | ~(g x = &0)} /\
                 beal_meas_integral_on (\r. &1) (:real)
                   (\x. abs(f x - g x)) <= e /\
                 g real_continuous_on (:real) /\
                 beal_meas_integrable_on (\r. &1) (:real) g`,
  REWRITE_TAC[BEAL_MEAS_INTEGRAL_LEBESGUE] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:real->real`; `e / &2`] BEAL_BOSE_SUPPORT_TAIL) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `f1 = \x. if x IN real_interval[--B,B] then (f:real->real) x
                       else &0` THEN
  ABBREV_TAC `S = real_interval[--(B + &1),B + &1]` THEN
  SUBGOAL_THEN `(f1:real->real) absolutely_real_integrable_on S` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["S"; "f1"] THEN
    MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_ON_SUBINTERVAL THEN
    EXISTS_TAC `(:real)` THEN
    REWRITE_TAC[SUBSET_UNIV; ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV] THEN
    MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_ON_SUBINTERVAL THEN
    EXISTS_TAC `(:real)` THEN ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f1:real->real`; `S:real->bool`; `e / &2`]
    ABSOLUTELY_INTEGRABLE_APPROXIMATE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN ANTS_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[REAL_MEASURABLE_REAL_INTERVAL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:real->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `B:real` BEAL_BOSE_SUPPORT_CUTOFF) THEN
  ABBREV_TAC `ph = \x. max (&0) (min (&1) (B + &1 - abs x))` THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[REWRITE_RULE[FUN_EQ_THM] th]) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN
  EXISTS_TAC `\x. (ph:real->real) x * (g0:real->real) x` THEN
  SUBGOAL_THEN `(\x. (ph:real->real) x * g0 x) real_continuous_on (:real)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. (ph:real->real) x * g0 x) absolutely_real_integrable_on (:real)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\x. (ph:real->real) x * g0 x) =
      (\x. if x IN S then (\x. ph x * g0 x) x else &0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_MUL_LZERO];
      ALL_TAC] THEN
    REWRITE_TAC[ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV] THEN
    MATCH_MP_TAC
      REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC `\x. abs((g0:real->real) x)` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      EXISTS_TAC `(:real)` THEN
      ASM_SIMP_TAC[CONTINUOUS_IMP_REAL_MEASURABLE_ON; SUBSET_UNIV] THEN
      EXPAND_TAC "S" THEN REWRITE_TAC[REAL_LEBESGUE_MEASURABLE_INTERVAL];
      MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_ABS THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_ABS_MUL] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th ->
        is_forall (concl th) && is_conj (snd (dest_forall (concl th))))) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[real_bounded; IN_ELIM_THM] THEN EXISTS_TAC `B + &1` THEN
    X_GEN_TAC `x:real` THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(ph:real->real) x = &0` (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. abs(f x - (ph:real->real) x * g0 x))
    absolutely_real_integrable_on (:real)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_ABS THEN
    MP_TAC(ISPECL [`f:real->real`; `\x. (ph:real->real) x * g0 x`; `(:real)`]
      ABSOLUTELY_REAL_INTEGRABLE_SUB) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\x. abs((f:real->real) x)) real_integrable_on (:real) /\
    (\x. if x IN real_interval[--B,B] then abs((f:real->real) x) else &0)
    real_integrable_on (:real) /\
    (\x. if x IN S then abs((f1:real->real) x - g0 x) else &0)
    real_integrable_on (:real)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_INTEGRABLE_RESTRICT_UNIV] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ c ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_ABS THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN
      EXISTS_TAC `(:real)` THEN ASM_REWRITE_TAC[SUBSET_UNIV];
      MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_ABS THEN
      MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_SUB THEN
      ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `real_integral (:real)
      (\x. (abs((f:real->real) x) -
            (if x IN real_interval[--B,B] then abs(f x) else &0)) +
           (if x IN S then abs((f1:real->real) x - g0 x) else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_LE THEN
    ASM_SIMP_TAC[ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE;
                 REAL_INTEGRABLE_ADD; REAL_INTEGRABLE_SUB] THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    EXPAND_TAC "f1" THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `x IN real_interval[--B,B]` THENL
     [SUBGOAL_THEN `(x:real) IN S` ASSUME_TAC THENL
       [UNDISCH_TAC `x IN real_interval[--B,B]` THEN EXPAND_TAC "S" THEN
        REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_MUL_LID] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `(x:real) IN S` THEN
    ASM_SIMP_TAC[REAL_MUL_LZERO] THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `abs(p * g) <= abs g
      ==> abs(f - p * g) <= (abs f - &0) + abs(&0 - g)`) THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th ->
      is_forall (concl th) && is_conj (snd (dest_forall (concl th))))) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_ADD; REAL_INTEGRAL_SUB; REAL_INTEGRABLE_SUB] THEN
  REWRITE_TAC[REAL_INTEGRAL_RESTRICT_UNIV] THEN ASM_REAL_ARITH_TAC);;

(* A continuous function with compact support is uniformly continuous *)
let BEAL_BOSE_SUPPORT_CC_UNIFORMLY_CONTINUOUS = prove
 (`!f. f real_continuous_on (:real) /\ real_bounded {x | ~(f x = &0)}
       ==> f real_uniformly_continuous_on (:real)`,
  GEN_TAC THEN REWRITE_TAC[REAL_BOUNDED_POS; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:real->real`; `real_interval[--(B + &1),B + &1]`]
    REAL_COMPACT_UNIFORMLY_CONTINUOUS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_COMPACT_INTERVAL] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real)` THEN ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[real_uniformly_continuous_on; IN_UNIV; IN_REAL_INTERVAL] THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d (&1)` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `x':real`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `abs x <= B + &1 /\ abs x' <= B + &1` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(f:real->real) x = &0 /\ f x' = &0`
   (fun th -> REWRITE_TAC[th])
  THENL
   [CONJ_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `!x. ~((f:real->real) x = &0) ==> abs x <= B` THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `x:real` th) THEN MP_TAC(SPEC `x':real` th)) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Integrals over half-open intervals, in the density vocabulary.            *)
(* ------------------------------------------------------------------------- *)

(* The Lebesgue measure of a half-open interval *)
let BEAL_BOSE_SUPPORT_LEBESGUE_IOC = prove
 (`!a b. beal_meas_finite (\r. &1) {r | a < r /\ r <= b} /\
         beal_meas_real (\r. &1) {r | a < r /\ r <= b} = max (b - a) (&0)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `a <= b` THENL
   [ALL_TAC;
    SUBGOAL_THEN `{r | a < r /\ r <= b} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[BEAL_MEAS_REAL_NEGLIGIBLE; REAL_NEGLIGIBLE_EMPTY] THEN
    ASM_REAL_ARITH_TAC] THEN
  MP_TAC(ISPECL [`\r:real. &1`; `{r | a < r /\ r <= b}`;
                 `real_interval[a,b]`; `\r:real. &1`]
    BEAL_MEAS_INTEGRAL_SPIKE_SET) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{a:real}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_UNION; IN_DIFF; IN_ELIM_THM;
                IN_REAL_INTERVAL; IN_SING] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[beal_meas_finite; beal_meas_real] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  REWRITE_TAC[BEAL_MEAS_INTEGRAL_LEBESGUE] THEN
  REWRITE_TAC[ABSOLUTELY_REAL_INTEGRABLE_CONST] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_CONST] THEN ASM_REAL_ARITH_TAC);;

let BEAL_BOSE_SUPPORT_MEASURABLE_IOC = prove
 (`!a b. real_lebesgue_measurable {r | a < r /\ r <= b}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{r | a < r /\ r <= b} = {r | r > a} INTER {r | r <= b}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LEBESGUE_MEASURABLE_INTER THEN
  SIMP_TAC[REAL_LEBESGUE_MEASURABLE_OPEN; REAL_LEBESGUE_MEASURABLE_CLOSED;
           REAL_OPEN_HALFSPACE_GT; REAL_CLOSED_HALFSPACE_LE]);;

(* What a measure below Lebesgue measure inherits: integrability and the     *)
(* bound of the measure of an interval                                       *)
let BEAL_BOSE_SUPPORT_BELOW_LEBESGUE = prove
 (`!mu f a b.
        beal_meas mu /\ beal_meas_le mu (\r. &1) /\
        beal_meas_integrable_on (\r. &1) (:real) f
        ==> beal_meas_integrable_on mu (:real) f /\
            beal_meas_integrable_on mu {r | a < r /\ r <= b} f /\
            beal_meas_finite mu {r | a < r /\ r <= b} /\
            beal_meas_real mu {r | a < r /\ r <= b} <= max (b - a) (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `beal_meas (\r:real. &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_MEAS_CONST THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `beal_meas_integrable_on mu (:real) f` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_MEAS_LE_INTEGRABLE THEN
    EXISTS_TAC `\r:real. &1` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_SUBSET THEN EXISTS_TAC `(:real)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV; BEAL_BOSE_SUPPORT_MEASURABLE_IOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mu:real->real`; `\r:real. &1`; `{r | a < r /\ r <= b}`]
    BEAL_MEAS_LE_REAL) THEN
  ASM_REWRITE_TAC[BEAL_BOSE_SUPPORT_LEBESGUE_IOC]);;

(* The integral of a function bounded by c over a set of finite measure *)
let BEAL_BOSE_SUPPORT_INTEGRAL_BOUND = prove
 (`!rho s f c.
        beal_meas rho /\ beal_meas_finite rho s /\
        (!x. x IN s ==> abs(f x) <= c)
        ==> abs(beal_meas_integral_on rho s f) <= c * beal_meas_real rho s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= c * beal_meas_real rho s` ASSUME_TAC THENL
   [ASM_CASES_TAC `s:real->bool = {}` THENL
     [ASM_SIMP_TAC[BEAL_MEAS_REAL_NEGLIGIBLE; REAL_NEGLIGIBLE_EMPTY] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[BEAL_MEAS_REAL_POS_LE] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
      DISCH_THEN(X_CHOOSE_TAC `x:real`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `beal_meas_integrable_on rho s f` THENL
   [ALL_TAC;
    SUBGOAL_THEN `beal_meas_integral_on rho s f = &0` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[beal_meas_integral_on];
      ASM_REWRITE_TAC[REAL_ABS_NUM]]] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `beal_meas_integral_on rho s (\r. abs(f r))` THEN
  ASM_SIMP_TAC[BEAL_MEAS_INTEGRAL_ABS_LE] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `beal_meas_integral_on rho s (\r:real. c:real)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_MEAS_INTEGRAL_MONO_AE THEN
    ASM_SIMP_TAC[BEAL_MEAS_INTEGRABLE_ABS; BEAL_MEAS_INTEGRABLE_CONST] THEN
    MATCH_MP_TAC BEAL_MEAS_AE_OF_FORALL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[BEAL_MEAS_INTEGRAL_CONST] THEN REAL_ARITH_TAC]);;

(* The integrals over adjacent intervals add, for a <= m <= b *)
let BEAL_BOSE_SUPPORT_INTEGRAL_ADJACENT = prove
 (`!rho f a m b.
        a <= m /\ m <= b /\
        beal_meas_integrable_on rho {r | a < r /\ r <= m} f /\
        beal_meas_integrable_on rho {r | m < r /\ r <= b} f
        ==> beal_meas_integrable_on rho {r | a < r /\ r <= b} f /\
            beal_meas_integral_on rho {r | a < r /\ r <= b} f =
            beal_meas_integral_on rho {r | a < r /\ r <= m} f +
            beal_meas_integral_on rho {r | m < r /\ r <= b} f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rho:real->real`; `{r | a < r /\ r <= m}`;
                 `{r | m < r /\ r <= b}`; `f:real->real`]
    BEAL_MEAS_INTEGRAL_UNION) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{r | a < r /\ r <= m} INTER {r | m < r /\ r <= b} = {} /\
    {r | a < r /\ r <= m} UNION {r | m < r /\ r <= b} =
    {r | a < r /\ r <= b}`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_UNION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    CONJ_TAC THEN GEN_TAC THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_NEGLIGIBLE_EMPTY]]);;

(* The integral over a set outside which the function vanishes *)
let BEAL_BOSE_SUPPORT_INTEGRAL_SUPPORT = prove
 (`!rho s f.
        (!x. ~(x IN s) ==> f x = &0)
        ==> (beal_meas_integrable_on rho s f <=>
             beal_meas_integrable_on rho (:real) f) /\
            beal_meas_integral_on rho s f =
            beal_meas_integral_on rho (:real) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rho:real->real`; `s:real->bool`; `(:real)`; `f:real->real`]
    BEAL_MEAS_INTEGRAL_RESTRICT) THEN
  REWRITE_TAC[INTER_UNIV] THEN
  SUBGOAL_THEN `(\r. if r IN s then f r else &0) = (f:real->real)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* The interface to Beal/beal_bose_support_stieltjes.ml.                     *)
(* ------------------------------------------------------------------------- *)

(* the difference quotients of a nondecreasing function with increments      *)
(* below those of the identity are in [0,1]                                  *)
let BEAL_BOSE_SUPPORT_LIP_QUOT = prove
 (`!G x y. (!x y. x <= y ==> &0 <= G y - G x /\ G y - G x <= y - x) /\
           ~(y = x)
           ==> &0 <= (G y - G x) / (y - x) /\ (G y - G x) / (y - x) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_TAC(REAL_ARITH `x < y \/ y <= x`) THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `y:real`]) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ; REAL_SUB_LT] THEN
    REAL_ARITH_TAC;
    SUBGOAL_THEN `(G y - G x) / (y - x) = (G x - G y) / (x - y)` SUBST1_TAC THENL
     [UNDISCH_TAC `~(y:real = x)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `y < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`y:real`; `x:real`]) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ; REAL_SUB_LT] THEN
    REAL_ARITH_TAC]);;

(* so are its derivatives                                                    *)
let BEAL_BOSE_SUPPORT_LIP_DERIV = prove
 (`!G x d. (!x y. x <= y ==> &0 <= G y - G x /\ G y - G x <= y - x) /\
           (G has_real_derivative d) (atreal x)
           ==> &0 <= d /\ d <= &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_ATREAL] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPEC `atreal x` REALLIM_LBOUND);
    MATCH_MP_TAC(ISPEC `atreal x` REALLIM_UBOUND)] THEN
  EXISTS_TAC `\y. ((G:real->real) y - G x) / (y - x)` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_ATREAL; EVENTUALLY_ATREAL] THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `y:real` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`G:real->real`; `x:real`; `y:real`] BEAL_BOSE_SUPPORT_LIP_QUOT) THEN
  ASM_REWRITE_TAC[] THEN
  (ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]));;

(* it is differentiable almost everywhere (Lebesgue)                         *)
let BEAL_BOSE_SUPPORT_LIP_NEGLIGIBLE = prove
 (`!G. (!x y. x <= y ==> &0 <= G y - G x /\ G y - G x <= y - x)
       ==> real_negligible {x | ~(G real_differentiable atreal x)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:real->real`; `(:real)`]
    REAL_LEBESGUE_DIFFERENTIATION_THEOREM_INCREASING) THEN
  REWRITE_TAC[IS_REALINTERVAL_UNIV; IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `y:real`]) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* its guarded derivative is measurable (a limit of difference quotients     *)
(* almost everywhere)                                                        *)
let BEAL_BOSE_SUPPORT_LIP_MEASURABLE = prove
 (`!G. (!x y. x <= y ==> &0 <= G y - G x /\ G y - G x <= y - x)
       ==> (\x. if G real_differentiable atreal x then real_derivative G x
                else &0) real_measurable_on (:real)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x y. x <= y ==> (G:real->real) x <= G y` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `y:real`]) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_MEASURABLE_ON_LIMIT THEN
  EXISTS_TAC `\n x. ((G:real->real) (x + inv(&n + &1)) - G x) * (&n + &1)` THEN
  EXISTS_TAC `{x | ~((G:real->real) real_differentiable atreal x)}` THEN
  ASM_SIMP_TAC[BEAL_BOSE_SUPPORT_LIP_NEGLIGIBLE] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN MATCH_MP_TAC REAL_MEASURABLE_ON_RMUL THEN
    MATCH_MP_TAC REAL_MEASURABLE_ON_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_MEASURABLE_ON_INCREASING_UNIV THEN
    ASM_SIMP_TAC[REAL_LE_RADD];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_DIFF; IN_UNIV; IN_ELIM_THM] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
   [GSYM HAS_REAL_DERIVATIVE_DIFFERENTIABLE]) THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_ATREAL; REALLIM_ATREAL;
              REALLIM_SEQUENTIALLY] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e:real` THEN
  ASM_CASES_TAC `&0 < e` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `d:real` REAL_ARCH_INV) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN STRIP_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < inv(&n + &1) /\ inv(&n + &1) < d` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_INV THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `inv(&N)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1; REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x + inv(&n + &1)`) THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < i ==> abs((x + i) - x) = i`] THEN
  REWRITE_TAC[REAL_ARITH `(x + i) - x:real = i`; real_div; REAL_INV_INV]);;

(* and integrates to the increments (the fundamental theorem of calculus for *)
(* absolutely continuous functions)                                          *)
let BEAL_BOSE_SUPPORT_LIP_FTC = prove
 (`!G x y. (!x y. x <= y ==> &0 <= G y - G x /\ G y - G x <= y - x) /\
           x <= y
           ==> ((\x. if G real_differentiable atreal x then real_derivative G x
                     else &0) has_real_integral (G y - G x))
               (real_interval[x,y])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_REAL_INTEGRAL; LIFT_SUB] THEN
  MP_TAC(ISPECL
   [`lift o (G:real->real) o drop`;
    `lift o (\x. if (G:real->real) real_differentiable atreal x
                 then real_derivative G x else &0) o drop`;
    `IMAGE lift {x | ~((G:real->real) real_differentiable atreal x)}`;
    `lift x`; `lift y`]
    FUNDAMENTAL_THEOREM_OF_CALCULUS_ABSOLUTELY_CONTINUOUS) THEN
  REWRITE_TAC[o_THM; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GSYM real_negligible; BEAL_BOSE_SUPPORT_LIP_NEGLIGIBLE] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LIPSCHITZ_IMP_ABSOLUTELY_CONTINUOUS THEN EXISTS_TAC `&1` THEN
    REWRITE_TAC[BOUNDED_INTERVAL; o_THM; REAL_MUL_LID; NORM_REAL; GSYM drop;
                DROP_SUB; LIFT_DROP] THEN
    MAP_EVERY X_GEN_TAC [`u:real^1`; `v:real^1`] THEN DISCH_TAC THEN
    DISJ_CASES_TAC(REAL_ARITH `drop u <= drop v \/ drop v <= drop u`) THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`drop u`; `drop v`]);
      FIRST_X_ASSUM(MP_TAC o SPECL [`drop v`; `drop u`])] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `z:real^1` THEN REWRITE_TAC[IN_DIFF; IN_IMAGE; IN_ELIM_THM] THEN
    STRIP_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
    SUBGOAL_THEN `(G:real->real) real_differentiable atreal (drop z)`
    ASSUME_TAC THENL [ASM_MESON_TAC[LIFT_DROP]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
     [GSYM HAS_REAL_DERIVATIVE_DIFFERENTIABLE]) THEN
    REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; LIFT_DROP]]);;

(* The Stieltjes measure of a nondecreasing function with increments below   *)
(* those of the identity has a density below Lebesgue measure (the interface *)
(* statement; not used by Beal/beal_bose_weak.ml)                            *)
let BEAL_BOSE_SUPPORT_STIELTJES = prove
 (`!G. (!x y. x <= y ==> &0 <= G y - G x /\ G y - G x <= y - x)
       ==> ?nu. beal_meas nu /\ beal_meas_le nu (\r. &1) /\
                !x y. x <= y
                      ==> beal_meas_finite nu {r | x < r /\ r <= y} /\
                          beal_meas_real nu {r | x < r /\ r <= y} =
                          G y - G x`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `nu = \x. if (G:real->real) real_differentiable atreal x
             then real_derivative G x else &0` THEN
  SUBGOAL_THEN `!r. &0 <= (nu:real->real) r /\ nu r <= &1` ASSUME_TAC THENL
   [X_GEN_TAC `r:real` THEN EXPAND_TAC "nu" THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL; REAL_POS] THEN
    MATCH_MP_TAC BEAL_BOSE_SUPPORT_LIP_DERIV THEN
    MAP_EVERY EXISTS_TAC [`G:real->real`; `r:real`] THEN
    ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_DIFFERENTIABLE];
    ALL_TAC] THEN
  EXISTS_TAC `nu:real->real` THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[beal_meas] THEN EXPAND_TAC "nu" THEN
    MATCH_MP_TAC BEAL_BOSE_SUPPORT_LIP_MEASURABLE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[beal_meas_le; EMPTY_GSPEC; REAL_NEGLIGIBLE_EMPTY];
    MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`G:real->real`; `x:real`; `y:real`]
      BEAL_BOSE_SUPPORT_LIP_FTC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `((nu:real->real) has_real_integral (G y - G x)) {r | x < r /\ r <= y}`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term (fun t -> t = `real_interval[x:real,y]`)) (concl th))) THEN
      MATCH_MP_TAC EQ_IMP THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE_SET_EQ THEN
      MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{x:real}` THEN
      REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_UNION; IN_DIFF; IN_ELIM_THM;
                  IN_REAL_INTERVAL; IN_SING] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(nu:real->real) absolutely_real_integrable_on {r | x < r /\ r <= y}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[real_integrable_on];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[beal_meas_finite; beal_meas_real; beal_meas_integral_on;
                    beal_meas_integrable_on; REAL_MUL_LID; ETA_AX] THEN
    MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[]]);;

type_invention_error := false;;
