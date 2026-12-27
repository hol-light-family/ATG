(* ========================================================================= *)
(* Weak convergence from convergence on intervals.                           *)
(* If measures nu i on the line are eventually below Lebesgue measure, rho   *)
(* is below Lebesgue measure and the measures of all intervals (a,b]         *)
(* converge, nu i (a,b] -> rho (a,b], then the integrals of every Lebesgue   *)
(* integrable function converge.                                             *)
(*                                                                           *)
(*   BEAL_LM_BOSE_IMPL_CELL          one cell: an interval where f is close  *)
(*                                   to f a                                  *)
(*   BEAL_LM_BOSE_IMPL_INTERVAL      uniformly continuous functions on an    *)
(*                                   interval                                *)
(*   BEAL_LM_BOSE_IMPL_COMPACT       continuous functions with compact       *)
(*                                   support                                 *)
(*   BEAL_LM_BOSE_IMPL_ERR           a lemma: the error of an approximation  *)
(*                                   in L1                                   *)
(*   BEAL_LM_BOSE_IMPL_WEAK_OF_IOC   the theorem, for all integrable         *)
(*                                   functions                               *)
(* No definition.                                                            *)
(*                                                                           *)
(* Encoding (Beal/beal_lib_meas.ml).                                         *)
(* - A measure on the line is its density: rho:real->real with beal_meas     *)
(*   rho; a family of measures is nu:Z->real->real; Lebesgue measure is the  *)
(*   density \r. &1; mu below Lebesgue measure is beal_meas_le mu (\r. &1);  *)
(*   the measure of (a,b] is beal_meas_real mu {r | a < r /\ r <= b}; the    *)
(*   integral of f against mu is beal_meas_integral_on mu (:real) f and the  *)
(*   interval integral from a to b (a <= b in every statement) is            *)
(*   beal_meas_integral_on mu {r | a < r /\ r <= b} f; f is Lebesgue         *)
(*   integrable when beal_meas_integrable_on (\r. &1) (:real) f. Nothing is  *)
(*   lost: every measure below Lebesgue measure has a density (with values   *)
(*   in [0,1] almost everywhere).                                            *)
(* - The limits are along a net l:(Z)net: eventually P l, (g ---> c) l.      *)
(* - f has compact support when real_bounded {x | ~(f x = &0)} (on the       *)
(*   line the closure of the support is compact iff the support is           *)
(*   bounded).                                                               *)
(* - BEAL_LM_BOSE_IMPL_INTERVAL, _COMPACT and _WEAK_OF_IOC have the same     *)
(*   first three hypotheses, in this order:                                  *)
(*     eventually (\i. beal_meas (nu i) /\ beal_meas_le (nu i) (\r. &1)) l   *)
(*     beal_meas rho /\ beal_meas_le rho (\r. &1)                            *)
(*     !x y. x < y ==> ((\i. beal_meas_real (nu i) {r | x < r /\ r <= y})    *)
(*                      ---> beal_meas_real rho {r | x < r /\ r <= y}) l     *)
(* - That nu i is a measure (beal_meas (nu i)) is asked EVENTUALLY along l,  *)
(*   together with nu i below Lebesgue measure, not for every i: the         *)
(*   conclusions are about eventual behaviour only, and the statements can   *)
(*   be applied where the densities are measures only eventually             *)
(*   (Beal/beal_bose_zoom.ml: for b i > 0).                                  *)
(*                                                                           *)
(* Inputs: Beal/beal_lib_meas.ml; Beal/beal_bose_support_weak.ml (density    *)
(* of continuous functions with compact support in L1, their uniform         *)
(* continuity, integrals over half-open intervals).                          *)
(* The proofs: BEAL_LM_BOSE_IMPL_INTERVAL by halving (induction on n with    *)
(* b - a < 2^n d); _COMPACT from _INTERVAL; _WEAK_OF_IOC from _COMPACT and   *)
(* the density of continuous functions (BEAL_BOSE_SUPPORT_CC_DENSE).         *)
(* Used in Beal/beal_bose_zoom.ml (BEAL_LM_BOSE_IMPL_TENDS_LOG, with nu i    *)
(* the Stieltjes measure of y |-> F' (b i * exp y), F' the derivative of F,  *)
(* and rho the mass of the sector times Lebesgue measure; then               *)
(* BEAL_LM_BOSE_IMPL_TENDS_MU).                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_lib_meas.ml";;
needs "Beal/beal_bose_support_weak.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* One cell: on an interval where f is close to f a.                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_CELL = prove
 (`!rho f a b e.
        beal_meas rho /\ beal_meas_le rho (\r. &1) /\
        beal_meas_integrable_on (\r. &1) (:real) f /\
        a <= b /\ &0 <= e /\
        (!x. a < x /\ x <= b ==> abs(f x - f a) <= e)
        ==> abs(beal_meas_integral_on rho {r | a < r /\ r <= b} f -
                beal_meas_real rho {r | a < r /\ r <= b} * f a) <=
            e * (b - a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`rho:real->real`; `f:real->real`; `a:real`; `b:real`]
    BEAL_BOSE_SUPPORT_BELOW_LEBESGUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `S = {r:real | a < r /\ r <= b}` THEN
  SUBGOAL_THEN
   `beal_meas_integral_on rho S f - beal_meas_real rho S * f a =
    beal_meas_integral_on rho S (\r. f r - f a)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[BEAL_MEAS_INTEGRAL_SUB; BEAL_MEAS_INTEGRABLE_CONST;
      BEAL_MEAS_INTEGRAL_CONST];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `e * beal_meas_real rho S` THEN
  ASM_SMT_TAC[BEAL_BOSE_SUPPORT_INTEGRAL_BOUND; REAL_LE_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* Uniformly continuous functions on an interval.                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_INTERVAL = prove
 (`!(l:(Z)net) nu rho f a b e.
        eventually (\i. beal_meas (nu i) /\ beal_meas_le (nu i) (\r. &1)) l /\
        beal_meas rho /\ beal_meas_le rho (\r. &1) /\
        (!x y. x < y
               ==> ((\i. beal_meas_real (nu i) {r | x < r /\ r <= y}) --->
                    beal_meas_real rho {r | x < r /\ r <= y}) l) /\
        beal_meas_integrable_on (\r. &1) (:real) f /\
        f real_uniformly_continuous_on (:real) /\
        a < b /\ &0 < e
        ==> eventually
              (\i. abs(beal_meas_integral_on (nu i) {r | a < r /\ r <= b} f -
                       beal_meas_integral_on rho {r | a < r /\ r <= b} f) <
                   e * (b - a)) l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hnu")
   (CONJUNCTS_THEN2 (LABEL_TAC "rm") (CONJUNCTS_THEN2 (LABEL_TAC "rl")
     (CONJUNCTS_THEN2 (LABEL_TAC "h") (CONJUNCTS_THEN2 (LABEL_TAC "hf")
       (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)))))) THEN
  REWRITE_TAC[real_uniformly_continuous_on; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &3`) THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < e ==> &0 < e / &3`] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uc"))) THEN
  SUBGOAL_THEN
   `!n u v.
        u < v /\ v - u < &2 pow n * d
        ==> eventually
             (\i:Z. abs(beal_meas_integral_on (nu i) {r | u < r /\ r <= v} f -
                        beal_meas_integral_on rho {r | u < r /\ r <= v} f) <
                    e * (v - u)) l`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    MP_TAC(SPECL [`&2`; `(b - a) / d`] REAL_ARCH_POW) THEN
    ASM_SMT_TAC[REAL_LT_LDIV_EQ]] THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[real_pow; REAL_MUL_LID] THEN STRIP_TAC THENL
   [USE_THEN "h" (MP_TAC o SPECL [`u:real`; `v:real`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(f:real->real) u` o MATCH_MP REALLIM_RMUL) THEN
    REWRITE_TAC[tendsto_real] THEN
    DISCH_THEN(MP_TAC o SPEC `e / &3 * (v - u)`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "hnu" MP_TAC THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:Z` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`(nu:Z->real->real) i`; `f:real->real`; `u:real`; `v:real`;
                  `e / &3`] BEAL_LM_BOSE_IMPL_CELL) THEN
    MP_TAC(SPECL [`rho:real->real`; `f:real->real`; `u:real`; `v:real`;
                  `e / &3`] BEAL_LM_BOSE_IMPL_CELL) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `u <= (u + v) / &2 /\ (u + v) / &2 <= v` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun ih ->
    MP_TAC(SPECL [`u:real`; `(u + v) / &2`] ih) THEN
    MP_TAC(SPECL [`(u + v) / &2`; `v:real`] ih)) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th2 ->
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN MP_TAC th2) THEN
  USE_THEN "hnu" MP_TAC THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:Z` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(nu:Z->real->real) i`; `f:real->real`; `u:real`;
                 `(u + v) / &2`; `v:real`]
    BEAL_BOSE_SUPPORT_INTEGRAL_ADJACENT) THEN
  MP_TAC(ISPECL [`rho:real->real`; `f:real->real`; `u:real`;
                 `(u + v) / &2`; `v:real`]
    BEAL_BOSE_SUPPORT_INTEGRAL_ADJACENT) THEN
  ASM_SIMP_TAC[BEAL_BOSE_SUPPORT_BELOW_LEBESGUE] THEN
  REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[])) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Continuous functions with compact support.                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_COMPACT = prove
 (`!(l:(Z)net) nu rho f e.
        eventually (\i. beal_meas (nu i) /\ beal_meas_le (nu i) (\r. &1)) l /\
        beal_meas rho /\ beal_meas_le rho (\r. &1) /\
        (!x y. x < y
               ==> ((\i. beal_meas_real (nu i) {r | x < r /\ r <= y}) --->
                    beal_meas_real rho {r | x < r /\ r <= y}) l) /\
        beal_meas_integrable_on (\r. &1) (:real) f /\
        f real_continuous_on (:real) /\
        real_bounded {x | ~(f x = &0)} /\
        &0 < e
        ==> eventually
              (\i. abs(beal_meas_integral_on (nu i) (:real) f -
                       beal_meas_integral_on rho (:real) f) < e) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_BOUNDED_POS]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!mu. beal_meas_integral_on mu {r | --(B + &1) < r /\ r <= B + &1} f =
         beal_meas_integral_on mu (:real) f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_BOSE_SUPPORT_INTEGRAL_SUPPORT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:(Z)net`; `nu:Z->real->real`; `rho:real->real`;
                 `f:real->real`; `--(B + &1)`; `B + &1`;
                 `e / (&2 * (B + &1))`] BEAL_LM_BOSE_IMPL_INTERVAL) THEN
  ASM_SIMP_TAC[BEAL_BOSE_SUPPORT_CC_UNIFORMLY_CONTINUOUS] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `e / (&2 * (B + &1)) * ((B + &1) - --(B + &1)) = e`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < B` THEN CONV_TAC REAL_FIELD; REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* All integrable functions.                                                 *)
(* ------------------------------------------------------------------------- *)

(* A lemma for BEAL_LM_BOSE_IMPL_WEAK_OF_IOC: against a measure below        *)
(* Lebesgue measure the integrals of f and g differ by at most the L1        *)
(* distance of f and g                                                       *)
let BEAL_LM_BOSE_IMPL_ERR = prove
 (`!mu f g e.
        beal_meas mu /\ beal_meas_le mu (\r. &1) /\
        beal_meas_integrable_on (\r. &1) (:real) f /\
        beal_meas_integrable_on (\r. &1) (:real) g /\
        beal_meas_integral_on (\r. &1) (:real) (\x. abs(f x - g x)) <= e
        ==> abs(beal_meas_integral_on mu (:real) f -
                beal_meas_integral_on mu (:real) g) <= e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_meas (\r:real. &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_MEAS_CONST THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM BEAL_MEAS_INTEGRAL_SUB; BEAL_MEAS_LE_INTEGRABLE] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `beal_meas_integral_on mu (:real) (\r. abs(f r - g r))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_MEAS_INTEGRAL_ABS_LE THEN
    ASM_SIMP_TAC[BEAL_MEAS_INTEGRABLE_SUB; BEAL_MEAS_LE_INTEGRABLE];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `beal_meas_integral_on (\r. &1) (:real) (\r. abs(f r
    - g r))` THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC BEAL_MEAS_LE_INTEGRAL THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_MEAS_INTEGRABLE_ABS; BEAL_MEAS_INTEGRABLE_SUB];
    ASM_SMT_TAC[BEAL_MEAS_AE_OF_FORALL]]);;

(* Convergence of interval measures, under domination by Lebesgue measure,   *)
(* extends to all L1 test functions                                          *)
let BEAL_LM_BOSE_IMPL_WEAK_OF_IOC = prove
 (`!(l:(Z)net) nu rho f.
        eventually (\i. beal_meas (nu i) /\ beal_meas_le (nu i) (\r. &1)) l /\
        beal_meas rho /\ beal_meas_le rho (\r. &1) /\
        (!x y. x < y
               ==> ((\i. beal_meas_real (nu i) {r | x < r /\ r <= y}) --->
                    beal_meas_real rho {r | x < r /\ r <= y}) l) /\
        beal_meas_integrable_on (\r. &1) (:real) f
        ==> ((\i. beal_meas_integral_on (nu i) (:real) f) --->
             beal_meas_integral_on rho (:real) f) l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tendsto_real] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`f:real->real`; `e / &3`] BEAL_BOSE_SUPPORT_CC_DENSE) THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < e ==> &0 < e / &3`] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:(Z)net`; `nu:Z->real->real`; `rho:real->real`;
                 `g:real->real`; `e / &3`] BEAL_LM_BOSE_IMPL_COMPACT) THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < e ==> &0 < e / &3`] THEN
  UNDISCH_TAC
   `eventually (\i:Z. beal_meas (nu i) /\ beal_meas_le (nu i) (\r. &1)) l` THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:Z` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`(nu:Z->real->real) i`; `f:real->real`; `g:real->real`;
                `e / &3`] BEAL_LM_BOSE_IMPL_ERR) THEN
  MP_TAC(SPECL [`rho:real->real`; `f:real->real`; `g:real->real`;
                `e / &3`] BEAL_LM_BOSE_IMPL_ERR) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

type_invention_error := false;;
