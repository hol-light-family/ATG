(* ========================================================================= *)
(* Integral phases, the terminal cases of the reductions: the unscaled       *)
(* phase (RH_LOCAL_DATA_INTEGRAL_PHASE_UNSCALED), a phase of a p-divisible   *)
(* signal up to p units (RH_LOCAL_DATA_INTEGRAL_PHASE_DIVISIBLE), and the    *)
(* Dwork product phase after the Frobenius substitution                      *)
(* (RH_LOCAL_DATA_INTEGRAL_PHASE_FROB).                                      *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_tag_law.ml, RH/rh_pressure_tag_phase.ml,         *)
(* RH/rh_pressure_tag_dwork.ml, RH/rh_pressure_tag_charge.ml,                *)
(* RH/rh_pressure_tag_exp.ml).                                               *)
(*  - The phase is rh_local_data_phase k Ls D n x (labels Ls); integrality   *)
(*    is rh_local_data_integral r k p D Ls; the image is                     *)
(*    rh_local_data_image D l x; vanishing is rh_signal_vanishes r Ls x;     *)
(*    divisibility of x by p is ring_divides in the signal ring with         *)
(*    ring_of_num; the product of two phases is the product of the weight    *)
(*    ring rh_bose_weight_ring k Ls Xs; -(x ^ p) is ring_neg and ring_pow    *)
(*    of the signal ring.                                                    *)
(*  - The hypotheses are field k, ring_char k = 0, prime p and valid local   *)
(*    data (rh_local_data_valid r k p D); the signal x is in                 *)
(*    rh_signal_ring r Ls Xs.                                                *)
(*  - Proof of the Frobenius case: RH_TAG_PHASE_INTEGRAL_SUBST_COMP          *)
(*    (substitution of y into rh_powser_subst k h E is substitution of the   *)
(*    substituted h, for constant coefficients 0), via rh_mv_subst of        *)
(*    RH/rh_pressure_bose_shift.ml (RH_TAG_PHASE_INTEGRAL_MV_SUBST_ONE       *)
(*    identifies one-variable substitution with it) and truncation.          *)
(*  - Internal lemmas: RH_TAG_PHASE_INTEGRAL_SIGNAL_IN, _EXP_IN,             *)
(*    _DIVIDES_APPLY, _MV_SUBST_ONE, _POWSER_INFINITE, _SUBST_COMP,          *)
(*    _MV_SUBST_VAR, _INNER, _RING_LEMMA, _INNER_SUBST, _IMAGE_NEG_POW.      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_tag_law.ml";;
needs "RH/rh_pressure_tag_phase.ml";;
needs "RH/rh_pressure_tag_dwork.ml";;
needs "RH/rh_pressure_tag_charge.ml";;
needs "RH/rh_pressure_tag_exp.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_TAG_PHASE_INTEGRAL_SIGNAL_IN = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) z l m.
        z IN ring_carrier (rh_signal_ring r Ls Xs) /\ l IN Ls
        ==> z l m IN ring_carrier r`,
  ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM; POLY_RING_CLAUSES; ring_polynomial; ring_powerseries]);;

let RH_LOCAL_DATA_ADMISSIBLE_IMAGE = prove
 (`!(r:A ring) (k:B ring) p D t P H (Ls:idx->bool) (Xs:idx->bool) l x.
        rh_local_data_admissible r k p D t P H /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\ l IN Ls
        ==> rh_integral_series (rh_pricing_v P) (rh_local_data_image D l x)`,
  REWRITE_TAC[rh_integral_series; rh_local_data_image; o_THM] THEN
  ASM_SMT_TAC[RH_LOCAL_DATA_ADMISSIBLE_INTEGRAL; RH_TAG_PHASE_INTEGRAL_SIGNAL_IN]);;

let RH_TAG_PHASE_INTEGRAL_EXP_IN = prove
 (`!(r:A ring) (k:B ring) p D n.
        rh_local_data_valid r k p D
        ==> rh_local_data_exp k D n IN ring_carrier (powser_ring k (:1))`,
  ASM_SMT_TAC[rh_local_data_exp; RH_DWORK_IN_POWSER_1; RH_DWORK_RESCALE_POWERSERIES;
    RH_LOCAL_DATA_EXP_IN; rh_local_data_valid; RING_MUL; RING_POW]);;

let RH_LOCAL_DATA_INTEGRAL_PHASE_UNSCALED = prove
 (`!(r:A ring) (k:B ring) p D Ls Xs x.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\ rh_signal_vanishes r Ls x
        ==> rh_local_data_integral r k p D Ls (rh_local_data_phase k Ls D 0 x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_local_data_integral] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_LOCAL_DATA_PHASE_APPLY] THEN
  MATCH_MP_TAC RH_INTEGRAL_SERIES_SUBST THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_LOCAL_DATA_ADMISSIBLE_ABS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[RH_LOCAL_DATA_IMAGE_POWSER];
    ASM_SIMP_TAC[RH_LOCAL_DATA_ADMISSIBLE_IMAGE];
    ASM_SIMP_TAC[RH_LOCAL_DATA_HAS_SUBST_IMAGE];
    ASM_SIMP_TAC[RH_TAG_PHASE_INTEGRAL_EXP_IN];
    ASM_SMT_TAC[RH_LOCAL_DATA_INTEGRAL_EXP_ZERO; RH_LOCAL_DATA_ADMISSIBLE_LT_ONE]]);;

let RH_TAG_PHASE_INTEGRAL_DIVIDES_APPLY = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) x p.
        ring_divides (rh_signal_ring r Ls Xs) (ring_of_num (rh_signal_ring r Ls Xs) p) x
        ==> ?z. z IN ring_carrier (rh_signal_ring r Ls Xs) /\
                !l m. l IN Ls ==> x l m = ring_mul r (ring_of_num r p) (z l m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `z:L->(X->num)->A` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `z:L->(X->num)->A` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(\l:L. poly_ring (r:A ring) (Xs:X->bool))`; `Ls:L->bool`; `l:L`]
    RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  DISCH_THEN(MP_TAC o SPECL [`ring_of_num (rh_signal_ring (r:A ring) (Ls:L->bool) (Xs:X->bool)) p`;
                             `z:L->(X->num)->A`]) THEN
  ASM_REWRITE_TAC[GSYM rh_signal_ring] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
  REWRITE_TAC[GSYM rh_signal_ring] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_OF_NUM_POLY_RING; POLY_RING_CLAUSES] THEN
  SUBGOAL_THEN `ring_powerseries (r:A ring) ((z:L->(X->num)->A) l)` ASSUME_TAC THENL
   [UNDISCH_TAC `(z:L->(X->num)->A) IN ring_carrier (rh_signal_ring r Ls Xs)` THEN
    ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM; POLY_RING_CLAUSES; ring_polynomial];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POWSER_MUL_CONST; RING_OF_NUM]);;

let RH_LOCAL_DATA_INTEGRAL_PHASE_DIVISIBLE = prove
 (`!(r:A ring) (k:B ring) p D Ls Xs n x.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\ rh_signal_vanishes r Ls x /\
        n <= p /\
        ring_divides (rh_signal_ring r Ls Xs)
          (ring_of_num (rh_signal_ring r Ls Xs) p) x
        ==> rh_local_data_integral r k p D Ls (rh_local_data_phase k Ls D n x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_local_data_integral] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_LOCAL_DATA_ADMISSIBLE_ABS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_local_data_valid]) THEN
  ABBREV_TAC `y = rh_local_data_image (D:(A,B)rh_local_data) (l:idx) (x:idx->(idx->num)->A)` THEN
  SUBGOAL_THEN `(y:(idx->num)->B) IN ring_carrier (powser_ring k (:idx)) /\
                rh_powser_has_subst (k:B ring) y`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RH_LOCAL_DATA_IMAGE_POWSER; RH_LOCAL_DATA_HAS_SUBST_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul k (poly_const k (ring_pow (k:B ring) (rh_local_data_s (D:(A,B)rh_local_data)) n))
      (y:(idx->num)->B) IN ring_carrier (powser_ring k (:idx)) /\
    rh_powser_has_subst k
      (poly_mul k (poly_const k (ring_pow k (rh_local_data_s D) n)) y)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RH_LOCAL_DATA_SCALED_IMAGE; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_local_data_phase (k:B ring) Ls (D:(A,B)rh_local_data) n x l =
    rh_powser_subst k
      (poly_mul k (poly_const k (ring_pow k (rh_local_data_s D) n)) (y:(idx->num)->B))
      (rh_powser_rescale k (rh_local_data_pi D) (rh_powser_exp k))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_LOCAL_DATA_PHASE_APPLY; rh_local_data_exp; RH_SUBST_RESCALE; RING_MUL; RING_POW;
     RH_LOCAL_DATA_EXP_IN; POWSER_RING_IMP_POWERSERIES; POLY_CONST_MUL; POLY_MUL_ASSOC;
     RING_POWERSERIES_CONST];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_INTEGRAL_SERIES_SUBST THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_DWORK_IN_POWSER_1; RH_DWORK_RESCALE_POWERSERIES; RH_LOCAL_DATA_EXP_IN];
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                   `rh_pricing_v (P:pricing)`] RH_LOCAL_DATA_INTEGRAL_EXP_ZERO) THEN
    ASM_SMT_TAC[rh_local_data_exp; ring_pow; RING_MUL_RID; RH_LOCAL_DATA_ADMISSIBLE_LT_ONE]] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `z:idx->(idx->num)->A` STRIP_ASSUME_TAC o
    MATCH_MP RH_TAG_PHASE_INTEGRAL_DIVIDES_APPLY) THEN
  ASSUME_TAC(MATCH_MP POWSER_RING_IMP_POWERSERIES (ASSUME
   `(y:(idx->num)->B) IN ring_carrier (powser_ring k (:idx))`)) THEN
  ASM_SIMP_TAC[POWSER_MUL_CONST; RING_POW; rh_integral_series] THEN X_GEN_TAC `m:idx->num` THEN
  EXPAND_TAC "y" THEN REWRITE_TAC[rh_local_data_image; o_THM] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(z:idx->(idx->num)->A) l m IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_TAG_PHASE_INTEGRAL_SIGNAL_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_OF_NUM; MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME `ring_homomorphism (r:A ring,k:B
    ring) (rh_local_data_phi (D:(A,B)rh_local_data))`);
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME `ring_homomorphism (r:A ring,k:B ring)
    (rh_local_data_phi (D:(A,B)rh_local_data))`); RING_MUL_ASSOC; RING_POW;
    RING_HOMOMORPHISM_IN_CARRIER] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_MUL_BOUND THEN
  ASM_SMT_TAC[RING_MUL; RING_POW; RING_OF_NUM; RING_MUL_SYM; RH_LOCAL_DATA_AV_P_MUL_S_POW;
    RH_LOCAL_DATA_ADMISSIBLE_LT_ONE; RH_LOCAL_DATA_ADMISSIBLE_INTEGRAL;
      RING_HOMOMORPHISM_IN_CARRIER]);;

let RH_TAG_PHASE_INTEGRAL_IMAGE_NEG_POW = prove
 (`!(r:A ring) (k:B ring) p D (Ls:idx->bool) (Xs:idx->bool) l x n.
        rh_local_data_valid r k p D /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\ l IN Ls
        ==> rh_local_data_image D l
              (ring_neg (rh_signal_ring r Ls Xs) (ring_pow (rh_signal_ring r Ls Xs) x n)) =
            poly_neg k (poly_pow k (rh_local_data_image D l x) n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool), poly_ring (k:B ring) Xs)
                      (rh_local_data_image (D:(A,B)rh_local_data) (l:idx))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `rh_local_data_image (D:(A,B)rh_local_data) (l:idx) =
      (\w:idx->(idx->num)->B. w l) o rh_signal_map (Ls:idx->bool) (rh_local_data_phi D)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FUN_EQ_THM; o_THM; RH_LOCAL_DATA_IMAGE_APPLY];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `rh_signal_ring (k:B ring) (Ls:idx->bool) (Xs:idx->bool)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RH_SIGNAL_MAP; rh_local_data_valid];
      ASM_SIMP_TAC[rh_signal_ring; RING_HOMOMORPHISM_PRODUCT_PROJECTION]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_POW; RING_POW; POLY_RING_CLAUSES]);;

let RH_TAG_PHASE_INTEGRAL_RING_LEMMA = prove
 (`!(r:A ring) u c w.
        u IN ring_carrier r /\ c IN ring_carrier r /\ w IN ring_carrier r
        ==> ring_sub r u (ring_mul r c w) = ring_add r u (ring_mul r c (ring_neg r w))`,
  REPEAT GEN_TAC THEN CONV_TAC RING_RULE);;

let RH_TAG_PHASE_INTEGRAL_MV_SUBST_VAR = prove
 (`!(k:B ring) (a:X->(Y->num)->B) x.
        a x IN ring_carrier (powser_ring k (:Y))
        ==> rh_mv_subst k a (poly_var k x) = a x`,
  ASM_SMT_TAC[RH_BOSE_MV_SUBST_POLY; RING_POLYNOMIAL_VAR; POLY_EXTEND_VAR;
    RING_HOMOMORPHISM_POWSER_CONST]);;

let RH_TAG_PHASE_INTEGRAL_MV_SUBST_ONE = prove
 (`!(k:B ring) (y:(idx->num)->B) (G:(1->num)->B).
        y IN ring_carrier (powser_ring k (:idx))
        ==> rh_mv_subst k (\v:1. y) G = rh_powser_subst k y G`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_mv_subst; rh_powser_subst; FUN_EQ_THM] THEN
  X_GEN_TAC `m:idx->num` THEN
  SUBGOAL_THEN `{n:1->num | FINITE (monomial_vars n)} = IMAGE (\N:num v:1. N) (:num)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
    ASM_SMT_TAC[one; FINITE_SUBSET; FINITE_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_IMAGE; FUN_EQ_THM] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM; COEFF] THEN AP_TERM_TAC THEN
  REWRITE_TAC[poly_pow] THEN AP_THM_TAC THEN
  ASM_CASES_TAC `N = 0` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[monomial_vars; EMPTY_GSPEC; RING_PRODUCT_CLAUSES; ring_pow];
    SUBGOAL_THEN `monomial_vars (\v:1. N) = {one}` SUBST1_TAC THENL
     [REWRITE_TAC[monomial_vars; EXTENSION; IN_ELIM_THM; IN_SING] THEN
      ASM_MESON_TAC[one];
      ASM_SIMP_TAC[RING_PRODUCT_SING; RING_POW]]]);;

let RH_TAG_PHASE_INTEGRAL_INNER_SUBST = prove
 (`!(k:B ring) (y:(idx->num)->B) a b n.
        y IN ring_carrier (powser_ring k (:idx)) /\ y monomial_1 = ring_0 k /\
        a IN ring_carrier k /\ b IN ring_carrier k
        ==> rh_powser_subst k y
              (poly_sub k (poly_mul k (poly_const k a) (poly_var k one))
                          (poly_mul k (poly_const k b) (poly_pow k (poly_var k one) n))) =
            poly_add k (poly_mul k (poly_const k a) y)
                       (poly_mul k (poly_const k b) (poly_neg k (poly_pow k y n)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RH_TAG_PHASE_INTEGRAL_MV_SUBST_ONE] THEN
  MP_TAC(ISPECL [`k:B ring`; `\v:1. (y:(idx->num)->B)`; `(:1)`]
    RH_BOSE_MV_SUBST_HOM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_1; RING_POW_1; RING_0];
    DISCH_THEN(LABEL_TAC "hom")] THEN
  SUBGOAL_THEN
   `poly_sub k (poly_mul k (poly_const k a) (poly_var k one))
               (poly_mul k (poly_const k b) (poly_pow k (poly_var k one) n)) =
    ring_sub (powser_ring (k:B ring) (:1))
      (ring_mul (powser_ring k (:1)) (poly_const k a) (poly_var k one))
      (ring_mul (powser_ring k (:1)) (poly_const k b)
                (ring_pow (powser_ring k (:1)) (poly_var k one) n))`
  SUBST1_TAC THENL [REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
  USE_THEN "hom" (fun th -> ASM_SIMP_TAC
   [MATCH_MP RING_HOMOMORPHISM_SUB th; MATCH_MP RING_HOMOMORPHISM_MUL th;
    MATCH_MP RING_HOMOMORPHISM_POW th; RING_MUL; RING_POW; RH_BOSE_MV_SUBST_CONST;
    RH_TAG_PHASE_INTEGRAL_MV_SUBST_VAR; POWSER_CONST; POWSER_VAR; IN_UNIV]) THEN
  ASM_SMT_TAC[POWSER_RING_CLAUSES; RH_TAG_PHASE_INTEGRAL_RING_LEMMA; RING_MUL; RING_POW;
    POWSER_CONST]);;

let RH_TAG_PHASE_INTEGRAL_INNER = prove
 (`!(k:B ring) a b n.
        a IN ring_carrier k /\ b IN ring_carrier k /\ ~(n = 0)
        ==> poly_sub k (poly_mul k (poly_const k a) (poly_var k one))
                       (poly_mul k (poly_const k b) (poly_pow k (poly_var k one) n))
            IN ring_carrier (powser_ring k (:1)) /\
            poly_sub k (poly_mul k (poly_const k a) (poly_var k one))
                       (poly_mul k (poly_const k b) (poly_pow k (poly_var k one) n))
              monomial_1 = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (k:B ring) (:1)`;
                   `ring_mul (powser_ring (k:B ring) (:1)) (poly_const k a) (poly_var k one)`;
                   `ring_mul (powser_ring (k:B ring) (:1)) (poly_const k b)
                      (ring_pow (powser_ring k (:1)) (poly_var k one) n)`] RING_SUB) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; POWSER_CONST; POWSER_VAR; IN_UNIV; POWSER_RING_CLAUSES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POWSER_MUL_CONST; poly_sub; RING_POWERSERIES_VAR; RING_POWERSERIES_POW] THEN
  SUBGOAL_THEN `poly_var (k:B ring) one (monomial_1:1->num) = ring_0 k` ASSUME_TAC THENL
   [ASM_SMT_TAC[poly_var; monomial_1; monomial_var];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_pow (k:B ring) (poly_var k one) n (monomial_1:1->num) = ring_0 k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_POWSER_ORDER_POW; MONOMIAL_VARS_1; FINITE_EMPTY; MONOMIAL_DEG_1;
      RING_POWERSERIES_VAR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_REFL; RING_0]);;

let RH_TAG_PHASE_INTEGRAL_POWSER_INFINITE = prove
 (`!(k:B ring) (s:V->bool) p m.
        p IN ring_carrier (powser_ring k s) /\ ~FINITE (monomial_vars m)
        ==> p m = ring_0 k`,
  ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries; INFINITE]);;

let RH_TAG_PHASE_INTEGRAL_SUBST_COMP = prove
 (`!(k:B ring) (y:(idx->num)->B) (h:(1->num)->B) (E:(1->num)->B).
        y IN ring_carrier (powser_ring k (:idx)) /\ y monomial_1 = ring_0 k /\
        h IN ring_carrier (powser_ring k (:1)) /\ h monomial_1 = ring_0 k /\
        (!a. coeff a E IN ring_carrier k)
        ==> rh_powser_subst k y (rh_powser_subst k h E) =
            rh_powser_subst k (rh_powser_subst k y h) E`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_powerseries (k:B ring) (y:(idx->num)->B) /\
                ring_powerseries k (h:(1->num)->B)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(y:(idx->num)->B) IN ring_carrier (powser_ring k (:idx))` THEN
    UNDISCH_TAC `(h:(1->num)->B) IN ring_carrier (powser_ring k (:1))` THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_powser_subst (k:B ring) (h:(1->num)->B) E IN
                ring_carrier (powser_ring k (:1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV; RH_POWSER_SUBST_POWERSERIES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `\v:1. (y:(idx->num)->B)`; `(:1)`]
    RH_BOSE_MV_SUBST_HOM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_1; RING_POW_1; RING_0];
    DISCH_THEN(LABEL_TAC "hom")] THEN
  MP_TAC(ISPECL [`k:B ring`; `y:(idx->num)->B`;
                 `rh_powser_subst (k:B ring) (h:(1->num)->B) E`]
    RH_TAG_PHASE_INTEGRAL_MV_SUBST_ONE) THEN
  MP_TAC(ISPECL [`k:B ring`; `y:(idx->num)->B`; `h:(1->num)->B`]
    RH_TAG_PHASE_INTEGRAL_MV_SUBST_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `rh_mv_subst (k:B ring) (\v:1. (y:(idx->num)->B)) h IN
      ring_carrier (powser_ring k (:idx)) /\
    rh_mv_subst k (\v:1. y) h monomial_1 = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RH_TAG_PHASE_INTEGRAL_MV_SUBST_ONE] THEN
    MP_TAC(ISPECL [`k:B ring`; `y:(idx->num)->B`; `h:(1->num)->B`; `1`; `0`;
                   `monomial_1:idx->num`] RH_POWSER_SUBST_TRUNC) THEN
    ASM_SIMP_TAC[RING_POW_1; RING_0; MONOMIAL_VARS_1; FINITE_EMPTY; MONOMIAL_DEG_1;
                 LE_REFL] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[COEFF; ring_powerseries];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ARITH_RULE `a < 1 + 0 <=> a = 0`; SING_GSPEC; RING_SUM_SING] THEN
    ASM_SMT_TAC[COEFF; monomial_1; RING_MUL_LZERO; RH_POWSER_POW_COEFF_IN];
    ALL_TAC] THEN
  ABBREV_TAC `g = rh_mv_subst (k:B ring) (\v:1. (y:(idx->num)->B)) h` THEN
  ASSUME_TAC(MATCH_MP POWSER_RING_IMP_POWERSERIES (ASSUME
   `(g:(idx->num)->B) IN ring_carrier (powser_ring k (:idx))`)) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:idx->num` THEN
  ASM_CASES_TAC `FINITE (monomial_vars (m:idx->num))` THENL
   [ALL_TAC;
    TRANS_TAC EQ_TRANS `ring_0 (k:B ring)` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RH_TAG_PHASE_INTEGRAL_POWSER_INFINITE; RING_HOMOMORPHISM_IN_CARRIER];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RH_TAG_PHASE_INTEGRAL_POWSER_INFINITE THEN
      EXISTS_TAC `(:idx)` THEN
      ASM_REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
      MATCH_MP_TAC RH_POWSER_SUBST_POWERSERIES THEN ASM_REWRITE_TAC[]]] THEN
  ABBREV_TAC `d = monomial_deg (m:idx->num)` THEN
  ABBREV_TAC
   `TR = ring_sum (powser_ring (k:B ring) (:1)) {a | a < 1 + (1 + d)}
           (\a. ring_mul (powser_ring k (:1)) (poly_const k (coeff a (E:(1->num)->B)))
                  (ring_pow (powser_ring k (:1)) (h:(1->num)->B) a))` THEN
  SUBGOAL_THEN `(TR:(1->num)->B) IN ring_carrier (powser_ring k (:1))` ASSUME_TAC THENL
   [EXPAND_TAC "TR" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `\v:1. (y:(idx->num)->B)`; `(:1)`; `\v:1. 1`; `d:num`;
                 `1 + d`; `rh_powser_subst (k:B ring) (h:(1->num)->B) E`;
                 `TR:(1->num)->B`; `m:idx->num`] RH_BOSE_MV_SUBST_TRUNC_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_1; LE_REFL; RING_POW_1; RING_0] THEN
    CONJ_TAC THENL [REWRITE_TAC[UNIV_1; NSUM_SING; LE_REFL]; ALL_TAC] THEN
    X_GEN_TAC `n:1->num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `h:(1->num)->B`; `E:(1->num)->B`; `1`; `1 + d`;
                   `n:1->num`] RH_POWSER_SUBST_TRUNC) THEN
    ASM_SIMP_TAC[RING_POW_1; RING_0] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "TR" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RH_POWSER_RING_SUM_COEFF o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT] THEN ASM_SMT_TAC[RING_MUL; POWSER_CONST; RING_POW];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[POWSER_RING_CLAUSES; POWSER_MUL_CONST; RING_POWERSERIES_POW];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `rh_mv_subst (k:B ring) (\v:1. (y:(idx->num)->B)) TR =
    ring_sum (powser_ring k (:idx)) {a | a < 1 + (1 + d)}
      (\a. ring_mul (powser_ring k (:idx)) (poly_const k (coeff a (E:(1->num)->B)))
             (ring_pow (powser_ring k (:idx)) (g:(idx->num)->B) a))`
  SUBST1_TAC THENL
   [EXPAND_TAC "TR" THEN
    USE_THEN "hom" (fun th -> MP_TAC(ISPECL
     [`\a:num. ring_mul (powser_ring (k:B ring) (:1))
                 (poly_const k (coeff a (E:(1->num)->B)))
                 (ring_pow (powser_ring k (:1)) (h:(1->num)->B) a)`;
      `{a:num | a < 1 + (1 + d)}`]
     (MATCH_MP RING_HOMOMORPHISM_SUM th))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT] THEN ASM_SMT_TAC[RING_MUL; POWSER_CONST; RING_POW];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    USE_THEN "hom" (fun th -> ASM_SIMP_TAC
     [MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP RING_HOMOMORPHISM_POW th;
      POWSER_CONST; RING_POW; RH_BOSE_MV_SUBST_CONST]);
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_POWSER_RING_SUM_COEFF o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT] THEN ASM_SMT_TAC[RING_MUL; POWSER_CONST; RING_POW];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `g:(idx->num)->B`; `E:(1->num)->B`; `1`; `1 + d`;
                 `m:idx->num`] RH_POWSER_SUBST_TRUNC) THEN
  ASM_SIMP_TAC[RING_POW_1; RING_0; ARITH_RULE `d <= 1 + d`; POWSER_RING_CLAUSES;
    POWSER_MUL_CONST; RING_POWERSERIES_POW]);;

let RH_LOCAL_DATA_INTEGRAL_PHASE_FROB = prove
 (`!(r:A ring) (k:B ring) p D Ls Xs x.
        field k /\ ring_char k = 0 /\ prime p /\ rh_local_data_valid r k p D /\
        x IN ring_carrier (rh_signal_ring r Ls Xs) /\ rh_signal_vanishes r Ls x
        ==> rh_local_data_integral r k p D Ls
              (ring_mul (rh_bose_weight_ring k Ls Xs)
                 (rh_local_data_phase k Ls D 1 x)
                 (rh_local_data_phase k Ls D p
                    (ring_neg (rh_signal_ring r Ls Xs)
                       (ring_pow (rh_signal_ring r Ls Xs) x p))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_local_data_integral] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_LOCAL_DATA_ADMISSIBLE_ABS) THEN
  SUBGOAL_THEN `rh_pricing_v (P:pricing) (ring_of_num (k:B ring) p) < &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_LOCAL_DATA_ADMISSIBLE_LT_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_local_data_pi (D:(A,B)rh_local_data) IN ring_carrier k /\
    rh_local_data_s D IN ring_carrier k /\
    ring_homomorphism (r:A ring,k:B ring) (rh_local_data_phi D)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_local_data_valid]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg (rh_signal_ring r Ls Xs) (ring_pow (rh_signal_ring r Ls Xs) x p) IN
      ring_carrier (rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool)) /\
    rh_signal_vanishes r Ls
      (ring_neg (rh_signal_ring r Ls Xs) (ring_pow (rh_signal_ring r Ls Xs) x p))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_NEG; RING_POW; RH_SIGNAL_VANISHES_NEG; RH_SIGNAL_VANISHES_POW; PRIME_IMP_NZ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RH_BOSE_WEIGHT_RING; RESTRICTION] THEN
  MP_TAC(SPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                `Ls:idx->bool`; `Xs:idx->bool`; `1`; `x:idx->(idx->num)->A`;
                `l:idx`] RH_LOCAL_DATA_PHASE_EQ_EXP) THEN
  MP_TAC(SPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                `Ls:idx->bool`; `Xs:idx->bool`; `p:num`;
                `ring_neg (rh_signal_ring r Ls Xs) (ring_pow (rh_signal_ring r Ls Xs) x p)
                   :idx->(idx->num)->A`;
                `l:idx`] RH_LOCAL_DATA_PHASE_EQ_EXP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                 `Ls:idx->bool`; `Xs:idx->bool`; `l:idx`; `x:idx->(idx->num)->A`;
                 `ring_mul (k:B ring) (rh_local_data_pi D)
                    (ring_pow k (rh_local_data_s (D:(A,B)rh_local_data)) 1)`]
    RH_LOCAL_DATA_SCALED_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `p:num`; `D:(A,B)rh_local_data`;
                 `Ls:idx->bool`; `Xs:idx->bool`; `l:idx`;
                 `ring_neg (rh_signal_ring r Ls Xs) (ring_pow (rh_signal_ring r Ls Xs) x p)
                   :idx->(idx->num)->A`;
                 `ring_mul (k:B ring) (rh_local_data_pi D)
                    (ring_pow k (rh_local_data_s (D:(A,B)rh_local_data)) p)`]
    RH_LOCAL_DATA_SCALED_IMAGE) THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RH_SUBST_EXP_ADD; RH_PRESSURE_TAG_EXP_Q_ALGEBRA;
    RH_TAG_PHASE_INTEGRAL_IMAGE_NEG_POW; RING_POW_1] THEN
  SUBGOAL_THEN
   `rh_local_data_image (D:(A,B)rh_local_data) l (x:idx->(idx->num)->A) monomial_1 =
    ring_0 k`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_local_data_image; o_THM] THEN
    ASM_SMT_TAC[rh_signal_vanishes; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. coeff a (rh_powser_exp (k:B ring)) IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[COEFF] THEN MP_TAC(SPEC_ALL RH_LOCAL_DATA_EXP_IN) THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`;
                 `ring_mul (k:B ring) (rh_local_data_pi D) (rh_local_data_s (D:(A,B)rh_local_data))`;
                 `ring_mul (k:B ring) (rh_local_data_pi D)
                    (ring_pow k (rh_local_data_s (D:(A,B)rh_local_data)) p)`;
                 `p:num`] RH_TAG_PHASE_INTEGRAL_INNER) THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; PRIME_IMP_NZ] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RH_TAG_PHASE_INTEGRAL_INNER_SUBST; RING_MUL; RING_POW;
    GSYM RH_TAG_PHASE_INTEGRAL_SUBST_COMP; RH_LOCAL_DATA_IMAGE_POWSER] THEN
  MATCH_MP_TAC RH_INTEGRAL_SERIES_SUBST THEN ASM_SIMP_TAC[RH_LOCAL_DATA_IMAGE_POWSER] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_LOCAL_DATA_ADMISSIBLE_IMAGE];
    ASM_SIMP_TAC[RH_LOCAL_DATA_HAS_SUBST_IMAGE];
    REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
    MATCH_MP_TAC RH_POWSER_SUBST_POWERSERIES THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `poly_sub k
        (poly_mul k (poly_const k (ring_mul (k:B ring) (rh_local_data_pi D)
                                    (rh_local_data_s (D:(A,B)rh_local_data))))
                    (poly_var k one))
        (poly_mul k (poly_const k (ring_mul k (rh_local_data_pi D)
                                    (ring_pow k (rh_local_data_s D) p)))
                    (poly_pow k (poly_var k one) p)) IN
      ring_carrier (powser_ring k (:1))` THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
    ASM_SIMP_TAC[RH_LOCAL_DATA_DWORK_INTEGRAL]]);;
