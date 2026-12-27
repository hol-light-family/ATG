(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the real lifting of a solution.     *)
(*                                                                           *)
(* Main result: BEAL_KLEIN_GEO_LIFT. For a solution u^4 + v^3 = z^7 below    *)
(* the height bound there is a real vector x with invariants (q,h,t,j) =     *)
(* (0, z, v, u^2) and |x|^2 <= 78^2. The steps of the construction are       *)
(* BEAL_KLEIN_GEO_SEVENTH, _ARC_POS, _CHOOSEB, _ARC_LIFT, _SCALED_LIFT.      *)
(*                                                                           *)
(* Proof: choose b by the intermediate value theorem applied to J minus a    *)
(* target, on an arc on either side of b = -1 according to the sign of Z     *)
(* (J(-1) > 0, J(-0.997) <= 0, J(-1.06) <= 0, and H b 0 > 0 on               *)
(* [-1.06,-0.997]); then z with z^7 = -(b+1)/b^3, so that e = 1 + b +        *)
(* b^3 z^7 = 0 and the chart identities BEAL_KLEIN_GEO_K_CHART, _H_CHART,    *)
(* _T_CHART, _J_SQ give the invariants of (1, b z^3, z) up to a common       *)
(* scaling; rescale by a sixth root (BEAL_KLEIN_PHYS_HOM) and fix the sign   *)
(* of j by the syzygy (BEAL_KLEIN_PHYS_SYZYGY). The bound on the length      *)
(* comes from BEAL_KLEIN_PHYS_LOWER and the height bound:                    *)
(* 10^7 2^240 <= 78^42 and 10^6 2^240 <= 78^42.                              *)
(*                                                                           *)
(* The statements.                                                           *)
(* - A solution is u v z with beal_klein_solution u v z.                     *)
(* - H and J are beal_klein_geo_bigh and beal_klein_geo_bigj of              *)
(*   Beal/beal_klein_geometry_chart.ml.                                      *)
(* - Decimals are fractions: -1.06 = --(&106 / &100), -0.997 = --(&997 /     *)
(*   &1000). The quotient r(b) = b (b+1) (H b 0)^7 / Z^7 is parenthesized    *)
(*   as the product divided by Z^7.                                          *)
(*                                                                           *)
(* The proofs.                                                               *)
(* - BEAL_KLEIN_GEO_SEVENTH, and the sixth root in                           *)
(*   BEAL_KLEIN_GEO_SCALED_LIFT: root 7 and root 6 of the library (root n    *)
(*   is the odd extension, so BEAL_KLEIN_GEO_SEVENTH needs no case split on  *)
(*   the sign).                                                              *)
(* - BEAL_KLEIN_GEO_CHOOSEB: the square root of HOL Light is the odd         *)
(*   extension (sqrt(--x) = --sqrt x), not zero on the negative numbers. It  *)
(*   is continuous everywhere. The argument 12^3 r(b) U^4 is shown to be     *)
(*   nonnegative on the two arcs first (BEAL_KLEIN_GEOMETRY_LIFT_RPOS,       *)
(*   _SQRT_POS): this is used at the end point of the arc (the square root   *)
(*   is not negative there) and at the zero. The intermediate value theorem  *)
(*   is REAL_IVT_DECREASING on [-1,-0.997] for Z < 0 and                     *)
(*   REAL_IVT_INCREASING on [-1.06,-1] for Z > 0                             *)
(*   (BEAL_KLEIN_GEOMETRY_LIFT_ROOT). The values of J are computed by        *)
(*   REAL_RAT_REDUCE_CONV (BEAL_KLEIN_GEOMETRY_LIFT_J_VALUES).               *)
(* - BEAL_KLEIN_GEO_ARC_LIFT, _SCALED_LIFT: the two cancellations at the     *)
(*   end are proved in abstract variables (BEAL_KLEIN_GEOMETRY_LIFT_ALG,     *)
(*   _ALG2).                                                                 *)
(* - BEAL_KLEIN_GEO_LIFT: the three cases of BEAL_KLEIN_PHYS_LOWER are one   *)
(*   lemma on real numbers (BEAL_KLEIN_GEOMETRY_LIFT_BOUND); the two         *)
(*   numerical facts by REAL_RAT_REDUCE_CONV.                                *)
(* The auxiliary lemmas are named BEAL_KLEIN_GEOMETRY_LIFT_...               *)
(*                                                                           *)
(* Inputs: Beal/beal_klein_geometry_chart.ml, Beal/beal_klein_physical.ml    *)
(* (the physical laws BEAL_KLEIN_PHYS_HOM, _SYZYGY, _LOWER).                 *)
(* Priority: real (int quantities are annotated).                            *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 20 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_theory.ml";;
needs "Beal/beal_klein_geometry_chart.ml";;
needs "Beal/beal_klein_physical.ml";;

prioritize_num();;
prioritize_real();;

let BEAL_KLEIN_GEO_SEVENTH = prove
 (`!x:real. ?z. z pow 7 = x`,
  GEN_TAC THEN EXISTS_TAC `root 7 x` THEN ASM_SMT_TAC[REAL_POW_ROOT]);;

let BEAL_KLEIN_GEO_ARC_POS = prove
 (`!b. --(&106 / &100) <= b /\ b <= --(&997 / &1000)
       ==> &0 < beal_klein_geo_bigh b (&0)`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_klein_geo_bigh] THEN
  MP_TAC(SPECL [`3`; `--(&106 / &100)`; `b:real`] REAL_POW_LE2_ODD) THEN
  MP_TAC(SPECL [`--b - &997 / &1000`; `--b + &997 / &1000`] REAL_LE_MUL) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas for BEAL_KLEIN_GEO_CHOOSEB: the values of J at the three *)
(* points, the sign of the quotient on the two arcs, and the continuity of   *)
(* the function J b - sqrt(12^3 r(b) U^4) to which the intermediate value    *)
(* theorem is applied.                                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_GEOMETRY_LIFT_J_VALUES = prove
 (`beal_klein_geo_bigj (-- &1) = &1 /\
   beal_klein_geo_bigj (--(&997 / &1000)) <= &0 /\
   beal_klein_geo_bigj (--(&106 / &100)) <= &0`,
  REWRITE_TAC[beal_klein_geo_bigj] THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let BEAL_KLEIN_GEOMETRY_LIFT_DIV_POS = prove
 (`!x y. x < &0 /\ y < &0 \/ &0 < x /\ &0 < y ==> &0 < x / y`,
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `x / y = --x / --y` SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_INV_NEG] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]]);;

let BEAL_KLEIN_GEOMETRY_LIFT_POW4_POS = prove
 (`!x. &0 <= x pow 4`,
  ASM_SMT_TAC[REAL_POW_POW; REAL_LE_POW_2]);;

let BEAL_KLEIN_GEOMETRY_LIFT_RPOS = prove
 (`!Z b. Z < &0 /\ -- &1 < b /\ b <= --(&997 / &1000) \/
         &0 < Z /\ --(&106 / &100) <= b /\ b < -- &1
         ==> &0 < (b * (b + &1) * beal_klein_geo_bigh b (&0) pow 7) /
                  Z pow 7`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_KLEIN_GEOMETRY_LIFT_DIV_POS THEN
  MP_TAC(SPECL [`7`; `Z:real`; `&0`] REAL_POW_LT2_ODD_EQ) THEN
  MP_TAC(SPECL [`7`; `&0`; `Z:real`] REAL_POW_LT2_ODD_EQ) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [DISJ1_TAC THEN ASM_SIMP_TAC[REAL_ARITH `b * c * h < &0 <=> &0 < (--b * c) *
      h`] THEN
    ASM_SMT_TAC[REAL_LT_MUL; REAL_POW_LT; BEAL_KLEIN_GEO_ARC_POS];
    DISJ2_TAC THEN ASM_SIMP_TAC[REAL_ARITH `b * c * h = (--b * --c) * h`] THEN
    ASM_SMT_TAC[REAL_LT_MUL; REAL_POW_LT; BEAL_KLEIN_GEO_ARC_POS]]);;

let BEAL_KLEIN_GEOMETRY_LIFT_CONT_SQRT = prove
 (`!(f:real->real) s.
        f real_continuous_on s ==> (\t. sqrt(f t)) real_continuous_on s`,
  ASM_SMT_TAC[REAL_CONTINUOUS_ON_COMPOSE; REAL_CONTINUOUS_ON_SQRT; o_DEF]);;

let BEAL_KLEIN_GEOMETRY_LIFT_CONT_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC REAL_CONTINUOUS_ON_CONST;
    MATCH_ACCEPT_TAC REAL_CONTINUOUS_ON_ID;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_POW;
    MATCH_MP_TAC BEAL_KLEIN_GEOMETRY_LIFT_CONT_SQRT]);;

let BEAL_KLEIN_GEOMETRY_LIFT_CONT = prove
 (`!Z U s.
      (\b. beal_klein_geo_bigj b -
           sqrt(&12 pow 3 *
                ((b * (b + &1) * beal_klein_geo_bigh b (&0) pow 7) /
                 Z pow 7) *
                U pow 4)) real_continuous_on s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_klein_geo_bigj; beal_klein_geo_bigh; real_div] THEN
  BEAL_KLEIN_GEOMETRY_LIFT_CONT_TAC);;

let BEAL_KLEIN_GEOMETRY_LIFT_AT_MINUS1 = prove
 (`!Z U. beal_klein_geo_bigj (-- &1) -
         sqrt(&12 pow 3 *
              ((-- &1 * (-- &1 + &1) *
                beal_klein_geo_bigh (-- &1) (&0) pow 7) / Z pow 7) *
              U pow 4) = &1`,
  ASM_SMT_TAC[BEAL_KLEIN_GEOMETRY_LIFT_J_VALUES; SQRT_0]);;

let BEAL_KLEIN_GEOMETRY_LIFT_SQRT_POS = prove
 (`!Z U b. Z < &0 /\ -- &1 < b /\ b <= --(&997 / &1000) \/
           &0 < Z /\ --(&106 / &100) <= b /\ b < -- &1
           ==> &0 <= &12 pow 3 *
                     ((b * (b + &1) * beal_klein_geo_bigh b (&0) pow 7) /
                      Z pow 7) *
                     U pow 4`,
  ASM_SMT_TAC[REAL_LE_MUL; BEAL_KLEIN_GEOMETRY_LIFT_POW4_POS;
    BEAL_KLEIN_GEOMETRY_LIFT_RPOS]);;

let BEAL_KLEIN_GEOMETRY_LIFT_ROOT = prove
 (`!Z U. ~(Z = &0)
     ==> ?b. (Z < &0 /\ -- &1 < b /\ b <= --(&997 / &1000) \/
              &0 < Z /\ --(&106 / &100) <= b /\ b < -- &1) /\
             beal_klein_geo_bigj b =
             sqrt(&12 pow 3 *
                  ((b * (b + &1) * beal_klein_geo_bigh b (&0) pow 7) /
                   Z pow 7) *
                  U pow 4)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP
   (REAL_ARITH `~(Z = &0) ==> Z < &0 \/ &0 < Z`))
  THENL
   [MP_TAC(ISPECL
     [`\b. beal_klein_geo_bigj b -
           sqrt(&12 pow 3 *
                ((b * (b + &1) * beal_klein_geo_bigh b (&0) pow 7) /
                 Z pow 7) *
                U pow 4)`;
      `-- &1`; `--(&997 / &1000)`; `&0`] REAL_IVT_DECREASING);
    MP_TAC(ISPECL
     [`\b. beal_klein_geo_bigj b -
           sqrt(&12 pow 3 *
                ((b * (b + &1) * beal_klein_geo_bigh b (&0) pow 7) /
                 Z pow 7) *
                U pow 4)`;
      `--(&106 / &100)`; `-- &1`; `&0`] REAL_IVT_INCREASING)] THEN
  REWRITE_TAC[BEAL_KLEIN_GEOMETRY_LIFT_CONT; IN_REAL_INTERVAL;
    BEAL_KLEIN_GEOMETRY_LIFT_AT_MINUS1] THEN
  (ANTS_TAC THENL
    [REWRITE_TAC[REAL_POS] THEN
     CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
     MATCH_MP_TAC(REAL_ARITH `j <= &0 /\ &0 <= s ==> j - s <= &0`) THEN
     REWRITE_TAC[BEAL_KLEIN_GEOMETRY_LIFT_J_VALUES] THEN
     MATCH_MP_TAC SQRT_POS_LE THEN
     MATCH_MP_TAC BEAL_KLEIN_GEOMETRY_LIFT_SQRT_POS THEN
     ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
     ALL_TAC]) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC]) THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[REAL_LT_LE] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM);
    DISJ2_TAC THEN ASM_REWRITE_TAC[REAL_LT_LE] THEN
    DISCH_THEN SUBST_ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_KLEIN_GEOMETRY_LIFT_AT_MINUS1]);;

(* Choose an arc on either side of b = -1 according to the sign of Z.        *)

let BEAL_KLEIN_GEO_CHOOSEB = prove
 (`!Z U. ~(Z = &0)
         ==> ?b. b < &0 /\
                 &0 < (b * (b + &1) * beal_klein_geo_bigh b (&0) pow 7) / Z
                   pow 7 /\
                 beal_klein_geo_bigj b pow 2 =
                 &12 pow 3 *
                 ((b * (b + &1) * beal_klein_geo_bigh b (&0) pow 7) / Z pow 7)
                   *
                 U pow 4`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `U:real` o
    MATCH_MP BEAL_KLEIN_GEOMETRY_LIFT_ROOT) THEN
  ASM_SMT_TAC[BEAL_KLEIN_GEOMETRY_LIFT_RPOS; SQRT_POW_2;
    BEAL_KLEIN_GEOMETRY_LIFT_SQRT_POS]);;

(* The cancellation at the end of BEAL_KLEIN_GEO_ARC_LIFT, in abstract       *)
(* variables.                                                                *)

let BEAL_KLEIN_GEOMETRY_LIFT_ALG = prove
 (`!B18 T3 S3 J2 P R U4 W7 Z7.
     ~(B18 = &0) /\ &12 pow 3 * B18 * T3 = S3 /\ J2 = &12 pow 3 * P - S3 /\
     J2 = &12 pow 3 * R * U4 /\ B18 * W7 = R /\ R * Z7 = P
     ==> T3 = W7 * (Z7 - U4)`,
  CONV_TAC REAL_FIELD);;

let BEAL_KLEIN_GEO_ARC_LIFT = prove
 (`!Z U. ~(Z = &0)
         ==> ?v. beal_klein_phys_q v = &0 /\
                 &0 < beal_klein_phys_h v / Z /\
                 beal_klein_phys_t v pow 3 = (beal_klein_phys_h v / Z) pow 7 *
                   (Z pow 7 - U pow 4)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC o SPEC `U:real` o
    MATCH_MP BEAL_KLEIN_GEO_CHOOSEB) THEN
  SUBGOAL_THEN `~(b = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?z. &1 + b + b pow 3 * z pow 7 = &0` STRIP_ASSUME_TAC THENL
   [X_CHOOSE_TAC `z:real`
     (SPEC `--(b + &1) / b pow 3` BEAL_KLEIN_GEO_SEVENTH) THEN
    EXISTS_TAC `z:real` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(b = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_KLEIN_GEO_K_CHART) THEN
  MP_TAC(SPEC_ALL BEAL_KLEIN_GEO_H_CHART) THEN
  MP_TAC(SPEC_ALL BEAL_KLEIN_GEO_T_CHART) THEN
  MP_TAC(SPEC `b:real` BEAL_KLEIN_GEO_J_SQ) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
  ABBREV_TAC `hv = beal_klein_phys_h (&1,b * z pow 3,z)` THEN
  ABBREV_TAC `tv = beal_klein_phys_bigt (&1,b * z pow 3,z)` THEN
  ABBREV_TAC `Hh = beal_klein_geo_bigh b (&0)` THEN
  ABBREV_TAC `Ss = beal_klein_geo_bigs b (&0)` THEN
  ABBREV_TAC `Jj = beal_klein_geo_bigj b` THEN
  REPEAT DISCH_TAC THEN
  EXISTS_TAC `(&1,b * z pow 3,z):beal_klein_vec` THEN
  ASM_REWRITE_TAC[beal_klein_phys_q; beal_klein_phys_t] THEN
  CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `b pow 18 * hv pow 7 = b * (b + &1) * Hh pow 7` ASSUME_TAC THENL
   [SUBGOAL_THEN `b pow 18 * hv pow 7 = b pow 4 * (b pow 2 * hv) pow 7`
    SUBST1_TAC THENL [CONV_TAC REAL_RING; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&1 + b + b pow 3 * z pow 7 = &0` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `b pow 18 * (hv / Z) pow 7 = (b * (b + &1) * Hh pow 7) / Z pow 7`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_POW_DIV; real_div; REAL_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < b pow 18` ASSUME_TAC THENL
   [SUBGOAL_THEN `b pow 18 = (b pow 9) pow 2` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_LT_POW_2; REAL_POW_EQ_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`7`; `&0`; `hv / Z`] REAL_POW_LT2_ODD_EQ) THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`&0`; `(hv / Z) pow 7`; `b pow 18`] REAL_LT_LMUL_EQ) THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_KLEIN_GEOMETRY_LIFT_ALG THEN
  MAP_EVERY EXISTS_TAC
   [`b pow 18`; `Ss pow 3`; `Jj pow 2`; `b * (b + &1) * Hh pow 7`;
    `(b * (b + &1) * Hh pow 7) / Z pow 7`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    UNDISCH_THEN `b pow 6 * tv = Ss` (SUBST1_TAC o SYM) THEN
    CONV_TAC REAL_FIELD;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC REAL_DIV_RMUL THEN ASM_REWRITE_TAC[REAL_POW_EQ_0]]);;

(* The physical law BEAL_KLEIN_PHYS_HOM in the form that the lift uses       *)
(* (BEAL_KLEIN_PHYS_SYZYGY and BEAL_KLEIN_PHYS_LOWER are cited as they       *)
(* are).                                                                     *)

let BEAL_KLEIN_GEOMETRY_LIFT_HOM = prove
 (`!s v. beal_klein_phys_q (beal_klein_vec_scale s v) =
             s pow 4 * beal_klein_phys_q v /\
             beal_klein_phys_h (beal_klein_vec_scale s v) =
             s pow 6 * beal_klein_phys_h v /\
             beal_klein_phys_t (beal_klein_vec_scale s v) =
             s pow 14 * beal_klein_phys_t v /\
             beal_klein_phys_j (beal_klein_vec_scale s v) =
             s pow 21 * beal_klein_phys_j v`,
  MP_TAC BEAL_KLEIN_PHYS_HOM THEN
  REWRITE_TAC[beal_klein_phys_invs; PAIR_EQ]);;

(* The scaling factor a with a^6 (h w / Z) = 1 turns t w into V.             *)

let BEAL_KLEIN_GEOMETRY_LIFT_ALG2 = prove
 (`!a x t Z7 U4 V.
        a pow 6 * x = &1 /\ t pow 3 = x pow 7 * (Z7 - U4) /\
        U4 + V pow 3 = Z7
        ==> a pow 14 * t = V`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_EQ_ODD THEN EXISTS_TAC `3` THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[REAL_POW_MUL] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_RING);;

let BEAL_KLEIN_GEO_SCALED_LIFT = prove
 (`!Z U V. ~(Z = &0) /\ U pow 4 + V pow 3 = Z pow 7
               ==> ?v. beal_klein_phys_invs v = (&0,Z,V,U pow 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `w:beal_klein_vec` STRIP_ASSUME_TAC o
    SPEC `U:real` o MATCH_MP BEAL_KLEIN_GEO_ARC_LIFT) THEN
  SUBGOAL_THEN `?a. a pow 6 * (beal_klein_phys_h w / Z) = &1`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `root 6 (inv(beal_klein_phys_h w / Z))` THEN
    ASM_SMT_TAC[REAL_POW_ROOT; REAL_LE_INV; REAL_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `a pow 6 * beal_klein_phys_h w = Z` ASSUME_TAC THENL
   [UNDISCH_TAC `a pow 6 * (beal_klein_phys_h w / Z) = &1` THEN
    UNDISCH_TAC `~(Z = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:real`; `w:beal_klein_vec`]
    BEAL_KLEIN_GEOMETRY_LIFT_HOM) THEN
  ASM_SIMP_TAC[REAL_MUL_RZERO; BEAL_KLEIN_GEOMETRY_LIFT_ALG2] THEN
  ABBREV_TAC `x = beal_klein_vec_scale a w` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  MP_TAC(SPEC `x:beal_klein_vec` BEAL_KLEIN_PHYS_SYZYGY) THEN
  ASM_REWRITE_TAC[beal_klein_invdata_rhs] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `beal_klein_phys_j x = U pow 2 \/ beal_klein_phys_j x = --(U pow 2)`
    MP_TAC THENL
     [MP_TAC th THEN UNDISCH_TAC `U pow 4 + V pow 3 = Z pow 7` THEN
      CONV_TAC REAL_RING;
      ALL_TAC]) THEN
  STRIP_TAC THENL
   [EXISTS_TAC `x:beal_klein_vec` THEN ASM_REWRITE_TAC[beal_klein_phys_invs];
    EXISTS_TAC `beal_klein_vec_scale (-- &1) x` THEN
    ASM_SMT_TAC[BEAL_KLEIN_GEOMETRY_LIFT_HOM; beal_klein_phys_invs]]);;

(* The bound of the length: from BEAL_KLEIN_PHYS_LOWER and the height bound. *)

let BEAL_KLEIN_GEOMETRY_LIFT_BOUND = prove
 (`!s Zr Vr.
        &0 <= s /\ abs(Zr pow 7) <= &2 pow 240 /\
        abs(Vr pow 3) <= &2 pow 240 /\
        (s pow 2 <= &18 * abs(&0) \/ s pow 3 <= &10 * abs Zr \/
         s pow 7 <= &100 * abs Vr)
        ==> s <= &78 pow 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `21` THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(&10 * abs Zr) pow 7` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `s pow 21 = (s pow 3) pow 7` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_POW_LE];
      ASM_SMT_TAC[REAL_ABS_POW]];
    MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `21` THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(&100 * abs Vr) pow 3` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `s pow 21 = (s pow 7) pow 3` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_POW_LE];
      ASM_SMT_TAC[REAL_ABS_POW]]]);;

let BEAL_KLEIN_GEO_LIFT = prove
 (`!u v z. beal_klein_solution u v z ==> ?x. beal_klein_lifted u v z x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_klein_solution; beal_klein_lifted; int_eq; int_le;
              int_add_th; int_pow_th; int_abs_th; int_of_num_th] THEN
  ASM_SMT_TAC[BEAL_KLEIN_GEO_SCALED_LIFT; beal_klein_phys_invs;
    BEAL_KLEIN_GEOMETRY_LIFT_BOUND; BEAL_KLEIN_PHYS_LOWER]);;
