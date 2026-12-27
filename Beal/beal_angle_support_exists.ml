(* ========================================================================= *)
(* Support file of Beal/beal_angle.ml: the existence of the data of an       *)
(* angle, which the type beal_angle of Beal/beal_angle.ml needs BEFORE its   *)
(* eighteen conditions can be stated as theorems without a validity          *)
(* hypothesis.                                                               *)
(*                                                                           *)
(* Why this file. That an angle exists is a theorem with content (three      *)
(* sectors of equal mass found by the intermediate value theorem). The       *)
(* eighteen conditions are theorems about every element of the type, so      *)
(* they need a valid tuple; and Beal/beal_angle_small.ml loads after         *)
(* Beal/beal_angle.ml. So the construction of the data is stated HERE, on    *)
(* raw data (reals and sectors, no constant of Beal/beal_angle.ml), and      *)
(* Beal/beal_angle.ml needs this file:                                       *)
(*                                                                           *)
(*   beal_angle_sin u                  u / sqrt(1+u^2)                       *)
(*   BEAL_ANGLE_ABS_ERROR              |beal_angle_sin u - u| <= |u|^3       *)
(*   BEAL_ANGLE_INTERVAL               a sector of mass eta^2 / 100 inside   *)
(*                                     (c - R,c + R)                         *)
(*   BEAL_ANGLE_SHARE                  the shares of a collision are almost  *)
(*                                     equal                                 *)
(*   BEAL_ANGLE_EXISTS_RAW             the existence of the seven data with  *)
(*                                     the eighteen conditions written out   *)
(*                                                                           *)
(* The existence in the form ?g. beal_angle_eta g = eta                      *)
(* (BEAL_ANGLE_EXISTS_ANGLE) is in Beal/beal_angle_small.ml.                 *)
(* Encoding. Sectors are beal_sector (Beal/beal_cone_sector.ml), with the    *)
(* mass beal_cone_sector_mass; sqrt has the nonnegative argument 1 + u^2.    *)
(* BEAL_ANGLE_EXISTS_RAW lists the eighteen conditions; Beal/beal_angle.ml   *)
(* defines beal_angle_valid by the same conjunction and proves               *)
(* BEAL_ANGLE_VALID_EXISTS from this theorem by rewriting, so the two texts  *)
(* cannot drift apart.                                                       *)
(* Inputs: Beal/beal_cone_sector.ml (the statements use nothing else);       *)
(* Beal/beal_cone_geometry.ml for the PROOFS: BEAL_ANGLE_INTERVAL and        *)
(* BEAL_ANGLE_EXISTS_RAW use BEAL_CONE_SECTOR_MASS_EQ (the mass of a sector  *)
(* is (sin hi - sin lo) / 2 with sin = beal_angle_sin). The proofs: the      *)
(* intermediate value theorem for r |-> (sin(c + r) - sin(c - r)) / 2 on     *)
(* [0,R] (REAL_IVT_INCREASING of Multivariate/realanalysis.ml; the function  *)
(* is differentiable, BEAL_ANGLE_SUPPORT_EXISTS_SIN_DIFF), linear            *)
(* arithmetic. BEAL_ANGLE_EXISTS_RAW: three uses of BEAL_ANGLE_INTERVAL, one *)
(* of BEAL_ANGLE_SHARE, the sectors [-1,1] and [-R,R] with                   *)
(* R = (1 + eta) eta^2 / 100, BEAL_CONE_SECTOR_MASS_EQ for the mass of the   *)
(* wide sector.                                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_sector.ml";;
needs "Beal/beal_cone_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let beal_angle_sin = new_definition
 `beal_angle_sin (u:real) = u / sqrt(&1 + u pow 2)`;;

let BEAL_ANGLE_ABS_ERROR = prove
 (`!u. abs(beal_angle_sin u - u) <= abs u pow 3`,
  GEN_TAC THEN REWRITE_TAC[beal_angle_sin] THEN
  ABBREV_TAC `s = sqrt(&1 + u pow 2)` THEN
  SUBGOAL_THEN `&1 <= s /\ s pow 2 = &1 + u pow 2` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RSQRT; REAL_LE_POW_2;
     SQRT_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `u / s - u = (u * (&1 - s)) / s` SUBST1_TAC THENL
   [UNDISCH_TAC `&1 <= s` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_MUL; REAL_LE_LDIV_EQ;
    REAL_ARITH `&1 <= s ==> &0 < abs s`] THEN
  SUBGOAL_THEN `s <= s pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs u * u pow 2` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL];
    SUBGOAL_THEN `abs u pow 3 = abs u * u pow 2` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ARITH `x pow 3 = x * x pow 2`; REAL_POW2_ABS];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL]]);;

(* the function of the intermediate value argument of BEAL_ANGLE_INTERVAL    *)
(* is differentiable                                                         *)
let BEAL_ANGLE_SUPPORT_EXISTS_SIN_DIFF = prove
 (`!c x. (\r. (beal_angle_sin(c + r) - beal_angle_sin(c - r)) / &2)
         real_differentiable atreal x`,
  SUBGOAL_THEN `!t. &0 < &1 + t pow 2 /\ ~(sqrt(&1 + t pow 2) = &0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_POW_2; SQRT_POS_LT];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_angle_sin] THEN
  REAL_DIFFERENTIABLE_TAC THEN ASM_REWRITE_TAC[]);;

(* A sector of mass eta^2 / 100 inside (c - R,c + R) *)
let BEAL_ANGLE_INTERVAL = prove
 (`!eta R c.
        &0 < eta /\ R = (&1 + eta) * (eta pow 2 / &100) /\ R <= eta / &24 /\
        abs c <= eta / &8
        ==> ?si. c - R < beal_cone_sector_lo si /\
                 beal_cone_sector_hi si < c + R /\
                 beal_cone_sector_mass si = eta pow 2 / &100`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP (REAL_ARITH
     `R = (&1 + eta) * (eta pow 2 / &100)
      ==> eta pow 2 / &100 + eta pow 3 / &100 = R`))
   STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `&0 < eta pow 2 /\ &0 < eta pow 3` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < R` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. abs u <= eta / &6 ==> abs(beal_angle_sin u - u) <= eta pow 3 / &216`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs u pow 3` THEN REWRITE_TAC[BEAL_ANGLE_ABS_ERROR] THEN
    SUBGOAL_THEN `eta pow 3 / &216 = (eta / &6) pow 3` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\r. (beal_angle_sin(c + r) - beal_angle_sin(c - r)) / &2`;
    `&0`; `R:real`; `eta pow 2 / &100`] REAL_IVT_INCREASING) THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_SUB_RZERO; REAL_SUB_REFL] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
      MATCH_MP_TAC REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL THEN
      REWRITE_TAC[BEAL_ANGLE_SUPPORT_EXISTS_SIN_DIFF];
      ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `beal_cone_sector_mk (c - r) (c + r)` THEN
  ASM_SMT_TAC[BEAL_CONE_SECTOR_MK; BEAL_CONE_SECTOR_MASS_EQ; beal_angle_sin]);;

(* The shares of a collision of a left and a right slope with a middle one   *)
(* are almost equal                                                          *)
let BEAL_ANGLE_SHARE = prove
 (`!eta R x y z r1 r2 r.
        &0 < eta /\ R <= eta / &24 /\ R <= eta pow 2 / &50 /\
        -- eta / &8 - R <= x /\ x <= -- eta / &8 + R /\
        eta / &8 - R <= y /\ y <= eta / &8 + R /\
        -- R <= z /\ z <= R /\
        &0 <= r /\ r1 + r2 = r /\ r1 * x + r2 * y = r * z
        ==> r1 IN real_interval[(&1 - eta) / &2 * r,(&1 + eta) / &2 * r] /\
            r2 IN real_interval[(&1 - eta) / &2 * r,(&1 + eta) / &2 * r]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
  SUBGOAL_THEN `(r1 - r2) * (y - x) = r * (x + y - &2 * z)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(x + y - &2 * z) <= eta * (y - x)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `eta * eta / &6` THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(r1 - r2) <= r * eta` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `y - x` THEN
    SUBGOAL_THEN `abs(r1 - r2) * (y - x) = r * abs(x + y - &2 * z)`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `abs((r1 - r2) * (y - x))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[REAL_ABS_MUL] THEN AP_TERM_TAC THEN ASM_REAL_ARITH_TAC;
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_ABS_MUL] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN
        ASM_REAL_ARITH_TAC];
      ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_LMUL]];
    ALL_TAC] THEN
  UNDISCH_TAC `r1 + r2 = r` THEN REAL_ARITH_TAC);;

(* The existence of an angle, on the data: for every eta in (0,1/10] there   *)
(* are omega and five sectors all, left, right, mid, wide with the eighteen  *)
(* conditions of an angle (the conjunction beal_angle_valid of               *)
(* Beal/beal_angle.ml, written out)                                          *)
let BEAL_ANGLE_EXISTS_RAW = prove
 (`!eta. &0 < eta /\ eta <= &1 / &10
         ==> ?om sall sleft sright smid swide.
                &0 < eta /\ eta <= &1 / &10 /\ om = eta pow 2 / &100 /\
                beal_cone_sector_le sleft sall /\
                beal_cone_sector_le sright sall /\
                beal_cone_sector_le smid swide /\
                beal_cone_sector_le swide sall /\
                -- &1 <= beal_cone_sector_lo sall /\
                beal_cone_sector_hi sall <= &1 /\
                beal_cone_sector_hi sleft < beal_cone_sector_lo swide /\
                beal_cone_sector_hi swide < beal_cone_sector_lo sright /\
                beal_cone_sector_mass sleft = om /\
                beal_cone_sector_mass sright = om /\
                beal_cone_sector_mass smid = om /\
                beal_cone_sector_mass swide <= (&1 + eta) * om /\
                beal_cone_sector_lo swide <
                (beal_cone_sector_lo sleft + beal_cone_sector_lo sright) / &2 /\
                (beal_cone_sector_hi sleft + beal_cone_sector_hi sright) / &2 <
                beal_cone_sector_hi swide /\
                (!x y z r1 r2 r.
                    x IN beal_cone_sector_set sleft /\
                    y IN beal_cone_sector_set sright /\
                    z IN beal_cone_sector_set swide /\
                    &0 <= r /\ r1 + r2 = r /\ r1 * x + r2 * y = r * z
                    ==> r1 IN real_interval[(&1 - eta) / &2 * r,
                                            (&1 + eta) / &2 * r] /\
                        r2 IN real_interval[(&1 - eta) / &2 * r,
                                            (&1 + eta) / &2 * r])`,
  GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `R = (&1 + eta) * (eta pow 2 / &100)` THEN
  SUBGOAL_THEN `&0 < eta pow 2 /\ &0 < eta pow 3` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `eta * eta <= eta * &1 / &10 /\
    eta * eta pow 2 <= &1 / &10 * eta pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < R /\ R <= eta pow 2 / &50 /\ R <= eta / &24`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun (c,v) ->
    MP_TAC(SPECL [`eta:real`; `R:real`; c] BEAL_ANGLE_INTERVAL) THEN
    ANTS_TAC THENL
     [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN v STRIP_ASSUME_TAC)])
   [`--eta / &8`,`sl:beal_sector`; `eta / &8`,`sr:beal_sector`;
    `&0`,`sm:beal_sector`] THEN
  MAP_EVERY EXISTS_TAC
   [`eta pow 2 / &100`; `beal_cone_sector_mk (-- &1) (&1)`;
    `sl:beal_sector`; `sr:beal_sector`; `sm:beal_sector`;
    `beal_cone_sector_mk (--R) R`] THEN
  MP_TAC(SPECL [`-- &1`; `&1`] BEAL_CONE_SECTOR_MK) THEN
  MP_TAC(SPECL [`--R`; `R:real`] BEAL_CONE_SECTOR_MK) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[BEAL_CONE_SECTOR_LE_IFF; BEAL_CONE_SECTOR_MEM_IFF] THEN
  REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_SECTOR_MASS_EQ; REAL_ARITH `(--x) pow 2 = x pow 2`;
      REAL_ARITH `(a / s - --a / s) / &2 = a / s`; REAL_LE_LDIV_EQ;
      REAL_ARITH `&1 <= s ==> &0 < s`; REAL_LE_RSQRT; REAL_POW_ONE;
      REAL_LE_ADDR; REAL_LE_POW_2] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_RSQRT;
      REAL_POW_ONE; REAL_LE_ADDR; REAL_LE_POW_2];
    ASM_SMT_TAC[BEAL_ANGLE_SHARE]]);;

type_invention_error := false;;
