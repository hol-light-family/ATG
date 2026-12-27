(* ========================================================================= *)
(* The data of the profile comparison of the Segre bound. A mesh is a finite *)
(* family of lines with heights h j, input scores s j and discounts e j; the *)
(* input roof G and the output roof F (scores 2 s - e) share the heights;    *)
(* the residual profile, the exposure of a line (the integral of its load    *)
(* against logarithmic measure), the exposure-weighted gain, the energy      *)
(* error (gap) of a line, the condition beal_segre_mesh_fits (every          *)
(* discounted-line problem of a product estimate occurs inside the target    *)
(* window), the energy inequality it gives and the lower bound of the gain   *)
(* by one paying line on a band.                                             *)
(*                                                                           *)
(*   :beal_mesh                        the type of meshes                    *)
(*   beal_segre_mesh_j M, beal_segre_mesh_h M, beal_segre_mesh_s M,          *)
(*   beal_segre_mesh_e M               the index set, the heights, the input *)
(*                                     scores and the discounts of a mesh    *)
(*   BEAL_SEGRE_MESH_FIN, _NE, _INJ, _HPOS, _SPOS, _ENONNEG, _ELE            *)
(*                                     the seven conditions on a mesh        *)
(*   beal_segre_mesh_mk J h s e        the constructor                       *)
(*   beal_segre_mesh_so M j            the output score (twice the input     *)
(*                                     score, discounted by e)               *)
(*   beal_segre_mesh_g M, beal_segre_mesh_f M                                *)
(*                                     the input roof G, the output roof F   *)
(*   beal_segre_mesh_g2 M r            twice the input roof                  *)
(*   beal_segre_mesh_residual M w r    the residual profile                  *)
(*   beal_segre_mesh_exposure M j      the exposure of a line                *)
(*   beal_segre_mesh_gain M            the exposure-weighted gain            *)
(*   beal_segre_mesh_gap M j r         the energy error of one line          *)
(*   beal_segre_mesh_fits M g D t      the condition on the target window    *)
(* Theorems: BEAL_SEGRE_MESH_SOPOS, _RADIAL_G, _RADIAL_F, _RADIAL_G2,        *)
(* _RADIAL_RESIDUAL, _RESIDUAL_MID, _EXPOSURE_NONNEG,                        *)
(* _GAP_NONNEG, _FITS_ENERGY (the energy inequality), _GAIN_GE (the lower    *)
(* bound of the gain).                                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The meshes are a NEW TYPE, so that no statement about a mesh needs a    *)
(*   validity hypothesis. Its elements are the quadruples (J,h,s,e) with     *)
(*   beal_segre_mesh_valid: the index set is a finite nonempty set           *)
(*   J:idx->bool (the index set of the roof beal_segre_roof J h s), and h,   *)
(*   s, e are functions idx->real that are ZERO OUTSIDE J (normalized, so    *)
(*   that meshes with the same index set and the same values on it are       *)
(*   equal). The seven conditions are theorems without hypothesis on M; an   *)
(*   index of a mesh is j IN beal_segre_mesh_j M.                            *)
(* - The constructor is beal_segre_mesh_mk J h s e (it normalizes the three  *)
(*   functions), meaningful for valid data (BEAL_SEGRE_MESH_MK: the index    *)
(*   set and the values on J).                                               *)
(* - The roofs and the loads are beal_segre_roof, beal_segre_load of         *)
(*   Beal/beal_segre_roof.ml at the index set beal_segre_mesh_j M;           *)
(*   beal_segre_mesh_g M and beal_segre_mesh_f M are functions real->real.   *)
(* - The integral against logarithmic measure is beal_meas_integral_on       *)
(*   beal_prof_log_haar (:real) (0 if not integrable); the sum over the      *)
(*   lines is sum (beal_segre_mesh_j M); that f is radial is                 *)
(*   beal_prof_radial (&0) f; the energy inequality is beal_prof_energy_le;  *)
(*   that x is in the left sector of g is x IN beal_cone_sector_set          *)
(*   (beal_angle_left g); open intervals are real_interval(a,b); that r is   *)
(*   in a band D is r IN beal_band_set D; the sector of                      *)
(*   BEAL_SEGRE_MESH_FITS_ENERGY is the variable sk.                         *)
(* - beal_segre_mesh_fits is one implication from the conjunction of its     *)
(*   hypotheses.                                                             *)
(* - BEAL_SEGRE_MESH_EXPOSURE_NONNEG holds for every j:idx (the load is      *)
(*   nonnegative on the positive reals for every index).                     *)
(* - BEAL_SEGRE_MESH_RESIDUAL_MID is pure arithmetic and has no hypothesis.  *)
(* The type: BEAL_SEGRE_MESH_EXISTS, BEAL_SEGRE_MESH_VALID,                  *)
(* BEAL_SEGRE_MESH_MK.                                                       *)
(* Inputs: Beal/beal_segre_roof.ml (beal_segre_roof, beal_segre_load,        *)
(* BEAL_SEGRE_RADIAL_ROOF, _LINE_LE_ROOF, _LOAD_NONNEG;                      *)
(* for two of the proofs _ROOF_NONNEG, _ROOF_CHOICE, _EXPOSURE);             *)
(* Beal/beal_angle.ml; Beal/beal_profile_band.ml (BEAL_BAND_LOG_HAAR_REAL,   *)
(* BEAL_BAND_MEASURABLE_SET, BEAL_BAND_LOG_HAAR_LT_TOP for                   *)
(* BEAL_SEGRE_MESH_GAIN_GE; through it Beal/beal_band.ml: the type           *)
(* beal_band, beal_band_set, beal_band_len); Beal/beal_profile_energy.ml     *)
(* (beal_prof_energy_le); through them Beal/beal_profile_radial.ml,          *)
(* Beal/beal_lib_meas.ml.                                                    *)
(* Statements of other files under the proofs:                               *)
(* BEAL_PROF_RADIAL_CONST_MUL (under BEAL_SEGRE_MESH_RADIAL_G2,              *)
(* _RADIAL_RESIDUAL); BEAL_PROF_RADIAL_SUP, _RADIAL_HINGE (through           *)
(* BEAL_SEGRE_RADIAL_ROOF); BEAL_PROF_LOG_HAAR_INTEGRABLE_ON_ICI_INV         *)
(* (through BEAL_SEGRE_EXPOSURE, under BEAL_SEGRE_MESH_GAIN_GE) and the      *)
(* statements of Beal/beal_profile_log_haar.ml behind                        *)
(* BEAL_BAND_LOG_HAAR_REAL, BEAL_BAND_LOG_HAAR_LT_TOP (also under            *)
(* BEAL_SEGRE_MESH_GAIN_GE).                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 36 of the 39 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_segre_roof.ml";;
needs "Beal/beal_angle.ml";;
needs "Beal/beal_profile_band.ml";;
needs "Beal/beal_profile_energy.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The type of meshes.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The seven conditions on the data (BEAL_SEGRE_MESH_FIN, _NE, _INJ, _HPOS,  *)
(* _SPOS, _ENONNEG, _ELE) and the normalization outside the index set        *)
let beal_segre_mesh_valid = new_definition
 `beal_segre_mesh_valid (J:idx->bool,h:idx->real,s:idx->real,e:idx->real) <=>
    FINITE J /\ ~(J = {}) /\
    (!i j. i IN J /\ j IN J /\ h i = h j ==> i = j) /\
    (!j. j IN J ==> &0 < h j) /\
    (!j. j IN J ==> &0 < s j) /\
    (!j. j IN J ==> &0 <= e j) /\
    (!j. j IN J ==> e j <= s j) /\
    (!j. ~(j IN J) ==> h j = &0 /\ s j = &0 /\ e j = &0)`;;

let BEAL_SEGRE_MESH_EXISTS = prove
 (`?p:(idx->bool)#(idx->real)#(idx->real)#(idx->real).
        beal_segre_mesh_valid p`,
  EXISTS_TAC
   `({ixunit},(\j. if j = ixunit then &1 else &0),
     (\j. if j = ixunit then &1 else &0),(\j:idx. &0))` THEN
  ASM_SMT_TAC[beal_segre_mesh_valid; FINITE_SING]);;

let BEAL_SEGRE_MESH_TYBIJ = new_type_definition "beal_mesh"
  ("beal_segre_mesh_abs","beal_segre_mesh_rep") BEAL_SEGRE_MESH_EXISTS;;

(* The index set of a mesh and its three functions *)
let beal_segre_mesh_j = new_definition
 `beal_segre_mesh_j (M:beal_mesh) = FST(beal_segre_mesh_rep M)`;;

let beal_segre_mesh_h = new_definition
 `beal_segre_mesh_h (M:beal_mesh) = FST(SND(beal_segre_mesh_rep M))`;;

let beal_segre_mesh_s = new_definition
 `beal_segre_mesh_s (M:beal_mesh) = FST(SND(SND(beal_segre_mesh_rep M)))`;;

let beal_segre_mesh_e = new_definition
 `beal_segre_mesh_e (M:beal_mesh) = SND(SND(SND(beal_segre_mesh_rep M)))`;;

(* The constructor *)
let beal_segre_mesh_mk = new_definition
 `beal_segre_mesh_mk (J:idx->bool) (h:idx->real) (s:idx->real)
                     (e:idx->real) =
    beal_segre_mesh_abs
     (J,(\j. if j IN J then h j else &0),(\j. if j IN J then s j else &0),
      (\j. if j IN J then e j else &0))`;;

(* Every element of the type is valid *)
let BEAL_SEGRE_MESH_VALID = prove
 (`!M. beal_segre_mesh_valid
         (beal_segre_mesh_j M,beal_segre_mesh_h M,beal_segre_mesh_s M,
          beal_segre_mesh_e M)`,
  ASM_SMT_TAC[beal_segre_mesh_j; beal_segre_mesh_h; beal_segre_mesh_s;
    beal_segre_mesh_e; BEAL_SEGRE_MESH_TYBIJ]);;

(* The constructor on valid data *)
let BEAL_SEGRE_MESH_MK = prove
 (`!J h s e.
        FINITE J /\ ~(J = {}) /\
        (!i j. i IN J /\ j IN J /\ h i = h j ==> i = j) /\
        (!j. j IN J ==> &0 < h j) /\
        (!j. j IN J ==> &0 < s j) /\
        (!j. j IN J ==> &0 <= e j) /\
        (!j. j IN J ==> e j <= s j)
        ==> beal_segre_mesh_j (beal_segre_mesh_mk J h s e) = J /\
            (!j. j IN J
                 ==> beal_segre_mesh_h (beal_segre_mesh_mk J h s e) j = h j /\
                     beal_segre_mesh_s (beal_segre_mesh_mk J h s e) j = s j /\
                     beal_segre_mesh_e (beal_segre_mesh_mk J h s e) j = e j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_segre_mesh_j; beal_segre_mesh_h; beal_segre_mesh_s;
              beal_segre_mesh_e; beal_segre_mesh_mk] THEN
  SUBGOAL_THEN
   `beal_segre_mesh_rep
     (beal_segre_mesh_abs
       (J,(\j. if j IN J then h j else &0),
        (\j. if j IN J then s j else &0),
        (\j. if j IN J then e j else &0))) =
    (J,(\j. if j IN J then h j else &0),(\j. if j IN J then s j else &0),
     (\j. if j IN J then e j else &0))`
   (fun th -> SIMP_TAC[th]) THEN
  ASM_SIMP_TAC[GSYM(CONJUNCT2 BEAL_SEGRE_MESH_TYBIJ);
    beal_segre_mesh_valid] THEN
  ASM_MESON_TAC[]);;

(* The tactic that proves one of the conditions from the validity *)
let BEAL_SEGRE_MESH_FIELD_TAC =
  GEN_TAC THEN MP_TAC(SPEC `M:beal_mesh` BEAL_SEGRE_MESH_VALID) THEN
  REWRITE_TAC[beal_segre_mesh_valid] THEN SIMP_TAC[];;

let BEAL_SEGRE_MESH_FIN = prove
 (`!M. FINITE (beal_segre_mesh_j M)`,
  BEAL_SEGRE_MESH_FIELD_TAC);;

let BEAL_SEGRE_MESH_NE = prove
 (`!M. ~(beal_segre_mesh_j M = {})`,
  BEAL_SEGRE_MESH_FIELD_TAC);;

let BEAL_SEGRE_MESH_INJ = prove
 (`!M i j. i IN beal_segre_mesh_j M /\ j IN beal_segre_mesh_j M /\
           beal_segre_mesh_h M i = beal_segre_mesh_h M j
           ==> i = j`,
  ASM_SMT_TAC[BEAL_SEGRE_MESH_VALID; beal_segre_mesh_valid]);;

let BEAL_SEGRE_MESH_HPOS = prove
 (`!M j. j IN beal_segre_mesh_j M ==> &0 < beal_segre_mesh_h M j`,
  BEAL_SEGRE_MESH_FIELD_TAC);;

let BEAL_SEGRE_MESH_SPOS = prove
 (`!M j. j IN beal_segre_mesh_j M ==> &0 < beal_segre_mesh_s M j`,
  BEAL_SEGRE_MESH_FIELD_TAC);;

let BEAL_SEGRE_MESH_ENONNEG = prove
 (`!M j. j IN beal_segre_mesh_j M ==> &0 <= beal_segre_mesh_e M j`,
  BEAL_SEGRE_MESH_FIELD_TAC);;

let BEAL_SEGRE_MESH_ELE = prove
 (`!M j. j IN beal_segre_mesh_j M
         ==> beal_segre_mesh_e M j <= beal_segre_mesh_s M j`,
  BEAL_SEGRE_MESH_FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* The roofs of a mesh.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The output score (twice the input score, discounted by e) *)
let beal_segre_mesh_so = new_definition
 `beal_segre_mesh_so (M:beal_mesh) (j:idx) =
    &2 * beal_segre_mesh_s M j - beal_segre_mesh_e M j`;;

let BEAL_SEGRE_MESH_SOPOS = prove
 (`!M j. j IN beal_segre_mesh_j M ==> &0 < beal_segre_mesh_so M j`,
  ASM_SMT_TAC[beal_segre_mesh_so; BEAL_SEGRE_MESH_SPOS; BEAL_SEGRE_MESH_ELE]);;

(* The input roof *)
let beal_segre_mesh_g = new_definition
 `beal_segre_mesh_g (M:beal_mesh) =
    beal_segre_roof (beal_segre_mesh_j M) (beal_segre_mesh_h M)
                    (beal_segre_mesh_s M)`;;

(* The output roof *)
let beal_segre_mesh_f = new_definition
 `beal_segre_mesh_f (M:beal_mesh) =
    beal_segre_roof (beal_segre_mesh_j M) (beal_segre_mesh_h M)
                    (beal_segre_mesh_so M)`;;

let beal_segre_mesh_g2 = new_definition
 `beal_segre_mesh_g2 (M:beal_mesh) (r:real) = &2 * beal_segre_mesh_g M r`;;

let beal_segre_mesh_residual = new_definition
 `beal_segre_mesh_residual (M:beal_mesh) (w:real->real) (r:real) =
    max (&0) (&2 * beal_segre_mesh_f M r - w r)`;;

let BEAL_SEGRE_MESH_RADIAL_G = prove
 (`!M. beal_prof_radial (&0) (beal_segre_mesh_g M)`,
  ASM_SMT_TAC[beal_segre_mesh_g; BEAL_SEGRE_RADIAL_ROOF; BEAL_SEGRE_MESH_FIN;
    BEAL_SEGRE_MESH_NE; BEAL_SEGRE_MESH_SPOS]);;

let BEAL_SEGRE_MESH_RADIAL_F = prove
 (`!M. beal_prof_radial (&0) (beal_segre_mesh_f M)`,
  ASM_SMT_TAC[beal_segre_mesh_f; BEAL_SEGRE_RADIAL_ROOF; BEAL_SEGRE_MESH_FIN;
    BEAL_SEGRE_MESH_NE; BEAL_SEGRE_MESH_SOPOS]);;

let BEAL_SEGRE_MESH_RADIAL_G2 = prove
 (`!M. beal_prof_radial (&0) (beal_segre_mesh_g2 M)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`&0`; `beal_segre_mesh_g M`; `&2`]
    BEAL_PROF_RADIAL_CONST_MUL) THEN
  ASM_SMT_TAC[BEAL_SEGRE_MESH_RADIAL_G; FUN_EQ_THM; beal_segre_mesh_g2]);;

let BEAL_SEGRE_MESH_RADIAL_RESIDUAL = prove
 (`!M w. beal_prof_radial (&0) w
         ==> beal_prof_radial (&0) (beal_segre_mesh_residual M w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_prof_radial (&0) (\r. &2 * beal_segre_mesh_f M r)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PROF_RADIAL_CONST_MUL; BEAL_SEGRE_MESH_RADIAL_F];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PROF_RADIAL_OF_LE THEN
  EXISTS_TAC `\r. &2 * beal_segre_mesh_f M r` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_segre_mesh_residual M w =
    (\r. max (&0) ((\r. &2 * beal_segre_mesh_f M r) r - w r))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_segre_mesh_residual]; ALL_TAC] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_MEASURABLE_ON_MAX; REAL_MEASURABLE_ON_CONST;
      REAL_MEASURABLE_ON_SUB; BEAL_PROF_RADIAL_MEASURABLE];
    REAL_ARITH_TAC;
    ASM_SMT_TAC[BEAL_PROF_RADIAL_LE]]);;

let BEAL_SEGRE_MESH_RESIDUAL_MID = prove
 (`!M w r. beal_segre_mesh_f M r <=
           (&1 - &1 / &2) * w r +
           (&1 / &2) * beal_segre_mesh_residual M w r`,
  ASM_SMT_TAC[beal_segre_mesh_residual]);;

(* ------------------------------------------------------------------------- *)
(* Exposure, gain, gap.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The integrated exposure before multiplying by the sector mass *)
let beal_segre_mesh_exposure = new_definition
 `beal_segre_mesh_exposure (M:beal_mesh) (j:idx) =
    beal_meas_integral_on beal_prof_log_haar (:real)
      (beal_segre_load (beal_segre_mesh_j M) (beal_segre_mesh_h M)
                       (beal_segre_mesh_s M) j)`;;

(* For every index j *)
let BEAL_SEGRE_MESH_EXPOSURE_NONNEG = prove
 (`!M j. &0 <= beal_segre_mesh_exposure M j`,
  ASM_SMT_TAC[beal_segre_mesh_exposure; BEAL_MEAS_INTEGRAL_POS_AE;
    BEAL_PROF_LOG_HAAR_MEAS; BEAL_MEAS_AE_MONO;
    BEAL_PROF_LOG_HAAR_AE_POS; BEAL_SEGRE_LOAD_NONNEG]);;

(* The exposure-weighted gain *)
let beal_segre_mesh_gain = new_definition
 `beal_segre_mesh_gain (M:beal_mesh) =
    sum (beal_segre_mesh_j M)
        (\j. beal_segre_mesh_e M j * beal_segre_mesh_exposure M j)`;;

(* The energy error of one line *)
let beal_segre_mesh_gap = new_definition
 `beal_segre_mesh_gap (M:beal_mesh) (j:idx) (r:real) =
    r * beal_segre_mesh_g M r -
    (r * beal_segre_mesh_h M j - beal_segre_mesh_s M j)`;;

let BEAL_SEGRE_MESH_GAP_NONNEG = prove
 (`!M j r. j IN beal_segre_mesh_j M /\ &0 <= r
           ==> &0 <= beal_segre_mesh_gap M j r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_segre_mesh_gap] THEN
  ASM_CASES_TAC `r = &0` THENL
   [ASM_SMT_TAC[BEAL_SEGRE_MESH_SPOS];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`r:real`; `beal_segre_mesh_h M j - beal_segre_mesh_s M j / r`;
    `beal_segre_mesh_g M r`] REAL_LE_LMUL) THEN
  ASM_SMT_TAC[REAL_DIV_LMUL; BEAL_SEGRE_LINE_LE_ROOF; BEAL_SEGRE_MESH_FIN;
    beal_segre_mesh_g]);;

(* ------------------------------------------------------------------------- *)
(* The condition beal_segre_mesh_fits and its two consequences.              *)
(* ------------------------------------------------------------------------- *)

(* Every possible discounted-line problem in a product estimate occurs       *)
(* inside the target output window (wide middle sector, band D, height t);   *)
(* there the energy of the target window covers twice the discount           *)
let beal_segre_mesh_fits = new_definition
 `beal_segre_mesh_fits (M:beal_mesh) (g:beal_angle) (D:beal_band)
                       (t:real) <=>
    !x y z r1 r2 r j.
        x IN beal_cone_sector_set (beal_angle_left g) /\
        y IN beal_cone_sector_set (beal_angle_right g) /\
        &0 <= r1 /\ &0 <= r2 /\ &0 < r /\
        r1 + r2 = r /\ r1 * x + r2 * y = r * z /\
        j IN beal_segre_mesh_j M /\
        beal_segre_mesh_gap M j r1 + beal_segre_mesh_gap M j r2 <
        beal_segre_mesh_e M j
        ==> z IN real_interval(beal_cone_sector_lo (beal_angle_wide g),
                               beal_cone_sector_hi (beal_angle_wide g)) /\
            r IN beal_band_set D /\
            &2 * beal_segre_mesh_e M j <= r * t`;;

(* The residual output profile is supplied by inputs at twice their roof *)
let BEAL_SEGRE_MESH_FITS_ENERGY = prove
 (`!M g D t sk w.
        beal_segre_mesh_fits M g D t /\ beal_prof_radial (&0) w /\
        (!z r. z IN beal_cone_sector_set sk /\
               z IN real_interval(beal_cone_sector_lo (beal_angle_wide g),
                                  beal_cone_sector_hi (beal_angle_wide g)) /\
               r IN beal_band_set D
               ==> t <= w r)
        ==> beal_prof_energy_le (beal_angle_left g) (beal_angle_right g) sk
              (beal_segre_mesh_g2 M) (beal_segre_mesh_g2 M)
              (beal_segre_mesh_residual M w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_prof_energy_le] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  REWRITE_TAC[beal_segre_mesh_residual; beal_segre_mesh_g2] THEN
  SUBGOAL_THEN
   `&0 <= r1 * &2 * beal_segre_mesh_g M r1 +
          r2 * &2 * beal_segre_mesh_g M r2`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; beal_segre_mesh_g; BEAL_SEGRE_ROOF_NONNEG;
      BEAL_SEGRE_MESH_FIN; BEAL_SEGRE_MESH_NE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= r * w r` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; BEAL_PROF_RADIAL_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `r * (&2 * beal_segre_mesh_f M r - w r) <=
    r1 * &2 * beal_segre_mesh_g M r1 + r2 * &2 * beal_segre_mesh_g M r2`
  MP_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[real_max; REAL_MUL_RZERO]] THEN
  MP_TAC(ISPECL
   [`beal_segre_mesh_j M`; `beal_segre_mesh_h M`; `beal_segre_mesh_so M`;
    `r:real`] BEAL_SEGRE_ROOF_CHOICE) THEN
  REWRITE_TAC[BEAL_SEGRE_MESH_FIN; BEAL_SEGRE_MESH_NE;
              GSYM beal_segre_mesh_f] THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * beal_segre_mesh_e M j <=
    &2 * (beal_segre_mesh_gap M j r1 + beal_segre_mesh_gap M j r2) +
    r * w r`
  MP_TAC THENL
   [ASM_CASES_TAC
     `beal_segre_mesh_gap M j r1 + beal_segre_mesh_gap M j r2 <
      beal_segre_mesh_e M j`
    THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    UNDISCH_TAC `beal_segre_mesh_fits M g D t` THEN
    REWRITE_TAC[beal_segre_mesh_fits] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`x:real`; `y:real`; `z:real`; `r1:real`; `r2:real`; `r:real`;
      `j:idx`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`M:beal_mesh`; `j:idx`; `r1:real`]
      BEAL_SEGRE_MESH_GAP_NONNEG) THEN
    MP_TAC(SPECL [`M:beal_mesh`; `j:idx`; `r2:real`]
      BEAL_SEGRE_MESH_GAP_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `r * t <= r * w r` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_segre_mesh_gap; beal_segre_mesh_so] THEN
  SUBGOAL_THEN
   `r * (&2 * (beal_segre_mesh_h M j -
               (&2 * beal_segre_mesh_s M j - beal_segre_mesh_e M j) / r) -
         w r) =
    &2 * r * beal_segre_mesh_h M j -
    &2 * (&2 * beal_segre_mesh_s M j - beal_segre_mesh_e M j) - r * w r`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* A lower bound on the gain from one paying line active at each r in a      *)
(* band                                                                      *)
let BEAL_SEGRE_MESH_GAIN_GE = prove
 (`!M A c.
        (!r. r IN beal_band_set A
             ==> ?j. j IN beal_segre_mesh_j M /\
                     beal_segre_mesh_g M r =
                     beal_segre_mesh_h M j - beal_segre_mesh_s M j / r /\
                     c * r <= beal_segre_mesh_e M j)
        ==> beal_band_len A * c <= beal_segre_mesh_gain M`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `J = beal_segre_mesh_j M` THEN
  ABBREV_TAC `h = beal_segre_mesh_h M` THEN
  ABBREV_TAC `s = beal_segre_mesh_s M` THEN
  ABBREV_TAC `e = beal_segre_mesh_e M` THEN
  SUBGOAL_THEN
   `FINITE (J:idx->bool) /\
    (!i j. i IN J /\ j IN J /\ (h:idx->real) i = h j ==> i = j) /\
    (!j. j IN J ==> &0 < h j) /\ (!j. j IN J ==> &0 < (s:idx->real) j) /\
    (!j. j IN J ==> &0 <= (e:idx->real) j)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_MESH_FIN; BEAL_SEGRE_MESH_HPOS;
     BEAL_SEGRE_MESH_SPOS; BEAL_SEGRE_MESH_ENONNEG; BEAL_SEGRE_MESH_INJ];
    ALL_TAC] THEN
  ABBREV_TAC
   `q = \r. sum (J:idx->bool) (\j. e j * beal_segre_load J h s j r)` THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> beal_meas_integrable_on beal_prof_log_haar (:real)
              (beal_segre_load (J:idx->bool) h s j)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_EXPOSURE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_meas_integrable_on beal_prof_log_haar (:real) (q:real->real)`
  ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_SUM THEN
    ASM_SMT_TAC[BEAL_MEAS_INTEGRABLE_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_segre_mesh_gain M =
    beal_meas_integral_on beal_prof_log_haar (:real) (q:real->real)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[beal_segre_mesh_gain; beal_segre_mesh_exposure] THEN
    EXPAND_TAC "q" THEN
    MP_TAC(ISPECL
     [`beal_prof_log_haar`; `(:real)`; `J:idx->bool`;
      `\j r. (e:idx->real) j * beal_segre_load (J:idx->bool) h s j r`]
     BEAL_MEAS_INTEGRAL_SUM) THEN
    ASM_SMT_TAC[BEAL_MEAS_INTEGRABLE_CMUL; SUM_EQ; BEAL_MEAS_INTEGRAL_CMUL];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `beal_meas_integral_on beal_prof_log_haar
    (beal_band_set A) (q:real->real)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[BEAL_MEAS_INTEGRAL_SUBSET_LE; BEAL_PROF_LOG_HAAR_MEAS;
      BEAL_MEAS_AE_MONO; BEAL_PROF_LOG_HAAR_AE_POS;
        SUM_POS_LE; REAL_LE_MUL; BEAL_SEGRE_LOAD_NONNEG]] THEN
  SUBGOAL_THEN
   `beal_band_len A * c =
    beal_meas_integral_on beal_prof_log_haar (beal_band_set A) (\r. c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[BEAL_MEAS_INTEGRAL_CONST; BEAL_BAND_LOG_HAAR_REAL];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_MEAS_INTEGRAL_MONO_AE THEN
  REWRITE_TAC[BEAL_PROF_LOG_HAAR_MEAS; BEAL_MEAS_INTEGRABLE_CONST;
              BEAL_BAND_LOG_HAAR_LT_TOP] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_SUBSET THEN EXISTS_TAC `(:real)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV; BEAL_BAND_MEASURABLE_SET];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_MEAS_AE_OF_FORALL THEN X_GEN_TAC `r:real` THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:real` o check (is_forall o concl) o
    check (free_in `c:real` o concl)) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:idx` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(e:idx->real) j * beal_segre_load (J:idx->bool) h s j r` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[beal_segre_load; beal_segre_mesh_g; real_div; REAL_LE_RDIV_EQ;
      BEAL_BAND_MEM_POS];
    EXPAND_TAC "q" THEN
    MP_TAC(ISPECL
     [`{j:idx}`; `J:idx->bool`;
      `\j. (e:idx->real) j * beal_segre_load (J:idx->bool) h s j r`]
     SUM_SUBSET_SIMPLE) THEN
    ASM_SMT_TAC[SUM_SING; REAL_LE_MUL;
      BEAL_SEGRE_LOAD_NONNEG; BEAL_BAND_MEM_POS]]);;

type_invention_error := false;;
