(* ========================================================================= *)
(* Angles: the sectors about a bilinear gate. All slopes lie in [-1,1]; the  *)
(* left, right and middle sectors have the same mass omega = eta^2 / 100;    *)
(* collisions taking a left and a right direction to a middle one use almost *)
(* equal shares; a slightly larger middle sector (wide) contains the         *)
(* symmetric means strictly.                                                 *)
(*                                                                           *)
(*   :beal_angle                       the type of angles                    *)
(*   beal_angle_valid (eta,om,sall,sleft,sright,smid,swide)                  *)
(*                                     the eighteen conditions on the data   *)
(*   beal_angle_eta g, beal_angle_omega g       the numbers eta and omega    *)
(*   beal_angle_all g, _left g, _right g, _mid g, _wide g                    *)
(*                                     the five sectors                      *)
(*   beal_angle_mk eta om sall sleft sright smid swide                       *)
(*                                     the angle with these data             *)
(*   beal_angle_side g b               the right sector if b, else the left  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - beal_angle is a new type, so that no statement about an angle needs a   *)
(*   validity hypothesis. Its elements are the 7-tuples                      *)
(*   (eta,omega,all,left,right,mid,wide) with beal_angle_valid.              *)
(* - THE EXISTENCE OF AN ANGLE IS A THEOREM WITH CONTENT, not a triviality   *)
(*   as for sectors and bands. So the representing predicate of the type is  *)
(*       \t. (?u. beal_angle_valid u) ==> beal_angle_valid t                 *)
(*   which is inhabited by pure logic (BEAL_ANGLE_EXISTS), and which is the  *)
(*   set of the valid tuples as soon as one valid tuple exists. That one     *)
(*   exists is BEAL_ANGLE_EXISTS_RAW of the support file                     *)
(*   Beal/beal_angle_support_exists.ml (the construction on raw data). From  *)
(*   it this file proves BEAL_ANGLE_VALID_EXISTS, BEAL_ANGLE_VALID (every    *)
(*   element of the type is valid) and from that each of the eighteen        *)
(*   conditions as a theorem without hypothesis (BEAL_ANGLE_POS ...          *)
(*   BEAL_ANGLE_RADII_WIDE); behind them are BEAL_ANGLE_INTERVAL and         *)
(*   BEAL_ANGLE_SHARE (and BEAL_ANGLE_ABS_ERROR for the first) of the        *)
(*   support file.                                                           *)
(* - beal_angle_mk is meaningful for valid data (BEAL_ANGLE_MK, which does   *)
(*   not use the existence); otherwise it is an unspecified angle.           *)
(* - Sectors are beal_sector with beal_cone_sector_le, _lo, _hi, _mass,      *)
(*   _set.                                                                   *)
(* Inputs: Beal/beal_cone_sector.ml; Beal/beal_angle_support_exists.ml       *)
(* (BEAL_ANGLE_EXISTS_RAW). BEAL_ANGLE_LEFT_LT_MID and _MID_LT_RIGHT use     *)
(* BEAL_CONE_SECTOR_LE_IFF of the sector file.                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 43 of the 44 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_sector.ml";;
needs "Beal/beal_angle_support_exists.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The eighteen conditions on the data of an angle.                          *)
(* ------------------------------------------------------------------------- *)

let beal_angle_valid = new_definition
 `beal_angle_valid (eta:real,om:real,sall:beal_sector,sleft:beal_sector,
                   sright:beal_sector,smid:beal_sector,swide:beal_sector) <=>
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
                                (&1 + eta) / &2 * r])`;;

(* ------------------------------------------------------------------------- *)
(* The type of angles.                                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_ANGLE_EXISTS = prove
 (`?t. (?u. beal_angle_valid u) ==> beal_angle_valid t`,
  MESON_TAC[]);;

let BEAL_ANGLE_TYBIJ = new_type_definition "beal_angle"
  ("beal_angle_abs","beal_angle_rep") BEAL_ANGLE_EXISTS;;

let beal_angle_eta = new_definition
 `beal_angle_eta (g:beal_angle) = FST(beal_angle_rep g)`;;

let beal_angle_omega = new_definition
 `beal_angle_omega (g:beal_angle) = FST(SND(beal_angle_rep g))`;;

let beal_angle_all = new_definition
 `beal_angle_all (g:beal_angle) = FST(SND(SND(beal_angle_rep g)))`;;

let beal_angle_left = new_definition
 `beal_angle_left (g:beal_angle) = FST(SND(SND(SND(beal_angle_rep g))))`;;

let beal_angle_right = new_definition
 `beal_angle_right (g:beal_angle) =
    FST(SND(SND(SND(SND(beal_angle_rep g)))))`;;

let beal_angle_mid = new_definition
 `beal_angle_mid (g:beal_angle) =
    FST(SND(SND(SND(SND(SND(beal_angle_rep g))))))`;;

let beal_angle_wide = new_definition
 `beal_angle_wide (g:beal_angle) =
    SND(SND(SND(SND(SND(SND(beal_angle_rep g))))))`;;

let beal_angle_mk = new_definition
 `beal_angle_mk (eta:real) (om:real) (sall:beal_sector) (sleft:beal_sector)
               (sright:beal_sector) (smid:beal_sector) (swide:beal_sector) =
    beal_angle_abs (eta,om,sall,sleft,sright,smid,swide)`;;

(* The constructor (does not use the existence of an angle) *)
let BEAL_ANGLE_MK = prove
 (`!eta om sall sleft sright smid swide.
        beal_angle_valid (eta,om,sall,sleft,sright,smid,swide)
        ==> beal_angle_eta
              (beal_angle_mk eta om sall sleft sright smid swide) = eta /\
            beal_angle_omega
              (beal_angle_mk eta om sall sleft sright smid swide) = om /\
            beal_angle_all
              (beal_angle_mk eta om sall sleft sright smid swide) = sall /\
            beal_angle_left
              (beal_angle_mk eta om sall sleft sright smid swide) = sleft /\
            beal_angle_right
              (beal_angle_mk eta om sall sleft sright smid swide) = sright /\
            beal_angle_mid
              (beal_angle_mk eta om sall sleft sright smid swide) = smid /\
            beal_angle_wide
              (beal_angle_mk eta om sall sleft sright smid swide) = swide`,
  ASM_SMT_TAC[beal_angle_eta; beal_angle_omega; beal_angle_all;
    beal_angle_left; beal_angle_right; beal_angle_mid; beal_angle_wide;
    beal_angle_mk; BEAL_ANGLE_TYBIJ]);;

(* ------------------------------------------------------------------------- *)
(* Every element of the type is valid: from the existence of one valid       *)
(* tuple, BEAL_ANGLE_EXISTS_RAW (in the support file).                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_ANGLE_VALID_EXISTS = prove
 (`!eta. &0 < eta /\ eta <= &1 / &10
         ==> ?om sall sleft sright smid swide.
                beal_angle_valid (eta,om,sall,sleft,sright,smid,swide)`,
  REWRITE_TAC[beal_angle_valid] THEN ACCEPT_TAC BEAL_ANGLE_EXISTS_RAW);;

let BEAL_ANGLE_VALID = prove
 (`!g. beal_angle_valid
         (beal_angle_eta g,beal_angle_omega g,beal_angle_all g,
          beal_angle_left g,beal_angle_right g,beal_angle_mid g,
          beal_angle_wide g)`,
  ASM_SMT_TAC[beal_angle_eta; beal_angle_omega; beal_angle_all;
    beal_angle_left; beal_angle_right; beal_angle_mid; beal_angle_wide;
      BEAL_ANGLE_TYBIJ; BEAL_ANGLE_VALID_EXISTS]);;

(* The tactic that proves one of the conditions from BEAL_ANGLE_VALID *)
let BEAL_ANGLE_FIELD_TAC =
  GEN_TAC THEN MP_TAC(SPEC `g:beal_angle` BEAL_ANGLE_VALID) THEN
  REWRITE_TAC[beal_angle_valid] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]);;

(* ------------------------------------------------------------------------- *)
(* The eighteen conditions, for every angle.                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_ANGLE_POS = prove
 (`!g. &0 < beal_angle_eta g`,
  BEAL_ANGLE_FIELD_TAC);;

let BEAL_ANGLE_SMALL = prove
 (`!g. beal_angle_eta g <= &1 / &10`,
  BEAL_ANGLE_FIELD_TAC);;

let BEAL_ANGLE_OMEGA_EQ = prove
 (`!g. beal_angle_omega g = beal_angle_eta g pow 2 / &100`,
  BEAL_ANGLE_FIELD_TAC);;

let BEAL_ANGLE_LEFT_LE = prove
 (`!g. beal_cone_sector_le (beal_angle_left g) (beal_angle_all g)`,
  BEAL_ANGLE_FIELD_TAC);;

let BEAL_ANGLE_RIGHT_LE = prove
 (`!g. beal_cone_sector_le (beal_angle_right g) (beal_angle_all g)`,
  BEAL_ANGLE_FIELD_TAC);;

let BEAL_ANGLE_MID_LE_WIDE = prove
 (`!g. beal_cone_sector_le (beal_angle_mid g) (beal_angle_wide g)`,
  BEAL_ANGLE_FIELD_TAC);;

let BEAL_ANGLE_WIDE_LE = prove
 (`!g. beal_cone_sector_le (beal_angle_wide g) (beal_angle_all g)`,
  BEAL_ANGLE_FIELD_TAC);;

let BEAL_ANGLE_ALL_LO = prove
 (`!g. -- &1 <= beal_cone_sector_lo (beal_angle_all g)`,
  BEAL_ANGLE_FIELD_TAC);;

let BEAL_ANGLE_ALL_HI = prove
 (`!g. beal_cone_sector_hi (beal_angle_all g) <= &1`,
  BEAL_ANGLE_FIELD_TAC);;

let BEAL_ANGLE_LEFT_LT_WIDE = prove
 (`!g. beal_cone_sector_hi (beal_angle_left g) <
       beal_cone_sector_lo (beal_angle_wide g)`,
  BEAL_ANGLE_FIELD_TAC);;

let BEAL_ANGLE_WIDE_LT_RIGHT = prove
 (`!g. beal_cone_sector_hi (beal_angle_wide g) <
       beal_cone_sector_lo (beal_angle_right g)`,
  BEAL_ANGLE_FIELD_TAC);;

let BEAL_ANGLE_MASS_LEFT = prove
 (`!g. beal_cone_sector_mass (beal_angle_left g) = beal_angle_omega g`,
  BEAL_ANGLE_FIELD_TAC);;

let BEAL_ANGLE_MASS_RIGHT = prove
 (`!g. beal_cone_sector_mass (beal_angle_right g) = beal_angle_omega g`,
  BEAL_ANGLE_FIELD_TAC);;

let BEAL_ANGLE_MASS_MID = prove
 (`!g. beal_cone_sector_mass (beal_angle_mid g) = beal_angle_omega g`,
  BEAL_ANGLE_FIELD_TAC);;

let BEAL_ANGLE_MASS_WIDE_LE = prove
 (`!g. beal_cone_sector_mass (beal_angle_wide g) <=
       (&1 + beal_angle_eta g) * beal_angle_omega g`,
  BEAL_ANGLE_FIELD_TAC);;

let BEAL_ANGLE_MEAN_LO = prove
 (`!g. beal_cone_sector_lo (beal_angle_wide g) <
       (beal_cone_sector_lo (beal_angle_left g) +
        beal_cone_sector_lo (beal_angle_right g)) / &2`,
  BEAL_ANGLE_FIELD_TAC);;

let BEAL_ANGLE_MEAN_HI = prove
 (`!g. (beal_cone_sector_hi (beal_angle_left g) +
        beal_cone_sector_hi (beal_angle_right g)) / &2 <
       beal_cone_sector_hi (beal_angle_wide g)`,
  BEAL_ANGLE_FIELD_TAC);;

let BEAL_ANGLE_RADII_WIDE = prove
 (`!g x y z r1 r2 r.
        x IN beal_cone_sector_set (beal_angle_left g) /\
        y IN beal_cone_sector_set (beal_angle_right g) /\
        z IN beal_cone_sector_set (beal_angle_wide g) /\
        &0 <= r /\ r1 + r2 = r /\ r1 * x + r2 * y = r * z
        ==> r1 IN real_interval[(&1 - beal_angle_eta g) / &2 * r,
                                (&1 + beal_angle_eta g) / &2 * r] /\
            r2 IN real_interval[(&1 - beal_angle_eta g) / &2 * r,
                                (&1 + beal_angle_eta g) / &2 * r]`,
  BEAL_ANGLE_FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* Consequences: omega is positive, the middle sector, the sector of a side. *)
(* ------------------------------------------------------------------------- *)

let BEAL_ANGLE_OMEGA_POS = prove
 (`!g. &0 < beal_angle_omega g`,
  ASM_SMT_TAC[BEAL_ANGLE_OMEGA_EQ; REAL_POW_LT; BEAL_ANGLE_POS]);;

let BEAL_ANGLE_MID_LE = prove
 (`!g. beal_cone_sector_le (beal_angle_mid g) (beal_angle_all g)`,
  ASM_SMT_TAC[BEAL_ANGLE_MID_LE_WIDE; BEAL_ANGLE_WIDE_LE;
    beal_cone_sector_le]);;

let BEAL_ANGLE_LEFT_LT_MID = prove
 (`!g. beal_cone_sector_hi (beal_angle_left g) <
       beal_cone_sector_lo (beal_angle_mid g)`,
  ASM_SMT_TAC[BEAL_ANGLE_MID_LE_WIDE; BEAL_ANGLE_LEFT_LT_WIDE;
    BEAL_CONE_SECTOR_LE_IFF]);;

let BEAL_ANGLE_MID_LT_RIGHT = prove
 (`!g. beal_cone_sector_hi (beal_angle_mid g) <
       beal_cone_sector_lo (beal_angle_right g)`,
  ASM_SMT_TAC[BEAL_ANGLE_MID_LE_WIDE; BEAL_ANGLE_WIDE_LT_RIGHT;
    BEAL_CONE_SECTOR_LE_IFF]);;

let BEAL_ANGLE_LEFT_LT_RIGHT = prove
 (`!g. beal_cone_sector_hi (beal_angle_left g) <
       beal_cone_sector_lo (beal_angle_right g)`,
  ASM_SMT_TAC[BEAL_ANGLE_LEFT_LT_MID; BEAL_ANGLE_MID_LT_RIGHT;
    BEAL_CONE_SECTOR_LT]);;

let BEAL_ANGLE_RADII = prove
 (`!g x y z r1 r2 r.
        x IN beal_cone_sector_set (beal_angle_left g) /\
        y IN beal_cone_sector_set (beal_angle_right g) /\
        z IN beal_cone_sector_set (beal_angle_mid g) /\
        &0 <= r /\ r1 + r2 = r /\ r1 * x + r2 * y = r * z
        ==> r1 IN real_interval[(&1 - beal_angle_eta g) / &2 * r,
                                (&1 + beal_angle_eta g) / &2 * r] /\
            r2 IN real_interval[(&1 - beal_angle_eta g) / &2 * r,
                                (&1 + beal_angle_eta g) / &2 * r]`,
  ASM_SMT_TAC[BEAL_ANGLE_RADII_WIDE; BEAL_ANGLE_MID_LE_WIDE;
    beal_cone_sector_le]);;

(* The sector of a side: inputs numbered zero (false) and one (true) *)
let beal_angle_side = new_definition
 `beal_angle_side (g:beal_angle) (b:bool) =
    if b then beal_angle_right g else beal_angle_left g`;;

let BEAL_ANGLE_SIDE_FALSE = prove
 (`!g. beal_angle_side g F = beal_angle_left g`,
  REWRITE_TAC[beal_angle_side]);;

let BEAL_ANGLE_SIDE_TRUE = prove
 (`!g. beal_angle_side g T = beal_angle_right g`,
  REWRITE_TAC[beal_angle_side]);;

let BEAL_ANGLE_SIDE_LE = prove
 (`!g b. beal_cone_sector_le (beal_angle_side g b) (beal_angle_all g)`,
  ASM_SMT_TAC[beal_angle_side; BEAL_ANGLE_LEFT_LE; BEAL_ANGLE_RIGHT_LE]);;

let BEAL_ANGLE_MASS_SIDE = prove
 (`!g b. beal_cone_sector_mass (beal_angle_side g b) = beal_angle_omega g`,
  ASM_SMT_TAC[beal_angle_side; BEAL_ANGLE_MASS_LEFT; BEAL_ANGLE_MASS_RIGHT]);;

type_invention_error := false;;
