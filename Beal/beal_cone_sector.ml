(* ========================================================================= *)
(* Sectors (closed slope intervals of positive length) with their order and  *)
(* joins, the vertical line, temperatures and top temperatures, the slope    *)
(* measure and the sectorial mass, width, w and dot.                         *)
(*                                                                           *)
(*   :beal_sector                      the type of sectors                   *)
(*   beal_cone_sector_lo si, _hi si    the endpoints of si                   *)
(*   beal_cone_sector_mk l h           the sector with the endpoints l, h    *)
(*   beal_cone_sector_set si           the closed interval of si             *)
(*   beal_cone_sector_le si sj         the order of sectors (inclusion)      *)
(*   beal_cone_sector_sup si sj        the join                              *)
(*   beal_cone_sector_default          the sector from 0 to 1                *)
(*   beal_cone_up h                    the point (0,h) of the vertical line  *)
(*   beal_cone_temp s a                the temperature a$1 * s + a$2         *)
(*   beal_cone_top_temp S s            the top temperature: the supremum of  *)
(*                                     the temperatures of the points of S   *)
(*                                     (0 for the empty set)                 *)
(*   beal_cone_slope_density s         the density of the slope measure      *)
(*   beal_cone_slope_integrable X f    f is integrable on X against it       *)
(*   beal_cone_slope_integral X f      the integral of f over X against it   *)
(*   beal_cone_sector_mass si          the slope measure of si               *)
(*   beal_cone_sector_width si f       the integral of f over si             *)
(*   beal_cone_sector_w si S           the sectorial width of a finite set S *)
(*                                     of sites: the width of its top        *)
(*                                     temperature                           *)
(*   beal_cone_sector_dot si a         the width of the temperature of a     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The sectors are a new type whose elements are the pairs (lo,hi) of      *)
(*   reals with lo < hi, so no theorem needs a validity hypothesis, and      *)
(*   sectors are equal iff their endpoints are (BEAL_CONE_SECTOR_EXT).       *)
(*   beal_cone_sector_mk l h is meaningful for l < h (BEAL_CONE_SECTOR_MK).  *)
(* - The set of a sector, the order and the joins are constants with their   *)
(*   lemmas: beal_cone_sector_set, the partial order beal_cone_sector_le,    *)
(*   the join beal_cone_sector_sup.                                          *)
(* - The plane is real^2 with the components a$1 and a$2; a finite set of    *)
(*   sites is a set S:real^2->bool, FINITE in the theorems; nonempty is      *)
(*   ~(S = {}).                                                              *)
(* - The slope measure. The tree has no measures: the measure is given by    *)
(*   its density with respect to Lebesgue measure, 1 / (2 (1 + s^2)^(3/2)).  *)
(*   Integrals against it are real integrals of f * density; the integral of *)
(*   a function that is not integrable is 0. That the slope measure is the   *)
(*   image under g |-> g$1 / g$2 of the standard Gaussian of the plane with  *)
(*   density sqrt(2 pi) * g$2 (positive part; the density above is computed  *)
(*   by the substitution g$1 = s * g$2) is not needed by this file: it is    *)
(*   BEAL_CONE_SLOPE_VOL_GAUSSIAN of Beal/beal_cone_support_gaussian.ml,     *)
(*   from which Beal/beal_cone_geometry.ml proves                            *)
(*   BEAL_CONE_WIDTH_EQ_INTEGRAL_ADD.                                        *)
(* Inputs: Multivariate analysis (real_integral,                             *)
(* absolutely_real_integrable_on, real_interval) through                     *)
(* Beal/beal_prelude.ml.                                                     *)
(* On the proofs: the order and the joins come from the comparison of closed *)
(* intervals (SUBSET_REAL_INTERVAL) and BEAL_CONE_SECTOR_LT, and the laws of *)
(* beal_cone_up and beal_cone_temp are proved by components.                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 43 of the 46 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The type of sectors.                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_SECTOR_EXISTS = prove
 (`?p:real#real. FST p < SND p`,
  EXISTS_TAC `(&0:real,&1:real)` THEN REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let BEAL_CONE_SECTOR_TYBIJ = new_type_definition "beal_sector"
  ("beal_cone_sector_abs","beal_cone_sector_rep") BEAL_CONE_SECTOR_EXISTS;;

let beal_cone_sector_lo = new_definition
 `beal_cone_sector_lo (si:beal_sector) = FST(beal_cone_sector_rep si)`;;

let beal_cone_sector_hi = new_definition
 `beal_cone_sector_hi (si:beal_sector) = SND(beal_cone_sector_rep si)`;;

let beal_cone_sector_mk = new_definition
 `beal_cone_sector_mk (l:real) (h:real) = beal_cone_sector_abs(l,h)`;;

let BEAL_CONE_SECTOR_LT = prove
 (`!si. beal_cone_sector_lo si < beal_cone_sector_hi si`,
  ASM_SMT_TAC[beal_cone_sector_lo; beal_cone_sector_hi;
    BEAL_CONE_SECTOR_TYBIJ]);;

let BEAL_CONE_SECTOR_MK = prove
 (`!l h. l < h
         ==> beal_cone_sector_lo (beal_cone_sector_mk l h) = l /\
             beal_cone_sector_hi (beal_cone_sector_mk l h) = h`,
  ASM_SMT_TAC[beal_cone_sector_lo; beal_cone_sector_hi; beal_cone_sector_mk;
    BEAL_CONE_SECTOR_TYBIJ]);;

let BEAL_CONE_SECTOR_EXT = prove
 (`!si sj. si = sj <=>
         beal_cone_sector_lo si = beal_cone_sector_lo sj /\
         beal_cone_sector_hi si = beal_cone_sector_hi sj`,
  ASM_SMT_TAC[beal_cone_sector_lo; beal_cone_sector_hi;
    BEAL_CONE_SECTOR_TYBIJ]);;

(* A default sector *)
let beal_cone_sector_default = new_definition
 `beal_cone_sector_default = beal_cone_sector_mk (&0) (&1)`;;

(* ------------------------------------------------------------------------- *)
(* The set of a sector, the order, joins.                                    *)
(* ------------------------------------------------------------------------- *)

let beal_cone_sector_set = new_definition
 `beal_cone_sector_set (si:beal_sector) =
    real_interval[beal_cone_sector_lo si,beal_cone_sector_hi si]`;;

let BEAL_CONE_SECTOR_MEM_IFF = prove
 (`!si s. s IN beal_cone_sector_set si <=>
         beal_cone_sector_lo si <= s /\ s <= beal_cone_sector_hi si`,
  REWRITE_TAC[beal_cone_sector_set; IN_REAL_INTERVAL]);;

let beal_cone_sector_le = new_definition
 `beal_cone_sector_le (si:beal_sector) (sj:beal_sector) <=>
    beal_cone_sector_set si SUBSET beal_cone_sector_set sj`;;

let BEAL_CONE_SECTOR_LE_IFF = prove
 (`!si sj. beal_cone_sector_le si sj <=>
         beal_cone_sector_lo sj <= beal_cone_sector_lo si /\
         beal_cone_sector_hi si <= beal_cone_sector_hi sj`,
  ASM_SMT_TAC[beal_cone_sector_le; beal_cone_sector_set; SUBSET_REAL_INTERVAL;
    BEAL_CONE_SECTOR_LT]);;

(* The order is reflexive and transitive *)
let BEAL_CONE_SECTOR_LE_REFL = prove
 (`!si. beal_cone_sector_le si si`,
  REWRITE_TAC[beal_cone_sector_le; SUBSET_REFL]);;

let BEAL_CONE_SECTOR_LE_TRANS = prove
 (`!si sj sk. beal_cone_sector_le si sj /\ beal_cone_sector_le sj sk
           ==> beal_cone_sector_le si sk`,
  REWRITE_TAC[beal_cone_sector_le; SUBSET_TRANS]);;

let BEAL_CONE_SECTOR_LO_MEM = prove
 (`!si. beal_cone_sector_lo si IN beal_cone_sector_set si`,
  GEN_TAC THEN REWRITE_TAC[BEAL_CONE_SECTOR_MEM_IFF; REAL_LE_REFL] THEN
  MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC[BEAL_CONE_SECTOR_LT]);;

let BEAL_CONE_SECTOR_HI_MEM = prove
 (`!si. beal_cone_sector_hi si IN beal_cone_sector_set si`,
  GEN_TAC THEN REWRITE_TAC[BEAL_CONE_SECTOR_MEM_IFF; REAL_LE_REFL] THEN
  MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC[BEAL_CONE_SECTOR_LT]);;

(* Joins *)
let beal_cone_sector_sup = new_definition
 `beal_cone_sector_sup (si:beal_sector) (sj:beal_sector) =
    beal_cone_sector_mk
      (min (beal_cone_sector_lo si) (beal_cone_sector_lo sj))
      (max (beal_cone_sector_hi si) (beal_cone_sector_hi sj))`;;

let BEAL_CONE_SECTOR_LO_SUP = prove
 (`!si sj. beal_cone_sector_lo (beal_cone_sector_sup si sj) =
         min (beal_cone_sector_lo si) (beal_cone_sector_lo sj)`,
  ASM_SMT_TAC[beal_cone_sector_sup; BEAL_CONE_SECTOR_MK; BEAL_CONE_SECTOR_LT]);;

let BEAL_CONE_SECTOR_HI_SUP = prove
 (`!si sj. beal_cone_sector_hi (beal_cone_sector_sup si sj) =
         max (beal_cone_sector_hi si) (beal_cone_sector_hi sj)`,
  ASM_SMT_TAC[beal_cone_sector_sup; BEAL_CONE_SECTOR_MK; BEAL_CONE_SECTOR_LT]);;

let BEAL_CONE_SECTOR_LE_SUP_LEFT = prove
 (`!si sj. beal_cone_sector_le si (beal_cone_sector_sup si sj)`,
  ASM_SMT_TAC[BEAL_CONE_SECTOR_LE_IFF; BEAL_CONE_SECTOR_LO_SUP;
    BEAL_CONE_SECTOR_HI_SUP]);;

let BEAL_CONE_SECTOR_LE_SUP_RIGHT = prove
 (`!si sj. beal_cone_sector_le sj (beal_cone_sector_sup si sj)`,
  ASM_SMT_TAC[BEAL_CONE_SECTOR_LE_IFF; BEAL_CONE_SECTOR_LO_SUP;
    BEAL_CONE_SECTOR_HI_SUP]);;

(* ------------------------------------------------------------------------- *)
(* The vertical line and temperatures.                                       *)
(* ------------------------------------------------------------------------- *)

let beal_cone_up = new_definition
 `beal_cone_up (h:real) = (vector[&0; h]:real^2)`;;

let beal_cone_temp = new_definition
 `beal_cone_temp (s:real) (a:real^2) = a$1 * s + a$2`;;

let beal_cone_top_temp = new_definition
 `beal_cone_top_temp (S:real^2->bool) (s:real) =
    if S = {} then &0 else sup (IMAGE (beal_cone_temp s) S)`;;

(* ------------------------------------------------------------------------- *)
(* The slope measure, through its density.                                   *)
(* ------------------------------------------------------------------------- *)

let beal_cone_slope_density = new_definition
 `beal_cone_slope_density (s:real) =
    inv(&2 * (&1 + s pow 2) * sqrt(&1 + s pow 2))`;;

let beal_cone_slope_integrable = new_definition
 `beal_cone_slope_integrable (X:real->bool) (f:real->real) <=>
    (\s. f s * beal_cone_slope_density s) absolutely_real_integrable_on X`;;

let beal_cone_slope_integral = new_definition
 `beal_cone_slope_integral (X:real->bool) (f:real->real) =
    if beal_cone_slope_integrable X f
    then real_integral X (\s. f s * beal_cone_slope_density s)
    else &0`;;

(* The slope measure of a sector *)
let beal_cone_sector_mass = new_definition
 `beal_cone_sector_mass (si:beal_sector) =
    beal_cone_slope_integral (beal_cone_sector_set si) (\s. &1)`;;

let beal_cone_sector_width = new_definition
 `beal_cone_sector_width (si:beal_sector) (f:real->real) =
    beal_cone_slope_integral (beal_cone_sector_set si) f`;;

(* Sectorial width of a finite set of sites *)
let beal_cone_sector_w = new_definition
 `beal_cone_sector_w (si:beal_sector) (S:real^2->bool) =
    beal_cone_sector_width si (beal_cone_top_temp S)`;;

let beal_cone_sector_dot = new_definition
 `beal_cone_sector_dot (si:beal_sector) (a:real^2) =
    beal_cone_sector_width si (\s. beal_cone_temp s a)`;;

(* ------------------------------------------------------------------------- *)
(* The laws of the vertical line and of temperatures.                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_TEMP_UP = prove
 (`!s h. beal_cone_temp s (beal_cone_up h) = h`,
  REWRITE_TAC[beal_cone_temp; beal_cone_up; VECTOR_2] THEN REAL_ARITH_TAC);;

let BEAL_CONE_UP_ZERO = prove
 (`beal_cone_up (&0) = vec 0`,
  REWRITE_TAC[beal_cone_up; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
              VEC_COMPONENT]);;

let BEAL_CONE_UP_ADD = prove
 (`!h k. beal_cone_up (h + k) = beal_cone_up h + beal_cone_up k`,
  REWRITE_TAC[beal_cone_up; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
              VECTOR_ADD_COMPONENT] THEN
  REAL_ARITH_TAC);;

let BEAL_CONE_UP_NEG = prove
 (`!h. beal_cone_up (--h) = --(beal_cone_up h)`,
  ASM_SMT_TAC[beal_cone_up; CART_EQ; DIMINDEX_2; VECTOR_2;
    VECTOR_NEG_COMPONENT]);;

let BEAL_CONE_UP_SUB = prove
 (`!h k. beal_cone_up (h - k) = beal_cone_up h - beal_cone_up k`,
  ASM_SMT_TAC[beal_cone_up; CART_EQ; DIMINDEX_2; VECTOR_2;
    VECTOR_SUB_COMPONENT]);;

let BEAL_CONE_UP_MUL = prove
 (`!c h. beal_cone_up (c * h) = c % beal_cone_up h`,
  ASM_SMT_TAC[beal_cone_up; CART_EQ; DIMINDEX_2; VECTOR_2;
    VECTOR_MUL_COMPONENT]);;

let BEAL_CONE_TEMP_ZERO = prove
 (`!s. beal_cone_temp s (vec 0) = &0`,
  REWRITE_TAC[beal_cone_temp; VEC_COMPONENT] THEN REAL_ARITH_TAC);;

let BEAL_CONE_TEMP_ADD = prove
 (`!s a b. beal_cone_temp s (a + b) = beal_cone_temp s a + beal_cone_temp s b`,
  REWRITE_TAC[beal_cone_temp; VECTOR_ADD_COMPONENT] THEN REAL_ARITH_TAC);;

let BEAL_CONE_TEMP_NEG = prove
 (`!s a. beal_cone_temp s (--a) = --(beal_cone_temp s a)`,
  REWRITE_TAC[beal_cone_temp; VECTOR_NEG_COMPONENT] THEN REAL_ARITH_TAC);;

let BEAL_CONE_TEMP_SUB = prove
 (`!s a b. beal_cone_temp s (a - b) = beal_cone_temp s a - beal_cone_temp s b`,
  REWRITE_TAC[beal_cone_temp; VECTOR_SUB_COMPONENT] THEN REAL_ARITH_TAC);;

let BEAL_CONE_TEMP_SMUL = prove
 (`!s c a. beal_cone_temp s (c % a) = c * beal_cone_temp s a`,
  REWRITE_TAC[beal_cone_temp; VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC);;

type_invention_error := false;;
