(* ========================================================================= *)
(* Bands (half-open intervals [lo,hi) of positive reals, 0 < lo < hi) with   *)
(* their order, the logarithmic length len, the reciprocal width and         *)
(* scaling.                                                                  *)
(*                                                                           *)
(*   :beal_band                        the type of bands                     *)
(*   beal_band_lo bi, beal_band_hi bi  the endpoints lo, hi                  *)
(*   beal_band_mk l h                  the band [l,h)                        *)
(*   beal_band_set bi                  the set {r | lo <= r /\ r < hi}       *)
(*   beal_band_le bi bj                the order: inclusion of the sets      *)
(*   beal_band_len bi                  log(hi / lo)                          *)
(*   beal_band_width bi                1 / lo - 1 / hi                       *)
(*   beal_band_scale bi c              the band [c * lo,c * hi)              *)
(*                                                                           *)
(* Encoding (as Beal/beal_cone_sector.ml).                                   *)
(* - beal_band is a new type whose elements are the pairs (lo,hi) of reals   *)
(*   with 0 < lo < hi (BEAL_BAND_POS, BEAL_BAND_LT), so no theorem needs a   *)
(*   validity hypothesis, and bands are equal iff their endpoints are        *)
(*   (BEAL_BAND_EXT). beal_band_mk l h is meaningful for 0 < l < h           *)
(*   (BEAL_BAND_MK); for other arguments it is an unspecified band.          *)
(* - The set of a band is beal_band_set (HOL has no constant for half-open   *)
(*   intervals), the partial order (inclusion of the sets) is beal_band_le   *)
(*   with BEAL_BAND_LE_REFL.                                                 *)
(* - beal_band_scale bi c is defined for every real c; every statement about *)
(*   it has the hypothesis &0 < c (for c <= 0 it is an unspecified band),    *)
(*   but BEAL_BAND_SCALE_ONE needs none. BEAL_BAND_SCALE is                  *)
(*   BEAL_BAND_LO_SCALE and BEAL_BAND_HI_SCALE in one statement, for         *)
(*   rewriting.                                                              *)
(* - Bands are named bi, bj (I is the identity constant of HOL).             *)
(* - log is the HOL logarithm: in len and in BEAL_BAND_LEN_EQ its arguments  *)
(*   are positive (hi / lo, hi, lo), so no junk value occurs.                *)
(* Inputs: the real analysis of the prelude (log, exp) only.                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 33 of the 39 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The type of bands.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_BAND_EXISTS = prove
 (`?b:real#real. &0 < FST b /\ FST b < SND b`,
  EXISTS_TAC `(&1:real,&2:real)` THEN REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let BEAL_BAND_TYBIJ = new_type_definition "beal_band"
  ("beal_band_abs","beal_band_rep") BEAL_BAND_EXISTS;;

let beal_band_lo = new_definition
 `beal_band_lo (b:beal_band) = FST(beal_band_rep b)`;;

let beal_band_hi = new_definition
 `beal_band_hi (b:beal_band) = SND(beal_band_rep b)`;;

let beal_band_mk = new_definition
 `beal_band_mk (l:real) (h:real) = beal_band_abs(l,h)`;;

let BEAL_BAND_POS = prove
 (`!bi. &0 < beal_band_lo bi`,
  ASM_SMT_TAC[beal_band_lo; BEAL_BAND_TYBIJ]);;

let BEAL_BAND_LT = prove
 (`!bi. beal_band_lo bi < beal_band_hi bi`,
  ASM_SMT_TAC[beal_band_lo; beal_band_hi; BEAL_BAND_TYBIJ]);;

(* The constructor *)
let BEAL_BAND_MK = prove
 (`!l h. &0 < l /\ l < h
         ==> beal_band_lo(beal_band_mk l h) = l /\
             beal_band_hi(beal_band_mk l h) = h`,
  ASM_SMT_TAC[beal_band_lo; beal_band_hi; beal_band_mk; BEAL_BAND_TYBIJ]);;

let BEAL_BAND_EXT = prove
 (`!bi bj. bi = bj <=>
           beal_band_lo bi = beal_band_lo bj /\
           beal_band_hi bi = beal_band_hi bj`,
  ASM_SMT_TAC[beal_band_lo; beal_band_hi; BEAL_BAND_TYBIJ]);;

(* ------------------------------------------------------------------------- *)
(* The set of a band and the order.                                          *)
(* ------------------------------------------------------------------------- *)

(* The set of a band: the half-open interval [lo,hi) *)
let beal_band_set = new_definition
 `beal_band_set (b:beal_band) =
    {r | beal_band_lo b <= r /\ r < beal_band_hi b}`;;

let BEAL_BAND_MEM_IFF = prove
 (`!bi r. r IN beal_band_set bi <=>
          beal_band_lo bi <= r /\ r < beal_band_hi bi`,
  REWRITE_TAC[beal_band_set; IN_ELIM_THM]);;

(* The order of bands: inclusion of the sets *)
let beal_band_le = new_definition
 `beal_band_le (bi:beal_band) (bj:beal_band) <=>
    beal_band_set bi SUBSET beal_band_set bj`;;

let BEAL_BAND_LE_IFF = prove
 (`!bi bj. beal_band_le bi bj <=>
           beal_band_lo bj <= beal_band_lo bi /\
           beal_band_hi bi <= beal_band_hi bj`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_band_le; SUBSET; BEAL_BAND_MEM_IFF] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `beal_band_lo bi`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `(max (beal_band_lo bi) (beal_band_hi bj) + beal_band_hi bi) / &2`) THEN
    MP_TAC(SPEC_ALL BEAL_BAND_LT) THEN
    MP_TAC(SPEC `bj:beal_band` BEAL_BAND_LT) THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC]);;

(* The order of bands is reflexive *)
let BEAL_BAND_LE_REFL = prove
 (`!bi. beal_band_le bi bi`,
  REWRITE_TAC[beal_band_le; SUBSET_REFL]);;

let BEAL_BAND_LO_MEM = prove
 (`!bi. beal_band_lo bi IN beal_band_set bi`,
  REWRITE_TAC[BEAL_BAND_MEM_IFF; REAL_LE_REFL; BEAL_BAND_LT]);;

let BEAL_BAND_HI_POS = prove
 (`!bi. &0 < beal_band_hi bi`,
  ASM_SMT_TAC[BEAL_BAND_POS; BEAL_BAND_LT]);;

let BEAL_BAND_MEM_POS = prove
 (`!bi r. r IN beal_band_set bi ==> &0 < r`,
  ASM_SMT_TAC[BEAL_BAND_MEM_IFF; BEAL_BAND_POS]);;

(* ------------------------------------------------------------------------- *)
(* Length in logarithmic frequency and width in reciprocal frequency.        *)
(* ------------------------------------------------------------------------- *)

let beal_band_len = new_definition
 `beal_band_len (b:beal_band) = log(beal_band_hi b / beal_band_lo b)`;;

let BEAL_BAND_LEN_POS = prove
 (`!bi. &0 < beal_band_len bi`,
  ASM_SMT_TAC[beal_band_len; LOG_POS_LT; BEAL_BAND_POS; BEAL_BAND_LT;
    REAL_LT_RDIV_EQ]);;

let BEAL_BAND_LEN_EQ = prove
 (`!bi. beal_band_len bi = log(beal_band_hi bi) - log(beal_band_lo bi)`,
  ASM_SMT_TAC[beal_band_len; LOG_DIV; BEAL_BAND_POS; BEAL_BAND_HI_POS]);;

let BEAL_BAND_EXP_LEN = prove
 (`!bi. exp(beal_band_len bi) = beal_band_hi bi / beal_band_lo bi`,
  ASM_SMT_TAC[beal_band_len; EXP_LOG; REAL_LT_DIV; BEAL_BAND_POS;
    BEAL_BAND_HI_POS]);;

let beal_band_width = new_definition
 `beal_band_width (b:beal_band) = &1 / beal_band_lo b - &1 / beal_band_hi b`;;

let BEAL_BAND_WIDTH_POS = prove
 (`!bi. &0 < beal_band_width bi`,
  ASM_SMT_TAC[beal_band_width; real_div; REAL_MUL_LID; REAL_SUB_LT;
    REAL_LT_INV2; BEAL_BAND_POS; BEAL_BAND_LT]);;

(* ------------------------------------------------------------------------- *)
(* Scaling.                                                                  *)
(* ------------------------------------------------------------------------- *)

let beal_band_scale = new_definition
 `beal_band_scale (b:beal_band) (c:real) =
    beal_band_mk (c * beal_band_lo b) (c * beal_band_hi b)`;;

let BEAL_BAND_SCALE = prove
 (`!bi c. &0 < c
          ==> beal_band_lo(beal_band_scale bi c) = c * beal_band_lo bi /\
              beal_band_hi(beal_band_scale bi c) = c * beal_band_hi bi`,
  ASM_SMT_TAC[beal_band_scale; BEAL_BAND_MK; REAL_LT_MUL; BEAL_BAND_POS;
    REAL_LT_LMUL_EQ; BEAL_BAND_LT]);;

let BEAL_BAND_LO_SCALE = prove
 (`!bi c. &0 < c
          ==> beal_band_lo(beal_band_scale bi c) = c * beal_band_lo bi`,
  SIMP_TAC[BEAL_BAND_SCALE]);;

let BEAL_BAND_HI_SCALE = prove
 (`!bi c. &0 < c
          ==> beal_band_hi(beal_band_scale bi c) = c * beal_band_hi bi`,
  SIMP_TAC[BEAL_BAND_SCALE]);;

let BEAL_BAND_MEM_SCALE = prove
 (`!bi c r. &0 < c
            ==> (r IN beal_band_set(beal_band_scale bi c) <=>
                 r / c IN beal_band_set bi)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_BAND_MEM_IFF; BEAL_BAND_SCALE; REAL_LE_RDIV_EQ;
    REAL_LT_LDIV_EQ; REAL_MUL_SYM]);;

let BEAL_BAND_MUL_MEM_SCALE = prove
 (`!bi c r. &0 < c
            ==> (c * r IN beal_band_set(beal_band_scale bi c) <=>
                 r IN beal_band_set bi)`,
  ASM_SMT_TAC[BEAL_BAND_MEM_IFF; BEAL_BAND_SCALE; REAL_LE_LMUL_EQ;
    REAL_LT_LMUL_EQ]);;

let BEAL_BAND_LEN_SCALE = prove
 (`!bi c. &0 < c ==> beal_band_len(beal_band_scale bi c) = beal_band_len bi`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_band_len; BEAL_BAND_SCALE] THEN
  AP_TERM_TAC THEN
  UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD);;

let BEAL_BAND_WIDTH_SCALE = prove
 (`!bi c. &0 < c
          ==> beal_band_width(beal_band_scale bi c) = beal_band_width bi / c`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_band_width; BEAL_BAND_SCALE] THEN
  UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD);;

let BEAL_BAND_SCALE_ONE = prove
 (`!bi. beal_band_scale bi (&1) = bi`,
  ASM_SMT_TAC[BEAL_BAND_EXT; BEAL_BAND_SCALE]);;

let BEAL_BAND_SCALE_SCALE = prove
 (`!bi c d. &0 < c /\ &0 < d
            ==> beal_band_scale (beal_band_scale bi c) d =
                beal_band_scale bi (d * c)`,
  ASM_SMT_TAC[BEAL_BAND_EXT; BEAL_BAND_SCALE; REAL_LT_MUL]);;

type_invention_error := false;;
