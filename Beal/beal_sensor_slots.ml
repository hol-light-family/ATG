(* ========================================================================= *)
(* Successive bands for multiplexing: a sensor multiplexes successive        *)
(* dilates of a base band B, each shifted by the length of B in logarithmic  *)
(* frequency, and weights the slots by a truncated geometric law.            *)
(*                                                                           *)
(*   beal_sens_ratio B       the ratio of B (below one):                     *)
(*                           beal_band_lo B / beal_band_hi B                 *)
(*   beal_sens_band_at B j   the band in slot number j                       *)
(*   beal_sens_prob N B j    the truncated geometric law on the slots        *)
(*                           0, ..., N (the terminal slot gets the entire    *)
(*                           tail)                                           *)
(* Theorems: BEAL_SENS_RATIO_POS, _RATIO_LT, BEAL_SENS_BAND_AT_LO,           *)
(* _BAND_AT_HI, _BAND_AT_ZERO, BEAL_SENS_RATIO_SCALE, _BAND_AT_SCALE,        *)
(* _RATIO_BAND_AT, BEAL_SENS_PROB_POS, _PROB_ZERO, _PROB_SUCC,               *)
(* BEAL_SENS_SUM_PROB (the sum of the law over the slots is 1).              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A band is an element of the type beal_band of Beal/beal_band.ml.        *)
(*   Scaling by c is beal_band_scale B c with the hypothesis &0 < c in the   *)
(*   statements (in beal_sens_band_at the factor is the inverse of a power   *)
(*   of the ratio, which is positive).                                       *)
(* - A slot is a number j:num, and N is the first argument of                *)
(*   beal_sens_prob; the terminal slot is N. The sum over the slots is       *)
(*   sum {j | j < N + 1}.                                                    *)
(* - BEAL_SENS_PROB_POS and _PROB_SUCC hold for every j:num and              *)
(*   are stated without a hypothesis j <= N.                                 *)
(* Inputs: Beal/beal_band.ml (:beal_band, beal_band_lo, _hi, _scale,         *)
(* BEAL_BAND_POS, _LT, _HI_POS, _SCALE, _SCALE_ONE, _SCALE_SCALE).           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 16 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_band.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The ratio of a band and the band in slot number j.                        *)
(* ------------------------------------------------------------------------- *)

(* The ratio of a band, below one *)
let beal_sens_ratio = new_definition
 `beal_sens_ratio (B:beal_band) = beal_band_lo B / beal_band_hi B`;;

let BEAL_SENS_RATIO_POS = prove
 (`!B. &0 < beal_sens_ratio B`,
  ASM_SMT_TAC[beal_sens_ratio; REAL_LT_DIV; BEAL_BAND_POS; BEAL_BAND_HI_POS]);;

let BEAL_SENS_RATIO_LT = prove
 (`!B. beal_sens_ratio B < &1`,
  GEN_TAC THEN SIMP_TAC[beal_sens_ratio; REAL_LT_LDIV_EQ; BEAL_BAND_HI_POS;
    REAL_MUL_LID; BEAL_BAND_LT]);;

(* The band in slot number j *)
let beal_sens_band_at = new_definition
 `beal_sens_band_at (B:beal_band) (j:num) =
    beal_band_scale B (inv(beal_sens_ratio B pow j))`;;

let BEAL_SENS_BAND_AT_LO = prove
 (`!B j. beal_band_lo (beal_sens_band_at B j) =
         beal_band_lo B / beal_sens_ratio B pow j`,
  ASM_SMT_TAC[beal_sens_band_at; BEAL_BAND_SCALE; REAL_LT_INV_EQ; REAL_POW_LT;
    BEAL_SENS_RATIO_POS]);;

let BEAL_SENS_BAND_AT_HI = prove
 (`!B j. beal_band_hi (beal_sens_band_at B j) =
         beal_band_hi B / beal_sens_ratio B pow j`,
  ASM_SMT_TAC[beal_sens_band_at; BEAL_BAND_SCALE; REAL_LT_INV_EQ; REAL_POW_LT;
    BEAL_SENS_RATIO_POS]);;

let BEAL_SENS_BAND_AT_ZERO = prove
 (`!B. beal_sens_band_at B 0 = B`,
  REWRITE_TAC[beal_sens_band_at; real_pow; REAL_INV_1; BEAL_BAND_SCALE_ONE]);;

let BEAL_SENS_RATIO_SCALE = prove
 (`!B d. &0 < d ==> beal_sens_ratio (beal_band_scale B d) = beal_sens_ratio B`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_sens_ratio; BEAL_BAND_SCALE] THEN
  MP_TAC(SPEC `B:beal_band` BEAL_BAND_HI_POS) THEN
  UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD);;

let BEAL_SENS_BAND_AT_SCALE = prove
 (`!B d j. &0 < d
           ==> beal_sens_band_at (beal_band_scale B d) j =
               beal_band_scale (beal_sens_band_at B j) d`,
  ASM_SMT_TAC[beal_sens_band_at; BEAL_SENS_RATIO_SCALE; BEAL_BAND_SCALE_SCALE;
    REAL_LT_INV_EQ; REAL_POW_LT; BEAL_SENS_RATIO_POS]);;

let BEAL_SENS_RATIO_BAND_AT = prove
 (`!B j. beal_sens_ratio (beal_sens_band_at B j) = beal_sens_ratio B`,
  ASM_SMT_TAC[beal_sens_band_at; BEAL_SENS_RATIO_SCALE; REAL_LT_INV_EQ;
    REAL_POW_LT; BEAL_SENS_RATIO_POS]);;

(* ------------------------------------------------------------------------- *)
(* The truncated geometric law on the slots 0, ..., N.                       *)
(* ------------------------------------------------------------------------- *)

(* Truncated geometric law (the terminal slot gets the entire tail) *)
let beal_sens_prob = new_definition
 `beal_sens_prob (N:num) (B:beal_band) (j:num) =
    beal_sens_ratio B pow j *
    (if j = N then &1 else &1 - beal_sens_ratio B)`;;

let BEAL_SENS_PROB_POS = prove
 (`!N B j. &0 < beal_sens_prob N B j`,
  ASM_SMT_TAC[beal_sens_prob; REAL_LT_MUL; REAL_POW_LT; BEAL_SENS_RATIO_POS;
    BEAL_SENS_RATIO_LT]);;

let BEAL_SENS_PROB_ZERO = prove
 (`!N B. beal_sens_prob (N + 1) B 0 = &1 - beal_sens_ratio B`,
  REWRITE_TAC[beal_sens_prob; real_pow; REAL_MUL_LID;
              ARITH_RULE `~(0 = N + 1)`]);;

let BEAL_SENS_PROB_SUCC = prove
 (`!N B j. beal_sens_prob (N + 1) B (j + 1) =
           beal_sens_ratio B * beal_sens_prob N B j`,
  REWRITE_TAC[beal_sens_prob; GSYM ADD1; real_pow; SUC_INJ;
              REAL_MUL_ASSOC]);;

let BEAL_SENS_SUM_PROB = prove
 (`!B N. sum {j | j < N + 1} (\j. beal_sens_prob N B j) = &1`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; ARITH_RULE `j < 1 <=> j = 0`; SING_GSPEC;
                SUM_SING; beal_sens_prob; real_pow; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{j | j < SUC N + 1} = 0 INSERT IMAGE (\j. j + 1) {j | j < N + 1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN EQ_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `j - 1` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CLAUSES; FINITE_IMAGE; FINITE_NUMSEG_LT; IN_IMAGE;
    ARITH_RULE `~(0 = j + 1)`; SUM_IMAGE; EQ_ADD_RCANCEL; o_DEF; ADD1;
    BEAL_SENS_PROB_ZERO; BEAL_SENS_PROB_SUCC; SUM_LMUL] THEN REAL_ARITH_TAC);;

type_invention_error := false;;
