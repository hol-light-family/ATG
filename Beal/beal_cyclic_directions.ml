(* ========================================================================= *)
(* Beal's conjecture, the bridge, second half: the target rows. For every    *)
(* n-th root x of +-1 there are a flag and a content M with row w x = M      *)
(* (first row of the flag), the penalty of the flag being the weight of the  *)
(* direction (BEAL_CYCLIC_SHAPE_EXISTS_TARGET); near such a root a point z   *)
(* has a target row at distance governed by BEAL_CYCLIC_SHAPE_NEAREST        *)
(* (BEAL_CYCLIC_SHAPE_EXISTS_NEAR_TARGET).                                   *)
(*                                                                           *)
(*   beal_cyclic_shape_content p f mm r dl                                   *)
(*                     the jet bounds of a content mm and of its square      *)
(*   beal_cyclic_shape_target_row s p f w x b fl mm                          *)
(*                     the flag fl and the content mm are a target row for x *)
(*   beal_cyclic_shape_has_target s p f w x b                                *)
(*                     x has a target row                                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The numbers are algebraic numbers measured by f, beal_pabs p f          *)
(*   (Beal/beal_cyclic_jets.ml). The first row of the flag fl is             *)
(*   beal_spectral_flag_alpha fl (Beal/beal_spectral.ml), its two entries    *)
(*   cast to complex numbers by Cx(real_of_int ..). The content M is mm; the *)
(*   direction is b:bool (T: the short direction, beal_cyclic_shape_eps b =  *)
(*   1).                                                                     *)
(* - beal_cyclic_shape_content and beal_cyclic_shape_target_row are          *)
(*   conjunctions. They depend on the prime and the absolute value, hence    *)
(*   the arguments p f.                                                      *)
(* - No typing hypotheses on w, x, z, mm: beal_cyclic_shape_content contains *)
(*   that mm is algebraic (beal_jexact); x is algebraic as a root of +-1; a  *)
(*   root w of the shape is algebraic; in BEAL_CYCLIC_SHAPE_LONG_HEX nothing *)
(*   is used of w (the statement holds for every complex w).                 *)
(*                                                                           *)
(* The proofs.                                                               *)
(* - beal_cyclic_shape_has_target is produced four times                     *)
(*   (BEAL_CYCLIC_SHAPE_HAS_TARGET_STEP, BEAL_CYCLIC_SHAPE_SHORT, _LONG_HEX, *)
(*   _LONG_SQUARE) through BEAL_CYCLIC_DIRECTIONS_TARGET_BARE (a target row  *)
(*   from an explicit integer matrix of determinant 1 and its conditions).   *)
(* - BEAL_CYCLIC_SHAPE_HAS_TARGET_STEP: the two algebraic identities are     *)
(*   BEAL_CYCLIC_DIRECTIONS_STEP_ALG; the new flag is written with its two   *)
(*   rows.                                                                   *)
(* - BEAL_CYCLIC_SHAPE_SHORT, _LONG_HEX, _LONG_SQUARE: the values of delta   *)
(*   and the logarithms of 4/3 and 12 are BEAL_CYCLIC_DIRECTIONS_DELTA and   *)
(*   BEAL_CYCLIC_DIRECTIONS_LOGS.                                            *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_local_nearest.ml (BEAL_CYCLIC_SHAPE_NEAREST,     *)
(* BEAL_CYCLIC_SHAPE_ROOT_ROTATE_POW), Beal/beal_cyclic_local_witness.ml     *)
(* (beal_cyclic_shape_bare), Beal/beal_cyclic_local_root.ml (the jets of     *)
(* beal_cyclic_shape_det s w; beal_cyclic_shape_vel, beal_cyclic_shape_det), *)
(* Beal/beal_cyclic_local_bridge.ml (beal_cyclic_shape_penalty).             *)
(* Priority: num (every binder is annotated).                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cyclic_local_nearest.ml";;
needs "Beal/beal_cyclic_local_witness.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* The content: the square of the content has good jet bounds even at a      *)
(* square long flag at p = 2                                                 *)
let beal_cyclic_shape_content = new_definition
 `beal_cyclic_shape_content (p:num) (f:complex->real) (mm:complex)
                            (r:real) (dl:real) <=>
        beal_jexact p f mm r (&2 * r - dl - &1) /\
        beal_jexact p f (mm pow 2) (&2 * r) (&2 * r - &1)`;;

let BEAL_CYCLIC_SHAPE_CONTENT_OF_LOSS = prove
 (`!(p:num) (f:complex->real) (mm:complex) (r:real) (dl:real).
        beal_pabs p f /\ beal_jexact p f mm r (r - &1) /\ r <= dl
        ==> beal_cyclic_shape_content p f mm r dl`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cyclic_shape_content] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JEXACT_MONO THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[BEAL_JEXACT_POW_LOSS]]);;

let BEAL_CYCLIC_SHAPE_CONTENT_ROTATE = prove
 (`!(p:num) (f:complex->real) (mm:complex) (w:complex) (r:real) (dl:real).
        beal_pabs p f /\ beal_cyclic_shape_content p f mm r dl /\
        beal_jexact p f w (&0) (&0 - &1) /\ r <= dl
        ==> beal_cyclic_shape_content p f (w * mm) r dl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_shape_content] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`p:num`; `f:complex->real`; `w:complex`; `mm:complex`;
                  `&0:real`; `r:real`; `&0 - &1:real`;
                  `&2 * r - dl - &1:real`] BEAL_JEXACT_MUL) THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[COMPLEX_POW_MUL] THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `(w:complex) pow 2`;
                  `(mm:complex) pow 2`; `&2 * &0:real`; `&2 * r:real`;
                  `&1:real`] BEAL_JEXACT_MUL_LOSS) THEN
    ASM_SIMP_TAC[BEAL_JEXACT_POW_LOSS; REAL_MUL_RZERO; REAL_ADD_LID]]);;

(* The target row (the power of x, the penalty of the flag, the two entries  *)
(* of the row, the content)                                                  *)
let beal_cyclic_shape_target_row = new_definition
 `beal_cyclic_shape_target_row (s:beal_cyclic_shape) (p:num)
        (f:complex->real) (w:complex) (x:complex) (b:bool)
        (fl:beal_flag) (mm:complex) <=>
        x pow (beal_cyclic_shape_n s) = beal_cyclic_shape_eps b /\
        beal_cyclic_shape_penalty s fl = beal_cyclic_shape_weight_log s b /\
        Cx(&1) - x =
        mm * Cx(real_of_int(FST(beal_spectral_flag_alpha fl))) /\
        w + beal_cyclic_shape_vel s w * x =
        mm * Cx(real_of_int(SND(beal_spectral_flag_alpha fl))) /\
        beal_cyclic_shape_content p f mm (beal_cyclic_shape_vf s p b)
                                         (beal_cyclic_shape_vd s p)`;;

let beal_cyclic_shape_has_target = new_definition
 `beal_cyclic_shape_has_target (s:beal_cyclic_shape) (p:num)
        (f:complex->real) (w:complex) (x:complex) (b:bool) <=>
        ?(fl:beal_flag) (mm:complex).
            beal_cyclic_shape_target_row s p f w x b fl mm`;;

(* A target row from an explicit integer matrix of determinant 1 (the form   *)
(* in which beal_cyclic_shape_has_target is produced four times:             *)
(* BEAL_CYCLIC_SHAPE_HAS_TARGET_STEP, BEAL_CYCLIC_SHAPE_SHORT, _LONG_HEX,    *)
(* _LONG_SQUARE).                                                            *)
let BEAL_CYCLIC_DIRECTIONS_TARGET_BARE = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (w:complex) (x:complex)
    (b:bool) (al:int#int) (be:int#int) (mm:complex).
        FST al * SND be - SND al * FST be = &1 /\
        x pow (beal_cyclic_shape_n s) = beal_cyclic_shape_eps b /\
        (log(real_of_int(FST al) pow 2 +
             &(beal_cyclic_shape_e s) *
             real_of_int(FST al) * real_of_int(SND al) +
             real_of_int(SND al) pow 2) +
         log(&2) - beal_cyclic_shape_delta s) / &2 =
        beal_cyclic_shape_weight_log s b /\
        Cx(&1) - x = mm * Cx(real_of_int(FST al)) /\
        w + beal_cyclic_shape_vel s w * x = mm * Cx(real_of_int(SND al)) /\
        beal_cyclic_shape_content p f mm (beal_cyclic_shape_vf s p b)
                                         (beal_cyclic_shape_vd s p)
        ==> beal_cyclic_shape_has_target s p f w x b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cyclic_shape_has_target] THEN
  MAP_EVERY EXISTS_TAC [`beal_cyclic_shape_bare al be`; `mm:complex`] THEN
  ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_BARE; beal_cyclic_shape_target_row;
    beal_cyclic_shape_penalty]);;

(* The two algebraic identities of BEAL_CYCLIC_SHAPE_HAS_TARGET_STEP *)
let BEAL_CYCLIC_DIRECTIONS_STEP_ALG = prove
 (`!(s:beal_cyclic_shape) (w:complex) (x:complex) (mm:complex) (a0:complex)
    (a1:complex).
        beal_cyclic_shape_root s w /\
        Cx(&1) - x = mm * a0 /\
        w + beal_cyclic_shape_vel s w * x = mm * a1
        ==> Cx(&1) - x * w pow 2 =
            (w * mm) * (--Cx(&(beal_cyclic_shape_e s)) * a0 - a1) /\
            w + beal_cyclic_shape_vel s w * (x * w pow 2) = (w * mm) * a0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cyclic_shape_root; beal_cyclic_shape_vel] THEN
  CONV_TAC COMPLEX_RING);;

let BEAL_CYCLIC_SHAPE_HAS_TARGET_STEP = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (w:complex) (x:complex)
    (b:bool).
        beal_pabs p f /\ beal_cyclic_shape_has_target s p f w x b /\
        beal_cyclic_shape_root s w
        ==> beal_cyclic_shape_has_target s p f w (x * w pow 2) b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  GEN_REWRITE_TAC LAND_CONV [beal_cyclic_shape_has_target] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; beal_cyclic_shape_target_row;
              beal_cyclic_shape_penalty] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_CYCLIC_DIRECTIONS_TARGET_BARE THEN
  MAP_EVERY EXISTS_TAC
   [`(--(&(beal_cyclic_shape_e s)) * FST(beal_spectral_flag_alpha fl) -
      SND(beal_spectral_flag_alpha fl),
      FST(beal_spectral_flag_alpha fl))`;
    `(--(&(beal_cyclic_shape_e s)) * FST(beal_spectral_flag_beta fl) -
      SND(beal_spectral_flag_beta fl),
      FST(beal_spectral_flag_beta fl))`;
    `w * mm:complex`] THEN
  REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_SPECTRAL_FLAG_DET) THEN
    CONV_TAC INT_RING;
    ASM_SIMP_TAC[COMPLEX_POW_MUL; BEAL_CYCLIC_SHAPE_ROOT_ROTATE_POW;
      COMPLEX_MUL_RID];
    ASM_SMT_TAC[];
    ASM_SIMP_TAC[int_sub_th; int_mul_th; int_neg_th; int_of_num_th;
                    CX_SUB; CX_MUL; CX_NEG; BEAL_CYCLIC_DIRECTIONS_STEP_ALG];
    ASM_SIMP_TAC[BEAL_CYCLIC_DIRECTIONS_STEP_ALG];
    ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_CONTENT_ROTATE; BEAL_CYCLIC_SHAPE_VF_LE;
      BEAL_CYCLIC_SHAPE_ROOT_LOSS]]);;

let BEAL_CYCLIC_SHAPE_HAS_TARGET_ROTATE = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (w:complex) (x:complex)
    (b:bool) (i:num).
        beal_pabs p f /\ beal_cyclic_shape_has_target s p f w x b /\
        beal_cyclic_shape_root s w
        ==> beal_cyclic_shape_has_target s p f w (x * (w pow 2) pow i) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`i:num`,`i:num`) THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_RID];
    SUBGOAL_THEN
     `(x:complex) * (w pow 2) pow SUC i = (x * (w pow 2) pow i) * w pow 2`
    SUBST1_TAC THENL
     [REWRITE_TAC[complex_pow] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_CYCLIC_SHAPE_HAS_TARGET_STEP THEN ASM_REWRITE_TAC[]]);;

let BEAL_CYCLIC_SHAPE_LOG_FOUR_EQ = prove
 (`log(&4) = &2 * log(&2)`,
  ASM_SMT_TAC[LOG_POW]);;

(* The values of delta *)
let BEAL_CYCLIC_DIRECTIONS_DELTA = prove
 (`beal_cyclic_shape_delta beal_cyclic_square = log(&2) /\
   beal_cyclic_shape_delta beal_cyclic_hex = log(&3) / &2`,
  ASM_SMT_TAC[beal_cyclic_shape_delta; beal_cyclic_shape_e; LOG_SQRT;
    BEAL_CYCLIC_SHAPE_LOG_FOUR_EQ]);;

(* The logarithms of 4/3 and of 12 in terms of those of 2 and 3 *)
let BEAL_CYCLIC_DIRECTIONS_LOGS = prove
 (`log(&4 / &3) = &2 * log(&2) - log(&3) /\
   log(&12) = &2 * log(&2) + log(&3)`,
  ASM_SMT_TAC[LOG_DIV; LOG_MUL; BEAL_CYCLIC_SHAPE_LOG_FOUR_EQ]);;

(* The short direction, x = 1 *)
let BEAL_CYCLIC_SHAPE_SHORT = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (w:complex).
        beal_pabs p f /\ beal_cyclic_shape_root s w
        ==> beal_cyclic_shape_has_target s p f w (Cx(&1)) T`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CYCLIC_DIRECTIONS_TARGET_BARE THEN
  MAP_EVERY EXISTS_TAC
   [`(&0:int,&1:int)`; `(--(&1):int,&0:int)`; `beal_cyclic_shape_det s w`] THEN
  REWRITE_TAC[int_of_num_th] THEN REPEAT CONJ_TAC THENL
   [INT_ARITH_TAC;
    REWRITE_TAC[COMPLEX_POW_ONE; beal_cyclic_shape_eps];
    SPEC_TAC(`s:beal_cyclic_shape`,`s:beal_cyclic_shape`) THEN
    ASM_SMT_TAC[beal_cyclic_shape_INDUCT; beal_cyclic_shape_weight_log;
      BEAL_CYCLIC_DIRECTIONS_DELTA;
      BEAL_CYCLIC_DIRECTIONS_LOGS; LOG_1];
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[beal_cyclic_shape_det] THEN CONV_TAC COMPLEX_RING;
    ASM_SMT_TAC[beal_cyclic_shape_vf; BEAL_CYCLIC_SHAPE_CONTENT_OF_LOSS;
      BEAL_CYCLIC_SHAPE_ROOT_JET_DET]]);;

(* The long direction of the hexagon, x = -1 *)
let BEAL_CYCLIC_SHAPE_LONG_HEX = prove
 (`!(p:num) (f:complex->real) (w:complex).
        beal_pabs p f
        ==> beal_cyclic_shape_has_target beal_cyclic_hex p f w (--Cx(&1)) F`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CYCLIC_DIRECTIONS_TARGET_BARE THEN
  MAP_EVERY EXISTS_TAC
   [`(&2:int,--(&1):int)`; `(&1:int,&0:int)`; `Cx(&1)`] THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  REPEAT CONJ_TAC THENL
   [INT_ARITH_TAC;
    REWRITE_TAC[beal_cyclic_shape_n; beal_cyclic_shape_eps] THEN
    CONV_TAC COMPLEX_RING;
    ASM_SMT_TAC[beal_cyclic_shape_e; beal_cyclic_shape_weight_log;
      BEAL_CYCLIC_DIRECTIONS_DELTA; BEAL_CYCLIC_DIRECTIONS_LOGS];
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[beal_cyclic_shape_vel; beal_cyclic_shape_e; CX_NEG] THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[beal_cyclic_shape_vf; GSYM BEAL_CYCLIC_SHAPE_DISTINCT] THEN
    MATCH_MP_TAC BEAL_CYCLIC_SHAPE_CONTENT_OF_LOSS THEN
    ASM_REWRITE_TAC[BEAL_CYCLIC_SHAPE_VD_NONNEG] THEN
    ASM_SMT_TAC[BEAL_JEXACT_MONO; BEAL_JEXACT_ONE]]);;

(* The long direction of the square, x = w *)
let BEAL_CYCLIC_SHAPE_LONG_SQUARE = prove
 (`!(p:num) (f:complex->real) (w:complex).
        beal_pabs p f /\ beal_cyclic_shape_root beal_cyclic_square w
        ==> beal_cyclic_shape_has_target beal_cyclic_square p f w w F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    REWRITE_RULE[beal_cyclic_shape_root; beal_cyclic_shape_e]) THEN
  SUBGOAL_THEN
   `beal_jexact p f ((Cx(&1) - w) pow 2)
      (beal_cyclic_shape_vd beal_cyclic_square p)
      (beal_cyclic_shape_vd beal_cyclic_square p - &1)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(Cx(&1) - w) pow 2 = --(beal_cyclic_shape_det beal_cyclic_square w)`
    SUBST1_TAC THENL
     [REWRITE_TAC[beal_cyclic_shape_det; beal_cyclic_shape_vel;
                  beal_cyclic_shape_e] THEN
      POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[BEAL_JEXACT_NEG; BEAL_CYCLIC_SHAPE_ROOT_JET_DET]];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CYCLIC_DIRECTIONS_TARGET_BARE THEN
  MAP_EVERY EXISTS_TAC
   [`(&1:int,--(&1):int)`; `(&0:int,&1:int)`; `Cx(&1) - w`] THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  REPEAT CONJ_TAC THENL
   [INT_ARITH_TAC;
    REWRITE_TAC[beal_cyclic_shape_n; beal_cyclic_shape_eps] THEN
    UNDISCH_TAC `w pow 2 + Cx(&0) * w + Cx(&1) = Cx(&0)` THEN
    CONV_TAC COMPLEX_RING;
    ASM_SMT_TAC[beal_cyclic_shape_e; beal_cyclic_shape_weight_log;
      BEAL_CYCLIC_DIRECTIONS_DELTA];
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[beal_cyclic_shape_vel; beal_cyclic_shape_e; CX_NEG] THEN
    UNDISCH_TAC `w pow 2 + Cx(&0) * w + Cx(&1) = Cx(&0)` THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[beal_cyclic_shape_vf; beal_cyclic_shape_content] THEN
    REWRITE_TAC[REAL_ARITH
     `&2 * (v:real) / &2 - v - &1 = &0 - &1 /\ &2 * v / &2 = v`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_JBOUND_EXACT THEN EXISTS_TAC `&0:real` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_JBOUND_SUB THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN MATCH_MP_TAC BEAL_JEXACT_BOUND THENL
       [MATCH_MP_TAC BEAL_JEXACT_MONO THEN ASM_SMT_TAC[BEAL_JEXACT_ONE];
        ASM_SIMP_TAC[BEAL_CYCLIC_SHAPE_ROOT_LOSS]];
      ASM_SMT_TAC[BEAL_VEXACT_OF_POW; beal_jexact]]]);;

let BEAL_CYCLIC_SHAPE_EXISTS_TARGET = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (w:complex) (b:bool).
        beal_pabs p f /\ beal_cyclic_shape_root s w
        ==> ?x:complex. beal_cyclic_shape_has_target s p f w x b`,
  ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_SHORT; beal_cyclic_shape_INDUCT;
    BEAL_CYCLIC_SHAPE_LONG_SQUARE; BEAL_CYCLIC_SHAPE_LONG_HEX]);;

let BEAL_CYCLIC_SHAPE_EXISTS_NEAR_TARGET = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (w:complex) (z:complex)
    (b:bool) (m:real).
        beal_pabs p f /\ beal_cyclic_shape_root s w /\
        beal_jbound p f (z pow (beal_cyclic_shape_n s) -
                         beal_cyclic_shape_eps b) m (m - &1) /\
        beal_cyclic_shape_wild s p < m
        ==> ?(x:complex) (fl:beal_flag) (mm:complex).
                beal_cyclic_shape_target_row s p f w x b fl mm /\
                beal_jbound p f (z - x)
                  (m - beal_cyclic_shape_wild s p)
                  (m - beal_cyclic_shape_wild s p - &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_EXISTS_TARGET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `x:complex`) THEN
  SUBGOAL_THEN
   `(x:complex) pow (beal_cyclic_shape_n s) = beal_cyclic_shape_eps b`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cyclic_shape_has_target; beal_cyclic_shape_target_row];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_NEAREST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_HAS_TARGET_ROTATE) THEN
  ASM_SMT_TAC[beal_cyclic_shape_has_target]);;

let BEAL_CYCLIC_SHAPE_WEIGHT_LOG_NONNEG = prove
 (`!(s:beal_cyclic_shape) (b:bool). &0 <= beal_cyclic_shape_weight_log s b`,
  ASM_SMT_TAC[beal_cyclic_shape_INDUCT; beal_cyclic_shape_weight_log;
    LOG_POS]);;

type_invention_error := false;;
