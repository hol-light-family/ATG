(* ========================================================================= *)
(* A fixed one-copy scene (a context body c, sites h j of the lines,         *)
(* integral observations z i of the inputs, a floor site d), its n-copy      *)
(* stage, the blocks of monomials of the scaled inputs indexed by tuples of  *)
(* weak compositions (the keys), the upper bound of the price of a block by  *)
(* n times the order of the one-copy body (BEAL_DEG_SCENE_BLOCK_LE), the     *)
(* existence of a high-priced block (BEAL_DEG_SCENE_GOOD, by projection to   *)
(* the blocks of given degrees) and the perturbation inequality: the block   *)
(* degrees per copy are approximate negative subgradients of the order in    *)
(* the scores (BEAL_DEG_SCENE_GOOD_PERTURB).                                 *)
(*                                                                           *)
(*   C:beal_scene                    a scene, a 4-tuple, with                *)
(*                                   beal_deg_scene L X u C                  *)
(*   beal_deg_scene_c C, _h C, _z C, _d C   its components                   *)
(*   beal_deg_copies L X b n         the n copies of the body b              *)
(*   beal_deg_copies_leg L X M n     the n copies of the leg M               *)
(*   beal_deg_data L X u n w         the typing of data w:idx->I->num->A     *)
(*   beal_deg_scene_base L X C       the base of the scene                   *)
(*   beal_deg_scene_stage L X C n    the n-copy stage                        *)
(*   beal_deg_scene_data C n         the data of n copies of the             *)
(*                                   observations                            *)
(*   beal_deg_scene_input L C s j i  the observation of input i scaled by    *)
(*                                   the score at line j                     *)
(*   beal_deg_scene_body L X J C M   the base with the legs M j at the sites *)
(*                                   of the lines                            *)
(*   beal_deg_scene_raw L X u C s j  the sum over the inputs of the power    *)
(*                                   legs of the scaled observations at      *)
(*                                   line j                                  *)
(*   beal_deg_entry L n u s j w k x  the monomial of the scaled data with    *)
(*                                   the exponents k r i                     *)
(*   beal_deg_parts n u m r i        the exponents of a key m                *)
(*   beal_deg_block L n u s d w      the lines of the monomials indexed by   *)
(*                                   the keys                                *)
(*   beal_deg_scene_good L X u J C s e n d   a high-priced block in an       *)
(*                                   n-copy scene                            *)
(*                                                                           *)
(* Encoding (stages, lines and tuples of matrices as in                      *)
(* Beal/beal_degree_tensor.ml, keys as in Beal/beal_degree_action.ml).       *)
(* - A scene is the tuple                                                    *)
(*   C = (c,h,z,d) : beal_scene = beal_body#(M->real^2)#(I->idx->A)#real^2,  *)
(*   with the accessors beal_deg_scene_c, _h, _z, _d (BEAL_DEG_SCENE_MK) and *)
(*   the validity predicate beal_deg_scene L X u C: c is a body on X and     *)
(*   z i x is in beal_cone_pm_int L (in the carrier with av <= 1:            *)
(*   BEAL_DEG_SCENE_INT) for i IN u, x IN X. The sites h are not             *)
(*   constrained.                                                            *)
(* - The index set of the inputs is a finite set u:I->bool of any type I     *)
(*   (as in Beal/beal_degree_action.ml, Beal/beal_degree_span.ml); the index *)
(*   set of the lines is a finite set J:M->bool of any type M (as in         *)
(*   Beal/beal_degree_tensor.ml). The scores are s:I->M->real and the        *)
(*   degrees d:M->I->num, used on u and J only.                              *)
(* - The assignments of n copies are the elements of ixpow X n               *)
(*   (Tensor/tr_basic.ml); the coordinate r of x is ixapp {r | r < n} x r    *)
(*   (TR_TENSOR_PRICE_POWER_IXPOW_APP of Tensor/tr_tensor_price_power.ml).   *)
(*   Sums over the copies of bodies and of legs are beal_cone_body_sum,      *)
(*   beal_cone_leg_sum over {r | r < n}; beal_deg_copies L X b n is          *)
(*   beal_cone_body_batch L X b n (ixpow X n) (BEAL_DEG_COPIES_BATCH), and   *)
(*   the family of the stage beal_deg_scene_stage L X C n is                 *)
(*   beal_cone_fam_batch of the chosen generator of the base.                *)
(* - Data are w:idx->I->num->A with the typing predicate                     *)
(*   beal_deg_data L X u n w (values in the field for x IN ixpow X n,        *)
(*   i IN u, r < n). Data are not normalized (they are only applied).        *)
(* - The keys of the line j are beal_deg_keys n u (d j), a finite set of     *)
(*   idx; a key m is a code and beal_deg_parts n u m r i is                  *)
(*   beal_wc_val n (ixapp u m i) r. The exponent functions of                *)
(*   beal_deg_entry are k:num->I->num, not normalized.                       *)
(*   beal_deg_block L n u s d w is a tuple of lines over                     *)
(*   D j = beal_deg_keys n u (d j) (beal_deg_lines of                        *)
(*   Beal/beal_degree_tensor.ml; lines are not normalized): BEAL_DEG_BLOCK.  *)
(* - The prices beal_deg_stage_val are in real option (the reals with a      *)
(*   bottom element; rh_bot_le, SOME); n times x is SOME (&n * x).           *)
(* - BEAL_DEG_SCENE_GEN_RAW: the index set of a generating family is a set   *)
(*   D:E->bool of any type (as in BEAL_CONE_LEG_GEN_SUM), e:E->num; the      *)
(*   index set of the generators of the n copies is the set of the functions *)
(*   k:num->I->E with k r i IN D for r < n, i IN u (not normalized).         *)
(* - That the scores are nonnegative is &0 <= s i j for i IN u and j IN J.   *)
(* - beal_deg_block has the argument d although its value does not depend on *)
(*   it (the index sets beal_deg_keys n u (d j) of the lines are arguments   *)
(*   of beal_deg_stage_val).                                                 *)
(* - BEAL_DEG_SCENE_CHOOSE_N: the number of the functions from J and u to    *)
(*   the numbers below n * m + 1 is written                                  *)
(*   ((n * m + 1) EXP CARD u) EXP CARD J, its value for finite u and J and   *)
(*   the form CARD A EXP CARD J of BEAL_DEG_STAGE_PROJ at the label set of   *)
(*   the functions from u to the numbers below n * m + 1; the logarithm is   *)
(*   log (the argument is at least 1).                                       *)
(* - BEAL_DEG_SCENE_INPUT_INT: the hypothesis &0 <= s i j is needed at the   *)
(*   one pair (i,j) only; the conclusion is membership in                    *)
(*   beal_cone_pm_int L (carrier and av <= 1).                               *)
(* - BEAL_DEG_BLOCK_EQ is stated at the keys m (beal_deg_block_mon is        *)
(*   restricted to the keys, the block is not), with the typing of w.        *)
(* - Typing with fewer hypotheses: BEAL_DEG_BLOCK (none),                    *)
(*   BEAL_DEG_SCENE_RAW (no scene), BEAL_DEG_SCENE_DATA (the scene only).    *)
(* Inputs: Beal/beal_degree_tensor.ml (stages, lines, beal_deg_stage_val and *)
(* its laws BEAL_DEG_STAGE_VAL_LE_ORD, _VAL_EQ_ORD, _VAL_MONO, _PROJ,        *)
(* _VAL_SCALE), Beal/beal_degree_action.ml (beal_deg_keys,                   *)
(* beal_deg_block_mon), Beal/beal_degree_leg_sum.ml                          *)
(* (BEAL_CONE_LEG_GEN_SUM), Beal/beal_degree_power_body.ml (through it       *)
(* Beal/beal_degree_power.ml and Beal/beal_degree_power_a.ml:                *)
(* beal_cone_pm_scl, beal_cone_leg_power, sums of legs),                     *)
(* Beal/beal_gauss_power.ml (BEAL_GAUSS_TENDSTO_LOG_LINEAR, for              *)
(* BEAL_DEG_SCENE_CHOOSE_N).                                                 *)
(* The cost laws of Beal/beal_cone.ml: BEAL_DEG_SCENE_ORD_COPIES cites the   *)
(* law BEAL_CONE_COSTS_ORD_PI; BEAL_DEG_SCENE_BLOCK_LE, _GOOD and            *)
(* _GOOD_PERTURB depend on it through BEAL_DEG_SCENE_ORD_COPIES.             *)
(* Proofs. BEAL_DEG_SCENE_STAGE_GEN from BEAL_CONE_BODY_GEN_BATCH,           *)
(* BEAL_DEG_SCENE_COPIES_SEP from BEAL_CONE_BODY_SEP_PI, BEAL_DEG_BLOCK_EQ   *)
(* by a swap of products, BEAL_DEG_SCENE_GEN_RAW from BEAL_CONE_LEG_GEN_SUM  *)
(* twice with BEAL_CONE_LEG_GEN_COMAP (the index set and the generators are  *)
(* the ones those statements produce), BEAL_DEG_SCENE_BLOCK_LE from          *)
(* BEAL_DEG_SCENE_ORD_COPIES, BEAL_DEG_SCENE_GEN_RAW and                     *)
(* BEAL_DEG_STAGE_VAL_LE_ORD.                                                *)
(* BEAL_DEG_SCENE_ORD_COPIES: the law BEAL_CONE_COSTS_ORD_PI at the n copies *)
(* of the body of the scene, the pullback of a sum of placed legs and the    *)
(* interchange of two sums of bodies (Beal/beal_degree_support_sums.ml).     *)
(* BEAL_DEG_SCENE_CHOOSE_N: BEAL_GAUSS_TENDSTO_LOG_LINEAR.                   *)
(* BEAL_DEG_SCENE_GOOD: the lines of all monomials with exponents below      *)
(* CARD X are indexed by the codes                                           *)
(* ixpi u (\i. ixpi {r | r < n} (\r. ixnums (CARD X))), whose elements are   *)
(* keys (BEAL_DEG_BLOCK_CODES), so that these lines are the block itself on  *)
(* a larger index set (BEAL_DEG_SCENE_GEN_RAW_CODES); the labels are the     *)
(* codes ixfun u (\i. Ixn (the degree in the input i)) in                    *)
(* ixpi u (\i. ixnums (n * CARD X + 1)); then BEAL_DEG_STAGE_PROJ,           *)
(* _VAL_EQ_ORD, _VAL_MONO. BEAL_DEG_SCENE_GOOD_PERTURB: the block at the     *)
(* scores t is a scalar multiple of the block at s (BEAL_DEG_BLOCK_SCALE),   *)
(* BEAL_DEG_STAGE_VAL_SCALE and BEAL_DEG_SCENE_BLOCK_LE. Further lemmas:     *)
(* BEAL_DEG_BLOCK_BOT_PROJ, BEAL_DEG_BLOCK_BOT_SANDWICH.                     *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)
(* Pruned for this repository: 47 of the 48 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_power.ml";;
needs "Beal/beal_degree_tensor.ml";;
needs "Beal/beal_degree_power_body.ml";;
needs "Beal/beal_degree_action.ml";;
needs "Beal/beal_degree_leg_sum.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_degree_support_sums.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Scenes.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The type of a scene: the context body, the sites of the lines, the        *)
(* observations of the inputs, the floor site.                               *)
new_type_abbrev("beal_scene",`:beal_body#(M->real^2)#(I->idx->A)#real^2`);;

let beal_deg_scene_c = new_definition
 `beal_deg_scene_c (C:beal_scene) = FST C`;;

let beal_deg_scene_h = new_definition
 `beal_deg_scene_h (C:beal_scene) = FST(SND C)`;;

let beal_deg_scene_z = new_definition
 `beal_deg_scene_z (C:beal_scene) = FST(SND(SND C))`;;

let beal_deg_scene_d = new_definition
 `beal_deg_scene_d (C:beal_scene) = SND(SND(SND C))`;;

(* The validity of a scene: c is a body on X, the observations are integral *)
let beal_deg_scene = new_definition
 `beal_deg_scene (L:beal_pm) (X:idx->bool) (u:I->bool) (C:beal_scene) <=>
    beal_cone_body L X (beal_deg_scene_c C) /\
    !i x. i IN u /\ x IN X ==> beal_deg_scene_z C i x IN beal_cone_pm_int L`;;

(* The components of an explicit scene                                       *)
let BEAL_DEG_SCENE_MK = prove
 (`!(c:beal_body) (h:M->real^2) (z:I->idx->A) (d:real^2).
        beal_deg_scene_c (c,h,z,d) = c /\ beal_deg_scene_h (c,h,z,d) = h /\
        beal_deg_scene_z (c,h,z,d) = z /\ beal_deg_scene_d (c,h,z,d) = d`,
  REWRITE_TAC[beal_deg_scene_c; beal_deg_scene_h; beal_deg_scene_z;
              beal_deg_scene_d]);;

(* The context body of a scene is a body on X *)
let BEAL_DEG_SCENE_C = prove
 (`!(L:beal_pm) X (u:I->bool) (C:beal_scene).
        beal_deg_scene L X u C ==> beal_cone_body L X (beal_deg_scene_c C)`,
  SIMP_TAC[beal_deg_scene]);;

(* The observations are integral: in the carrier, with av <= 1 *)
let BEAL_DEG_SCENE_INT = prove
 (`!(L:beal_pm) X (u:I->bool) (C:beal_scene) i x.
        beal_deg_scene L X u C /\ i IN u /\ x IN X
        ==> beal_deg_scene_z C i x IN ring_carrier (beal_cone_pm_ring L) /\
            beal_cone_pm_av L (beal_deg_scene_z C i x) <= &1`,
  ASM_SIMP_TAC[beal_deg_scene; beal_cone_pm_int; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Copies.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The assignments of n copies of a nonempty set                             *)
let BEAL_DEG_IXPOW_NONEMPTY = prove
 (`!(X:idx->bool) (n:num). ~(X = {}) ==> ~(ixpow X n = {})`,
  SIMP_TAC[ixpow; TR_BASIC_IXPI_EQ_EMPTY]);;

let beal_deg_copies = new_definition
 `beal_deg_copies (L:beal_pm) (X:idx->bool) (b:beal_body) (n:num) =
    beal_cone_body_sum L (ixpow X n) {r:num | r < n}
      (\r. beal_cone_body_comap L X (ixpow X n) b
             (\x. ixapp {r:num | r < n} x r))`;;

(* Typing of beal_deg_copies *)
let BEAL_DEG_COPIES = prove
 (`!(L:beal_pm) X b (n:num).
        beal_cone_price_model L /\ FINITE X /\ beal_cone_body L X b
        ==> beal_cone_body L (ixpow X n) (beal_deg_copies L X b n)`,
  ASM_SIMP_TAC[beal_deg_copies; BEAL_CONE_BODY_SUM; FINITE_NUMSEG_LT; IN_ELIM_THM;
    BEAL_CONE_BODY_COMAP; TR_TENSOR_PRICE_POWER_IXPOW_APP]);;

(* beal_deg_copies is beal_cone_body_batch on all of ixpow X n               *)
let BEAL_DEG_COPIES_BATCH = prove
 (`!(L:beal_pm) X b (n:num).
        beal_deg_copies L X b n = beal_cone_body_batch L X b n (ixpow X n)`,
  REWRITE_TAC[beal_deg_copies; beal_cone_body_batch]);;

let beal_deg_copies_leg = new_definition
 `beal_deg_copies_leg (L:beal_pm) (X:idx->bool) (M:beal_leg) (n:num) =
    beal_cone_leg_sum L (ixpow X n) {r:num | r < n}
      (\r. beal_cone_leg_comap L (ixpow X n) M
             (\x. ixapp {r:num | r < n} x r))`;;

(* Typing of beal_deg_copies_leg *)
let BEAL_DEG_COPIES_LEG = prove
 (`!(L:beal_pm) X M (n:num).
        beal_cone_price_model L /\ FINITE X /\ beal_cone_leg L X M
        ==> beal_cone_leg L (ixpow X n) (beal_deg_copies_leg L X M n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_copies_leg] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SUM THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[BEAL_CONE_LEG_COMAP; TR_TENSOR_PRICE_POWER_IXPOW_APP]);;

(* The typing predicate of data w *)
let beal_deg_data = new_definition
 `beal_deg_data (L:beal_pm) (X:idx->bool) (u:I->bool) (n:num)
                (w:idx->I->num->A) <=>
    !x i r. x IN ixpow X n /\ i IN u /\ r < n
            ==> w x i r IN ring_carrier (beal_cone_pm_ring L)`;;

(* ------------------------------------------------------------------------- *)
(* The base, the stage, the data and the bodies of a scene.                  *)
(* ------------------------------------------------------------------------- *)

let beal_deg_scene_base = new_definition
 `beal_deg_scene_base (L:beal_pm) (X:idx->bool) (C:beal_scene) =
    beal_cone_body_add L X (beal_deg_scene_c C)
      (beal_cone_body_tap L X (beal_deg_scene_d C) (\x:idx. x))`;;

(* Typing of beal_deg_scene_base *)
let BEAL_DEG_SCENE_BASE = prove
 (`!(L:beal_pm) X (u:I->bool) (C:beal_scene).
        beal_cone_price_model L /\ FINITE X /\ beal_deg_scene L X u C
        ==> beal_cone_body L X (beal_deg_scene_base L X C)`,
  ASM_SMT_TAC[beal_deg_scene_base; BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_TAP;
    beal_deg_scene]);;

let BEAL_DEG_SCENE_SEP_BASE = prove
 (`!(L:beal_pm) X (u:I->bool) (C:beal_scene).
        beal_cone_price_model L /\ FINITE X /\ beal_deg_scene L X u C
        ==> beal_cone_body_sep L X (beal_deg_scene_base L X C)`,
  ASM_SMT_TAC[beal_deg_scene_base; BEAL_CONE_BODY_SEP_ADD_LEFT; BEAL_CONE_BODY_TAP;
    BEAL_CONE_BODY_SEP_TAP; beal_deg_scene]);;

(* The n-copy stage; its family is the batch of the chosen generator of the  *)
(* base                                                                      *)
let beal_deg_scene_stage = new_definition
 `beal_deg_scene_stage (L:beal_pm) (X:idx->bool) (C:beal_scene) (n:num) =
    ((beal_cone_fam_tpi (beal_cone_pm_ring L) {r:num | r < n}
        (\r. beal_cone_fam_comap
               (beal_cone_body_out L X (beal_deg_scene_base L X C))
               (\x. ixapp {r:num | r < n} x r)),
      beal_deg_scene_h C):beal_stage)`;;

let BEAL_DEG_SCENE_STAGE_GEN = prove
 (`!(L:beal_pm) X (u:I->bool) (C:beal_scene) (n:num).
        beal_cone_price_model L /\ FINITE X /\ beal_deg_scene L X u C
        ==> beal_cone_body_gen L (ixpow X n)
              (beal_deg_copies L X (beal_deg_scene_base L X C) n)
              (beal_deg_stage_c (beal_deg_scene_stage L X C n))`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[BEAL_DEG_COPIES_BATCH; beal_deg_scene_stage; beal_deg_stage_c;
    beal_cone_fam_batch; BEAL_CONE_BODY_GEN_BATCH; TR_BASIC_FINITE_IXPOW;
    BEAL_DEG_SCENE_BASE; BEAL_CONE_BODY_OUT_GEN]);;

(* Typing of beal_deg_scene_stage *)
let BEAL_DEG_SCENE_STAGE = prove
 (`!(L:beal_pm) X (u:I->bool) (C:beal_scene) (n:num).
        beal_cone_price_model L /\ FINITE X /\ beal_deg_scene L X u C
        ==> beal_deg_stage L (ixpow X n) (beal_deg_scene_stage L X C n)`,
  ASM_SMT_TAC[BEAL_DEG_SCENE_STAGE_GEN; beal_cone_body_gen; beal_deg_stage]);;

(* The sites of the stage *)
let BEAL_DEG_SCENE_STAGE_H = prove
 (`!(L:beal_pm) X (C:beal_scene) (n:num).
        beal_deg_stage_h (beal_deg_scene_stage L X C n) = beal_deg_scene_h C`,
  REWRITE_TAC[beal_deg_scene_stage; beal_deg_stage_h]);;

let BEAL_DEG_SCENE_COPIES_SEP = prove
 (`!(L:beal_pm) X (u:I->bool) (C:beal_scene) (n:num).
        beal_cone_price_model L /\ FINITE X /\ beal_deg_scene L X u C
        ==> beal_cone_body_sep L (ixpow X n)
              (beal_deg_copies L X (beal_deg_scene_base L X C) n)`,
  ASM_SIMP_TAC[beal_deg_copies; ixpow; BEAL_CONE_BODY_SEP_PI; FINITE_NUMSEG_LT;
    BEAL_DEG_SCENE_BASE; BEAL_DEG_SCENE_SEP_BASE]);;

(* The data of n copies of the observations *)
let beal_deg_scene_data = new_definition
 `beal_deg_scene_data (C:beal_scene) (n:num) =
    \(x:idx) (i:I) (r:num). beal_deg_scene_z C i (ixapp {r:num | r < n} x r)`;;

(* Typing of beal_deg_scene_data *)
let BEAL_DEG_SCENE_DATA = prove
 (`!(L:beal_pm) X (u:I->bool) (C:beal_scene) (n:num).
        beal_deg_scene L X u C
        ==> beal_deg_data L X u n (beal_deg_scene_data C n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_data; beal_deg_scene_data] THEN
  ASM_SMT_TAC[BEAL_DEG_SCENE_INT; TR_TENSOR_PRICE_POWER_IXPOW_APP]);;

(* The observation of input i scaled by the score at line j                  *)
let beal_deg_scene_input = new_definition
 `beal_deg_scene_input (L:beal_pm) (C:beal_scene) (s:I->M->real) (j:M) (i:I) =
    \x:idx. ring_mul (beal_cone_pm_ring L) (beal_cone_pm_scl L (s i j))
                     (beal_deg_scene_z C i x)`;;

let BEAL_DEG_SCENE_INPUT_INT = prove
 (`!(L:beal_pm) X (u:I->bool) (C:beal_scene) (s:I->M->real) j i x.
        beal_cone_price_model L /\ beal_deg_scene L X u C /\
        i IN u /\ x IN X /\ &0 <= s i j
        ==> beal_deg_scene_input L C s j i x IN beal_cone_pm_int L`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_scene_input] THEN
  ASM_SMT_TAC[BEAL_CONE_PM_INT_SUBRING; subring_of; BEAL_CONE_PM_SCL_MEM_INT;
    beal_deg_scene]);;

(* The base with the legs M j at the sites of the lines *)
let beal_deg_scene_body = new_definition
 `beal_deg_scene_body (L:beal_pm) (X:idx->bool) (J:M->bool) (C:beal_scene)
                      (M:M->beal_leg) =
    beal_cone_body_add L X (beal_deg_scene_base L X C)
      (beal_cone_body_sum L X J
         (\j. beal_cone_leg_at_site L X (M j) (beal_deg_scene_h C j)))`;;

(* The sum over the inputs of the power legs of the scaled observations at   *)
(* line j                                                                    *)
let beal_deg_scene_raw = new_definition
 `beal_deg_scene_raw (L:beal_pm) (X:idx->bool) (u:I->bool) (C:beal_scene)
                     (s:I->M->real) (j:M) =
    beal_cone_leg_sum L X u
      (\i. beal_cone_leg_power L X (beal_deg_scene_input L C s j i))`;;

(* Typing of beal_deg_scene_raw *)
let BEAL_DEG_SCENE_RAW = prove
 (`!(L:beal_pm) X (u:I->bool) (C:beal_scene) (s:I->M->real) j.
        beal_cone_price_model L /\ FINITE X /\ FINITE u
        ==> beal_cone_leg L X (beal_deg_scene_raw L X u C s j)`,
  ASM_SMT_TAC[beal_deg_scene_raw; BEAL_CONE_LEG_SUM; BEAL_CONE_LEG_POWER]);;

let BEAL_DEG_SCENE_ORD_COPIES = prove
 (`!(L:beal_pm) X (u:I->bool) (J:M->bool) (C:beal_scene) (n:num) M.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\ FINITE J /\
        beal_deg_scene L X u C /\ (!j. j IN J ==> beal_cone_leg L X (M j))
        ==> beal_cone_body_ord L (ixpow X n)
              (beal_cone_body_add L (ixpow X n)
                 (beal_deg_copies L X (beal_deg_scene_base L X C) n)
                 (beal_cone_body_sum L (ixpow X n) J
                    (\j. beal_cone_leg_at_site L (ixpow X n)
                           (beal_deg_copies_leg L X (M j) n)
                           (beal_deg_scene_h C j)))) =
            &n * beal_cone_body_ord L X (beal_deg_scene_body L X J C M)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!r:num. r < n
             ==> !y. y IN ixpow X n ==> ixapp {r:num | r < n} y r IN X) /\
    (!(r:num) (j:M).
        r < n /\ j IN J
        ==> beal_cone_leg (L:beal_pm) (ixpow X n)
              (beal_cone_leg_comap L (ixpow X n) (M j)
                 (\x. ixapp {r:num | r < n} x r)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_PRICE_POWER_IXPOW_APP; BEAL_CONE_LEG_COMAP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `{r:num | r < n}`; `\r:num. (X:idx->bool)`;
    `\r:num. beal_deg_scene_body (L:beal_pm) X (J:M->bool) (C:beal_scene) M`]
   BEAL_CONE_COSTS_ORD_PI) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; GSYM ixpow; SUM_CONST; CARD_NUMSEG_LT;
               beal_deg_scene_body; BEAL_CONE_BODY_ADD;
               BEAL_CONE_BODY_SEP_ADD_RIGHT; BEAL_CONE_LIMIT_SUM_BODY;
                 BEAL_DEG_SCENE_BASE; BEAL_DEG_SCENE_SEP_BASE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[beal_deg_copies; beal_deg_copies_leg; GSYM BEAL_DEG_SUMS_AT_SITES_SWAP;
    GSYM BEAL_CONE_BACK_SUM_ADD; FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_CONE_BODY_COMAP;
    BEAL_CONE_LIMIT_SUM_BODY; BEAL_DEG_SCENE_BASE] THEN
  MATCH_MP_TAC BEAL_CONE_PRICE_SUM_CONGR THEN ASM_SIMP_TAC[IN_ELIM_THM;
    BEAL_CONE_BODY_COMAP_ADD; BEAL_DEG_SUMS_COMAP_AT_SITES; BEAL_CONE_LIMIT_SUM_BODY;
      BEAL_DEG_SCENE_BASE]);;

(* ------------------------------------------------------------------------- *)
(* Entries and blocks.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The monomial of the scaled data with the exponents k r i                  *)
let beal_deg_entry = new_definition
 `beal_deg_entry (L:beal_pm) (n:num) (u:I->bool) (s:I->M->real) (j:M)
                 (w:idx->I->num->A) (k:num->I->num) (x:idx) =
    ring_product (beal_cone_pm_ring L) {r:num | r < n}
      (\r. ring_product (beal_cone_pm_ring L) u
             (\i. ring_pow (beal_cone_pm_ring L)
                    (ring_mul (beal_cone_pm_ring L)
                       (beal_cone_pm_scl L (s i j)) (w x i r))
                    (k r i)))`;;

(* The exponents of a key *)
let beal_deg_parts = new_definition
 `beal_deg_parts (n:num) (u:I->bool) (m:idx) (r:num) (i:I) =
    beal_wc_val n (ixapp u m i) r`;;

(* The lines of the monomials indexed by the keys. The value does not depend *)
(* on the argument d                                                         *)
let beal_deg_block = new_definition
 `beal_deg_block (L:beal_pm) (n:num) (u:I->bool) (s:I->M->real)
                 (d:M->I->num) (w:idx->I->num->A) =
    \(j:M) (x:idx) (m:idx).
       beal_deg_entry L n u s j w (beal_deg_parts n u m) x`;;

(* Typing of beal_deg_block. No hypothesis is needed: the entries are ring   *)
(* products                                                                  *)
let BEAL_DEG_BLOCK = prove
 (`!(L:beal_pm) X (u:I->bool) (J:M->bool) (n:num) (s:I->M->real) d w.
        beal_deg_lines L (ixpow X n) J (\j. beal_deg_keys n u (d j))
                       (beal_deg_block L n u s d w)`,
  REWRITE_TAC[beal_deg_lines; beal_deg_block; beal_deg_entry; RING_PRODUCT]);;

let BEAL_DEG_BLOCK_EQ = prove
 (`!(L:beal_pm) X (u:I->bool) (n:num) (s:I->M->real) d w j x m.
        beal_cone_price_model L /\ FINITE u /\ beal_deg_data L X u n w /\
        x IN ixpow X n /\ m IN beal_deg_keys n u (d j)
        ==> beal_deg_block L n u s d w j x m =
            beal_deg_block_mon (beal_cone_pm_ring L) n u (d j)
              (\i r. ring_mul (beal_cone_pm_ring L)
                       (beal_cone_pm_scl L (s i j)) (w x i r)) m`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_deg_block; beal_deg_entry; beal_deg_parts;
                  beal_deg_block_mon; RESTRICTION] THEN
  MP_TAC(ISPECL
   [`beal_cone_pm_ring (L:beal_pm)`;
    `\(r:num) (i:I). ring_pow (beal_cone_pm_ring (L:beal_pm))
        (ring_mul (beal_cone_pm_ring L)
           (beal_cone_pm_scl L ((s:I->M->real) i j))
           ((w:idx->I->num->A) x i r))
        (beal_wc_val n (ixapp (u:I->bool) m i) r)`;
    `{r:num | r < n}`; `u:I->bool`] RING_PRODUCT_SWAP) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_POW; RING_MUL; BEAL_CONE_PM_SCL; beal_deg_data]);;

(* Generators of the copies of the raw leg from generators of the power legs *)
(* of the inputs                                                             *)
let BEAL_DEG_SCENE_GEN_RAW = prove
 (`!(L:beal_pm) X (u:I->bool) (C:beal_scene) (s:I->M->real) (n:num) j
    (D:E->bool) e.
        beal_cone_price_model L /\ FINITE X /\ FINITE u /\
        beal_deg_scene L X u C /\
        (!i. i IN u
             ==> beal_cone_leg_gen L X
                   (beal_cone_leg_power L X (beal_deg_scene_input L C s j i)) D
                   (\k x. ring_pow (beal_cone_pm_ring L)
                            (beal_deg_scene_input L C s j i x) (e k)))
        ==> beal_cone_leg_gen L (ixpow X n)
              (beal_deg_copies_leg L X (beal_deg_scene_raw L X u C s j) n)
              {k | !(r:num) i. r < n /\ i IN u ==> k r i IN D}
              (\k x. beal_deg_entry L n u s j (beal_deg_scene_data C n)
                       (\r i. e (k r i)) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `u:I->bool`;
    `\i:I. beal_cone_leg_power (L:beal_pm) X
             (beal_deg_scene_input L (C:beal_scene) (s:I->M->real) j i)`;
    `\i:I. (D:E->bool)`;
    `\(i:I) (k:E) (x:idx). ring_pow (beal_cone_pm_ring (L:beal_pm))
        (beal_deg_scene_input L (C:beal_scene) (s:I->M->real) j i x)
        ((e:E->num) k)`] BEAL_CONE_LEG_GEN_SUM) THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_POWER; GSYM beal_deg_scene_raw] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `ixpow (X:idx->bool) n`; `{r:num | r < n}`;
    `\r:num. beal_cone_leg_comap (L:beal_pm) (ixpow X n)
               (beal_deg_scene_raw L X (u:I->bool) (C:beal_scene)
                                   (s:I->M->real) j)
               (\x. ixapp {r:num | r < n} x r)`;
    `\r:num. {k:I->E | !i. i IN (u:I->bool) ==> k i IN (D:E->bool)}`;
    `\(r:num) (k:I->E) (y:idx).
        ring_product (beal_cone_pm_ring (L:beal_pm)) (u:I->bool)
          (\i. ring_pow (beal_cone_pm_ring L)
                 (beal_deg_scene_input L (C:beal_scene) (s:I->M->real) j i
                    (ixapp {r:num | r < n} y r))
                 ((e:E->num) (k i)))`] BEAL_CONE_LEG_GEN_SUM) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; GSYM beal_deg_copies_leg] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN ASM_SMT_TAC[BEAL_CONE_LEG_COMAP; BEAL_DEG_SCENE_RAW;
      TR_TENSOR_PRICE_POWER_IXPOW_APP; BEAL_CONE_LEG_GEN_COMAP];
    REWRITE_TAC[beal_deg_entry; beal_deg_scene_data; beal_deg_scene_input;
      GSYM RIGHT_IMP_FORALL_THM; IMP_CONJ]]);;

let BEAL_DEG_SCENE_BLOCK_LE = prove
 (`!(L:beal_pm) X (u:I->bool) (J:M->bool) (C:beal_scene) s d (n:num).
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        FINITE u /\ FINITE J /\ beal_deg_scene L X u C /\
        (!i j. i IN u /\ j IN J ==> &0 <= s i j)
        ==> rh_bot_le
              (beal_deg_stage_val L (ixpow X n) J
                 (\j. beal_deg_keys n u (d j))
                 (beal_deg_scene_stage L X C n)
                 (beal_deg_block L n u s d (beal_deg_scene_data C n)))
              (SOME (&n * beal_cone_body_ord L X
                            (beal_deg_scene_body L X J C
                               (beal_deg_scene_raw L X u C s))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_DEG_SCENE_ORD_COPIES; BEAL_DEG_SCENE_RAW;
    GSYM(SPEC_ALL BEAL_DEG_SCENE_STAGE_H)] THEN
  MATCH_MP_TAC BEAL_DEG_STAGE_VAL_LE_ORD THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; BEAL_DEG_IXPOW_NONEMPTY;
               BEAL_DEG_KEYS_FINITE; BEAL_DEG_BLOCK; BEAL_DEG_COPIES_LEG;
               BEAL_DEG_SCENE_RAW; BEAL_DEG_SCENE_STAGE; BEAL_DEG_COPIES;
               BEAL_DEG_SCENE_BASE; BEAL_DEG_SCENE_STAGE_GEN;
               BEAL_DEG_SCENE_COPIES_SEP] THEN
  MAP_EVERY X_GEN_TAC [`j:M`; `m:idx`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `u:I->bool`; `C:beal_scene`; `s:I->M->real`;
    `n:num`; `j:M`; `(:num)`; `\k:num. k`] BEAL_DEG_SCENE_GEN_RAW) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_GEN_POWER; BEAL_DEG_SCENE_INPUT_INT];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `beal_deg_parts n (u:I->bool) m` o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] BEAL_CONE_LEG_GEN_MEM)) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNIV; beal_deg_block; ETA_AX]);;

(* A high-priced block in an n-copy scene *)
let beal_deg_scene_good = new_definition
 `beal_deg_scene_good (L:beal_pm) (X:idx->bool) (u:I->bool) (J:M->bool)
                      (C:beal_scene) (s:I->M->real) (e:real) (n:num)
                      (d:M->I->num) <=>
    rh_bot_le
      (SOME (&n * (beal_cone_body_ord L X
                     (beal_deg_scene_body L X J C
                        (beal_deg_scene_raw L X u C s)) - e)))
      (beal_deg_stage_val L (ixpow X n) J (\j. beal_deg_keys n u (d j))
         (beal_deg_scene_stage L X C n)
         (beal_deg_block L n u s d (beal_deg_scene_data C n)))`;;

let BEAL_DEG_SCENE_CHOOSE_N = prove
 (`!(u:I->bool) (J:M->bool) w (m:num) e.
        FINITE u /\ FINITE J /\ &0 < e
        ==> ?n:num. 0 < n /\
                    w * log (&(((n * m + 1) EXP CARD u) EXP CARD J)) <=
                    &n * e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = w * &(CARD (J:M->bool)) * &(CARD (u:I->bool))` THEN
  MP_TAC(SPEC `&m` BEAL_GAUSS_TENDSTO_LOG_LINEAR) THEN
  REWRITE_TAC[REAL_POS; REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `e / (abs c + &1)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N + 1`)) THEN
  REWRITE_TAC[LE_ADD] THEN DISCH_TAC THEN
  EXISTS_TAC `N + 1` THEN REWRITE_TAC[ARITH_RULE `0 < N + 1`; GSYM REAL_OF_NUM_POW] THEN
  SUBGOAL_THEN `&0 < &((N + 1) * m + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_POW; REAL_POW_LT; REAL_ARITH `w * a * b * l:real = (w * a * b) * l`]
    THEN
  SUBGOAL_THEN `&0 < &(N + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < abs c + &1` ASSUME_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_binary "real_lt" o concl) o
    check (fun th -> free_in `e:real` (concl th) && free_in `c:real` (concl th))) THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LT_LDIV_EQ;
    REAL_ARITH `e / k * n = (e * n) / k`; REAL_LT_RDIV_EQ] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
  MP_TAC(REAL_ARITH
   `c * log ((&N + &1) * &m + &1) <= abs(c * log ((&N + &1) * &m + &1))`) THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN REAL_ARITH_TAC);;

(* A code of a tuple of numbers below N is a weak composition of the sum of  *)
(* its values (for the proof of BEAL_DEG_SCENE_GOOD)                         *)
let BEAL_DEG_BLOCK_CODES = prove
 (`!(n:num) (N:num) k.
        k IN ixpi {r:num | r < n} (\r. ixnums N)
        ==> k IN beal_wc n (nsum {r:num | r < n} (beal_wc_val n k)) /\
            (!r. r < n ==> beal_wc_val n k r < N)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_BASIC_IN_IXPI; IN_ELIM_THM; TR_BASIC_IN_IXNUMS] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->idx` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `f:num->num`) THEN
  SUBGOAL_THEN `k = beal_wc_mk n f` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[beal_wc_mk; TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_WC_MK_IN; NSUM_EQ; BEAL_WC_VAL_MK]);;

(* Generators of the copies of the raw leg indexed by the codes of the       *)
(* exponents below the cardinal of X: BEAL_DEG_SCENE_GEN_RAW with            *)
(* BEAL_CONE_LEG_GEN_POWER_CARD, moved to an index set of idx (for the proof *)
(* of BEAL_DEG_SCENE_GOOD)                                                   *)
let BEAL_DEG_SCENE_GEN_RAW_CODES = prove
 (`!(L:beal_pm) X (u:I->bool) (C:beal_scene) (s:I->M->real) d (n:num) j.
        beal_cone_price_model L /\ FINITE X /\ FINITE u /\
        beal_deg_scene L X u C /\ (!i. i IN u ==> &0 <= s i j)
        ==> beal_cone_leg_gen L (ixpow X n)
              (beal_deg_copies_leg L X (beal_deg_scene_raw L X u C s j) n)
              (ixpi u (\i. ixpi {r:num | r < n} (\r. ixnums (CARD X))))
              (\k x. beal_deg_block L n u s d (beal_deg_scene_data C n) j x k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `u:I->bool`; `C:beal_scene`; `s:I->M->real`;
    `n:num`; `j:M`; `{k:num | k < CARD (X:idx->bool)}`; `\k:num. k`]
   BEAL_DEG_SCENE_GEN_RAW) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_GEN_POWER_CARD; BEAL_DEG_SCENE_INPUT_INT];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:num->I->num`,`:B`] BEAL_CONE_LEG_GEN_REINDEX) THEN
  MAP_EVERY EXISTS_TAC
   [`{k:num->I->num | !r i. r < n /\ i IN (u:I->bool)
                            ==> k r i IN {k:num | k < CARD (X:idx->bool)}}`;
    `\(k:num->I->num) (x:idx).
        beal_deg_entry (L:beal_pm) n (u:I->bool) (s:I->M->real) j
          (beal_deg_scene_data (C:beal_scene) n) (\r i. k r i) x`] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `kk:num->I->num` THEN DISCH_TAC THEN
    EXISTS_TAC `ixfun (u:I->bool) (\i. beal_wc_mk n (\r:num. (kk:num->I->num) r i))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI] THEN X_GEN_TAC `i:I` THEN
      DISCH_TAC THEN SIMP_TAC[beal_wc_mk; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT;
        IN_ELIM_THM] THEN
      ASM_SMT_TAC[TR_BASIC_IN_IXNUMS];
      REWRITE_TAC[FUN_EQ_THM; beal_deg_block; beal_deg_entry] THEN
      ASM_SMT_TAC[RING_PRODUCT_EQ; beal_deg_parts; TR_BASIC_IXAPP_IXFUN;
        BEAL_WC_VAL_MK]];
    X_GEN_TAC `k:idx` THEN DISCH_TAC THEN
    EXISTS_TAC `beal_deg_parts n (u:I->bool) k` THEN ASM_SIMP_TAC[beal_deg_parts;
      BEAL_DEG_BLOCK_CODES; TR_BASIC_IXAPP_IN_IXPI; beal_deg_block; ETA_AX]]);;

(* The arithmetic of the option-valued prices in the proof of                *)
(* BEAL_DEG_SCENE_GOOD                                                       *)
let BEAL_DEG_BLOCK_BOT_PROJ = prove
 (`!v1 v2 a b c.
        rh_bot_le v1 v2 /\ b <= c
        ==> rh_bot_le (SOME a) (rh_bot_add v1 (SOME b))
            ==> rh_bot_le (SOME (a - c)) v2`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE; rh_bot_add] THEN REAL_ARITH_TAC);;

let BEAL_DEG_SCENE_GOOD = prove
 (`!(L:beal_pm) X (u:I->bool) (J:M->bool) (C:beal_scene) s e.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        FINITE u /\ FINITE J /\ beal_deg_scene L X u C /\
        (!i j. i IN u /\ j IN J ==> &0 <= s i j) /\ &0 < e
        ==> ?n:num. 0 < n /\ ?d. beal_deg_scene_good L X u J C s e n d`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `tt = (vec 0:real^2) INSERT
         (tr_tensor_layout_supp
            (beal_cone_fam_lay
               (beal_cone_body_out (L:beal_pm) X
                  (beal_deg_scene_base L X (C:beal_scene)))) UNION
          IMAGE (beal_deg_scene_h C) (J:M->bool))` THEN
  SUBGOAL_THEN `FINITE (tt:real^2->bool) /\ ~(tt = {})` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; FINITE_UNION; FINITE_IMAGE; TR_TENSOR_LAYOUT_FINITE_SUPP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:I->bool`; `J:M->bool`; `tr_tensor_flat_width (tt:real^2->bool)`;
    `CARD (X:idx->bool)`; `e:real`] BEAL_DEG_SCENE_CHOOSE_N) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `D = ixpi (u:I->bool)
          (\i. ixpi {r:num | r < n} (\r. ixnums (CARD (X:idx->bool))))` THEN
  ABBREV_TAC
   `A = ixpi (u:I->bool) (\i. ixnums (n * CARD (X:idx->bool) + 1))` THEN
  ABBREV_TAC `S = beal_deg_scene_stage (L:beal_pm) X (C:beal_scene) n` THEN
  ABBREV_TAC
   `f = beal_deg_block (L:beal_pm) n (u:I->bool) (s:I->M->real)
          (\(j:M) (i:I). 0) (beal_deg_scene_data (C:beal_scene) n)` THEN
  SUBGOAL_THEN `FINITE (ixpow (X:idx->bool) n) /\ ~(ixpow X n = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; BEAL_DEG_IXPOW_NONEMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (D:idx->bool) /\ FINITE (A:idx->bool) /\ ~(A = {})`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["D"; "A"] THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPI; FINITE_NUMSEG_LT;
                 TR_BASIC_FINITE_IXNUMS; TR_BASIC_IXPI_EQ_EMPTY] THEN
    ASM_SMT_TAC[TR_BASIC_IN_IXNUMS];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_deg_stage (L:beal_pm) (ixpow X n) (S:beal_stage)`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[BEAL_DEG_SCENE_STAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!E:M->idx->bool. beal_deg_lines (L:beal_pm) (ixpow X n) (J:M->bool) E f`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN
    REWRITE_TAC[beal_deg_lines; beal_deg_block; beal_deg_entry; RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_deg_stage_val (L:beal_pm) (ixpow X n) (J:M->bool) (\j:M. (D:idx->bool))
                       S f =
    SOME (&n * beal_cone_body_ord L X
                 (beal_deg_scene_body L X J (C:beal_scene)
                    (beal_deg_scene_raw L X (u:I->bool) C (s:I->M->real))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM BEAL_DEG_SCENE_ORD_COPIES; BEAL_DEG_SCENE_RAW] THEN
    SUBGOAL_THEN `beal_deg_scene_h (C:beal_scene) = beal_deg_stage_h (S:beal_stage)`
    SUBST1_TAC THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[BEAL_DEG_SCENE_STAGE_H]; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_DEG_STAGE_VAL_EQ_ORD THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_DEG_COPIES_LEG; BEAL_DEG_SCENE_RAW];
      ASM_SMT_TAC[BEAL_DEG_COPIES; BEAL_DEG_SCENE_BASE];
      ASM_SMT_TAC[BEAL_DEG_SCENE_STAGE_GEN];
      ASM_SMT_TAC[BEAL_DEG_SCENE_COPIES_SEP];
      X_GEN_TAC `j:M` THEN DISCH_TAC THEN
      MAP_EVERY EXPAND_TAC ["f"; "D"] THEN
      MATCH_MP_TAC BEAL_DEG_SCENE_GEN_RAW_CODES THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `ixpow (X:idx->bool) n`; `J:M->bool`;
    `\j:M. (D:idx->bool)`; `S:beal_stage`; `A:idx->bool`; `tt:real^2->bool`;
    `\(j:M) (k:idx).
        ixfun (u:I->bool)
          (\i. Ixn (nsum {r:num | r < n} (beal_wc_val n (ixapp u k i))))`;
    `f:M->idx->idx->A`] BEAL_DEG_STAGE_PROJ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "S" THEN
      REWRITE_TAC[beal_deg_scene_stage; beal_deg_stage_c; beal_cone_fam_tpi;
                  beal_cone_fam_lay; beal_cone_fam_comap] THEN
      MP_TAC(ISPECL
       [`{r:num | r < n}`;
        `\r:num. beal_cone_fam_lay
                   (beal_cone_body_out (L:beal_pm) X
                      (beal_deg_scene_base L X (C:beal_scene)))`]
       TR_TENSOR_LAYOUT_SUPP_PI) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; beal_cone_fam_lay] THEN
      EXPAND_TAC "tt" THEN REWRITE_TAC[beal_cone_fam_lay; UNIONS_GSPEC] THEN
      SET_TAC[];
      ASM_SMT_TAC[BEAL_DEG_SCENE_STAGE_H; IN_IMAGE];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      EXPAND_TAC "A" THEN ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI] THEN
      X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      REWRITE_TAC[TR_BASIC_IN_IXNUMS; TR_BASIC_IDX_INJ] THEN
      EXISTS_TAC `nsum {r:num | r < n} (beal_wc_val n (ixapp (u:I->bool) k i))` THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(ARITH_RULE `a <= b ==> a < b + 1`) THEN
      MP_TAC(ISPECL [`{r:num | r < n}`; `beal_wc_val n (ixapp (u:I->bool) k i)`;
                     `CARD (X:idx->bool)`] NSUM_BOUND) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`n:num`; `CARD (X:idx->bool)`; `ixapp (u:I->bool) k i`]
        BEAL_DEG_BLOCK_CODES) THEN
      ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:M->idx` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `dd = \(j:M) (i:I). @m:num. ixapp (u:I->bool) ((a:M->idx) j) i = Ixn m` THEN
  EXISTS_TAC `dd:M->I->num` THEN
  REWRITE_TAC[beal_deg_scene_good; REAL_SUB_LDISTRIB] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = "rh_bot_add"))
        (concl th))) THEN
  MATCH_MP_TAC BEAL_DEG_BLOCK_BOT_PROJ THEN CONJ_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `CARD (A:idx->bool) = (n * CARD (X:idx->bool) + 1) EXP CARD (u:I->bool)`
    SUBST1_TAC THENL
     [EXPAND_TAC "A" THEN
      ASM_SIMP_TAC[TR_BASIC_CARD_IXPI; TR_BASIC_FINITE_IXNUMS;
                   TR_BASIC_CARD_IXNUMS; NPRODUCT_CONST];
      ASM_REWRITE_TAC[]]] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_DEG_STAGE_VAL_MONO THEN
  ASM_SIMP_TAC[BEAL_DEG_KEYS_FINITE; BEAL_DEG_BLOCK] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[beal_deg_lines; RING_0];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `ixfun (u:I->bool)
      (\i. Ixn (nsum {r:num | r < n} (beal_wc_val n (ixapp u k i)))) =
    (a:M->idx) j` THEN
  ASM_REWRITE_TAC[] THENL
   [W(fun (asl,w) -> MP_TAC(ISPECL
      [`L:beal_pm`; `ixpow (X:idx->bool) n`; rand(rand w)]
      BEAL_CONE_LEG_SPANS_SUBSET_SELF)) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `k:idx` THEN
    CONJ_TAC THENL
     [ALL_TAC; EXPAND_TAC "f" THEN REWRITE_TAC[beal_deg_block]] THEN
    SUBGOAL_THEN
     `!i:I. i IN u
            ==> (dd:M->I->num) j i =
                nsum {r:num | r < n} (beal_wc_val n (ixapp u k i))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN];
      ALL_TAC] THEN
    REWRITE_TAC[beal_deg_keys] THEN
    UNDISCH_TAC `(k:idx) IN D` THEN EXPAND_TAC "D" THEN
    REWRITE_TAC[TR_BASIC_IN_IXPI] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:I->idx`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    EXISTS_TAC `g:I->idx` THEN REWRITE_TAC[] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:I` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `dd:M->I->num`)) (concl th))) THEN
    ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`n:num`; `CARD (X:idx->bool)`; `(g:I->idx) i`]
      BEAL_DEG_BLOCK_CODES) THEN
    ASM_SIMP_TAC[TR_BASIC_IN_IXPI];
    W(fun (asl,w) -> MP_TAC(ISPECL
      [`L:beal_pm`; `ixpow (X:idx->bool) n`; rand(rand w)]
      BEAL_CONE_LEG_SUBMODULE_SPAN)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[beal_deg_block; beal_deg_entry; RING_PRODUCT];
      SIMP_TAC[beal_cone_leg_submodule]]]);;

(* The block at the scores t is the block at the scores s times the product  *)
(* of the powers of the quotients of the scalars (for the proof of           *)
(* BEAL_DEG_SCENE_GOOD_PERTURB)                                              *)
let BEAL_DEG_BLOCK_SCALE = prove
 (`!(L:beal_pm) X (u:I->bool) (n:num) (s:I->M->real) t d w j x m.
        beal_cone_price_model L /\ FINITE u /\ beal_deg_data L X u n w /\
        x IN ixpow X n /\ m IN beal_deg_keys n u (d j)
        ==> beal_deg_block L n u t d w j x m =
            ring_mul (beal_cone_pm_ring L)
              (ring_product (beal_cone_pm_ring L) u
                 (\i. ring_pow (beal_cone_pm_ring L)
                        (ring_mul (beal_cone_pm_ring L)
                           (beal_cone_pm_scl L (t i j))
                           (ring_inv (beal_cone_pm_ring L)
                              (beal_cone_pm_scl L (s i j))))
                        (d j i)))
              (beal_deg_block L n u s d w j x m)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_DEG_BLOCK_EQ; beal_deg_block_mon; RESTRICTION] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_FIELD) THEN
  ABBREV_TAC `R = beal_cone_pm_ring (L:beal_pm)` THEN
  SUBGOAL_THEN
   `!i:I. beal_cone_pm_scl (L:beal_pm) ((s:I->M->real) i j) IN
          ring_carrier (R:A ring) /\
          ~(beal_cone_pm_scl L (s i j) = ring_0 R) /\
          beal_cone_pm_scl L ((t:I->M->real) i j) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    ASM_SIMP_TAC[BEAL_CONE_PM_SCL; BEAL_CONE_PM_SCL_NE_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(i:I) (r:num). i IN u /\ r < n
                    ==> (w:idx->I->num->A) x i r IN ring_carrier R`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_deg_data];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_PRODUCT_MUL o rand o snd) THEN
  ASM_SIMP_TAC[RING_POW; RING_PRODUCT; RING_MUL; RING_INV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `nsum {r:num | r < n} (beal_wc_val n (ixapp (u:I->bool) m i)) =
    (d:M->I->num) j i`
  (SUBST1_TAC o SYM) THENL
   [ASM_SMT_TAC[BEAL_WC_SUM; TR_BASIC_IXAPP_IN_IXPI; beal_deg_keys];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM BEAL_DEG_SUMS_RING_PRODUCT_POW_NSUM; FINITE_NUMSEG_LT; RING_MUL;
    RING_INV] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_PRODUCT_MUL o rand o snd) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; FINITE_NUMSEG_LT; IN_ELIM_THM; RING_INV] THEN
  ASM_SMT_TAC[RING_PRODUCT_EQ; RING_MUL_POW; RING_MUL;
    BEAL_DEG_SUMS_FIELD_SCALE; RING_INV]);;

(* An option-valued price between two real bounds                            *)
let BEAL_DEG_BLOCK_BOT_SANDWICH = prove
 (`!v a b c. rh_bot_le (SOME a) v /\ rh_bot_le (rh_bot_add v (SOME b)) (SOME c)
             ==> a + b <= c`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE; rh_bot_add] THEN REAL_ARITH_TAC);;

(* The block degrees per copy give approximate negative subgradients in      *)
(* score                                                                     *)
let BEAL_DEG_SCENE_GOOD_PERTURB = prove
 (`!(L:beal_pm) X (u:I->bool) (J:M->bool) (C:beal_scene) s (n:num) d e t.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        FINITE u /\ FINITE J /\ beal_deg_scene L X u C /\ ~(n = 0) /\
        beal_deg_scene_good L X u J C s e n d /\
        (!i j. i IN u /\ j IN J ==> &0 <= t i j)
        ==> beal_cone_body_ord L X
              (beal_deg_scene_body L X J C (beal_deg_scene_raw L X u C s)) -
            e +
            sum J (\j. sum u (\i. &(d j i) / &n * (s i j - t i j))) <=
            beal_cone_body_ord L X
              (beal_deg_scene_body L X J C (beal_deg_scene_raw L X u C t))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_SLIDE_AV) THEN
  ABBREV_TAC
   `c = \(j:M) (i:I). ring_mul (beal_cone_pm_ring (L:beal_pm))
                        (beal_cone_pm_scl L ((t:I->M->real) i j))
                        (ring_inv (beal_cone_pm_ring L)
                           (beal_cone_pm_scl L ((s:I->M->real) i j)))` THEN
  SUBGOAL_THEN
   `!(j:M) (i:I). (c j i:A) IN ring_carrier (beal_cone_pm_ring (L:beal_pm)) /\
                  beal_cone_pm_av L (c j i) = exp(s i j - t i j)`
  STRIP_ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "c" THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; BEAL_CONE_PM_SCL; ABSOLUTE_VALUE_MUL;
      ABSOLUTE_VALUE_INV; BEAL_CONE_PM_AV_SCL; REAL_EXP_NEG; REAL_INV_INV; real_sub;
      REAL_EXP_ADD] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `a = \j:M. ring_product (beal_cone_pm_ring (L:beal_pm)) (u:I->bool)
               (\i. ring_pow (beal_cone_pm_ring L) (c j i:A)
                             ((d:M->I->num) j i))` THEN
  SUBGOAL_THEN
   `!j:M. (a j:A) IN ring_carrier (beal_cone_pm_ring (L:beal_pm)) /\
          beal_cone_pm_av L (a j) =
          exp(sum (u:I->bool) (\i. &((d:M->I->num) j i) * (s i j - t i j)))`
  STRIP_ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "a" THEN ASM_SIMP_TAC[RING_PRODUCT;
      ABSOLUTE_VALUE_RING_PRODUCT; RING_POW; ABSOLUTE_VALUE_POW; REAL_EXP_SUM;
      GSYM REAL_EXP_N];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:M. ~((a j:A) = ring_0 (beal_cone_pm_ring (L:beal_pm)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_0; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `ixpow (X:idx->bool) n`; `J:M->bool`;
    `\j:M. beal_deg_keys n (u:I->bool) ((d:M->I->num) j)`;
    `beal_deg_scene_stage (L:beal_pm) X (C:beal_scene) n`;
    `beal_deg_block (L:beal_pm) n (u:I->bool) (s:I->M->real) d
                    (beal_deg_scene_data (C:beal_scene) n)`;
    `beal_deg_block (L:beal_pm) n (u:I->bool) (t:I->M->real) d
                    (beal_deg_scene_data (C:beal_scene) n)`;
    `a:M->A`] BEAL_DEG_STAGE_VAL_SCALE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; BEAL_DEG_KEYS_FINITE; BEAL_DEG_BLOCK] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[BEAL_DEG_SCENE_STAGE]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`j:M`; `x:idx`; `m:idx`] THEN STRIP_TAC THEN
    EXPAND_TAC "a" THEN EXPAND_TAC "c" THEN
    MATCH_MP_TAC BEAL_DEG_BLOCK_SCALE THEN EXISTS_TAC `X:idx->bool` THEN
    ASM_SMT_TAC[BEAL_DEG_SCENE_DATA];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `u:I->bool`; `J:M->bool`; `C:beal_scene`;
    `t:I->M->real`; `d:M->I->num`; `n:num`] BEAL_DEG_SCENE_BLOCK_LE) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_deg_scene_good]) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_DEG_BLOCK_BOT_SANDWICH) THEN
  ASM_SIMP_TAC[LOG_EXP] THEN
  SUBGOAL_THEN `&0 < &n` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < n <=> ~(n = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum (J:M->bool)
        (\j. sum (u:I->bool) (\i. &((d:M->I->num) j i) * (s i j - t i j))) =
    &n * sum J (\j. sum u (\i. &(d j i) / &n * (s i j - t i j)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:M` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:I` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(&n = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_ADD_LDISTRIB; REAL_LE_LMUL_EQ]);;

type_invention_error := false;;
