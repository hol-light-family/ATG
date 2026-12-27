(* ========================================================================= *)
(* A stage (a context family c and sites h j of the lines), the tensors of   *)
(* a tuple of lines of observations placed at the sites and joined with the  *)
(* context (beal_deg_stage_fam), their price (beal_deg_stage_val, a real     *)
(* number or the bottom element), the action of tuples of invertible         *)
(* matrices on the lines, the behaviour of the price under scaling,          *)
(* generation, spans, reindexing, projection to a block, matrices of         *)
(* bounded size and midpoints of diagonal scalings, and the determinant      *)
(* price inequality BEAL_DEG_STAGE_DET: for a set of tuples of lines closed  *)
(* under a family of isometries that passes the span test, a lower bound r   *)
(* of the price of one member and an upper bound t of the prices after a     *)
(* matrix A satisfy r + sum (lcd (A j) / card (D j) - loss j) <= t.          *)
(*                                                                           *)
(*   a stage                       S:beal_stage (a pair) with                *)
(*                                 beal_deg_stage L X S                      *)
(*   its context, its sites        beal_deg_stage_c S, beal_deg_stage_h S    *)
(*   a tuple of lines              f:M->idx->idx->A with                     *)
(*                                 beal_deg_lines L X J D f                  *)
(*   the action of matrices        beal_deg_lines_act L D f A                *)
(*   the tensors of a stage        beal_deg_stage_fam L J D S f              *)
(*   their price                   beal_deg_stage_val L X J D S f            *)
(* Theorems: BEAL_DEG_LINES_ACT_ONE, _ACT_MUL, _ACT_DIA;                     *)
(* BEAL_DEG_STAGE_TOTAL_APPLY, _VAL_SCALE, _VAL_EQ_ORD, _VAL_MONO,           *)
(* _VAL_LE_ORD, _VAL_LE_REINDEX, _PROJ, _VAL_ACT_LE, _VAL_HALF,              *)
(* _VAL_MID_AUX, _VAL_MID, _COMPARE, _SUP_REAL, _DET.                        *)
(*                                                                           *)
(* Encoding (matrices as in Beal/beal_degree_determinant.ml).                *)
(* - A stage is the PAIR S = (c,h) : beal_stage = beal_fam#(M->real^2),      *)
(*   with accessors and the validity predicate beal_deg_stage L X S (c is a  *)
(*   family on X over the field).                                            *)
(* - The index set of the lines is a finite set J:M->bool of any type M;     *)
(*   the index sets of the single lines are D:M->idx->bool with              *)
(*   FINITE (D j) for j IN J. The D j are sets of idx because they are       *)
(*   formats of layouts (the atoms of beal_deg_stage_fam);                   *)
(*   beal_deg_keys n u d of Beal/beal_degree_action.ml is one.               *)
(* - A tuple of lines is f:M->idx->idx->A (line j, assignment x, index k)    *)
(*   with beal_deg_lines L X J D f: values in the carrier for j IN J,        *)
(*   x IN X, k IN D j. Lines are NOT normalized (they are coefficient        *)
(*   functions of families): an EQUATION between lines or between vectors    *)
(*   f j x (BEAL_DEG_LINES_ACT_ONE, _ACT_MUL, _ACT_DIA, and the equations    *)
(*   among the hypotheses of the theorems on the price) is the equation of   *)
(*   the values at all j IN J, x IN X, k IN D j, and                         *)
(*   BEAL_DEG_STAGE_VAL_CONGR, BEAL_DEG_LINES_ACT_CONGR say that the price   *)
(*   and the action depend on the lines on the carriers only.                *)
(* - A tuple of invertible matrices is A:M->idx->idx->A in group_carrier     *)
(*   (beal_deg_glt (beal_cone_pm_ring L) J D); products and the unit are     *)
(*   group_mul, group_id of that group; the tuple of the diagonal matrices   *)
(*   of r is beal_deg_dias .. J D r with r j i units; the matrix A j         *)
(*   applied to the vector f j x is rmatrix_apply .. (D j) (D j) (A j)       *)
(*   (f j x). beal_deg_size, _iso, _sp, _lcd, _span_test are taken with      *)
(*   k = beal_cone_pm_ring L, v = beal_cone_pm_av L.                         *)
(* - beal_deg_stage_val has values in real option (the reals with a bottom   *)
(*   element), with rh_bot_le, rh_bot_add, rh_bot_max                        *)
(*   (Tensor/rh_price_defs.ml), SOME for the reals and NONE for the bottom;  *)
(*   the price of a tensor TT on a layout D is beal_cone_pm_price L D TT     *)
(*   (as in Beal/beal_cone_ordinary.ml).                                     *)
(* - The index set of beal_deg_stage_fam L J D S f is the format             *)
(*   ixprod (beal_cone_fam_idx (beal_deg_stage_c S)) (ixpi J D)              *)
(*   (BEAL_DEG_STAGE_FAM_IDX); the components of an index p are ixfst p      *)
(*   and ixapp J (ixsnd p) j.                                                *)
(* - That \x. f j x k is in the span over the integers of the functions      *)
(*   \x. g j x i is membership in                                            *)
(*   beal_cone_leg_span L X {(\x. g j x i) | i | i IN E j} (with the bound   *)
(*   variable i named: without | i | the set abstraction would bind j too);  *)
(*   a leg M j is the set of its functions.                                  *)
(* - A permutation of X is e with BIJ e X X; that the context pulled back    *)
(*   along e simulates the context is                                        *)
(*   beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L) X          *)
(*   (beal_cone_fam_comap (beal_deg_stage_c S) e) (beal_deg_stage_c S).      *)
(* - BEAL_DEG_STAGE_PROJ: the finite nonempty set of labels is A:C->bool of  *)
(*   any type; the labels are label:M->idx->C with values in A; the choice   *)
(*   is d:M->C with d j IN A for j IN J; the finite set of points of the     *)
(*   plane is s:real^2->bool with FINITE s; the width is                     *)
(*   tr_tensor_flat_width; the support of the layout of the context is       *)
(*   tr_tensor_layout_supp (beal_cone_fam_lay ..); the number of the         *)
(*   functions from J to A is written CARD A EXP CARD J (its value for       *)
(*   finite J and A).                                                        *)
(* - A set of tuples of lines (BEAL_DEG_STAGE_COMPARE, _SUP_REAL, _DET) is   *)
(*   indexed by a set ws:V->bool of any type V, with f:V->M->idx->idx->A;    *)
(*   the isometries are indexed by gs:G->bool with U:G->M->idx->idx->A,      *)
(*   U g in the carrier of the product group, as in BEAL_DEG_DET_BOUND.      *)
(* - The logarithm of beal_cone_pm_av L (a j) for a j not zero is log (the   *)
(*   argument is positive), as in Beal/beal_gauss_diagonal.ml; that d is     *)
(*   pure on the layout M is tr_tensor_layout_pure (beal_cone_pm_ring L) M   *)
(*   d; tensors are named TT.                                                *)
(* - BEAL_DEG_STAGE_TOTAL_APPLY holds for every p, without hypotheses: it    *)
(*   is the definition.                                                      *)
(* - BEAL_DEG_STAGE_VAL_SCALE: beal_deg_lines is a hypothesis for f only     *)
(*   (for g it follows from the equation between g and f).                   *)
(* - Few hypotheses: BEAL_DEG_LINES_ACT (none), BEAL_DEG_STAGE_FAM (no       *)
(*   price model, no beal_deg_lines), BEAL_DEG_STAGE_VAL_CONGR (no           *)
(*   finiteness of X, no beal_deg_stage, no beal_deg_lines).                 *)
(* Further theorems: BEAL_DEG_LINES_ACT, BEAL_DEG_STAGE_FAM (validity of the *)
(* action and of the tensors); BEAL_DEG_STAGE_FAM_IDX (the index set of the  *)
(* tensors); BEAL_DEG_LINES_APPLY_RESTRICTION, BEAL_DEG_LINES_ACT_CONGR,     *)
(* BEAL_DEG_STAGE_VAL_CONGR (congruence).                                    *)
(* Inputs: Beal/beal_degree_determinant.ml (beal_deg_glt, _dias,             *)
(* _span_test, _matrix_price, BEAL_DEG_DET_BOUND; through it                 *)
(* Beal/beal_degree_singular_values.ml); Beal/beal_cone_batch.ml             *)
(* (BEAL_CONE_BODY_GEN_SUM; through it families, bodies, legs, sites);       *)
(* Beal/beal_cone_ordinary.ml (BEAL_CONE_PROOF_VAL_ORD, _VAL_LE_OF_SIM);     *)
(* Beal/beal_gauss_diagonal.ml (BEAL_CONE_PM_DIAG, for                       *)
(* BEAL_DEG_STAGE_VAL_HALF); Tensor/tr_tensor_layout_restrictions.ml and     *)
(* Tensor/rh_price_sum.ml (RH_PRICE_EXISTS_TERM for BEAL_DEG_STAGE_PROJ)     *)
(* through Beal/beal_prelude.ml; Beal/beal_degree_tensor_a.ml (support       *)
(* lemmas of the proofs).                                                    *)
(* Proofs. BEAL_DEG_STAGE_VAL_EQ_ORD: from BEAL_CONE_BODY_GEN_ADD,           *)
(* _GEN_SUM, BEAL_CONE_LEG_GEN_AT_SITE and BEAL_CONE_PROOF_VAL_ORD.          *)
(* BEAL_DEG_STAGE_VAL_MID: from BEAL_DEG_STAGE_VAL_MID_AUX with              *)
(* BEAL_DEG_LINES_ACT_DIA and BEAL_DEG_STAGE_VAL_CONGR.                      *)
(* BEAL_DEG_STAGE_VAL_LE_ORD: from BEAL_DEG_STAGE_VAL_EQ_ORD and             *)
(* BEAL_DEG_STAGE_VAL_MONO, with the generators indexed by sets of idx that  *)
(* BEAL_CONE_ATSITE_EXISTS_GEN gives. BEAL_DEG_STAGE_VAL_MONO repeats the    *)
(* proof of BEAL_CONE_LEG_GEN_SIM for a span without unit                    *)
(* (BEAL_DEG_TENSOR_ATOM_SIM, from BEAL_CONE_ATSITE_SPAN_COEFF);             *)
(* BEAL_DEG_STAGE_PROJ sums over the functions J -> A that are ARB outside   *)
(* J (CARD_FUNSPACE);                                                        *)
(* BEAL_DEG_STAGE_SUP_REAL uses REAL_COMPLETE on the real values of the      *)
(* prices; BEAL_DEG_STAGE_DET chooses the envelope P by SKOLEM_THM from      *)
(* BEAL_DEG_STAGE_SUP_REAL on the carrier of the product group.              *)
(* Lemmas: BEAL_DEG_TENSOR_IDX, _LAY, _SUPP (index set, layout and support   *)
(* of beal_deg_stage_fam), BEAL_DEG_TENSOR_DIA_VAL, _DIA_PURE (the price     *)
(* after a diagonal action as the price of a pointwise product with a pure   *)
(* tensor), BEAL_DEG_TENSOR_VAL_ACT_MUL, _VAL_ACT_ONE                        *)
(* (BEAL_DEG_LINES_ACT_MUL and _ACT_ONE under beal_deg_stage_val); in        *)
(* Beal/beal_degree_tensor_a.ml the lemmas that do not mention the           *)
(* constants of this file (BEAL_DEG_TENSOR_FLEX, _ATOM_SIM, _ATOM_FAM,       *)
(* _SPAN_SUM, _CANCEL and five facts on real option).                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 37 of the 38 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_degree_determinant.ml";;
needs "Beal/beal_cone_batch.ml";;
needs "Beal/beal_cone_ordinary.ml";;
needs "Beal/beal_gauss_diagonal.ml";;
needs "Beal/beal_degree_tensor_a.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Stages and lines.                                                         *)
(* ------------------------------------------------------------------------- *)

(* The type of a stage: a family and the sites of the lines.                 *)
new_type_abbrev("beal_stage",`:beal_fam#(M->real^2)`);;

let beal_deg_stage_c = new_definition
 `beal_deg_stage_c (S:beal_stage) = FST S`;;

let beal_deg_stage_h = new_definition
 `beal_deg_stage_h (S:beal_stage) = SND S`;;

(* A stage on X: its context is a family on X *)
let beal_deg_stage = new_definition
 `beal_deg_stage (L:beal_pm) (X:idx->bool) (S:beal_stage) <=>
    beal_cone_fam (beal_cone_pm_ring L) X (beal_deg_stage_c S)`;;

(* A tuple of lines: the values lie in the carrier *)
let beal_deg_lines = new_definition
 `beal_deg_lines (L:beal_pm) (X:idx->bool) (J:M->bool) (D:M->idx->bool)
                 (f:M->idx->idx->A) <=>
    !j x k. j IN J /\ x IN X /\ k IN D j
            ==> f j x k IN ring_carrier (beal_cone_pm_ring L)`;;

let beal_deg_lines_act = new_definition
 `beal_deg_lines_act (L:beal_pm) (D:M->idx->bool) (f:M->idx->idx->A)
                     (A:M->idx->idx->A) =
    \j x. rmatrix_apply (beal_cone_pm_ring L) (D j) (D j) (A j) (f j x)`;;

(* The action gives a tuple of lines. No hypothesis is needed: the entries   *)
(* are ring sums                                                             *)
let BEAL_DEG_LINES_ACT = prove
 (`!(L:beal_pm) X (J:M->bool) D f A.
        beal_deg_lines L X J D (beal_deg_lines_act L D f A)`,
  REPEAT GEN_TAC THEN SIMP_TAC[beal_deg_lines; beal_deg_lines_act; rmatrix_apply;
    RESTRICTION; RING_SUM]);;

(* A matrix reads a vector on its index set only (lines are not normalized,  *)
(* the vectors of Library/rmatrix.ml are)                                    *)
let BEAL_DEG_LINES_APPLY_RESTRICTION = prove
 (`!(k:A ring) (s:idx->bool) (t:idx->bool) a v.
        rmatrix_apply k s t a (RESTRICTION t v) = rmatrix_apply k s t a v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rmatrix_apply] THEN AP_TERM_TAC THEN
  ABS_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION]);;

(* The action depends on the line on its index set only *)
let BEAL_DEG_LINES_ACT_CONGR = prove
 (`!(L:beal_pm) (D:M->idx->bool) f g A j x.
        (!k. k IN D j ==> f j x k = g j x k)
        ==> beal_deg_lines_act L D f A j x = beal_deg_lines_act L D g A j x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_lines_act; rmatrix_apply] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[RING_SUM_EQ]);;

let BEAL_DEG_LINES_ACT_ONE = prove
 (`!(L:beal_pm) X (J:M->bool) D f j x k.
        beal_cone_price_model L /\ (!j. j IN J ==> FINITE (D j)) /\
        beal_deg_lines L X J D f /\ j IN J /\ x IN X /\ k IN D j
        ==> beal_deg_lines_act L D f
              (group_id (beal_deg_glt (beal_cone_pm_ring L) J D)) j x k =
            f j x k`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_deg_lines_act; BEAL_DEG_GLT_ID; RESTRICTION] THEN
  ASM_SMT_TAC[BEAL_DEG_LINES_APPLY_RESTRICTION; RMATRIX_APPLY_1;
    RVECTOR_RESTRICTION; beal_deg_lines; RESTRICTION]);;

let BEAL_DEG_LINES_ACT_MUL = prove
 (`!(L:beal_pm) X (J:M->bool) D f A B j x k.
        beal_cone_price_model L /\ (!j. j IN J ==> FINITE (D j)) /\
        beal_deg_lines L X J D f /\
        A IN group_carrier (beal_deg_glt (beal_cone_pm_ring L) J D) /\
        B IN group_carrier (beal_deg_glt (beal_cone_pm_ring L) J D) /\
        j IN J /\ x IN X /\ k IN D j
        ==> beal_deg_lines_act L D f
              (group_mul (beal_deg_glt (beal_cone_pm_ring L) J D) A B) j x k =
            beal_deg_lines_act L D (beal_deg_lines_act L D f B) A j x k`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_deg_lines_act; BEAL_DEG_GLT_MUL; RESTRICTION] THEN
  AP_THM_TAC THEN
  ASM_SMT_TAC[BEAL_DEG_LINES_APPLY_RESTRICTION; RMATRIX_APPLY_MUL;
    RVECTOR_RESTRICTION; beal_deg_lines; BEAL_DEG_GLT_CARRIER;
    IN_RMATRIX_GENERAL_LINEAR_GROUP]);;

let BEAL_DEG_LINES_ACT_DIA = prove
 (`!(L:beal_pm) X (J:M->bool) D f r j x k.
        beal_cone_price_model L /\ (!j. j IN J ==> FINITE (D j)) /\
        beal_deg_lines L X J D f /\
        (!j i. j IN J /\ i IN D j
               ==> ring_unit (beal_cone_pm_ring L) (r j i)) /\
        j IN J /\ x IN X /\ k IN D j
        ==> beal_deg_lines_act L D f
              (beal_deg_dias (beal_cone_pm_ring L) J D r) j x k =
            ring_mul (beal_cone_pm_ring L) (r j k) (f j x k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(r:M->idx->A) j k IN ring_carrier (beal_cone_pm_ring (L:beal_pm)) /\
    !l. l IN (D:M->idx->bool) j
        ==> (f:M->idx->idx->A) j x l IN ring_carrier (beal_cone_pm_ring L)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_deg_lines; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_deg_lines_act; beal_deg_dias; beal_deg_dia; RESTRICTION;
               rmatrix_apply; rmatrix_diagonal] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (beal_cone_pm_ring (L:beal_pm)) ((D:M->idx->bool) j)
      (\l. if l = k
           then ring_mul (beal_cone_pm_ring L) ((r:M->idx->A) j k)
                         ((f:M->idx->idx->A) j x k)
           else ring_0 (beal_cone_pm_ring L))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The tensors of a stage and their price.                                   *)
(* ------------------------------------------------------------------------- *)

let beal_deg_stage_fam = new_definition
 `beal_deg_stage_fam (L:beal_pm) (J:M->bool) (D:M->idx->bool) (S:beal_stage)
                     (f:M->idx->idx->A) =
    beal_cone_fam_tmul (beal_cone_pm_ring L) (beal_deg_stage_c S)
      (beal_cone_fam_tpi (beal_cone_pm_ring L) J
         (\j. beal_cone_fam_atom (beal_deg_stage_h S j) (D j)
                                 (\k x. f j x k)))`;;

let beal_deg_stage_val = new_definition
 `beal_deg_stage_val (L:beal_pm) (X:idx->bool) (J:M->bool) (D:M->idx->bool)
                     (S:beal_stage) (f:M->idx->idx->A) =
    beal_cone_pm_price L
      (beal_cone_fam_lay (beal_deg_stage_fam L J D S f))
      (beal_cone_fam_total (beal_cone_pm_ring L) X
                           (beal_deg_stage_fam L J D S f))`;;

(* The index set of the tensors of a stage                                   *)
let BEAL_DEG_STAGE_FAM_IDX = prove
 (`!(L:beal_pm) (J:M->bool) D S f.
        FINITE J /\ (!j. j IN J ==> FINITE (D j))
        ==> beal_cone_fam_idx (beal_deg_stage_fam L J D S f) =
            ixprod (beal_cone_fam_idx (beal_deg_stage_c S)) (ixpi J D)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_deg_stage_fam; beal_cone_fam_idx; beal_cone_fam_tmul;
    beal_cone_fam_tpi; beal_cone_fam_lay; beal_cone_fam_atom;
    TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_PI] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC TR_BASIC_IXPI_EQ THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_ATOM]);;

(* The tensors of a stage are a family on X *)
let BEAL_DEG_STAGE_FAM = prove
 (`!(L:beal_pm) X (J:M->bool) D S f.
        FINITE J /\ (!j. j IN J ==> FINITE (D j)) /\ beal_deg_stage L X S
        ==> beal_cone_fam (beal_cone_pm_ring L) X
              (beal_deg_stage_fam L J D S f)`,
  ASM_SIMP_TAC[beal_cone_fam; BEAL_DEG_STAGE_FAM_IDX; beal_deg_stage_fam;
    beal_cone_fam_tmul; beal_cone_fam_coeff; RING_MUL; beal_cone_fam_tpi;
    RING_PRODUCT; beal_deg_stage; TR_BASIC_IXPROD_FST_SND]);;

let BEAL_DEG_STAGE_TOTAL_APPLY = prove
 (`!(L:beal_pm) X (J:M->bool) D S f p.
        beal_cone_fam_total (beal_cone_pm_ring L) X
          (beal_deg_stage_fam L J D S f) p =
        ring_sum (beal_cone_pm_ring L) X
          (\x. ring_mul (beal_cone_pm_ring L)
                 (beal_cone_fam_coeff (beal_deg_stage_c S) x (ixfst p))
                 (ring_product (beal_cone_pm_ring L) J
                    (\j. f j x (ixapp J (ixsnd p) j))))`,
  REWRITE_TAC[beal_cone_fam_total; beal_deg_stage_fam; beal_cone_fam_tmul;
              beal_cone_fam_tpi; beal_cone_fam_atom; beal_cone_fam_coeff]);;

(* The layout of the tensors of a stage does not depend on the lines         *)
let BEAL_DEG_TENSOR_LAY = prove
 (`!(L:beal_pm) (J:M->bool) D S f g.
        beal_cone_fam_lay (beal_deg_stage_fam L J D S g) =
        beal_cone_fam_lay (beal_deg_stage_fam L J D S f)`,
  REWRITE_TAC[beal_deg_stage_fam; beal_cone_fam_tmul; beal_cone_fam_tpi;
              beal_cone_fam_atom; beal_cone_fam_lay]);;

(* The price depends on the lines on the carriers only *)
let BEAL_DEG_STAGE_VAL_CONGR = prove
 (`!(L:beal_pm) X (J:M->bool) D S f g.
        beal_cone_price_model L /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j)) /\
        (!j x k. j IN J /\ x IN X /\ k IN D j ==> g j x k = f j x k)
        ==> beal_deg_stage_val L X J D S g = beal_deg_stage_val L X J D S f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_stage_val] THEN
  SUBST1_TAC(SPEC_ALL BEAL_DEG_TENSOR_LAY) THEN
  MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cone_pm_ring (L:beal_pm)`; `beal_cone_pm_av (L:beal_pm)`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_CONE_PM_PLANE_PRICE; rh_plane_price;
                  RH_PRICE_FLEX_PRICE];
    REWRITE_TAC[beal_cone_fam_total; RING_SUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_cone_fam_lay; GSYM beal_cone_fam_idx;
    BEAL_DEG_STAGE_FAM_IDX] THEN
  X_GEN_TAC `p:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[BEAL_DEG_STAGE_TOTAL_APPLY] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN ASM_SMT_TAC[RING_PRODUCT_EQ;
    TR_BASIC_IXAPP_IN_IXPI; TR_BASIC_IXPROD_FST_SND]);;

(* Lemma: the index set of the tensors of a stage                            *)
let BEAL_DEG_TENSOR_IDX = prove
 (`!(L:beal_pm) (J:M->bool) D S f p.
        FINITE J /\ (!j. j IN J ==> FINITE (D j)) /\
        p IN beal_cone_fam_idx (beal_deg_stage_fam L J D S f)
        ==> ixfst p IN beal_cone_fam_idx (beal_deg_stage_c S) /\
            ixsnd p IN ixpi J D /\
            (!j. j IN J ==> ixapp J (ixsnd p) j IN D j)`,
  ASM_SMT_TAC[BEAL_DEG_STAGE_FAM_IDX; TR_BASIC_IXPROD_FST_SND;
    TR_BASIC_IXAPP_IN_IXPI]);;

let BEAL_DEG_STAGE_VAL_SCALE = prove
 (`!(L:beal_pm) X (J:M->bool) D S f g a.
        beal_cone_price_model L /\ FINITE X /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j)) /\
        beal_deg_stage L X S /\ beal_deg_lines L X J D f /\
        (!j. j IN J
             ==> a j IN ring_carrier (beal_cone_pm_ring L) /\
                 ~(a j = ring_0 (beal_cone_pm_ring L))) /\
        (!j x k. j IN J /\ x IN X /\ k IN D j
                 ==> g j x k = ring_mul (beal_cone_pm_ring L) (a j) (f j x k))
        ==> beal_deg_stage_val L X J D S g =
            rh_bot_add (beal_deg_stage_val L X J D S f)
                       (SOME (sum J (\j. log (beal_cone_pm_av L (a j)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TENSOR_FLEX) THEN
  ABBREV_TAC
   `c = ring_product (beal_cone_pm_ring (L:beal_pm)) (J:M->bool) (a:M->A)` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier (beal_cone_pm_ring (L:beal_pm))`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  REWRITE_TAC[beal_deg_stage_val] THEN
  SUBST1_TAC(SPEC_ALL BEAL_DEG_TENSOR_LAY) THEN
  TRANS_TAC EQ_TRANS
   `beal_cone_pm_price (L:beal_pm)
      (beal_cone_fam_lay (beal_deg_stage_fam L (J:M->bool) D S f))
      (\p. ring_mul (beal_cone_pm_ring L) c
             (beal_cone_fam_total (beal_cone_pm_ring L) X
                (beal_deg_stage_fam L J D S f) p))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
    MAP_EVERY EXISTS_TAC
     [`beal_cone_pm_ring (L:beal_pm)`; `beal_cone_pm_av (L:beal_pm)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; beal_cone_fam_total; RING_SUM];
      ALL_TAC] THEN
    REWRITE_TAC[beal_cone_fam_lay; GSYM beal_cone_fam_idx] THEN
    X_GEN_TAC `p:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[BEAL_DEG_STAGE_TOTAL_APPLY] THEN
    SUBGOAL_THEN
   `(!x. x IN X
         ==> beal_cone_fam_coeff (beal_deg_stage_c (S:beal_stage)) x (ixfst p)
             IN ring_carrier (beal_cone_pm_ring (L:beal_pm))) /\
    (!x j. x IN X /\ j IN (J:M->bool)
           ==> (f:M->idx->idx->A) j x (ixapp J (ixsnd p) j) IN
               ring_carrier (beal_cone_pm_ring L))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_deg_stage; beal_cone_fam; beal_deg_lines;
      BEAL_DEG_TENSOR_IDX];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_PRODUCT];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_product (beal_cone_pm_ring (L:beal_pm)) (J:M->bool)
      (\j. (g:M->idx->idx->A) j x (ixapp J (ixsnd p) j)) =
    ring_mul (beal_cone_pm_ring L) c
      (ring_product (beal_cone_pm_ring L) J
         (\j. (f:M->idx->idx->A) j x (ixapp J (ixsnd p) j)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_MUL; RING_PRODUCT_EQ; BEAL_DEG_TENSOR_IDX];
    ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (r:A ring) c (ring_mul r u w) =
    ring_mul r u (ring_mul r c w)`) THEN
  ASM_SIMP_TAC[RING_PRODUCT];
    W(MP_TAC o PART_MATCH (lhand o rand)
       (ISPECL [`beal_cone_pm_ring (L:beal_pm)`; `beal_cone_pm_av (L:beal_pm)`]
          RH_FLEX_PRICE_VAL_SMUL) o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[beal_cone_fam_total; RING_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [RH_BOT_ADD_SYM] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `&0 < beal_cone_pm_av (L:beal_pm) c` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT; FIELD_UNIT; RING_UNIT_PRODUCT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_LOG_BOT_POS] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`beal_cone_pm_ring (L:beal_pm)`; `beal_cone_pm_av (L:beal_pm)`;
    `J:M->bool`; `a:M->A`] BEAL_DEG_SP_PROD) THEN
  ASM_SIMP_TAC[FIELD_UNIT; beal_deg_sp]]);;

let BEAL_DEG_STAGE_VAL_EQ_ORD = prove
 (`!(L:beal_pm) X (J:M->bool) D S f M b.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j)) /\
        beal_deg_stage L X S /\ beal_deg_lines L X J D f /\
        (!j. j IN J ==> beal_cone_leg L X (M j)) /\
        beal_cone_body L X b /\
        beal_cone_body_gen L X b (beal_deg_stage_c S) /\
        beal_cone_body_sep L X b /\
        (!j. j IN J ==> beal_cone_leg_gen L X (M j) (D j) (\k x. f j x k))
        ==> beal_deg_stage_val L X J D S f =
            SOME (beal_cone_body_ord L X
                    (beal_cone_body_add L X b
                       (beal_cone_body_sum L X J
                          (\j. beal_cone_leg_at_site L X (M j)
                                 (beal_deg_stage_h S j)))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_stage_val] THEN
  ASM_SMT_TAC[BEAL_CONE_PROOF_VAL_ORD; BEAL_CONE_LEG_AT_SITE; BEAL_CONE_BODY_SUM;
    BEAL_CONE_BODY_ADD; beal_deg_stage_fam; BEAL_CONE_BODY_GEN_ADD;
    BEAL_CONE_BODY_GEN_SUM; BEAL_CONE_LEG_GEN_AT_SITE;
    BEAL_CONE_BODY_SEP_ADD_RIGHT]);;

(* Adapts BEAL_CONE_LEG_GEN_SIM to legs without unit *)
let BEAL_DEG_STAGE_VAL_MONO = prove
 (`!(L:beal_pm) X (J:M->bool) D E S f g.
        beal_cone_price_model L /\ FINITE X /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j) /\ FINITE (E j)) /\
        beal_deg_stage L X S /\
        beal_deg_lines L X J D f /\ beal_deg_lines L X J E g /\
        (!j k. j IN J /\ k IN D j
               ==> (\x. f j x k) IN
                   beal_cone_leg_span L X {(\x. g j x i) | i | i IN E j})
        ==> rh_bot_le (beal_deg_stage_val L X J D S f)
                      (beal_deg_stage_val L X J E S g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_stage_val] THEN
  ASM_SMT_TAC[BEAL_CONE_PROOF_VAL_LE_OF_SIM; BEAL_DEG_STAGE_FAM;
    beal_deg_stage_fam; BEAL_CONE_FAM_SIM_TMUL; BEAL_CONE_PM_INT_SUBRING;
    BEAL_CONE_BATCH_TPI_FAM; beal_deg_stage; beal_deg_lines;
    BEAL_CONE_FAM_SIM_REFL; BEAL_CONE_FAM_SIM_TPI; BEAL_DEG_TENSOR_ATOM_FAM;
    BEAL_DEG_TENSOR_ATOM_SIM]);;

let BEAL_DEG_STAGE_VAL_LE_ORD = prove
 (`!(L:beal_pm) X (J:M->bool) D S f M b.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j)) /\
        beal_deg_stage L X S /\ beal_deg_lines L X J D f /\
        (!j. j IN J ==> beal_cone_leg L X (M j)) /\
        beal_cone_body L X b /\
        beal_cone_body_gen L X b (beal_deg_stage_c S) /\
        beal_cone_body_sep L X b /\
        (!j k. j IN J /\ k IN D j ==> (\x. f j x k) IN M j)
        ==> rh_bot_le (beal_deg_stage_val L X J D S f)
              (SOME (beal_cone_body_ord L X
                       (beal_cone_body_add L X b
                          (beal_cone_body_sum L X J
                             (\j. beal_cone_leg_at_site L X (M j)
                                    (beal_deg_stage_h S j))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(GEN `j:M` (DISCH `(j:M) IN J` (ISPECL
   [`L:beal_pm`; `X:idx->bool`; `(M:M->beal_leg) j`]
   BEAL_CONE_ATSITE_EXISTS_GEN))) THEN
  ASM_SIMP_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`E:M->idx->bool`; `g:M->idx->idx->A`] THEN
  DISCH_THEN(LABEL_TAC "gen") THEN
  SUBGOAL_THEN
   `beal_deg_lines (L:beal_pm) X (J:M->bool) E (\j x k. (g:M->idx->idx->A) j k x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_deg_lines; BEAL_CONE_LEG_SPANS_LEG_TYPED;
      BEAL_CONE_LEG_GEN_MEM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `J:M->bool`; `E:M->idx->bool`; `S:beal_stage`;
    `\(j:M) (x:idx) (k:idx). (g:M->idx->idx->A) j k x`; `M:M->beal_leg`;
    `b:beal_body`] BEAL_DEG_STAGE_VAL_EQ_ORD) THEN
  ASM_SIMP_TAC[ETA_AX] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC BEAL_DEG_STAGE_VAL_MONO THEN ASM_SIMP_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "gen" (MP_TAC o SPEC `j:M`) THEN
  ASM_SIMP_TAC[beal_cone_leg_gen; ETA_AX]);;

let BEAL_DEG_STAGE_VAL_LE_REINDEX = prove
 (`!(L:beal_pm) X (J:M->bool) D S f g e.
        beal_cone_price_model L /\ FINITE X /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j)) /\
        beal_deg_stage L X S /\
        beal_deg_lines L X J D f /\ beal_deg_lines L X J D g /\
        BIJ e X X /\
        beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L) X
          (beal_cone_fam_comap (beal_deg_stage_c S) e) (beal_deg_stage_c S) /\
        (!j x k. j IN J /\ x IN X /\ k IN D j ==> f j x k = g j (e x) k)
        ==> rh_bot_le (beal_deg_stage_val L X J D S f)
                      (beal_deg_stage_val L X J D S g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN X ==> (e:idx->idx) x IN X) /\
    (!x y. x IN X /\ y IN X /\ e x = e y ==> x = y) /\
    IMAGE e X = X`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `BIJ (e:idx->idx) X X` THEN
    REWRITE_TAC[BIJ; INJ; SURJ] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_deg_stage_val (L:beal_pm) X (J:M->bool) D S f =
    beal_deg_stage_val L X J D S (\j x k. g j ((e:idx->idx) x) k)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC BEAL_DEG_STAGE_VAL_CONGR THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`;
    `beal_cone_fam_comap
       (beal_deg_stage_fam (L:beal_pm) (J:M->bool) D S g) e`;
    `beal_deg_stage_fam (L:beal_pm) (J:M->bool) D S
       (\j x k. g j ((e:idx->idx) x) k)`]
   BEAL_CONE_PROOF_VAL_LE_OF_SIM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_DEG_STAGE_FAM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_CONE_FAMILY_COMAP; BEAL_DEG_STAGE_FAM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `beal_cone_fam_comap
        (beal_deg_stage_fam (L:beal_pm) (J:M->bool) D S g) e =
      beal_cone_fam_tmul (beal_cone_pm_ring L)
        (beal_cone_fam_comap (beal_deg_stage_c S) e)
        (beal_cone_fam_tpi (beal_cone_pm_ring L) J
           (\j. beal_cone_fam_atom (beal_deg_stage_h S j) (D j)
                                   (\k x. g j (e x) k)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[beal_deg_stage_fam; beal_cone_fam_comap;
                  beal_cone_fam_tmul; beal_cone_fam_tpi; beal_cone_fam_atom;
                  beal_cone_fam_lay; beal_cone_fam_coeff];
      ALL_TAC] THEN
    ASM_SMT_TAC[beal_deg_stage_fam; BEAL_CONE_FAM_SIM_TMUL;
      BEAL_CONE_PM_INT_SUBRING; BEAL_CONE_BATCH_TPI_FAM; BEAL_CONE_FAMILY_COMAP;
      beal_deg_stage; BEAL_CONE_FAM_SIM_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[beal_deg_stage_val] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_cone_fam_comap; beal_cone_fam_lay; beal_cone_fam_total;
              beal_cone_fam_coeff] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[RING_SUM_IMAGE; o_DEF]);;

(* Lemma: the support of the layout of the tensors of a stage                *)
let BEAL_DEG_TENSOR_SUPP = prove
 (`!(L:beal_pm) (J:M->bool) D S f s.
        FINITE J /\ (!j. j IN J ==> FINITE (D j)) /\
        tr_tensor_layout_supp (beal_cone_fam_lay (beal_deg_stage_c S))
        SUBSET s /\
        (!j. j IN J ==> beal_deg_stage_h S j IN s)
        ==> tr_tensor_layout_supp
              (beal_cone_fam_lay (beal_deg_stage_fam L J D S f)) SUBSET s`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_cone_fam_lay]) THEN
  REWRITE_TAC[beal_deg_stage_fam; beal_cone_fam_tmul; beal_cone_fam_tpi;
              beal_cone_fam_atom; beal_cone_fam_lay] THEN
  W(MP_TAC o PART_MATCH lhand TR_TENSOR_LAYOUT_SUPP_PROD o lhand o snd) THEN
  MATCH_MP_TAC(SET_RULE
   `(u:real^2->bool) SUBSET s ==> t SUBSET u ==> t SUBSET s`) THEN
  ASM_SMT_TAC[UNION_SUBSET; TR_TENSOR_LAYOUT_SUPP_PI; UNIONS_SUBSET; SUBSET_TRANS;
    TR_TENSOR_LAYOUT_SUPP_ATOM; SING_SUBSET]);;

(* Find a high-priced block among those indexed by the per-line labels       *)
let BEAL_DEG_STAGE_PROJ = prove
 (`!(L:beal_pm) X (J:M->bool) D S (A:C->bool) s label f.
        beal_cone_price_model L /\ FINITE X /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j)) /\
        beal_deg_stage L X S /\ beal_deg_lines L X J D f /\
        FINITE A /\ ~(A = {}) /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp (beal_cone_fam_lay (beal_deg_stage_c S))
        SUBSET s /\
        (!j. j IN J ==> beal_deg_stage_h S j IN s) /\
        (!j k. j IN J /\ k IN D j ==> label j k IN A)
        ==> ?d. (!j. j IN J ==> d j IN A) /\
                rh_bot_le (beal_deg_stage_val L X J D S f)
                  (rh_bot_add
                     (beal_deg_stage_val L X J D S
                        (\j x k. if label j k = d j then f j x k
                                 else ring_0 (beal_cone_pm_ring L)))
                     (SOME (tr_tensor_flat_width s *
                            log (&(CARD A EXP CARD J)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TENSOR_FLEX) THEN
  ABBREV_TAC
   `FS = {d:M->C | (!j. j IN J ==> d j IN A) /\
                   (!j. ~(j IN J) ==> d j = ARB)}` THEN
  SUBGOAL_THEN
   `FINITE (FS:(M->C)->bool) /\
    CARD FS = CARD (A:C->bool) EXP CARD (J:M->bool)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "FS" THEN ASM_SIMP_TAC[FINITE_FUNSPACE; CARD_FUNSPACE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(FS:(M->C)->bool = {})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(A:C->bool = {})` THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `a0:C`) THEN
    EXISTS_TAC `\j:M. if j IN J then a0:C else ARB` THEN
    EXPAND_TAC "FS" THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_cone_pm_ring (L:beal_pm)`; `tr_tensor_flat_width`;
    `beal_cone_pm_av (L:beal_pm)`; `beal_cone_pm_price (L:beal_pm)`;
    `FS:(M->C)->bool`; `s:real^2->bool`;
    `beal_cone_fam_lay (beal_deg_stage_fam (L:beal_pm) (J:M->bool) D S f)`;
    `\(d:M->C). beal_cone_fam_total (beal_cone_pm_ring (L:beal_pm)) X
        (beal_deg_stage_fam L (J:M->bool) D S
           (\j x k. if (label:M->idx->C) j k = d j then f j x k
                    else ring_0 (beal_cone_pm_ring L)))`]
   RH_PRICE_EXISTS_TERM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_DEG_TENSOR_SUPP; beal_cone_fam_total; RING_SUM];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:M->C` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `!j. j IN J ==> (d:M->C) j IN A` ASSUME_TAC THENL
   [UNDISCH_TAC `(d:M->C) IN FS` THEN EXPAND_TAC "FS" THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_TAC THEN EXISTS_TAC `d:M->C` THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[beal_deg_stage_val] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[BEAL_DEG_TENSOR_LAY]] THEN
  MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cone_pm_ring (L:beal_pm)`; `beal_cone_pm_av (L:beal_pm)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[beal_cone_fam_total; RING_SUM]; ALL_TAC] THEN
  REWRITE_TAC[beal_cone_fam_lay; GSYM beal_cone_fam_idx] THEN
  X_GEN_TAC `p:idx` THEN DISCH_TAC THEN
  ABBREV_TAC
   `dp = \j:M. if j IN J then (label:M->idx->C) j (ixapp J (ixsnd p) j)
               else ARB` THEN
  SUBGOAL_THEN `(dp:M->C) IN FS` ASSUME_TAC THENL
   [EXPAND_TAC "FS" THEN ASM_SMT_TAC[BEAL_DEG_TENSOR_IDX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> (dp:M->C) j = (label:M->idx->C) j (ixapp J (ixsnd p) j)`
  ASSUME_TAC THENL
   [EXPAND_TAC "dp" THEN SIMP_TAC[]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (beal_cone_pm_ring (L:beal_pm)) (FS:(M->C)->bool)
      (\d. if d = dp
           then beal_cone_fam_total (beal_cone_pm_ring L) X
                  (beal_deg_stage_fam L (J:M->bool) D S f) p
           else ring_0 (beal_cone_pm_ring L))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RING_SUM_DELTA; beal_cone_fam_total; RING_SUM]] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `d':M->C` THEN DISCH_TAC THEN
  REWRITE_TAC[BEAL_DEG_STAGE_TOTAL_APPLY] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?j:M. j IN J /\ ~((d':M->C) j = dp j)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MESON[] `(?j:M. P j /\ ~Q j) <=> ~(!j. P j ==> Q j)`] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(d':M->C = dp)` THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:M` THEN
    ASM_CASES_TAC `(j:M) IN J` THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(d':M->C) IN FS` THEN EXPAND_TAC "FS" THEN
    EXPAND_TAC "dp" THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SMT_TAC[RING_PRODUCT_ZERO; RING_MUL_RZERO;
    beal_deg_stage; beal_cone_fam; BEAL_DEG_TENSOR_IDX]);;

(* ------------------------------------------------------------------------- *)
(* Matrices acting on the lines: the envelope matrix price and the           *)
(* determinant inequality.                                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_DEG_STAGE_VAL_ACT_LE = prove
 (`!(L:beal_pm) X (J:M->bool) D S f A b.
        beal_cone_price_model L /\ FINITE X /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j)) /\
        beal_deg_stage L X S /\ beal_deg_lines L X J D f /\
        A IN group_carrier (beal_deg_glt (beal_cone_pm_ring L) J D) /\
        (!j. j IN J
             ==> beal_deg_size (beal_cone_pm_av L) (D j) (A j) (exp (b j)))
        ==> rh_bot_le
              (beal_deg_stage_val L X J D S (beal_deg_lines_act L D f A))
              (rh_bot_add (beal_deg_stage_val L X J D S f) (SOME (sum J b)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TENSOR_FLEX) THEN
  SUBGOAL_THEN
   `!j:M. ?y:A. j IN J
                ==> y IN ring_carrier (beal_cone_pm_ring (L:beal_pm)) /\
                    beal_cone_pm_av L y = exp (b j)`
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PM_ONTO; REAL_EXP_POS_LT];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:M->A` (LABEL_TAC "a"))] THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> (a:M->A) j IN ring_carrier (beal_cone_pm_ring (L:beal_pm)) /\
            ~(a j = ring_0 (beal_cone_pm_ring L))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_0; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `J:M->bool`; `D:M->idx->bool`;
    `S:beal_stage`; `f:M->idx->idx->A`;
    `\(j:M) (x:idx) (k:idx).
        ring_mul (beal_cone_pm_ring (L:beal_pm)) (a j)
                 ((f:M->idx->idx->A) j x k)`;
    `a:M->A`] BEAL_DEG_STAGE_VAL_SCALE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sum J (\j. log (beal_cone_pm_av (L:beal_pm) ((a:M->A) j))) = sum J b`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[LOG_EXP]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!j k i. j IN J /\ k IN D j /\ i IN D j
            ==> (A:M->idx->idx->A) j k i IN
                ring_carrier (beal_cone_pm_ring (L:beal_pm))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RMATRIX_ENTRY THEN
    MAP_EVERY EXISTS_TAC [`(D:M->idx->bool) j`; `(D:M->idx->bool) j`] THEN
    ASM_SMT_TAC[BEAL_DEG_GLT_CARRIER; IN_RMATRIX_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j x k. j IN J /\ x IN X /\ k IN D j
            ==> (f:M->idx->idx->A) j x k IN
                ring_carrier (beal_cone_pm_ring (L:beal_pm))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM beal_deg_lines]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_DEG_STAGE_VAL_MONO THEN
  ASM_SIMP_TAC[BEAL_DEG_LINES_ACT] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[beal_deg_lines] THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:M`; `k:idx`] THEN STRIP_TAC THEN
  USE_THEN "a" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  SUBGOAL_THEN
   `~((a:M->A) j = ring_0 (beal_cone_pm_ring (L:beal_pm))) /\
    (!i. i IN D j
         ==> beal_cone_pm_av L ((A:M->idx->idx->A) j k i) <= exp (b j))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_deg_size];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `(D:M->idx->bool) j`;
    `\i:idx. ring_mul (beal_cone_pm_ring (L:beal_pm))
               ((A:M->idx->idx->A) j k i)
               (ring_inv (beal_cone_pm_ring L) (a j))`;
    `\(i:idx) (x:idx). ring_mul (beal_cone_pm_ring (L:beal_pm))
                         ((a:M->A) j) ((f:M->idx->idx->A) j x i)`;
    `\x:idx. beal_deg_lines_act (L:beal_pm) (D:M->idx->bool) f A j x k`]
   BEAL_DEG_TENSOR_SPAN_SUM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; BEAL_CONE_PM_MEM_INT;
               ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_EXP_POS_LT; REAL_MUL_LID];
    ALL_TAC] THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[beal_deg_lines_act; RMATRIX_APPLY_COMPONENT] THEN
  ASM_SMT_TAC[RING_SUM_EQ; BEAL_DEG_TENSOR_CANCEL; RING_INV; FIELD_MUL_LINV]);;

let BEAL_DEG_STAGE_VAL_HALF = prove
 (`!(L:beal_pm) (M:(real^2)layout) TT d0 d1.
        beal_cone_price_model L /\
        (!y. y IN tr_tensor_layout_fmt M
             ==> TT y IN ring_carrier (beal_cone_pm_ring L)) /\
        tr_tensor_layout_pure (beal_cone_pm_ring L) M d0 /\
        tr_tensor_layout_pure (beal_cone_pm_ring L) M d1 /\
        (!y. y IN tr_tensor_layout_fmt M
             ==> ~(d0 y = ring_0 (beal_cone_pm_ring L))) /\
        (!y. y IN tr_tensor_layout_fmt M
             ==> ~(d1 y = ring_0 (beal_cone_pm_ring L))) /\
        (!y. y IN tr_tensor_layout_fmt M
             ==> log (beal_cone_pm_av L (d0 y)) +
                 log (beal_cone_pm_av L (d1 y)) = &0)
        ==> rh_bot_le (beal_cone_pm_price L M TT)
              (rh_bot_max
                 (beal_cone_pm_price L M
                    (\y. ring_mul (beal_cone_pm_ring L) (TT y) (d0 y)))
                 (beal_cone_pm_price L M
                    (\y. ring_mul (beal_cone_pm_ring L) (TT y) (d1 y))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TENSOR_FLEX) THEN
  ASM_CASES_TAC
   `!y. y IN tr_tensor_layout_fmt (M:(real^2)layout)
        ==> (TT:idx->A) y = ring_0 (beal_cone_pm_ring (L:beal_pm))`
  THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_BOT; RH_BOT_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:idx` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC BEAL_DEG_TENSOR_HALF_OPT THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_BOT];
    ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_BOT; RING_MUL; FIELD_MUL_EQ_0;
      TR_TENSOR_LAYOUT_PURE_IN_CARRIER];
    ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_BOT; RING_MUL; FIELD_MUL_EQ_0;
      TR_TENSOR_LAYOUT_PURE_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `tr_tensor_layout_map (M:(real^2)layout) (\a:real^2. (a,a))`;
    `TT:idx->A`; `d0:idx->A`; `d1:idx->A`; `&1 / &2`]
   BEAL_CONE_PM_DIAG) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_LAYOUT_PURE_MAP] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_MAP_COMP));
    VECTOR_ARITH `(&1 - &1 / &2) % (s:real^2) + &1 / &2 % s = s`;
    TR_TENSOR_LAYOUT_MAP_ID; rh_flex_price_real]);;

(* Lemmas. The price after a diagonal action is the price of the total       *)
(* multiplied pointwise by the product of the diagonal entries; that         *)
(* product is pure and nonzero, and its log is the sum of the sp of the      *)
(* entries                                                                   *)
let BEAL_DEG_TENSOR_DIA_VAL = prove
 (`!(L:beal_pm) X (J:M->bool) D S f t.
        beal_cone_price_model L /\ FINITE X /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j)) /\
        beal_deg_stage L X S /\ beal_deg_lines L X J D f /\
        (!j i. j IN J /\ i IN D j
               ==> ring_unit (beal_cone_pm_ring L) (t j i))
        ==> beal_deg_stage_val L X J D S
              (beal_deg_lines_act L D f
                 (beal_deg_dias (beal_cone_pm_ring L) J D t)) =
            beal_cone_pm_price L
              (beal_cone_fam_lay (beal_deg_stage_fam L J D S f))
              (\p. ring_mul (beal_cone_pm_ring L)
                     (beal_cone_fam_total (beal_cone_pm_ring L) X
                        (beal_deg_stage_fam L J D S f) p)
                     (ring_product (beal_cone_pm_ring L) J
                        (\j. t j (ixapp J (ixsnd p) j))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TENSOR_FLEX) THEN
  TRANS_TAC EQ_TRANS
   `beal_deg_stage_val (L:beal_pm) X (J:M->bool) D S
      (\j x k. ring_mul (beal_cone_pm_ring L) ((t:M->idx->A) j k)
                        ((f:M->idx->idx->A) j x k))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_STAGE_VAL_CONGR; BEAL_DEG_LINES_ACT_DIA];
    ALL_TAC] THEN
  REWRITE_TAC[beal_deg_stage_val] THEN
  SUBGOAL_THEN
   `beal_cone_fam_lay
      (beal_deg_stage_fam (L:beal_pm) (J:M->bool) D S
         (\j x k. ring_mul (beal_cone_pm_ring L) ((t:M->idx->A) j k)
                           ((f:M->idx->idx->A) j x k))) =
    beal_cone_fam_lay (beal_deg_stage_fam L J D S f)`
  SUBST1_TAC THENL [MATCH_ACCEPT_TAC BEAL_DEG_TENSOR_LAY; ALL_TAC] THEN
  MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cone_pm_ring (L:beal_pm)`; `beal_cone_pm_av (L:beal_pm)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; beal_cone_fam_total; RING_SUM; RING_PRODUCT];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cone_fam_lay; GSYM beal_cone_fam_idx] THEN
  X_GEN_TAC `p:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[BEAL_DEG_STAGE_TOTAL_APPLY] THEN
  SUBGOAL_THEN
   `(!x. x IN X
         ==> beal_cone_fam_coeff (beal_deg_stage_c (S:beal_stage)) x (ixfst p)
             IN ring_carrier (beal_cone_pm_ring (L:beal_pm))) /\
    (!x j. x IN X /\ j IN (J:M->bool)
           ==> (f:M->idx->idx->A) j x (ixapp J (ixsnd p) j) IN
               ring_carrier (beal_cone_pm_ring L)) /\
    (!j. j IN J
         ==> (t:M->idx->A) j (ixapp J (ixsnd p) j) IN
             ring_carrier (beal_cone_pm_ring L))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_deg_stage; beal_cone_fam; beal_deg_lines;
     RING_UNIT_IN_CARRIER; BEAL_DEG_TENSOR_IDX];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_PRODUCT];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT_MUL] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (r:A ring) (ring_mul r u w) c =
    ring_mul r u (ring_mul r c w)`) THEN
  ASM_SIMP_TAC[RING_PRODUCT]);;

let BEAL_DEG_TENSOR_DIA_PURE = prove
 (`!(L:beal_pm) (J:M->bool) D S f t.
        beal_cone_price_model L /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j)) /\
        (!j i. j IN J /\ i IN D j
               ==> ring_unit (beal_cone_pm_ring L) (t j i))
        ==> tr_tensor_layout_pure (beal_cone_pm_ring L)
              (beal_cone_fam_lay (beal_deg_stage_fam L J D S f))
              (\p. ring_product (beal_cone_pm_ring L) J
                     (\j. t j (ixapp J (ixsnd p) j))) /\
            (!p. p IN tr_tensor_layout_fmt
                        (beal_cone_fam_lay (beal_deg_stage_fam L J D S f))
                 ==> ~(ring_product (beal_cone_pm_ring L) J
                         (\j. t j (ixapp J (ixsnd p) j)) =
                       ring_0 (beal_cone_pm_ring L)) /\
                     log (beal_cone_pm_av L
                            (ring_product (beal_cone_pm_ring L) J
                               (\j. t j (ixapp J (ixsnd p) j)))) =
                     sum J (\j. beal_deg_sp (beal_cone_pm_av L)
                                  (t j (ixapp J (ixsnd p) j))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TENSOR_FLEX) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PROD THEN
    ASM_SIMP_TAC[beal_cone_fam_lay] THEN
    X_GEN_TAC `j:M` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN
    EXISTS_TAC `beal_deg_stage_h (S:beal_stage) (j:M)` THEN
    ASM_SMT_TAC[tr_tensor_layout_at; beal_deg_stage_fam; beal_cone_fam_tmul;
      beal_cone_fam_tpi; beal_cone_fam_atom; beal_cone_fam_lay;
      TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_PI;
      TR_TENSOR_LAYOUT_REL_ATOM; RING_UNIT_IN_CARRIER; beal_cone_fam_idx;
        BEAL_DEG_TENSOR_IDX];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_UNIT_PRODUCT; FIELD_UNIT; BEAL_DEG_SP_PROD; beal_deg_sp;
    beal_cone_fam_lay; beal_cone_fam_idx; BEAL_DEG_TENSOR_IDX]);;

let BEAL_DEG_STAGE_VAL_MID_AUX = prove
 (`!(L:beal_pm) X (J:M->bool) D S f r s.
        beal_cone_price_model L /\ FINITE X /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j)) /\
        beal_deg_stage L X S /\ beal_deg_lines L X J D f /\
        (!j i. j IN J /\ i IN D j
               ==> ring_unit (beal_cone_pm_ring L) (r j i) /\
                   ring_unit (beal_cone_pm_ring L) (s j i)) /\
        (!j i. j IN J /\ i IN D j
               ==> beal_deg_sp (beal_cone_pm_av L) (r j i) +
                   beal_deg_sp (beal_cone_pm_av L) (s j i) = &0)
        ==> rh_bot_le (beal_deg_stage_val L X J D S f)
              (rh_bot_max
                 (beal_deg_stage_val L X J D S
                    (beal_deg_lines_act L D f
                       (beal_deg_dias (beal_cone_pm_ring L) J D r)))
                 (beal_deg_stage_val L X J D S
                    (beal_deg_lines_act L D f
                       (beal_deg_dias (beal_cone_pm_ring L) J D s))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_DEG_TENSOR_DIA_VAL] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `J:M->bool`; `D:M->idx->bool`; `S:beal_stage`;
    `f:M->idx->idx->A`; `r:M->idx->A`] BEAL_DEG_TENSOR_DIA_PURE) THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `J:M->bool`; `D:M->idx->bool`; `S:beal_stage`;
    `f:M->idx->idx->A`; `s:M->idx->A`] BEAL_DEG_TENSOR_DIA_PURE) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_deg_stage_val] THEN
  ABBREV_TAC
   `TT = beal_cone_fam_total (beal_cone_pm_ring (L:beal_pm)) X
           (beal_deg_stage_fam L (J:M->bool) D S f)` THEN
  MATCH_MP_TAC BEAL_DEG_STAGE_VAL_HALF THEN EXPAND_TAC "TT" THEN
  ASM_SMT_TAC[beal_cone_fam_total; RING_SUM; SUM_ADD; SUM_EQ_0;
    BEAL_DEG_TENSOR_IDX; beal_cone_fam_idx; beal_cone_fam_lay]);;

let BEAL_DEG_STAGE_VAL_MID = prove
 (`!(L:beal_pm) X (J:M->bool) D S f r m.
        beal_cone_price_model L /\ FINITE X /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j)) /\
        beal_deg_stage L X S /\ beal_deg_lines L X J D f /\
        (!j i. j IN J /\ i IN D j
               ==> ring_unit (beal_cone_pm_ring L) (r j i) /\
                   ring_unit (beal_cone_pm_ring L) (m j i)) /\
        (!j i. j IN J /\ i IN D j
               ==> beal_deg_sp (beal_cone_pm_av L) (m j i) =
                   beal_deg_sp (beal_cone_pm_av L) (r j i) / &2)
        ==> rh_bot_le
              (beal_deg_stage_val L X J D S
                 (beal_deg_lines_act L D f
                    (beal_deg_dias (beal_cone_pm_ring L) J D m)))
              (rh_bot_max
                 (beal_deg_stage_val L X J D S f)
                 (beal_deg_stage_val L X J D S
                    (beal_deg_lines_act L D f
                       (beal_deg_dias (beal_cone_pm_ring L) J D r))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TENSOR_FLEX) THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `J:M->bool`; `D:M->idx->bool`;
    `S:beal_stage`;
    `beal_deg_lines_act (L:beal_pm) (D:M->idx->bool) f
       (beal_deg_dias (beal_cone_pm_ring L) (J:M->bool) D m)`;
    `\(j:M) (i:idx). ring_inv (beal_cone_pm_ring (L:beal_pm)) (m j i)`;
    `\(j:M) (i:idx). ring_mul (beal_cone_pm_ring (L:beal_pm)) (r j i)
                       (ring_inv (beal_cone_pm_ring L) (m j i))`]
   BEAL_DEG_STAGE_VAL_MID_AUX) THEN
  ASM_REWRITE_TAC[BEAL_DEG_LINES_ACT] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_INV; RING_UNIT_MUL; BEAL_DEG_SP_MUL; BEAL_DEG_SP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(k:A ring) a ai b c.
        a IN ring_carrier k /\ ai IN ring_carrier k /\
        b IN ring_carrier k /\ c IN ring_carrier k /\
        ring_mul k ai a = ring_1 k
        ==> ring_mul k ai (ring_mul k a b) = b /\
            ring_mul k (ring_mul k c ai) (ring_mul k a b) = ring_mul k c b`
  (LABEL_TAC "ring") THENL [RING_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN BINOP_TAC THEN
  MATCH_MP_TAC BEAL_DEG_STAGE_VAL_CONGR THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`j:M`; `x:idx`; `i:idx`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `J:M->bool`; `D:M->idx->bool`;
    `f:M->idx->idx->A`; `m:M->idx->A`; `j:M`; `x:idx`; `i:idx`]
   BEAL_DEG_LINES_ACT_DIA) THEN
  DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (ISPECL [`L:beal_pm`; `X:idx->bool`] BEAL_DEG_LINES_ACT_DIA) o
    lhand o snd) THEN
  ASM_SIMP_TAC[BEAL_DEG_LINES_ACT; RING_UNIT_INV; RING_UNIT_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "ring" (MP_TAC o ISPECL
   [`beal_cone_pm_ring (L:beal_pm)`; `(m:M->idx->A) j i`;
    `ring_inv (beal_cone_pm_ring (L:beal_pm)) ((m:M->idx->A) j i)`;
    `(f:M->idx->idx->A) j x i`; `(r:M->idx->A) j i`]) THEN
  ASM_SMT_TAC[beal_deg_lines; RING_MUL_LINV; RING_INV; RING_UNIT_IN_CARRIER;
    BEAL_DEG_LINES_ACT_DIA]);;

(* Lemmas: BEAL_DEG_LINES_ACT_MUL and BEAL_DEG_LINES_ACT_ONE under           *)
(* beal_deg_stage_val                                                        *)
let BEAL_DEG_TENSOR_VAL_ACT_MUL = prove
 (`!(L:beal_pm) X (J:M->bool) D S f A B.
        beal_cone_price_model L /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j)) /\ beal_deg_lines L X J D f /\
        A IN group_carrier (beal_deg_glt (beal_cone_pm_ring L) J D) /\
        B IN group_carrier (beal_deg_glt (beal_cone_pm_ring L) J D)
        ==> beal_deg_stage_val L X J D S
              (beal_deg_lines_act L D f
                 (group_mul (beal_deg_glt (beal_cone_pm_ring L) J D) A B)) =
            beal_deg_stage_val L X J D S
              (beal_deg_lines_act L D (beal_deg_lines_act L D f B) A)`,
  ASM_SMT_TAC[BEAL_DEG_STAGE_VAL_CONGR; BEAL_DEG_LINES_ACT_MUL]);;

let BEAL_DEG_TENSOR_VAL_ACT_ONE = prove
 (`!(L:beal_pm) X (J:M->bool) D S f.
        beal_cone_price_model L /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j)) /\ beal_deg_lines L X J D f
        ==> beal_deg_stage_val L X J D S
              (beal_deg_lines_act L D f
                 (group_id (beal_deg_glt (beal_cone_pm_ring L) J D))) =
            beal_deg_stage_val L X J D S f`,
  ASM_SMT_TAC[BEAL_DEG_STAGE_VAL_CONGR; BEAL_DEG_LINES_ACT_ONE]);;

let BEAL_DEG_STAGE_COMPARE = prove
 (`!(L:beal_pm) X (J:M->bool) D S (ws:V->bool) f A B.
        beal_cone_price_model L /\ FINITE X /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j)) /\
        beal_deg_stage L X S /\
        (!w. w IN ws ==> beal_deg_lines L X J D (f w)) /\
        A IN group_carrier (beal_deg_glt (beal_cone_pm_ring L) J D) /\
        B IN group_carrier (beal_deg_glt (beal_cone_pm_ring L) J D)
        ==> ?t. !w. w IN ws
                    ==> rh_bot_le
                          (beal_deg_stage_val L X J D S
                             (beal_deg_lines_act L D (f w) A))
                          (rh_bot_add
                             (beal_deg_stage_val L X J D S
                                (beal_deg_lines_act L D (f w) B))
                             (SOME t))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `C = group_mul (beal_deg_glt (beal_cone_pm_ring (L:beal_pm)) (J:M->bool) D)
          (A:M->idx->idx->A)
          (group_inv (beal_deg_glt (beal_cone_pm_ring L) J D) B)` THEN
  SUBGOAL_THEN
   `(C:M->idx->idx->A) IN
    group_carrier (beal_deg_glt (beal_cone_pm_ring (L:beal_pm)) J D) /\
    group_mul (beal_deg_glt (beal_cone_pm_ring L) J D) C B = A`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
     GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:M. ?t. j IN J
              ==> beal_deg_size (beal_cone_pm_av (L:beal_pm)) (D j)
                    ((C:M->idx->idx->A) j) (exp t)`
  MP_TAC THENL
   [X_GEN_TAC `j:M` THEN ASM_CASES_TAC `(j:M) IN J` THEN
    ASM_REWRITE_TAC[beal_deg_size] THEN
    MP_TAC(ISPECL
     [`\p:idx#idx. beal_cone_pm_av (L:beal_pm)
                     ((C:M->idx->idx->A) j (FST p) (SND p))`;
      `(D:M->idx->bool) j CROSS D j`] UPPER_BOUND_FINITE_SET_REAL) THEN
    ASM_SIMP_TAC[FINITE_CROSS; FORALL_PAIR_THM; IN_CROSS] THEN
    ASM_SMT_TAC[REAL_EXP_LE_X];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:M->real`)] THEN
  EXISTS_TAC `sum (J:M->bool) b` THEN X_GEN_TAC `w:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_deg_stage_val (L:beal_pm) X (J:M->bool) D S
      (beal_deg_lines_act L D ((f:V->M->idx->idx->A) w) A) =
    beal_deg_stage_val L X J D S
      (beal_deg_lines_act L D (beal_deg_lines_act L D (f w) B) C)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_STAGE_VAL_CONGR; BEAL_DEG_LINES_ACT_MUL];
    MATCH_MP_TAC BEAL_DEG_STAGE_VAL_ACT_LE THEN
    ASM_SIMP_TAC[BEAL_DEG_LINES_ACT]]);;

let BEAL_DEG_STAGE_SUP_REAL = prove
 (`!(L:beal_pm) X (J:M->bool) D S (ws:V->bool) f w0 A m B.
        beal_cone_price_model L /\ FINITE X /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j)) /\
        beal_deg_stage L X S /\
        (!w. w IN ws ==> beal_deg_lines L X J D (f w)) /\
        w0 IN ws /\
        A IN group_carrier (beal_deg_glt (beal_cone_pm_ring L) J D) /\
        B IN group_carrier (beal_deg_glt (beal_cone_pm_ring L) J D) /\
        ~(beal_deg_stage_val L X J D S (f w0) = NONE) /\
        (!w. w IN ws
             ==> rh_bot_le
                   (beal_deg_stage_val L X J D S
                      (beal_deg_lines_act L D (f w) A)) (SOME m))
        ==> ?t. (!w. w IN ws
                     ==> rh_bot_le
                           (beal_deg_stage_val L X J D S
                              (beal_deg_lines_act L D (f w) B)) (SOME t)) /\
                !x. (!w. w IN ws
                         ==> rh_bot_le
                               (beal_deg_stage_val L X J D S
                                  (beal_deg_lines_act L D (f w) B))
                               (SOME x))
                    ==> t <= x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `J:M->bool`; `D:M->idx->bool`;
    `S:beal_stage`; `ws:V->bool`; `f:V->M->idx->idx->A`;
    `B:M->idx->idx->A`; `A:M->idx->idx->A`] BEAL_DEG_STAGE_COMPARE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:real` (LABEL_TAC "t1")) THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `J:M->bool`; `D:M->idx->bool`;
    `S:beal_stage`; `ws:V->bool`; `f:V->M->idx->idx->A`;
    `group_id (beal_deg_glt (beal_cone_pm_ring (L:beal_pm)) (J:M->bool)
                            (D:M->idx->bool))`;
    `B:M->idx->idx->A`] BEAL_DEG_STAGE_COMPARE) THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:real` (LABEL_TAC "t2")) THEN
  MP_TAC(ISPEC
   `\a:real. ?w:V. w IN ws /\
                   beal_deg_stage_val (L:beal_pm) X (J:M->bool) D S
                     (beal_deg_lines_act L D (f w) B) = SOME a`
   REAL_COMPLETE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_DEG_TENSOR_BOT_NE; BEAL_DEG_STAGE_VAL_CONGR;
        BEAL_DEG_LINES_ACT_ONE];
      EXISTS_TAC `m + t1:real` THEN ASM_SMT_TAC[BEAL_DEG_TENSOR_BOT_BOUND]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real`
   (CONJUNCTS_THEN2 (LABEL_TAC "ub") (LABEL_TAC "least"))) THEN
  EXISTS_TAC `t:real` THEN ASM_SMT_TAC[rh_bot_le]);;

(* Determinant price inequality with exact equivariance of a SET of          *)
(* tensors, using the envelope matrix price                                  *)
let BEAL_DEG_STAGE_DET = prove
 (`!(L:beal_pm) X (J:M->bool) D S (ws:V->bool) f (gs:G->bool) U loss A w0
    r t.
        beal_cone_price_model L /\ FINITE X /\ FINITE J /\
        (!j. j IN J ==> FINITE (D j) /\ ~(D j = {})) /\
        beal_deg_stage L X S /\
        (!w. w IN ws ==> beal_deg_lines L X J D (f w)) /\
        (!g. g IN gs
             ==> U g IN group_carrier
                          (beal_deg_glt (beal_cone_pm_ring L) J D)) /\
        (!g j. g IN gs /\ j IN J
               ==> beal_deg_iso (beal_cone_pm_ring L) (beal_cone_pm_av L)
                                (D j) (U g j)) /\
        (!w g. w IN ws /\ g IN gs
               ==> ?w' e. w' IN ws /\ BIJ e X X /\
                          beal_cone_fam_sim (beal_cone_pm_ring L)
                            (beal_cone_pm_int L) X
                            (beal_cone_fam_comap (beal_deg_stage_c S) e)
                            (beal_deg_stage_c S) /\
                          !j x k. j IN J /\ x IN X /\ k IN D j
                                  ==> beal_deg_lines_act L D (f w) (U g) j x k =
                                      f w' j (e x) k) /\
        (!j. j IN J
             ==> beal_deg_span_test (beal_cone_pm_ring L) (beal_cone_pm_av L)
                   (D j) gs (\g. U g j) (loss j)) /\
        A IN group_carrier (beal_deg_glt (beal_cone_pm_ring L) J D) /\
        w0 IN ws /\
        rh_bot_le (SOME r) (beal_deg_stage_val L X J D S (f w0)) /\
        (!w. w IN ws
             ==> rh_bot_le
                   (beal_deg_stage_val L X J D S
                      (beal_deg_lines_act L D (f w) A)) (SOME t))
        ==> r + sum J (\j. beal_deg_lcd (beal_cone_pm_ring L)
                             (beal_cone_pm_av L) (D j) (A j) /
                           &(CARD (D j)) - loss j) <= t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TENSOR_FLEX) THEN
  SUBGOAL_THEN
   `~(beal_deg_stage_val (L:beal_pm) X (J:M->bool) D S
        ((f:V->M->idx->idx->A) w0) = NONE)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOT_LE];
    ALL_TAC] THEN
  MP_TAC(GEN `B:M->idx->idx->A` (DISCH
   `(B:M->idx->idx->A) IN
    group_carrier (beal_deg_glt (beal_cone_pm_ring (L:beal_pm)) (J:M->bool) D)`
   (ISPECL
     [`L:beal_pm`; `X:idx->bool`; `J:M->bool`; `D:M->idx->bool`;
      `S:beal_stage`; `ws:V->bool`; `f:V->M->idx->idx->A`; `w0:V`;
      `A:M->idx->idx->A`; `t:real`; `B:M->idx->idx->A`]
     BEAL_DEG_STAGE_SUP_REAL))) THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `P:(M->idx->idx->A)->real` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE
   [TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM;
    RIGHT_IMP_FORALL_THM; IMP_IMP]) THEN
  SUBGOAL_THEN
   `beal_deg_matrix_price (beal_cone_pm_ring (L:beal_pm)) (beal_cone_pm_av L)
      (J:M->bool) D (P:(M->idx->idx->A)->real)`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_deg_matrix_price] THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN
      STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN X_GEN_TAC `w:V` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[BEAL_DEG_TENSOR_VAL_ACT_MUL] THEN
      TRANS_TAC RH_BOT_LE_TRANS `rh_bot_add (beal_deg_stage_val (L:beal_pm) X
        (J:M->bool) D S (beal_deg_lines_act L D ((f:V->M->idx->idx->A) w) B)) (SOME
        (sum J (b:M->real)))` THEN
      ASM_SMT_TAC[BEAL_DEG_STAGE_VAL_ACT_LE; BEAL_DEG_LINES_ACT;
        BEAL_DEG_TENSOR_BOT_ADD_LE];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`B:M->idx->idx->A`; `r':M->idx->A`; `m:M->idx->A`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; BEAL_DEG_DIAS] THEN
    X_GEN_TAC `w:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_DEG_TENSOR_VAL_ACT_MUL; BEAL_DEG_DIAS] THEN
    TRANS_TAC RH_BOT_LE_TRANS `rh_bot_max (beal_deg_stage_val (L:beal_pm) X
      (J:M->bool) D S (beal_deg_lines_act L D ((f:V->M->idx->idx->A) w) B))
      (beal_deg_stage_val L X J D S (beal_deg_lines_act L D (beal_deg_lines_act L D
      (f w) B) (beal_deg_dias (beal_cone_pm_ring L) J D (r':M->idx->A))))` THEN
    ASM_SMT_TAC[BEAL_DEG_STAGE_VAL_MID; BEAL_DEG_LINES_ACT;
      BEAL_DEG_TENSOR_BOT_MAX_LE; BEAL_DEG_TENSOR_VAL_ACT_MUL; GROUP_MUL;
        BEAL_DEG_DIAS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!B g. B IN group_carrier
                 (beal_deg_glt (beal_cone_pm_ring (L:beal_pm))
                               (J:M->bool) D) /\ g IN gs
          ==> (P:(M->idx->idx->A)->real)
                (group_mul (beal_deg_glt (beal_cone_pm_ring L) J D) B
                           ((U:G->M->idx->idx->A) g)) <= P B`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
    X_GEN_TAC `w:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_DEG_TENSOR_VAL_ACT_MUL] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`w:V`; `g:G`] o check
     (free_in `BIJ:(idx->idx)->(idx->bool)->(idx->bool)->bool` o concl)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w':V`
     (X_CHOOSE_THEN `e:idx->idx` STRIP_ASSUME_TAC)) THEN
    TRANS_TAC RH_BOT_LE_TRANS `beal_deg_stage_val (L:beal_pm) X (J:M->bool) D S
      (beal_deg_lines_act L D ((f:V->M->idx->idx->A) w') B)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_DEG_STAGE_VAL_LE_REINDEX THEN
      EXISTS_TAC `e:idx->idx` THEN ASM_SIMP_TAC[BEAL_DEG_LINES_ACT] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      AP_THM_TAC THEN
      TRANS_TAC EQ_TRANS
       `beal_deg_lines_act (L:beal_pm) (D:M->idx->bool)
          (\j x. (f:V->M->idx->idx->A) w' j ((e:idx->idx) x)) B j x` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC BEAL_DEG_LINES_ACT_CONGR THEN ASM_SIMP_TAC[];
        REWRITE_TAC[beal_deg_lines_act]];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_DEG_SP_SURJECTIVE; BEAL_CONE_PM_ONTO; BEAL_DEG_DET_BOUND;
    RH_BOT_LE; RH_BOT_LE_TRANS; BEAL_DEG_TENSOR_VAL_ACT_ONE; GROUP_ID]);;

type_invention_error := false;;
