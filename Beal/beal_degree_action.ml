(* ========================================================================= *)
(* The action of a matrix on the monomials of degree d in n variables        *)
(* (beal_deg_homog_mat, a matrix indexed by the weak compositions of d into  *)
(* n parts), its values at the hub composition (d,0,...,0), and the block    *)
(* representation beal_deg_rep: the Kronecker product, over a finite index   *)
(* set, of such matrices, acting on the block monomials                      *)
(* beal_deg_block_mon.                                                       *)
(*                                                                           *)
(*   beal_deg_homog_idx n m          the monomial of the composition m       *)
(*   beal_deg_homog_mat k n d A      the matrix of A on the monomials of     *)
(*                                   degree d                                *)
(*   beal_deg_homog_mon k n d x      the vector of the monomials of degree d *)
(*                                   at x                                    *)
(*   beal_deg_homog_hub n d          the hub composition                     *)
(*   beal_deg_keys n u d             the keys (d:I->num): a composition of   *)
(*                                   d i for every i in u                    *)
(*   beal_deg_block_mon k n u d x    the vector of the block monomials at x  *)
(*   beal_deg_rep k n u d G          the block representation of the family  *)
(*                                   G of matrices                           *)
(*                                                                           *)
(* Encoding (the representation of matrices for the BEAL_DEG_... theorems    *)
(* of all files; see also Beal/beal_degree_singular_values.ml).              *)
(* - A matrix over a ring k:A ring with rows and columns indexed by a finite *)
(*   set is a matrix of Library/rmatrix.ml: a function a:N->N->A with        *)
(*   a IN rmatrix k s s for the index set s:N->bool (FINITE s), extensional  *)
(*   outside s, so that equal matrices are equal functions. The product of   *)
(*   A and B is rmatrix_mul k s s s A B, the unit matrix is rmatrix_1 k s,   *)
(*   the product of A and a vector x is rmatrix_apply k s s A x (a vector is *)
(*   x:N->A, extensional when it is the value of an operation), the          *)
(*   diagonal matrix of x is rmatrix_diagonal k s x, the image of A under    *)
(*   phi is rmatrix_map phi s s A, the determinant is ring_det k s A. The    *)
(*   invertible matrices are the elements of                                 *)
(*   group_carrier (rmatrix_general_linear_group k s), with inverse          *)
(*   rmatrix_inv k s.                                                        *)
(* - The index sets: the indices below n are {j | j < n} (N = num; so an     *)
(*   n by n matrix is A:num->num->A in rmatrix k {j | j < n} {j | j < n},    *)
(*   and a vector is x:num->A with x j in the carrier for j < n). The weak   *)
(*   compositions of d into n parts are the finite set beal_wc n d of idx    *)
(*   (Beal/beal_lib_wc.ml; N = idx), and the keys are the set of idx         *)
(*   beal_deg_keys n u d = ixpi u (\i. beal_wc n (d i)), where u:I->bool is  *)
(*   a finite index set (FINITE u) and d:I->num; the component j of the      *)
(*   composition at i of a key m is beal_wc_val n (ixapp u m i) j. The keys  *)
(*   are sets of idx because Beal/beal_degree_tensor.ml and                  *)
(*   Beal/beal_degree_block.ml use them as index sets of families of         *)
(*   tensors.                                                                *)
(* - beal_deg_homog_idx n m, the multi-index of a composition m, is the      *)
(*   monomial beal_wc_val n m : num->num (a monomial of                      *)
(*   Library/ringtheory.ml); the substitution matrix and the linear          *)
(*   substitution are beal_pa_sub_mat and beal_pa_affine of                  *)
(*   Beal/beal_lib_pa.ml.                                                    *)
(* - beal_deg_rep k n u d G is defined by its entries (BEAL_DEG_REP_APPLY);  *)
(*   G:I->num->num->A is a family of matrices, used only at the indices in   *)
(*   u. BEAL_DEG_REP_KRONECKER relates it to the Kronecker product           *)
(*   tr_matrix_approx_pi_kronecker of ERH (indexed by cartesian products)    *)
(*   of the matrices beal_deg_homog_mat k n (d i) (G i), through the         *)
(*   decoding of the keys.                                                   *)
(* - The laws of beal_deg_rep as a homomorphism on the families of           *)
(*   invertible matrices are the statements BEAL_DEG_REP (the values are     *)
(*   invertible), BEAL_DEG_REP_ONE, _MUL, _INV. BEAL_DEG_REP_MUL and         *)
(*   BEAL_DEG_REP_ACTION are stated for families of arbitrary matrices.      *)
(* - The vectors beal_deg_homog_mon k n d x and beal_deg_block_mon k n u d x *)
(*   are normalized (RESTRICTION to their index sets), so that the           *)
(*   equations between vectors (BEAL_DEG_HOMOG_ACTION,                       *)
(*   BEAL_DEG_HOMOG_MON_SINGLE, BEAL_DEG_REP_ACTION) are equations of        *)
(*   functions.                                                              *)
(* - The multinomial coefficient of a composition m, in the ring k, is       *)
(*   ring_of_num k (beal_deg_multinomial {j | j < n} (beal_wc_val n m))      *)
(*   (Beal/beal_degree_support_multinomial.ml).                              *)
(* Inputs: Beal/beal_lib_wc.ml (weak compositions), Beal/beal_lib_pa.ml      *)
(* (substitution matrices), Beal/beal_lib_kron.ml (Kronecker products of     *)
(* diagonals and of vectors), Beal/beal_degree_support_multinomial.ml;       *)
(* Library/rmatrix.ml and Tensor/tr_matrix_approx_pi_kronecker.ml through    *)
(* Beal/beal_prelude.ml.                                                     *)
(* Proofs. BEAL_DEG_HOMOG_MAT_MAP, BEAL_DEG_HOMOG_ACTION and                 *)
(* BEAL_DEG_HOMOG_MAT_DIAGONAL from the theorems of Beal/beal_lib_pa.ml;     *)
(* the theorems on beal_deg_rep through BEAL_DEG_REP_KRONECKER and the       *)
(* Kronecker theorems of ERH and of Beal/beal_lib_kron.ml, transported by    *)
(* the reindexing lemmas of Library/rmatrix.ml. Further lemmas:              *)
(* BEAL_DEG_ACTION_ENTRY, _AFFINE (typing), BEAL_DEG_ACTION_HOMOG_UNIT       *)
(* (beal_deg_homog_mat of an invertible matrix has a unit determinant),      *)
(* BEAL_DEG_ACTION_DECODE, _DECODE_INJ, _DECODE_IMAGE (the decoding of the   *)
(* keys is a bijection onto the cartesian product),                          *)
(* BEAL_DEG_ACTION_REP_CONGR, BEAL_DEG_ACTION_BLOCK_MON_KRON.                *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)
(* Pruned for this repository: 44 of the 45 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_lib_wc.ml";;
needs "Beal/beal_lib_pa.ml";;
needs "Beal/beal_lib_kron.ml";;
needs "Beal/beal_degree_support_multinomial.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

let beal_deg_homog_idx = new_definition
 `beal_deg_homog_idx (n:num) (m:idx) = beal_wc_val n m`;;

let beal_deg_homog_mat = new_definition
 `beal_deg_homog_mat (k:A ring) (n:num) (d:num) (A:num->num->A) =
    beal_pa_sub_mat k {j | j < n} (beal_wc n d) (beal_wc n d)
      (beal_deg_homog_idx n) (beal_deg_homog_idx n)
      (beal_pa_affine k {j | j < n} A (\i. ring_0 k))`;;

let beal_deg_homog_mon = new_definition
 `beal_deg_homog_mon (k:A ring) (n:num) (d:num) (x:num->A) =
    RESTRICTION (beal_wc n d)
      (\m. ring_product k {j | j < n}
             (\j. ring_pow k (x j) (beal_wc_val n m j)))`;;

let beal_deg_homog_hub = new_definition
 `beal_deg_homog_hub (n:num) (d:num) =
    beal_wc_mk n (\i. if i = 0 then d else 0)`;;

let beal_deg_keys = new_definition
 `beal_deg_keys (n:num) (u:I->bool) (d:I->num) =
    ixpi u (\i. beal_wc n (d i))`;;

let beal_deg_block_mon = new_definition
 `beal_deg_block_mon (k:A ring) (n:num) (u:I->bool) (d:I->num)
                     (x:I->num->A) =
    RESTRICTION (beal_deg_keys n u d)
      (\m. ring_product k u
             (\i. ring_product k {j | j < n}
                    (\j. ring_pow k (x i j)
                           (beal_wc_val n (ixapp u m i) j))))`;;

(* The block representation, a matrix given by its entries *)
let beal_deg_rep = new_definition
 `beal_deg_rep (k:A ring) (n:num) (u:I->bool) (d:I->num)
               (G:I->num->num->A) =
    RESTRICTION (beal_deg_keys n u d)
      (\m. RESTRICTION (beal_deg_keys n u d)
             (\l. ring_product k u
                    (\i. beal_deg_homog_mat k n (d i) (G i)
                           (ixapp u m i) (ixapp u l i))))`;;

(* ------------------------------------------------------------------------- *)
(* The matrix on the monomials of degree d.                                  *)
(* ------------------------------------------------------------------------- *)

(* Typing of beal_deg_homog_idx: a monomial of degree d in the variables     *)
(* below n                                                                   *)
let BEAL_DEG_HOMOG_IDX = prove
 (`!(n:num) d m.
        m IN beal_wc n d
        ==> monomial {j | j < n} (beal_deg_homog_idx n m) /\
            monomial_deg (beal_deg_homog_idx n m) = d`,
  REWRITE_TAC[beal_deg_homog_idx; BEAL_WC_MONOMIAL]);;

let BEAL_DEG_HOMOG_IDX_INJ = prove
 (`!(n:num) d k l.
        k IN beal_wc n d /\ l IN beal_wc n d /\
        beal_deg_homog_idx n k = beal_deg_homog_idx n l
        ==> k = l`,
  ASM_SMT_TAC[beal_deg_homog_idx; BEAL_WC_VAL_INJ]);;

(* Typing of beal_deg_homog_mat (no hypothesis is needed: the entries are    *)
(* coefficients of polynomials)                                              *)
let BEAL_DEG_HOMOG_MAT = prove
 (`!(k:A ring) (n:num) d A.
        beal_deg_homog_mat k n d A IN rmatrix k (beal_wc n d) (beal_wc n d)`,
  REWRITE_TAC[beal_deg_homog_mat; BEAL_PA_SUB_MAT]);;

let BEAL_DEG_HOMOG_CLOSED = prove
 (`!(k:A ring) (n:num) d A.
        A IN rmatrix k {j | j < n} {j | j < n}
        ==> beal_pa_closed_on k {j | j < n} (beal_wc n d) (beal_wc n d)
              (beal_deg_homog_idx n) (beal_deg_homog_idx n)
              (beal_pa_affine k {j | j < n} A (\i. ring_0 k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pa_closed_on] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `{j:num | j < n}`; `{j:num | j < n}`;
                 `A:num->num->A`; `beal_deg_homog_idx n i`; `m:num->num`]
    BEAL_PA_DEGREE_EQ_OF_MEM_SUPPORT_MONO_EVAL_AFFINE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_NUMSEG_LT; BEAL_DEG_HOMOG_IDX; RMATRIX_ENTRY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_DEG_HOMOG_IDX; monomial; monomial_deg] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nsum {j | j < n} (m:num->num) = d` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC NSUM_SUPERSET THEN
    ASM_SIMP_TAC[monomial_vars; IN_ELIM_THM];
    ALL_TAC] THEN
  EXISTS_TAC `beal_wc_mk n m` THEN ASM_SIMP_TAC[BEAL_WC_MK_IN; FUN_EQ_THM;
    beal_deg_homog_idx] THEN X_GEN_TAC `j:num` THEN
  ASM_CASES_TAC `(j:num) < n` THEN
  ASM_SIMP_TAC[BEAL_WC_VAL_MK; BEAL_WC_VAL_OUTSIDE] THEN
  UNDISCH_TAC `monomial_vars (m:num->num) SUBSET {j | j < n}` THEN
  REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let BEAL_DEG_HOMOG_MAT_ONE = prove
 (`!(k:A ring) (n:num) d.
        beal_deg_homog_mat k n d (rmatrix_1 k {j | j < n}) =
        rmatrix_1 k (beal_wc n d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_deg_homog_mat] THEN
  TRANS_TAC EQ_TRANS
   `beal_pa_sub_mat (k:A ring) {j | j < n} (beal_wc n d) (beal_wc n d)
      (beal_deg_homog_idx n) (beal_deg_homog_idx n) (poly_var k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PA_SUB_MAT_CONGR THEN EXISTS_TAC `{j:num | j < n}` THEN
    ASM_SIMP_TAC[BEAL_PA_AFFINE_ONE; FINITE_NUMSEG_LT; BEAL_DEG_HOMOG_IDX];
    MATCH_MP_TAC BEAL_PA_SUB_MAT_X THEN
    MESON_TAC[BEAL_DEG_HOMOG_IDX; BEAL_DEG_HOMOG_IDX_INJ]]);;

(* The entries of a matrix indexed by {j | j < n}, and the typing of the     *)
(* linear substitution of a matrix                                           *)
let BEAL_DEG_ACTION_ENTRY = prove
 (`!(k:A ring) (n:num) A i j.
        A IN rmatrix k {j | j < n} {j | j < n} /\ i < n /\ j < n
        ==> A i j IN ring_carrier k`,
  ASM_SMT_TAC[RMATRIX_ENTRY]);;

let BEAL_DEG_ACTION_AFFINE = prove
 (`!(k:A ring) (n:num) A v.
        A IN rmatrix k {j | j < n} {j | j < n} /\ v < n
        ==> beal_pa_affine k {j | j < n} A (\i. ring_0 k) v IN
            ring_carrier (poly_ring k {j | j < n})`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PA_AFFINE THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; RING_0; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_DEG_ACTION_ENTRY]);;

let BEAL_DEG_HOMOG_MAT_MUL = prove
 (`!(k:A ring) (n:num) d A B.
        A IN rmatrix k {j | j < n} {j | j < n} /\
        B IN rmatrix k {j | j < n} {j | j < n}
        ==> beal_deg_homog_mat k n d
              (rmatrix_mul k {j | j < n} {j | j < n} {j | j < n} A B) =
            rmatrix_mul k (beal_wc n d) (beal_wc n d) (beal_wc n d)
              (beal_deg_homog_mat k n d A) (beal_deg_homog_mat k n d B)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_homog_mat] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `{j:num | j < n}`; `{j:num | j < n}`; `{j:num | j < n}`;
    `beal_wc n d`; `beal_wc n d`; `beal_wc n d`;
    `beal_deg_homog_idx n`; `beal_deg_homog_idx n`; `beal_deg_homog_idx n`;
    `beal_pa_affine (k:A ring) {j | j < n} (A:num->num->A) (\i. ring_0 k)`;
    `beal_pa_affine (k:A ring) {j | j < n} (B:num->num->A) (\i. ring_0 k)`]
   BEAL_PA_SUB_MAT_MUL_OF_CLOSED) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_WC_FINITE; BEAL_DEG_HOMOG_CLOSED; IN_ELIM_THM;
                 BEAL_DEG_ACTION_AFFINE] THEN
    ASM_SMT_TAC[BEAL_DEG_HOMOG_IDX; BEAL_DEG_HOMOG_IDX_INJ];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC BEAL_PA_SUB_MAT_CONGR THEN EXISTS_TAC `{j:num | j < n}` THEN
  ASM_SIMP_TAC[BEAL_DEG_HOMOG_IDX; BEAL_PA_BIND_AFFINE_AFFINE; FINITE_NUMSEG_LT;
    RING_0; RMATRIX_ENTRY; beal_pa_affine; RMATRIX_APPLY_COMPONENT;
    RING_ADD_RZERO; RING_SUM_EQ_0; RING_MUL_RZERO]);;

let BEAL_DEG_HOMOG_MAT_MAP = prove
 (`!(k:A ring) (k':C ring) phi (n:num) d A.
        ring_homomorphism (k,k') phi /\
        A IN rmatrix k {j | j < n} {j | j < n}
        ==> rmatrix_map phi (beal_wc n d) (beal_wc n d)
              (beal_deg_homog_mat k n d A) =
            beal_deg_homog_mat k' n d
              (rmatrix_map phi {j | j < n} {j | j < n} A)`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `k':C ring`; `ph:A->C`; `n:num`; `d:num`;
    `A:num->num->A`] THEN
  STRIP_TAC THEN REWRITE_TAC[beal_deg_homog_mat] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k':C ring`; `ph:A->C`; `{j:num | j < n}`; `{j:num | j < n}`;
    `beal_wc n d`; `beal_wc n d`; `beal_deg_homog_idx n`;
    `beal_deg_homog_idx n`;
    `beal_pa_affine (k:A ring) {j | j < n} (A:num->num->A) (\i. ring_0 k)`]
   BEAL_PA_MAP_SUB_MAT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_HOMOG_IDX; BEAL_PA_AFFINE; FINITE_NUMSEG_LT; RING_0;
     RMATRIX_ENTRY];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC BEAL_PA_SUB_MAT_CONGR THEN EXISTS_TAC `{j:num | j < n}` THEN
  CONJ_TAC THENL [MESON_TAC[BEAL_DEG_HOMOG_IDX]; ALL_TAC] THEN
  X_GEN_TAC `v:num` THEN DISCH_TAC THEN BETA_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k':C ring`; `ph:A->C`; `{j:num | j < n}`; `{j:num | j < n}`;
    `A:num->num->A`; `(\i. ring_0 k):num->A`; `v:num`]
   BEAL_PA_MAP_AFFINE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_NUMSEG_LT; RING_0; RMATRIX_ENTRY];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  REFL_TAC);;

(* Typing of beal_deg_homog_mon *)
let BEAL_DEG_HOMOG_MON = prove
 (`!(k:A ring) (n:num) d x.
        beal_deg_homog_mon k n d x IN rvector k (beal_wc n d)`,
  REWRITE_TAC[beal_deg_homog_mon; RVECTOR_RESTRICTION; RING_PRODUCT]);;

let BEAL_DEG_HOMOG_MONO_EVAL_IDX = prove
 (`!(k:A ring) (n:num) d x m.
        m IN beal_wc n d /\ (!j. j < n ==> x j IN ring_carrier k)
        ==> tr_poly_action_eval_vec k x (beal_deg_homog_idx n m) =
            beal_deg_homog_mon k n d x m`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_deg_homog_mon; RESTRICTION; beal_deg_homog_idx] THEN
  ASM_SMT_TAC[BEAL_PA_MONO_EVAL_PROD; FINITE_NUMSEG_LT; BEAL_WC_MONOMIAL]);;

let BEAL_DEG_HOMOG_ACTION = prove
 (`!(k:A ring) (n:num) d A x.
        A IN rmatrix k {j | j < n} {j | j < n} /\
        (!j. j < n ==> x j IN ring_carrier k)
        ==> rmatrix_apply k (beal_wc n d) (beal_wc n d)
              (beal_deg_homog_mat k n d A) (beal_deg_homog_mon k n d x) =
            beal_deg_homog_mon k n d
              (rmatrix_apply k {j | j < n} {j | j < n} A x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RVECTOR_EQ THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `beal_wc n d`] THEN
  REWRITE_TAC[RMATRIX_APPLY; BEAL_DEG_HOMOG_MON] THEN
  X_GEN_TAC `m:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `{j:num | j < n}`; `{j:num | j < n}`;
    `beal_wc n d`; `beal_wc n d`; `beal_deg_homog_idx n`;
    `beal_deg_homog_idx n`;
    `beal_pa_affine (k:A ring) {j | j < n} (A:num->num->A) (\i. ring_0 k)`;
    `x:num->A`] BEAL_PA_SUB_MAT_MUL_VEC_MONO_EVAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_WC_FINITE; BEAL_DEG_HOMOG_CLOSED; IN_ELIM_THM;
                 BEAL_DEG_ACTION_AFFINE] THEN
    ASM_SMT_TAC[BEAL_DEG_HOMOG_IDX; BEAL_DEG_HOMOG_IDX_INJ];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM beal_deg_homog_mat] THEN
  DISCH_THEN(MP_TAC o C AP_THM `m:idx`) THEN
  ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; RESTRICTION] THEN
  SUBGOAL_THEN
   `ring_sum k (beal_wc n d)
      (\j. ring_mul k (beal_deg_homog_mat k n d (A:num->num->A) m j)
                      (beal_deg_homog_mon k n d x j)) =
    ring_sum k (beal_wc n d)
      (\j. ring_mul k (beal_deg_homog_mat k n d A m j)
             (tr_poly_action_eval_vec k x (beal_deg_homog_idx n j)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[BEAL_DEG_HOMOG_MONO_EVAL_IDX];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `n:num`; `d:num`;
    `rmatrix_apply k {j:num | j < n} {j:num | j < n} (A:num->num->A) x`;
    `m:idx`] BEAL_DEG_HOMOG_MONO_EVAL_IDX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `{j:num | j < n}`; `{j:num | j < n}`; `A:num->num->A`;
      `x:num->A`] RMATRIX_APPLY) THEN
    SIMP_TAC[IN_RVECTOR; IN_ELIM_THM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC BEAL_PA_MONO_EVAL_CONGR THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(i:num) < n` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_HOMOG_IDX; monomial];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; IN_ELIM_THM] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `{j:num | j < n}`; `A:num->num->A`; `(\i. ring_0 k):num->A`;
    `x:num->A`; `i:num`] BEAL_PA_EVAL_AFFINE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_0; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_DEG_ACTION_ENTRY];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_ADD_RZERO THEN REWRITE_TAC[RING_SUM]);;

let BEAL_DEG_HOMOG_MAT_DIAGONAL = prove
 (`!(k:A ring) (n:num) d x.
        (!j. j < n ==> x j IN ring_carrier k)
        ==> beal_deg_homog_mat k n d (rmatrix_diagonal k {j | j < n} x) =
            rmatrix_diagonal k (beal_wc n d) (beal_deg_homog_mon k n d x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `beal_wc n d`; `beal_wc n d`] THEN
  REWRITE_TAC[BEAL_DEG_HOMOG_MAT] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RMATRIX_DIAGONAL; BEAL_DEG_HOMOG_MON; IN_RVECTOR];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:idx`; `b:idx`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_deg_homog_mat; BEAL_PA_SUB_MAT_APPLY;
    RMATRIX_DIAGONAL_COMPONENT; BEAL_PA_MONO_EVAL_AFFINE_DIAGONAL;
    FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_DEG_HOMOG_IDX] THEN
  ASM_SMT_TAC[tr_mv_polynomial_monomial; BEAL_DEG_HOMOG_MONO_EVAL_IDX;
    BEAL_DEG_HOMOG_IDX_INJ]);;

(* Typing and value of beal_deg_homog_hub (for ~(n = 0)) *)
let BEAL_DEG_HOMOG_HUB = prove
 (`!(n:num) d. ~(n = 0) ==> beal_deg_homog_hub n d IN beal_wc n d`,
  ASM_SMT_TAC[beal_deg_homog_hub; BEAL_WC_MK_IN; BEAL_WC_SUM_SINGLE]);;

let BEAL_DEG_HOMOG_HUB_VAL = prove
 (`!(n:num) d i.
        ~(n = 0)
        ==> beal_wc_val n (beal_deg_homog_hub n d) i =
            if i = 0 then d else 0`,
  ASM_SMT_TAC[beal_deg_homog_hub; BEAL_WC_VAL_MK; BEAL_WC_VAL_OUTSIDE]);;

let BEAL_DEG_HOMOG_MON_ZERO = prove
 (`!(k:A ring) (n:num) d x.
        ~(n = 0) /\ (!j. j < n ==> x j IN ring_carrier k)
        ==> beal_deg_homog_mon k n d x (beal_deg_homog_hub n d) =
            ring_pow k (x 0) d`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_deg_homog_mon; RESTRICTION; BEAL_DEG_HOMOG_HUB;
               BEAL_DEG_HOMOG_HUB_VAL] THEN
  TRANS_TAC EQ_TRANS
   `ring_product k {j:num | j < n}
      (\j. if j = 0 then ring_pow k ((x:num->A) 0) d else ring_1 k)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_EQ; RING_POW_0];
    ASM_SIMP_TAC[RING_PRODUCT_DELTA; IN_ELIM_THM; RING_POW; LT_NZ]]);;

let BEAL_DEG_HOMOG_MON_SINGLE = prove
 (`!(k:A ring) (n:num) d.
        ~(n = 0)
        ==> beal_deg_homog_mon k n d
              (\j. if j = 0 then ring_1 k else ring_0 k) =
            RESTRICTION (beal_wc n d)
              (\m. if m = beal_deg_homog_hub n d then ring_1 k
                   else ring_0 k)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [beal_deg_homog_mon] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `m:idx` THEN DISCH_TAC THEN
  COND_CASES_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_HOMOG_HUB_VAL; RING_PRODUCT_EQ_1; RING_POW_ONE;
     RING_POW_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `?i:num. i < n /\ ~(i = 0) /\ ~(beal_wc_val n m i = 0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MESON[] `(?i:num. P i /\ Q i /\ ~R i) <=>
                         ~(!i. P i /\ Q i ==> R i)`] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(m = beal_deg_homog_hub n d)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_WC_VAL_INJ THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `d:num`; `d:num`] THEN
    ASM_SIMP_TAC[BEAL_DEG_HOMOG_HUB; BEAL_DEG_HOMOG_HUB_VAL] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`n:num`; `d:num`; `m:idx`] BEAL_WC_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS
     `nsum {i:num | i < n} (\i. if i = 0 then beal_wc_val n m 0 else 0)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[NSUM_DELTA; IN_ELIM_THM; LT_NZ];
      ASM_SMT_TAC[NSUM_EQ]];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `i:num` THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_POW_ZERO]);;

let BEAL_DEG_HOMOG_TO_HUB = prove
 (`!(k:A ring) (n:num) d A m.
        ~(n = 0) /\ A IN rmatrix k {j | j < n} {j | j < n} /\
        (!i. i < n ==> A i 0 = ring_1 k) /\ m IN beal_wc n d
        ==> beal_deg_homog_mat k n d A m (beal_deg_homog_hub n d) =
            ring_1 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `n:num`; `d:num`; `A:num->num->A`;
    `(\j. if j = 0 then ring_1 k else ring_0 k):num->A`]
   BEAL_DEG_HOMOG_ACTION) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_DEG_HOMOG_MON_SINGLE] THEN
  DISCH_THEN(MP_TAC o C AP_THM `m:idx`) THEN
  ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT] THEN
  SUBGOAL_THEN
   `ring_sum k (beal_wc n d)
     (\j. ring_mul k (beal_deg_homog_mat k n d (A:num->num->A) m j)
        (RESTRICTION (beal_wc n d)
           (\m. if m = beal_deg_homog_hub n d then ring_1 k else ring_0 k)
           j)) =
    beal_deg_homog_mat k n d A m (beal_deg_homog_hub n d)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum k (beal_wc n d)
       (\j. ring_mul k (beal_deg_homog_mat k n d (A:num->num->A) m j)
              (if j = beal_deg_homog_hub n d then ring_1 k else ring_0 k))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION];
      MP_TAC(ISPECL
       [`k:A ring`; `beal_wc n d`; `beal_deg_homog_hub n d`;
        `beal_deg_homog_mat k n d (A:num->num->A) m`]
       RING_SUM_DELTA_MUL) THEN
      ASM_SMT_TAC[BEAL_DEG_HOMOG_HUB; RMATRIX_ENTRY; BEAL_DEG_HOMOG_MAT]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[beal_deg_homog_mon; RESTRICTION] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; IN_ELIM_THM; RING_SUM_MUL_DELTA;
    BEAL_DEG_ACTION_ENTRY; LT_NZ; RING_POW_ONE]);;

let BEAL_DEG_HOMOG_FROM_HUB = prove
 (`!(k:A ring) (n:num) d A m.
        ~(n = 0) /\ A IN rmatrix k {j | j < n} {j | j < n} /\
        (!i. i < n ==> A 0 i = ring_1 k) /\ m IN beal_wc n d
        ==> beal_deg_homog_mat k n d A (beal_deg_homog_hub n d) m =
            ring_of_num k
              (beal_deg_multinomial {j | j < n} (beal_wc_val n m))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_deg_homog_mat; BEAL_PA_SUB_MAT_APPLY;
               BEAL_DEG_HOMOG_HUB] THEN
  MP_TAC(ISPECL
   [`poly_ring (k:A ring) {j:num | j < n}`; `n:num`; `d:num`;
    `beal_pa_affine (k:A ring) {j | j < n} (A:num->num->A) (\i. ring_0 k)`;
    `beal_deg_homog_hub n d`] BEAL_DEG_HOMOG_MONO_EVAL_IDX) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_DEG_HOMOG_HUB; BEAL_DEG_ACTION_AFFINE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[BEAL_DEG_HOMOG_MON_ZERO; BEAL_DEG_ACTION_AFFINE] THEN
  SUBGOAL_THEN
   `beal_pa_affine (k:A ring) {j | j < n} (A:num->num->A) (\i. ring_0 k) 0 =
    ring_sum (poly_ring k {j | j < n}) {j | j < n} (\i. poly_var k i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_pa_affine; POLY_CONST_0] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_ADD_RZERO o lhand o snd) THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
       `!p:(num->num)->A.
          p IN ring_carrier (poly_ring k {j:num | j < n})
          ==> ring_powerseries k p`
       (fun th -> MATCH_MP_TAC th) THENL
       [ASM_SIMP_TAC[POLY_RING; IN_ELIM_THM; RING_POLYNOMIAL_IMP_POWERSERIES];
        REWRITE_TAC[RING_SUM]];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[RING_SUM_EQ; POLY_CONST_1; POLY_MUL_LID;
      RING_POWERSERIES_VAR];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_DEG_MULTINOMIAL_COEFF; BEAL_DEG_HOMOG_IDX; FINITE_NUMSEG_LT;
    beal_deg_homog_idx]);;

(* ------------------------------------------------------------------------- *)
(* Blocks: the keys, the block monomials, the block representation.          *)
(* ------------------------------------------------------------------------- *)

(* The keys are finite, and not empty for ~(n = 0) *)
let BEAL_DEG_KEYS_FINITE = prove
 (`!(n:num) (u:I->bool) d. FINITE u ==> FINITE (beal_deg_keys n u d)`,
  SIMP_TAC[beal_deg_keys; TR_BASIC_FINITE_IXPI; BEAL_WC_FINITE]);;

let BEAL_DEG_KEYS_NONEMPTY = prove
 (`!(n:num) (u:I->bool) d. ~(n = 0) ==> ~(beal_deg_keys n u d = {})`,
  SIMP_TAC[beal_deg_keys; TR_BASIC_IXPI_EQ_EMPTY; BEAL_WC_NONEMPTY]);;

(* Typing of beal_deg_block_mon *)
let BEAL_DEG_BLOCK_MON = prove
 (`!(k:A ring) (n:num) (u:I->bool) d x.
        beal_deg_block_mon k n u d x IN rvector k (beal_deg_keys n u d)`,
  REWRITE_TAC[beal_deg_block_mon; RVECTOR_RESTRICTION; RING_PRODUCT]);;

(* beal_deg_rep is a matrix *)
let BEAL_DEG_REP_IN_RMATRIX = prove
 (`!(k:A ring) (n:num) (u:I->bool) d G.
        beal_deg_rep k n u d G IN
        rmatrix k (beal_deg_keys n u d) (beal_deg_keys n u d)`,
  REWRITE_TAC[beal_deg_rep; RMATRIX_RESTRICTION; RING_PRODUCT]);;

let BEAL_DEG_REP_APPLY = prove
 (`!(k:A ring) (n:num) (u:I->bool) d G m l.
        m IN beal_deg_keys n u d /\ l IN beal_deg_keys n u d
        ==> beal_deg_rep k n u d G m l =
            ring_product k u
              (\i. beal_deg_homog_mat k n (d i) (G i)
                     (ixapp u m i) (ixapp u l i))`,
  SIMP_TAC[beal_deg_rep; RESTRICTION]);;

(* beal_deg_rep is the Kronecker product of the matrices                     *)
(* beal_deg_homog_mat k n (d i) (G i), read on the codes of the keys         *)
let BEAL_DEG_REP_KRONECKER = prove
 (`!(k:A ring) (n:num) (u:I->bool) d G.
        FINITE u
        ==> beal_deg_rep k n u d G =
            rmatrix_reindex (\m. RESTRICTION u (ixapp u m))
                            (\m. RESTRICTION u (ixapp u m))
              (beal_deg_keys n u d) (beal_deg_keys n u d)
              (tr_matrix_approx_pi_kronecker k u
                 (\i. beal_wc n (d i)) (\i. beal_wc n (d i))
                 (\i. beal_deg_homog_mat k n (d i) (G i)))`,
  ASM_SIMP_TAC[beal_deg_rep; rmatrix_reindex; RMATRIX_RESTRICTION_EQ;
    RESTRICTION_IN_CARTESIAN_PRODUCT; beal_deg_keys; TR_BASIC_IXAPP_IN_IXPI;
    TR_MATRIX_APPROX_PI_KRONECKER_APPLY; RESTRICTION]);;

(* beal_deg_homog_mat of an invertible matrix has an invertible determinant  *)
(* (from BEAL_DEG_HOMOG_MAT_MUL and BEAL_DEG_HOMOG_MAT_ONE)                  *)
let BEAL_DEG_ACTION_HOMOG_UNIT = prove
 (`!(k:A ring) (n:num) d G.
        G IN group_carrier (rmatrix_general_linear_group k {j | j < n})
        ==> ring_unit k
              (ring_det k (beal_wc n d) (beal_deg_homog_mat k n d G))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP; FINITE_NUMSEG_LT] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `beal_wc n d`; `beal_deg_homog_mat k n d (G:num->num->A)`;
    `beal_deg_homog_mat k n d (rmatrix_inv k {j | j < n} (G:num->num->A))`]
   RMATRIX_RINV_UNIQUE) THEN
  ASM_SMT_TAC[BEAL_WC_FINITE; BEAL_DEG_HOMOG_MAT; BEAL_DEG_HOMOG_MAT_MUL;
    RMATRIX_INV; RMATRIX_MUL_RINV; FINITE_NUMSEG_LT; BEAL_DEG_HOMOG_MAT_ONE]);;

(* The decoding \m. RESTRICTION u (ixapp u m) of the keys: it maps the keys  *)
(* into the cartesian product of the sets of weak compositions, is           *)
(* injective on the keys, and its image is the whole cartesian product       *)
let BEAL_DEG_ACTION_DECODE = prove
 (`!(n:num) (u:I->bool) d m.
        FINITE u /\ m IN beal_deg_keys n u d
        ==> RESTRICTION u (ixapp u m) IN
            cartesian_product u (\i. beal_wc n (d i)) /\
            (!i. i IN u ==> ixapp u m i IN beal_wc n (d i))`,
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; beal_deg_keys;
    RESTRICTION_IN_CARTESIAN_PRODUCT]);;

let BEAL_DEG_ACTION_DECODE_INJ = prove
 (`!(n:num) (u:I->bool) d m l.
        FINITE u /\ m IN beal_deg_keys n u d /\ l IN beal_deg_keys n u d /\
        RESTRICTION u (ixapp u m) = RESTRICTION u (ixapp u l)
        ==> m = l`,
  ASM_SMT_TAC[RESTRICTION_EXTENSION; beal_deg_keys; TR_BASIC_IXPI_EXT]);;

let BEAL_DEG_ACTION_DECODE_IMAGE = prove
 (`!(n:num) (u:I->bool) d.
        FINITE u
        ==> IMAGE (\m. RESTRICTION u (ixapp u m)) (beal_deg_keys n u d) =
            cartesian_product u (\i. beal_wc n (d i))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_deg_keys; TR_BASIC_IXPI_IMAGE;
    GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:B. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
  X_GEN_TAC `x:I->idx` THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; o_THM] THEN
  ASM_SMT_TAC[RESTRICTION_EXTENSION; TR_BASIC_IXAPP_IXFUN; RESTRICTION_FIXPOINT;
    IN]);;

(* beal_deg_rep depends on the family G at the indices in u only             *)
let BEAL_DEG_ACTION_REP_CONGR = prove
 (`!(k:A ring) (n:num) (u:I->bool) d G H.
        (!i. i IN u ==> G i = H i)
        ==> beal_deg_rep k n u d G = beal_deg_rep k n u d H`,
  ASM_SIMP_TAC[beal_deg_rep]);;

(* beal_deg_block_mon is the Kronecker product of the vectors                *)
(* beal_deg_homog_mon, read on the codes of the keys                         *)
let BEAL_DEG_ACTION_BLOCK_MON_KRON = prove
 (`!(k:A ring) (n:num) (u:I->bool) d x m.
        FINITE u /\ m IN beal_deg_keys n u d
        ==> beal_deg_block_mon k n u d x m =
            beal_kron_vec k u (\i. beal_wc n (d i))
              (\i. beal_deg_homog_mon k n (d i) (x i))
              (RESTRICTION u (ixapp u m))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_DEG_ACTION_DECODE; BEAL_KRON_VEC_APPLY; beal_deg_block_mon;
    RESTRICTION; beal_deg_homog_mon]);;

(* The values of beal_deg_rep are invertible *)
let BEAL_DEG_REP = prove
 (`!(k:A ring) (n:num) (u:I->bool) d G.
        FINITE u /\
        (!i. i IN u
             ==> G i IN group_carrier
                          (rmatrix_general_linear_group k {j | j < n}))
        ==> beal_deg_rep k n u d G IN
            group_carrier
              (rmatrix_general_linear_group k (beal_deg_keys n u d))`,
  ASM_SMT_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP; BEAL_DEG_KEYS_FINITE;
    BEAL_DEG_REP_IN_RMATRIX; BEAL_DEG_REP_KRONECKER; RING_DET_RMATRIX_REINDEX;
    BEAL_DEG_ACTION_DECODE_INJ; BEAL_DEG_ACTION_DECODE_IMAGE;
    TR_MATRIX_APPROX_IS_UNIT_PI_KRONECKER; BEAL_WC_FINITE; BEAL_DEG_HOMOG_MAT;
    BEAL_DEG_ACTION_HOMOG_UNIT]);;

let BEAL_DEG_REP_ONE = prove
 (`!(k:A ring) (n:num) (u:I->bool) d.
        FINITE u
        ==> beal_deg_rep k n u d (\i. rmatrix_1 k {j | j < n}) =
            rmatrix_1 k (beal_deg_keys n u d)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_DEG_REP_KRONECKER;
    BEAL_DEG_HOMOG_MAT_ONE] THEN
  ASM_SMT_TAC[TR_MATRIX_APPROX_PI_KRONECKER_ONE; BEAL_DEG_ACTION_DECODE_IMAGE;
    RMATRIX_REINDEX_1; BEAL_DEG_ACTION_DECODE_INJ]);;

let BEAL_DEG_REP_MUL = prove
 (`!(k:A ring) (n:num) (u:I->bool) d G H.
        FINITE u /\
        (!i. i IN u
             ==> G i IN rmatrix k {j | j < n} {j | j < n} /\
                 H i IN rmatrix k {j | j < n} {j | j < n})
        ==> beal_deg_rep k n u d
              (\i. rmatrix_mul k {j | j < n} {j | j < n} {j | j < n}
                     (G i) (H i)) =
            rmatrix_mul k (beal_deg_keys n u d) (beal_deg_keys n u d)
                          (beal_deg_keys n u d)
              (beal_deg_rep k n u d G) (beal_deg_rep k n u d H)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_DEG_REP_KRONECKER] THEN
  SUBGOAL_THEN
   `tr_matrix_approx_pi_kronecker (k:A ring) (u:I->bool)
      (\i. beal_wc n (d i)) (\i. beal_wc n (d i))
      (\i. beal_deg_homog_mat k n (d i)
             (rmatrix_mul k {j | j < n} {j | j < n} {j | j < n}
                (G i) (H i))) =
    rmatrix_mul k (cartesian_product u (\i. beal_wc n (d i)))
                  (cartesian_product u (\i. beal_wc n (d i)))
                  (cartesian_product u (\i. beal_wc n (d i)))
      (tr_matrix_approx_pi_kronecker k u
         (\i. beal_wc n (d i)) (\i. beal_wc n (d i))
         (\i. beal_deg_homog_mat k n (d i) (G i)))
      (tr_matrix_approx_pi_kronecker k u
         (\i. beal_wc n (d i)) (\i. beal_wc n (d i))
         (\i. beal_deg_homog_mat k n (d i) (H i)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM TR_MATRIX_APPROX_PI_KRONECKER_MUL; BEAL_WC_FINITE;
     BEAL_DEG_HOMOG_MAT] THEN
    MATCH_MP_TAC TR_MATRIX_APPROX_PI_KRONECKER_ENTRIES_EQ THEN
    ASM_SIMP_TAC[BEAL_DEG_HOMOG_MAT_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_DEG_ACTION_DECODE_IMAGE; RMATRIX_REINDEX_MUL;
    BEAL_DEG_ACTION_DECODE_INJ]);;

let BEAL_DEG_REP_INV = prove
 (`!(k:A ring) (n:num) (u:I->bool) d G.
        FINITE u /\
        (!i. i IN u
             ==> G i IN group_carrier
                          (rmatrix_general_linear_group k {j | j < n}))
        ==> beal_deg_rep k n u d (\i. rmatrix_inv k {j | j < n} (G i)) =
            rmatrix_inv k (beal_deg_keys n u d) (beal_deg_rep k n u d G)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP; FINITE_NUMSEG_LT] THEN
  ASM_SMT_TAC[RMATRIX_RINV_UNIQUE; BEAL_DEG_KEYS_FINITE;
    BEAL_DEG_REP_IN_RMATRIX; BEAL_DEG_REP_MUL; RMATRIX_INV;
    BEAL_DEG_ACTION_REP_CONGR; RMATRIX_MUL_RINV; FINITE_NUMSEG_LT;
    BEAL_DEG_REP_ONE]);;

let BEAL_DEG_REP_ACTION = prove
 (`!(k:A ring) (n:num) (u:I->bool) d G x.
        FINITE u /\
        (!i. i IN u ==> G i IN rmatrix k {j | j < n} {j | j < n}) /\
        (!i j. i IN u /\ j < n ==> x i j IN ring_carrier k)
        ==> rmatrix_apply k (beal_deg_keys n u d) (beal_deg_keys n u d)
              (beal_deg_rep k n u d G) (beal_deg_block_mon k n u d x) =
            beal_deg_block_mon k n u d
              (\i. rmatrix_apply k {j | j < n} {j | j < n} (G i) (x i))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RVECTOR_EQ THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `beal_deg_keys n (u:I->bool) d`] THEN
  REWRITE_TAC[RMATRIX_APPLY; BEAL_DEG_BLOCK_MON] THEN
  X_GEN_TAC `m:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; BEAL_DEG_ACTION_BLOCK_MON_KRON] THEN
  MP_TAC(SPEC_ALL BEAL_DEG_ACTION_DECODE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:I->bool`; `\i:I. beal_wc n (d i)`;
    `\i:I. beal_wc n (d i)`;
    `\i:I. beal_deg_homog_mat (k:A ring) n (d i) (G i)`;
    `\i:I. beal_deg_homog_mon (k:A ring) n (d i) (x i)`]
   BEAL_KRON_MUL_VEC) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WC_FINITE; BEAL_DEG_HOMOG_MAT; BEAL_DEG_HOMOG_MON;
     IN_RVECTOR];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `RESTRICTION (u:I->bool) (ixapp u m)`) THEN
  ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; BEAL_KRON_VEC_APPLY;
    GSYM BEAL_DEG_ACTION_DECODE_IMAGE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o
    lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN ASM_MESON_TAC[BEAL_DEG_ACTION_DECODE_INJ];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(a:A) = a' /\ b = b' ==> a' = b ==> a = b'`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[o_THM; BEAL_DEG_ACTION_DECODE; BEAL_DEG_REP_KRONECKER;
      RMATRIX_REINDEX_COMPONENT; BEAL_KRON_VEC_APPLY];
    MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SMT_TAC[BEAL_DEG_HOMOG_ACTION]]);;

let BEAL_DEG_REP_DIAGONAL = prove
 (`!(k:A ring) (n:num) (u:I->bool) d G x.
        FINITE u /\
        (!i j. i IN u /\ j < n ==> x i j IN ring_carrier k) /\
        (!i. i IN u ==> G i = rmatrix_diagonal k {j | j < n} (x i))
        ==> beal_deg_rep k n u d G =
            rmatrix_diagonal k (beal_deg_keys n u d)
              (beal_deg_block_mon k n u d x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_DEG_REP_KRONECKER] THEN
  SUBGOAL_THEN
   `tr_matrix_approx_pi_kronecker (k:A ring) (u:I->bool)
      (\i. beal_wc n (d i)) (\i. beal_wc n (d i))
      (\i. beal_deg_homog_mat k n (d i) (G i)) =
    rmatrix_diagonal k (cartesian_product u (\i. beal_wc n (d i)))
      (beal_kron_vec k u (\i. beal_wc n (d i))
         (\i. beal_deg_homog_mon k n (d i) (x i)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `u:I->bool`; `\i:I. beal_wc n (d i)`;
      `\i:I. beal_deg_homog_mon (k:A ring) n (d i) (x i)`]
     BEAL_KRON_DIAGONAL) THEN
    ASM_SMT_TAC[BEAL_DEG_HOMOG_MON; IN_RVECTOR;
      TR_MATRIX_APPROX_PI_KRONECKER_ENTRIES_EQ; BEAL_DEG_HOMOG_MAT_DIAGONAL];
    ALL_TAC] THEN
  REWRITE_TAC[rmatrix_reindex; rmatrix_diagonal; RMATRIX_RESTRICTION_EQ] THEN
  ASM_SMT_TAC[BEAL_DEG_ACTION_DECODE; RESTRICTION;
    BEAL_DEG_ACTION_BLOCK_MON_KRON; BEAL_DEG_ACTION_DECODE_INJ]);;

type_invention_error := false;;
