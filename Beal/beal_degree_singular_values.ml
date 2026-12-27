(* ========================================================================= *)
(* Invertible matrices over a field with a nonarchimedean absolute value:    *)
(* the log-price beal_deg_sp of a unit and beal_deg_lcd of a determinant,    *)
(* row scalings beal_deg_dia, entry bounds beal_deg_size, isometries         *)
(* beal_deg_iso of the sup norm, the determinant of a triangular matrix,     *)
(* column reduction by isometries (BEAL_DEG_ECHELON), and the existence of   *)
(* singular values (beal_deg_sing) together with a triangular diagonal       *)
(* (beal_deg_tdiag).                                                         *)
(*                                                                           *)
(*   beal_deg_sp v x                   the log-price log (v x) of a unit x   *)
(*   beal_deg_lcd k v s A              the log-price of the determinant of A *)
(*   beal_deg_dia k s d                the diagonal matrix of d              *)
(*   beal_deg_size v s A b             all entries of A have size at most b  *)
(*   beal_deg_iso k v s A              A is an isometry: the entries of A    *)
(*                                     and of its inverse have size <= 1     *)
(*   beal_deg_tri k s rho M            triangular support with strict        *)
(*                                     increase of the rank rho off the      *)
(*                                     diagonal                              *)
(*   rmatrix_swap k s i j              the matrix of the transposition (i j) *)
(*                                     (Library/rmatrix_smith.ml)            *)
(*   beal_deg_sing k v s A d           singular values d of A: isometries on *)
(*                                     both sides of the diagonal matrix     *)
(*   beal_deg_tdiag k v s A e          a triangular diagonal e of A after an *)
(*                                     isometry on the right only            *)
(*                                                                           *)
(* Encoding (the representation of matrices in the degree files).            *)
(* - The field with its absolute value is k:A ring with field k and          *)
(*   v:A->real with absolute_value k v (ANT/dedekind_absolute.ml; for a      *)
(*   price model L these are beal_cone_pm_ring L and beal_cone_pm_av L).     *)
(*   That v is nonarchimedean is nonarchimedean_absolute_value k v, which    *)
(*   contains absolute_value k v.                                            *)
(* - The index set is a finite set s:N->bool of an arbitrary type N          *)
(*   (FINITE s is a hypothesis; its size is CARD s). The files that use      *)
(*   these theorems instantiate N to num ({j | j < n}) and to idx (the index *)
(*   sets of tensors).                                                       *)
(* - A matrix is a matrix of Library/rmatrix.ml: A:N->N->A with              *)
(*   A IN rmatrix k s s (entries in the carrier, extensional outside s, so   *)
(*   that equal matrices are equal functions and matrices can be arguments   *)
(*   of arbitrary functions). An invertible matrix is a matrix A with        *)
(*       A IN group_carrier (rmatrix_general_linear_group k s)               *)
(*   (that is A IN rmatrix k s s and ring_unit k (ring_det k s A):           *)
(*   IN_RMATRIX_GENERAL_LINEAR_GROUP). The product is                        *)
(*   rmatrix_mul k s s s A B, the unit matrix rmatrix_1 k s, the inverse     *)
(*   rmatrix_inv k s A, the determinant ring_det k s A, an entry the         *)
(*   application A i j (for i, j IN s), a sum over the index set             *)
(*   ring_sum k s or sum s, a product ring_product k s or product s.         *)
(* - A unit is x:A with ring_unit k x (in a field: in the carrier and not    *)
(*   0); a family of units is d:N->A with !i. i IN s ==> ring_unit k (d i),  *)
(*   constrained on s only; products, inverses and 1 are ring_mul, ring_inv, *)
(*   ring_1.                                                                 *)
(* - beal_deg_sp v x = log (v x), used at units only, where v x > 0; every   *)
(*   statement has the unit hypotheses.                                      *)
(* - The validity of the arguments (A invertible, d units) is a hypothesis   *)
(*   of the statements and is not part of the predicates beal_deg_size,      *)
(*   beal_deg_iso, beal_deg_tri, beal_deg_sing, beal_deg_tdiag; the matrices *)
(*   P, Q that beal_deg_sing and beal_deg_tdiag bind are invertible by       *)
(*   definition.                                                             *)
(* - In BEAL_DEG_PIVOT and BEAL_DEG_ECHELON the set of indices is a subset t *)
(*   of the index set s.                                                     *)
(* - beal_deg_dia is a homomorphism from the families of units to the        *)
(*   invertible matrices: BEAL_DEG_DIA (the values are invertible),          *)
(*   BEAL_DEG_DIA_MAP_MUL, _MAP_INV.                                         *)
(* - BEAL_DEG_DIA_MUL and BEAL_DEG_MUL_DIA are stated for arbitrary matrices *)
(*   and entries in the carrier (Beal/beal_degree_determinant.ml applies     *)
(*   them in this generality).                                               *)
(* - The matrix of a transposition, used by BEAL_DEG_MUL_SWAP_COL and        *)
(*   BEAL_DEG_ISO_SWAP, is rmatrix_swap (Library/rmatrix_smith.ml) with the  *)
(*   typing BEAL_DEG_SWAP; the transposition of i and j is swap(i,j).        *)
(* - BEAL_DEG_EXISTS_SING_TRI and BEAL_DEG_EXISTS_SING give the units d      *)
(*   explicitly (the typing of the bound variable).                          *)
(* Inputs: Library/rmatrix.ml, Library/ring_det.ml, ANT/dedekind_absolute.ml *)
(* (through the prelude); Library/rmatrix_smith.ml (not in the prelude; it   *)
(* gives rmatrix_swap and the lemmas named below).                           *)
(* Library lemmas for the proofs: RING_DET_RMATRIX_MUL, _INV, _1, _DIAGONAL, *)
(* RMATRIX_GENERAL_LINEAR_GROUP, RMATRIX_MUL_LINV, _RINV of                  *)
(* Library/rmatrix.ml; ring_det (the Leibniz sum) and the cofactor           *)
(* expansions of Library/ring_det.ml; ABSOLUTE_VALUE_RING_PRODUCT,           *)
(* ABSOLUTE_VALUE_NEG, ABSOLUTE_VALUE_INV (ANT/dedekind_absolute.ml).        *)
(* Of Library/rmatrix_smith.ml (matrices invertible over a valuation ring):  *)
(* an isometry is a member of GL_s of the valuation ring                     *)
(* {x | v x <= &1} (IN_RMATRIX_GL_NONARCHIMEDEAN_INTEGERS: entries of size   *)
(* at most 1 and determinant of size 1; used here for BEAL_DEG_ISO_MK), and  *)
(* RMATRIX_MUL_SWAP_COMPONENT, RMATRIX_DIAGONAL_MUL_ENTRY and                *)
(* RMATRIX_MUL_DIAGONAL_ENTRY (BEAL_DEG_DIA_MUL and BEAL_DEG_MUL_DIA).       *)
(* The proofs of BEAL_DEG_SHEAR, BEAL_DEG_PIVOT, BEAL_DEG_ECHELON: the shear *)
(* matrix is given by its entries and is an isometry by BEAL_DEG_ISO_MK and  *)
(* BEAL_DEG_TRI_DET; BEAL_DEG_PIVOT takes a maximal entry on t CROSS t       *)
(* (BEAL_DEG_ARGMAX), swaps and shears; BEAL_DEG_ECHELON is an induction on  *)
(* CARD t. BEAL_DEG_EXISTS_SING_TRI is proved from BEAL_DEG_ECHELON, and     *)
(* BEAL_DEG_TRI_DET from the Leibniz sum. Auxiliary lemmas: BEAL_DEG_ARGMAX, *)
(* BEAL_DEG_DIV_LE_1.                                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 51 of the 55 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Library/rmatrix_smith.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Finite sum version of the ultrametric bound.                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_DEG_AV_SUM_LE = prove
 (`!(k:A ring) v (s:N->bool) f r.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        (!i. i IN s ==> f i IN ring_carrier k) /\
        &0 <= r /\ (!i. i IN s ==> v (f i) <= r)
        ==> v (ring_sum k s f) <= r`,
  ASM_SMT_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LE]);;

(* ------------------------------------------------------------------------- *)
(* The log-price of a unit.                                                  *)
(* ------------------------------------------------------------------------- *)

let beal_deg_sp = new_definition
 `beal_deg_sp (v:A->real) (x:A) = log (v x)`;;

let BEAL_DEG_EXP_SP = prove
 (`!(k:A ring) v x.
        field k /\ absolute_value k v /\ ring_unit k x
        ==> exp (beal_deg_sp v x) = v x`,
  ASM_SMT_TAC[beal_deg_sp; EXP_LOG; ABSOLUTE_VALUE_POS_LT; FIELD_UNIT]);;

let BEAL_DEG_SP_ONE = prove
 (`!(k:A ring) v.
        field k /\ absolute_value k v ==> beal_deg_sp v (ring_1 k) = &0`,
  ASM_SMT_TAC[beal_deg_sp; ABSOLUTE_VALUE_1; field; LOG_1]);;

let BEAL_DEG_SP_MUL = prove
 (`!(k:A ring) v x y.
        field k /\ absolute_value k v /\ ring_unit k x /\ ring_unit k y
        ==> beal_deg_sp v (ring_mul k x y) =
            beal_deg_sp v x + beal_deg_sp v y`,
  ASM_SMT_TAC[beal_deg_sp; FIELD_UNIT; ABSOLUTE_VALUE_MUL; LOG_MUL;
    ABSOLUTE_VALUE_POS_LT]);;

let BEAL_DEG_SP_INV = prove
 (`!(k:A ring) v x.
        field k /\ absolute_value k v /\ ring_unit k x
        ==> beal_deg_sp v (ring_inv k x) = --beal_deg_sp v x`,
  ASM_SMT_TAC[beal_deg_sp; FIELD_UNIT; ABSOLUTE_VALUE_INV; LOG_INV;
    ABSOLUTE_VALUE_POS_LT]);;

let BEAL_DEG_SP_PROD = prove
 (`!(k:A ring) v (s:N->bool) d.
        field k /\ absolute_value k v /\ FINITE s /\
        (!i. i IN s ==> ring_unit k (d i))
        ==> beal_deg_sp v (ring_product k s d) =
            sum s (\i. beal_deg_sp v (d i))`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SMT_TAC[RING_PRODUCT_CLAUSES; SUM_CLAUSES; BEAL_DEG_SP_ONE;
    ring_unit; BEAL_DEG_SP_MUL; RING_UNIT_PRODUCT]);;

let BEAL_DEG_SP_SURJECTIVE = prove
 (`!(k:A ring) v.
        field k /\ absolute_value k v /\
        (!x. &0 < x ==> ?a. a IN ring_carrier k /\ v a = x)
        ==> !y. ?x. ring_unit k x /\ beal_deg_sp v x = y`,
  ASM_SMT_TAC[REAL_EXP_POS_LT; beal_deg_sp; LOG_EXP; FIELD_UNIT;
    ABSOLUTE_VALUE_0]);;

(* ------------------------------------------------------------------------- *)
(* The log-price of the determinant.                                         *)
(* ------------------------------------------------------------------------- *)

let beal_deg_lcd = new_definition
 `beal_deg_lcd (k:A ring) (v:A->real) (s:N->bool) (A:N->N->A) =
    beal_deg_sp v (ring_det k s A)`;;

let BEAL_DEG_EXP_LCD = prove
 (`!(k:A ring) v (s:N->bool) A.
        field k /\ absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s)
        ==> exp (beal_deg_lcd k v s A) = v (ring_det k s A)`,
  ASM_SMT_TAC[beal_deg_lcd; BEAL_DEG_EXP_SP; IN_RMATRIX_GENERAL_LINEAR_GROUP]);;

let BEAL_DEG_LCD_MUL = prove
 (`!(k:A ring) v (s:N->bool) A B.
        field k /\ absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        B IN group_carrier (rmatrix_general_linear_group k s)
        ==> beal_deg_lcd k v s (rmatrix_mul k s s s A B) =
            beal_deg_lcd k v s A + beal_deg_lcd k v s B`,
  ASM_SMT_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP; beal_deg_lcd; RING_DET_RMATRIX_MUL;
    BEAL_DEG_SP_MUL]);;

let BEAL_DEG_LCD_INV = prove
 (`!(k:A ring) v (s:N->bool) A.
        field k /\ absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s)
        ==> beal_deg_lcd k v s (rmatrix_inv k s A) = --beal_deg_lcd k v s A`,
  ASM_SMT_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP; beal_deg_lcd; RING_DET_RMATRIX_INV;
    BEAL_DEG_SP_INV]);;

(* ------------------------------------------------------------------------- *)
(* Diagonal matrices: left multiplication scales the rows.                   *)
(* ------------------------------------------------------------------------- *)

let beal_deg_dia = new_definition
 `beal_deg_dia (k:A ring) (s:N->bool) (d:N->A) = rmatrix_diagonal k s d`;;

(* The values of beal_deg_dia are invertible *)
let BEAL_DEG_DIA = prove
 (`!(k:A ring) (s:N->bool) d.
        field k /\ FINITE s /\ (!i. i IN s ==> ring_unit k (d i))
        ==> beal_deg_dia k s d IN
            group_carrier (rmatrix_general_linear_group k s)`,
  ASM_SMT_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP; beal_deg_dia;
    RING_DET_RMATRIX_DIAGONAL; RING_UNIT_PRODUCT; RMATRIX_DIAGONAL; ring_unit]);;

let BEAL_DEG_DIA_MUL = prove
 (`!(k:A ring) (s:N->bool) d A i j.
        FINITE s /\ (!i. i IN s ==> d i IN ring_carrier k) /\
        A IN rmatrix k s s /\ i IN s /\ j IN s
        ==> rmatrix_mul k s s s (beal_deg_dia k s d) A i j =
            ring_mul k (d i) (A i j)`,
  SIMP_TAC[beal_deg_dia; RMATRIX_DIAGONAL_MUL_ENTRY]);;

let BEAL_DEG_MUL_DIA = prove
 (`!(k:A ring) (s:N->bool) A d i j.
        FINITE s /\ (!i. i IN s ==> d i IN ring_carrier k) /\
        A IN rmatrix k s s /\ i IN s /\ j IN s
        ==> rmatrix_mul k s s s A (beal_deg_dia k s d) i j =
            ring_mul k (A i j) (d j)`,
  SIMP_TAC[beal_deg_dia; RMATRIX_MUL_DIAGONAL_ENTRY]);;

(* beal_deg_dia is a homomorphism: products *)
let BEAL_DEG_DIA_MAP_MUL = prove
 (`!(k:A ring) (s:N->bool) d e.
        FINITE s /\
        (!i. i IN s ==> d i IN ring_carrier k /\ e i IN ring_carrier k)
        ==> beal_deg_dia k s (\i. ring_mul k (d i) (e i)) =
            rmatrix_mul k s s s (beal_deg_dia k s d) (beal_deg_dia k s e)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `s:N->bool`; `s:N->bool`] THEN
  REWRITE_TAC[RMATRIX_MUL] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[beal_deg_dia; RMATRIX_DIAGONAL; RING_MUL];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_DEG_DIA_MUL; beal_deg_dia; RMATRIX_DIAGONAL;
    RMATRIX_DIAGONAL_COMPONENT] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]);;

(* beal_deg_dia is a homomorphism: inverses *)
let BEAL_DEG_DIA_MAP_INV = prove
 (`!(k:A ring) (s:N->bool) d.
        field k /\ FINITE s /\ (!i. i IN s ==> ring_unit k (d i))
        ==> beal_deg_dia k s (\i. ring_inv k (d i)) =
            rmatrix_inv k s (beal_deg_dia k s d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN s ==> (d:N->A) i IN ring_carrier k /\
                   ring_inv k (d i) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SMT_TAC[ring_unit; RING_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:N->bool`; `beal_deg_dia k (s:N->bool) (d:N->A)`;
                 `beal_deg_dia k (s:N->bool) (\i. ring_inv k ((d:N->A) i))`]
    RMATRIX_RINV_UNIQUE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_deg_dia; RMATRIX_DIAGONAL];
    ASM_SMT_TAC[beal_deg_dia; RMATRIX_DIAGONAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM BEAL_DEG_DIA_MAP_MUL] THEN
  REWRITE_TAC[beal_deg_dia; rmatrix_diagonal; rmatrix_1;
              RMATRIX_RESTRICTION_EQ] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RINV]);;

let BEAL_DEG_LCD_DIA = prove
 (`!(k:A ring) v (s:N->bool) d.
        field k /\ absolute_value k v /\ FINITE s /\
        (!i. i IN s ==> ring_unit k (d i))
        ==> beal_deg_lcd k v s (beal_deg_dia k s d) =
            sum s (\i. beal_deg_sp v (d i))`,
  ASM_SMT_TAC[beal_deg_lcd; beal_deg_dia; RING_DET_RMATRIX_DIAGONAL;
    BEAL_DEG_SP_PROD]);;

(* ------------------------------------------------------------------------- *)
(* Bounds on all entries.                                                    *)
(* ------------------------------------------------------------------------- *)

let beal_deg_size = new_definition
 `beal_deg_size (v:A->real) (s:N->bool) (A:N->N->A) (b:real) <=>
    !i j. i IN s /\ j IN s ==> v (A i j) <= b`;;

(* The column Hadamard bound *)
let BEAL_DEG_AV_DET_LE = prove
 (`!(k:A ring) v (s:N->bool) A b.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        A IN rmatrix k s s /\
        (!i j. i IN s /\ j IN s ==> v (A i j) <= b j)
        ==> v (ring_det k s A) <= product s b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  SUBGOAL_THEN `!j:N. j IN s ==> &0 <= b j` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LE_TRANS; RMATRIX_ENTRY; ABSOLUTE_VALUE_POS]; ALL_TAC] THEN
  REWRITE_TAC[ring_det] THEN MATCH_MP_TAC BEAL_DEG_AV_SUM_LE THEN
  ASM_SIMP_TAC[FINITE_PERMUTATIONS; PRODUCT_POS_LE; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!p. p permutes s
        ==> ring_sign k (p:N->N) IN ring_carrier k /\
            (v:A->real) (ring_sign k p) = &1 /\
            (!i. i IN s ==> p i IN s)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_sign; RING_1; RING_NEG; ABSOLUTE_VALUE_1; ABSOLUTE_VALUE_NEG;
     PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_PRODUCT];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABSOLUTE_VALUE_MUL; RING_PRODUCT; REAL_MUL_LID;
    ABSOLUTE_VALUE_RING_PRODUCT; PRODUCT_LE; PRODUCT_PERMUTE; o_DEF; RMATRIX_ENTRY;
      ABSOLUTE_VALUE_POS]);;

let BEAL_DEG_SIZE_DET_LE = prove
 (`!(k:A ring) v (s:N->bool) A a.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        beal_deg_size v s A a
        ==> exp (beal_deg_lcd k v s A) <= a pow (CARD s)`,
  ASM_SMT_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; BEAL_DEG_EXP_LCD; PRODUCT_CONST;
    BEAL_DEG_AV_DET_LE; IN_RMATRIX_GENERAL_LINEAR_GROUP; beal_deg_size]);;

let BEAL_DEG_SIZE_MUL = prove
 (`!(k:A ring) v (s:N->bool) A B a b.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        B IN group_carrier (rmatrix_general_linear_group k s) /\
        beal_deg_size v s A a /\ beal_deg_size v s B b
        ==> beal_deg_size v s (rmatrix_mul k s s s A B) (a * b)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `FINITE(s:N->bool)` THEN
  ASM_SIMP_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP; beal_deg_size] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
  SUBGOAL_THEN `&0 <= a /\ &0 <= b` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS; RMATRIX_ENTRY];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_DEG_AV_SUM_LE THEN
  ASM_SIMP_TAC[REAL_LE_MUL; RING_MUL; ABSOLUTE_VALUE_MUL; RMATRIX_ENTRY] THEN
  ASM_SMT_TAC[REAL_LE_MUL2; ABSOLUTE_VALUE_POS; RMATRIX_ENTRY]);;

let BEAL_DEG_SIZE_ONE = prove
 (`!(k:A ring) v (s:N->bool).
        field k /\ absolute_value k v
        ==> beal_deg_size v s (rmatrix_1 k s) (&1)`,
  ASM_SMT_TAC[beal_deg_size; RMATRIX_1_COMPONENT; ABSOLUTE_VALUE_0;
    ABSOLUTE_VALUE_1]);;

let BEAL_DEG_SIZE_DIA = prove
 (`!(k:A ring) v (s:N->bool) d b.
        field k /\ absolute_value k v /\
        (!i. i IN s ==> ring_unit k (d i)) /\
        (!i. i IN s ==> beal_deg_sp v (d i) <= b)
        ==> beal_deg_size v s (beal_deg_dia k s d) (exp b)`,
  ASM_SMT_TAC[beal_deg_size; beal_deg_dia; RMATRIX_DIAGONAL_COMPONENT;
    ABSOLUTE_VALUE_0; REAL_EXP_POS_LE; BEAL_DEG_EXP_SP; REAL_EXP_MONO_LE]);;

(* ------------------------------------------------------------------------- *)
(* Isometries for the standard sup norm.                                     *)
(* ------------------------------------------------------------------------- *)

let beal_deg_iso = new_definition
 `beal_deg_iso (k:A ring) (v:A->real) (s:N->bool) (A:N->N->A) <=>
    beal_deg_size v s A (&1) /\
    beal_deg_size v s (rmatrix_inv k s A) (&1)`;;

let BEAL_DEG_ISO_ONE = prove
 (`!(k:A ring) v (s:N->bool).
        field k /\ absolute_value k v /\ FINITE s
        ==> beal_deg_iso k v s (rmatrix_1 k s)`,
  ASM_SMT_TAC[beal_deg_iso; RMATRIX_INV_1; BEAL_DEG_SIZE_ONE]);;

let BEAL_DEG_ISO_INV = prove
 (`!(k:A ring) v (s:N->bool) A.
        field k /\ absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        beal_deg_iso k v s A
        ==> beal_deg_iso k v s (rmatrix_inv k s A)`,
  ASM_SMT_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP; beal_deg_iso; RMATRIX_INV_INV]);;

let BEAL_DEG_ISO_MUL = prove
 (`!(k:A ring) v (s:N->bool) A B.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        B IN group_carrier (rmatrix_general_linear_group k s) /\
        beal_deg_iso k v s A /\ beal_deg_iso k v s B
        ==> beal_deg_iso k v s (rmatrix_mul k s s s A B)`,
  ASM_SMT_TAC[beal_deg_iso; GROUP_INV; RMATRIX_GENERAL_LINEAR_GROUP;
    RMATRIX_INV_MUL; IN_RMATRIX_GENERAL_LINEAR_GROUP; BEAL_DEG_SIZE_MUL]);;

let BEAL_DEG_ISO_LCD_ZERO = prove
 (`!(k:A ring) v (s:N->bool) A.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        beal_deg_iso k v s A
        ==> beal_deg_lcd k v s A = &0`,
  ASM_SMT_TAC[beal_deg_iso; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; GROUP_INV;
    RMATRIX_GENERAL_LINEAR_GROUP; BEAL_DEG_SIZE_DET_LE; BEAL_DEG_LCD_INV;
    REAL_POW_ONE; REAL_EXP_0; REAL_EXP_MONO_LE]);;

let BEAL_DEG_ISO_MK = prove
 (`!(k:A ring) v (s:N->bool) A.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        beal_deg_size v s A (&1) /\ v (ring_det k s A) = &1
        ==> beal_deg_iso k v s A`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[beal_deg_iso] THEN
  ASM_SMT_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE; IN_RMATRIX_GL_NONARCHIMEDEAN_INTEGERS;
    SUBRING_OF_NONARCHIMEDEAN_INTEGERS; RMATRIX_GL_SUBRING_INV; beal_deg_size;
    IN_RMATRIX_GENERAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Triangular support with strict rank increase off the diagonal.            *)
(* ------------------------------------------------------------------------- *)

let beal_deg_tri = new_definition
 `beal_deg_tri (k:A ring) (s:N->bool) (rho:N->num) (M:N->N->A) <=>
    !i j. i IN s /\ j IN s /\ ~(M i j = ring_0 k)
          ==> i = j \/ rho i < rho j`;;

let BEAL_DEG_TRI_DET = prove
 (`!(k:A ring) (s:N->bool) rho M.
        field k /\ FINITE s /\ M IN rmatrix k s s /\ beal_deg_tri k s rho M
        ==> ring_det k s M = ring_product k s (\i. M i i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_det] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k {p:N->N | p permutes s}
      (\p. if p = I then ring_product k s (\i. (M:N->N->A) i i)
           else ring_0 k)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM; PERMUTES_I; RING_PRODUCT]] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:N->N` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[I_THM; RING_SIGN_I; RING_MUL_LID; RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `?i:N. i IN s /\ (M:N->N->A) i (p i) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RING_PRODUCT_ZERO; RING_MUL_RZERO; RING_SIGN]] THEN
  REWRITE_TAC[MESON[] `(?i:N. P i /\ Q i) <=> ~(!i. P i ==> ~Q i)`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `?i:N. i IN s /\ ~((p:N->N) i = i)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_THM; I_THM; permutes];
    ALL_TAC] THEN
  ASM_SMT_TAC[NSUM_PERMUTE; NSUM_LT; o_THM; beal_deg_tri; PERMUTES_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Column operations by isometries.                                          *)
(* ------------------------------------------------------------------------- *)

(* The matrix of the transposition (i j) is rmatrix_swap k s i j of          *)
(* Library/rmatrix_smith.ml; its typing:                                     *)
let BEAL_DEG_SWAP = prove
 (`!(k:A ring) (s:N->bool) i j.
        field k /\ FINITE s /\ i IN s /\ j IN s
        ==> rmatrix_swap k s i j IN
            group_carrier (rmatrix_general_linear_group k s)`,
  ASM_SMT_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP; RMATRIX_SWAP; RMATRIX_RINV_UNIQUE;
    RMATRIX_SWAP_MUL_SWAP]);;

let BEAL_DEG_MUL_SWAP_COL = prove
 (`!(k:A ring) (s:N->bool) A i j a b.
        field k /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        i IN s /\ j IN s /\ a IN s /\ b IN s
        ==> rmatrix_mul k s s s A (rmatrix_swap k s i j) a b =
            A a (swap(i,j) b)`,
  ASM_SMT_TAC[RMATRIX_MUL_SWAP_COMPONENT; IN_RMATRIX_GENERAL_LINEAR_GROUP]);;

let BEAL_DEG_ISO_SWAP = prove
 (`!(k:A ring) v (s:N->bool) i j.
        field k /\ absolute_value k v /\ FINITE s /\ i IN s /\ j IN s
        ==> beal_deg_iso k v s (rmatrix_swap k s i j)`,
  ASM_SMT_TAC[RMATRIX_RINV_UNIQUE; RMATRIX_SWAP; RMATRIX_SWAP_MUL_SWAP;
    beal_deg_iso; beal_deg_size; RMATRIX_SWAP_COMPONENT; ABSOLUTE_VALUE_0;
    ABSOLUTE_VALUE_1]);;

(* Add multiples of column i to each column *)
let BEAL_DEG_SHEAR = prove
 (`!(k:A ring) v (s:N->bool) i x.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\ i IN s /\
        (!j. j IN s ==> x j IN ring_carrier k /\ v (x j) <= &1) /\
        x i = ring_0 k
        ==> ?Q. Q IN group_carrier (rmatrix_general_linear_group k s) /\
                beal_deg_iso k v s Q /\
                !A a b.
                   A IN group_carrier (rmatrix_general_linear_group k s) /\
                   a IN s /\ b IN s
                   ==> rmatrix_mul k s s s A Q a b =
                       ring_add k (A a b) (ring_mul k (A a i) (x b))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  ABBREV_TAC
   `Q = RESTRICTION (s:N->bool)
          (\a. RESTRICTION s
                 (\b. if a = b then ring_1 k
                      else if a = i then (x:N->A) b else ring_0 k))` THEN
  SUBGOAL_THEN
   `!a b:N. a IN s /\ b IN s
            ==> (Q:N->N->A) a b =
                if a = b then ring_1 k else if a = i then x b else ring_0 k`
  ASSUME_TAC THENL [EXPAND_TAC "Q" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN `(Q:N->N->A) IN rmatrix k s s` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[RMATRIX_RESTRICTION] THEN
    REPEAT STRIP_TAC THEN
    REPEAT(COND_CASES_TAC THEN ASM_SIMP_TAC[RING_1; RING_0]);
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_det k s (Q:N->N->A) = ring_1 k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s:N->bool`;
                   `(\j. if j = (i:N) then 0 else 1):N->num`;
                   `Q:N->N->A`] BEAL_DEG_TRI_DET) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[beal_deg_tri];
      ASM_SMT_TAC[RING_PRODUCT_EQ; RING_PRODUCT_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Q:N->N->A) IN group_carrier (rmatrix_general_linear_group k s)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP; RING_UNIT_1]; ALL_TAC] THEN
  EXISTS_TAC `Q:N->N->A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_ISO_MK; ABSOLUTE_VALUE_1; beal_deg_size];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`B:N->N->A`; `a:N`; `b:N`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(B:N->N->A) IN rmatrix k s s` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (s:N->bool)
      (\l. ring_add k (if l = b then (B:N->N->A) a b else ring_0 k)
                      (if l = i then ring_mul k (B a i) (x b) else ring_0 k))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_ADD_RZERO; RING_MUL_RZERO;
     RING_ADD_LZERO; RING_MUL; RMATRIX_ENTRY];
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_MUL; RMATRIX_ENTRY];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL; RMATRIX_ENTRY]]);;

let BEAL_DEG_ARGMAX = prove
 (`!(f:X->real) u.
        FINITE u /\ ~(u = {}) ==> ?x. x IN u /\ !y. y IN u ==> f y <= f x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (f:X->real) u` SUP_FINITE) THEN
  ASM_SMT_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE]);;

let BEAL_DEG_DIV_LE_1 = prove
 (`!a b. &0 <= a /\ a <= b ==> a * inv b <= &1`,
  ASM_SMT_TAC[REAL_INV_0; real_div; REAL_LE_LDIV_EQ]);;

(* One pivot on a trailing square t, not affecting the earlier columns *)
let BEAL_DEG_PIVOT = prove
 (`!(k:A ring) v (s:N->bool) A t.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        t SUBSET s /\ ~(t = {}) /\
        (!a b. a IN s /\ ~(a IN t) /\ b IN t ==> A a b = ring_0 k)
        ==> ?i. i IN t /\
                ?Q. Q IN group_carrier (rmatrix_general_linear_group k s) /\
                    beal_deg_iso k v s Q /\
                    (!a b. a IN s /\ b IN s /\ ~(b IN t)
                           ==> rmatrix_mul k s s s A Q a b = A a b) /\
                    (!a b. a IN s /\ ~(a IN t) /\ b IN t
                           ==> rmatrix_mul k s s s A Q a b = ring_0 k) /\
                    (!b. b IN t /\ ~(i = b)
                         ==> rmatrix_mul k s s s A Q i b = ring_0 k) /\
                    (!a. a IN s
                         ==> v (rmatrix_mul k s s s A Q a i) <=
                             v (rmatrix_mul k s s s A Q i i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `?i j:N. i IN t /\ j IN t /\
            !a b. a IN t /\ b IN t ==> v ((A:N->N->A) a b) <= v (A i j)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\(a:N,b:N). (v:A->real) ((A:N->N->A) a b)`;
                   `(t:N->bool) CROSS t`] BEAL_DEG_ARGMAX) THEN
    ASM_SIMP_TAC[FINITE_CROSS; CROSS_EQ_EMPTY; EXISTS_PAIR_THM; FORALL_PAIR_THM;
      IN_CROSS; FINITE_SUBSET] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(i:N) IN s /\ (j:N) IN s` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!l:N. l IN t ==> l IN s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `W = rmatrix_swap (k:A ring) (s:N->bool) i j` THEN
  SUBGOAL_THEN
   `(W:N->N->A) IN group_carrier (rmatrix_general_linear_group k s) /\
    beal_deg_iso k v s W`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN ASM_SIMP_TAC[BEAL_DEG_SWAP; BEAL_DEG_ISO_SWAP];
    ALL_TAC] THEN
  ABBREV_TAC `B = rmatrix_mul k s s s (A:N->N->A) W` THEN
  SUBGOAL_THEN
   `(B:N->N->A) IN group_carrier (rmatrix_general_linear_group k s)`
  ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN
    ASM_MESON_TAC[GROUP_MUL; RMATRIX_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a l:N. a IN s /\ l IN s
            ==> (B:N->N->A) a l = (A:N->N->A) a (swap(i,j) l)`
  ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN ASM_SMT_TAC[BEAL_DEG_MUL_SWAP_COL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!l:N. l IN t ==> swap(i,j) l IN t` ASSUME_TAC THENL
   [ASM_SMT_TAC[swap];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a l:N. a IN s /\ ~(a IN t) /\ l IN t ==> (B:N->N->A) a l = ring_0 k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(B:N->N->A) i i = (A:N->N->A) i j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[swap]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a l:N. a IN s /\ l IN s ==> (B:N->N->A) a l IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RMATRIX_ENTRY; IN_RMATRIX_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a l:N. a IN s /\ l IN t ==> v ((B:N->N->A) a l) <= v (B i i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_0; ABSOLUTE_VALUE_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:N. a IN s /\ b IN s /\ ~(b IN t) ==> (B:N->N->A) a b = A a b`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[swap];
    ALL_TAC] THEN
  UNDISCH_THEN `(B:N->N->A) i i = (A:N->N->A) i j` (K ALL_TAC) THEN
  UNDISCH_THEN
   `!a l:N. a IN s /\ l IN s
            ==> (B:N->N->A) a l = (A:N->N->A) a (swap(i,j) l)`
   (K ALL_TAC) THEN
  SUBGOAL_THEN
   `?x:N->A. !l. x l = if l IN t /\ ~(i = l)
                       then ring_neg k (ring_div k ((B:N->N->A) i l) (B i i))
                       else ring_0 k`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\l:N. if l IN t /\ ~(i = l)
            then ring_neg k (ring_div k ((B:N->N->A) i l) (B i i))
            else ring_0 k` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:N->A) i = ring_0 k /\ (!l. ~(l IN t) ==> x l = ring_0 k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l:N. l IN s ==> (x:N->A) l IN ring_carrier k /\ v (x l) <= &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:N` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_0; ABSOLUTE_VALUE_0; REAL_POS; RING_NEG; RING_DIV;
      ABSOLUTE_VALUE_NEG; ring_div; ABSOLUTE_VALUE_MUL; RING_INV;
      ABSOLUTE_VALUE_INV] THEN
    ASM_SMT_TAC[BEAL_DEG_DIV_LE_1; ABSOLUTE_VALUE_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l:N. l IN t /\ ~(i = l)
          ==> ring_mul k ((B:N->N->A) i i) (x l) = ring_neg k (B i l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:N` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(B:N->N->A) i i = ring_0 k` THENL
     [SUBGOAL_THEN `(B:N->N->A) i l = ring_0 k` SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM ABSOLUTE_VALUE_EQ_0] THEN
        ASM_SMT_TAC[ABSOLUTE_VALUE_POS; ABSOLUTE_VALUE_0];
        ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_NEG_0; RING_0; RING_INV]];
      ASM_SMT_TAC[ring_div; RING_MUL_RNEG; RING_MUL; RING_INV; FIELD_MUL_RINV;
        RING_MUL_AC; RING_MUL_LID]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_cond o rand o snd o strip_forall o
    concl)) THEN
  MP_TAC(SPEC_ALL BEAL_DEG_SHEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y:N->N->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!a l:N. a IN s /\ l IN s
            ==> rmatrix_mul k s s s (A:N->N->A) (rmatrix_mul k s s s W Y) a l =
                ring_add k ((B:N->N->A) a l) (ring_mul k (B a i) (x l))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `rmatrix_mul k s s s (A:N->N->A) (rmatrix_mul k s s s W Y) =
      rmatrix_mul k s s s (rmatrix_mul k s s s A W) Y`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RMATRIX_MUL_ASSOC; IN_RMATRIX_GENERAL_LINEAR_GROUP];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `i:N` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `rmatrix_mul k s s s (W:N->N->A) Y` THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GROUP_MUL; RMATRIX_GENERAL_LINEAR_GROUP];
    MATCH_MP_TAC BEAL_DEG_ISO_MUL THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[RING_MUL_RZERO; RING_ADD_RZERO];
    ASM_SMT_TAC[RING_MUL_LZERO; RING_ADD_LZERO];
    ASM_SMT_TAC[RING_ADD_RNEG];
    ASM_SMT_TAC[RING_MUL_RZERO; RING_ADD_RZERO]]);;

let BEAL_DEG_ECHELON = prove
 (`!(k:A ring) v (s:N->bool) A t.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        t SUBSET s /\
        (!a b. a IN s /\ ~(a IN t) /\ b IN t ==> A a b = ring_0 k)
        ==> ?Q rho.
                Q IN group_carrier (rmatrix_general_linear_group k s) /\
                beal_deg_iso k v s Q /\
                (!a. a IN s ==> rho a <= CARD t) /\
                (!a b. a IN s /\ b IN s /\ ~(b IN t)
                       ==> rmatrix_mul k s s s A Q a b = A a b) /\
                (!a b. a IN s /\ b IN t
                       ==> v (rmatrix_mul k s s s A Q a b) <=
                           v (rmatrix_mul k s s s A Q b b)) /\
                (!a b. a IN s /\ b IN t /\
                       ~(rmatrix_mul k s s s A Q a b = ring_0 k)
                       ==> a IN t /\ (a = b \/ rho a < rho b))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC `field (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `nonarchimedean_absolute_value (k:A ring) v` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `FINITE (s:N->bool)` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  GEN_REWRITE_TAC I
   [MESON[] `(!(A:N->N->A) t. P A t) <=>
             (!n t A. CARD (t:N->bool) = n ==> P A t)`] THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `FINITE (t:N->bool)` ASSUME_TAC THENL
    [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC]) THEN
  (SUBGOAL_THEN `(A:N->N->A) IN rmatrix k s s` ASSUME_TAC THENL
    [ASM_SMT_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC]) THENL
   [SUBGOAL_THEN `t:N->bool = {}` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[CARD_EQ_0]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`rmatrix_1 (k:A ring) (s:N->bool)`; `\a:N. 0`] THEN
    ASM_SIMP_TAC[BEAL_DEG_ISO_ONE; NOT_IN_EMPTY; RMATRIX_MUL_RID; LE_REFL;
                 IN_RMATRIX_GENERAL_LINEAR_GROUP; RMATRIX_1;
                 RING_DET_RMATRIX_1; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t:N->bool = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_DEG_PIVOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:N` (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `Y:N->N->A` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `B = rmatrix_mul k s s s (A:N->N->A) Y` THEN
  SUBGOAL_THEN
   `(B:N->N->A) IN group_carrier (rmatrix_general_linear_group k s)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; RMATRIX_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(t:N->bool) DELETE i`; `B:N->N->A`] o
    REWRITE_RULE[IMP_IMP]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[CARD_DELETE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Z:N->N->A` (X_CHOOSE_THEN `rho:N->num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `CARD ((t:N->bool) DELETE i) = n` SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[CARD_DELETE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `rmatrix_mul k s s s (A:N->N->A) (rmatrix_mul k s s s Y Z) =
    rmatrix_mul k s s s B Z`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RMATRIX_MUL_ASSOC; IN_RMATRIX_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`rmatrix_mul k s s s (Y:N->N->A) Z`;
    `\a:N. if a = i then SUC n else (rho:N->num) a`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GROUP_MUL; RMATRIX_GENERAL_LINEAR_GROUP];
    MATCH_MP_TAC BEAL_DEG_ISO_MUL THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Singular values and triangular diagonals.                                 *)
(* ------------------------------------------------------------------------- *)

(* Singular values: isometries on both sides of a diagonal *)
let beal_deg_sing = new_definition
 `beal_deg_sing (k:A ring) (v:A->real) (s:N->bool) (A:N->N->A) (d:N->A) <=>
    ?P Q. P IN group_carrier (rmatrix_general_linear_group k s) /\
          Q IN group_carrier (rmatrix_general_linear_group k s) /\
          beal_deg_iso k v s P /\ beal_deg_iso k v s Q /\
          A = rmatrix_mul k s s s
                (rmatrix_mul k s s s P (beal_deg_dia k s d)) Q`;;

(* A triangular diagonal after an isometry on the right only *)
let beal_deg_tdiag = new_definition
 `beal_deg_tdiag (k:A ring) (v:A->real) (s:N->bool) (A:N->N->A) (e:N->A) <=>
    ?Q rho. Q IN group_carrier (rmatrix_general_linear_group k s) /\
            beal_deg_iso k v s Q /\
            beal_deg_tri k s rho (rmatrix_mul k s s s A Q) /\
            !i. i IN s ==> rmatrix_mul k s s s A Q i i = e i`;;

let BEAL_DEG_EXISTS_SING_TRI = prove
 (`!(k:A ring) v (s:N->bool) A.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s)
        ==> ?d. (!i. i IN s ==> ring_unit k (d i)) /\
                beal_deg_sing k v s A d /\ beal_deg_tdiag k v s A d`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `s:N->bool`; `A:N->N->A`;
                 `s:N->bool`] BEAL_DEG_ECHELON) THEN
  ASM_REWRITE_TAC[SUBSET_REFL; TAUT `~(p /\ ~p /\ q)`; TAUT `~(p /\ q /\ ~q)`] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:N->N->A` (X_CHOOSE_THEN `rho:N->num`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `B:N->N->A = rmatrix_mul k s s s A Q` THEN
  SUBGOAL_THEN
   `(B:N->N->A) IN group_carrier (rmatrix_general_linear_group k s)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; RMATRIX_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(A:N->N->A) IN rmatrix k s s /\ (Q:N->N->A) IN rmatrix k s s /\
    (B:N->N->A) IN rmatrix k s s /\ ring_unit k (ring_det k s B) /\
    ring_unit k (ring_det k s Q)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `beal_deg_tri k (s:N->bool) rho (B:N->N->A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_deg_tri]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:N->bool`; `rho:N->num`; `B:N->N->A`]
    BEAL_DEG_TRI_DET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i:N. i IN s ==> ring_unit k ((B:N->N->A) i i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_PRODUCT; RMATRIX_ENTRY];
    ALL_TAC] THEN
  EXISTS_TAC `\i:N. (B:N->N->A) i i` THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[beal_deg_tdiag]] THEN
  ABBREV_TAC `d:N->A = \i. (B:N->N->A) i i` THEN
  SUBGOAL_THEN `!i:N. (d:N->A) i = (B:N->N->A) i i` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:N. i IN s ==> ring_unit k ((d:N->A) i) /\ d i IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_deg_dia k (s:N->bool) (d:N->A) IN
      group_carrier (rmatrix_general_linear_group k s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_DEG_DIA THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `P:N->N->A =
    rmatrix_mul k s s s B (rmatrix_inv k s (beal_deg_dia k s (d:N->A)))` THEN
  SUBGOAL_THEN
   `(P:N->N->A) IN group_carrier (rmatrix_general_linear_group k s) /\
    rmatrix_inv k s (Q:N->N->A) IN
      group_carrier (rmatrix_general_linear_group k s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; GROUP_INV; RMATRIX_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  UNDISCH_THEN `!i:N. (d:N->A) i = (B:N->N->A) i i` (K ALL_TAC) THEN
  SUBGOAL_THEN
   `rmatrix_mul k s s s (P:N->N->A) (beal_deg_dia k s (d:N->A)) = B`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RMATRIX_MUL_ASSOC; RMATRIX_MUL_LINV; RMATRIX_MUL_RID;
      IN_RMATRIX_GENERAL_LINEAR_GROUP; GROUP_INV; RMATRIX_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_deg_iso k v s (P:N->N->A)` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_DEG_ISO_MK THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[beal_deg_size] THEN
      MAP_EVERY X_GEN_TAC [`a:N`; `b:N`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(P:N->N->A) a b =
        ring_mul k ((B:N->N->A) a b) (ring_inv k ((d:N->A) b))`
      SUBST1_TAC THENL
       [EXPAND_TAC "P" THEN
        ASM_SMT_TAC[BEAL_DEG_MUL_DIA; RING_INV; BEAL_DEG_DIA_MAP_INV];
        ALL_TAC] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_INV; ABSOLUTE_VALUE_INV;
        RMATRIX_ENTRY] THEN
      ASM_SMT_TAC[real_div; ABSOLUTE_VALUE_POS_LT; REAL_LE_LDIV_EQ; FIELD_UNIT];
      ASM_SMT_TAC[BEAL_DEG_EXP_LCD; REAL_EXP_0; BEAL_DEG_LCD_MUL; BEAL_DEG_LCD_DIA;
        beal_deg_lcd; BEAL_DEG_SP_PROD]];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_deg_sing; BEAL_DEG_ISO_INV; RMATRIX_MUL_ASSOC; RMATRIX_INV;
    RMATRIX_MUL_RINV; RMATRIX_MUL_RID]);;

let BEAL_DEG_EXISTS_SING = prove
 (`!(k:A ring) v (s:N->bool) A.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s)
        ==> ?d. (!i. i IN s ==> ring_unit k (d i)) /\
                beal_deg_sing k v s A d`,
  ASM_SMT_TAC[BEAL_DEG_EXISTS_SING_TRI]);;

let BEAL_DEG_SING_SUM = prove
 (`!(k:A ring) v (s:N->bool) A d.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        (!i. i IN s ==> ring_unit k (d i)) /\
        beal_deg_sing k v s A d
        ==> sum s (\i. beal_deg_sp v (d i)) = beal_deg_lcd k v s A`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_deg_sing] THEN
  ASM_SMT_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; GROUP_MUL;
    RMATRIX_GENERAL_LINEAR_GROUP; BEAL_DEG_DIA; BEAL_DEG_LCD_MUL;
    BEAL_DEG_ISO_LCD_ZERO; BEAL_DEG_LCD_DIA]);;

let BEAL_DEG_SING_SIZE = prove
 (`!(k:A ring) v (s:N->bool) A d b.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        (!i. i IN s ==> ring_unit k (d i)) /\
        beal_deg_sing k v s A d /\
        (!i. i IN s ==> beal_deg_sp v (d i) <= b)
        ==> beal_deg_size v s A (exp b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_deg_sing; beal_deg_iso] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `rmatrix_mul k s s s (P:N->N->A) (beal_deg_dia k (s:N->bool) d) IN
      group_carrier (rmatrix_general_linear_group k s)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; RMATRIX_GENERAL_LINEAR_GROUP; BEAL_DEG_DIA];
      ALL_TAC] THEN
  SUBGOAL_THEN `exp b = (&1 * exp b) * &1` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_DEG_SIZE_MUL; BEAL_DEG_SIZE_DIA; BEAL_DEG_DIA]);;

let BEAL_DEG_SING_LEFT = prove
 (`!(k:A ring) v (s:N->bool) A B d.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        B IN group_carrier (rmatrix_general_linear_group k s) /\
        (!i. i IN s ==> ring_unit k (d i)) /\
        beal_deg_sing k v s A d /\ beal_deg_iso k v s B
        ==> beal_deg_sing k v s (rmatrix_mul k s s s B A) d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_deg_sing] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`rmatrix_mul k s s s (B:N->N->A) (P:N->N->A)`; `Q:N->N->A`] THEN
  ASM_SIMP_TAC[BEAL_DEG_ISO_MUL] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; RMATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  ASM_SMT_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP; BEAL_DEG_DIA; RMATRIX_MUL_ASSOC;
    RMATRIX_MUL]);;

let BEAL_DEG_SING_RIGHT = prove
 (`!(k:A ring) v (s:N->bool) A B d.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        B IN group_carrier (rmatrix_general_linear_group k s) /\
        (!i. i IN s ==> ring_unit k (d i)) /\
        beal_deg_sing k v s A d /\ beal_deg_iso k v s B
        ==> beal_deg_sing k v s (rmatrix_mul k s s s A B) d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_deg_sing] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`P:N->N->A`; `rmatrix_mul k s s s (Q:N->N->A) (B:N->N->A)`] THEN
  ASM_SIMP_TAC[BEAL_DEG_ISO_MUL] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; RMATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  ASM_SMT_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP; RMATRIX_MUL_ASSOC;
    RMATRIX_MUL]);;

let BEAL_DEG_TDIAG_LEFT = prove
 (`!(k:A ring) v (s:N->bool) A d e.
        field k /\ absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        (!i. i IN s ==> ring_unit k (d i)) /\
        (!i. i IN s ==> ring_unit k (e i)) /\
        beal_deg_tdiag k v s A d
        ==> beal_deg_tdiag k v s
              (rmatrix_mul k s s s (beal_deg_dia k s e) A)
              (\i. ring_mul k (e i) (d i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_deg_tdiag] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`Q:N->N->A`; `rho:N->num`] THEN
  ASM_SMT_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP; BEAL_DEG_DIA; ring_unit;
    RMATRIX_MUL_ASSOC; beal_deg_tri; BEAL_DEG_DIA_MUL; RMATRIX_MUL;
    RING_MUL_RZERO]);;

let BEAL_DEG_TDIAG_SUM = prove
 (`!(k:A ring) v (s:N->bool) A d.
        field k /\ nonarchimedean_absolute_value k v /\ FINITE s /\
        A IN group_carrier (rmatrix_general_linear_group k s) /\
        (!i. i IN s ==> ring_unit k (d i)) /\
        beal_deg_tdiag k v s A d
        ==> sum s (\i. beal_deg_sp v (d i)) = beal_deg_lcd k v s A`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_deg_tdiag] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `beal_deg_lcd k v (s:N->bool) (A:N->N->A) =
    beal_deg_lcd k v s (rmatrix_mul k s s s A (Q:N->N->A))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[BEAL_DEG_LCD_MUL; BEAL_DEG_ISO_LCD_ZERO] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_deg_lcd; BEAL_DEG_TRI_DET; RMATRIX_MUL; BEAL_DEG_SP_PROD]);;

type_invention_error := false;;
