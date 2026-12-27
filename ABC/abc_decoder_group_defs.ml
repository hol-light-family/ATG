(* ========================================================================= *)
(* Coordinates on the unitriangular group (paper, section 6): the group      *)
(* abc_decoder_g s r of upper unitriangular (s+1) x (s+1) matrices, its      *)
(* positive roots (positions strictly above the diagonal), the entry of a    *)
(* matrix at a root, matrices given by their upper entries, elementary       *)
(* transvections, the elementary moves abc_decoder_simple r s i x (first     *)
(* superdiagonal) and the central translations abc_decoder_central r s x     *)
(* (top right corner).                                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The group is abc_decoder_g s r =                                        *)
(*   oai_linear_algebra_unitriangular_group r (s + 1) of                     *)
(*   ABC/oai_linear_algebra_unitriangular_basic.ml: its elements are         *)
(*   matrices num->num->A over the indices below s + 1 (0-based), the        *)
(*   carrier is oai_linear_algebra_unitriangular r (s + 1), the unit,        *)
(*   products and inverses are group_id, group_mul, group_inv.               *)
(* - The roots are the set abc_decoder_root s of pairs (i,j):num#num with    *)
(*   i < j <= s; the two indices of a root rt are FST rt and SND rt; the     *)
(*   set is finite (FINITE_ABC_DECODER_ROOT).                                *)
(* - The entry of g at a root is                                             *)
(*   abc_decoder_entry g rt = g (FST rt) (SND rt).                           *)
(* - The matrix with given upper entries is abc_decoder_g_of_entry r s f, f  *)
(*   any function on num#num of which the values at roots are used (through  *)
(*   oai_linear_algebra_unitriangular_of_upper).                             *)
(* - The transvection 1 + x E_ij as a group element is                       *)
(*   abc_decoder_root_elem r s rt x, defined as that matrix over the indices *)
(*   below s + 1 (entry 1 on the diagonal, x at (FST rt,SND rt), else 0).    *)
(* - abc_decoder_simple r s i x is used with i < s;                          *)
(*   abc_decoder_central r s x is a group element when ~(s = 0). The size s  *)
(*   is an explicit argument.                                                *)
(* - Typing lemmas: ABC_DECODER_ROOT_SIMPLE_IN, ABC_DECODER_ROOT_TOP_IN,     *)
(*   ABC_DECODER_G_OF_ENTRY_IN, ABC_DECODER_ROOT_ELEM_IN,                    *)
(*   ABC_DECODER_SIMPLE_IN, ABC_DECODER_CENTRAL_IN and IN_ABC_DECODER_ROOT,  *)
(*   FINITE_ABC_DECODER_ROOT.                                                *)
(* Priority: num (indices).                                                  *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/oai_linear_algebra_unitriangular_basic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The group.                                                                *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_g = new_definition
 `abc_decoder_g (s:num) (r:A ring) =
        oai_linear_algebra_unitriangular_group r (s + 1)`;;

(* ------------------------------------------------------------------------- *)
(* Positive roots.                                                           *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_root = new_definition
 `abc_decoder_root (s:num) = {rt:num#num | FST rt < SND rt /\ SND rt <= s}`;;

let IN_ABC_DECODER_ROOT = prove
 (`!s i j. (i,j) IN abc_decoder_root s <=> i < j /\ j <= s`,
  REWRITE_TAC[abc_decoder_root; IN_ELIM_THM]);;

let FINITE_ABC_DECODER_ROOT = prove
 (`!s. FINITE (abc_decoder_root s)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{i:num | i <= s} CROSS {j:num | j <= s}` THEN
  SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LE] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ABC_DECODER_ROOT;
              IN_ELIM_THM] THEN
  ARITH_TAC);;

let abc_decoder_root_simple = new_definition
 `abc_decoder_root_simple (i:num) = (i,i + 1)`;;

let abc_decoder_root_top = new_definition
 `abc_decoder_root_top (s:num) = (0,s)`;;

let abc_decoder_root_step = new_definition
 `abc_decoder_root_step (rt:num#num) = SND rt - FST rt`;;

let ABC_DECODER_ROOT_SIMPLE_IN = prove
 (`!s i. i < s ==> abc_decoder_root_simple i IN abc_decoder_root s`,
  REWRITE_TAC[abc_decoder_root_simple; IN_ABC_DECODER_ROOT] THEN ARITH_TAC);;

let ABC_DECODER_ROOT_TOP_IN = prove
 (`!s. ~(s = 0) ==> abc_decoder_root_top s IN abc_decoder_root s`,
  REWRITE_TAC[abc_decoder_root_top; IN_ABC_DECODER_ROOT] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Entries and matrices given by their entries.                              *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_entry = new_definition
 `abc_decoder_entry (g:num->num->A) (rt:num#num) = g (FST rt) (SND rt)`;;

let abc_decoder_g_of_entry = new_definition
 `abc_decoder_g_of_entry (r:A ring) (s:num) (f:num#num->A) =
        oai_linear_algebra_unitriangular_of_upper r (s + 1) (\i j. f(i,j))`;;

let ABC_DECODER_G_OF_ENTRY_IN = prove
 (`!(r:A ring) s f.
        (!rt. rt IN abc_decoder_root s ==> f rt IN ring_carrier r)
        ==> abc_decoder_g_of_entry r s f IN group_carrier(abc_decoder_g s r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_decoder_g; abc_decoder_g_of_entry;
              OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP] THEN
  MATCH_MP_TAC OAI_LINEAR_ALGEBRA_UNITRIANGULAR_OF_UPPER THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[IN_ABC_DECODER_ROOT] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Transvections, elementary moves and central translations.                 *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_root_elem = new_definition
 `abc_decoder_root_elem (r:A ring) (s:num) (rt:num#num) (x:A) =
        RESTRICTION {i | i < s + 1} (\i. RESTRICTION {j | j < s + 1}
          (\j. if i = j then ring_1 r
               else if i = FST rt /\ j = SND rt then x else ring_0 r))`;;

let ABC_DECODER_ROOT_ELEM_IN = prove
 (`!(r:A ring) s rt x.
        rt IN abc_decoder_root s /\ x IN ring_carrier r
        ==> abc_decoder_root_elem r s rt x IN group_carrier(abc_decoder_g s r)`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:num`; `i0:num`; `j0:num`; `x:A`] THEN
  STRIP_TAC THEN
  SIMP_TAC[abc_decoder_g; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP;
    oai_linear_algebra_unitriangular; IN_ELIM_THM; abc_decoder_root_elem;
    RMATRIX_RESTRICTION; RESTRICTION] THEN ASM_SMT_TAC[RING_0; RING_1]);;

let abc_decoder_simple = new_definition
 `abc_decoder_simple (r:A ring) (s:num) (i:num) (x:A) =
        abc_decoder_root_elem r s (abc_decoder_root_simple i) x`;;

let abc_decoder_central = new_definition
 `abc_decoder_central (r:A ring) (s:num) (x:A) =
        abc_decoder_root_elem r s (abc_decoder_root_top s) x`;;

let ABC_DECODER_SIMPLE_IN = prove
 (`!(r:A ring) s i x.
        i < s /\ x IN ring_carrier r
        ==> abc_decoder_simple r s i x IN group_carrier(abc_decoder_g s r)`,
  ASM_SMT_TAC[abc_decoder_simple; ABC_DECODER_ROOT_ELEM_IN;
    ABC_DECODER_ROOT_SIMPLE_IN]);;

let ABC_DECODER_CENTRAL_IN = prove
 (`!(r:A ring) s x.
        ~(s = 0) /\ x IN ring_carrier r
        ==> abc_decoder_central r s x IN group_carrier(abc_decoder_g s r)`,
  ASM_SMT_TAC[abc_decoder_central; ABC_DECODER_ROOT_ELEM_IN;
    ABC_DECODER_ROOT_TOP_IN]);;
