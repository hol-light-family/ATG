(* ========================================================================= *)
(* Module retractions through a degree D respecting variable caps (the       *)
(* module retraction formulation of paper section 5.2): a linear map L       *)
(* from the channel polynomials K[I] to the source polynomials K[J] with     *)
(* L 1 = 1, preserving weighted homogeneity, intertwining multiplication     *)
(* by E j with multiplication by X j through degree D, and killing           *)
(* X i ^ cap i. Special cases: linear forms (abc_polar_line_retraction) and  *)
(* the Witt distribution presentation (abc_polar_tri_retraction), and the    *)
(* statement of the triangular retraction theorem                            *)
(* (abc_polar_tri_retraction_statement).                                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Polynomials, linear maps and weighted homogeneity as in                 *)
(*   ABC/abc_homogeneous.ml and ABC/abc_polar_dual_pairing.ml: variable      *)
(*   sets vI:A->bool and vJ:B->bool, L a HOL function with                   *)
(*   abc_polar_poly_linear k vI vJ L, weighted homogeneity is                *)
(*   abc_is_weighted_homogeneous (natural weights).                          *)
(* - A retraction is a map L with the predicate                              *)
(*   abc_polar_retraction k vI vJ wI wJ E D cap L; that one exists is        *)
(*   ?L. abc_polar_retraction ... L. The typing of E (E j a polynomial on    *)
(*   vI) is a hypothesis of the users, not part of the predicate.            *)
(*   X i ^ cap i is ring_pow (poly_ring k vI).                               *)
(* - The linear form of the column j of A is abc_polar_lin_form k vI A j,    *)
(*   a ring_sum over the finite set vI.                                      *)
(* - The generator weights and caps on the pairs x = (i,h) with h < s are    *)
(*   abc_polar_gen_weight p x = p EXP SND x and                              *)
(*   abc_polar_gen_cap s p q x = q * p EXP ((s - 1) - SND x) (s is an        *)
(*   explicit argument). The index set is II CROSS {h | h < s} for a         *)
(*   finite index set II.                                                    *)
(* - abc_polar_tri_retraction II JJ p s E D q L is a retraction over         *)
(*   integer_mod_ring p, on the variables II CROSS {h | h < s} and           *)
(*   JJ CROSS {h | h < s}.                                                   *)
(* - The statement of the triangular retraction theorem is the predicate     *)
(*   abc_polar_tri_retraction_statement u v of universe sets u:A->bool,      *)
(*   v:B->bool, in the place of a quantification over the index types: it    *)
(*   quantifies over finite II SUBSET u, JJ SUBSET v. The typing of A, b     *)
(*   (values in ring_carrier(integer_mod_ring p)) and E is explicit. The     *)
(*   coefficient of E (j,h) at the variable (i,h) is                         *)
(*   E (j,h) (monomial_var (i,h)). ABC_POLAR_TRI_RETRACTION_THEOREM          *)
(*   (ABC/abc_polar_retraction_triangular.ml) proves it for all u, v.        *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/ringtheory.ml";;
needs "ABC/abc_homogeneous.ml";;
needs "ABC/abc_polar_dual_pairing.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Module retractions.                                                       *)
(* ------------------------------------------------------------------------- *)

let abc_polar_retraction = new_definition
 `abc_polar_retraction (k:K ring) (vI:A->bool) (vJ:B->bool)
     (wI:A->num) (wJ:B->num) (E:B->(A->num)->K) (D:num) (cap:A->num)
     (L:((A->num)->K)->((B->num)->K)) <=>
        abc_polar_poly_linear k vI vJ L /\
        L (poly_1 k) = poly_1 k /\
        (!g d. g IN ring_carrier(poly_ring k vI) /\
               abc_is_weighted_homogeneous k wI g d
               ==> abc_is_weighted_homogeneous k wJ (L g) d) /\
        (!j g d. j IN vJ /\ g IN ring_carrier(poly_ring k vI) /\
                 abc_is_weighted_homogeneous k wI g d /\ wJ j + d <= D
                 ==> L (poly_mul k (E j) g) =
                     poly_mul k (poly_var k j) (L g)) /\
        (!i g. i IN vI /\ g IN ring_carrier(poly_ring k vI)
               ==> L (poly_mul k (ring_pow (poly_ring k vI) (poly_var k i)
                                           (cap i)) g) =
                   poly_0 k)`;;

(* ------------------------------------------------------------------------- *)
(* Linear forms and the linear-form retractions.                             *)
(* ------------------------------------------------------------------------- *)

let abc_polar_lin_form = new_definition
 `abc_polar_lin_form (k:K ring) (vI:A->bool) (A:A->B->K) (j:B) =
        ring_sum (poly_ring k vI) vI
                 (\i. poly_mul k (poly_const k (A i j)) (poly_var k i))`;;

let abc_polar_line_retraction = new_definition
 `abc_polar_line_retraction (k:K ring) (vI:A->bool) (vJ:B->bool)
     (A:A->B->K) (d:num) (q:num) (L:((A->num)->K)->((B->num)->K)) <=>
        abc_polar_retraction k vI vJ (\i. 1) (\j. 1)
          (abc_polar_lin_form k vI A) d (\i. q) L`;;

(* ------------------------------------------------------------------------- *)
(* Generator weights and caps for the Witt distribution presentation.        *)
(* ------------------------------------------------------------------------- *)

let abc_polar_gen_weight = new_definition
 `abc_polar_gen_weight (p:num) (x:A#num) = p EXP (SND x)`;;

let abc_polar_gen_cap = new_definition
 `abc_polar_gen_cap (s:num) (p:num) (q:num) (x:A#num) =
        q * p EXP ((s - 1) - SND x)`;;

let abc_polar_tri_retraction = new_definition
 `abc_polar_tri_retraction (II:A->bool) (JJ:B->bool) (p:num) (s:num)
     (E:B#num->((A#num)->num)->int) (D:num) (q:num)
     (L:(((A#num)->num)->int)->(((B#num)->num)->int)) <=>
        abc_polar_retraction (integer_mod_ring p)
          (II CROSS {h | h < s}) (JJ CROSS {h | h < s})
          (abc_polar_gen_weight p) (abc_polar_gen_weight p) E D
          (abc_polar_gen_cap s p q) L`;;

(* ------------------------------------------------------------------------- *)
(* The triangular retraction statement.                                      *)
(* ------------------------------------------------------------------------- *)

let abc_polar_tri_retraction_statement = new_definition
 `abc_polar_tri_retraction_statement (u:A->bool) (v:B->bool) <=>
        !II JJ p s d q D (A:A->B->int) (b:B->A->int)
         (E:B#num->((A#num)->num)->int) L.
          FINITE II /\ II SUBSET u /\ FINITE JJ /\ JJ SUBSET v /\ prime p /\
          (!i j. i IN II /\ j IN JJ
                 ==> A i j IN ring_carrier(integer_mod_ring p) /\
                     b j i IN ring_carrier(integer_mod_ring p)) /\
          (!j l. j IN JJ /\ l IN JJ
                 ==> ring_sum (integer_mod_ring p) II
                       (\i. ring_mul (integer_mod_ring p) (b j i) (A i l)) =
                     (if j = l then ring_1 (integer_mod_ring p)
                      else ring_0 (integer_mod_ring p))) /\
          (!x. x IN JJ CROSS {h | h < s}
               ==> E x IN ring_carrier(poly_ring (integer_mod_ring p)
                                                 (II CROSS {h | h < s})) /\
                   abc_is_weighted_homogeneous (integer_mod_ring p)
                     (abc_polar_gen_weight p) (E x)
                     (abc_polar_gen_weight p x)) /\
          (!i j h. i IN II /\ j IN JJ /\ h < s
                   ==> E (j,h) (monomial_var (i,h)) = A i j) /\
          abc_polar_line_retraction (integer_mod_ring p) II JJ A d q L /\
          D DIV (p EXP (s - 1)) <= d
          ==> ?L'. abc_polar_tri_retraction II JJ p s E D q L'`;;
