(* ========================================================================= *)
(* Polynomial certificates for probe matrices (Finite obstruction, (iii)),   *)
(* abc_has_cert: a matrix G of Witt polynomials of bounded degree such       *)
(* that, through the jet radius, G times the first probe agrees with G       *)
(* times every other probe at every label, and G times the first probe is    *)
(* the identity at the target.                                               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Witt vectors, Witt polynomials, the slot weight, the degree bound and   *)
(*   the jet congruence as in ABC/abc_witt_defs.ml: a Witt vector is a       *)
(*   function num->A, a Witt polynomial is a polynomial in the variables     *)
(*   V#num, the degree bound is abc_witt_deg k (abc_witt_wt p) d f and the   *)
(*   jet congruence is abc_witt_jet p s k z d f g.                           *)
(* - The variables, the labels, the alternatives, the rows and the columns   *)
(*   have the type variables V, I, L, R, C with carrier sets vs, labs,       *)
(*   alts, rowset, colset; the quantifiers over labels, alternatives and     *)
(*   columns range over the carriers, and the matrix product over the rows   *)
(*   is the ring_sum over rowset (FINITE rowset where it matters). The       *)
(*   coefficients lie in a ring k:A ring.                                    *)
(* - The entries of G are polynomials G c r in the slot variables of vs,     *)
(*   i.e. in the polynomial ring over k in the variables v with              *)
(*   FST v IN vs and SND v < s (without this condition, junk values of z     *)
(*   off vs could give spurious certificates).                               *)
(* - Matrices and their products are those of Library/rmatrix.ml: G times    *)
(*   the probe at i, l is rmatrix_mul (abc_witt_wp k s) colset rowset        *)
(*   colset G (rmatrix_map (poly_const k) rowset colset (probe i l)), taken  *)
(*   at the entries c, c', and the identity matrix is                        *)
(*   rmatrix_1 (abc_witt_wp k s) colset (G itself need not be EXTENSIONAL:   *)
(*   only its entries on colset and rowset matter).                          *)
(* - The definition does not need that p is prime; users assume prime p      *)
(*   (and ~(p = 2)) where the Witt ring laws matter.                         *)
(* Priority: real (degrees and radii).                                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/rmatrix.ml";;
needs "ABC/abc_witt_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_has_cert = new_definition
 `abc_has_cert (k:A ring) (p:num) (s:num) (vs:V->bool) (labs:I->bool)
               (alts:L->bool) (rowset:R->bool) (colset:C->bool)
               (z:I->V->num->A) (probe:I->L->R->C->A) (first:L) (target:I)
               (degree:real) (radius:real) <=>
    ?G:C->R->(V#num->num)->A.
      (!c r. c IN colset /\ r IN rowset
             ==> G c r IN
                 ring_carrier(poly_ring k {v:V#num | FST v IN vs /\ SND v < s})) /\
      (!c r. c IN colset /\ r IN rowset
             ==> abc_witt_deg k (abc_witt_wt p) degree (G c r)) /\
      (!i l c c'. i IN labs /\ l IN alts /\ c IN colset /\ c' IN colset
                  ==> abc_witt_jet p s k (z i) radius
                        (rmatrix_mul (abc_witt_wp k s) colset rowset colset G
                           (rmatrix_map (poly_const k) rowset colset
                              (probe i first)) c c')
                        (rmatrix_mul (abc_witt_wp k s) colset rowset colset G
                           (rmatrix_map (poly_const k) rowset colset
                              (probe i l)) c c')) /\
      (!c c'. c IN colset /\ c' IN colset
              ==> abc_witt_jet p s k (z target) radius
                    (rmatrix_mul (abc_witt_wp k s) colset rowset colset G
                       (rmatrix_map (poly_const k) rowset colset
                          (probe target first)) c c')
                    (rmatrix_1 (abc_witt_wp k s) colset c c'))`;;
