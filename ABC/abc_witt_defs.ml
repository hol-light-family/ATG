(* ========================================================================= *)
(* Witt variables and Witt jets. Scalar polynomials on Witt variables of     *)
(* length s are polynomials in the slot variables (i,j), j < s; they are     *)
(* evaluated at a tuple of Witt vectors, and the variables of i form a Witt  *)
(* vector. The slot weights; the degree predicates for Witt vectors of       *)
(* polynomials; the translation by a tuple of Witt vectors, the jet          *)
(* congruence, the formal translation, the invariant derivative and the      *)
(* slot expansion of a polynomial with Witt vector coefficients.             *)
(*                                                                           *)
(*   abc_witt_wp r s              the ring of the scalar polynomials: the    *)
(*                                polynomials over r in the variables with   *)
(*                                SND below s (a subring of                  *)
(*                                poly_ring r (:V#num))                      *)
(*   abc_witt_wt p, abc_witt_scaled_wt p w, abc_witt_energy p                *)
(*                                the slot weights, functions on V#num (they *)
(*                                do not depend on s)                        *)
(*   abc_witt_waeval (r,a) h x f  the evaluation (poly_extend) of f at the   *)
(*                                slot values x i j with coefficients mapped *)
(*                                by h                                       *)
(*   abc_witt_wx r s i            the Witt vector of the variables of i (it  *)
(*                                does not depend on p)                      *)
(*   abc_witt_w_deg p s r w d x, abc_witt_w_low, abc_witt_w_homog,           *)
(*   abc_witt_w_energy p s r w x  the degree predicates on Witt vectors of   *)
(*                                polynomials: conditions on the slots j < s *)
(*   abc_witt_shift p s r z       the translation by the tuple z of Witt     *)
(*                                vectors                                    *)
(*   abc_witt_jet p s r z d f g   the jet congruence                         *)
(*   abc_witt_coadd p s r         the formal translation                     *)
(*   abc_witt_inv_deriv p s r m   the invariant derivative: of f it is the   *)
(*                                coefficient abc_witt_coeff_l m of          *)
(*                                abc_witt_coadd p s r f                     *)
(*   abc_witt_expand_w p s r      the slot expansion of a polynomial with    *)
(*                                Witt vector coefficients                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_vec.ml and ABC/abc_witt_weight.ml.            *)
(* - The variable type of the scalar polynomials is V#num (the pair (i,j)    *)
(*   is the slot variable X (i,j)). A statement about a scalar polynomial f  *)
(*   assumes f IN ring_carrier(abc_witt_wp r s).                             *)
(* - Rings of polynomials in other variables are poly_ring r (:W) over the   *)
(*   whole variable type; Witt vectors of polynomials are elements of        *)
(*   abc_witt_w p s (poly_ring r (:W)). In particular abc_witt_wx r s i,     *)
(*   the translations and abc_witt_expand_w live in                          *)
(*   abc_witt_w p s (poly_ring r (:V#num)), and abc_witt_coadd in            *)
(*   abc_witt_w p s (poly_ring r (:(V#num)+(V#num))).                        *)
(* - abc_witt_waeval takes the map of the coefficients as an explicit        *)
(*   argument h (a ring homomorphism from r to a in the lemmas). For a = r   *)
(*   the map is I; for a a polynomial ring over r it is poly_const r. A      *)
(*   tuple of Witt vectors is a function x:V->num->B.                        *)
(* - In the degree predicates p, s and the coefficient ring r are explicit.  *)
(* - In abc_witt_coadd the increment variables are the left block (INL) and  *)
(*   the base variables the right block (INR).                               *)
(* - A polynomial with Witt vector coefficients is an element of             *)
(*   poly_ring (abc_witt_w p s r) (:V).                                      *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_witt_vec.ml";;
needs "ABC/abc_witt_weight.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Scalar polynomials in Witt variables; slot weights.                       *)
(* ------------------------------------------------------------------------- *)

let abc_witt_wp = new_definition
 `abc_witt_wp (r:A ring) (s:num) = poly_ring r {v:V#num | SND v < s}`;;

let abc_witt_wt = new_definition
 `abc_witt_wt (p:num) (v:V#num) = &p pow (SND v)`;;

let abc_witt_scaled_wt = new_definition
 `abc_witt_scaled_wt (p:num) (w:V->real) (v:V#num) = w (FST v) * abc_witt_wt p v`;;

let abc_witt_energy = new_definition
 `abc_witt_energy (p:num) (v:V#num) = &(SND v) * abc_witt_wt p v`;;

(* ------------------------------------------------------------------------- *)
(* Evaluation at Witt vectors and the Witt variables.                        *)
(* ------------------------------------------------------------------------- *)

let abc_witt_waeval = new_definition
 `abc_witt_waeval (r:A ring,a:B ring) (h:A->B) (x:V->num->B)
                  (f:(V#num->num)->A) =
        poly_extend (r,a) h (\v. x (FST v) (SND v)) f`;;

let abc_witt_wx = new_definition
 `abc_witt_wx (r:A ring) (s:num) (i:V) =
        \j:num. if j < s then poly_var r (i,j) else poly_0 r`;;
let ABC_WITT_WX_IN_CARRIER = prove
 (`!p s (r:A ring) (i:V).
        prime p /\ ~(p = 2)
        ==> abc_witt_wx r s i IN
            ring_carrier(abc_witt_w p s (poly_ring r (:V#num)))`,
  ASM_SMT_TAC[ABC_WITT_W_CARRIER; abc_witt_wx; POLY_VAR; POLY_RING_CLAUSES; RING_0]);;
let ABC_RATIONAL_SPLIT_WX_SUB = prove
 (`!p s (r:A ring) (vs:V->bool) v.
        prime p /\ ~(p = 2) /\ v IN vs
        ==> abc_witt_wx r s v IN
            ring_carrier(abc_witt_w p s
              (poly_ring r {u:V#num | FST u IN vs /\ SND u < s}))`,
  ASM_SMT_TAC[ABC_WITT_W_CARRIER; abc_witt_wx; RING_0; POLY_RING_CLAUSES; POLY_VAR]);;
let ABC_WITT_WX_WP = prove
 (`!(r:A ring) s (i:V) j. abc_witt_wx r s i j IN ring_carrier(abc_witt_wp r s)`,
  REWRITE_TAC[abc_witt_wx; abc_witt_wp] THEN ASM_SMT_TAC[POLY_VAR; POLY_RING_CLAUSES;
    RING_0]);;

(* ------------------------------------------------------------------------- *)
(* Degree predicates on Witt vectors of polynomials.                         *)
(* ------------------------------------------------------------------------- *)

let abc_witt_w_deg = new_definition
 `abc_witt_w_deg (p:num) (s:num) (r:A ring) (w:V->real) (d:real)
                 (x:num->(V->num)->A) <=>
        !j:num. j < s ==> abc_witt_deg r w (d * &p pow j) (x j)`;;

let abc_witt_w_low = new_definition
 `abc_witt_w_low (p:num) (s:num) (r:A ring) (w:V->real) (d:real)
                 (x:num->(V->num)->A) <=>
        !j:num. j < s ==> abc_witt_low r w (d * &p pow j) (x j)`;;

let abc_witt_w_homog = new_definition
 `abc_witt_w_homog (p:num) (s:num) (r:A ring) (w:V->real) (d:real)
                 (x:num->(V->num)->A) <=>
        !j:num. j < s ==> abc_witt_homog r w (d * &p pow j) (x j)`;;

let abc_witt_w_energy = new_definition
 `abc_witt_w_energy (p:num) (s:num) (r:A ring) (w:V->real)
                    (x:num->(V->num)->A) <=>
        !j:num. j < s ==> abc_witt_deg r w (&j * &p pow j) (x j)`;;

(* ------------------------------------------------------------------------- *)
(* Translation, jets, formal translation, invariant derivatives.             *)
(* ------------------------------------------------------------------------- *)

let abc_witt_shift = new_definition
 `abc_witt_shift (p:num) (s:num) (r:A ring) (z:V->num->A) (f:(V#num->num)->A) =
        abc_witt_waeval (r,poly_ring r (:V#num)) (poly_const r)
          (\i. ring_add (abc_witt_w p s (poly_ring r (:V#num)))
                        (poly_const r o z i) (abc_witt_wx r s i)) f`;;

let abc_witt_jet = new_definition
 `abc_witt_jet (p:num) (s:num) (r:A ring) (z:V->num->A) (d:real) (f:(V#num->num)->A) g <=>
        abc_witt_high r (abc_witt_wt p) d
                      (abc_witt_shift p s r z (poly_sub r f g))`;;

let abc_witt_coadd = new_definition
 `abc_witt_coadd (p:num) (s:num) (r:A ring) (f:(V#num->num)->A) =
        abc_witt_waeval (r,poly_ring r (:(V#num)+(V#num))) (poly_const r)
          (\i. ring_add (abc_witt_w p s (poly_ring r (:(V#num)+(V#num))))
                 (tr_mv_polynomial_rename r (INR:V#num->(V#num)+(V#num)) o
                  abc_witt_wx r s i)
                 (tr_mv_polynomial_rename r (INL:V#num->(V#num)+(V#num)) o
                  abc_witt_wx r s i)) f`;;

let abc_witt_inv_deriv = new_definition
 `abc_witt_inv_deriv (p:num) (s:num) (r:A ring) (m:V#num->num) (f:(V#num->num)->A) =
        abc_witt_coeff_l m (abc_witt_coadd p s r f)`;;

(* ------------------------------------------------------------------------- *)
(* Evaluation of a polynomial with Witt vector coefficients at the Witt      *)
(* variables.                                                                *)
(* ------------------------------------------------------------------------- *)

let abc_witt_expand_w = new_definition
 `abc_witt_expand_w (p:num) (s:num) (r:A ring) (f:(V->num)->num->A) =
        poly_extend (abc_witt_w p s r,abc_witt_w p s (poly_ring r (:V#num)))
                    (\a. poly_const r o a) (abc_witt_wx r s) f`;;
