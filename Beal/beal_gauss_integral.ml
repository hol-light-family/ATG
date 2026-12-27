(* ========================================================================= *)
(* Polynomials in several variables with integral coefficients: the subring  *)
(* of the polynomials over a field whose coefficients are integral over the  *)
(* integers.                                                                 *)
(*                                                                           *)
(*   beal_gauss_int_poly k nu       the set of these polynomials             *)
(*   BEAL_GAUSS_MEM_INT_POLY        the definition as a membership           *)
(*   BEAL_GAUSS_INT_POLY_CARRIER    a family of them is a family of          *)
(*                                  polynomials                              *)
(*   BEAL_GAUSS_INT_POLY_SUBRING    it is a subring of poly_ring k nu        *)
(*   BEAL_GAUSS_INT_POLY_COEFF      the coefficients are integral            *)
(*   BEAL_GAUSS_INT_POLY_C, _X      integral constants and the variables     *)
(*                                  belong to it                             *)
(*                                                                           *)
(* Encoding (the polynomials of Library/ringtheory.ml, as in                 *)
(* Tensor/tr_shared_mv_polynomial_coefficient.ml and                         *)
(* Beal/beal_lib_mvpoly.ml).                                                 *)
(* - The field is a ring k:A ring; the variables are a SET nu:V->bool of a   *)
(*   type V (type variable; the trials of the calculus use finite sets of    *)
(*   idx, the arena of Beal/beal_gauss_extend.ml the type real#num). A       *)
(*   polynomial is P:(V->num)->A with P IN ring_carrier (poly_ring k nu); a  *)
(*   multi-index is d:V->num (monomial nu d: finite support inside nu); the  *)
(*   coefficient of P at d is the application P d; the constant x is         *)
(*   poly_const k x and the variable j is poly_var k j.                      *)
(* - That x is integral over the integers is                                 *)
(*   integral_element (integer_ring,k) (ring_of_int k) x (ANT/integral.ml;   *)
(*   it contains x IN ring_carrier k), as in Beal/beal_local_model.ml.       *)
(* - beal_gauss_int_poly k nu is the set of the polynomials all of whose     *)
(*   coefficients are integral. The quantifier is over ALL d:V->num: a       *)
(*   polynomial of poly_ring k nu is zero at the d that are not              *)
(*   multi-indices of nu, and zero is integral.                              *)
(* Inputs: Library/ringtheory.ml (poly_ring), ANT/integral.ml                *)
(* (integral_element).                                                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let beal_gauss_int_poly = new_definition
 `beal_gauss_int_poly (k:A ring) (nu:V->bool) =
    {p | p IN ring_carrier (poly_ring k nu) /\
         !d. integral_element (integer_ring,k) (ring_of_int k) (p d)}`;;

(* The definition as a membership *)
let BEAL_GAUSS_MEM_INT_POLY = prove
 (`!(k:A ring) (nu:V->bool) p.
        p IN beal_gauss_int_poly k nu <=>
        p IN ring_carrier (poly_ring k nu) /\
        !d. integral_element (integer_ring,k) (ring_of_int k) (p d)`,
  REWRITE_TAC[beal_gauss_int_poly; IN_ELIM_THM]);;

(* A family of polynomials with integral coefficients is a family of         *)
(* polynomials                                                               *)
let BEAL_GAUSS_INT_POLY_CARRIER = prove
 (`!(k:A ring) (nu:V->bool) (s:X->bool) P.
        (!x. x IN s ==> P x IN beal_gauss_int_poly k nu)
        ==> !x. x IN s ==> P x IN ring_carrier (poly_ring k nu)`,
  MESON_TAC[BEAL_GAUSS_MEM_INT_POLY]);;

(* The polynomials with integral coefficients are a subring *)
let BEAL_GAUSS_INT_POLY_SUBRING = prove
 (`!(k:A ring) (nu:V->bool).
        field k ==> (beal_gauss_int_poly k nu) subring_of (poly_ring k nu)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{x:A | integral_element (integer_ring,k) (ring_of_int k) x}`;
    `nu:V->bool`] SUBRING_POLY_INTO_SUBRING) THEN
  SIMP_TAC[INTEGRAL_CLOSURE_SUBRING; RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; beal_gauss_int_poly; IN_INTER; IN_ELIM_THM]);;

let BEAL_GAUSS_INT_POLY_COEFF = prove
 (`!(k:A ring) (nu:V->bool) f d.
        f IN beal_gauss_int_poly k nu
        ==> integral_element (integer_ring,k) (ring_of_int k) (f d)`,
  SIMP_TAC[beal_gauss_int_poly; IN_ELIM_THM]);;

let BEAL_GAUSS_INT_POLY_C = prove
 (`!(k:A ring) (nu:V->bool) x.
        field k /\ integral_element (integer_ring,k) (ring_of_int k) x
        ==> poly_const k x IN beal_gauss_int_poly k nu`,
  ASM_SMT_TAC[BEAL_GAUSS_MEM_INT_POLY; POLY_CONST; INTEGRAL_ELEMENT_IN_CARRIER;
    poly_const; INTEGRAL_ELEMENT_0; RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

let BEAL_GAUSS_INT_POLY_X = prove
 (`!(k:A ring) (nu:V->bool) j.
        field k /\ j IN nu ==> poly_var k j IN beal_gauss_int_poly k nu`,
  ASM_SMT_TAC[BEAL_GAUSS_MEM_INT_POLY; POLY_VAR; poly_var; INTEGRAL_ELEMENT_0;
    INTEGRAL_ELEMENT_1; RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

type_invention_error := false;;
