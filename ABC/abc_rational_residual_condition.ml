(* ========================================================================= *)
(* The residual condition (abc_rational_has_residual): a common Witt         *)
(* polynomial Phi, nonvanishing at the target, and for each direction l a    *)
(* residual R with degree and energy bounds such that the jet of Phi at      *)
(* every label point agrees with that of (the product of the                 *)
(* abc_rational_eval_u p s (g l e) to the quota) times R.                    *)
(* abc_rational_eval_u p s evaluates an integer polynomial at U = Z0^P, Z0   *)
(* the base slots of the Witt variables and P = p^(s-1).                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Witt vectors, Witt polynomials, abc_witt_waeval, abc_witt_wt,           *)
(*   abc_witt_energy, abc_witt_deg and abc_witt_jet as in                    *)
(*   ABC/abc_witt_vec.ml, ABC/abc_witt_weight.ml and ABC/abc_witt_defs.ml;   *)
(*   the integers modulo p are integer_mod_ring p; forms as in               *)
(*   ABC/abc_rational_form.ml.                                               *)
(* - abc_rational_eval_u p s is the evaluation (poly_extend) at the          *)
(*   polynomials X(j,0)^(p^(s-1)) with the integers mapped by ring_of_int.   *)
(* - abc_rational_has_residual p s vs labs E Fm eps rho Td z istar: the      *)
(*   variables are a variable set vs:V->bool (the form's variable set) and   *)
(*   the labels a label set labs:I->bool. Phi and the residuals R are        *)
(*   polynomials in the slot variables of vs. The cast of the integer point  *)
(*   z i into Witt vectors is ring_of_int of                                 *)
(*   abc_witt_w p s (integer_mod_ring p); abc_witt_waeval over               *)
(*   integer_mod_ring p uses the identity algebra map I. The definition does *)
(*   not ask that p is prime or that s is not zero.                          *)
(* - Variables: the form and the parameter T are Fm and Td (F and T are HOL  *)
(*   constants).                                                             *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_rational_form.ml";;
needs "ABC/abc_witt_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_rational_eval_u = new_definition
 `abc_rational_eval_u (p:num) (s:num) (f:(V->num)->int) =
    poly_extend (integer_ring,abc_witt_wp (integer_mod_ring p) s)
      (ring_of_int (abc_witt_wp (integer_mod_ring p) s))
      (\j:V. ring_pow (abc_witt_wp (integer_mod_ring p) s)
                      (poly_var (integer_mod_ring p) (j,0))
                      (p EXP (s - 1)))
      f`;;

let abc_rational_has_residual = new_definition
 `abc_rational_has_residual (p:num) (s:num) (vs:V->bool) (labs:I->bool)
                            (E:num) (Fm:(V)abc_rational_form) (eps:real)
                            (rho:real) (Td:num) (z:I->V->int) (istar:I) <=>
    ?Phi. Phi IN ring_carrier(poly_ring (integer_mod_ring p)
                                {v:V#num | FST v IN vs /\ SND v < s}) /\
          ~(abc_witt_waeval (integer_mod_ring p,integer_mod_ring p) I
              (\j. ring_of_int (abc_witt_w p s (integer_mod_ring p))
                               (z istar j)) Phi =
            ring_0 (integer_mod_ring p)) /\
          !l. l < 3
              ==> ?R. R IN ring_carrier(poly_ring (integer_mod_ring p)
                                         {v:V#num | FST v IN vs /\ SND v < s}) /\
                      abc_witt_deg (integer_mod_ring p) (abc_witt_wt p)
                        ((abc_rational_form_mu E Fm eps l * &Td -
                          sum {e | e < E}
                            (\e. &(abc_rational_quota eps Td e) *
                                 &(abc_rational_form_n Fm l e))) *
                         &p pow (s - 1)) R /\
                      abc_witt_deg (integer_mod_ring p) (abc_witt_energy p)
                        ((&s - &1) * (&Td * &p pow (s - 1))) R /\
                      !i. i IN labs
                          ==> abc_witt_jet p s (integer_mod_ring p)
                                (\j. ring_of_int
                                       (abc_witt_w p s (integer_mod_ring p))
                                       (z i j))
                                (rho * (&Td * &p pow (s - 1)))
                                Phi
                                (poly_mul (integer_mod_ring p)
                                   (ring_product
                                      (abc_witt_wp (integer_mod_ring p) s)
                                      {e | e < E}
                                      (\e. ring_pow
                                             (abc_witt_wp (integer_mod_ring p) s)
                                             (abc_rational_eval_u p s
                                                (abc_rational_form_g Fm l e))
                                             (abc_rational_quota eps Td e)))
                                   R)`;;
