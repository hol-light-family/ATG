(* ========================================================================= *)
(* Statement for the arithmetic of the probes (sections 4.2 and 4.3): for    *)
(* every parameter there are forms indexed by the codes (digit counts),      *)
(* with row and column dimensions and aspect bounded for all T >= k^2        *)
(* (abc_rational_param_fits), such that every bad triple is encoded by some  *)
(* code and point: the point is small, the entry polynomials evaluate to     *)
(* the triple, and the integral probes of every degree T >= k^2 are good     *)
(* (abc_rational_param_encodes). This file has the notions                   *)
(* (abc_rational_param_code, _axis, _j, _fits, _encodes); the statement      *)
(* itself is the theorem ABC_RATIONAL_PROBE_LEMMA of                         *)
(* ABC/abc_rational_probes_main.ml.                                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Parameters and triples as in ABC/abc_rational_base.ml, forms, rows and  *)
(*   integral probes as in ABC/abc_rational_form.ml, the monomials are       *)
(*   tr_poly_action_mon, good probes (abc_rational_good_probe) as in         *)
(*   ABC/abc_rational_saving.ml.                                             *)
(* - The codes are the finite set abc_rational_param_code P of functions     *)
(*   c:num->num->num with c l x < k + 1 for l < 3, x < E and c l x = 0       *)
(*   otherwise (so that it has (k + 1)^(3 E) elements).                      *)
(* - The axis is the idx format abc_rational_param_axis P                    *)
(*   (Tensor/tr_basic.ml): ixnone, and ixsome(ixpair (Ixn l) (ixpair (Ixn x) *)
(*   (Ixn j))) for the triples (l,x,j) with l < 3, x < E, j < k + 1.         *)
(*   Polynomials over the axis are polynomials over idx with variables in    *)
(*   this set; a point is z:idx->int (values on the axis matter).            *)
(* - abc_rational_param_j P Td is written with abc_nat_floor.                *)
(* - abc_rational_param_fits P Fm Td and abc_rational_param_encodes P Fm z   *)
(*   t are the conjunctions of their conditions; the family of the three     *)
(*   matrices of the integral probes is the function l r c ->                *)
(*   abc_rational_form_s E Fm eps Td J z l r c (J the value of               *)
(*   abc_rational_param_j P Td), with abc_rational_good_probe taken over     *)
(*   the row set abc_rational_form_row and the column set                    *)
(*   tr_poly_action_mon (rows of type num#(idx->num), columns idx->num).     *)
(*   The logarithms of the cardinals are plain log (both sets contain the    *)
(*   zero monomial).                                                         *)
(* - Variables: the forms and the degree are Fm and Td (F and T are HOL      *)
(*   constants).                                                             *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_basic.ml";;
needs "ABC/abc_rational_base.ml";;
needs "ABC/abc_rational_form.ml";;
needs "ABC/abc_rational_saving.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_rational_param_code = new_definition
 `abc_rational_param_code (P:real#num#num) =
    {c:num->num->num |
       !l x. if l < 3 /\ x < abc_rational_param_e P
             then c l x < abc_rational_param_k P + 1
             else c l x = 0}`;;

let abc_rational_param_axis = new_definition
 `abc_rational_param_axis (P:real#num#num) =
    ixoption (ixprod (ixnums 3)
                     (ixprod (ixnums (abc_rational_param_e P))
                             (ixnums (abc_rational_param_k P + 1))))`;;

let abc_rational_param_j = new_definition
 `abc_rational_param_j (P:real#num#num) (Td:num) =
    abc_nat_floor(abc_rational_param_rho P * &Td)`;;

let abc_rational_param_fits = new_definition
 `abc_rational_param_fits (P:real#num#num) (Fm:(idx)abc_rational_form)
                          (Td:num) <=>
    CARD (abc_rational_form_row (abc_rational_param_axis P)
            (abc_rational_param_e P) Fm (abc_rational_param_eps P) Td
            (abc_rational_param_j P Td)) <=
    Td EXP (abc_rational_param_k P EXP 5) /\
    CARD (tr_poly_action_mon (abc_rational_param_axis P)
            (abc_rational_param_j P Td)) <=
    Td EXP (abc_rational_param_k P EXP 5) /\
    log(&(CARD (abc_rational_form_row (abc_rational_param_axis P)
                  (abc_rational_param_e P) Fm (abc_rational_param_eps P) Td
                  (abc_rational_param_j P Td)))) <=
    &(abc_rational_param_k P) pow 5 +
    log(&(CARD (tr_poly_action_mon (abc_rational_param_axis P)
                  (abc_rational_param_j P Td))))`;;

let abc_rational_param_encodes = new_definition
 `abc_rational_param_encodes (P:real#num#num) (Fm:(idx)abc_rational_form)
                             (z:idx->int) (t:num#num#num) <=>
    (!x. x IN abc_rational_param_axis P
         ==> abs(real_of_int(z x)) <=
             exp(&2 * abc_rational_triple_h t / &(abc_rational_param_k P))) /\
    (!l. l < 3
         ==> poly_evaluate integer_ring
               (abc_rational_form_a (abc_rational_param_e P) Fm l) z =
             &(abc_rational_triple_val t l)) /\
    (!Td. abc_rational_param_k P EXP 2 <= Td
          ==> abc_rational_good_probe
                (abc_rational_form_row (abc_rational_param_axis P)
                   (abc_rational_param_e P) Fm (abc_rational_param_eps P) Td
                   (abc_rational_param_j P Td))
                (tr_poly_action_mon (abc_rational_param_axis P)
                   (abc_rational_param_j P Td))
                (&1 / &(abc_rational_param_s P) *
                 (&Td * abc_rational_triple_h t))
                (&Td * abc_rational_triple_h t)
                (\l r c. abc_rational_form_s (abc_rational_param_e P) Fm
                           (abc_rational_param_eps P) Td
                           (abc_rational_param_j P Td) z l r c))`;;
