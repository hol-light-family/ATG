(* ========================================================================= *)
(* Clock correction formula interface: one formula for all the correction    *)
(* terms together, with its syntactic budget (degree, cost, homogeneity,     *)
(* leaves, mass, forcing witness) and the matrix criterion of the tag        *)
(* proof; and the formula theorem as a proposition.                          *)
(*                                                                           *)
(* Encoding. Formulas, letters, matrices and the criterion are those of      *)
(* RH/rh_clock_formula_expr.ml and RH/rh_clock_window_api.ml: the cells      *)
(* are a finite cell set c:C->bool, the letter alphabet is                   *)
(* rh_clock_letters (rh_clock_params_big_b p), the rings are srings          *)
(* r:R sring and a letter assignment is TT with TT l a matrix over c for     *)
(* the letters l of the alphabet.                                            *)
(*                                                                           *)
(* Quantification over rings. The matrix criterion in                        *)
(* rh_clock_is_correction is meant for all rings, and rh_clock_formula_thm   *)
(* for all cell types. HOL cannot quantify over types inside a term, so      *)
(* both predicates are polymorphic in the ring type R (and                   *)
(* rh_clock_formula_thm in C) with a phantom argument of type R->bool        *)
(* (resp. C->bool and R->bool), used as (:R) in the style of dimindex(:N):   *)
(*   rh_clock_is_correction p c t f (:R)  quantifies over all srings on R,   *)
(*   rh_clock_formula_thm (:C) (:R)  over all finite cell sets of type C.    *)
(* A user instantiates R with the ring it needs (the tag proof uses one      *)
(* ring); the witness of the formula theorem may depend on R.                *)
(*                                                                           *)
(* The typing is explicit.                                                   *)
(*  - rh_clock_formula_over c ls f: every block of f has its cells in c      *)
(*    and its letter in ls. It is the first conjunct of                      *)
(*    rh_clock_is_correction.                                                *)
(*  - The criterion is asked for letter matrices TT over c on the alphabet.  *)
(*  - rh_clock_formula_thm assumes rh_clock_params p and FINITE c; the span  *)
(*    condition is for cells in c.                                           *)
(*                                                                           *)
(* Priority: prioritize_real (times t are real); naturals are typed.         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_formula_expr.ml";;
needs "RH/rh_clock_params.ml";;
needs "RH/rh_clock_window_api.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Formulas over a cell set and an alphabet.                                 *)
(* ------------------------------------------------------------------------- *)

let rh_clock_formula_over = define
 `(rh_clock_formula_over (c:C->bool) (ls:L->bool)
     (rh_clock_expr_diag z (keep:C->bool)) <=> T) /\
  (rh_clock_formula_over c ls (rh_clock_expr_block i j l) <=>
     i IN c /\ j IN c /\ l IN ls) /\
  (rh_clock_formula_over c ls (rh_clock_expr_add f g) <=>
     rh_clock_formula_over c ls f /\ rh_clock_formula_over c ls g) /\
  (rh_clock_formula_over c ls (rh_clock_expr_mul f g) <=>
     rh_clock_formula_over c ls f /\ rh_clock_formula_over c ls g)`;;

(* ------------------------------------------------------------------------- *)
(* Specification of a correction formula.                                    *)
(* ------------------------------------------------------------------------- *)

let rh_clock_is_correction = new_definition
 `rh_clock_is_correction (p:rh_clock_params) (c:C->bool) (t:C->real)
                         (f:(C,rh_clock_letter)rh_clock_expr) (rty:R->bool) <=>
        rh_clock_formula_over c (rh_clock_letters (rh_clock_params_big_b p)) f /\
        rh_clock_expr_deg (\l. 1) f <= 2 * rh_clock_params_k p /\
        rh_clock_expr_deg rh_clock_letter_cost f <=
        rh_clock_params_d p - rh_clock_params_m p /\
        rh_clock_expr_homogeneous rh_clock_letter_scaled f
                                  (rh_clock_params_d p) /\
        &(rh_clock_expr_leaves f) <= exp(&(rh_clock_params_big_b p) pow 30) /\
        &(rh_clock_expr_mass f) <=
        exp(&(rh_clock_params_m p) * &(rh_clock_params_big_b p) pow 30) /\
        rh_clock_expr_forces
          (\i j l. rh_clock_letter_is_pad l /\
                   rh_clock_params_a p <= t i - t j) f /\
        (!(r:R sring) TT.
            (!l. l IN rh_clock_letters (rh_clock_params_big_b p)
                 ==> TT l IN rh_clock_matrix r c)
            ==> rh_clock_criterion r c t (rh_clock_params_a p)
                  (rh_clock_params_b p) (rh_clock_params_m p)
                  (rh_clock_params_k p) (rh_clock_params_big_b p) TT
                  (rh_clock_expr_eval r c TT f))`;;

(* ------------------------------------------------------------------------- *)
(* The formula theorem: a correction formula exists for all parameters,      *)
(* finite cell sets with few cells and times in the allowed span.            *)
(* ------------------------------------------------------------------------- *)

let rh_clock_formula_thm = new_definition
 `rh_clock_formula_thm (cty:C->bool) (rty:R->bool) <=>
        !p (c:C->bool) (t:C->real).
            rh_clock_params p /\ FINITE c /\
            &(CARD c) <= exp(&(rh_clock_params_big_b p) pow 4) /\
            (!i j. i IN c /\ j IN c
                   ==> t i - t j <= &4 / &(rh_clock_params_q p))
            ==> ?f. rh_clock_is_correction p c t f rty`;;
