(* ========================================================================= *)
(* A budget problem on the path of boxes: the purely real scheduling         *)
(* problem of box expansion. On the geometric grid of log box scales         *)
(* level s L i = (1 + 1/(8 s))^i L, at step i an interpolation parameter     *)
(* sigma is chosen; abc_transport_expansion_funded says that the step from   *)
(* scale X is paid by the log-height budget q h and the leakage budget l,    *)
(* and abc_transport_expansion_scheduled that the budgets of j steps exist   *)
(* with the totals required by the expansion.                                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The constants are abc_transport_expansion_level, _strip, _fee,          *)
(*   _charge, _funded, _path_budgets, _scheduled,                            *)
(*   _scheduled_with_lower_bound. The interpolation parameter sigma is the   *)
(*   variable sg.                                                            *)
(* - abc_transport_expansion_funded is the conjunction of its conditions;    *)
(*   the conditions on the height and on the leakage quantify over their     *)
(*   arguments inside.                                                       *)
(* - The sums over the j steps are over the set of the i with i < j.         *)
(* - The logarithm in abc_transport_expansion_charge is lib_rlog of          *)
(*   Tensor/lib_real_log.ml (also for nonpositive arguments). The square     *)
(*   root in abc_transport_expansion_scheduled_with_lower_bound is sqrt; its *)
(*   argument, the quotient of the levels i and j, is positive whenever s    *)
(*   and L are, as in every use.                                             *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Tensor/lib_real_log.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Grid, strip error, fees and charges.                                      *)
(* ------------------------------------------------------------------------- *)

let abc_transport_expansion_level = new_definition
 `abc_transport_expansion_level (s:real) (L:real) (i:num) =
        (&1 + &1 / (&8 * s)) pow i * L`;;

let abc_transport_expansion_strip = new_definition
 `abc_transport_expansion_strip (s:real) (X:real) = exp(--X / (&16 * s))`;;

let abc_transport_expansion_fee = new_definition
 `abc_transport_expansion_fee (s:real) (a:real) (X:real) (sg:real) =
        (abc_transport_expansion_strip s X + ((&10 * s pow 3) * sg) / a) +
        abc_transport_expansion_strip s X`;;

let abc_transport_expansion_charge = new_definition
 `abc_transport_expansion_charge (X:real) (m:real) (nu:real) =
        ((&10 * m) * nu) * lib_rlog((&2 + m) + exp(&2 * X))`;;

(* ------------------------------------------------------------------------- *)
(* Funding one step, budgets of a path.                                      *)
(* ------------------------------------------------------------------------- *)

let abc_transport_expansion_funded = new_definition
 `abc_transport_expansion_funded (s:real) (a:real) (X:real) (sg:real)
                                 (h:real) (l:real) <=>
        s pow 4 <= X /\
        &0 < sg /\
        sg <= a / (&2 * s pow 3) /\
        sg <= &1 /\
        (&12 * s pow 2) / sg pow 2 <= exp(X / &4) /\
        (!N q m nu.
            &0 <= N /\ N <= exp(s pow 2) /\ &0 <= q /\ &0 <= m /\
            &0 <= nu /\ m <= (&12 * s pow 2) / sg pow 2 /\ nu <= sg * q
            ==> N * abc_transport_expansion_charge X m nu <= q * h) /\
        (!N. &0 <= N /\ N <= exp(s pow 2)
             ==> N * abc_transport_expansion_fee s a X sg +
                 abc_transport_expansion_strip s X <= l)`;;

let abc_transport_expansion_path_budgets = new_definition
 `abc_transport_expansion_path_budgets (s:real) (a:real) (L:real) (j:num)
                                       (sg:num->real) (h:num->real)
                                       (l:num->real) <=>
        (!i. i < j
             ==> abc_transport_expansion_funded s a
                   (abc_transport_expansion_level s L i) (sg i) (h i) (l i)) /\
        sum {i | i < j} h <= abc_transport_expansion_level s L j * exp L /\
        sum {i | i < j} l <= exp(--L / (&64 * s))`;;

let abc_transport_expansion_scheduled = new_definition
 `abc_transport_expansion_scheduled (s:real) (a:real) (L:real) (j:num) <=>
        ?sg h l. abc_transport_expansion_path_budgets s a L j sg h l`;;

let abc_transport_expansion_scheduled_with_lower_bound = new_definition
 `abc_transport_expansion_scheduled_with_lower_bound
     (s:real) (a:real) (L:real) (j:num) <=>
        ?sg h l.
          (!i. i < j
               ==> abc_transport_expansion_strip s L *
                   sqrt(abc_transport_expansion_level s L i /
                        abc_transport_expansion_level s L j) <= sg i) /\
          abc_transport_expansion_path_budgets s a L j sg h l`;;
