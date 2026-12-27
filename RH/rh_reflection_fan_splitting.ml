(* ========================================================================= *)
(* The statement of the integer splitting theorem (A partition into angular  *)
(* sectors, ERH paper): an exact additive decomposition of a held integer    *)
(* signal into the bins of a fan, each part held on the cell sup a wall of   *)
(* its bin, with width bounds, built by births of small total error; and     *)
(* the binary gate used for the gap construction.                            *)
(*                                                                           *)
(*   rh_fan_binary Q A B kty lty        the binary gate                      *)
(*   rh_fan_splitting Q kty lty         the availability of splittings       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - K = Q: the number field K is the rationals, its ring of integers O_K    *)
(*   is the integers, so signals are x:idx->int, the outputs of              *)
(*   rh_fan_binary are y:idx->int#int (FST, SND), and the width bound is     *)
(*   rh_width_le of RH/rh_primes_digit_defs.ml. The splitting theorem is     *)
(*   no constant of its own: it is the statement of the theorem              *)
(*   RH_FAN_SPLITTING (RH/rh_reflection_fan_theorem.ml).                     *)
(* - States and births: RH/rh_resonance_birth_defs.ml. A state is a view     *)
(*   S:(real^2)view with rh_birth_state S; its center is rh_view_center S;   *)
(*   quantifiers over labels e range over the carrier. What can be built on  *)
(*   S by births of total error at most e is rh_birth_can S e P kty lty with *)
(*   the phantom coefficient types (:K) and (:L) of the cold prices (passed  *)
(*   on: rh_fan_binary and rh_fan_splitting take them as arguments, the      *)
(*   statement of RH_FAN_SPLITTING binds them); the new state is Tv.         *)
(* - Cells (RH/rh_price_geometry_cell.ml): a cell is a set U:real^2->bool    *)
(*   with rh_cell U (a hypothesis); U sup A is rh_cell_sup U A, the segment  *)
(*   cell of x is rh_cell_seg x, the support function of wall i at P is      *)
(*   rh_pl_fun (rh_cell_support (wall i)) P. Holding on a cell is            *)
(*   rh_view_holds_on (RH/rh_label_holds.ml).                                *)
(* - Fans (RH/rh_reflection_fan_basic.ml): a fan is the data fx fy cut       *)
(*   with rh_fan n fx fy cut; its bins are the set rh_fan_bins n of          *)
(*   rh_fan_bin; a family of walls is a function                             *)
(*   wall:rh_fan_bin->real^2->bool with rh_cell (wall i) on the bins; the    *)
(*   outputs of rh_fan_splitting are y:idx->rh_fan_bin->int, and the sum     *)
(*   over the bins is isum (rh_fan_bins n).                                  *)
(* - The logarithm of Q is lib_rlog Q (Q is any real in rh_fan_binary and    *)
(*   rh_fan_splitting). The point with entries a and b is vector[a; b].      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_real_log.ml";;
needs "RH/rh_reflection_fan_basic.ml";;
needs "RH/rh_price_geometry_cell.ml";;
needs "RH/rh_primes_digit_defs.ml";;
needs "RH/rh_label_holds.ml";;
needs "RH/rh_resonance_birth_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The binary gate.                                                          *)
(* ------------------------------------------------------------------------- *)

let rh_fan_binary = new_definition
 `rh_fan_binary (Q:real) (A:real^2->bool) (B:real^2->bool)
                (kty:K->bool) (lty:L->bool) <=>
    !(S:(real^2)view) (U:real^2->bool) (x:idx->int) (h:real).
        rh_birth_state S /\ rh_cell U /\ &0 <= h /\ h <= Q pow 4 /\
        (!e. e IN rh_view_carrier S ==> rh_width_le (x e) h) /\
        rh_view_holds_on (rh_view_center S) U x
        ==> rh_birth_can S (&1 / Q pow 160)
              (\(Tv:(real^2)view) (g:idx->idx) (y:idx->int#int).
                  (!e. e IN rh_view_carrier Tv
                       ==> FST (y e) + SND (y e) = x (g e)) /\
                  rh_view_holds_on (rh_view_center Tv) (rh_cell_sup U A)
                    (\e. FST (y e)) /\
                  rh_view_holds_on (rh_view_center Tv) (rh_cell_sup U B)
                    (\e. SND (y e)) /\
                  (!e. e IN rh_view_carrier Tv
                       ==> rh_width_le (FST (y e))
                                       (h + &1000 * lib_rlog Q)) /\
                  (!e. e IN rh_view_carrier Tv
                       ==> rh_width_le (SND (y e))
                                       (h + &1000 * lib_rlog Q)))
              kty lty`;;

(* ------------------------------------------------------------------------- *)
(* Splitting availability and the splitting theorem.                         *)
(* ------------------------------------------------------------------------- *)

let rh_fan_splitting = new_definition
 `rh_fan_splitting (Q:real) (kty:K->bool) (lty:L->bool) <=>
    (!n fx fy cut.
        rh_fan n fx fy cut /\ &n <= Q
        ==> ?wall:rh_fan_bin->real^2->bool.
              (!i. i IN rh_fan_bins n ==> rh_cell (wall i)) /\
              (!i P. i IN rh_fan_bins n /\
                     ~(P IN rh_fan_inside n fx fy cut i)
                     ==> Q * norm P <= rh_pl_fun (rh_cell_support (wall i)) P) /\
              (!(S:(real^2)view) (U:real^2->bool) (x:idx->int) (h:real).
                  rh_birth_state S /\ rh_cell U /\ &0 <= h /\ h <= Q /\
                  (!e. e IN rh_view_carrier S ==> rh_width_le (x e) h) /\
                  rh_view_holds_on (rh_view_center S) U x
                  ==> rh_birth_can S (&1 / Q)
                        (\(Tv:(real^2)view) (g:idx->idx)
                          (y:idx->rh_fan_bin->int).
                            (!e. e IN rh_view_carrier Tv
                                 ==> isum (rh_fan_bins n) (y e) = x (g e)) /\
                            (!i. i IN rh_fan_bins n
                                 ==> rh_view_holds_on (rh_view_center Tv)
                                       (rh_cell_sup U (wall i))
                                       (\e. y e i)) /\
                            (!e i. e IN rh_view_carrier Tv /\
                                   i IN rh_fan_bins n
                                   ==> rh_width_le (y e i)
                                         (h + &10000 * lib_rlog Q pow 2)))
                        kty lty)) /\
    rh_fan_binary Q (rh_cell_seg (vector[&3 * Q pow 10; --(Q pow 210)]))
                    (rh_cell_seg (vector[&3 * Q pow 10; Q pow 210])) kty lty`;;
