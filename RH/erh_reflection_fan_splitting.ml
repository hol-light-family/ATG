(* ========================================================================= *)
(* The statement of the integer splitting theorem (A partition into angular  *)
(* sectors, ERH paper) for a general number field K: an exact additive       *)
(* decomposition of a held signal with values in the ring of integers of K   *)
(* into the bins of a fan, each part held on the cell sup a wall of its bin, *)
(* with width bounds, built by births of small total error; and the binary   *)
(* gate used for the gap construction. General version of                    *)
(* RH/rh_reflection_fan_splitting.ml (K = Q there).                          *)
(*                                                                           *)
(*   erh_fan_binary k Q A B kty lty        the binary gate                   *)
(*   erh_fan_splitting k Q kty lty         the availability of splittings    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The field K is a ring k:A ring; its ring of integers O_K is             *)
(*   ring_of_integers k (ANT/numfield.ml). A signal with values in O_K is    *)
(*   x:idx->A; the outputs are y:idx->A#A (FST, SND) in erh_fan_binary and   *)
(*   y:idx->rh_fan_bin->A in erh_fan_splitting. The arithmetic of O_K is     *)
(*   that of the ring ring_of_integers k: the sum of the two parts is        *)
(*   ring_add (ring_of_integers k) (equal to ring_add k, RING_OF_INTEGERS)   *)
(*   and the sum over the bins is                                            *)
(*   ring_sum (ring_of_integers k) (rh_fan_bins n) (equal to the ring_sum of *)
(*   k for functions into ring_of_integers k, RING_SUM_SUBRING_GENERATED).   *)
(* - The width bound on O_K is erh_width_le (ring_of_integers k) of          *)
(*   RH/erh_primes_digit_defs.ml. It includes the membership in the carrier  *)
(*   of ring_of_integers k, so the width hypotheses on the input signal and  *)
(*   the width conjuncts of the outputs say that the signals have their      *)
(*   values in O_K at the labels (and at the bins); there are no separate    *)
(*   conjuncts for that.                                                     *)
(* - erh_fan_binary and erh_fan_splitting are defined for every ring k; the  *)
(*   theorems producing them assume number_field k.                          *)
(* - The splitting theorem is no constant of its own: it is the statement of *)
(*   the theorem ERH_FAN_SPLITTING of RH/erh_reflection_fan_theorem.ml. It   *)
(*   quantifies over number fields on any type: the statement has a binder   *)
(*   (aty:A->bool) that it does not name and quantifies over all rings k:A   *)
(*   ring with number_field k (which implies field k,                        *)
(*   NUMBER_FIELD_IMP_FIELD); it holds for all A.                            *)
(* - States and births: RH/rh_resonance_birth_defs.ml. A state is a view     *)
(*   S:(real^2)view with rh_birth_state S; its center is rh_view_center S;   *)
(*   quantifiers over labels e range over the carrier. What can be built on  *)
(*   S by births of total error at most e is rh_birth_can S e P kty lty with *)
(*   the phantom coefficient types (:K) and (:L) of the cold prices (passed  *)
(*   on: erh_fan_binary and erh_fan_splitting take them as arguments, the    *)
(*   statement of ERH_FAN_SPLITTING binds them); the new state is Tv.        *)
(* - Cells (RH/rh_price_geometry_cell.ml): a cell is a set U:real^2->bool    *)
(*   with rh_cell U (a hypothesis); U sup A is rh_cell_sup U A, the segment  *)
(*   cell of x is rh_cell_seg x, the support function of wall i at P is      *)
(*   rh_pl_fun (rh_cell_support (wall i)) P. Holding on a cell is            *)
(*   rh_view_holds_on (RH/rh_label_holds.ml), for signals of any type.       *)
(* - Fans (RH/rh_reflection_fan_basic.ml): a fan is the data fx fy cut with  *)
(*   rh_fan n fx fy cut; its bins are the set rh_fan_bins n of rh_fan_bin; a *)
(*   family of walls is a function wall:rh_fan_bin->real^2->bool with        *)
(*   rh_cell (wall i) on the bins.                                           *)
(* - The logarithm of Q is lib_rlog Q (Q is any real in erh_fan_binary and   *)
(*   erh_fan_splitting). The point with entries a and b is vector[a; b].     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_real_log.ml";;
needs "RH/rh_reflection_fan_basic.ml";;
needs "RH/rh_price_geometry_cell.ml";;
needs "RH/erh_primes_digit_defs.ml";;
needs "RH/rh_label_holds.ml";;
needs "RH/rh_resonance_birth_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The binary gate.                                                          *)
(* ------------------------------------------------------------------------- *)

let erh_fan_binary = new_definition
 `erh_fan_binary (k:A ring) (Q:real) (A:real^2->bool) (B:real^2->bool)
                 (kty:K->bool) (lty:L->bool) <=>
    !(S:(real^2)view) (U:real^2->bool) (x:idx->A) (h:real).
        rh_birth_state S /\ rh_cell U /\ &0 <= h /\ h <= Q pow 4 /\
        (!e. e IN rh_view_carrier S
             ==> erh_width_le (ring_of_integers k) (x e) h) /\
        rh_view_holds_on (rh_view_center S) U x
        ==> rh_birth_can S (&1 / Q pow 160)
              (\(Tv:(real^2)view) (g:idx->idx) (y:idx->A#A).
                  (!e. e IN rh_view_carrier Tv
                       ==> ring_add (ring_of_integers k) (FST (y e))
                                    (SND (y e)) = x (g e)) /\
                  rh_view_holds_on (rh_view_center Tv) (rh_cell_sup U A)
                    (\e. FST (y e)) /\
                  rh_view_holds_on (rh_view_center Tv) (rh_cell_sup U B)
                    (\e. SND (y e)) /\
                  (!e. e IN rh_view_carrier Tv
                       ==> erh_width_le (ring_of_integers k) (FST (y e))
                                        (h + &1000 * lib_rlog Q)) /\
                  (!e. e IN rh_view_carrier Tv
                       ==> erh_width_le (ring_of_integers k) (SND (y e))
                                        (h + &1000 * lib_rlog Q)))
              kty lty`;;

(* ------------------------------------------------------------------------- *)
(* Splitting availability and the splitting theorem.                         *)
(* ------------------------------------------------------------------------- *)

let erh_fan_splitting = new_definition
 `erh_fan_splitting (k:A ring) (Q:real) (kty:K->bool) (lty:L->bool) <=>
    (!n fx fy cut.
        rh_fan n fx fy cut /\ &n <= Q
        ==> ?wall:rh_fan_bin->real^2->bool.
              (!i. i IN rh_fan_bins n ==> rh_cell (wall i)) /\
              (!i P. i IN rh_fan_bins n /\
                     ~(P IN rh_fan_inside n fx fy cut i)
                     ==> Q * norm P <= rh_pl_fun (rh_cell_support (wall i)) P) /\
              (!(S:(real^2)view) (U:real^2->bool) (x:idx->A) (h:real).
                  rh_birth_state S /\ rh_cell U /\ &0 <= h /\ h <= Q /\
                  (!e. e IN rh_view_carrier S
                       ==> erh_width_le (ring_of_integers k) (x e) h) /\
                  rh_view_holds_on (rh_view_center S) U x
                  ==> rh_birth_can S (&1 / Q)
                        (\(Tv:(real^2)view) (g:idx->idx)
                          (y:idx->rh_fan_bin->A).
                            (!e. e IN rh_view_carrier Tv
                                 ==> ring_sum (ring_of_integers k)
                                       (rh_fan_bins n) (y e) = x (g e)) /\
                            (!i. i IN rh_fan_bins n
                                 ==> rh_view_holds_on (rh_view_center Tv)
                                       (rh_cell_sup U (wall i))
                                       (\e. y e i)) /\
                            (!e i. e IN rh_view_carrier Tv /\
                                   i IN rh_fan_bins n
                                   ==> erh_width_le (ring_of_integers k)
                                         (y e i)
                                         (h + &10000 * lib_rlog Q pow 2)))
                        kty lty)) /\
    erh_fan_binary k Q (rh_cell_seg (vector[&3 * Q pow 10; --(Q pow 210)]))
                       (rh_cell_seg (vector[&3 * Q pow 10; Q pow 210]))
                       kty lty`;;
