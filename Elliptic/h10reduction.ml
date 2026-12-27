(* ========================================================================= *)
(* The language of the finite tests of the H10(Q) preprint (its Section 2).  *)
(*                                                                           *)
(* The OpenAI preprint "Hilbert's tenth problem over the rational numbers"   *)
(* (2026) reduces H10 over Z to H10 over Q. For a polynomial f in Z[X] it    *)
(* gives an effective list of rational constraints such that f has an        *)
(* integer zero iff every finite part of the list has a rational solution.   *)
(* This file has the terms in which the constraints are written (h10gt):     *)
(* root constants, ring operations, the coordinates of the points T_a and    *)
(* Skolem symbols (h10sym1, h10sym2); and the terms h10_num n of the natural *)
(* numbers.                                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 109 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/h10nonstd.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_h10reduction_iface = !the_interface;;
let ellport_h10reduction_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definitions: the test language.                                           *)
(* ------------------------------------------------------------------------- *)

(* Skolem symbols of the representation axiom at a precision K for a ring  *)
(* element A: u1, u2 (SyU 0, SyU 1), v, and for each of the thirteen       *)
(* contact values nu the prime element r, a square root B of 2 modulo r    *)
(* with B^2 - 2 = r W, and at each branch bt the indices h and j0. The     *)
(* binary symbols SyX nu bt k w give the w-th entry of the k-th membership *)
(* certificate of the local tests at a second element y.                   *)

let h10sym1_INDUCT,h10sym1_RECURSION = define_type
 "h10sym1 = SyU num | SyV | SyR num | SyB num | SyW num |
            SyH num bool | SyJ num bool";;

let h10sym2_INDUCT,h10sym2_RECURSION = define_type
 "h10sym2 = SyX num bool num num";;

(* Ground terms: the root constants a_j, ring operations, the six         *)
(* coordinate functions of T_t, and the Skolem symbols.                    *)

let h10gt_INDUCT,h10gt_RECURSION = define_type
 "h10gt = HConst num | HZero | HOne | HAdd h10gt h10gt | HNeg h10gt |
          HMul h10gt h10gt | HCoord num h10gt | HSk1 num h10sym1 h10gt |
          HSk2 num h10sym2 h10gt h10gt";;

(* The term of a natural number n.                                         *)

let h10_num = define
 `(h10_num 0 = HZero) /\
  (h10_num (SUC n) = HAdd (h10_num n) HOne)`;;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_h10reduction_iface;;
type_invention_error := ellport_h10reduction_tie;;
