(* ========================================================================= *)
(* High seed and sector data, part of the interface between the pulse and    *)
(* the high-digit upgrade (the definition of a seed and the section The      *)
(* angular clock of the ERH paper).                                          *)
(*                                                                           *)
(* Encoding. A clock sector (lo, hi with lo < hi) is a pair of reals         *)
(* sec = (lo,hi), so lo and hi are FST sec and SND sec, with the predicate   *)
(* rh_clock_sector sec for lo < hi. That P lies in the interior of the       *)
(* sector and that M bounds the sector are rh_clock_sector_interior sec P    *)
(* and rh_clock_sector_m_bound sec M (the coordinates of P are P$1, P$2;     *)
(* membership in an interval is a pair of inequalities). A clock triple is   *)
(* the conjunction rh_clock_triple q M Ix Iy Iw: first the validity of the   *)
(* three sectors, then the bound M for each of them, the gap between Ix      *)
(* and Iy, the widths of Ix and Iy, and the position of the points of Iw     *)
(* relative to the gap.                                                      *)
(* Arithmetic priority: real (prioritize_real).                              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/vectors.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_clock_sector = new_definition
 `rh_clock_sector (sec:real#real) <=> FST sec < SND sec`;;

let rh_clock_sector_interior = new_definition
 `rh_clock_sector_interior (sec:real#real) (P:real^2) <=>
    &0 < P$1 /\ FST sec < P$2 / P$1 /\ P$2 / P$1 < SND sec`;;

let rh_clock_sector_m_bound = new_definition
 `rh_clock_sector_m_bound (sec:real#real) (M:real) <=>
    --M <= FST sec /\ SND sec <= M`;;

let rh_clock_triple = new_definition
 `rh_clock_triple (q:real) (M:real) (Ix:real#real) (Iy:real#real)
                  (Iw:real#real) <=>
    rh_clock_sector Ix /\ rh_clock_sector Iy /\ rh_clock_sector Iw /\
    rh_clock_sector_m_bound Ix M /\
    rh_clock_sector_m_bound Iy M /\
    rh_clock_sector_m_bound Iw M /\
    &1 / M <= FST Iy - SND Ix /\
    SND Ix - FST Ix <= (FST Iy - SND Ix) / q pow 2 /\
    SND Iy - FST Iy <= (FST Iy - SND Ix) / q pow 2 /\
    (!a. FST Iw <= a /\ a <= SND Iw
         ==> &1 - &2 / q <= (a - SND Ix) / (FST Iy - SND Ix) /\
             (a - SND Ix) / (FST Iy - SND Ix) <= &1 - &1 / (&2 * q))`;;
