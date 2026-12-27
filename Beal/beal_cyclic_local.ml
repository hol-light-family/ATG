(* ========================================================================= *)
(* Beal's conjecture, the bridge: the local predicate of the cyclic height   *)
(* inequality (the estimates that a point t of the cover may claim at a      *)
(* prime, with the gain they give).                                          *)
(*                                                                           *)
(* The constants (representation: Beal/beal_cyclic_jets.ml).                 *)
(* - beal_cyclic_shape_wild s p, _vd s p, _vf s p short, _depth s p short m: *)
(*   real numbers, with p:num and short:bool (the value of the               *)
(*   discriminating integer n, of the determinant, of the content of a flag  *)
(*   row; the depth in flag coordinates).                                    *)
(* - beal_cyclic_shape_eps short: 1 or -1 as a complex number (the active    *)
(*   sign).                                                                  *)
(* - beal_cyclic_shape_score q sg c d: the weight estimate per unit in the   *)
(*   jet parameters c, d.                                                    *)
(* - beal_cyclic_shape_local s p f q x gain, for an algebraic number x and   *)
(*   an absolute value f above p: the predicate. It is the disjunction of    *)
(*   three cases (inactive, active, light), whose parameters (m, dl;         *)
(*   short, m, c, d; short, m) are existentially quantified. The             *)
(*   introduction rules are BEAL_CYCLIC_SHAPE_LOCAL_INACTIVE, _ACTIVE,       *)
(*   _LIGHT.                                                                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - p is a natural number; that it is prime is part of beal_pabs p f        *)
(*   wherever the predicate is used.                                         *)
(* - The square root of a negative number is --sqrt(--x) in HOL Light. In    *)
(*   the score the arguments of sqrt are q (with 1 < q wherever it is used)  *)
(*   and d (2 c - d), which is >= 0 under the conditions 0 <= d <= c of the  *)
(*   active case, the only place where the predicate uses the score; so no   *)
(*   square root of a negative number is taken there.                        *)
(*                                                                           *)
(* Priority: num (real and complex quantities are annotated).                *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_cyclic_cover.ml";;
needs "Beal/beal_cyclic_jets.ml";;

prioritize_real();;
prioritize_num();;

(* Value of the discriminating integer n. *)

let beal_cyclic_shape_wild = new_definition
 `beal_cyclic_shape_wild (s:beal_cyclic_shape) (p:num) =
        if p = beal_cyclic_shape_n s then &1 else &0`;;

(* Value of the determinant. *)

let beal_cyclic_shape_vd = define
 `beal_cyclic_shape_vd beal_cyclic_square (p:num) =
        beal_cyclic_shape_wild beal_cyclic_square p /\
  beal_cyclic_shape_vd beal_cyclic_hex p =
        beal_cyclic_shape_wild beal_cyclic_hex p / &2`;;

(* Value of the content of a flag row. *)

let beal_cyclic_shape_vf = new_definition
 `beal_cyclic_shape_vf (s:beal_cyclic_shape) (p:num) (short:bool) =
        if short then beal_cyclic_shape_vd s p
        else if s = beal_cyclic_square then beal_cyclic_shape_vd s p / &2
        else &0`;;

(* Depth in flag coordinates. *)

let beal_cyclic_shape_depth = new_definition
 `beal_cyclic_shape_depth (s:beal_cyclic_shape) (p:num) (short:bool)
                          (m:real) =
        m - beal_cyclic_shape_wild s p + beal_cyclic_shape_vd s p -
        &2 * beal_cyclic_shape_vf s p short`;;

(* Active sign: short flags near +1. *)

let beal_cyclic_shape_eps = new_definition
 `beal_cyclic_shape_eps (short:bool) =
        if short then Cx(&1) else --Cx(&1)`;;

(* Weight estimate per unit in the jet parameters c, d. *)

let beal_cyclic_shape_score = new_definition
 `beal_cyclic_shape_score (q:real) (sg:real) (c:real) (d:real) =
        &2 * (exp(--sg / &2) * sqrt q * sqrt(d * (&2 * c - d)) - c) /
        (q - &1)`;;

(* Local estimates available in the cyclic height inequality. *)

let beal_cyclic_shape_local = new_definition
 `beal_cyclic_shape_local (s:beal_cyclic_shape) (p:num) (f:complex->real)
                          (q:real) (x:complex) (gain:real) <=>
        (?m dl. beal_jexact p f x m (m - dl) /\ &0 <= dl /\
                gain <= min (--(beal_cyclic_shape_vd s p))
                            (beal_cyclic_shape_vd s p -
                             beal_cyclic_shape_wild s p - dl +
                             abs m / &(beal_cyclic_shape_n s))) \/
        (?short m c d.
                beal_jbound p f (x - beal_cyclic_shape_eps short)
                            m (m - &1) /\
                beal_cyclic_shape_vd s p <
                m - beal_cyclic_shape_wild s p /\
                c <= beal_cyclic_shape_depth s p short m /\
                d <= beal_cyclic_shape_depth s p short m - &1 /\
                &0 <= d /\ d <= c /\
                gain <= &2 * beal_cyclic_shape_vf s p short +
                        beal_cyclic_shape_score q
                          (beal_cyclic_shape_weight_log s short) c d) \/
        (?short m.
                beal_jbound p f (x - beal_cyclic_shape_eps short)
                            m (m - &1) /\
                beal_cyclic_shape_vd s p <
                m - beal_cyclic_shape_wild s p /\
                gain <= &2 * beal_cyclic_shape_vf s p short +
                        min (&0)
                            (beal_cyclic_shape_depth s p short m - &1))`;;

(* The three cases as introduction rules (inactive, active, light). Proved   *)
(* here from the definition.                                                 *)

let BEAL_CYCLIC_SHAPE_LOCAL_INACTIVE = prove
 (`!s p f q x gain m dl.
        beal_jexact p f x m (m - dl) /\ &0 <= dl /\
        gain <= min (--(beal_cyclic_shape_vd s p))
                    (beal_cyclic_shape_vd s p -
                     beal_cyclic_shape_wild s p - dl +
                     abs m / &(beal_cyclic_shape_n s))
        ==> beal_cyclic_shape_local s p f q x gain`,
  ASM_SMT_TAC[beal_cyclic_shape_local]);;

let BEAL_CYCLIC_SHAPE_LOCAL_ACTIVE = prove
 (`!s p f q x gain short m c d.
        beal_jbound p f (x - beal_cyclic_shape_eps short) m (m - &1) /\
        beal_cyclic_shape_vd s p < m - beal_cyclic_shape_wild s p /\
        c <= beal_cyclic_shape_depth s p short m /\
        d <= beal_cyclic_shape_depth s p short m - &1 /\
        &0 <= d /\ d <= c /\
        gain <= &2 * beal_cyclic_shape_vf s p short +
                beal_cyclic_shape_score q
                  (beal_cyclic_shape_weight_log s short) c d
        ==> beal_cyclic_shape_local s p f q x gain`,
  ASM_SMT_TAC[beal_cyclic_shape_local]);;

let BEAL_CYCLIC_SHAPE_LOCAL_LIGHT = prove
 (`!s p f q x gain short m.
        beal_jbound p f (x - beal_cyclic_shape_eps short) m (m - &1) /\
        beal_cyclic_shape_vd s p < m - beal_cyclic_shape_wild s p /\
        gain <= &2 * beal_cyclic_shape_vf s p short +
                min (&0) (beal_cyclic_shape_depth s p short m - &1)
        ==> beal_cyclic_shape_local s p f q x gain`,
  ASM_SMT_TAC[beal_cyclic_shape_local]);;
