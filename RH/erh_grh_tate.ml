(* ========================================================================= *)
(* The reciprocal Gamma factor in the continuation data of the trivial       *)
(* character, for the strong form of ERH.                                    *)
(*                                                                           *)
(* ERH_TATE_POLAR_TRIVIAL_DATA (RH/erh_tate_polar.ml) gives an entire        *)
(* h = Q Zt with h(s) / (s - 1) the Euler product of the trivial character   *)
(* for Re s > 1, Q nonzero on Re s > 0 and cv Zt(1 - s) = cw(s) Zt(s). The   *)
(* Q that is built there is                                                  *)
(*                                                                           *)
(*   Q s = inv(c0 G s) / s   (s <> 0),  G = erh_tate_arch_gamma k {},        *)
(*                                                                           *)
(* c0 > 0 the constant of the Euler product, but that statement does not     *)
(* say so. This file states the theorem with that formula in the             *)
(* conclusion:                                                               *)
(*                                                                           *)
(*   ERH_GRH_TATE_TRIVIAL_DATA ERH_TATE_POLAR_TRIVIAL_DATA plus a c0 with    *)
(*       &0 < c0 and !s. ~(s = Cx(&0)) ==>                                   *)
(*       Q s = inv(Cx c0 erh_tate_arch_gamma k {} s) / s.                    *)
(*                                                                           *)
(* It is a part of the form ERH_TATE_POLAR_TRIVIAL_DATA_ENTIRE of            *)
(* RH/erh_tate_polar.ml, which says in addition that Q and Zt are entire.    *)
(* Products are written as juxtaposition in the comments.                    *)
(*                                                                           *)
(* Used in RH/grh_strong_erh.ml (the zeros of the continuation on            *)
(* Re s <= 0 are those of the Gamma factor).                                 *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

type_invention_error := false;;
needs "RH/erh_tate_polar.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The continuation data of the trivial character                            *)
(* (ERH_TATE_POLAR_TRIVIAL_DATA with c0 and the formula for Q; a part of     *)
(* ERH_TATE_POLAR_TRIVIAL_DATA_ENTIRE).                                      *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_TATE_TRIVIAL_DATA = prove
 (`!k:A ring.
        number_field k
        ==> ?(h:complex->complex) (Q:complex->complex) (Zt:complex->complex)
             (cv:complex) (cw:complex->complex) (c0:real).
              h holomorphic_on (:complex) /\
              (!s. h s = Q s * Zt s) /\
              ~(h(Cx(&1)) = Cx(&0)) /\
              (!s. &0 < Re s ==> ~(Q s = Cx(&0))) /\
              &0 < c0 /\
              (!s. ~(s = Cx(&0))
                   ==> Q s = inv(Cx c0 * erh_tate_arch_gamma k {} s) / s) /\
              (!s. &1 < Re s
                   ==> ((\P. inv(erh_hecke_euler_den k (\x. Cx(&1)) P s))
                        family_products (h s / (s - Cx(&1))))
                       (tr_arith_fin_place k)) /\
              ~(cv = Cx(&0)) /\
              (!s. cv * Zt(Cx(&1) - s) = cw s * Zt s)`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP ERH_TATE_POLAR_TRIVIAL_DATA_ENTIRE) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;
