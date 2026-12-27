(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): reduction identities.               *)
(*                                                                           *)
(* beal_klein_geo_data (the physical invariants (K,h,T) as a polynomial map) *)
(* and the homogeneity BEAL_KLEIN_GEO_K_SCALE, _H_SCALE, _T_SCALE (degrees   *)
(* 4, 6, 14).                                                                *)
(*                                                                           *)
(* The statements on the common zeros of K, h, T in a residue field (a       *)
(* common zero with a zero coordinate is the zero vector; in characteristic  *)
(* 7 a common zero has z = 4 x) are BEAL_KLEIN_GEO_UNIT_COORDS and           *)
(* BEAL_KLEIN_GEO_LINE of Beal/beal_klein_geometry_val.ml, stated for a      *)
(* valuation subring V of the reals and its maximal ideal.                   *)
(*                                                                           *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_theory.ml";;
needs "Beal/beal_klein_geometry_chart.ml";;

prioritize_num();;
prioritize_real();;

(* The physical invariants as a polynomial map.                              *)

let beal_klein_geo_data = new_definition
 `beal_klein_geo_data (v:beal_klein_vec) = (beal_klein_phys_bigk
   v,beal_klein_phys_h v,beal_klein_phys_bigt v)`;;

let BEAL_KLEIN_GEO_K_SCALE = prove
 (`!s v. beal_klein_phys_bigk (beal_klein_vec_scale s v) = s pow 4 *
   beal_klein_phys_bigk v`,
  BEAL_KLEIN_PACK_TAC []);;

let BEAL_KLEIN_GEO_H_SCALE = prove
 (`!s v. beal_klein_phys_h (beal_klein_vec_scale s v) = s pow 6 *
   beal_klein_phys_h v`,
  BEAL_KLEIN_PACK_TAC []);;

let BEAL_KLEIN_GEO_T_SCALE = prove
 (`!s v. beal_klein_phys_bigt (beal_klein_vec_scale s v) = s pow 14 *
   beal_klein_phys_bigt v`,
  BEAL_KLEIN_PACK_TAC []);;

(* The same for the triple.                                                  *)

let BEAL_KLEIN_GEO_DATA_SCALE = prove
 (`!s v. beal_klein_geo_data (beal_klein_vec_scale s v) =
         (s pow 4 * beal_klein_phys_bigk v,s pow 6 * beal_klein_phys_h v,s pow
           14 * beal_klein_phys_bigt v)`,
  REWRITE_TAC[beal_klein_geo_data; BEAL_KLEIN_GEO_K_SCALE;
    BEAL_KLEIN_GEO_H_SCALE;
              BEAL_KLEIN_GEO_T_SCALE]);;
