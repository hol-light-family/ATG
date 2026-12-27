(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): chart expansions.                   *)
(*                                                                           *)
(* The vector (1, b z^3, z) and e = 1 + b + b^3 z^7 serve both in lifting    *)
(* the putative solution to physical space and in the local arguments for    *)
(* the canonical lattice Gamma. The treatment at 7 is uniform with the other *)
(* primes: rescale, with a cube root P of 7; the rescaled polynomials have a *)
(* unit Bezout identity along E = 0.                                         *)
(*                                                                           *)
(* The polynomials: H, S, J are beal_klein_geo_bigh, beal_klein_geo_bigs,    *)
(* beal_klein_geo_bigj; beal_klein_geo_hbar and beal_klein_geo_sbar are the  *)
(* rescaled H and S (the first through beal_klein_geo_cubic);                *)
(* beal_klein_geo_bezh and beal_klein_geo_bezs are the witnesses of the      *)
(* Bezout identity.                                                          *)
(* Theorems: BEAL_KLEIN_GEO_K_CHART, _H_CHART, _T_CHART (K, h, T of the      *)
(* physical model at the vector), _J_SQ, _H_RESCALE, _S_RESCALE,             *)
(* _BEZOUT_EXPLICIT.                                                         *)
(*                                                                           *)
(* The statements.                                                           *)
(* - The identities are stated over the reals. A statement in the residue    *)
(*   field of a valuation subring V of the reals is a congruence modulo the  *)
(*   maximal ideal of V (Beal/beal_klein_geometry_val.ml), and the           *)
(*   identities over the reals give those, since all coefficients are        *)
(*   integers.                                                               *)
(* - The Bezout identity is stated with its witnesses                        *)
(*   (BEAL_KLEIN_GEO_BEZOUT_EXPLICIT: beal_klein_geo_bezh P r and            *)
(*   beal_klein_geo_bezs P r).                                               *)
(* - In the polynomials a unary minus before a variable is written           *)
(*   -- &1 * ...                                                             *)
(*                                                                           *)
(* The identities are proved by REAL_RING after expanding the definitions.   *)
(*                                                                           *)
(* Inputs: Beal/beal_klein_theory.ml (the polynomials K, h, T of the         *)
(* physical model).                                                          *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 16 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_theory.ml";;
needs "Beal/beal_klein_linear.ml";;
needs "Beal/beal_klein_map.ml";;
needs "Beal/beal_klein_lattice.ml";;

prioritize_num();;
prioritize_real();;

let beal_klein_geo_bigh = new_definition
 `beal_klein_geo_bigh (b:real) (e:real) =
        b pow 3 + &8 * b pow 2 + &5 * b - &1 + e * (-- &2 * b pow 2 -
        &7 * b + &1) + b * e pow 2`;;

let beal_klein_geo_bigs = new_definition
 `beal_klein_geo_bigs (b:real) (e:real) =
        -- &1 * b pow 8 + &228 * b pow 7 - &42 * b pow 6 - &1736 * b pow 5
        - &3395 * b pow 4 - &3360 * b pow 3 - &1666 * b pow 2 - &236 * b -
        &1 + e * (&6 * b pow 7 - &854 * b pow 6 + &294 * b pow 5 +
        &4480 * b pow 4 + &6790 * b pow 3 + &4452 * b pow 2 + &756 * b +
        &2) + e pow 2 * (-- &15 * b pow 6 + &1154 * b pow 5 -
        &1059 * b pow 4 - &4818 * b pow 3 - &4324 * b pow 2 - &824 * b -
        &1) + e pow 3 * (&20 * b pow 5 - &618 * b pow 4 + &1366 * b pow 3
        + &2058 * b pow 2 + &322 * b) + e pow 4 * (-- &15 * b pow 4 +
        &50 * b pow 3 - &560 * b pow 2 - &18 * b) +
        e pow 5 * (&6 * b pow 3 + &40 * b pow 2) +
        e pow 6 * (-- &1 * b pow 2)`;;

let beal_klein_geo_bigj = new_definition
 `beal_klein_geo_bigj (b:real) =
        b pow 12 + &522 * b pow 11 - &8955 * b pow 10 - &37950 * b pow 9 -
        &70998 * b pow 8 - &131562 * b pow 7 - &253239 * b pow 6 -
        &316290 * b pow 5 - &218058 * b pow 4 - &80090 * b pow 3 -
        &14631 * b pow 2 - &510 * b + &1`;;

let beal_klein_geo_cubic = new_definition
 `beal_klein_geo_cubic (a:real) (b:real) (c:real) (r:real) =
        r pow 3 + a * r pow 2 + b * r + c`;;

(* Rescaled H under b = 2 + P^2 r, e = P^4 E: a monic cubic in r.            *)

let beal_klein_geo_hbar = new_definition
 `beal_klein_geo_hbar (P:real) (r:real) (E:real) =
        beal_klein_geo_cubic (&2 * P - &2 * E * P pow 2)
                 (P pow 2 - &15 * E + &7 * E pow 2 * P)
                 (&1 - &3 * E * P + &2 * E pow 2 * P pow 2) r`;;

let beal_klein_geo_sbar = new_definition
 `beal_klein_geo_sbar (P:real) (r:real) (E:real) =
        -- &1 * P pow 2 * r pow 8 + &336 * P pow 2 * r pow 5 -
        &42 * P pow 2 * r pow 2 + &434 * P * r pow 6 + &56 * P * r pow 3 -
        &7 * P + &212 * r pow 7 + &805 * r pow 4 - &84 * r +
        E * (-- &770 * P pow 2 * r pow 6 - &1610 * P pow 2 * r pow 3 +
        &42 * P pow 2 + &42 * P * r pow 7 - &6020 * P * r pow 4 +
        &308 * P * r - &9450 * r pow 5 - &504 * r pow 2) +
        E pow 2 * (&9581 * P pow 2 * r pow 4 - &416 * P pow 2 * r +
        &6818 * P * r pow 5 + &4296 * P * r pow 2 - &735 * r pow 6 +
        &30470 * r pow 3 - &785) + E pow 3 * (&980 * P pow 2 * r pow 5 -
        &2978 * P pow 2 * r pow 2 - &19446 * P * r pow 3 + &1508 * P -
        &20482 * r pow 4 + &6770 * r) +
        E pow 4 * (-- &3430 * P pow 2 * r pow 3 - &2116 * P pow 2 -
        &5145 * P * r pow 4 - &14966 * P * r - &30380 * r pow 2) +
        E pow 5 * (&11368 * P pow 2 * r + &26068 * P * r pow 2 +
        &14406 * r pow 3 + &10192) +
        E pow 6 * (-- &2401 * P pow 2 * r pow 2 - &1372 * P - &9604 * r)`;;

let beal_klein_geo_bezh = new_definition
 `beal_klein_geo_bezh (P:real) (r:real) =
        &444 * P pow 2 * r pow 7 - &79563 * P pow 2 * r pow 4 +
        &9120 * P pow 2 * r - &148606 * P * r pow 5 + &20942 * P * r pow 2
        - &95563 * r pow 6 - &90861 * r pow 3 + &6077`;;

let beal_klein_geo_bezs = new_definition
 `beal_klein_geo_bezs (P:real) (r:real) =
        &124 * P pow 2 + &683 * P * r + &444 * r pow 2`;;

let BEAL_KLEIN_GEO_CHART_DEFS =
 [beal_klein_geo_bigh; beal_klein_geo_bigs; beal_klein_geo_bigj;
   beal_klein_geo_cubic; beal_klein_geo_hbar; beal_klein_geo_sbar;
     beal_klein_geo_bezh; beal_klein_geo_bezs];;

let BEAL_KLEIN_GEO_K_CHART = prove
 (`!b z. beal_klein_phys_bigk (&1,b * z pow 3,z) = z pow 3 * (&1 + b + b pow 3
   * z pow 7)`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_GEO_CHART_DEFS);;

let BEAL_KLEIN_GEO_H_CHART = prove
 (`!b z. b pow 2 * beal_klein_phys_h (&1,b * z pow 3,z) =
         --z * beal_klein_geo_bigh b (&1 + b + b pow 3 * z pow 7)`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_GEO_CHART_DEFS);;

let BEAL_KLEIN_GEO_T_CHART = prove
 (`!b z. b pow 6 * beal_klein_phys_bigt (&1,b * z pow 3,z) =
         beal_klein_geo_bigs b (&1 + b + b pow 3 * z pow 7)`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_GEO_CHART_DEFS);;

let BEAL_KLEIN_GEO_J_SQ = prove
 (`!b. beal_klein_geo_bigj b pow 2 =
       &12 pow 3 * b * (b + &1) * beal_klein_geo_bigh b (&0) pow 7 -
         beal_klein_geo_bigs b (&0) pow 3`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_GEO_CHART_DEFS);;

let BEAL_KLEIN_GEO_H_RESCALE = prove
 (`!P r E. P pow 3 = &7
           ==> beal_klein_geo_bigh (&2 + P pow 2 * r) (P pow 4 * E) =
               P pow 6 * beal_klein_geo_hbar P r E`,
  REWRITE_TAC BEAL_KLEIN_GEO_CHART_DEFS THEN CONV_TAC REAL_RING);;

let BEAL_KLEIN_GEO_S_RESCALE = prove
 (`!P r E. P pow 3 = &7
           ==> beal_klein_geo_bigs (&2 + P pow 2 * r) (P pow 4 * E) =
               P pow 14 * beal_klein_geo_sbar P r E`,
  REWRITE_TAC BEAL_KLEIN_GEO_CHART_DEFS THEN CONV_TAC REAL_RING);;

(* The Bezout identity, with the witnesses.                                  *)

let BEAL_KLEIN_GEO_BEZOUT_EXPLICIT = prove
 (`!P r. P pow 3 = &7
         ==> beal_klein_geo_bezh P r * beal_klein_geo_hbar P r (&0) +
           beal_klein_geo_bezs P r * beal_klein_geo_sbar P r (&0) =
             &1`,
  REWRITE_TAC BEAL_KLEIN_GEO_CHART_DEFS THEN CONV_TAC REAL_RING);;
