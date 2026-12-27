(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): lattice and geometry for the Klein  *)
(* argument: the five geometry laws.                                         *)
(*                                                                           *)
(* The geometry laws are five theorems (a file that cites one of them needs  *)
(* this file, which loads the others):                                       *)
(*   BEAL_KLEIN_GEO_LIFT (Beal/beal_klein_geometry_lift.ml: the intermediate *)
(*     value construction, with the chart of                                 *)
(*     Beal/beal_klein_geometry_chart.ml);                                   *)
(*   BEAL_KLEIN_GEO_SHORT, proved here from BEAL_KLEIN_HERMITE               *)
(*     (Beal/beal_klein_real_geometry.ml: short vectors using only oriented  *)
(*     basis changes), with det L = delta for a lattice of volume one and    *)
(*     the upper bound |q| <= 0.114 |x|^4 of the physical laws               *)
(*     (BEAL_KLEIN_PHYS_UPPER);                                              *)
(*   BEAL_KLEIN_GEO_GOOD (Beal/beal_klein_geometry_canonical.ml: the         *)
(*     canonical lattice lemma, by the valuation subrings of the reals:      *)
(*     Beal/beal_klein_geometry_val.ml,                                      *)
(*     Beal/beal_klein_geometry_val_integer.ml,                              *)
(*     Beal/beal_klein_geometry_local_bound.ml, with the explicit Bezout     *)
(*     identity in the chart, uniformly at all primes including 7 by         *)
(*     rescaling by a cube root of 7);                                       *)
(*   BEAL_KLEIN_GEO_OBSTRUCTION and BEAL_KLEIN_GEO_COORDS                    *)
(*     (Beal/beal_klein_geometry_saturation.ml: the consequences of the      *)
(*     saturation test modulo p).                                            *)
(*                                                                           *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_theory.ml";;
needs "Beal/beal_klein_lattice.ml";;
needs "Beal/beal_klein_real_geometry.ml";;
needs "Beal/beal_klein_geometry_lift.ml";;
needs "Beal/beal_klein_geometry_canonical.ml";;
needs "Beal/beal_klein_geometry_saturation.ml";;
needs "Beal/beal_klein_physical.ml";;

prioritize_num();;
prioritize_real();;

(* The geometry law on short vectors, from BEAL_KLEIN_HERMITE and            *)
(* BEAL_KLEIN_PHYS_UPPER.                                                    *)

let BEAL_KLEIN_GEO_SHORT = prove
 (`!L. beal_klein_mat_vol L = &1
         ==> ?a b c:beal_klein_ivec.
                beal_klein_imat_det (a,b,c) = &1 /\
                beal_klein_vec_sq
                 (beal_klein_mat_mulvec L (beal_klein_ivec_cast a)) <=
                &772 / &100 /\
                (&1 <= abs(beal_klein_phys_q
                            (beal_klein_mat_mulvec L
                              (beal_klein_ivec_cast a)))
                 ==> beal_klein_vec_sq
                      (beal_klein_mat_mulvec L (beal_klein_ivec_cast b)) <=
                     &772 / &100)`,
  ASM_SMT_TAC[BEAL_KLEIN_HERMITE; BEAL_KLEIN_MAT_DET_OF_VOL;
    BEAL_KLEIN_DELTA_SQ; BEAL_KLEIN_PHYS_UPPER]);;
