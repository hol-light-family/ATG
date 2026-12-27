(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the frame formulas of the physical  *)
(* model. The file is a computation.                                         *)
(*                                                                           *)
(* These are polynomial identities in the coordinates x, y, z of the vector  *)
(* (and r, s for the main basis), with sqrt 108 as a symbol of square 108:   *)
(*   BEAL_KLEIN_PHYS_SYZYGY     j^2 = rhs(q,h,t): degree 42, 136 terms       *)
(*   BEAL_KLEIN_PHYS_HOM        the weights 4, 6, 14, 21 of q, h, t, j       *)
(*   BEAL_KLEIN_PHYS_MAINVOL    the volume of the basis (v, k, r w + s l)    *)
(*   BEAL_KLEIN_PHYS_SIDEVOL    the volume of the basis (v, w, l)            *)
(*   BEAL_KLEIN_PHYS_MAINMODEL  the 15 entries of the tensor in the main     *)
(*                              basis: degree up to 44 in x, y, z and 4 in   *)
(*                              r, s, up to 564 terms                        *)
(*   BEAL_KLEIN_PHYS_SIDEMODEL  the 15 entries in the side basis: degree up  *)
(*                              to 44, up to 147 terms                       *)
(* Each identity is proved by BEAL_KLEIN_PACK_TAC: expand the definitions,   *)
(* replace delta by a variable d with d^2 = 108, and call REAL_RING on each  *)
(* scalar equation. No special normalizer is needed.                         *)
(*                                                                           *)
(* These proofs also check the 33 frame polynomials of                       *)
(* Beal/beal_klein_frame.ml and the formulas of                              *)
(* Beal/beal_klein_definitions.ml and Beal/beal_klein_theory.ml against each *)
(* other: a wrong coefficient would make one of them fail.                   *)
(*                                                                           *)
(* The six theorems are six of the twelve physical laws                      *)
(* (Beal/beal_klein_physical.ml).                                            *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_theory.ml";;
needs "Beal/beal_klein_lattice.ml";;

prioritize_num();;
prioritize_real();;

let BEAL_KLEIN_PHYS_SYZYGY = prove
 (`!v. beal_klein_phys_j v pow 2 =
       beal_klein_invdata_rhs (beal_klein_phys_q v) (beal_klein_phys_h v)
                              (beal_klein_phys_t v)`,
  BEAL_KLEIN_PACK_TAC []);;

let BEAL_KLEIN_PHYS_HOM = prove
 (`!s v. beal_klein_phys_invs (beal_klein_vec_scale s v) =
         (s pow 4 * beal_klein_phys_q v,s pow 6 * beal_klein_phys_h v,
          s pow 14 * beal_klein_phys_t v,s pow 21 * beal_klein_phys_j v)`,
  BEAL_KLEIN_PACK_TAC []);;

let BEAL_KLEIN_PHYS_MAINVOL = prove
 (`!v r s. beal_klein_mat_vol (beal_klein_phys_mainbasis v r s) =
           r * beal_klein_invdata_m (beal_klein_phys_invs v) +
           s * beal_klein_phys_j v`,
  BEAL_KLEIN_PACK_TAC []);;

let BEAL_KLEIN_PHYS_SIDEVOL = prove
 (`!v. beal_klein_mat_vol (beal_klein_phys_sidebasis v) =
       beal_klein_invdata_n (beal_klein_phys_invs v)`,
  BEAL_KLEIN_PACK_TAC []);;

let BEAL_KLEIN_PHYS_MAINMODEL = prove
 (`!v r s. beal_klein_model (beal_klein_phys_mainbasis v r s) (&1)
            (beal_klein_invdata_mainform (beal_klein_phys_invs v) r s)`,
  BEAL_KLEIN_PACK_TAC []);;

let BEAL_KLEIN_PHYS_SIDEMODEL = prove
 (`!v. beal_klein_model (beal_klein_phys_sidebasis v) (&1)
        (beal_klein_invdata_sideform (beal_klein_phys_invs v))`,
  BEAL_KLEIN_PACK_TAC []);;
