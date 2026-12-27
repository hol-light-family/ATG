(* ========================================================================= *)
(* Proof of the sector calculus: the laws hold for every field, absolute     *)
(* value and plane price. This is the graded law, RH_GRADED_LAW.             *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_law.ml).                                  *)
(*  - RH_GRADED_LAW states rh_graded_laws k v P for every field k:A ring,    *)
(*    absolute value v and plane price P (rh_plane_price k v P). The         *)
(*    theorems that use the laws cite it at the type of their field          *)
(*    (INST_TYPE, ISPECL); none has a hypothesis for it.                     *)
(*  - The conjuncts of rh_graded_laws come, in their order, from             *)
(*    RH_GRADED_PRESSURE_PROD (RH/rh_pressure_sector_product.ml),            *)
(*    RH_GRADED_PRESSURE_FINITE, _REINDEX, _LABEL, _FACE                     *)
(*    (RH/rh_pressure_sector_presentation.ml),                               *)
(*    RH_GRADED_PRESSURE_DIAGONAL (RH/rh_pressure_sector_diagonal.ml),       *)
(*    RH_GRADED_PRESSURE_KERNEL (RH/rh_pressure_sector_kernel.ml),           *)
(*    RH_GRADED_TRANSFORM_PRESSURE (RH/rh_pressure_sector_comparison.ml),    *)
(*    RH_GRADED_PRESSURE_CONVEX, _TRANSLATE                                  *)
(*    (RH/rh_pressure_sector_placement.ml) and RH_GRADED_PRESSURE_WIRE       *)
(*    (RH/rh_pressure_sector_wire.ml).                                       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_law.ml";;
needs "RH/rh_pressure_sector_product.ml";;
needs "RH/rh_pressure_sector_presentation.ml";;
needs "RH/rh_pressure_sector_diagonal.ml";;
needs "RH/rh_pressure_sector_comparison.ml";;
needs "RH/rh_pressure_sector_kernel.ml";;
needs "RH/rh_pressure_sector_placement.ml";;
needs "RH/rh_pressure_sector_wire.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_GRADED_LAW = prove
 (`!(k:A ring) v P. rh_plane_price k v P ==> rh_graded_laws k v P`,
  REWRITE_TAC[rh_graded_laws] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_GRADED_PRESSURE_PROD];
    ASM_SIMP_TAC[RH_GRADED_PRESSURE_FINITE];
    ASM_SMT_TAC[RH_GRADED_PRESSURE_REINDEX];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_GRADED_PRESSURE_LABEL];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_GRADED_PRESSURE_FACE];
    ASM_SMT_TAC[RH_GRADED_PRESSURE_DIAGONAL];
    ASM_SMT_TAC[RH_GRADED_PRESSURE_KERNEL];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_GRADED_TRANSFORM_PRESSURE THEN
    MAP_EVERY EXISTS_TAC [`v:A->real`;
                          `RhGradedTransform (Rs:A->bool) f B s Qs g U`] THEN
    ASM_REWRITE_TAC[rh_graded_transform; rh_graded_transform_rs;
                    rh_graded_transform_f; rh_graded_transform_b;
                    rh_graded_transform_s; rh_graded_transform_q;
                    rh_graded_transform_g; rh_graded_transform_u];
    ASM_SMT_TAC[RH_GRADED_PRESSURE_CONVEX];
    ASM_SMT_TAC[RH_GRADED_PRESSURE_TRANSLATE];
    ASM_SMT_TAC[RH_GRADED_PRESSURE_WIRE]]);;
