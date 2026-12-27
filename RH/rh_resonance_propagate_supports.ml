(* ========================================================================= *)
(* Holdings over a cell supply the depth given by its support function,      *)
(* after any probe stack: the depth model of every batch of a tariff         *)
(* supports the view (RH_PROBES_TARIFF_SUPPORTS).                            *)
(*                                                                           *)
(* Encoding: a tariff is the data (dr, di, dh, cost) with                    *)
(* rh_probes_tariff q V dr di dh cost (RH/rh_reflection_probes_tariff.ml,    *)
(* polymorphic in the algebra type A); the depth model of a batch X is       *)
(* (dr X, di X, dh X), the batch being an element of                         *)
(* rh_probes_batch q (rh_view_carrier V); that it supports V is              *)
(* rh_probes_depth_supports q (di X) (dh X) V                                *)
(* (RH/rh_resonance_propagate_seed_depth.ml).                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_propagate_seed_depth.ml";;
needs "RH/rh_reflection_probes_tariff.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PROBES_TARIFF_SUPPORTS = prove
 (`!q (V:(real^2)view) (dr:(((idx->int)#pl)->bool)->A ring) di dh cost X.
        rh_probes_tariff q V dr di dh cost /\
        X IN rh_probes_batch q (rh_view_carrier V)
        ==> rh_probes_depth_supports q (di X) (dh X) V`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_probes_tariff] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_probes_depth_supports] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:idx`,`:E`; `:real^2`,`:I`]
             RH_PROBES_DEPTH_COVER_FINSET) THEN
  MAP_EVERY EXISTS_TAC
   [`q:num`; `rh_view_carrier (V:(real^2)view)`;
  `(dr:(((idx->int)#pl)->bool)->A ring) X`;
  `(di:(((idx->int)#pl)->bool)->(idx->int)->A) X`;
  `rh_cell_vertices (K:real^2->bool)`;
  `\(a:real^2) (P:real^2). a dot P`] THEN
  ASM_SIMP_TAC[RH_CELL_FINITE_VERTICES] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; rh_probes_depth];
  ASM_SMT_TAC[rh_view_holds_on; RH_CELL_VERTICES_SUBSET];
  ASM_SMT_TAC[RH_CELL_SUPPORT_APPLY_LEMMA; SUP_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
              RH_CELL_FINITE_VERTICES; RH_CELL_VERTICES_NONEMPTY; IN_IMAGE]]);;
