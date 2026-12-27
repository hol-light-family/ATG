(* ========================================================================= *)
(* The units of a completion of a number field as a module over the          *)
(* decomposition group.                                                      *)
(*                                                                           *)
(* For a number field l and a nonzero prime W of l, the units of the         *)
(* completion of l at W are a module over the decomposition group of W       *)
(* (GROUP_MODULE_DECOMPOSITION_COMPLETION_UNITS).                            *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)

let idele_local_maps_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/sidele_cohomology.ml";;
type_invention_error := idele_local_maps_saved_tie;;

let idele_local_maps_saved_interface = !the_interface;;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The units of a completion as a module over the decomposition group.       *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_DECOMPOSITION_COMPLETION_UNITS = prove
 (`!k l (h:A->B) W.
        number_field l /\ prime_ideal (ring_of_integers l) W /\ ~(W = {ring_0
            l})
        ==> group_module integer_ring (decomposition_group(k,l) h W)
             (unit_group (fraction_ring(adic_completion_ring (ring_of_integers
                 (l:B ring)) W)),\n x. group_zpow (unit_group
                 (fraction_ring(adic_completion_ring (ring_of_integers (l:B
                 ring)) W))) x n)
             (\f y. adic_completion_field_hom
                     (ring_of_integers l,ring_of_integers l) f W W y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(decomposition_group(k,l) (h:A->B) W)
        ==> ring_isomorphism(ring_of_integers l,ring_of_integers l) f /\
            IMAGE f W = W /\
            ring_isomorphism((fraction_ring(adic_completion_ring
                (ring_of_integers (l:B ring))
                W)),(fraction_ring(adic_completion_ring (ring_of_integers (l:B
                ring)) W)))
             (adic_completion_field_hom
               (ring_of_integers l,ring_of_integers l) f W W)`
  (LABEL_TAC "iso") THENL
   [GEN_TAC THEN REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[ring_automorphism;
     GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM; ADIC_COMPLETION_FIELD_ISOMORPHISM;
       DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    ALL_TAC] THEN
  MATCH_MP_TAC (REWRITE_RULE[module_on; zmodule; group_div] GROUP_MODULE_UNIT_GROUP_ACTION) THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SMT_TAC[group_action; RING_HOMOMORPHISM_IN_CARRIER; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
    DECOMPOSITION_GROUP; ADIC_COMPLETION_FIELD_HOM_I; ADIC_COMPLETION_FIELD_HOM_COMPOSE;
      DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]);;

the_interface := idele_local_maps_saved_interface;;
type_invention_error := idele_local_maps_saved_tie;;
