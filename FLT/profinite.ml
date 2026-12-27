(* ========================================================================= *)
(* Topological and profinite groups (NSW I.1, pp. 3-6; Serre, Galois         *)
(* Cohomology, I.1.1; Milne, ADT, I.0). G/U is finite for U open normal in a *)
(* profinite group (PROFINITE_GROUP_FINITE_INDEX). The                       *)
(* definitions (topological_group, profinite_group) and the other theorems   *)
(* are in Multivariate/profinite_groups.ml and Multivariate/metric.ml.       *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 8 theorems of this file are kept.    *)

needs "Multivariate/metric.ml";;
needs "Library/grouptheory.ml";;
needs "Multivariate/profinite_groups.ml";;

(* ------------------------------------------------------------------------- *)
(* Topological groups. Multiplication is continuous on prod_topology top     *)
(* top, with the pair split by FST and SND, and inversion is continuous.     *)
(* ------------------------------------------------------------------------- *)

(* A group isomorphism that is the identity map transfers topological groups *)
(* (TOPOLOGICAL_GROUP_ISOMORPHISM_I), so that the unit groups of products    *)
(* and restricted products can be replaced by products and restricted        *)
(* products of unit groups.                                                  *)
let TOPOLOGICAL_GROUP_ISOMORPHISM_I = prove
 (`!G H (top:A topology).
        group_isomorphism(G,H) I
        ==> (topological_group G top <=> topological_group H top)`,
  ASM_SMT_TAC[GROUP_ISOMORPHISM; IMAGE_I;
    GROUP_HOMOMORPHISM_INV; I_THM; GROUP_HOMOMORPHISM_MUL; topological_group;
    CONTINUOUS_MAP_EQ; TOPSPACE_PROD_TOPOLOGY; IN_CROSS]);;

(* ------------------------------------------------------------------------- *)
(* Profinite groups (NSW (1.1.3) and (1.1.4), pp. 5-6; Serre, Galois         *)
(* Cohomology, I.1.1, Proposition 0). The base condition is taken as the     *)
(* definition: every open set containing 1 contains an open normal subgroup. *)
(* Compactness bounds the index of an open subgroup, since its cosets form a *)
(* disjoint open cover: any finite subcover must contain all of them.        *)
(* ------------------------------------------------------------------------- *)

let PROFINITE_GROUP_FINITE_INDEX = prove
 (`!G (top:K topology) h.
        profinite_group G top /\ h subgroup_of G /\ open_in top h
        ==> FINITE(group_cosets G h)`,
  ASM_SIMP_TAC[profinite_group; COMPACT_TOPOLOGICAL_GROUP_FINITE_INDEX]);;
