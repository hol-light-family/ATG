(* ========================================================================= *)
(* The pointwise topology of the spectral points. Evaluations are            *)
(* continuous, maps into the points are continuous when their evaluations    *)
(* are, the points form a Hausdorff space and a closed set of the product    *)
(* topology, compact on finite nonempty site sets (each value lies between   *)
(* 0 and the tensor rank): RH_TENSOR_RATE_POINT_CONTINUOUS_EVAL,             *)
(* _POINT_CONTINUOUS_OF, _POINT_HAUSDORFF, _POINT_CLOSED, _POINT_COMPACT,    *)
(* _POINT_COMPACT_SPACE.                                                     *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_basic.ml): the space of the spectral      *)
(* points is rh_tensor_rate_point_topology k s (the restrictions of the      *)
(* points to the objects of s, a subspace of the product topology over the   *)
(* objects of s); its topspace is the set of the points in the product       *)
(* (RH_TENSOR_RATE_POINT_TOPSPACE). A continuous map into the points is a    *)
(* continuous_map from a topology on any type B with values in the           *)
(* topspace.                                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_tensor_rate_rank.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_TENSOR_RATE_POINT_CONTINUOUS_EVAL = prove
 (`!(k:A ring) (s:S->bool) (x:(S)layout#(idx->A)).
        continuous_map (rh_tensor_rate_point_topology k s,euclideanreal)
                       (\f:(S)layout#(idx->A)->real. f x)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `(x:(S)layout#(idx->A)) IN rh_tensor_rate_objs k s` THENL
   [REWRITE_TAC[rh_tensor_rate_point_topology] THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; CONTINUOUS_MAP_PRODUCT_PROJECTION];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\f:(S)layout#(idx->A)->real. (ARB:real)` THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; RH_TENSOR_RATE_POINT_TOPSPACE;
      RESTRICTION]]);;

let RH_TENSOR_RATE_POINT_CONTINUOUS_OF = prove
 (`!(k:A ring) (s:S->bool) (top:B topology) (f:B->(S)layout#(idx->A)->real).
        (!a. a IN topspace top ==> f a IN topspace (rh_tensor_rate_point_topology k s)) /\
        (!x. x IN rh_tensor_rate_objs k s
             ==> continuous_map (top,euclideanreal) (\a. f a x))
        ==> continuous_map (top,rh_tensor_rate_point_topology k s) f`,
  ASM_SIMP_TAC[rh_tensor_rate_point_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY;
    CONTINUOUS_MAP_COMPONENTWISE; RH_TENSOR_RATE_POINT_TOPSPACE; RESTRICTION_FIXPOINT; SUBSET;
    FORALL_IN_IMAGE; IN_ELIM_THM]);;

let RH_TENSOR_RATE_POINT_HAUSDORFF = prove
 (`!(k:A ring) (s:S->bool). hausdorff_space (rh_tensor_rate_point_topology k s)`,
  ASM_SMT_TAC[rh_tensor_rate_point_topology; HAUSDORFF_SPACE_SUBTOPOLOGY;
    HAUSDORFF_SPACE_PRODUCT_TOPOLOGY; HAUSDORFF_SPACE_EUCLIDEANREAL]);;

let RH_TENSOR_RATE_POINT_CLOSED = prove
 (`!(k:A ring) (s:S->bool).
        closed_in (product_topology (rh_tensor_rate_objs k s) (\x. euclideanreal))
                  (topspace (rh_tensor_rate_point_topology k s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_tensor_rate_point_topology; TOPSPACE_SUBTOPOLOGY] THEN
  ABBREV_TAC `P = product_topology (rh_tensor_rate_objs (k:A ring) (s:S->bool))
                    (\x. euclideanreal)` THEN
  SUBGOAL_THEN `!x. x IN rh_tensor_rate_objs (k:A ring) (s:S->bool)
                    ==> continuous_map (P,euclideanreal) (\f:(S)layout#(idx->A)->real. f x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION]; ALL_TAC] THEN
  REWRITE_TAC[rh_tensor_rate_is_point;
              SET_RULE `(s:B->bool) INTER {x | Q x} = {x | x IN s /\ Q x}`] THEN
  STRIP_ASSUME_TAC(SPEC_ALL RH_TENSOR_RATE_OBJS_CLAUSES) THEN
  REPEAT(MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_CONJ THEN CONJ_TAC) THEN
  REPEAT(MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_FORALL THEN GEN_TAC) THEN
  TRY(MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_IMP THEN STRIP_TAC) THEN
  (MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_REAL_LE ORELSE
   (MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAPS_EQ THEN EXISTS_TAC `euclideanreal` THEN
    REWRITE_TAC[HAUSDORFF_SPACE_EUCLIDEANREAL])) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_REAL_CONST; CONTINUOUS_MAP_REAL_MUL;
               RH_TENSOR_RATE_OBJS_RAW; RING_SUM] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_SIMP_TAC[RH_TENSOR_RATE_OBJS_RAW]);;

let RH_TENSOR_RATE_POINT_COMPACT = prove
 (`!(k:A ring) (s:S->bool).
        field k /\ FINITE s /\ ~(s = {})
        ==> compact_in (product_topology (rh_tensor_rate_objs k s) (\x. euclideanreal))
                       (topspace (rh_tensor_rate_point_topology k s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC `cartesian_product (rh_tensor_rate_objs (k:A ring) (s:S->bool))
                (\x. real_interval[&0,&(rh_tensor_rate_tensor_rank k s x)])` THEN
  REWRITE_TAC[RH_TENSOR_RATE_POINT_CLOSED] THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPACT_IN_CARTESIAN_PRODUCT; COMPACT_IN_EUCLIDEANREAL_INTERVAL];
    REWRITE_TAC[SUBSET; RH_TENSOR_RATE_POINT_TOPSPACE; cartesian_product; IN_ELIM_THM;
                RESTRICTION_FIXPOINT; IN_REAL_INTERVAL] THEN
    ASM_SMT_TAC[IN; RH_TENSOR_RATE_POINT_NONNEG; RH_TENSOR_RATE_POINT_LE_RANK]]);;

let RH_TENSOR_RATE_POINT_COMPACT_SPACE = prove
 (`!(k:A ring) (s:S->bool).
        field k /\ FINITE s /\ ~(s = {})
        ==> compact_space (rh_tensor_rate_point_topology k s)`,
  ASM_SMT_TAC[rh_tensor_rate_point_topology; SUBTOPOLOGY_RESTRICT; COMPACT_SPACE_SUBTOPOLOGY;
    RH_TENSOR_RATE_POINT_COMPACT; TOPSPACE_SUBTOPOLOGY]);;
