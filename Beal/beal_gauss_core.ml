(* ========================================================================= *)
(* The intermediate product formula apparatus: the archimedean bound of an   *)
(* ordinary tensor, the comparison of two prices on integral constant        *)
(* tensors, and the core of a Gauss system (good prices, domination by the   *)
(* cold price, homogeneity of the cold price, regular means on compact       *)
(* sample spaces, and the product formula inequality for constant tensors).  *)
(*                                                                           *)
(*   beal_gauss_arch k ka X i TT M     the l1 archimedean bound for an       *)
(*                                     ordinary tensor                       *)
(*   beal_gauss_dominates ka a p b q   comparison on integral constant       *)
(*                                     tensors                               *)
(*   beal_gauss_core k ka i S          the core of a system; its conjuncts   *)
(*                                     are BEAL_GAUSS_CORE_COLD_GOOD, _GOOD, *)
(*                                     _DOM, _HOM, _REGULAR, _PF             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Systems, arenas, prices: Beal/beal_gauss_system.ml; beal_gauss_good:    *)
(*   Beal/beal_gauss_lift.ml. A tensor is TT:idx->A (the variable is TT, as  *)
(*   in Tensor/); its index set is the explicit set X in beal_gauss_arch and *)
(*   the format of the layout in beal_gauss_dominates and beal_gauss_core.   *)
(*   That TT x is integral over the integers is                              *)
(*   integral_element (integer_ring,ka) (ring_of_int ka) (TT x), which       *)
(*   contains TT x IN ring_carrier ka.                                       *)
(* - beal_gauss_arch: an embedding is sg with                                *)
(*   ring_homomorphism (ka,complex_ring) sg; M is a function on K->complex   *)
(*   whose values on complex_embeddings k matter, and the composition of sg  *)
(*   with i is RESTRICTION (ring_carrier k) (\x. sg (i x)) (as in            *)
(*   Beal/beal_gauss_trial.ml).                                              *)
(* - beal_gauss_core k ka i S is a predicate on a system, the conjunction of *)
(*   six conditions; beal_gauss_system k ka i S is not part of it. The       *)
(*   conditions range over the finite places v IN tr_arith_fin_place k and   *)
(*   the samples s IN beal_gauss_system_omega S v t.                         *)
(* - BEAL_GAUSS_CORE_REGULAR: that there is a topology on the samples is     *)
(*   ?top. topspace top = beal_gauss_system_omega S v t /\                   *)
(*   compact_space top /\                                                    *)
(*   beal_mean_regular top (beal_gauss_system_mean S v t) /\ continuity of   *)
(*   the laboratory prices as continuous_map (top,euclideanreal)             *)
(*   (Beal/beal_mean_regular.ml). The tensors of this condition have values  *)
(*   in the ring of the system (beal_gauss_system_ring S) on the format.     *)
(* - BEAL_GAUSS_CORE_PF: the set V of finite places is a finite subset of    *)
(*   tr_arith_fin_place k; the weight of the place v is                      *)
(*   tr_arith_place_weight k (INR v); the mean over the embeddings is the    *)
(*   sum over complex_embeddings k divided by its cardinal; that TT is not   *)
(*   zero is existential on the format.                                      *)
(* - BEAL_GAUSS_CORE_HOM: the scaled cold price is                           *)
(*   beal_cone_pm_scale (beal_gauss_system_cold S) g with the hypothesis     *)
(*   &0 < g.                                                                 *)
(* Inputs: Beal/beal_gauss_lift.ml, Beal/beal_mean_regular.ml;               *)
(* Tensor/tr_arith_place_defs.ml through the prelude,                        *)
(* ANT/complex_embeddings.ml.                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_lift.ml";;
needs "Beal/beal_mean_regular.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The l1 archimedean bound for an ordinary tensor *)
let beal_gauss_arch = new_definition
 `beal_gauss_arch (k:K ring) (ka:A ring) (X:idx->bool) (i:K->A)
                  (TT:idx->A) (M:(K->complex)->real) <=>
    !sg. ring_homomorphism (ka,complex_ring) sg
         ==> sum X (\x. norm (sg (TT x))) <=
             exp (M (RESTRICTION (ring_carrier k) (\y. sg (i y))))`;;

(* Comparison on integral constant tensors *)
let beal_gauss_dominates = new_definition
 `beal_gauss_dominates (ka:A ring) (a:beal_arena) (p:beal_pmb)
                       (b:beal_arena) (q:beal_pmb) <=>
    !L TT. (!x. x IN tr_tensor_layout_fmt L
                ==> integral_element (integer_ring,ka) (ring_of_int ka)
                                     (TT x))
           ==> rh_flex_price_real (beal_cone_pm_price q) L
                 (\x. beal_gauss_arena_emb b (TT x)) <=
               rh_flex_price_real (beal_cone_pm_price p) L
                 (\x. beal_gauss_arena_emb a (TT x))`;;

(* The core of a system: the conjuncts BEAL_GAUSS_CORE_COLD_GOOD, _GOOD,     *)
(* _DOM, _HOM, _REGULAR, _PF                                                 *)
let beal_gauss_core = new_definition
 `beal_gauss_core (k:K ring) (ka:A ring) (i:K->A) (S:beal_gsys) <=>
    beal_gauss_good ka (beal_gauss_system_arena S)
                       (beal_gauss_system_cold S) /\
    (!v t s. v IN tr_arith_fin_place k /\ s IN beal_gauss_system_omega S v t
             ==> beal_gauss_good ka (beal_gauss_system_arena S)
                                    (beal_gauss_system_lab S v t s)) /\
    (!v t s. v IN tr_arith_fin_place k /\ s IN beal_gauss_system_omega S v t
             ==> beal_gauss_dominates ka
                   (beal_gauss_system_arena S) (beal_gauss_system_cold S)
                   (beal_gauss_system_arena S)
                   (beal_gauss_system_lab S v t s)) /\
    (!L TT g.
        (!x. x IN tr_tensor_layout_fmt L
             ==> integral_element (integer_ring,ka) (ring_of_int ka) (TT x)) /\
        &0 < g
        ==> rh_flex_price_real
              (beal_cone_pm_price
                 (beal_cone_pm_scale (beal_gauss_system_cold S) g)) L
              (\x. beal_gauss_arena_emb (beal_gauss_system_arena S) (TT x)) =
            rh_flex_price_real
              (beal_cone_pm_price (beal_gauss_system_cold S)) L
              (\x. beal_gauss_arena_emb (beal_gauss_system_arena S) (TT x))) /\
    (!v t. v IN tr_arith_fin_place k
           ==> ?top. topspace top = beal_gauss_system_omega S v t /\
                     compact_space top /\
                     beal_mean_regular top (beal_gauss_system_mean S v t) /\
                     !L U. (!x. x IN tr_tensor_layout_fmt L
                                ==> U x IN
                                    ring_carrier (beal_gauss_system_ring S))
                           ==> continuous_map (top,euclideanreal)
                                 (\s. rh_flex_price_real
                                        (beal_cone_pm_price
                                           (beal_gauss_system_lab S v t s))
                                        L U)) /\
    (!L TT M V t.
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 ka)) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> integral_element (integer_ring,ka) (ring_of_int ka) (TT x)) /\
        beal_gauss_arch k ka (tr_tensor_layout_fmt L) i TT M /\
        FINITE V /\ V SUBSET tr_arith_fin_place k /\ &0 < t
        ==> sum V
             (\v. tr_arith_place_weight k (INR v) *
                  beal_gauss_system_mean S v t
                   (\s. rh_flex_price_real
                          (beal_cone_pm_price (beal_gauss_system_cold S)) L
                          (\x. beal_gauss_arena_emb
                                 (beal_gauss_system_arena S) (TT x)) -
                        rh_flex_price_real
                          (beal_cone_pm_price
                             (beal_gauss_system_lab S v t s)) L
                          (\x. beal_gauss_arena_emb
                                 (beal_gauss_system_arena S) (TT x)))) <=
            t * (sum (complex_embeddings k) M /
                 &(CARD (complex_embeddings k))))`;;

(* The conjuncts, as projections.                                            *)

let BEAL_GAUSS_CORE_COLD_GOOD = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys).
        beal_gauss_core k ka i S
        ==> beal_gauss_good ka (beal_gauss_system_arena S)
                               (beal_gauss_system_cold S)`,
  SIMP_TAC[beal_gauss_core]);;

let BEAL_GAUSS_CORE_GOOD = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) v t s.
        beal_gauss_core k ka i S /\
        v IN tr_arith_fin_place k /\ s IN beal_gauss_system_omega S v t
        ==> beal_gauss_good ka (beal_gauss_system_arena S)
                               (beal_gauss_system_lab S v t s)`,
  SIMP_TAC[beal_gauss_core]);;

let BEAL_GAUSS_CORE_DOM = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) v t s.
        beal_gauss_core k ka i S /\
        v IN tr_arith_fin_place k /\ s IN beal_gauss_system_omega S v t
        ==> beal_gauss_dominates ka
              (beal_gauss_system_arena S) (beal_gauss_system_cold S)
              (beal_gauss_system_arena S) (beal_gauss_system_lab S v t s)`,
  SIMP_TAC[beal_gauss_core]);;

let BEAL_GAUSS_CORE_HOM = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) L TT g.
        beal_gauss_core k ka i S /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> integral_element (integer_ring,ka) (ring_of_int ka) (TT x)) /\
        &0 < g
        ==> rh_flex_price_real
              (beal_cone_pm_price
                 (beal_cone_pm_scale (beal_gauss_system_cold S) g)) L
              (\x. beal_gauss_arena_emb (beal_gauss_system_arena S) (TT x)) =
            rh_flex_price_real
              (beal_cone_pm_price (beal_gauss_system_cold S)) L
              (\x. beal_gauss_arena_emb (beal_gauss_system_arena S) (TT x))`,
  ASM_SMT_TAC[beal_gauss_core]);;

let BEAL_GAUSS_CORE_REGULAR = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) v t.
        beal_gauss_core k ka i S /\ v IN tr_arith_fin_place k
        ==> ?top. topspace top = beal_gauss_system_omega S v t /\
                  compact_space top /\
                  beal_mean_regular top (beal_gauss_system_mean S v t) /\
                  !L U. (!x. x IN tr_tensor_layout_fmt L
                             ==> U x IN
                                 ring_carrier (beal_gauss_system_ring S))
                        ==> continuous_map (top,euclideanreal)
                              (\s. rh_flex_price_real
                                     (beal_cone_pm_price
                                        (beal_gauss_system_lab S v t s))
                                     L U)`,
  ASM_SMT_TAC[beal_gauss_core]);;

(* The product formula inequality for constant tensors *)
let BEAL_GAUSS_CORE_PF = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) L TT M V t.
        beal_gauss_core k ka i S /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 ka)) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> integral_element (integer_ring,ka) (ring_of_int ka) (TT x)) /\
        beal_gauss_arch k ka (tr_tensor_layout_fmt L) i TT M /\
        FINITE V /\ V SUBSET tr_arith_fin_place k /\ &0 < t
        ==> sum V
             (\v. tr_arith_place_weight k (INR v) *
                  beal_gauss_system_mean S v t
                   (\s. rh_flex_price_real
                          (beal_cone_pm_price (beal_gauss_system_cold S)) L
                          (\x. beal_gauss_arena_emb
                                 (beal_gauss_system_arena S) (TT x)) -
                        rh_flex_price_real
                          (beal_cone_pm_price
                             (beal_gauss_system_lab S v t s)) L
                          (\x. beal_gauss_arena_emb
                                 (beal_gauss_system_arena S) (TT x)))) <=
            t * (sum (complex_embeddings k) M /
                 &(CARD (complex_embeddings k)))`,
  ASM_SMT_TAC[beal_gauss_core]);;

type_invention_error := false;;
