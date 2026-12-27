(* ------------------------------------------------------------------------- *)
(* Euler certificate of the disk identity: for a connected map with a        *)
(* nonempty list of boundary stubs (a net), the disk identity holds iff the  *)
(* space of cut-face potentials has the Euler dimension and every potential  *)
(* follows the boundary order (TR_TENSOR_DIAGONAL_MAP_EULER_NET_CRITERION).  *)
(* Runs of a permutation with marked stops (cut faces) get canonical labels  *)
(* checked locally along the permutation (root key, distance to the root,    *)
(* mark of the root); with these labels the criterion becomes a count and    *)
(* an order condition (TR_TENSOR_DIAGONAL_MAP_EULER_NET_CRITERION_RUNS).     *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_disk.ml):              *)
(* - Flows and potentials are real valued. The subspaces                     *)
(*   tr_tensor_diagonal_map_euler_net_A b V g t and                          *)
(*   tr_tensor_diagonal_map_euler_net_C b V g t are sets of functions        *)
(*   A#num->real constrained on the darts of V; the dimension of such a set  *)
(*   S is tr_tensor_diagonal_map_euler_finrank (tr_tensor_diagonal_dart V)   *)
(*   S, the module_dimension over real_ring of the span of the restrictions  *)
(*   to the darts, inside the product module (Algebra/modules.ml).           *)
(* - tr_tensor_diagonal_map_euler_rot d is (FST d,(SND d + 1) MOD 4);        *)
(*   tr_tensor_diagonal_map_euler_face G d is                                *)
(*   tr_tensor_diagonal_map_euler_rot (G d).                                 *)
(* - A net is the predicate tr_tensor_diagonal_map_euler_net b V g t on      *)
(*   bare data (t on the numbers below b); the boundary is list_of_seq t b.  *)
(*   The index after i < b is (i + 1) MOD b, with the hypothesis 0 < b.      *)
(* - Runs are records (perm, mark, key) over the type of D with the carrier  *)
(*   D explicit and validity tr_tensor_diagonal_map_euler_runs M b D r       *)
(*   (perm a bijection of D, marks below b, keys below M, injective keys,    *)
(*   priority of marked nodes). The labels are the triples in the set        *)
(*   tr_tensor_diagonal_map_euler_runs_Label M b (capital L: the labelling   *)
(*   function is tr_tensor_diagonal_map_euler_runs_label).                   *)
(*   tr_tensor_diagonal_map_euler_runs_root is a choice of the key minimum   *)
(*   on the orbit; tr_tensor_diagonal_map_euler_runs_distance is the least   *)
(*   number of steps to the root.                                            *)
(* - TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_UNIQUE needs no typing of the         *)
(*   competing labelling.                                                    *)
(* - In the theorems on nets with runs the hypotheses on perm (it is         *)
(*   tr_tensor_diagonal_map_euler_face g) and on mark (SOME i exactly at     *)
(*   t i) are stated on the darts of V.                                      *)
(* - The potential and area lemmas and the linear maps B and D of the proof  *)
(*   of the criterion are auxiliary: the lemmas                              *)
(*   TR_TENSOR_DIAGONAL_DISK_EULER_... (the maps have no constants; see      *)
(*   TR_TENSOR_DIAGONAL_DISK_EULER_B_SURJ and _D_INJ).                       *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 104 of 106 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_disk_basic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Corners, faces, nets.                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_map_euler_rot = new_definition
 `tr_tensor_diagonal_map_euler_rot (d:A#num) = (FST d,(SND d + 1) MOD 4)`;;

let tr_tensor_diagonal_map_euler_face = new_definition
 `tr_tensor_diagonal_map_euler_face (G:A#num->A#num) d = tr_tensor_diagonal_map_euler_rot (G d)`;;

let tr_tensor_diagonal_map_euler_net = new_definition
 `tr_tensor_diagonal_map_euler_net b (V:A->bool) (g:A#num->A#num) (t:num->A#num) <=>
    tr_tensor_diagonal_map V g /\
    (!i. i < b ==> t i IN tr_tensor_diagonal_dart V) /\
    (!i j. i < b /\ j < b /\ t i = t j ==> i = j) /\
    (!i. i < b ==> g (t i) = t i) /\
    tr_tensor_diagonal_map_preconn V g`;;

let tr_tensor_diagonal_map_euler_net_boundary = new_definition
 `tr_tensor_diagonal_map_euler_net_boundary b (t:num->A#num) = list_of_seq t b`;;

let tr_tensor_diagonal_map_euler_net_A = new_definition
 `tr_tensor_diagonal_map_euler_net_A b (V:A->bool) (g:A#num->A#num) (t:num->A#num) =
    {x:A#num->real | !d. d IN tr_tensor_diagonal_dart V /\ ~MEM d (list_of_seq t b) ==> x (g d) = --(x d)}`;;

let tr_tensor_diagonal_map_euler_net_C = new_definition
 `tr_tensor_diagonal_map_euler_net_C b (V:A->bool) (g:A#num->A#num) (t:num->A#num) =
    {c:A#num->real | !d. d IN tr_tensor_diagonal_dart V /\ ~MEM d (list_of_seq t b)
                         ==> c (tr_tensor_diagonal_map_euler_face g d) = c d}`;;

let tr_tensor_diagonal_map_euler_net_deriv = new_definition
 `tr_tensor_diagonal_map_euler_net_deriv (c:A#num->real) d =
    c (tr_tensor_diagonal_map_euler_rot d) - c d`;;

let tr_tensor_diagonal_map_euler_net_follows = new_definition
 `tr_tensor_diagonal_map_euler_net_follows b (g:A#num->A#num) (t:num->A#num) (c:A#num->real) <=>
    !i. i < b ==> c (tr_tensor_diagonal_map_euler_face g (t i)) = c (t ((i + 1) MOD b))`;;

let tr_tensor_diagonal_map_euler_finrank = new_definition
 `tr_tensor_diagonal_map_euler_finrank (X:B->bool) (S:(B->real)->bool) =
    module_dimension real_ring
      (submodule_generated real_ring (product_module X (\i. ring_module real_ring))
         (IMAGE (RESTRICTION X) S))`;;

(* The defining property of the boundary list.                               *)

let TR_TENSOR_DIAGONAL_MAP_EULER_NET_MEM = prove
 (`!b (t:num->A#num) d.
     MEM d (tr_tensor_diagonal_map_euler_net_boundary b t) <=> ?i. i < b /\ t i = d`,
  SMT_TAC[tr_tensor_diagonal_map_euler_net_boundary; TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ]);;

let TR_TENSOR_DIAGONAL_MAP_EULER_NET_FLOW_DERIV = prove
 (`!b (V:A->bool) g t c.
     tr_tensor_diagonal_map_euler_net b V g t /\ c IN tr_tensor_diagonal_map_euler_net_C b V g t
     ==> tr_tensor_diagonal_map_scalar_flow V g (tr_tensor_diagonal_map_euler_net_boundary b t)
           (tr_tensor_diagonal_map_euler_net_deriv c)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_map_euler_net; tr_tensor_diagonal_map_euler_net_C; IN_ELIM_THM;
              tr_tensor_diagonal_map_euler_net_boundary] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "C")) THEN
  REWRITE_TAC[tr_tensor_diagonal_map_scalar_flow] THEN CONJ_TAC THENL
   [X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_PORT_SUM; tr_tensor_diagonal_map_euler_net_deriv;
                tr_tensor_diagonal_map_euler_rot] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[tr_tensor_diagonal_map; TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ;
      tr_tensor_diagonal_map_euler_net_deriv; tr_tensor_diagonal_map_euler_face]]);;

(* Auxiliary lemmas: linear algebra of tr_tensor_diagonal_map_euler_finrank  *)
(* (submodules of the product module), the area and potential lemmas, the    *)
(* maps B and D (TR_TENSOR_DIAGONAL_DISK_EULER_B_SURJ, _D_INJ), and the      *)
(* steps of the disk criterion.                                              *)

let TR_TENSOR_DIAGONAL_DISK_EULER_SUBMODULE_GENERATED_SELF = prove
 (`!r (M:B group#(A->B->B)) t.
     module r M /\ submodule r M t ==> submodule_generated r M t = (subgroup_generated (FST M) t, SND M)`,
  SMT_TAC[SUBMODULE_GENERATED_PAIR; MODULE_SPAN_EQ_SELF]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_EQ = prove
 (`!(X:B->bool) P (S:(B->real)->bool).
     FINITE X /\ P SUBSET X /\
     (!x y. x IN S /\ y IN S ==> (\d. x d + y d) IN S) /\
     (!a x. x IN S ==> (\d. a * x d) IN S) /\
     (?x. x IN S) /\
     (!x y. x IN S /\ y IN S /\ (!d. d IN P ==> x d = y d) ==> !d. d IN X ==> x d = y d) /\
     (!f. ?x. x IN S /\ !d. d IN P ==> x d = f d)
     ==> tr_tensor_diagonal_map_euler_finrank X S = CARD P`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_euler_finrank] THEN
  ABBREV_TAC `t = IMAGE (RESTRICTION X) (S:(B->real)->bool)` THEN
  SUBGOAL_THEN `FINITE (P:B->bool)` ASSUME_TAC THENL [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `module real_ring (product_module X (\i:B. ring_module real_ring))` ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_PRODUCT_MODULE; MODULE_RING_MODULE]; ALL_TAC]) THEN
  (SUBGOAL_THEN `submodule real_ring (product_module X (\i:B. ring_module real_ring)) t` ASSUME_TAC) THENL
  [(EXPAND_TAC "t" THEN
   REWRITE_TAC[submodule; subgroup_of; product_module; PRODUCT_GROUP;
               ring_module; RING_ADDITIVE_GROUP;
               REAL_RING_CLAUSES; SUBSET; FORALL_IN_IMAGE; IN_UNIV; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
   REWRITE_TAC[IN_IMAGE]) THEN
   (REPEAT CONJ_TAC THENL
   [EXISTS_TAC `\d:B. &0 * (x:B->real) d` THEN ASM_SIMP_TAC[REAL_MUL_LZERO];
    X_GEN_TAC `y:B->real` THEN DISCH_TAC THEN EXISTS_TAC `\d:B. --(&1) * (y:B->real) d` THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`u:B->real`; `v:B->real`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u':B->real` STRIP_ASSUME_TAC) (X_CHOOSE_THEN `v':B->real` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `\d:B. (u':B->real) d + v' d` THEN ASM_SIMP_TAC[FUN_EQ_THM; RESTRICTION];
    MAP_EVERY X_GEN_TAC [`a:real`; `y:B->real`] THEN DISCH_TAC THEN EXISTS_TAC `\d:B. a * (y:B->real) d` THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]]);
   ALL_TAC] THEN
  (MP_TAC(ISPECL [`real_ring`; `product_module X (\i:B. ring_module real_ring)`; `t:(B->real)->bool`] MODULE_SUBMODULE_GENERATED) THEN
   ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_SUBMODULE_GENERATED_SELF] THEN DISCH_TAC THEN
   RULE_ASSUM_TAC(REWRITE_RULE
    [product_module; ring_module; FST; SND; REAL_RING_CLAUSES]) THEN
   REWRITE_TAC[product_module; ring_module; REAL_RING_CLAUSES] THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP)) THEN
  (MATCH_MP_TAC MODULE_DIMENSION_ISOMORPHIC_FREE_MODULE THEN
   ASM_REWRITE_TAC[TRIVIAL_RING_10; REAL_RING_CLAUSES; REAL_OF_NUM_EQ;
                   ARITH_EQ]) THEN
  (REWRITE_TAC[ISOMORPHIC_MODULE_SYM]) THEN
  (REWRITE_TAC[isomorphic_module] THEN EXISTS_TAC `RESTRICTION (P:B->bool):(B->real)->(B->real)` THEN
   ASSUM_LIST(fun ths -> REWRITE_TAC(mapfilter (MATCH_MP MODULE_ISOMORPHISM_GROUP_ISOMORPHISM) ths @
     [module_homomorphism; GROUP_ISOMORPHISM; group_homomorphism; FST; SND])) THEN
   ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
   REWRITE_TAC[SUBGROUP_GENERATED; FREE_MODULE_ALT; SUM_GROUP_CLAUSES; PRODUCT_GROUP;
               RING_ADDITIVE_GROUP; REAL_RING_CLAUSES]) THEN
  (SUBGOAL_THEN `IMAGE (RESTRICTION (P:B->bool)) t SUBSET
                 {x:B->real | x IN cartesian_product P (\i. (:real)) /\ FINITE {i | i IN P /\ ~(x i = &0)}}`
     ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
   ASM_SIMP_TAC[RESTRICTION_RESTRICTION] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION]) THEN
  (CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE;
      IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    X_GEN_TAC `z:B->real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `w:B->real` STRIP_ASSUME_TAC o SPEC `z:B->real`) THEN
    EXISTS_TAC `RESTRICTION X (w:B->real)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RESTRICTION_RESTRICTION] THEN
      UNDISCH_TAC `EXTENSIONAL (P:B->bool) (z:B->real)` THEN
      REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; FUN_EQ_THM; RESTRICTION] THEN ASM_MESON_TAC[];
      ASM_SMT_TAC[IN_IMAGE]];
    EXPAND_TAC "t" THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `u:B->real` THEN DISCH_TAC THEN X_GEN_TAC `v:B->real` THEN DISCH_TAC THEN
    SIMP_TAC[RESTRICTION] THEN ASM_SMT_TAC[RESTRICTION_EXTENSION]]));;

let TR_TENSOR_DIAGONAL_DISK_EULER_NET_FACTS = prove
 (`!b (V:A->bool) g t.
     tr_tensor_diagonal_map_euler_net b V g t
     ==> (!d. d IN tr_tensor_diagonal_dart V ==> g d IN tr_tensor_diagonal_dart V /\ g (g d) = d) /\
         (!d. MEM d (list_of_seq t b) ==> d IN tr_tensor_diagonal_dart V /\ g d = d) /\
         (!d. d IN tr_tensor_diagonal_dart V /\ ~MEM d (list_of_seq t b) ==> ~MEM (g d) (list_of_seq t b))`,
  SMT_TAC[tr_tensor_diagonal_map_euler_net; tr_tensor_diagonal_map;
          TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_FINITE_DART = prove
 (`!V:A->bool. FINITE V ==> FINITE (tr_tensor_diagonal_dart V)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_dart] THEN MATCH_MP_TAC FINITE_CROSS THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_PORT; FINITE_INSERT; FINITE_EMPTY]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_SUBSPACE_SUBMODULE = prove
 (`!(X:B->bool) (S:(B->real)->bool).
     (!x y. x IN S /\ y IN S ==> (\d. x d + y d) IN S) /\
     (!a x. x IN S ==> (\d. a * x d) IN S) /\ (?x. x IN S)
     ==> submodule real_ring (product_module X (\i:B. ring_module real_ring)) (IMAGE (RESTRICTION X) S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[submodule; subgroup_of; product_module; PRODUCT_GROUP; RING_MODULE; REAL_RING_CLAUSES;
    SUBSET; FORALL_IN_IMAGE; IN_UNIV; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `\d:B. &0 * (x:B->real) d` THEN ASM_SIMP_TAC[REAL_MUL_LZERO];
    X_GEN_TAC `y:B->real` THEN DISCH_TAC THEN EXISTS_TAC `\d:B. --(&1) * (y:B->real) d` THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`u:B->real`; `v:B->real`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u':B->real` STRIP_ASSUME_TAC) (X_CHOOSE_THEN `v':B->real` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `\d:B. (u':B->real) d + v' d` THEN ASM_SIMP_TAC[FUN_EQ_THM; RESTRICTION];
    MAP_EVERY X_GEN_TAC [`a:real`; `y:B->real`] THEN DISCH_TAC THEN EXISTS_TAC `\d:B. a * (y:B->real) d` THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_MODULE = prove
 (`!(X:B->bool) (S:(B->real)->bool).
     FINITE X /\
     (!x y. x IN S /\ y IN S ==> (\d. x d + y d) IN S) /\
     (!a x. x IN S ==> (\d. a * x d) IN S) /\ (?x. x IN S)
     ==> module real_ring
           (subgroup_generated (product_group X (\i. ring_additive_group real_ring)) (IMAGE (RESTRICTION X) S),
            (\a x. RESTRICTION X (\i. a * x i))) /\
         finite_free_module real_ring
           (subgroup_generated (product_group X (\i. ring_additive_group real_ring)) (IMAGE (RESTRICTION X) S),
            (\a x. RESTRICTION X (\i. a * x i))) /\
         tr_tensor_diagonal_map_euler_finrank X S =
         module_dimension real_ring
           (subgroup_generated (product_group X (\i. ring_additive_group real_ring)) (IMAGE (RESTRICTION X) S),
            (\a x. RESTRICTION X (\i. a * x i))) /\
         IMAGE (RESTRICTION X) S subgroup_of product_group X (\i. ring_additive_group real_ring) /\
         group_carrier (subgroup_generated (product_group X (\i. ring_additive_group real_ring)) (IMAGE (RESTRICTION X) S)) =
         IMAGE (RESTRICTION X) S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_SUBSPACE_SUBMODULE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `module real_ring (product_module X (\i:B. ring_module real_ring))` ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_PRODUCT_MODULE; MODULE_RING_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`real_ring`; `product_module X (\i:B. ring_module real_ring)`; `IMAGE (RESTRICTION X) (S:(B->real)->bool)`]
    MODULE_SUBMODULE_GENERATED) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_map_euler_finrank;
    TR_TENSOR_DIAGONAL_DISK_EULER_SUBMODULE_GENERATED_SELF] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [product_module; ring_module; FST; SND; REAL_RING_CLAUSES]) THEN
  REWRITE_TAC[product_module; ring_module; REAL_RING_CLAUSES] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; finite_free_module] THEN
  MP_TAC(ISPECL [`real_ring`; `product_group X (\i:B. ring_additive_group real_ring)`;
                 `(\a x. RESTRICTION X (\i:B. a * x i)):real->(B->real)->(B->real)`;
                 `IMAGE (free_module_basis real_ring (X:B->bool)) X`; `IMAGE (RESTRICTION X) (S:(B->real)->bool)`]
    PID_SUBMODULE_FINITE_BASIS) THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  ASM_SIMP_TAC[FIELD_IMP_PID; FIELD_REAL_RING; FINITE_IMAGE] THEN
  MP_TAC(ISPECL [`real_ring`; `X:B->bool`] MODULE_BASIS_FREE_MODULE) THEN
  ASM_SIMP_TAC[free_module; SUM_MODULE_EQ_PRODUCT_MODULE; product_module; ring_module;
    REAL_RING_CLAUSES]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_ISO = prove
 (`!(X:B->bool) (Y:C->bool) (S1:(B->real)->bool) (S2:(C->real)->bool) (h:(B->real)->(C->real)).
     FINITE X /\ FINITE Y /\
     (!x y. x IN S1 /\ y IN S1 ==> (\d. x d + y d) IN S1) /\
     (!a x. x IN S1 ==> (\d. a * x d) IN S1) /\ (?x. x IN S1) /\
     (!x y. x IN S2 /\ y IN S2 ==> (\d. x d + y d) IN S2) /\
     (!a x. x IN S2 ==> (\d. a * x d) IN S2) /\ (?x. x IN S2) /\
     (!x y. x IN S1 /\ (!d. d IN X ==> x d = y d) ==> y IN S1) /\
     (!x. x IN S1 ==> h x IN S2) /\
     (!x y. x IN S1 /\ y IN S1 ==> !e. e IN Y ==> h (\d. x d + y d) e = h x e + h y e) /\
     (!a x. x IN S1 ==> !e. e IN Y ==> h (\d. a * x d) e = a * h x e) /\
     (!x y. x IN S1 /\ y IN S1 /\ (!d. d IN X ==> x d = y d) ==> !e. e IN Y ==> h x e = h y e) /\
     (!x y. x IN S1 /\ y IN S1 /\ (!e. e IN Y ==> h x e = h y e) ==> !d. d IN X ==> x d = y d) /\
     (!z. z IN S2 ==> ?x. x IN S1 /\ !e. e IN Y ==> h x e = z e)
     ==> tr_tensor_diagonal_map_euler_finrank X S1 = tr_tensor_diagonal_map_euler_finrank Y S2`,
  (REPEAT GEN_TAC THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "a1")
     (CONJUNCTS_THEN2 (LABEL_TAC "m1") (CONJUNCTS_THEN2 (LABEL_TAC "n1") (CONJUNCTS_THEN2 (LABEL_TAC "a2")
     (CONJUNCTS_THEN2 (LABEL_TAC "m2") (CONJUNCTS_THEN2 (LABEL_TAC "n2") (CONJUNCTS_THEN2 (LABEL_TAC "sat")
     (CONJUNCTS_THEN2 (LABEL_TAC "into") (CONJUNCTS_THEN2 (LABEL_TAC "add")
     (CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2 (LABEL_TAC "resp")
     (CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "surj")))))))))))))))) THEN
  (MP_TAC(ISPECL [`X:B->bool`; `S1:(B->real)->bool`] TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_MODULE) THEN
   ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
   MP_TAC(ISPECL [`Y:C->bool`; `S2:(C->real)->bool`] TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_MODULE) THEN
   ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
   ASM_REWRITE_TAC[]) THEN
  (MP_TAC(ISPECL [`real_ring`;
     `(subgroup_generated (product_group X (\i:B. ring_additive_group real_ring)) (IMAGE (RESTRICTION X) (S1:(B->real)->bool)),
       (\a x. RESTRICTION X (\i. a * x i))):((B->real)group#(real->(B->real)->(B->real)))`;
     `(subgroup_generated (product_group Y (\i:C. ring_additive_group real_ring)) (IMAGE (RESTRICTION Y) (S2:(C->real)->bool)),
       (\a x. RESTRICTION Y (\i. a * x i))):((C->real)group#(real->(C->real)->(C->real)))`]
     ISOMORPHIC_MODULE_DIMENSION) THEN
   ASM_REWRITE_TAC[] THEN
   ANTS_TAC THENL [ALL_TAC; SMT_TAC[]] THEN
   REWRITE_TAC[isomorphic_module] THEN EXISTS_TAC `\u:B->real. RESTRICTION Y ((h:(B->real)->(C->real)) u)` THEN
   ASSUM_LIST(fun ths -> REWRITE_TAC(mapfilter (MATCH_MP MODULE_ISOMORPHISM_GROUP_ISOMORPHISM) ths @
     [module_homomorphism; GROUP_ISOMORPHISM; group_homomorphism; FST; SND])) THEN
   ASM_REWRITE_TAC[SUBGROUP_GENERATED; PRODUCT_GROUP; RING_ADDITIVE_GROUP; REAL_RING_CLAUSES]) THEN
  (SUBGOAL_THEN `!x:B->real. x IN IMAGE (RESTRICTION X) S1 ==> x IN S1` (LABEL_TAC "k1") THENL
    [REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SMT_TAC[RESTRICTION]; ALL_TAC] THEN
   SUBGOAL_THEN `!x:B->real. x IN IMAGE (RESTRICTION X) S1 ==> RESTRICTION X x = x` (LABEL_TAC "k2") THENL
    [REWRITE_TAC[FORALL_IN_IMAGE; RESTRICTION_IDEMP]; ALL_TAC] THEN
   SUBGOAL_THEN `!(f:B->real) x. x IN S1 /\ (!d. d IN X ==> f d = x d)
                   ==> RESTRICTION X f IN S1 /\ !e. e IN Y ==> h (RESTRICTION X f) e = (h:(B->real)->(C->real)) x e`
     (LABEL_TAC "k3") THENL
    [ASM_SMT_TAC[RESTRICTION];
     ALL_TAC]) THEN
  (USE_THEN "n1" (X_CHOOSE_TAC `x0:B->real`) THEN
   MATCH_MP_TAC(TAUT `p /\ e /\ f /\ g ==> (p /\ e) /\ p /\ f /\ g`) THEN
   REPEAT CONJ_TAC THENL
   [(REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN X_GEN_TAC `x:B->real` THEN DISCH_TAC THEN
     EXISTS_TAC `(h:(B->real)->(C->real)) (RESTRICTION X x)` THEN REWRITE_TAC[] THEN
     USE_THEN "into" MATCH_MP_TAC THEN USE_THEN "sat" MATCH_MP_TAC THEN EXISTS_TAC `x:B->real` THEN
     ASM_SIMP_TAC[RESTRICTION]);
    (USE_THEN "k3" (MP_TAC o SPECL [`\i:B. &0`; `\d:B. &0 * (x0:B->real) d`]) THEN
     ANTS_TAC THENL
      [CONJ_TAC THENL [USE_THEN "m1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REWRITE_TAC[REAL_MUL_LZERO]]; ALL_TAC] THEN
     USE_THEN "mul" (fun th -> MP_TAC(MP (SPECL [`&0`; `x0:B->real`] th) (ASSUME `(x0:B->real) IN S1`))) THEN
     REWRITE_TAC[REAL_MUL_LZERO] THEN
     DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> REWRITE_TAC[RESTRICTION_EXTENSION] THEN
       X_GEN_TAC `e:C` THEN DISCH_TAC THEN SIMP_TAC[th1; th2; ASSUME `(e:C) IN Y`])));
    (X_GEN_TAC `x:B->real` THEN DISCH_TAC THEN
     SUBGOAL_THEN `(x:B->real) IN S1` ASSUME_TAC THENL [USE_THEN "k1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     USE_THEN "k3" (MP_TAC o SPECL [`\i:B. --((x:B->real) i)`; `\d:B. --(&1) * (x:B->real) d`]) THEN
     ANTS_TAC THENL
      [CONJ_TAC THENL [USE_THEN "m1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN REAL_ARITH_TAC];
       DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
     USE_THEN "mul" (fun th -> MP_TAC(MP (SPECL [`--(&1)`; `x:B->real`] th) (ASSUME `(x:B->real) IN S1`))) THEN
     DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> REWRITE_TAC[RESTRICTION_EXTENSION] THEN
       X_GEN_TAC `e:C` THEN DISCH_TAC THEN SIMP_TAC[th1; th2; RESTRICTION; ASSUME `(e:C) IN Y`])) THEN
     REAL_ARITH_TAC);
    (REPEAT GEN_TAC THEN STRIP_TAC THEN
     SUBGOAL_THEN `(x:B->real) IN S1 /\ (y:B->real) IN S1` STRIP_ASSUME_TAC THENL
      [CONJ_TAC THEN USE_THEN "k1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     USE_THEN "k3" (MP_TAC o SPECL [`\i:B. (x:B->real) i + (y:B->real) i`; `\d:B. (x:B->real) d + (y:B->real) d`]) THEN
     ANTS_TAC THENL
      [CONJ_TAC THENL [USE_THEN "a1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REWRITE_TAC[]];
       DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
     USE_THEN "add" (fun th -> MP_TAC(MP (SPECL [`x:B->real`; `y:B->real`] th)
        (CONJ (ASSUME `(x:B->real) IN S1`) (ASSUME `(y:B->real) IN S1`)))) THEN
     DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> REWRITE_TAC[RESTRICTION_EXTENSION] THEN
       X_GEN_TAC `e:C` THEN DISCH_TAC THEN SIMP_TAC[th1; th2; RESTRICTION; ASSUME `(e:C) IN Y`])));
    (REPEAT GEN_TAC THEN STRIP_TAC THEN
     SUBGOAL_THEN `(x:B->real) IN S1` ASSUME_TAC THENL [USE_THEN "k1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     USE_THEN "k3" (MP_TAC o SPECL [`\i:B. a * (x:B->real) i`; `\d:B. a * (x:B->real) d`]) THEN
     ANTS_TAC THENL
      [CONJ_TAC THENL [USE_THEN "m1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REWRITE_TAC[]];
       DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
     USE_THEN "mul" (fun th -> MP_TAC(MP (SPECL [`a:real`; `x:B->real`] th) (ASSUME `(x:B->real) IN S1`))) THEN
     DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> REWRITE_TAC[RESTRICTION_EXTENSION] THEN
       X_GEN_TAC `e:C` THEN DISCH_TAC THEN SIMP_TAC[th1; th2; RESTRICTION; ASSUME `(e:C) IN Y`])));
    (MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
      [(REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN X_GEN_TAC `x:B->real` THEN DISCH_TAC THEN
     EXISTS_TAC `(h:(B->real)->(C->real)) (RESTRICTION X x)` THEN REWRITE_TAC[] THEN
     USE_THEN "into" MATCH_MP_TAC THEN USE_THEN "sat" MATCH_MP_TAC THEN EXISTS_TAC `x:B->real` THEN
     ASM_SIMP_TAC[RESTRICTION]);
       REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN X_GEN_TAC `z:C->real` THEN DISCH_TAC THEN
       USE_THEN "surj" (fun th -> MP_TAC(MP (SPEC `z:C->real` th) (ASSUME `(z:C->real) IN S2`))) THEN
       ASM_SMT_TAC[RESTRICTION_EXTENSION]]);
    ASM_SMT_TAC[RESTRICTION_EXTENSION]]));;

let TR_TENSOR_DIAGONAL_DISK_EULER_AMBIENT = prove
 (`!X:B->bool.
     module real_ring (product_group X (\i. ring_additive_group real_ring), (\a x. RESTRICTION X (\i. a * x i)))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`real_ring`; `X:B->bool`; `\i:B. ring_module real_ring`] MODULE_PRODUCT_MODULE) THEN
  REWRITE_TAC[MODULE_RING_MODULE] THEN
  REWRITE_TAC[product_module; ring_module; REAL_RING_CLAUSES]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_SUBSPACE_SUBMODULE_ALT = prove
 (`!(X:B->bool) (S:(B->real)->bool).
     (!x y. x IN S /\ y IN S ==> (\d. x d + y d) IN S) /\
     (!a x. x IN S ==> (\d. a * x d) IN S) /\ (?x. x IN S)
     ==> submodule real_ring (product_group X (\i. ring_additive_group real_ring), (\a x. RESTRICTION X (\i. a * x i)))
           (IMAGE (RESTRICTION X) S)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_SUBSPACE_SUBMODULE) THEN
  ASM_REWRITE_TAC[product_module; ring_module; REAL_RING_CLAUSES]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_SUBSET_EQ = prove
 (`!(X:B->bool) (S1:(B->real)->bool) (S2:(B->real)->bool).
     FINITE X /\
     (!x y. x IN S1 /\ y IN S1 ==> (\d. x d + y d) IN S1) /\
     (!a x. x IN S1 ==> (\d. a * x d) IN S1) /\ (?x. x IN S1) /\
     (!x y. x IN S2 /\ y IN S2 ==> (\d. x d + y d) IN S2) /\
     (!a x. x IN S2 ==> (\d. a * x d) IN S2) /\ (?x. x IN S2) /\
     (!x y. x IN S1 /\ (!d. d IN X ==> x d = y d) ==> y IN S1) /\
     (!x. x IN S1 ==> x IN S2) /\
     tr_tensor_diagonal_map_euler_finrank X S1 = tr_tensor_diagonal_map_euler_finrank X S2
     ==> !y. y IN S2 ==> y IN S1`,
  (REPEAT GEN_TAC THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "a1")
     (CONJUNCTS_THEN2 (LABEL_TAC "m1") (CONJUNCTS_THEN2 (LABEL_TAC "n1") (CONJUNCTS_THEN2 (LABEL_TAC "a2")
     (CONJUNCTS_THEN2 (LABEL_TAC "m2") (CONJUNCTS_THEN2 (LABEL_TAC "n2") (CONJUNCTS_THEN2 (LABEL_TAC "sat")
     (CONJUNCTS_THEN2 (LABEL_TAC "sub") (LABEL_TAC "dim")))))))))) THEN
   X_GEN_TAC `y:B->real` THEN DISCH_TAC THEN
   ASM_CASES_TAC `(y:B->real) IN S1` THEN ASM_REWRITE_TAC[] THEN
   SUBGOAL_THEN `~(RESTRICTION X (y:B->real) IN IMAGE (RESTRICTION X) S1)` ASSUME_TAC THENL
    [REWRITE_TAC[IN_IMAGE; RESTRICTION_EXTENSION] THEN
     DISCH_THEN(X_CHOOSE_THEN `x:B->real` STRIP_ASSUME_TAC) THEN
     UNDISCH_TAC `~((y:B->real) IN S1)` THEN REWRITE_TAC[] THEN
     USE_THEN "sat" MATCH_MP_TAC THEN EXISTS_TAC `x:B->real` THEN ASM_SMT_TAC[];
     ALL_TAC]) THEN
  (MP_TAC(ISPECL [`X:B->bool`; `S1:(B->real)->bool`] TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_MODULE) THEN
   ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
   MP_TAC(ISPECL [`X:B->bool`; `S2:(B->real)->bool`] TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_MODULE) THEN
   ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
   MP_TAC(ISPECL [`X:B->bool`; `S1:(B->real)->bool`] TR_TENSOR_DIAGONAL_DISK_EULER_SUBSPACE_SUBMODULE_ALT) THEN
   ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
   MP_TAC(ISPECL [`X:B->bool`; `S2:(B->real)->bool`] TR_TENSOR_DIAGONAL_DISK_EULER_SUBSPACE_SUBMODULE_ALT) THEN
   ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
   MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_AMBIENT) THEN DISCH_TAC) THEN
  (FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[finite_free_module] o check (fun th ->
     try fst(dest_const(fst(strip_comb(concl th)))) = "finite_free_module" &&
         free_in `S1:(B->real)->bool` (concl th) with Failure _ -> false)) THEN
   DISCH_THEN(X_CHOOSE_THEN `b1:(B->real)->bool` STRIP_ASSUME_TAC) THEN
   FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[finite_free_module] o check (fun th ->
     try fst(dest_const(fst(strip_comb(concl th)))) = "finite_free_module" &&
         free_in `S2:(B->real)->bool` (concl th) with Failure _ -> false)) THEN
   DISCH_THEN(X_CHOOSE_THEN `b2:(B->real)->bool` STRIP_ASSUME_TAC) THEN
   SUBGOAL_THEN `CARD (b1:(B->real)->bool) = CARD (b2:(B->real)->bool)` ASSUME_TAC THENL
    [ASM_SMT_TAC[MODULE_DIMENSION_EQ_CARD_GEN; TRIVIAL_RING_10; REAL_RING_CLAUSES]; ALL_TAC] THEN
   MP_TAC(ISPECL [`real_ring`; `product_group X (\i:B. ring_additive_group real_ring)`;
                  `(\a x. RESTRICTION X (\i:B. a * x i)):real->(B->real)->(B->real)`;
                  `IMAGE (RESTRICTION X) (S1:(B->real)->bool)`; `b1:(B->real)->bool`] MODULE_BASIS_SUBMODULE) THEN
   MP_TAC(ISPECL [`real_ring`; `product_group X (\i:B. ring_additive_group real_ring)`;
                  `(\a x. RESTRICTION X (\i:B. a * x i)):real->(B->real)->(B->real)`;
                  `IMAGE (RESTRICTION X) (S2:(B->real)->bool)`; `b2:(B->real)->bool`] MODULE_BASIS_SUBMODULE) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `module_independent real_ring
                   (product_group X (\i:B. ring_additive_group real_ring), (\a x. RESTRICTION X (\i. a * x i)))
                   (RESTRICTION X (y:B->real) INSERT b1)` ASSUME_TAC THENL
    [MATCH_MP_TAC MODULE_INDEPENDENT_INSERT THEN
     ASM_REWRITE_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP; REAL_RING_CLAUSES; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
     REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
     DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `m':B->real` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
     REWRITE_TAC[RESTRICTION_EXTENSION] THEN DISCH_TAC THEN
     UNDISCH_TAC `~((y:B->real) IN S1)` THEN REWRITE_TAC[] THEN
     USE_THEN "sat" MATCH_MP_TAC THEN EXISTS_TAC `\d:B. --(inv k) * (m':B->real) d` THEN CONJ_TAC THENL
      [USE_THEN "m1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
       X_GEN_TAC `d:B` THEN DISCH_TAC THEN
       FIRST_X_ASSUM(MP_TAC o SPEC `d:B`) THEN ASM_SIMP_TAC[RESTRICTION] THEN
       UNDISCH_TAC `~(k = &0)` THEN CONV_TAC REAL_FIELD];
     ALL_TAC] THEN
   MP_TAC(ISPECL [`real_ring`; `product_group X (\i:B. ring_additive_group real_ring)`;
                  `(\a x. RESTRICTION X (\i:B. a * x i)):real->(B->real)->(B->real)`;
                  `RESTRICTION X (y:B->real) INSERT b1`; `b2:(B->real)->bool`]
                 PID_INDEPENDENT_LE_SPAN) THEN
   ASM_SIMP_TAC[FIELD_IMP_PID; FIELD_REAL_RING; CARD_CLAUSES; INSERT_SUBSET] THEN
   SUBGOAL_THEN `~(RESTRICTION X (y:B->real) IN b1)` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN
   SUBGOAL_THEN `RESTRICTION X (y:B->real) IN IMAGE (RESTRICTION X) S2 /\ b1 SUBSET IMAGE (RESTRICTION X) (S2:(B->real)->bool)`
     (fun th -> REWRITE_TAC[th]) THENL
    [CONJ_TAC THENL [ASM_SMT_TAC[IN_IMAGE];
                     UNDISCH_TAC `b1 SUBSET IMAGE (RESTRICTION X) (S1:(B->real)->bool)` THEN
                     REWRITE_TAC[SUBSET; IN_IMAGE] THEN ASM_SMT_TAC[]];
     ARITH_TAC]));;

let TR_TENSOR_DIAGONAL_DISK_EULER_SPAN_LIFT = prove
 (`!(X:B->bool) (S:(B->real)->bool) (l:(B->real)->real) x1 bk.
     (!x y. x IN S /\ y IN S ==> (\d. x d + y d) IN S) /\
     (!a x. x IN S ==> (\d. a * x d) IN S) /\
     (!x y. x IN S /\ y IN S ==> l (\d. x d + y d) = l x + l y) /\
     (!a x. x IN S ==> l (\d. a * x d) = a * l x) /\
     x1 IN S /\ l x1 = &1 /\
     bk SUBSET group_carrier (product_group X (\i. ring_additive_group real_ring)) /\
     module_span real_ring (product_group X (\i. ring_additive_group real_ring), (\a x. RESTRICTION X (\i. a * x i))) bk =
     IMAGE (RESTRICTION X) {x | x IN S /\ l x = &0}
     ==> IMAGE (RESTRICTION X) S SUBSET
         module_span real_ring (product_group X (\i. ring_additive_group real_ring), (\a x. RESTRICTION X (\i. a * x i)))
           (RESTRICTION X x1 INSERT bk)`,
  (REPEAT GEN_TAC THEN
   DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1") (CONJUNCTS_THEN2 (LABEL_TAC "m1")
     (CONJUNCTS_THEN2 (LABEL_TAC "ladd") (CONJUNCTS_THEN2 (LABEL_TAC "lmul") STRIP_ASSUME_TAC)))) THEN
   ABBREV_TAC `G = product_group X (\i:B. ring_additive_group real_ring)` THEN
   ABBREV_TAC `sp = module_span real_ring (G,(\a x. RESTRICTION X (\i:B. a * x i))) (RESTRICTION X (x1:B->real) INSERT bk)` THEN
   SUBGOAL_THEN `submodule real_ring (G,(\a x. RESTRICTION X (\i:B. a * x i))) sp` ASSUME_TAC THENL
    [ASM_SMT_TAC[SUBMODULE_MODULE_SPAN; TR_TENSOR_DIAGONAL_DISK_EULER_AMBIENT]; ALL_TAC] THEN
   SUBGOAL_THEN `RESTRICTION X (x1:B->real) IN sp` ASSUME_TAC THENL
    [ASM_SMT_TAC[MODULE_SPAN_SUPERSET; PRODUCT_GROUP; RING_ADDITIVE_GROUP; REAL_RING_CLAUSES;
       RESTRICTION_IN_CARTESIAN_PRODUCT];
     ALL_TAC] THEN
   SUBGOAL_THEN `module_span real_ring (G,(\a x. RESTRICTION X (\i:B. a * x i))) bk SUBSET sp` ASSUME_TAC THENL
    [EXPAND_TAC "sp" THEN MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[]; ALL_TAC] THEN
   REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
   ABBREV_TAC `c = (l:(B->real)->real) w` THEN
   SUBGOAL_THEN `(\d:B. --c * (x1:B->real) d) IN S` ASSUME_TAC THENL
    [USE_THEN "m1" (fun th -> ASM_SIMP_TAC[]); ALL_TAC] THEN
   SUBGOAL_THEN `RESTRICTION X (\d:B. (w:B->real) d + --(c:real) * (x1:B->real) d) IN sp` ASSUME_TAC THENL
    [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
     ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `\d:B. w d + --c * (x1:B->real) d` THEN
     REWRITE_TAC[] THEN CONJ_TAC THENL
      [ASM_SMT_TAC[];
       USE_THEN "ladd" (fun th -> MP_TAC(MP (ISPECL [`w:B->real`; `\d:B. --c * (x1:B->real) d`] th)
         (CONJ (ASSUME `(w:B->real) IN S`) (ASSUME `(\d:B. --c * (x1:B->real) d) IN S`)))) THEN
       USE_THEN "lmul" (fun th -> REWRITE_TAC[MP (ISPECL [`--c:real`; `x1:B->real`] th) (ASSUME `(x1:B->real) IN S`)]) THEN
       ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
     ALL_TAC]) THEN
  (FIRST_ASSUM(MP_TAC o REWRITE_RULE[submodule] o check (fun th ->
         try fst(dest_const(fst(strip_comb(concl th)))) = "submodule" with Failure _ -> false)) THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL [`c:real`; `RESTRICTION X (x1:B->real)`])) THEN
   ASM_REWRITE_TAC[REAL_RING_CLAUSES; IN_UNIV] THEN DISCH_TAC THEN
   MP_TAC(ISPECL [`G:(B->real)group`; `sp:(B->real)->bool`; `RESTRICTION X (\d:B. (w:B->real) d + --(c:real) * (x1:B->real) d)`;
                  `RESTRICTION X (\i:B. (c:real) * RESTRICTION X (x1:B->real) i)`] IN_SUBGROUP_MUL) THEN
   ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC(SET_RULE `!x y s. (x:B->real) = y ==> x IN s ==> y IN s`) THEN
   EXPAND_TAC "G" THEN SIMP_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP; REAL_RING_CLAUSES;
     RESTRICTION_EXTENSION; RESTRICTION] THEN REAL_ARITH_TAC));;

let TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_FUNCTIONAL = prove
 (`!(X:B->bool) (S:(B->real)->bool) (l:(B->real)->real).
     FINITE X /\
     (!x y. x IN S /\ y IN S ==> (\d. x d + y d) IN S) /\
     (!a x. x IN S ==> (\d. a * x d) IN S) /\
     (!x y. x IN S /\ (!d. d IN X ==> x d = y d) ==> y IN S) /\
     (!x y. x IN S /\ y IN S ==> l (\d. x d + y d) = l x + l y) /\
     (!a x. x IN S ==> l (\d. a * x d) = a * l x) /\
     (!x y. x IN S /\ y IN S /\ (!d. d IN X ==> x d = y d) ==> l x = l y) /\
     (?x. x IN S /\ l x = &1)
     ==> tr_tensor_diagonal_map_euler_finrank X S =
         tr_tensor_diagonal_map_euler_finrank X {x | x IN S /\ l x = &0} + 1`,
  (REPEAT GEN_TAC THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "a1")
     (CONJUNCTS_THEN2 (LABEL_TAC "m1") (CONJUNCTS_THEN2 (LABEL_TAC "sat")
     (CONJUNCTS_THEN2 (LABEL_TAC "ladd") (CONJUNCTS_THEN2 (LABEL_TAC "lmul")
     (CONJUNCTS_THEN2 (LABEL_TAC "lresp") (X_CHOOSE_THEN `x1:B->real` STRIP_ASSUME_TAC)))))))) THEN
   ABBREV_TAC `K = {x:B->real | x IN S /\ l x = &0}` THEN
   SUBGOAL_THEN `(!x y. x IN K /\ y IN K ==> (\d:B. x d + y d) IN K) /\
                 (!a x. x IN K ==> (\d:B. a * x d) IN K) /\ (?x:B->real. x IN K) /\
                 (!x:B->real. x IN K ==> x IN S) /\
                 (!x y. x IN K /\ (!d:B. d IN X ==> x d = y d) ==> y IN K)` STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "K" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
      [REPEAT GEN_TAC THEN ASM_SMT_TAC[];
       REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "m1" (fun th -> ASM_SIMP_TAC[]) THEN
       REAL_ARITH_TAC;
       EXISTS_TAC `\d:B. &0 * (x1:B->real) d` THEN USE_THEN "m1" (fun th -> ASM_SIMP_TAC[]) THEN
       REAL_ARITH_TAC;
       SIMP_TAC[];
       REPEAT GEN_TAC THEN ASM_SMT_TAC[]];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `?x:B->real. x IN S` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
   MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_MODULE) THEN
   ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
   MP_TAC(ISPECL [`X:B->bool`; `K:(B->real)->bool`] TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_MODULE) THEN
   ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
   MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_SUBSPACE_SUBMODULE_ALT) THEN
   ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
   MP_TAC(ISPECL [`X:B->bool`; `K:(B->real)->bool`] TR_TENSOR_DIAGONAL_DISK_EULER_SUBSPACE_SUBMODULE_ALT) THEN
   ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
   MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_AMBIENT) THEN DISCH_TAC THEN
   FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[finite_free_module] o check (fun th ->
     try fst(dest_const(fst(strip_comb(concl th)))) = "finite_free_module" &&
         free_in `K:(B->real)->bool` (concl th) with Failure _ -> false)) THEN
   DISCH_THEN(X_CHOOSE_THEN `bk:(B->real)->bool` STRIP_ASSUME_TAC) THEN
   MP_TAC(ISPECL [`real_ring`;
        `(subgroup_generated (product_group X (\i:B. ring_additive_group real_ring)) (IMAGE (RESTRICTION X) (K:(B->real)->bool)),
          (\a x. RESTRICTION X (\i. a * x i))):((B->real)group#(real->(B->real)->(B->real)))`;
        `bk:(B->real)->bool`] MODULE_DIMENSION_EQ_CARD_GEN) THEN
   ASM_REWRITE_TAC[TRIVIAL_RING_10; REAL_RING_CLAUSES; REAL_OF_NUM_EQ;
                   ARITH_EQ] THEN
   MP_TAC(ISPECL [`real_ring`; `product_group X (\i:B. ring_additive_group real_ring)`;
                  `(\a x. RESTRICTION X (\i:B. a * x i)):real->(B->real)->(B->real)`;
                  `IMAGE (RESTRICTION X) (K:(B->real)->bool)`; `bk:(B->real)->bool`] MODULE_BASIS_SUBMODULE) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   SUBGOAL_THEN `~(RESTRICTION X (x1:B->real) IN IMAGE (RESTRICTION X) K)` ASSUME_TAC THENL
    [REWRITE_TAC[IN_IMAGE; RESTRICTION_EXTENSION] THEN DISCH_THEN(X_CHOOSE_THEN `k:B->real` STRIP_ASSUME_TAC) THEN
     SUBGOAL_THEN `(l:(B->real)->real) x1 = l k` MP_TAC THENL
      [USE_THEN "lresp" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
       UNDISCH_TAC `(k:B->real) IN K` THEN EXPAND_TAC "K" THEN ASM_SMT_TAC[]];
     ALL_TAC]) THEN
  (SUBGOAL_THEN
    `module_basis real_ring
       (subgroup_generated (product_group X (\i:B. ring_additive_group real_ring)) (IMAGE (RESTRICTION X) S),
        (\a x. RESTRICTION X (\i. a * x i)))
       (RESTRICTION X (x1:B->real) INSERT bk)` ASSUME_TAC) THENL
  [(ASM_SIMP_TAC[MODULE_BASIS_SUBMODULE] THEN
   SUBGOAL_THEN `(bk:(B->real)->bool) SUBSET IMAGE (RESTRICTION X) S` ASSUME_TAC THENL
    [UNDISCH_TAC `(bk:(B->real)->bool) SUBSET IMAGE (RESTRICTION X) K` THEN
     REWRITE_TAC[SUBSET; IN_IMAGE] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN `RESTRICTION X (x1:B->real) IN IMAGE (RESTRICTION X) S` ASSUME_TAC THENL
    [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
   REPEAT CONJ_TAC) THENL
   [(ASM_REWRITE_TAC[INSERT_SUBSET]);
    (MATCH_MP_TAC MODULE_INDEPENDENT_INSERT THEN
   ASM_REWRITE_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP; REAL_RING_CLAUSES; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
   REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
   DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `m':B->real` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
   REWRITE_TAC[RESTRICTION_EXTENSION] THEN DISCH_TAC THEN
   SUBGOAL_THEN `(m':B->real) IN S /\ l m' = &0` STRIP_ASSUME_TAC THENL
    [UNDISCH_TAC `(m':B->real) IN K` THEN EXPAND_TAC "K" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
   SUBGOAL_THEN `(l:(B->real)->real) (\d. k * x1 d + m' d) = l (\d. &0 * x1 d)` MP_TAC THENL
    [USE_THEN "lresp" MATCH_MP_TAC THEN
     REPEAT CONJ_TAC THENL
      [USE_THEN "a1" (fun th -> MATCH_MP_TAC(REWRITE_RULE[] (SPECL [`\d:B. k * (x1:B->real) d`; `m':B->real`] th))) THEN
       USE_THEN "m1" (fun th -> ASM_SIMP_TAC[]);
       USE_THEN "m1" (fun th -> ASM_SIMP_TAC[]);
       X_GEN_TAC `d:B` THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `d:B`) THEN
       ASM_SIMP_TAC[RESTRICTION] THEN REAL_ARITH_TAC];
     ALL_TAC] THEN
   USE_THEN "lmul" (fun th -> ASM_SIMP_TAC[]) THEN
   UNDISCH_TAC `~(k = &0)` THEN REAL_ARITH_TAC);
    (MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
    [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC(SET_RULE `!s t u. (s:(B->real)->bool) SUBSET t ==> u INTER s SUBSET t`) THEN ASM_REWRITE_TAC[INSERT_SUBSET];
     MATCH_MP_TAC TR_TENSOR_DIAGONAL_DISK_EULER_SPAN_LIFT THEN EXISTS_TAC `l:(B->real)->real` THEN
     ASM_REWRITE_TAC[] THEN
     UNDISCH_TAC `(bk:(B->real)->bool) SUBSET IMAGE (RESTRICTION X) K` THEN
     REWRITE_TAC[SUBSET; PRODUCT_GROUP; RING_ADDITIVE_GROUP; REAL_RING_CLAUSES; IN_IMAGE] THEN
     SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT]])];
   (MP_TAC(ISPECL [`real_ring`;
        `(subgroup_generated (product_group X (\i:B. ring_additive_group real_ring)) (IMAGE (RESTRICTION X) (S:(B->real)->bool)),
          (\a x. RESTRICTION X (\i. a * x i))):((B->real)group#(real->(B->real)->(B->real)))`;
        `RESTRICTION X (x1:B->real) INSERT bk`]
       MODULE_DIMENSION_EQ_CARD_GEN) THEN
   ASM_REWRITE_TAC[TRIVIAL_RING_10; REAL_RING_CLAUSES; REAL_OF_NUM_EQ;
                   ARITH_EQ; FINITE_INSERT] THEN
   DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[CARD_CLAUSES] THEN
   COND_CASES_TAC THENL [ASM SET_TAC[]; ARITH_TAC])]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_KERNEL_AUX = prove
 (`!(X:B->bool) (S:(B->real)->bool) (L:(B->real)->C->real).
     FINITE X /\
     (!x y. x IN S /\ y IN S ==> (\d. x d + y d) IN S) /\
     (!a x. x IN S ==> (\d. a * x d) IN S) /\
     (!x y. x IN S /\ (!d. d IN X ==> x d = y d) ==> y IN S)
     ==> !Z. FINITE Z
             ==> (!x y. x IN S /\ y IN S ==> !z. z IN Z ==> L (\d. x d + y d) z = L x z + L y z) /\
                 (!a x. x IN S ==> !z. z IN Z ==> L (\d. a * x d) z = a * L x z) /\
                 (!x y. x IN S /\ y IN S /\ (!d. d IN X ==> x d = y d) ==> !z. z IN Z ==> L x z = L y z) /\
                 (!f. ?x. x IN S /\ !z. z IN Z ==> L x z = f z)
                 ==> tr_tensor_diagonal_map_euler_finrank X S =
                     tr_tensor_diagonal_map_euler_finrank X {x | x IN S /\ !z. z IN Z ==> L x z = &0} + CARD Z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "a1")
    (CONJUNCTS_THEN2 (LABEL_TAC "m1") (LABEL_TAC "sat")))) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[NOT_IN_EMPTY; CARD_CLAUSES; ADD_CLAUSES] THEN
    AP_TERM_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z0:C`; `Z:C->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ladd") (CONJUNCTS_THEN2 (LABEL_TAC "lmul")
    (CONJUNCTS_THEN2 (LABEL_TAC "lresp") (LABEL_TAC "lsurj")))) THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "ladd" (fun th -> ASM_MESON_TAC[th; IN_INSERT]);
      REPEAT STRIP_TAC THEN USE_THEN "lmul" (fun th -> ASM_MESON_TAC[th; IN_INSERT]);
      REPEAT STRIP_TAC THEN USE_THEN "lresp" (fun th -> ASM_SMT_TAC[IN_INSERT]);
      X_GEN_TAC `f:C->real` THEN USE_THEN "lsurj" (MP_TAC o SPEC `f:C->real`) THEN MESON_TAC[IN_INSERT]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`X:B->bool`; `{x | x IN S /\ !z. z IN Z ==> (L:(B->real)->C->real) x z = &0}`;
                 `\x:B->real. (L:(B->real)->C->real) x z0`] TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_FUNCTIONAL) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[IN_INSERT];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[IN_INSERT];
      REPEAT STRIP_TAC THEN USE_THEN "ladd" (fun th -> ASM_SIMP_TAC[IN_INSERT]);
      REPEAT STRIP_TAC THEN USE_THEN "lmul" (fun th -> ASM_SIMP_TAC[IN_INSERT]);
      REPEAT STRIP_TAC THEN USE_THEN "lresp" (fun th -> ASM_SMT_TAC[IN_INSERT]);
      USE_THEN "lsurj" (MP_TAC o SPEC `\z:C. if z = z0 then &1 else &0`) THEN ASM_SMT_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `{x | (x IN S /\ (!z. z IN Z ==> (L:(B->real)->C->real) x z = &0)) /\ L x z0 = &0} =
                {x | x IN S /\ (!z. z IN z0 INSERT Z ==> L x z = &0)}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_CLAUSES] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_DISK_EULER_LIST_SUM_SEQ = prove
 (`!(p:num->real^N) n. tr_tensor_diagonal_map_list_sum (list_of_seq p n) = vsum {i | i < n} p`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[list_of_seq; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES;
    TR_TENSOR_DIAGONAL_MAP_LIST_SUM_APPEND; NUMSEG_CLAUSES_LT; VSUM_CLAUSES; FINITE_NUMSEG_LT;
    IN_ELIM_THM; LT_REFL] THEN VECTOR_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_DISK_EULER_TELESCOPE = prove
 (`!(z:num->real) x n. (!i. i < n ==> z (SUC i) - z i = x i) ==> z n = z 0 + sum {i | i < n} x`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[SUM_CLAUSES_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_AREA_AUX = prove
 (`!(p:num->real^2) (z:num->real) n.
     (!i. i < n ==> z (SUC i) - z i = p i$1)
     ==> tr_tensor_diagonal_map_area (list_of_seq p (SUC n)) +
         (&2 * z 0 + sum {i | i < SUC n} (\i. p i$1)) * sum {i | i < SUC n} (\i. p i$2) =
         sum {i | i < SUC n} (\i. (&2 * z i + p i$1) * p i$2)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[list_of_seq; APPEND; SUM_CLAUSES_NUMSEG_LT; TR_TENSOR_DIAGONAL_MAP_AREA_SINGLETON] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  MP_TAC(ISPECL [`z:num->real`; `\i. (p:num->real^2) i$1`; `SUC n`] TR_TENSOR_DIAGONAL_DISK_EULER_TELESCOPE) THEN
  ABBREV_TAC `m = SUC n` THEN
  REWRITE_TAC[list_of_seq; TR_TENSOR_DIAGONAL_MAP_AREA_APPEND; TR_TENSOR_DIAGONAL_MAP_AREA_SINGLETON;
              TR_TENSOR_DIAGONAL_DISK_EULER_LIST_SUM_SEQ; TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES; VECTOR_ADD_RID;
              tr_tensor_diagonal_map_wedge; VSUM_COMPONENT; SUM_CLAUSES_NUMSEG_LT] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_OUTER_FORMULA = prove
 (`!b (t:num->A#num) (u:A#num->real^2) (z:num->real).
     0 < b /\
     (!i. i < b ==> u (t i)$1 = z ((i + 1) MOD b) - z i) /\
     sum {i | i < b} (\i. u (t i)$2) = &0
     ==> tr_tensor_diagonal_map_area (MAP u (list_of_seq t b)) =
         sum {i | i < b} (\i. (z i + z ((i + 1) MOD b)) * u (t i)$2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MAP_LIST_OF_SEQ] THEN
  MP_TAC(ISPECL [`(u:A#num->real^2) o (t:num->A#num)`; `z:num->real`; `b - 1`] TR_TENSOR_DIAGONAL_DISK_EULER_AREA_AUX) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[o_THM; MOD_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `SUC (b - 1) = b` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[o_THM; REAL_MUL_RZERO; REAL_ADD_RID] THEN ASM_SMT_TAC[SUM_EQ]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_SUM_DART = prove
 (`!(V:A->bool) (f:A#num->real).
     FINITE V ==> sum (tr_tensor_diagonal_dart V) f = sum V (\v. sum tr_tensor_diagonal_port (\p. f (v,p)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SUM_SUM_PRODUCT; tr_tensor_diagonal_port; FINITE_NUMSEG_LT; tr_tensor_diagonal_dart;
    CROSS] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_TOTAL_FORMULA = prove
 (`!(V:A->bool) (u:A#num->real^2) (c:A#num->real).
     FINITE V /\
     (!v. v IN V ==> sum tr_tensor_diagonal_port (\p. u (v,p)$2) = &0) /\
     (!d. d IN tr_tensor_diagonal_dart V ==> u d$1 = c (tr_tensor_diagonal_map_euler_rot d) - c d)
     ==> tr_tensor_diagonal_map_total_area V u =
         sum (tr_tensor_diagonal_dart V) (\d. (c d + c (tr_tensor_diagonal_map_euler_rot d)) * u d$2)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_SUM_DART; tr_tensor_diagonal_map_total_area] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `(v:A,0)` th) THEN MP_TAC(SPEC `(v:A,1)` th) THEN
                          MP_TAC(SPEC `(v:A,2)` th) THEN MP_TAC(SPEC `(v:A,3)` th)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:A`) THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; ARITH; TR_TENSOR_DIAGONAL_DISK_EULER_PORT_SUM;
                  tr_tensor_diagonal_map_euler_rot] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[tr_tensor_diagonal_map_vertex_area; TR_TENSOR_DIAGONAL_MAP_AREA_CONS; TR_TENSOR_DIAGONAL_MAP_AREA_NIL;
              TR_TENSOR_DIAGONAL_MAP_LIST_SUM_CLAUSES; tr_tensor_diagonal_map_wedge; VECTOR_ADD_COMPONENT;
              VEC_COMPONENT] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) && is_var(rand(concl th)) = false &&
     rand(concl th) = `&0`)) THEN
  CONV_TAC REAL_RING);;

let TR_TENSOR_DIAGONAL_DISK_EULER_SUM_BOUNDARY = prove
 (`!b (V:A->bool) g t (f:A#num->real).
     FINITE V /\ tr_tensor_diagonal_map_euler_net b V g t /\
     (!d. d IN tr_tensor_diagonal_dart V /\ ~MEM d (list_of_seq t b) ==> f (g d) = --(f d))
     ==> sum (tr_tensor_diagonal_dart V) f = sum {i | i < b} (\i. f (t i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:A->bool`; `g:A#num->A#num`; `list_of_seq (t:num->A#num) b`; `\d:A#num. lift (f d)`]
    TR_TENSOR_DIAGONAL_MAP_SUM_BOUNDARY_EQ) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_map_euler_net; TR_TENSOR_DIAGONAL_DISK_EULER_NODUP;
                TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ; LIFT_NEG];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MAP_LIST_OF_SEQ; TR_TENSOR_DIAGONAL_DISK_EULER_LIST_SUM_SEQ; o_DEF;
    GSYM(REWRITE_RULE[o_DEF] LIFT_SUM); GSYM TR_TENSOR_DIAGONAL_DISK_EULER_SUM_DART; LIFT_EQ] THEN
  MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_NET_BASICS = prove
 (`!b (V:A->bool) g t.
     tr_tensor_diagonal_map_euler_net b V g t
     ==> (!i. i < b ==> t i IN tr_tensor_diagonal_dart V /\ g (t i) = t i) /\
         (!i j. i < b /\ j < b /\ t i = t j ==> i = j) /\
         (!d. d IN tr_tensor_diagonal_dart V
              ==> tr_tensor_diagonal_map_euler_rot d IN tr_tensor_diagonal_dart V /\
                  FST (tr_tensor_diagonal_map_euler_rot d) = FST d) /\
         (!d. d IN tr_tensor_diagonal_dart V ==> tr_tensor_diagonal_map_euler_face g d IN tr_tensor_diagonal_dart V) /\
         (!d. d IN tr_tensor_diagonal_dart V ==> tr_tensor_diagonal_map_euler_face g (g d) = tr_tensor_diagonal_map_euler_rot d) /\
         tr_tensor_diagonal_map_preconn V g`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_NET_FACTS; tr_tensor_diagonal_map_euler_net;
    TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_map_euler_rot;
      tr_tensor_diagonal_map_euler_face]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_D_INJ = prove
 (`!b (V:A->bool) g t (c:A#num->real).
     tr_tensor_diagonal_map_euler_net b V g t /\ 0 < b /\ c IN tr_tensor_diagonal_map_euler_net_C b V g t /\
     (!d. d IN tr_tensor_diagonal_dart V ==> c (tr_tensor_diagonal_map_euler_rot d) = c d) /\ c (t 0) = &0
     ==> !d. d IN tr_tensor_diagonal_dart V ==> c d = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_NET_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_NET_BASICS) THEN
  SUBGOAL_THEN `!d:A#num. d IN tr_tensor_diagonal_dart V ==> (c:A#num->real) d = c (FST d,0)` (LABEL_TAC "port") THENL
   [REWRITE_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_MAP_IN_DART] THEN
    MAP_EVERY X_GEN_TAC [`v:A`; `p:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!q. q < 4 ==> (c:A#num->real) (tr_tensor_diagonal_map_euler_rot (v:A,q)) = c (v,q)` MP_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART];
      REWRITE_TAC[tr_tensor_diagonal_map_euler_rot]] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v i. v IN V /\ i < 4 ==> (c:A#num->real) (FST ((g:A#num->A#num) (v,i)),0) = c (v:A,0)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(v:A,i) IN tr_tensor_diagonal_dart V` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(c:A#num->real) ((g:A#num->A#num) (v,i))` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "port" MATCH_MP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(c:A#num->real) (v:A,i:num)` THEN CONJ_TAC THENL
     [ALL_TAC; USE_THEN "port" (fun th -> ASM_SIMP_TAC[])] THEN
    UNDISCH_TAC `(c:A#num->real) IN tr_tensor_diagonal_map_euler_net_C b V g t` THEN
    REWRITE_TAC[tr_tensor_diagonal_map_euler_net_C; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:num->A#num) 0 IN tr_tensor_diagonal_dart V` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FST ((t:num->A#num) 0) IN V` ASSUME_TAC THENL
   [UNDISCH_TAC `(t:num->A#num) 0 IN tr_tensor_diagonal_dart V` THEN SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:A. w IN V ==> (c:A#num->real) (w,0) = c (FST ((t:num->A#num) 0),0)` ASSUME_TAC THENL
   [X_GEN_TAC `w:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`g:A#num->A#num`; `FST ((t:num->A#num) 0)`; `w:A`;
                   `\x:A. x IN V /\ (c:A#num->real) (x,0) = c (FST ((t:num->A#num) 0),0)`] TR_TENSOR_DIAGONAL_MAP_REACH_INDUCT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_map_preconn];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(v:A,i) IN tr_tensor_diagonal_dart V` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART]; ALL_TAC] THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART]];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_SUM_PORT_SINGLE = prove
 (`!(V:A->bool) d v. d IN tr_tensor_diagonal_dart V
     ==> sum tr_tensor_diagonal_port (\p. if (v,p) = d then &1 else &0) = if v = FST d then &1 else &0`,
  REWRITE_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_MAP_IN_DART; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`V:A->bool`; `w:A`; `q:num`; `v:A`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `v:A = w` THEN ASM_SIMP_TAC[SUM_0; SUM_DELTA; tr_tensor_diagonal_port;
    IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_SPIKES = prove
 (`!b (V:A->bool) g t.
     tr_tensor_diagonal_map_euler_net b V g t
     ==> (!i. i < b ==> (\e. if e = t i then &1 else &0) IN tr_tensor_diagonal_map_euler_net_A b V g t) /\
         (!d. d IN tr_tensor_diagonal_dart V
              ==> (\e. (if e = d then &1 else &0) - (if e = g d then &1 else &0)) IN
                  tr_tensor_diagonal_map_euler_net_A b V g t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_NET_FACTS) THEN
  REWRITE_TAC[tr_tensor_diagonal_map_euler_net_A; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ]; ASM_SMT_TAC[]]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_FINITE_PORT = prove
 (`FINITE tr_tensor_diagonal_port`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_PORT; FINITE_INSERT; FINITE_EMPTY]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_A_LINEAR = prove
 (`!b (V:A->bool) g t.
     (!x y. x IN tr_tensor_diagonal_map_euler_net_A b V g t /\ y IN tr_tensor_diagonal_map_euler_net_A b V g t
            ==> (\e. x e - y e) IN tr_tensor_diagonal_map_euler_net_A b V g t /\
                (\e. x e + y e) IN tr_tensor_diagonal_map_euler_net_A b V g t) /\
     (!a x. x IN tr_tensor_diagonal_map_euler_net_A b V g t ==> (\e. a * x e) IN tr_tensor_diagonal_map_euler_net_A b V g t) /\
     (\e. &0) IN tr_tensor_diagonal_map_euler_net_A b V g t`,
  REWRITE_TAC[tr_tensor_diagonal_map_euler_net_A; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_RANGE_SINGLE = prove
 (`!b (V:A->bool) g t.
     0 < b /\ tr_tensor_diagonal_map_euler_net b V g t
     ==> !w. w IN V ==> ?z. z IN tr_tensor_diagonal_map_euler_net_A b V g t /\
                          !v. v IN V ==> sum tr_tensor_diagonal_port (\p. z (v,p)) = if v = w then &1 else &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_NET_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_NET_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_SPIKES) THEN
  SUBGOAL_THEN `(t:num->A#num) 0 IN tr_tensor_diagonal_dart V` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FST ((t:num->A#num) 0) IN V` ASSUME_TAC THENL
   [UNDISCH_TAC `(t:num->A#num) 0 IN tr_tensor_diagonal_dart V` THEN SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART]; ALL_TAC] THEN
  X_GEN_TAC `w:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`g:A#num->A#num`; `FST ((t:num->A#num) 0)`; `w:A`;
                 `\x:A. x IN V /\ ?z. z IN tr_tensor_diagonal_map_euler_net_A b V g t /\
                          !v. v IN V ==> sum tr_tensor_diagonal_port (\p. z (v,p)) = if v = x then &1 else &0`]
    TR_TENSOR_DIAGONAL_MAP_REACH_INDUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_map_preconn];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_SUM_PORT_SINGLE];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `z:A#num->real` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `(g:A#num->A#num) (v,i) IN tr_tensor_diagonal_dart V` ASSUME_TAC THENL
    [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART]; ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(g:A#num->A#num) (v,i) IN tr_tensor_diagonal_dart V` THEN SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART];
      ALL_TAC] THEN
    EXISTS_TAC `\e:A#num. z e - ((if e = (v,i) then &1 else &0) - (if e = (g:A#num->A#num) (v,i) then &1 else &0))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_A_LINEAR; TR_TENSOR_DIAGONAL_MAP_IN_DART];
      X_GEN_TAC `u:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[SUM_SUB;
        TR_TENSOR_DIAGONAL_DISK_EULER_FINITE_PORT;
        TR_TENSOR_DIAGONAL_DISK_EULER_SUM_PORT_SINGLE; TR_TENSOR_DIAGONAL_MAP_IN_DART] THEN
      REPEAT COND_CASES_TAC THEN REAL_ARITH_TAC]]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_ZZ = prove
 (`!b (V:A->bool) g t.
     0 < b /\ tr_tensor_diagonal_map_euler_net b V g t
     ==> ?zz. !w. w IN V ==> zz w IN tr_tensor_diagonal_map_euler_net_A b V g t /\
                            !v. v IN V ==> sum tr_tensor_diagonal_port (\p. zz w (v,p)) = if v = w then &1 else &0`,
  SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_RANGE_SINGLE]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_SUM_DELTA_ALT = prove
 (`!(s:A->bool) (f:A->real) v. v IN s ==> sum s (\w. if v = w then f w else &0) = f v`,
  ASM_SMT_TAC[SUM_EQ; SUM_DELTA]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_B_SURJ = prove
 (`!b (V:A->bool) g t.
     FINITE V /\ 0 < b /\ tr_tensor_diagonal_map_euler_net b V g t
     ==> !f. ?x. x IN tr_tensor_diagonal_map_euler_net_A b V g t /\
                 !v. v IN V ==> sum tr_tensor_diagonal_port (\p. x (v,p)) = f v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_ZZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `zz:A->A#num->real` (LABEL_TAC "zz")) THEN
  X_GEN_TAC `f:A->real` THEN EXISTS_TAC `\d:A#num. sum V (\w. (f:A->real) w * zz w d)` THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_map_euler_net_A; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM SUM_NEG] THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `w:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "zz" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(w:A) IN V`))) THEN
    REWRITE_TAC[tr_tensor_diagonal_map_euler_net_A; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `v:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_FINITE_PORT] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SUM_LMUL] THEN
    TRANS_TAC EQ_TRANS `sum V (\w:A. (f:A->real) w * (if v = w then &1 else &0))` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_EQ];
      ASM_SIMP_TAC[COND_RAND; REAL_MUL_RZERO; REAL_MUL_RID;
        TR_TENSOR_DIAGONAL_DISK_EULER_SUM_DELTA_ALT]]]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_SUM_MUL_DELTA = prove
 (`!(s:A->bool) (f:A->real) a. FINITE s ==> sum s (\x. f x * (if x = a then &1 else &0)) = if a IN s then f a else &0`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `sum s (\x:A. if x = a then (f:A->real) a else &0)` THEN ASM_SMT_TAC[SUM_EQ;
    SUM_DELTA]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_EXACT_DISCREPANCY = prove
 (`!b (V:A->bool) g t (a:A#num->real) (w:num->real).
     FINITE V /\ 0 < b /\ tr_tensor_diagonal_map_euler_net b V g t /\
     (!y. y IN tr_tensor_diagonal_map_euler_net_A b V g t /\
          (!v. v IN V ==> sum tr_tensor_diagonal_port (\p. y (v,p)) = &0)
          ==> sum (tr_tensor_diagonal_dart V) (\d. a d * y d) = sum {i | i < b} (\i. w i * y (t i)))
     ==> ?s. (!i. i < b ==> a (t i) - w i = s (FST (t i))) /\
             (!d. d IN tr_tensor_diagonal_dart V ==> a d - a (g d) = s (FST d) - s (FST (g d)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_NET_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_NET_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_SPIKES) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_A_LINEAR) THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_ZZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `zz:A->A#num->real` (LABEL_TAC "zz")) THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_dart (V:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_FINITE_DART]; ALL_TAC] THEN
  ABBREV_TAC `disc = \y:A#num->real. sum (tr_tensor_diagonal_dart V) (\d. (a:A#num->real) d * y d) -
                                     sum {i | i < b} (\i. (w:num->real) i * y ((t:num->A#num) i))` THEN
  SUBGOAL_THEN `!y1 y2. disc (\e:A#num. y1 e - y2 e) = (disc:(A#num->real)->real) y1 - disc y2` (LABEL_TAC "dsub") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "disc" THEN
    ASM_SIMP_TAC[REAL_SUB_LDISTRIB; SUM_SUB; FINITE_NUMSEG_LT] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y1 y2. y1 IN tr_tensor_diagonal_map_euler_net_A b V g t /\ y2 IN tr_tensor_diagonal_map_euler_net_A b V g t /\
                        (!v. v IN V ==> sum tr_tensor_diagonal_port (\p. y1 (v,p)) = sum tr_tensor_diagonal_port (\p. y2 (v,p)))
                        ==> (disc:(A#num->real)->real) y1 = disc y2` (LABEL_TAC "dk") THENL
   [REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN USE_THEN "dsub" (fun th -> REWRITE_TAC[GSYM th]) THEN
    EXPAND_TAC "disc" THEN ASM_SIMP_TAC[REAL_SUB_0; SUM_SUB;
      TR_TENSOR_DIAGONAL_DISK_EULER_FINITE_PORT];
    ALL_TAC] THEN
  EXISTS_TAC `\v:A. (disc:(A#num->real)->real) (zz v)` THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:num->A#num) i IN tr_tensor_diagonal_dart V /\ FST (t i) IN V` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(disc:(A#num->real)->real) (\e. if e = (t:num->A#num) (i:num) then &1 else &0)` THEN CONJ_TAC THENL
     [EXPAND_TAC "disc" THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_SUM_MUL_DELTA] THEN
      SUBGOAL_THEN `sum {j | j < b} (\j. (w:num->real) j * (if (t:num->A#num) j = t i then &1 else &0)) = w i`
        (fun th -> REWRITE_TAC[th]) THEN
      TRANS_TAC EQ_TRANS `sum {j | j < b} (\j. (w:num->real) j * (if j = i then &1 else &0))` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[SUM_EQ];
        ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_SUM_MUL_DELTA; FINITE_NUMSEG_LT; IN_ELIM_THM]];
      USE_THEN "dk" MATCH_MP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_SUM_PORT_SINGLE]];
    X_GEN_TAC `d:A#num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:A#num->A#num) d IN tr_tensor_diagonal_dart V /\ g (g d) = d /\ FST d IN V /\ FST (g d) IN V`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART]; ALL_TAC] THEN
    USE_THEN "dsub" (fun th -> REWRITE_TAC[GSYM th]) THEN
    TRANS_TAC EQ_TRANS `(disc:(A#num->real)->real) (\e. (if e = d then &1 else &0) - (if e = (g:A#num->A#num) d then &1 else &0))` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "disc" THEN REWRITE_TAC[REAL_SUB_LDISTRIB] THEN
      ASM_SIMP_TAC[SUM_SUB; FINITE_NUMSEG_LT; TR_TENSOR_DIAGONAL_DISK_EULER_SUM_MUL_DELTA] THEN
      SUBGOAL_THEN `sum {i | i < b} (\i. (w:num->real) i * (if (t:num->A#num) i = d then &1 else &0)) =
                    sum {i | i < b} (\i. w i * (if t i = (g:A#num->A#num) d then &1 else &0))` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SMT_TAC[SUM_EQ]; ASM_SMT_TAC[]];
      USE_THEN "dk" MATCH_MP_TAC THEN
      USE_THEN "zz" (fun th -> MP_TAC(MATCH_MP th (ASSUME `FST (d:A#num) IN V`)) THEN
                               MP_TAC(MATCH_MP th (ASSUME `FST ((g:A#num->A#num) d) IN V`))) THEN
      REPEAT STRIP_TAC THENL
       [ASM_SIMP_TAC[];
        ACCEPT_TAC(CONJUNCT1(MP (ISPECL [`(zz:A->A#num->real) (FST (d:A#num))`; `(zz:A->A#num->real) (FST ((g:A#num->A#num) d))`]
          (CONJUNCT1(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_A_LINEAR)))
          (CONJ (ASSUME `(zz:A->A#num->real) (FST (d:A#num)) IN tr_tensor_diagonal_map_euler_net_A b V g t`)
                (ASSUME `(zz:A->A#num->real) (FST ((g:A#num->A#num) d)) IN tr_tensor_diagonal_map_euler_net_A b V g t`))));
        ASM_SIMP_TAC[SUM_SUB; TR_TENSOR_DIAGONAL_DISK_EULER_FINITE_PORT; TR_TENSOR_DIAGONAL_DISK_EULER_SUM_PORT_SINGLE]]]]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_POTENTIAL_PORTS = prove
 (`!(V:A->bool) (x:A#num->real).
     (!v. v IN V ==> sum tr_tensor_diagonal_port (\p. x (v,p)) = &0)
     ==> ?c. !d. d IN tr_tensor_diagonal_dart V ==> c (tr_tensor_diagonal_map_euler_rot d) - c d = x d`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\d:A#num. if SND d = 0 then &0 else if SND d = 1 then x (FST d,0)
                        else if SND d = 2 then x (FST d,0) + x (FST d,1)
                        else x (FST d,0) + x (FST d,1) + (x:A#num->real) (FST d,2)` THEN
  REWRITE_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_map_euler_rot]
    THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_PORT_SUM]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_POTENTIAL_CYCLE = prove
 (`!b (u:num->real). 0 < b /\ sum {i | i < b} u = &0 ==> ?z. !i. i < b ==> z ((i + 1) MOD b) - z i = u i`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `\i. sum {j | j < i} (u:num->real)` THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `i + 1 < b` THENL
   [ASM_SIMP_TAC[MOD_LT; GSYM ADD1; SUM_CLAUSES_NUMSEG_LT] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `b = SUC i` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ADD1; MOD_REFL; SUM_CLAUSES_NUMSEG_LT] THEN
    ASM_SMT_TAC[SUM_CLAUSES_NUMSEG_LT]]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_INTEGRATED_AREA = prove
 (`!b (V:A->bool) g t (c:A#num->real) (u:A#num->real^2).
     FINITE V /\ 0 < b /\ tr_tensor_diagonal_map_euler_net b V g t /\
     c IN tr_tensor_diagonal_map_euler_net_C b V g t /\ tr_tensor_diagonal_map_euler_net_follows b g t c /\
     (!d. d IN tr_tensor_diagonal_dart V ==> u d$1 = c (tr_tensor_diagonal_map_euler_rot d) - c d) /\
     (!v. v IN V ==> sum tr_tensor_diagonal_port (\p. u (v,p)$2) = &0) /\
     (!d. d IN tr_tensor_diagonal_dart V /\ ~MEM d (list_of_seq t b) ==> u (g d)$2 = --(u d$2))
     ==> tr_tensor_diagonal_map_total_area V u = tr_tensor_diagonal_map_area (MAP u (list_of_seq t b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_NET_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_NET_BASICS) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_TOTAL_FORMULA) THEN
  SUBGOAL_THEN `!d. d IN tr_tensor_diagonal_dart V /\ ~MEM d (list_of_seq t b)
                    ==> (c:A#num->real) (tr_tensor_diagonal_map_euler_rot d) = c (g d) /\
                        c (tr_tensor_diagonal_map_euler_rot (g d)) = c d` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `(c:A#num->real) IN tr_tensor_diagonal_map_euler_net_C b V g t` THEN
    REWRITE_TAC[tr_tensor_diagonal_map_euler_net_C; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:num`; `V:A->bool`; `g:A#num->A#num`; `t:num->A#num`;
                 `\d:A#num. ((c:A#num->real) d + c (tr_tensor_diagonal_map_euler_rot d)) * (u:A#num->real^2) d$2`]
    TR_TENSOR_DIAGONAL_DISK_EULER_SUM_BOUNDARY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `sum {i | i < b} (\i. (u:A#num->real^2) ((t:num->A#num) i)$2) = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`b:num`; `V:A->bool`; `g:A#num->A#num`; `t:num->A#num`; `\d:A#num. (u:A#num->real^2) d$2`]
      TR_TENSOR_DIAGONAL_DISK_EULER_SUM_BOUNDARY) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_SUM_DART; SUM_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:num`; `t:num->A#num`; `u:A#num->real^2`; `\i. (c:A#num->real) ((t:num->A#num) i)`]
    TR_TENSOR_DIAGONAL_DISK_EULER_OUTER_FORMULA) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_map_euler_net_follows; SUM_EQ]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_VECTOR_FLOW = prove
 (`!(V:A->bool) g bd (x:A#num->real) y.
     (!v. v IN V ==> sum tr_tensor_diagonal_port (\p. x (v,p)) = &0) /\
     (!v. v IN V ==> sum tr_tensor_diagonal_port (\p. y (v,p)) = &0) /\
     (!d. d IN tr_tensor_diagonal_dart V /\ ~MEM d bd ==> x (g d) = --(x d)) /\
     (!d. d IN tr_tensor_diagonal_dart V /\ ~MEM d bd ==> y (g d) = --(y d))
     ==> tr_tensor_diagonal_map_flow V g bd (\d. vector [x d; y d]:real^2)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_map_flow; CART_EQ; DIMINDEX_2; FORALL_2; VSUM_COMPONENT;
               VECTOR_2; VEC_COMPONENT; VECTOR_NEG_COMPONENT]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_INTEGRATE = prove
 (`!b (V:A->bool) g t (x:A#num->real) rho.
     FINITE V /\ 0 < b /\ tr_tensor_diagonal_map_euler_net b V g t /\
     tr_tensor_diagonal_map_disk V g (tr_tensor_diagonal_map_euler_net_boundary b t) /\
     x IN tr_tensor_diagonal_map_euler_net_A b V g t /\
     (!v. v IN V ==> sum tr_tensor_diagonal_port (\p. x (v,p)) = &0)
     ==> ?c. c IN tr_tensor_diagonal_map_euler_net_C b V g t /\
             (!d. d IN tr_tensor_diagonal_dart V ==> c (tr_tensor_diagonal_map_euler_rot d) - c d = x d) /\
             c (t 0) = rho /\ tr_tensor_diagonal_map_euler_net_follows b g t c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_NET_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_NET_BASICS) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_POTENTIAL_PORTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c0:A#num->real` (LABEL_TAC "c0")) THEN
  SUBGOAL_THEN `!d. d IN tr_tensor_diagonal_dart V /\ ~MEM d (list_of_seq t b) ==> (x:A#num->real) (g d) = --(x d)`
    (LABEL_TAC "xa") THENL
   [UNDISCH_TAC `(x:A#num->real) IN tr_tensor_diagonal_map_euler_net_A b V g t` THEN
    REWRITE_TAC[tr_tensor_diagonal_map_euler_net_A; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:A#num->real. (!d. d IN tr_tensor_diagonal_dart V /\ ~MEM d (list_of_seq t b) ==> y (g d) = --(y d)) /\
                  (!v. v IN V ==> sum tr_tensor_diagonal_port (\p. y (v,p)) = &0)
                  ==> sum {i | i < b} (\i. y ((t:num->A#num) i)) = &0` (LABEL_TAC "bsum") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`b:num`; `V:A->bool`; `g:A#num->A#num`; `t:num->A#num`; `y:A#num->real`]
      TR_TENSOR_DIAGONAL_DISK_EULER_SUM_BOUNDARY) THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_SUM_DART; SUM_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:num`; `\i. (x:A#num->real) ((t:num->A#num) i)`] TR_TENSOR_DIAGONAL_DISK_EULER_POTENTIAL_CYCLE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `z:num->real` (LABEL_TAC "z"))] THEN
  MP_TAC(ISPECL [`b:num`; `V:A->bool`; `g:A#num->A#num`; `t:num->A#num`;
                 `\d:A#num. &2 * (c0:A#num->real) d + (x:A#num->real) d`;
                 `\i. &2 * (z:num->real) i + (x:A#num->real) ((t:num->A#num) i)`]
    TR_TENSOR_DIAGONAL_DISK_EULER_EXACT_DISCREPANCY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A#num->real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `!d. d IN tr_tensor_diagonal_dart V /\ ~MEM d (list_of_seq t b) ==> (y:A#num->real) (g d) = --(y d)`
      ASSUME_TAC THENL
     [UNDISCH_TAC `(y:A#num->real) IN tr_tensor_diagonal_map_euler_net_A b V g t` THEN
      REWRITE_TAC[tr_tensor_diagonal_map_euler_net_A; IN_ELIM_THM]; ALL_TAC] THEN
    UNDISCH_TAC `tr_tensor_diagonal_map_disk (V:A->bool) g (tr_tensor_diagonal_map_euler_net_boundary b t)` THEN
    REWRITE_TAC[tr_tensor_diagonal_map_disk; tr_tensor_diagonal_map_euler_net_boundary] THEN
    DISCH_THEN(MP_TAC o SPEC `\d:A#num. vector [(x:A#num->real) d; (y:A#num->real) d]:real^2`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DISK_EULER_VECTOR_FLOW THEN ASM_REWRITE_TAC[] THEN USE_THEN "xa" ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`V:A->bool`; `\d:A#num. vector [(x:A#num->real) d; (y:A#num->real) d]:real^2`; `c0:A#num->real`]
      TR_TENSOR_DIAGONAL_DISK_EULER_TOTAL_FORMULA) THEN
    REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "c0" (fun th -> SIMP_TAC[th]); DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`b:num`; `t:num->A#num`; `\d:A#num. vector [(x:A#num->real) d; (y:A#num->real) d]:real^2`; `z:num->real`]
      TR_TENSOR_DIAGONAL_DISK_EULER_OUTER_FORMULA) THEN
    REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `sum (tr_tensor_diagonal_dart V) (\d:A#num. ((c0:A#num->real) d + c0 (tr_tensor_diagonal_map_euler_rot d)) * (y:A#num->real) d)` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[SUM_EQ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    USE_THEN "z" (fun th -> MP_TAC(MATCH_MP th (ASSUME `i < b`))) THEN
    DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:A->real` (CONJUNCTS_THEN2 (LABEL_TAC "s1") (LABEL_TAC "s2")))] THEN
  EXISTS_TAC `\d:A#num. (c0:A#num->real) d - (s:A->real) (FST d) / &2 + (rho - (z:num->real) 0)` THEN
  SUBGOAL_THEN `!i. i < b ==> (c0:A#num->real) ((t:num->A#num) i) - (s:A->real) (FST (t i)) / &2 = (z:num->real) i`
    (LABEL_TAC "tr") THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_map_euler_net_C; IN_ELIM_THM; tr_tensor_diagonal_map_euler_face] THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    USE_THEN "tr" (fun th -> MP_TAC(MATCH_MP th (ASSUME `0 < b`))) THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[tr_tensor_diagonal_map_euler_net_follows]]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_C_LINEAR = prove
 (`!b (V:A->bool) g t.
     (!x y. x IN tr_tensor_diagonal_map_euler_net_C b V g t /\ y IN tr_tensor_diagonal_map_euler_net_C b V g t
            ==> (\e. x e - y e) IN tr_tensor_diagonal_map_euler_net_C b V g t /\
                (\e. x e + y e) IN tr_tensor_diagonal_map_euler_net_C b V g t) /\
     (!a x. x IN tr_tensor_diagonal_map_euler_net_C b V g t ==> (\e. a * x e) IN tr_tensor_diagonal_map_euler_net_C b V g t) /\
     (!r. (\e:A#num. r) IN tr_tensor_diagonal_map_euler_net_C b V g t) /\
     (!x r. x IN tr_tensor_diagonal_map_euler_net_C b V g t ==> (\e. x e + r) IN tr_tensor_diagonal_map_euler_net_C b V g t)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_map_euler_net_C; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_DISK_IFF = prove
 (`!b (V:A->bool) g t.
     FINITE V /\ 0 < b /\ tr_tensor_diagonal_map_euler_net b V g t
     ==> (tr_tensor_diagonal_map_disk V g (tr_tensor_diagonal_map_euler_net_boundary b t) <=>
          (!x rho. x IN tr_tensor_diagonal_map_euler_net_A b V g t /\
                   (!v. v IN V ==> sum tr_tensor_diagonal_port (\p. x (v,p)) = &0)
                   ==> ?c. c IN tr_tensor_diagonal_map_euler_net_C b V g t /\
                           (!d. d IN tr_tensor_diagonal_dart V ==> c (tr_tensor_diagonal_map_euler_rot d) - c d = x d) /\
                           c (t 0) = rho) /\
          (!c. c IN tr_tensor_diagonal_map_euler_net_C b V g t ==> tr_tensor_diagonal_map_euler_net_follows b g t c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_NET_BASICS) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_C_LINEAR) THEN
  STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_INTEGRATE) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      X_GEN_TAC `c:A#num->real` THEN DISCH_TAC THEN
      MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_MAP_EULER_NET_FLOW_DERIV) THEN
      ASM_REWRITE_TAC[tr_tensor_diagonal_map_scalar_flow; tr_tensor_diagonal_map_euler_net_boundary] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`b:num`; `V:A->bool`; `g:A#num->A#num`; `t:num->A#num`;
                     `tr_tensor_diagonal_map_euler_net_deriv (c:A#num->real)`; `(c:A#num->real) ((t:num->A#num) 0)`]
        TR_TENSOR_DIAGONAL_DISK_EULER_INTEGRATE) THEN
      ASM_REWRITE_TAC[tr_tensor_diagonal_map_euler_net_A; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `c':A#num->real` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`b:num`; `V:A->bool`; `g:A#num->A#num`; `t:num->A#num`; `\e:A#num. (c':A#num->real) e - c e`]
        TR_TENSOR_DIAGONAL_DISK_EULER_D_INJ) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_SUB_REFL] THEN X_GEN_TAC `d:A#num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `d:A#num` o check (fun th -> try is_forall(concl th) &&
          free_in `c':A#num->real` (concl th) with Failure _ -> false)) THEN
        ASM_REWRITE_TAC[tr_tensor_diagonal_map_euler_net_deriv] THEN REAL_ARITH_TAC;
        REWRITE_TAC[REAL_SUB_0] THEN DISCH_TAC] THEN
      UNDISCH_TAC `tr_tensor_diagonal_map_euler_net_follows b g t (c':A#num->real)` THEN
      REWRITE_TAC[tr_tensor_diagonal_map_euler_net_follows] THEN
      ASM_SMT_TAC[]];
    STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_disk; tr_tensor_diagonal_map_euler_net_boundary] THEN
    X_GEN_TAC `u:A#num->real^2` THEN REWRITE_TAC[tr_tensor_diagonal_map_flow] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(!v. v IN V ==> sum tr_tensor_diagonal_port (\p. (u:A#num->real^2) (v,p)$1) = &0) /\
                  (!v. v IN V ==> sum tr_tensor_diagonal_port (\p. (u:A#num->real^2) (v,p)$2) = &0) /\
                  (!d. d IN tr_tensor_diagonal_dart V /\ ~MEM d (list_of_seq t b) ==> u (g d)$1 = --(u d$1)) /\
                  (!d. d IN tr_tensor_diagonal_dart V /\ ~MEM d (list_of_seq t b) ==> u (g d)$2 = --(u d$2))`
      STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM VSUM_COMPONENT; VEC_COMPONENT; VECTOR_NEG_COMPONENT];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`\d:A#num. (u:A#num->real^2) d$1`; `&0`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[tr_tensor_diagonal_map_euler_net_A; IN_ELIM_THM]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A#num->real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DISK_EULER_INTEGRATED_AREA THEN
    MAP_EVERY EXISTS_TAC [`g:A#num->A#num`; `c:A#num->real`] THEN ASM_SIMP_TAC[]]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_DIM_A = prove
 (`!b (V:A->bool) g t.
     FINITE V /\ 0 < b /\ tr_tensor_diagonal_map_euler_net b V g t
     ==> tr_tensor_diagonal_map_euler_finrank (tr_tensor_diagonal_dart V) (tr_tensor_diagonal_map_euler_net_A b V g t) =
         tr_tensor_diagonal_map_euler_finrank (tr_tensor_diagonal_dart V)
           {x | x IN tr_tensor_diagonal_map_euler_net_A b V g t /\
                !v. v IN V ==> sum tr_tensor_diagonal_port (\p. x (v,p)) = &0} + CARD V`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_NET_FACTS) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_A_LINEAR) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_dart (V:A->bool)`; `tr_tensor_diagonal_map_euler_net_A b (V:A->bool) g t`;
                 `\(x:A#num->real) (v:A). sum tr_tensor_diagonal_port (\p. x (v,p))`]
    TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_KERNEL_AUX) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_FINITE_DART];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      REWRITE_TAC[tr_tensor_diagonal_map_euler_net_A; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `V:A->bool`)] THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SUM_ADD; TR_TENSOR_DIAGONAL_DISK_EULER_FINITE_PORT];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SUM_LMUL];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART;
      tr_tensor_diagonal_port; IN_ELIM_THM];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DISK_EULER_B_SURJ THEN ASM_REWRITE_TAC[]]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_C_SAT = prove
 (`!b (V:A->bool) g t (x:A#num->real) y.
     tr_tensor_diagonal_map_euler_net b V g t /\ x IN tr_tensor_diagonal_map_euler_net_C b V g t /\
     (!d. d IN tr_tensor_diagonal_dart V ==> x d = y d)
     ==> y IN tr_tensor_diagonal_map_euler_net_C b V g t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_NET_BASICS) THEN
  UNDISCH_TAC `(x:A#num->real) IN tr_tensor_diagonal_map_euler_net_C b V g t` THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_map_euler_net_C; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_DIM_C = prove
 (`!b (V:A->bool) g t.
     FINITE V /\ 0 < b /\ tr_tensor_diagonal_map_euler_net b V g t
     ==> tr_tensor_diagonal_map_euler_finrank (tr_tensor_diagonal_dart V) (tr_tensor_diagonal_map_euler_net_C b V g t) =
         tr_tensor_diagonal_map_euler_finrank (tr_tensor_diagonal_dart V)
           {c | c IN tr_tensor_diagonal_map_euler_net_C b V g t /\ c (t 0) = &0} + 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_NET_BASICS) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_C_LINEAR) THEN
  STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_FUNCTIONAL THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_FINITE_DART] THEN REPEAT CONJ_TAC THENL
   [SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_C_SAT; ASSUME `tr_tensor_diagonal_map_euler_net b (V:A->bool) g t`];
    EXISTS_TAC `\e:A#num. &1` THEN ASM_REWRITE_TAC[]]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_DIM_I0 = prove
 (`!b (V:A->bool) g t.
     FINITE V /\ 0 < b /\ tr_tensor_diagonal_map_euler_net b V g t
     ==> tr_tensor_diagonal_map_euler_finrank (tr_tensor_diagonal_dart V)
           {c | c IN tr_tensor_diagonal_map_euler_net_C b V g t /\ c (t 0) = &0} =
         tr_tensor_diagonal_map_euler_finrank (tr_tensor_diagonal_dart V)
           {y | ?c. (c IN tr_tensor_diagonal_map_euler_net_C b V g t /\ c (t 0) = &0) /\
                    !d. d IN tr_tensor_diagonal_dart V ==> y d = c (tr_tensor_diagonal_map_euler_rot d) - c d}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (STRIP_ASSUME_TAC o CONJUNCT2) o
    MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_NET_BASICS) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_C_LINEAR) THEN
  STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_ISO THEN
  EXISTS_TAC `\(c:A#num->real) d. c (tr_tensor_diagonal_map_euler_rot d) - c d` THEN
  ASM_SIMP_TAC[IN_ELIM_THM; TR_TENSOR_DIAGONAL_DISK_EULER_FINITE_DART] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
    EXISTS_TAC `\e:A#num. &0` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`y1:A#num->real`; `y2:A#num->real`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c1:A#num->real` STRIP_ASSUME_TAC)
                               (X_CHOOSE_THEN `c2:A#num->real` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `\e:A#num. (c1:A#num->real) e + c2 e` THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`a:real`; `y:A#num->real`] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A#num->real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\e:A#num. a * (c:A#num->real) e` THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    EXISTS_TAC `\e:A#num. &0` THEN EXISTS_TAC `\e:A#num. &0` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_C_SAT];
    REPEAT STRIP_TAC THEN EXISTS_TAC `x:A#num->real` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "eq"))) THEN
    SUBGOAL_THEN `!e:A#num. e IN tr_tensor_diagonal_dart V
                    ==> (x:A#num->real) (tr_tensor_diagonal_map_euler_rot e) - y (tr_tensor_diagonal_map_euler_rot e) = x e - y e`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`b:num`; `V:A->bool`; `g:A#num->A#num`; `t:num->A#num`; `\e:A#num. (x:A#num->real) e - y e`]
      TR_TENSOR_DIAGONAL_DISK_EULER_D_INJ) THEN
    ASM_SIMP_TAC[REAL_SUB_0];
    REPEAT STRIP_TAC THEN EXISTS_TAC `c:A#num->real` THEN ASM_SIMP_TAC[]]);;

let TR_TENSOR_DIAGONAL_MAP_EULER_NET_CRITERION = prove
 (`!b (V:A->bool) g t.
     FINITE V /\ 0 < b /\ tr_tensor_diagonal_map_euler_net b V g t
     ==> (tr_tensor_diagonal_map_disk V g (tr_tensor_diagonal_map_euler_net_boundary b t) <=>
          tr_tensor_diagonal_map_euler_finrank (tr_tensor_diagonal_dart V) (tr_tensor_diagonal_map_euler_net_C b V g t) +
          CARD V =
          tr_tensor_diagonal_map_euler_finrank (tr_tensor_diagonal_dart V) (tr_tensor_diagonal_map_euler_net_A b V g t) + 1 /\
          (!c. c IN tr_tensor_diagonal_map_euler_net_C b V g t ==> tr_tensor_diagonal_map_euler_net_follows b g t c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_NET_FACTS) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_C_LINEAR) THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_A_LINEAR) THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_DISK_IFF] THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> (p /\ r <=> q /\ r)`) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_DIM_A; TR_TENSOR_DIAGONAL_DISK_EULER_DIM_C;
    TR_TENSOR_DIAGONAL_DISK_EULER_DIM_I0; ARITH_RULE `(a + 1) + c = (b + c) + 1 <=> a = b`] THEN
  ABBREV_TAC `KK = {x:A#num->real | x IN tr_tensor_diagonal_map_euler_net_A b V g t /\
                   !v. v IN V ==> sum tr_tensor_diagonal_port (\p. x (v,p)) = &0}` THEN
  ABBREV_TAC `II = {y:A#num->real | ?c. (c IN tr_tensor_diagonal_map_euler_net_C b V g t /\ c ((t:num->A#num) 0) = &0) /\
                   !d. d IN tr_tensor_diagonal_dart V ==> y d = c (tr_tensor_diagonal_map_euler_rot d) - c d}` THEN
  SUBGOAL_THEN `!y:A#num->real. y IN II ==> y IN KK` (LABEL_TAC "sub") THENL
   [EXPAND_TAC "II" THEN EXPAND_TAC "KK" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `y:A#num->real` THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A#num->real` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "yc"))) THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_MAP_EULER_NET_FLOW_DERIV) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_map_scalar_flow; tr_tensor_diagonal_map_euler_net_boundary;
                    tr_tensor_diagonal_map_euler_net_deriv] THEN
    STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_euler_net_A; IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      X_GEN_TAC `v:A` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `sum tr_tensor_diagonal_port (\p. (c:A#num->real) (tr_tensor_diagonal_map_euler_rot (v:A,p)) - c (v,p))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART;
          tr_tensor_diagonal_port; IN_ELIM_THM];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "ds") THEN
    SUBGOAL_THEN `II:(A#num->real)->bool = KK` (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN EXPAND_TAC "KK" THEN EXPAND_TAC "II" THEN ASM_SMT_TAC[];
    DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A#num->real) IN II` MP_TAC THENL
     [MP_TAC(ISPECL [`tr_tensor_diagonal_dart (V:A->bool)`; `II:(A#num->real)->bool`; `KK:(A#num->real)->bool`]
        TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_SUBSET_EQ) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "KK" THEN ASM_REWRITE_TAC[IN_ELIM_THM]] THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_FINITE_DART] THEN
      EXPAND_TAC "II" THEN EXPAND_TAC "KK" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`y1:A#num->real`; `y2:A#num->real`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c1:A#num->real` STRIP_ASSUME_TAC)
                                   (X_CHOOSE_THEN `c2:A#num->real` STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC `\e:A#num. (c1:A#num->real) e + c2 e` THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
        MAP_EVERY X_GEN_TAC [`a:real`; `y:A#num->real`] THEN
        DISCH_THEN(X_CHOOSE_THEN `c:A#num->real` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `\e:A#num. a * (c:A#num->real) e` THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
        EXISTS_TAC `\e:A#num. &0` THEN EXISTS_TAC `\e:A#num. &0` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SUM_ADD; TR_TENSOR_DIAGONAL_DISK_EULER_FINITE_PORT] THEN REAL_ARITH_TAC;
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SUM_LMUL] THEN REAL_ARITH_TAC;
        EXISTS_TAC `\e:A#num. &0` THEN ASM_REWRITE_TAC[SUM_0];
        MAP_EVERY X_GEN_TAC [`y:A#num->real`; `y':A#num->real`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:A#num->real` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
        EXISTS_TAC `c:A#num->real` THEN ASM_SMT_TAC[]];
      EXPAND_TAC "II" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:A#num->real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `\e:A#num. (c:A#num->real) e + rho` THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC]]);;

let TR_TENSOR_DIAGONAL_MAP_EULER_NET_FINRANK_A = prove
 (`!b (V:A->bool) g t (key:A#num->num).
     FINITE V /\ tr_tensor_diagonal_map_euler_net b V g t /\
     (!d e. d IN tr_tensor_diagonal_dart V /\ e IN tr_tensor_diagonal_dart V /\ key d = key e ==> d = e)
     ==> tr_tensor_diagonal_map_euler_finrank (tr_tensor_diagonal_dart V) (tr_tensor_diagonal_map_euler_net_A b V g t) =
         CARD {d | d IN tr_tensor_diagonal_dart V /\
                   (MEM d (tr_tensor_diagonal_map_euler_net_boundary b t) \/ key d < key (g d))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DISK_EULER_NET_FACTS) THEN
  REWRITE_TAC[tr_tensor_diagonal_map_euler_net_boundary] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_EQ THEN
  REWRITE_TAC[tr_tensor_diagonal_map_euler_net_A; IN_ELIM_THM; SUBSET] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_FINITE_DART];
    SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    EXISTS_TAC `\d:A#num. &0` THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[];
    X_GEN_TAC `f:A#num->real` THEN
    EXISTS_TAC `\d:A#num. if d IN tr_tensor_diagonal_dart V /\ (MEM d (list_of_seq t b) \/ key d < key (g d))
                          then f d
                          else if (g:A#num->A#num) d IN tr_tensor_diagonal_dart V /\
                                  (MEM (g d) (list_of_seq t b) \/ key (g d) < key (g (g d)))
                          then --(f (g d)) else &0` THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Runs of a permutation with marked stops.                                  *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_map_euler_runs_INDUCT,tr_tensor_diagonal_map_euler_runs_RECURSION = define_type
 "tr_tensor_diagonal_map_euler_runs =
    tr_tensor_diagonal_map_euler_mk_runs (A->A) (A->num option) (A->num)";;

let tr_tensor_diagonal_map_euler_runs_perm = define
 `tr_tensor_diagonal_map_euler_runs_perm (tr_tensor_diagonal_map_euler_mk_runs (pm:A->A) mk ky) = pm`;;

let tr_tensor_diagonal_map_euler_runs_mark = define
 `tr_tensor_diagonal_map_euler_runs_mark (tr_tensor_diagonal_map_euler_mk_runs (pm:A->A) mk ky) = mk`;;

let tr_tensor_diagonal_map_euler_runs_key = define
 `tr_tensor_diagonal_map_euler_runs_key (tr_tensor_diagonal_map_euler_mk_runs (pm:A->A) mk ky) = ky`;;

let tr_tensor_diagonal_map_euler_runs = new_definition
 `tr_tensor_diagonal_map_euler_runs M b (D:A->bool) (r:(A)tr_tensor_diagonal_map_euler_runs) <=>
    BIJ (tr_tensor_diagonal_map_euler_runs_perm r) D D /\
    (!d i. d IN D /\ tr_tensor_diagonal_map_euler_runs_mark r d = SOME i ==> i < b) /\
    (!d. d IN D ==> tr_tensor_diagonal_map_euler_runs_key r d < M) /\
    (!d e. d IN D /\ e IN D /\ tr_tensor_diagonal_map_euler_runs_key r d = tr_tensor_diagonal_map_euler_runs_key r e
           ==> d = e) /\
    (!d e. d IN D /\ e IN D /\ ~(tr_tensor_diagonal_map_euler_runs_mark r d = NONE) /\
           tr_tensor_diagonal_map_euler_runs_mark r e = NONE
           ==> tr_tensor_diagonal_map_euler_runs_key r d <= tr_tensor_diagonal_map_euler_runs_key r e)`;;

let tr_tensor_diagonal_map_euler_runs_Label = new_definition
 `tr_tensor_diagonal_map_euler_runs_Label M b =
    {(k,n,m) | k < M /\ n < M /\ !i:num. m = SOME i ==> i < b}`;;

let tr_tensor_diagonal_map_euler_runs_check = new_definition
 `tr_tensor_diagonal_map_euler_runs_check (key:num) (mark:num option) (l:num#num#num option)
                  (l':num#num#num option) <=>
    FST l <= key /\
    (FST l = key ==> FST (SND l) = 0 /\ SND (SND l) = mark) /\
    (~(FST l = key) ==> mark = NONE /\ FST (SND l) = FST (SND l') + 1) /\
    (mark = NONE ==> FST l' = FST l /\ SND (SND l') = SND (SND l))`;;

let tr_tensor_diagonal_map_euler_runs_step = new_definition
 `tr_tensor_diagonal_map_euler_runs_step (r:(A)tr_tensor_diagonal_map_euler_runs) d =
    if tr_tensor_diagonal_map_euler_runs_mark r d = NONE then tr_tensor_diagonal_map_euler_runs_perm r d else d`;;

let tr_tensor_diagonal_map_euler_runs_orbit = new_definition
 `tr_tensor_diagonal_map_euler_runs_orbit (r:(A)tr_tensor_diagonal_map_euler_runs) d =
    IMAGE (\n. ITER n (tr_tensor_diagonal_map_euler_runs_step r) d) (:num)`;;

let tr_tensor_diagonal_map_euler_runs_root = new_definition
 `tr_tensor_diagonal_map_euler_runs_root (r:(A)tr_tensor_diagonal_map_euler_runs) d =
    @e. e IN tr_tensor_diagonal_map_euler_runs_orbit r d /\
        !f. f IN tr_tensor_diagonal_map_euler_runs_orbit r d
            ==> tr_tensor_diagonal_map_euler_runs_key r e <= tr_tensor_diagonal_map_euler_runs_key r f`;;

let tr_tensor_diagonal_map_euler_runs_distance = new_definition
 `tr_tensor_diagonal_map_euler_runs_distance (r:(A)tr_tensor_diagonal_map_euler_runs) d =
    minimal i. ITER i (tr_tensor_diagonal_map_euler_runs_step r) d = tr_tensor_diagonal_map_euler_runs_root r d`;;

let tr_tensor_diagonal_map_euler_runs_label = new_definition
 `tr_tensor_diagonal_map_euler_runs_label (r:(A)tr_tensor_diagonal_map_euler_runs) d =
    (tr_tensor_diagonal_map_euler_runs_key r (tr_tensor_diagonal_map_euler_runs_root r d),
     tr_tensor_diagonal_map_euler_runs_distance r d,
     tr_tensor_diagonal_map_euler_runs_mark r (tr_tensor_diagonal_map_euler_runs_root r d))`;;

let tr_tensor_diagonal_map_euler_runs_ordered = new_definition
 `tr_tensor_diagonal_map_euler_runs_ordered b (D:A->bool) (r:(A)tr_tensor_diagonal_map_euler_runs) <=>
    !d i. d IN D /\ tr_tensor_diagonal_map_euler_runs_mark r d = SOME i
          ==> SND (SND (tr_tensor_diagonal_map_euler_runs_label r (tr_tensor_diagonal_map_euler_runs_perm r d))) =
              SOME ((i + 1) MOD b)`;;

(* Orbits under the step map and the key minimum.                            *)

let TR_TENSOR_DIAGONAL_DISK_EULER_IN_ORBIT = prove
 (`!(r:(A)tr_tensor_diagonal_map_euler_runs) d e.
     e IN tr_tensor_diagonal_map_euler_runs_orbit r d <=> ?n. e = ITER n (tr_tensor_diagonal_map_euler_runs_step r) d`,
  REWRITE_TAC[tr_tensor_diagonal_map_euler_runs_orbit; IN_IMAGE; IN_UNIV]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_ORBIT_SELF = prove
 (`!(r:(A)tr_tensor_diagonal_map_euler_runs) d. d IN tr_tensor_diagonal_map_euler_runs_orbit r d`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_IN_ORBIT; ITER]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_STEP_IN = prove
 (`!M b (D:A->bool) r d.
     tr_tensor_diagonal_map_euler_runs M b D r /\ d IN D ==> tr_tensor_diagonal_map_euler_runs_step r d IN D`,
  ASM_SMT_TAC[tr_tensor_diagonal_map_euler_runs; tr_tensor_diagonal_map_euler_runs_step; BIJ;
    INJ]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_ITER_IN = prove
 (`!M b (D:A->bool) r d.
     tr_tensor_diagonal_map_euler_runs M b D r /\ d IN D
     ==> !n. ITER n (tr_tensor_diagonal_map_euler_runs_step r) d IN D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[ITER;
    TR_TENSOR_DIAGONAL_DISK_EULER_STEP_IN]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_ORBIT_SUB = prove
 (`!M b (D:A->bool) r d e.
     tr_tensor_diagonal_map_euler_runs M b D r /\ d IN D /\ e IN tr_tensor_diagonal_map_euler_runs_orbit r d
     ==> e IN D`,
  SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_IN_ORBIT; TR_TENSOR_DIAGONAL_DISK_EULER_ITER_IN]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_ORBIT_STEP = prove
 (`!(r:(A)tr_tensor_diagonal_map_euler_runs) d e.
     e IN tr_tensor_diagonal_map_euler_runs_orbit r (tr_tensor_diagonal_map_euler_runs_step r d)
     ==> e IN tr_tensor_diagonal_map_euler_runs_orbit r d`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_IN_ORBIT; ITER_ALT]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_ROOT_SPEC = prove
 (`!(r:(A)tr_tensor_diagonal_map_euler_runs) d.
     tr_tensor_diagonal_map_euler_runs_root r d IN tr_tensor_diagonal_map_euler_runs_orbit r d /\
     !e. e IN tr_tensor_diagonal_map_euler_runs_orbit r d
         ==> tr_tensor_diagonal_map_euler_runs_key r (tr_tensor_diagonal_map_euler_runs_root r d) <=
             tr_tensor_diagonal_map_euler_runs_key r e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_euler_runs_root] THEN CONV_TAC SELECT_CONV THEN
  MP_TAC(ISPEC `\k. ?e. e IN tr_tensor_diagonal_map_euler_runs_orbit (r:(A)tr_tensor_diagonal_map_euler_runs) d /\
                        tr_tensor_diagonal_map_euler_runs_key r e = k` num_WOP) THEN
  REWRITE_TAC[] THEN MESON_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_ORBIT_SELF; NOT_LT]);;


let TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_FINITE = prove
 (`!M b (D:A->bool) r. tr_tensor_diagonal_map_euler_runs M b D r ==> FINITE D`,
  REWRITE_TAC[tr_tensor_diagonal_map_euler_runs] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_map_euler_runs_key (r:(A)tr_tensor_diagonal_map_euler_runs)`; `D:A->bool`]
    FINITE_IMAGE_INJ_EQ) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{k:num | k < M}` THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_IN = prove
 (`!M b (D:A->bool) r d.
     tr_tensor_diagonal_map_euler_runs M b D r /\ d IN D
     ==> tr_tensor_diagonal_map_euler_runs_root r d IN D`,
  MESON_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_ROOT_SPEC; TR_TENSOR_DIAGONAL_DISK_EULER_ORBIT_SUB]);;

(* The root does not change along a step.                                    *)

let TR_TENSOR_DIAGONAL_DISK_EULER_ORBIT_CLOSED = prove
 (`!(r:(A)tr_tensor_diagonal_map_euler_runs) d e.
     e IN tr_tensor_diagonal_map_euler_runs_orbit r d
     ==> tr_tensor_diagonal_map_euler_runs_step r e IN tr_tensor_diagonal_map_euler_runs_orbit r d`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_IN_ORBIT; ITER]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_NEXT_LE = prove
 (`!M b (D:A->bool) r d.
     tr_tensor_diagonal_map_euler_runs M b D r /\ d IN D
     ==> tr_tensor_diagonal_map_euler_runs_key r
           (tr_tensor_diagonal_map_euler_runs_root r (tr_tensor_diagonal_map_euler_runs_step r d)) <=
         tr_tensor_diagonal_map_euler_runs_key r d`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "runs") ASSUME_TAC) THEN
  ASM_CASES_TAC `tr_tensor_diagonal_map_euler_runs_mark (r:(A)tr_tensor_diagonal_map_euler_runs) d = NONE` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[tr_tensor_diagonal_map_euler_runs_step] THEN
    MESON_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_ROOT_SPEC; TR_TENSOR_DIAGONAL_DISK_EULER_ORBIT_SELF]] THEN
  USE_THEN "runs" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_map_euler_runs; BIJ; INJ]) THEN
  SUBGOAL_THEN `!e. e IN tr_tensor_diagonal_map_euler_runs_orbit (r:(A)tr_tensor_diagonal_map_euler_runs)
                      (tr_tensor_diagonal_map_euler_runs_step r d) ==> e IN D` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_ORBIT_SUB; TR_TENSOR_DIAGONAL_DISK_EULER_STEP_IN];
    ALL_TAC] THEN
  ASM_CASES_TAC `?e. e IN tr_tensor_diagonal_map_euler_runs_orbit (r:(A)tr_tensor_diagonal_map_euler_runs)
                        (tr_tensor_diagonal_map_euler_runs_step r d) /\
                     ~(tr_tensor_diagonal_map_euler_runs_mark r e = NONE)` THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_ROOT_SPEC];
    ALL_TAC] THEN
  ABBREV_TAC `S = tr_tensor_diagonal_map_euler_runs_orbit (r:(A)tr_tensor_diagonal_map_euler_runs)
                    (tr_tensor_diagonal_map_euler_runs_step r d)` THEN
  SUBGOAL_THEN `(d:A) IN S` ASSUME_TAC THENL
   [SUBGOAL_THEN `FINITE (S:A->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_FINITE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`S:A->bool`; `S:A->bool`; `tr_tensor_diagonal_map_euler_runs_perm (r:(A)tr_tensor_diagonal_map_euler_runs)`]
      SURJECTIVE_IFF_INJECTIVE_GEN) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[tr_tensor_diagonal_map_euler_runs_step;
       TR_TENSOR_DIAGONAL_DISK_EULER_ORBIT_CLOSED];
      ALL_TAC] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_ORBIT_SELF; tr_tensor_diagonal_map_euler_runs_step];
    ALL_TAC] THEN
  ASM_MESON_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_ROOT_SPEC]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_ROOT_STEP = prove
 (`!M b (D:A->bool) r d.
     tr_tensor_diagonal_map_euler_runs M b D r /\ d IN D
     ==> tr_tensor_diagonal_map_euler_runs_root r (tr_tensor_diagonal_map_euler_runs_step r d) =
         tr_tensor_diagonal_map_euler_runs_root r d`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "runs") ASSUME_TAC) THEN
  USE_THEN "runs" (MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[tr_tensor_diagonal_map_euler_runs]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_IN;
    TR_TENSOR_DIAGONAL_DISK_EULER_STEP_IN]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_IN]; ALL_TAC] THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_ROOT_SPEC) THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_IN_ORBIT] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num` o CONJUNCT1) THEN
    DISJ_CASES_TAC(SPEC `n:num` num_CASES) THENL
     [ASM_SIMP_TAC[ITER; TR_TENSOR_DIAGONAL_DISK_EULER_NEXT_LE];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_ROOT_SPEC; TR_TENSOR_DIAGONAL_DISK_EULER_IN_ORBIT;
        ITER_ALT]];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_ROOT_SPEC;
                TR_TENSOR_DIAGONAL_DISK_EULER_ORBIT_STEP]]);;


let TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_NEXT = prove
 (`!M b (D:A->bool) r d.
     tr_tensor_diagonal_map_euler_runs M b D r /\ d IN D /\ tr_tensor_diagonal_map_euler_runs_mark r d = NONE
     ==> tr_tensor_diagonal_map_euler_runs_root r (tr_tensor_diagonal_map_euler_runs_perm r d) =
         tr_tensor_diagonal_map_euler_runs_root r d`,
  ASM_SMT_TAC[tr_tensor_diagonal_map_euler_runs_step; TR_TENSOR_DIAGONAL_DISK_EULER_ROOT_STEP]);;

let TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_STOP = prove
 (`!M b (D:A->bool) r d.
     tr_tensor_diagonal_map_euler_runs M b D r /\ d IN D /\ ~(tr_tensor_diagonal_map_euler_runs_mark r d = NONE)
     ==> tr_tensor_diagonal_map_euler_runs_root r d = d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n. ITER n (tr_tensor_diagonal_map_euler_runs_step (r:(A)tr_tensor_diagonal_map_euler_runs)) d = d`
    ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER; tr_tensor_diagonal_map_euler_runs_step]; ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_ROOT_SPEC; TR_TENSOR_DIAGONAL_DISK_EULER_IN_ORBIT]);;

let TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_INVARIANT = prove
 (`!M b (D:A->bool) r (f:A->B) d.
     tr_tensor_diagonal_map_euler_runs M b D r /\
     (!d. d IN D /\ tr_tensor_diagonal_map_euler_runs_mark r d = NONE
          ==> f (tr_tensor_diagonal_map_euler_runs_perm r d) = f d) /\
     d IN D
     ==> f (tr_tensor_diagonal_map_euler_runs_root r d) = f d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. (f:A->B) (ITER n (tr_tensor_diagonal_map_euler_runs_step r) d) = f d` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_ITER_IN; tr_tensor_diagonal_map_euler_runs_step];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_ROOT_SPEC; TR_TENSOR_DIAGONAL_DISK_EULER_IN_ORBIT]);;

let TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_ROOT = prove
 (`!M b (D:A->bool) r d.
     tr_tensor_diagonal_map_euler_runs M b D r /\ d IN D
     ==> tr_tensor_diagonal_map_euler_runs_root r (tr_tensor_diagonal_map_euler_runs_root r d) =
         tr_tensor_diagonal_map_euler_runs_root r d`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_INVARIANT;
    TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_NEXT]);;

(* The distance to the root: its defining property, zero at a root, a step.  *)

let TR_TENSOR_DIAGONAL_DISK_EULER_DIST_SPEC = prove
 (`!(r:(A)tr_tensor_diagonal_map_euler_runs) d.
     ITER (tr_tensor_diagonal_map_euler_runs_distance r d) (tr_tensor_diagonal_map_euler_runs_step r) d =
     tr_tensor_diagonal_map_euler_runs_root r d /\
     !m. m < tr_tensor_diagonal_map_euler_runs_distance r d
         ==> ~(ITER m (tr_tensor_diagonal_map_euler_runs_step r) d = tr_tensor_diagonal_map_euler_runs_root r d)`,
  ASM_SMT_TAC[tr_tensor_diagonal_map_euler_runs_distance; MINIMAL;
    TR_TENSOR_DIAGONAL_DISK_EULER_ROOT_SPEC;
    TR_TENSOR_DIAGONAL_DISK_EULER_IN_ORBIT]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_DIST_ZERO = prove
 (`!(r:(A)tr_tensor_diagonal_map_euler_runs) d.
     tr_tensor_diagonal_map_euler_runs_root r d = d ==> tr_tensor_diagonal_map_euler_runs_distance r d = 0`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_DIST_SPEC; ITER]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_DIST_STEP = prove
 (`!M b (D:A->bool) r d.
     tr_tensor_diagonal_map_euler_runs M b D r /\ d IN D /\ ~(tr_tensor_diagonal_map_euler_runs_root r d = d)
     ==> tr_tensor_diagonal_map_euler_runs_distance r d =
         tr_tensor_diagonal_map_euler_runs_distance r (tr_tensor_diagonal_map_euler_runs_step r d) + 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_DIST_SPEC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "n1") (LABEL_TAC "n2")) THEN
  MP_TAC(ISPECL [`r:(A)tr_tensor_diagonal_map_euler_runs`; `tr_tensor_diagonal_map_euler_runs_step (r:(A)tr_tensor_diagonal_map_euler_runs) d`]
    TR_TENSOR_DIAGONAL_DISK_EULER_DIST_SPEC) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_ROOT_STEP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "k1") (LABEL_TAC "k2")) THEN
  ABBREV_TAC `n = tr_tensor_diagonal_map_euler_runs_distance (r:(A)tr_tensor_diagonal_map_euler_runs) d` THEN
  ABBREV_TAC `k = tr_tensor_diagonal_map_euler_runs_distance (r:(A)tr_tensor_diagonal_map_euler_runs)
                    (tr_tensor_diagonal_map_euler_runs_step r d)` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ITER];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(SUC k < n)` ASSUME_TAC THENL
   [DISCH_TAC THEN REMOVE_THEN "n2" (MP_TAC o SPEC `SUC k`) THEN ASM_REWRITE_TAC[ITER_ALT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n - 1 < k)` ASSUME_TAC THENL [ASM_SMT_TAC[ITER_ALT]; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_DISK_EULER_ITER_SHIFT = prove
 (`!f (x:A) n j i. i < j /\ j <= n /\ ITER i f x = ITER j f x ==> ITER ((n - j) + i) f x = ITER n f x`,
  SMT_TAC[ITER_ADD]);;


let TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_BOUNDED = prove
 (`!M b (D:A->bool) r d.
     tr_tensor_diagonal_map_euler_runs M b D r /\ d IN D
     ==> tr_tensor_diagonal_map_euler_runs_distance r d < M`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "runs") ASSUME_TAC) THEN
  USE_THEN "runs" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_map_euler_runs]) THEN
  ABBREV_TAC `n = tr_tensor_diagonal_map_euler_runs_distance (r:(A)tr_tensor_diagonal_map_euler_runs) d` THEN
  SUBGOAL_THEN `!i j. i < j /\ j <= n
                      ==> ~(ITER i (tr_tensor_diagonal_map_euler_runs_step (r:(A)tr_tensor_diagonal_map_euler_runs)) d =
                            ITER j (tr_tensor_diagonal_map_euler_runs_step r) d)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DISK_EULER_DIST_SPEC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `(n - j) + i`)) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_ITER_SHIFT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\i. tr_tensor_diagonal_map_euler_runs_key (r:(A)tr_tensor_diagonal_map_euler_runs)
                        (ITER i (tr_tensor_diagonal_map_euler_runs_step r) d)`;
                 `{i:num | i < n + 1}`] CARD_IMAGE_INJ) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_ITER_IN; LE_ANTISYM; NOT_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`IMAGE (\i. tr_tensor_diagonal_map_euler_runs_key (r:(A)tr_tensor_diagonal_map_euler_runs)
                        (ITER i (tr_tensor_diagonal_map_euler_runs_step r) d)) {i:num | i < n + 1}`;
                 `{k:num | k < M}`] CARD_SUBSET) THEN
  ASM_REWRITE_TAC[CARD_NUMSEG_LT; FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_ITER_IN]; ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_LABEL_IN = prove
 (`!M b (D:A->bool) r d.
     tr_tensor_diagonal_map_euler_runs M b D r /\ d IN D
     ==> tr_tensor_diagonal_map_euler_runs_label r d IN tr_tensor_diagonal_map_euler_runs_Label M b`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[tr_tensor_diagonal_map_euler_runs] (CONJUNCT1 th))) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_euler_runs_root (r:(A)tr_tensor_diagonal_map_euler_runs) d IN D` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_IN]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_map_euler_runs_Label; tr_tensor_diagonal_map_euler_runs_label; IN_ELIM_THM; PAIR_EQ] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_BOUNDED]);;

let TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_VALID = prove
 (`!M b (D:A->bool) r d.
     tr_tensor_diagonal_map_euler_runs M b D r /\ d IN D
     ==> tr_tensor_diagonal_map_euler_runs_check (tr_tensor_diagonal_map_euler_runs_key r d)
           (tr_tensor_diagonal_map_euler_runs_mark r d) (tr_tensor_diagonal_map_euler_runs_label r d)
           (tr_tensor_diagonal_map_euler_runs_label r (tr_tensor_diagonal_map_euler_runs_perm r d))`,
  ASM_SMT_TAC[tr_tensor_diagonal_map_euler_runs; TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_IN;
    tr_tensor_diagonal_map_euler_runs_check;
    tr_tensor_diagonal_map_euler_runs_label; TR_TENSOR_DIAGONAL_DISK_EULER_ROOT_SPEC;
    TR_TENSOR_DIAGONAL_DISK_EULER_ORBIT_SELF; TR_TENSOR_DIAGONAL_DISK_EULER_DIST_ZERO;
    tr_tensor_diagonal_map_euler_runs_step; TR_TENSOR_DIAGONAL_DISK_EULER_DIST_STEP;
    TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_NEXT]);;

(* The monotonicity step of TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_UNIQUE.        *)

let TR_TENSOR_DIAGONAL_DISK_EULER_MONO = prove
 (`!M b (D:A->bool) r (a:A->num#num#num option) c.
     tr_tensor_diagonal_map_euler_runs M b D r /\
     (!d. d IN D ==> tr_tensor_diagonal_map_euler_runs_check (tr_tensor_diagonal_map_euler_runs_key r d)
                       (tr_tensor_diagonal_map_euler_runs_mark r d) (a d) (a (tr_tensor_diagonal_map_euler_runs_perm r d))) /\
     (!d. d IN D ==> tr_tensor_diagonal_map_euler_runs_check (tr_tensor_diagonal_map_euler_runs_key r d)
                       (tr_tensor_diagonal_map_euler_runs_mark r d) (c d) (c (tr_tensor_diagonal_map_euler_runs_perm r d)))
     ==> !d. d IN D ==> FST (c d) <= FST (a d)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "runs") (CONJUNCTS_THEN2 (LABEL_TAC "ha") (LABEL_TAC "hc"))) THEN
  USE_THEN "runs" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_map_euler_runs; BIJ; INJ]) THEN
  SUBGOAL_THEN `!n d. d IN D /\ FST (SND ((a:A->num#num#num option) d)) = n
                      ==> FST ((c:A->num#num#num option) d) <= FST (a d)` (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN ASM_SMT_TAC[tr_tensor_diagonal_map_euler_runs_check]);;

let TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_UNIQUE = prove
 (`!M b (D:A->bool) r (l:A->num#num#num option).
     tr_tensor_diagonal_map_euler_runs M b D r /\
     (!d. d IN D
          ==> tr_tensor_diagonal_map_euler_runs_check (tr_tensor_diagonal_map_euler_runs_key r d)
                (tr_tensor_diagonal_map_euler_runs_mark r d) (l d) (l (tr_tensor_diagonal_map_euler_runs_perm r d)))
     ==> !d. d IN D ==> l d = tr_tensor_diagonal_map_euler_runs_label r d`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "runs") (LABEL_TAC "hl")) THEN
  USE_THEN "runs" (ASSUME_TAC o CONJUNCT1 o CONJUNCT1 o CONJUNCT1 o
    REWRITE_RULE[tr_tensor_diagonal_map_euler_runs; BIJ; INJ]) THEN
  SUBGOAL_THEN `!d. d IN D ==> tr_tensor_diagonal_map_euler_runs_check (tr_tensor_diagonal_map_euler_runs_key r d)
                  (tr_tensor_diagonal_map_euler_runs_mark r d) (tr_tensor_diagonal_map_euler_runs_label r d)
                  (tr_tensor_diagonal_map_euler_runs_label r (tr_tensor_diagonal_map_euler_runs_perm r (d:A)))`
    (LABEL_TAC "hs") THENL
   [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_VALID]; ALL_TAC] THEN
  SUBGOAL_THEN `!d. d IN D ==> FST ((l:A->num#num#num option) d) = FST (tr_tensor_diagonal_map_euler_runs_label r d)`
    (LABEL_TAC "he") THENL
   [REWRITE_TAC[GSYM LE_ANTISYM] THEN X_GEN_TAC `d:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`M:num`; `b:num`; `D:A->bool`; `r:(A)tr_tensor_diagonal_map_euler_runs`;
                     `tr_tensor_diagonal_map_euler_runs_label (r:(A)tr_tensor_diagonal_map_euler_runs)`;
                     `l:A->num#num#num option`] TR_TENSOR_DIAGONAL_DISK_EULER_MONO);
      MP_TAC(ISPECL [`M:num`; `b:num`; `D:A->bool`; `r:(A)tr_tensor_diagonal_map_euler_runs`;
                     `l:A->num#num#num option`;
                     `tr_tensor_diagonal_map_euler_runs_label (r:(A)tr_tensor_diagonal_map_euler_runs)`]
        TR_TENSOR_DIAGONAL_DISK_EULER_MONO)] THEN
    ANTS_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n d. d IN D /\ FST (SND ((l:A->num#num#num option) d)) = n
                      ==> l d = tr_tensor_diagonal_map_euler_runs_label r d` (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN ASM_SMT_TAC[tr_tensor_diagonal_map_euler_runs_check]);;

let TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_AT_ROOT = prove
 (`!M b (D:A->bool) r d.
     tr_tensor_diagonal_map_euler_runs M b D r /\ d IN D
     ==> (FST (tr_tensor_diagonal_map_euler_runs_label r d) = tr_tensor_diagonal_map_euler_runs_key r d <=>
          tr_tensor_diagonal_map_euler_runs_root r d = d)`,
  SMT_TAC[tr_tensor_diagonal_map_euler_runs; TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_IN;
          tr_tensor_diagonal_map_euler_runs_label]);;

(* Counting unique elements by sums.                                         *)

let TR_TENSOR_DIAGONAL_DISK_EULER_UNIQUE_NSUM = prove
 (`!(s:A->bool) P. FINITE s ==> ((?!x. x IN s /\ P x) <=> nsum s (\x. if P x then 1 else 0) = 1)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM NSUM_RESTRICT_SET; NSUM_CONST; FINITE_RESTRICT;
    MULT_CLAUSES] THEN
  SUBGOAL_THEN `!t:A->bool. FINITE t ==> (CARD t = 1 <=> ?a. t = {a})`
    (fun th -> ASM_SIMP_TAC[th; FINITE_RESTRICT]) THENL
   [ASM_SMT_TAC[HAS_SIZE; ONE; HAS_SIZE_CLAUSES; CARD_SING];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_DISK_EULER_MOD_SUC_INJ = prove
 (`!b j k. j < b /\ k < b ==> ((k + 1) MOD b = (j + 1) MOD b <=> k = j)`,
  SMT_TAC[MOD_REFL; MOD_LT]);;


let TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ORDERED_EACH = prove
 (`!M b (D:A->bool) r i.
     tr_tensor_diagonal_map_euler_runs M b D r /\ tr_tensor_diagonal_map_euler_runs_ordered b D r /\
     (?!d. d IN D /\ tr_tensor_diagonal_map_euler_runs_mark r d = SOME 0) /\ i < b
     ==> ?!d. d IN D /\ tr_tensor_diagonal_map_euler_runs_mark r d = SOME i`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "runs") (CONJUNCTS_THEN2 (LABEL_TAC "ord")
    (CONJUNCTS_THEN2 (LABEL_TAC "h0") ASSUME_TAC))) THEN
  SUBGOAL_THEN `FINITE (D:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_FINITE]; ALL_TAC] THEN
  USE_THEN "runs" (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1) o
    GEN_REWRITE_RULE I [tr_tensor_diagonal_map_euler_runs]) THEN
  REMOVE_THEN "h0" MP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_UNIQUE_NSUM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. j < b
        ==> nsum D (\d. if tr_tensor_diagonal_map_euler_runs_mark (r:(A)tr_tensor_diagonal_map_euler_runs) d =
                           SOME ((j + 1) MOD b) then 1 else 0) =
            nsum D (\d. if tr_tensor_diagonal_map_euler_runs_mark r d = SOME j then 1 else 0)`
    (LABEL_TAC "key") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ABBREV_TAC `g = \d:A. if tr_tensor_diagonal_map_euler_runs_mark (r:(A)tr_tensor_diagonal_map_euler_runs)
                               (tr_tensor_diagonal_map_euler_runs_root r d) = SOME ((j + 1) MOD b) then 1 else 0` THEN
    MP_TAC(ISPECL [`g:A->num`; `tr_tensor_diagonal_map_euler_runs_perm (r:(A)tr_tensor_diagonal_map_euler_runs)`;
                   `D:A->bool`] NSUM_BIJECTION) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[BIJ; INJ; SURJ];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `nsum D (\d. (if tr_tensor_diagonal_map_euler_runs_mark (r:(A)tr_tensor_diagonal_map_euler_runs) d =
                     SOME ((j + 1) MOD b) then 1 else 0) +
                  ((g:A->num) o tr_tensor_diagonal_map_euler_runs_perm r) d) =
      nsum D (\d. (if tr_tensor_diagonal_map_euler_runs_mark r d = SOME j then 1 else 0) + g d)`
      MP_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `d:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN EXPAND_TAC "g" THEN
      MP_TAC(ISPEC `tr_tensor_diagonal_map_euler_runs_mark (r:(A)tr_tensor_diagonal_map_euler_runs) d` (cases "option")) THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_NEXT;
                  TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_STOP;
                  tr_tensor_diagonal_map_euler_runs_ordered;
                  tr_tensor_diagonal_map_euler_runs_label;
                  TR_TENSOR_DIAGONAL_DISK_EULER_MOD_SUC_INJ];
      ASM_SIMP_TAC[NSUM_ADD; ETA_AX] THEN ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `i < b` THEN SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    USE_THEN "key" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(i + 1) MOD b = SUC i` SUBST1_TAC THENL
     [REWRITE_TAC[ADD1] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The criterion with runs along the cut faces.                              *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_MAP_EULER_NET_MARKED = prove
 (`!b (V:A->bool) g t (r:(A#num)tr_tensor_diagonal_map_euler_runs) d.
     tr_tensor_diagonal_map_euler_net b V g t /\
     (!d i. d IN tr_tensor_diagonal_dart V
            ==> (tr_tensor_diagonal_map_euler_runs_mark r d = SOME i <=> i < b /\ d = t i)) /\
     d IN tr_tensor_diagonal_dart V
     ==> (MEM d (tr_tensor_diagonal_map_euler_net_boundary b t) <=> ~(tr_tensor_diagonal_map_euler_runs_mark r d = NONE))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_EULER_NET_MEM] THEN
  MP_TAC(ISPEC `tr_tensor_diagonal_map_euler_runs_mark (r:(A#num)tr_tensor_diagonal_map_euler_runs) d`
    (cases "option")) THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_MAP_EULER_NET_MEM_C = prove
 (`!M b (V:A->bool) g t (r:(A#num)tr_tensor_diagonal_map_euler_runs) c.
     tr_tensor_diagonal_map_euler_net b V g t /\
     tr_tensor_diagonal_map_euler_runs M b (tr_tensor_diagonal_dart V) r /\
     (!d. d IN tr_tensor_diagonal_dart V ==> tr_tensor_diagonal_map_euler_runs_perm r d = tr_tensor_diagonal_map_euler_face g d) /\
     (!d i. d IN tr_tensor_diagonal_dart V
            ==> (tr_tensor_diagonal_map_euler_runs_mark r d = SOME i <=> i < b /\ d = t i))
     ==> (c IN tr_tensor_diagonal_map_euler_net_C b V g t <=>
          !d. d IN tr_tensor_diagonal_dart V ==> c (tr_tensor_diagonal_map_euler_runs_root r d) = c d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_map_euler_net_C; IN_ELIM_THM; GSYM tr_tensor_diagonal_map_euler_net_boundary] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_EULER_NET_MARKED; TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_INVARIANT;
    TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_NEXT; tr_tensor_diagonal_map_euler_runs; BIJ; INJ]);;

let TR_TENSOR_DIAGONAL_MAP_EULER_NET_FINRANK_C = prove
 (`!M b (V:A->bool) g t (r:(A#num)tr_tensor_diagonal_map_euler_runs).
     FINITE V /\ tr_tensor_diagonal_map_euler_net b V g t /\
     tr_tensor_diagonal_map_euler_runs M b (tr_tensor_diagonal_dart V) r /\
     (!d. d IN tr_tensor_diagonal_dart V ==> tr_tensor_diagonal_map_euler_runs_perm r d = tr_tensor_diagonal_map_euler_face g d) /\
     (!d i. d IN tr_tensor_diagonal_dart V
            ==> (tr_tensor_diagonal_map_euler_runs_mark r d = SOME i <=> i < b /\ d = t i))
     ==> tr_tensor_diagonal_map_euler_finrank (tr_tensor_diagonal_dart V) (tr_tensor_diagonal_map_euler_net_C b V g t) =
         CARD {d | d IN tr_tensor_diagonal_dart V /\ tr_tensor_diagonal_map_euler_runs_root r d = d}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!d. d IN tr_tensor_diagonal_dart V
                    ==> (tr_tensor_diagonal_map_euler_runs_mark (r:(A#num)tr_tensor_diagonal_map_euler_runs) d = NONE <=>
                         ~MEM d (list_of_seq t b))` ASSUME_TAC THENL
   [REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `tr_tensor_diagonal_map_euler_runs_mark (r:(A#num)tr_tensor_diagonal_map_euler_runs) d` (cases "option")) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DISK_EULER_FINRANK_EQ THEN
  REWRITE_TAC[tr_tensor_diagonal_map_euler_net_C; IN_ELIM_THM; SUBSET] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DISK_EULER_FINITE_DART];
    SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    EXISTS_TAC `\d:A#num. &0` THEN REWRITE_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_INVARIANT;
      TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_IN;
      TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_ROOT];
    X_GEN_TAC `f:A#num->real` THEN
    EXISTS_TAC `\d:A#num. f (tr_tensor_diagonal_map_euler_runs_root (r:(A#num)tr_tensor_diagonal_map_euler_runs) d):real` THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_NEXT]]);;

let TR_TENSOR_DIAGONAL_MAP_EULER_NET_FOLLOWS_IFF = prove
 (`!M b (V:A->bool) g t (r:(A#num)tr_tensor_diagonal_map_euler_runs).
     0 < b /\ tr_tensor_diagonal_map_euler_net b V g t /\
     tr_tensor_diagonal_map_euler_runs M b (tr_tensor_diagonal_dart V) r /\
     (!d. d IN tr_tensor_diagonal_dart V ==> tr_tensor_diagonal_map_euler_runs_perm r d = tr_tensor_diagonal_map_euler_face g d) /\
     (!d i. d IN tr_tensor_diagonal_dart V
            ==> (tr_tensor_diagonal_map_euler_runs_mark r d = SOME i <=> i < b /\ d = t i))
     ==> ((!c. c IN tr_tensor_diagonal_map_euler_net_C b V g t ==> tr_tensor_diagonal_map_euler_net_follows b g t c) <=>
          tr_tensor_diagonal_map_euler_runs_ordered b (tr_tensor_diagonal_dart V) r)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN LABEL_TAC "all" th) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_map_euler_net] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_map_euler_net"
                     with Failure _ -> false)) THEN
  SUBGOAL_THEN `!c. c IN tr_tensor_diagonal_map_euler_net_C b V g t <=>
                    !d. d IN tr_tensor_diagonal_dart V
                        ==> c (tr_tensor_diagonal_map_euler_runs_root (r:(A#num)tr_tensor_diagonal_map_euler_runs) d) = c d`
    (LABEL_TAC "memC") THENL
   [GEN_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_EULER_NET_MEM_C]; ALL_TAC] THEN
  SUBGOAL_THEN `!d. d IN tr_tensor_diagonal_dart V
                    ==> tr_tensor_diagonal_map_euler_runs_perm (r:(A#num)tr_tensor_diagonal_map_euler_runs) d IN
                        tr_tensor_diagonal_dart V` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_map_euler_runs; BIJ; INJ]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < b ==> (i + 1) MOD b < b` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_euler_runs_ordered] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i:num) < b /\ (d:A#num) = (t:num->A#num) i` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\e:A#num. if tr_tensor_diagonal_map_euler_runs_root (r:(A#num)tr_tensor_diagonal_map_euler_runs) e =
                                              t ((i + 1) MOD b) then &1 else &0` o
      check (fun th -> is_forall (concl th) && (try fst(dest_const(fst(strip_comb(rand(snd(dest_forall(concl th))))))) =
        "tr_tensor_diagonal_map_euler_net_follows" with Failure _ -> false))) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_ROOT;
                tr_tensor_diagonal_map_euler_net_follows; tr_tensor_diagonal_map_euler_runs_label;
                  TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_STOP];
    ASM_SMT_TAC[tr_tensor_diagonal_map_euler_net_follows;
                tr_tensor_diagonal_map_euler_runs_ordered;
                tr_tensor_diagonal_map_euler_runs_label;
                TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ROOT_IN]]);;

let TR_TENSOR_DIAGONAL_MAP_EULER_NET_CRITERION_RUNS = prove
 (`!M b (V:A->bool) g t (r:(A#num)tr_tensor_diagonal_map_euler_runs).
     FINITE V /\ 0 < b /\ tr_tensor_diagonal_map_euler_net b V g t /\
     tr_tensor_diagonal_map_euler_runs M b (tr_tensor_diagonal_dart V) r /\
     (!d. d IN tr_tensor_diagonal_dart V ==> tr_tensor_diagonal_map_euler_runs_perm r d = tr_tensor_diagonal_map_euler_face g d) /\
     (!d i. d IN tr_tensor_diagonal_dart V
            ==> (tr_tensor_diagonal_map_euler_runs_mark r d = SOME i <=> i < b /\ d = t i))
     ==> (tr_tensor_diagonal_map_disk V g (tr_tensor_diagonal_map_euler_net_boundary b t) <=>
          CARD {d | d IN tr_tensor_diagonal_dart V /\ tr_tensor_diagonal_map_euler_runs_root r d = d} + CARD V =
          CARD {d | d IN tr_tensor_diagonal_dart V /\
                    (~(tr_tensor_diagonal_map_euler_runs_mark r d = NONE) \/
                     tr_tensor_diagonal_map_euler_runs_key r d < tr_tensor_diagonal_map_euler_runs_key r (g d))} + 1 /\
          tr_tensor_diagonal_map_euler_runs_ordered b (tr_tensor_diagonal_dart V) r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_EULER_NET_CRITERION] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_MAP_EULER_NET_FINRANK_C) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`b:num`; `V:A->bool`; `g:A#num->A#num`; `t:num->A#num`;
                 `tr_tensor_diagonal_map_euler_runs_key (r:(A#num)tr_tensor_diagonal_map_euler_runs)`]
    TR_TENSOR_DIAGONAL_MAP_EULER_NET_FINRANK_A) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_map_euler_runs]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_MAP_EULER_NET_FOLLOWS_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `{d | d IN tr_tensor_diagonal_dart V /\
         (MEM d (tr_tensor_diagonal_map_euler_net_boundary b t) \/
          tr_tensor_diagonal_map_euler_runs_key r d < tr_tensor_diagonal_map_euler_runs_key r ((g:A#num->A#num) d))} =
    {d | d IN tr_tensor_diagonal_dart V /\
         (~(tr_tensor_diagonal_map_euler_runs_mark (r:(A#num)tr_tensor_diagonal_map_euler_runs) d = NONE) \/
          tr_tensor_diagonal_map_euler_runs_key r d < tr_tensor_diagonal_map_euler_runs_key r (g d))}`
    SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_EULER_NET_MARKED];
    REWRITE_TAC[]]);;
