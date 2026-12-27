(* ========================================================================= *)
(* Geometry interface for finite wire metrics: distance matrices and their   *)
(* pullbacks (tr_tensor_wire_geometry_distance_pull), the pseudometric       *)
(* condition (tr_tensor_wire_geometry_is_pseudo), strict violation of the    *)
(* four-point condition (tr_tensor_wire_geometry_non_tree), points a         *)
(* fraction of the way between two points                                    *)
(* (tr_tensor_wire_geometry_between), the metric laws obtained from wire     *)
(* prices (tr_tensor_wire_geometry_wire_laws: Busemann convexity and the     *)
(* shifted crossing inequality), abstract families of finite pseudometrics   *)
(* closed under pullback, scaling and insertion of intermediate points       *)
(* (tr_tensor_wire_geometry_family), extra conditions preserved by           *)
(* insertion (tr_tensor_wire_geometry_constraint). The statement of the two  *)
(* results of the purely metric part of the argument (Kirszbraun extension   *)
(* with constraints, and planar metrics from a non-tree metric) is a         *)
(* theorem of Tensor/tr_tensor_wire_geometry_kirsz.ml; no proposition names  *)
(* it.                                                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A distance matrix is d:I->I->real (no constant). Families, constraints  *)
(*   and the two metric results quantify over finite nonempty site sets      *)
(*   s:I->bool of one site type I, a type variable of the predicates (the    *)
(*   files that use them choose it, e.g. the universal index type). A        *)
(*   distance matrix on s is a function whose values matter on s only; maps  *)
(*   between site sets are functions on I mapping one site set into          *)
(*   another, with injectivity on the set where it is needed.                *)
(* - A family is a predicate tr_tensor_wire_geometry_family good on          *)
(*   good:(I->bool)->(I->I->real)->bool. Of its conjuncts:                   *)
(*   (a) the first says that good s d depends only on the values of d on s;  *)
(*   (b) closedness is sequential closedness under convergence of all        *)
(*       entries on s, which is equivalent to closedness in the product of   *)
(*       reals for finitely many entries; the topological form is            *)
(*       TR_TENSOR_WIRE_GEOMETRY_FAMILY_CLOSED_IN in the product topology on *)
(*       s CROSS s;                                                          *)
(*   (c) insertion: the new point is any z outside s, and the new site set   *)
(*       is z INSERT s, with d' agreeing with d on s.                        *)
(* - A constraint is holds:(A->I)->(I->bool)->(I->I->real)->bool with the    *)
(*   marking i:A->I mapping all of A into s, with the predicate              *)
(*   tr_tensor_wire_geometry_constraint good holds, its conjuncts stated as  *)
(*   in (a), (b), (c); the marking of the enlarged set is i itself.          *)
(* - The two metric results are no predicate: their conjunction, in the      *)
(*   encoding of families and constraints, is the statement of               *)
(*   TR_TENSOR_WIRE_GEOMETRY_METRIC_RESULTS_ASSEMBLY_STEP                    *)
(*   (Tensor/tr_tensor_wire_geometry_kirsz.ml), a theorem polymorphic in the *)
(*   marking type A and the site type I. Both conjuncts assume               *)
(*   INFINITE(:I): insertion in a family needs a site outside the current    *)
(*   site set, so on a finite site type they can fail. A file that uses      *)
(*   them takes an infinite site type such as the universal index type.      *)
(* - The plane is real^2 with dist.                                          *)
(* Priority: prioritize_real, mostly real arithmetic on distances.           *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/metric.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Distance matrices.                                                        *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_wire_geometry_distance_pull = new_definition
 `tr_tensor_wire_geometry_distance_pull (d:J->J->real) (f:I->J) =
        \x y. d (f x) (f y)`;;

let tr_tensor_wire_geometry_is_pseudo = new_definition
 `tr_tensor_wire_geometry_is_pseudo (s:I->bool) (d:I->I->real) <=>
        (!x. x IN s ==> d x x = &0) /\
        (!x y. x IN s /\ y IN s ==> d x y = d y x) /\
        (!x y z. x IN s /\ y IN s /\ z IN s ==> d x z <= d x y + d y z)`;;

let tr_tensor_wire_geometry_non_tree = new_definition
 `tr_tensor_wire_geometry_non_tree (s:I->bool) (d:I->I->real) <=>
        ?a b c e. a IN s /\ b IN s /\ c IN s /\ e IN s /\
                  max (d a c + d b e) (d a e + d b c) < d a b + d c e`;;

let tr_tensor_wire_geometry_between = new_definition
 `tr_tensor_wire_geometry_between (d:I->I->real) a b z t <=>
        d a z = t * d a b /\ d z b = (&1 - t) * d a b`;;

let tr_tensor_wire_geometry_wire_laws = new_definition
 `tr_tensor_wire_geometry_wire_laws (s:I->bool) (d:I->I->real) <=>
        tr_tensor_wire_geometry_is_pseudo s d /\
        (!a b z a' b' z' t.
            a IN s /\ b IN s /\ z IN s /\ a' IN s /\ b' IN s /\ z' IN s /\
            &0 <= t /\ t <= &1 /\
            tr_tensor_wire_geometry_between d a b z t /\
            tr_tensor_wire_geometry_between d a' b' z' t
            ==> d z z' <= (&1 - t) * d a a' + t * d b b') /\
        (!x y z w t u e p p' n n'.
            x IN s /\ y IN s /\ z IN s /\ w IN s /\
            p IN s /\ p' IN s /\ n IN s /\ n' IN s /\
            &0 < t /\ &0 < u /\
            --(t pow 2 + u pow 2) < e /\ e < t pow 2 + u pow 2
            ==> t * d x y + u * d z w <=
                max (t * (d x p + d y p') + u * (d z p + d w p') +
                     sqrt(t pow 2 + u pow 2 + e) * d p p')
                    (t * (d x n + d y n') + u * (d w n + d z n') +
                     sqrt(t pow 2 + u pow 2 - e) * d n n'))`;;

(* ------------------------------------------------------------------------- *)
(* Families of finite pseudometrics and constraints.                         *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_wire_geometry_family = new_definition
 `tr_tensor_wire_geometry_family (good:(I->bool)->(I->I->real)->bool) <=>
        (!s d d'. FINITE s /\ ~(s = {}) /\ good s d /\
                  (!x y. x IN s /\ y IN s ==> d' x y = d x y)
                  ==> good s d') /\
        (!s d dn. FINITE s /\ ~(s = {}) /\ (!n. good s (dn n)) /\
                  (!x y. x IN s /\ y IN s
                         ==> ((\n. dn n x y) ---> d x y) sequentially)
                  ==> good s d) /\
        (!s t d f. FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {}) /\
                   good t d /\ (!x. x IN s ==> f x IN t)
                   ==> good s (tr_tensor_wire_geometry_distance_pull d f)) /\
        (!s d c. FINITE s /\ ~(s = {}) /\ good s d /\ &0 < c
                 ==> good s (\x y. c * d x y)) /\
        (!s d a b t. FINITE s /\ ~(s = {}) /\ good s d /\
                     a IN s /\ b IN s /\ &0 <= t /\ t <= &1
                     ==> !z. ~(z IN s)
                             ==> ?d'. good (z INSERT s) d' /\
                                      (!x y. x IN s /\ y IN s
                                             ==> d' x y = d x y) /\
                                      tr_tensor_wire_geometry_between
                                        d' a b z t) /\
        (!s d. FINITE s /\ ~(s = {}) /\ good s d
               ==> tr_tensor_wire_geometry_wire_laws s d)`;;

let tr_tensor_wire_geometry_constraint = new_definition
 `tr_tensor_wire_geometry_constraint
    (good:(I->bool)->(I->I->real)->bool)
    (holds:(A->I)->(I->bool)->(I->I->real)->bool) <=>
        (!i s d d'. FINITE s /\ ~(s = {}) /\ (!c. i c IN s) /\ holds i s d /\
                    (!x y. x IN s /\ y IN s ==> d' x y = d x y)
                    ==> holds i s d') /\
        (!i s d dn. FINITE s /\ ~(s = {}) /\ (!c. i c IN s) /\
                    (!n. holds i s (dn n)) /\
                    (!x y. x IN s /\ y IN s
                           ==> ((\n. dn n x y) ---> d x y) sequentially)
                    ==> holds i s d) /\
        (!i s t d f. FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {}) /\
                     (!c. i c IN s) /\ (!x. x IN s ==> f x IN t) /\
                     holds (f o i) t d
                     ==> holds i s (tr_tensor_wire_geometry_distance_pull d f)) /\
        (!i s d. FINITE s /\ ~(s = {}) /\ (!c. i c IN s) /\ holds i s d
                 ==> good s d) /\
        (!i s d a b t. FINITE s /\ ~(s = {}) /\ (!c. i c IN s) /\
                       holds i s d /\ a IN s /\ b IN s /\ &0 <= t /\ t <= &1
                       ==> !z. ~(z IN s)
                               ==> ?d'. holds i (z INSERT s) d' /\
                                        (!x y. x IN s /\ y IN s
                                               ==> d' x y = d x y) /\
                                        tr_tensor_wire_geometry_between
                                          d' a b z t)`;;

(* Closedness in the topological form: closed sets of the product topology   *)
(* on the entries indexed by pairs of sites.                                 *)

let TR_TENSOR_WIRE_GEOMETRY_FAMILY_CLOSED_IN = prove
 (`!(good:(I->bool)->(I->I->real)->bool) s.
        tr_tensor_wire_geometry_family good /\ FINITE s /\ ~(s = {})
        ==> closed_in (product_topology (s CROSS s) (\p. euclideanreal))
                      {d | EXTENSIONAL (s CROSS s) d /\ good s (\x y. d(x,y))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `metrizable_space
      (product_topology ((s:I->bool) CROSS s) (\p:I#I. euclideanreal))`
  MP_TAC THENL
   [ASM_SIMP_TAC[METRIZABLE_SPACE_PRODUCT_TOPOLOGY;
      METRIZABLE_SPACE_EUCLIDEANREAL; FINITE_IMP_COUNTABLE; FINITE_RESTRICT;
      FINITE_CROSS];
    REWRITE_TAC[metrizable_space] THEN
    DISCH_THEN(X_CHOOSE_TAC `met:(I#I->real)metric`)] THEN
  REWRITE_TAC[GSYM CLOSURE_OF_EQ] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[CLOSURE_OF_SEQUENTIALLY; SUBSET; IN_ELIM_THM; IN_INTER] THEN
    X_GEN_TAC `d:I#I->real` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `f:num->I#I->real` STRIP_ASSUME_TAC)) THEN
    UNDISCH_TAC `limit (mtopology met) (f:num->I#I->real) d sequentially` THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) then REWRITE_TAC[GSYM th]
                            else failwith "not an equation") THEN
    REWRITE_TAC[LIMIT_COMPONENTWISE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[tr_tensor_wire_geometry_family]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `\n x y. (f:num->I#I->real) n (x,y)` THEN
    ASM_SMT_TAC[tendsto_real_def; IN_CROSS];
    ASM_SIMP_TAC[CLOSURE_OF_SUBSET; TOPSPACE_PRODUCT_TOPOLOGY; SUBSET;
      IN_ELIM_THM; cartesian_product; o_THM; TOPSPACE_EUCLIDEANREAL; IN_UNIV]]);;
