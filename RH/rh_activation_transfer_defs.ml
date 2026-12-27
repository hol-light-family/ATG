(* ========================================================================= *)
(* Momentum space and virtual spectral algebras (the local algebraic test    *)
(* of the ERH paper).                                                        *)
(*                                                                           *)
(* Momentum space. A point x of the plane gives the function                 *)
(* u |-> (u dot x) into the extended reals, and the momenta are the closure  *)
(* of the range of this map in the product topology:                         *)
(*   - the extended reals are the type lib_ereal of Tensor/lib_ereal.ml,     *)
(*     with its order topology lib_ereal_topology;                           *)
(*   - rh_eval_momentum x = \u. lib_ereal(u dot x);                          *)
(*   - rh_momentum_pi_topology is the product topology on the functions      *)
(*     real^2 -> lib_ereal (all linear coordinates, index set the plane);    *)
(*   - rh_momentum is the closure of the range of rh_eval_momentum in it,    *)
(*     a set of functions;                                                   *)
(*   - the type momentum is in bijection with that set:                      *)
(*     rh_momentum_coord P (the underlying function) lies in rh_momentum,    *)
(*     and every element of rh_momentum is the coordinate function of a      *)
(*     unique momentum (RH_MOMENTUM_COORD_IN, RH_MOMENTUM_COORD_INJ,         *)
(*     RH_MOMENTUM_COORD_SURJ). As for layouts and views, validity is in     *)
(*     the type: statements over momenta need no membership hypotheses, and  *)
(*     a set of momenta is momentum->bool;                                   *)
(*   - rh_momentum_topology is the subspace topology, transported to the     *)
(*     type: its open sets are the preimages under rh_momentum_coord of the  *)
(*     open sets of the ambient product (RH_MOMENTUM_TOPOLOGY_OPEN_IN), and  *)
(*     rh_momentum_coord is a homeomorphism onto rh_momentum with the        *)
(*     subspace topology (RH_MOMENTUM_COORD_HOMEOMORPHIC_MAP), from which    *)
(*     compactness and separation transfer;                                  *)
(*   - the momentum of a point, the zero momentum and the coordinate s       *)
(*     (pairing with the basis vector basis 1) are rh_momentum_of,           *)
(*     rh_momentum_zero and rh_momentum_s;                                   *)
(*   - rh_momentum_sums_to X Y Z (closure of the triples of x, y, x + y in   *)
(*     the cube of momentum space) is the closure in                         *)
(*     prod_topology mt (prod_topology mt mt), triples written X,Y,Z.        *)
(*                                                                           *)
(* Spectral algebras. The carrier of a spectral algebra (a commutative       *)
(* k-algebra) is on a type of its own, so a spectral algebra is not a HOL    *)
(* object but a polymorphic predicate:                                       *)
(*   rh_spectral_algebra (k:K ring) m (A:B ring) (alg:K->B) spec             *)
(* for a field k on any type K, a ring A on any type B (the carrier; rings   *)
(* of Library/ringtheory.ml are commutative), the algebra map alg (the       *)
(* scalar action c x is ring_mul A (alg c) x, as in algebra_module of        *)
(* Algebra/modules.ml) and the spectra spec : num -> B -> momentum -> bool.  *)
(* The predicate includes field k and ring_homomorphism (k,A) alg, and       *)
(* states every axiom for carrier elements. A statement about all spectral   *)
(* algebras is a theorem polymorphic in K and B; an existence statement      *)
(* exhibits (A,alg,spec) on the type of the construction. A definition       *)
(* that quantifies over spectral algebras inside a proposition needs type    *)
(* variables in the constant (phantom arguments of type B itself) or a       *)
(* fixed carrier type chosen where it is used.                               *)
(* The axioms, in the order of the definition: the spectra are closed in     *)
(* rh_momentum_topology; spec 0 x is empty; spec i x increases with i; it    *)
(* lies in spec m x; spec m x is empty exactly for x = 0; spec m 1 has at    *)
(* most the zero momentum; the spectrum of a sum lies in the union of the    *)
(* spectra; that of a scalar multiple (for c in the carrier of k) in the     *)
(* spectrum; the product axiom (tags a, b of num) and the split axiom. In    *)
(* the split axiom the k-linear maps L, R are module homomorphisms of        *)
(* algebra_module (k,A) alg to itself, and the threshold is t. Passing (P    *)
(* is not in spec i x) and the index tau are                                 *)
(* rh_spectral_algebra_pass spec i x P and                                   *)
(* rh_spectral_algebra_tau spec m x P (the greatest index up to m that       *)
(* passes, or 0; by recursion on m).                                         *)
(*                                                                           *)
(* The basic lemmas on the encoding of momentum space are RH_MOMENTUM_...;   *)
(* more on momentum space is in RH/rh_activation_transfer_momentum.ml.       *)
(* Arithmetic priority: num (prioritize_num); reals are annotated.           *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 26 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Multivariate/metric.ml";;
needs "Tensor/lib_ereal.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Momentum space.                                                           *)
(* ------------------------------------------------------------------------- *)

let rh_eval_momentum = new_definition
 `rh_eval_momentum (x:real^2) = \u:real^2. lib_ereal(u dot x)`;;

let rh_momentum_pi_topology = new_definition
 `rh_momentum_pi_topology =
    product_topology (:real^2) (\u:real^2. lib_ereal_topology)`;;

let rh_momentum = new_definition
 `rh_momentum =
    rh_momentum_pi_topology closure_of (IMAGE rh_eval_momentum (:real^2))`;;

let RH_MOMENTUM_PI_TOPOLOGY_TOPSPACE = prove
 (`topspace rh_momentum_pi_topology = (:real^2->lib_ereal)`,
  REWRITE_TAC[rh_momentum_pi_topology; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
              LIB_EREAL_TOPSPACE; CARTESIAN_PRODUCT_UNIV]);;

let RH_MOMENTUM_EXISTS = prove
 (`?f:real^2->lib_ereal. f IN rh_momentum`,
  EXISTS_TAC `rh_eval_momentum (vec 0)` THEN ASM_SMT_TAC[rh_momentum;
    CLOSURE_OF_SUBSET; RH_MOMENTUM_PI_TOPOLOGY_TOPSPACE; IN_IMAGE]);;

let RH_MOMENTUM_TYBIJ = new_type_definition "momentum"
  ("rh_momentum_abs","rh_momentum_rep") RH_MOMENTUM_EXISTS;;

let rh_momentum_coord = new_definition
 `rh_momentum_coord (P:momentum) = rh_momentum_rep P`;;

let rh_momentum_of = new_definition
 `rh_momentum_of (x:real^2) = rh_momentum_abs(rh_eval_momentum x)`;;

let rh_momentum_zero = new_definition
 `rh_momentum_zero = rh_momentum_of (vec 0)`;;

let rh_momentum_s = new_definition
 `rh_momentum_s (P:momentum) = rh_momentum_coord P (basis 1)`;;

let rh_momentum_topology = new_definition
 `rh_momentum_topology =
    topology {v | ?u. open_in rh_momentum_pi_topology u /\
                      v = {P:momentum | rh_momentum_coord P IN u}}`;;

let rh_momentum_sums_to = new_definition
 `rh_momentum_sums_to (X:momentum) (Y:momentum) (Z:momentum) <=>
    (X,Y,Z) IN
    (prod_topology rh_momentum_topology
       (prod_topology rh_momentum_topology rh_momentum_topology))
    closure_of
    {(rh_momentum_of x,rh_momentum_of y,rh_momentum_of (x + y)) |
     x IN (:real^2) /\ y IN (:real^2)}`;;

(* ------------------------------------------------------------------------- *)
(* Basic facts of the encoding.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_MOMENTUM_COORD_IN = prove
 (`!P:momentum. rh_momentum_coord P IN rh_momentum`,
  REWRITE_TAC[rh_momentum_coord] THEN MESON_TAC[RH_MOMENTUM_TYBIJ]);;

let RH_MOMENTUM_COORD_INJ = prove
 (`!P Q:momentum. rh_momentum_coord P = rh_momentum_coord Q <=> P = Q`,
  REWRITE_TAC[rh_momentum_coord] THEN MESON_TAC[RH_MOMENTUM_TYBIJ]);;

let RH_MOMENTUM_COORD_SURJ = prove
 (`!f. f IN rh_momentum <=> ?P:momentum. rh_momentum_coord P = f`,
  REWRITE_TAC[rh_momentum_coord] THEN MESON_TAC[RH_MOMENTUM_TYBIJ]);;

let RH_MOMENTUM_COORD_ABS = prove
 (`!f. f IN rh_momentum ==> rh_momentum_coord(rh_momentum_abs f) = f`,
  REWRITE_TAC[rh_momentum_coord] THEN MESON_TAC[RH_MOMENTUM_TYBIJ]);;

let RH_MOMENTUM_EVAL_IN = prove
 (`!x:real^2. rh_eval_momentum x IN rh_momentum`,
  ASM_SMT_TAC[rh_momentum; CLOSURE_OF_SUBSET; RH_MOMENTUM_PI_TOPOLOGY_TOPSPACE;
    IN_IMAGE]);;

let RH_MOMENTUM_COORD_OF = prove
 (`!x:real^2. rh_eval_momentum x IN rh_momentum /\
              rh_momentum_coord(rh_momentum_of x) = rh_eval_momentum x`,
  SIMP_TAC[RH_MOMENTUM_EVAL_IN; rh_momentum_of; RH_MOMENTUM_COORD_ABS]);;

let RH_MOMENTUM_TOPOLOGY_ISTOPOLOGY = prove
 (`istopology {v | ?u. open_in rh_momentum_pi_topology u /\
                       v = {P:momentum | rh_momentum_coord P IN u}}`,
  REWRITE_TAC[istopology; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_EMPTY];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `u:(real^2->lib_ereal)->bool` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `w:(real^2->lib_ereal)->bool` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `u INTER w:(real^2->lib_ereal)->bool` THEN
    ASM_SIMP_TAC[OPEN_IN_INTER] THEN SET_TAC[];
    X_GEN_TAC `k:(momentum->bool)->bool`
      THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_TAC THEN
    EXISTS_TAC `UNIONS {u | open_in rh_momentum_pi_topology u /\
                            {P:momentum | rh_momentum_coord P IN u} IN k}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_UNIONS THEN SIMP_TAC[IN_ELIM_THM];
      REWRITE_TAC[EXTENSION; IN_UNIONS; IN_ELIM_THM] THEN
      X_GEN_TAC `P:momentum` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `v:momentum->bool` STRIP_ASSUME_TAC) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `v:momentum->bool`) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN
          `u:(real^2->lib_ereal)->bool` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `u:(real^2->lib_ereal)->bool` THEN
        UNDISCH_TAC `(P:momentum) IN v` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SMT_TAC[];
        ASM_SMT_TAC[]]]]);;

let RH_MOMENTUM_TOPOLOGY_OPEN_IN = prove
 (`!v. open_in rh_momentum_topology v <=>
       ?u. open_in rh_momentum_pi_topology u /\
           v = {P:momentum | rh_momentum_coord P IN u}`,
  GEN_TAC THEN REWRITE_TAC[rh_momentum_topology] THEN
  MP_TAC RH_MOMENTUM_TOPOLOGY_ISTOPOLOGY THEN
  REWRITE_TAC[topology_tybij] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM IN] THEN REWRITE_TAC[IN_ELIM_THM]);;

let RH_MOMENTUM_TOPOLOGY_TOPSPACE = prove
 (`topspace rh_momentum_topology = (:momentum)`,
  REWRITE_TAC[EXTENSION; IN_UNIV; topspace; IN_UNIONS; IN_ELIM_THM;
              RH_MOMENTUM_TOPOLOGY_OPEN_IN] THEN
  ASM_SMT_TAC[IN_UNIV; OPEN_IN_TOPSPACE; RH_MOMENTUM_PI_TOPOLOGY_TOPSPACE]);;

let RH_MOMENTUM_COORD_HOMEOMORPHIC_MAP = prove
 (`homeomorphic_map
     (rh_momentum_topology,subtopology rh_momentum_pi_topology rh_momentum)
     rh_momentum_coord`,
  MATCH_MP_TAC BIJECTIVE_OPEN_IMP_HOMEOMORPHIC_MAP THEN
  REWRITE_TAC[continuous_map; open_map; RH_MOMENTUM_TOPOLOGY_TOPSPACE;
              TOPSPACE_SUBTOPOLOGY; RH_MOMENTUM_PI_TOPOLOGY_TOPSPACE;
              INTER_UNIV; IN_UNIV; RH_MOMENTUM_COORD_IN; RH_MOMENTUM_COORD_INJ;
              OPEN_IN_SUBTOPOLOGY; RH_MOMENTUM_TOPOLOGY_OPEN_IN] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_MOMENTUM_COORD_IN];
    X_GEN_TAC `v:momentum->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN
      `u:(real^2->lib_ereal)->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u:(real^2->lib_ereal)->bool` THEN ASM_REWRITE_TAC[EXTENSION;
      IN_IMAGE; IN_INTER; IN_ELIM_THM] THEN
    MESON_TAC[RH_MOMENTUM_COORD_SURJ];
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN
    MESON_TAC[RH_MOMENTUM_COORD_SURJ]]);;

(* ------------------------------------------------------------------------- *)
(* Virtual spectral algebras (polymorphic predicate, see the header).        *)
(* ------------------------------------------------------------------------- *)

let rh_spectral_algebra = new_definition
 `rh_spectral_algebra (k:K ring) (m:num) (A:B ring) (alg:K->B)
                      (spec:num->B->momentum->bool) <=>
    field k /\ ring_homomorphism (k,A) alg /\
    (!i x. x IN ring_carrier A
           ==> closed_in rh_momentum_topology (spec i x)) /\
    (!x. x IN ring_carrier A ==> spec 0 x = {}) /\
    (!i j x. i <= j /\ x IN ring_carrier A ==> spec i x SUBSET spec j x) /\
    (!i x. x IN ring_carrier A ==> spec i x SUBSET spec m x) /\
    (!x. x IN ring_carrier A ==> (spec m x = {} <=> x = ring_0 A)) /\
    spec m (ring_1 A) SUBSET {rh_momentum_zero} /\
    (!i x y. x IN ring_carrier A /\ y IN ring_carrier A
             ==> spec i (ring_add A x y) SUBSET spec i x UNION spec i y) /\
    (!i c x. c IN ring_carrier k /\ x IN ring_carrier A
             ==> spec i (ring_mul A (alg c) x) SUBSET spec i x) /\
    (!i x y P. x IN ring_carrier A /\ y IN ring_carrier A /\
               P IN spec i (ring_mul A x y)
               ==> ?X Y a b. rh_momentum_sums_to X Y P /\
                             X IN spec (a + 1) x /\ Y IN spec (b + 1) y /\
                             a < i /\ b < i /\
                             (~(X = rh_momentum_zero) \/
                              ~(Y = rh_momentum_zero)
                              ==> a + b < i)) /\
    (!(u:real^2) (t:real).
        ?L R. module_homomorphism k
                (algebra_module (k,A) alg,algebra_module (k,A) alg) L /\
              module_homomorphism k
                (algebra_module (k,A) alg,algebra_module (k,A) alg) R /\
              (!x. x IN ring_carrier A ==> ring_add A (L x) (R x) = x) /\
              (!i x. x IN ring_carrier A
                     ==> spec i (L x) SUBSET
                         spec i x INTER
                         {P | lib_ereal_le (rh_momentum_coord P u)
                                           (lib_ereal t)}) /\
              (!i x. x IN ring_carrier A
                     ==> spec i (R x) SUBSET
                         spec i x INTER
                         {P | lib_ereal_le (lib_ereal t)
                                           (rh_momentum_coord P u)}))`;;

let rh_spectral_algebra_pass = new_definition
 `rh_spectral_algebra_pass (spec:num->B->momentum->bool) i x P <=>
    ~(P IN spec i x)`;;

let rh_spectral_algebra_tau = define
 `(rh_spectral_algebra_tau (spec:num->B->momentum->bool) 0 x P = 0) /\
  (rh_spectral_algebra_tau spec (SUC m) x P =
     if rh_spectral_algebra_pass spec (SUC m) x P then SUC m
     else rh_spectral_algebra_tau spec m x P)`;;
