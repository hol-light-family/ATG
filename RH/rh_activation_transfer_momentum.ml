(* ========================================================================= *)
(* Topology and linear coordinates of momentum space.                        *)
(*                                                                           *)
(* Momentum space is compact Hausdorff (a closed subspace of a product of    *)
(* extended real lines); the coordinates are continuous, the planar points   *)
(* are dense, every coordinate function is odd and positively homogeneous,   *)
(* distinct momenta are separated by a coordinate threshold, and the closed  *)
(* addition relation rh_momentum_sums_to has the expected basic properties.  *)
(*                                                                           *)
(* Encoding (RH/rh_activation_transfer_defs.ml): the type momentum with      *)
(* rh_momentum_coord, rh_momentum_of, rh_momentum_zero and rh_momentum_s     *)
(* (the coordinate at basis 1), the topology                                 *)
(* rh_momentum_topology and rh_momentum_sums_to. The extended reals are the  *)
(* type lib_ereal (Tensor/lib_ereal.ml); the product of a real a and an      *)
(* extended real t is lib_ereal_cmul a t (0 times top is 0). Continuity is   *)
(* continuous_map (the plane has the topology euclidean).                    *)
(*  - Momentum space is Hausdorff and compact:                               *)
(*    RH_MOMENTUM_HAUSDORFF_SPACE and RH_MOMENTUM_COMPACT_SPACE.             *)
(*  - The density of the planar points (RH_MOMENTUM_DENSE_RANGE_OF) is       *)
(*    stated as: the closure of the image of rh_momentum_of is everything.   *)
(*  - The induction principle RH_MOMENTUM_SUMS_TO_INDUCTION has the          *)
(*    predicate p as a variable; triples are written with FST and SND.       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 38 of the 44 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_activation_transfer_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Momentum space is compact Hausdorff.                                      *)
(* ------------------------------------------------------------------------- *)

let RH_MOMENTUM_CONTINUOUS_LIB_EREAL = prove
 (`continuous_map (euclideanreal,lib_ereal_topology) lib_ereal`,
  REWRITE_TAC[continuous_map; TOPSPACE_EUCLIDEANREAL; LIB_EREAL_TOPSPACE;
              IN_UNIV; GSYM REAL_OPEN_IN; real_open; IN_ELIM_THM] THEN
  ASM_SMT_TAC[LIB_EREAL_OPEN_IN]);;

let RH_MOMENTUM_CONTINUOUS_LIB_EREAL_NEG = prove
 (`continuous_map (lib_ereal_topology,lib_ereal_topology) lib_ereal_neg`,
  ASM_SMT_TAC[LIB_EREAL_LIMIT_NEG; CONTINUOUS_MAP_ID;
    CONTINUOUS_MAP_ATPOINTOF]);;

let RH_MOMENTUM_LIB_EREAL_CMUL_LT = prove
 (`!c y s. &0 < c
           ==> (lib_ereal_lt (lib_ereal y) (lib_ereal_cmul c s) <=>
                lib_ereal_lt (lib_ereal (y / c)) s) /\
               (lib_ereal_lt (lib_ereal_cmul c s) (lib_ereal y) <=>
                lib_ereal_lt s (lib_ereal (y / c)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `s:lib_ereal` LIB_EREAL_CASES) THEN STRIP_TAC THEN
  ASM_SMT_TAC[lib_ereal_cmul; LIB_EREAL_LT; REAL_LT_LDIV_EQ; REAL_LT_RDIV_EQ]);;

let RH_MOMENTUM_CONTINUOUS_LIB_EREAL_CMUL_POS = prove
 (`!c. &0 < c
       ==> continuous_map (lib_ereal_topology,lib_ereal_topology)
                          (lib_ereal_cmul c)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CONTINUOUS_MAP_ATPOINTOF; LIB_EREAL_TOPSPACE; IN_UNIV] THEN
  X_GEN_TAC `t:lib_ereal` THEN
  MP_TAC(ISPEC `lib_ereal_topology` CONTINUOUS_MAP_ID) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_ATPOINTOF; LIB_EREAL_TOPSPACE; IN_UNIV;
    LIB_EREAL_LIMIT; RH_MOMENTUM_LIB_EREAL_CMUL_LT]);;

let RH_MOMENTUM_CONTINUOUS_LIB_EREAL_CMUL = prove
 (`!c. continuous_map (lib_ereal_topology,lib_ereal_topology)
                      (lib_ereal_cmul c)`,
  GEN_TAC THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
   (REAL_ARITH `c = &0 \/ &0 < c \/ c < &0`) THEN
  ASM_SIMP_TAC[RH_MOMENTUM_CONTINUOUS_LIB_EREAL_CMUL_POS] THENL
   [SUBGOAL_THEN `lib_ereal_cmul (&0) = \t. lib_ereal(&0)` SUBST1_TAC THENL
     [ASM_SMT_TAC[LIB_EREAL_CASES; lib_ereal_cmul];
      REWRITE_TAC[CONTINUOUS_MAP_CONST; LIB_EREAL_TOPSPACE; IN_UNIV]];
    SUBGOAL_THEN `lib_ereal_cmul c = lib_ereal_neg o lib_ereal_cmul (--c)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_SMT_TAC[LIB_EREAL_CASES;
       lib_ereal_cmul; lib_ereal_neg];
      ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; RH_MOMENTUM_CONTINUOUS_LIB_EREAL_NEG;
        RH_MOMENTUM_CONTINUOUS_LIB_EREAL_CMUL_POS]]]);;

let RH_MOMENTUM_LIB_EREAL_LT_NEG = prove
 (`!s t. lib_ereal_lt (lib_ereal_neg s) (lib_ereal_neg t) <=>
         lib_ereal_lt t s`,
  REWRITE_TAC[lib_ereal_lt; LIB_EREAL_LE_NEG] THEN
  MESON_TAC[LIB_EREAL_NEG_NEG]);;

let RH_MOMENTUM_EREAL_ADD_GT = prove
 (`!a b r. lib_ereal_lt (lib_ereal r) (lib_ereal_add a b)
           ==> ?r1 r2. lib_ereal_lt (lib_ereal r1) a /\
                       lib_ereal_lt (lib_ereal r2) b /\ r <= r1 + r2`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `a:lib_ereal` LIB_EREAL_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[lib_ereal_add; LIB_EREAL_LT] THEN
  MP_TAC(SPEC `b:lib_ereal` LIB_EREAL_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[lib_ereal_add; LIB_EREAL_LT] THEN
  FIRST
   [MAP_EVERY EXISTS_TAC [`r:real`; `&0`] THEN REAL_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`r - x + &1`; `x - &1`] THEN REAL_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`x - &1`; `r - x + &1`] THEN REAL_ARITH_TAC;
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`x - (x + x' - r) / &2`; `x' - (x + x' - r) / &2`] THEN
    ASM_REAL_ARITH_TAC]);;

let RH_MOMENTUM_EREAL_ADD_LT = prove
 (`!a b r. ~(a = lib_ereal_top /\ b = lib_ereal_bot) /\
           ~(a = lib_ereal_bot /\ b = lib_ereal_top) /\
           lib_ereal_lt (lib_ereal_add a b) (lib_ereal r)
           ==> ?r1 r2. lib_ereal_lt a (lib_ereal r1) /\
                       lib_ereal_lt b (lib_ereal r2) /\ r1 + r2 <= r`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `a:lib_ereal` LIB_EREAL_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[lib_ereal_add; LIB_EREAL_LT;
                                  LIB_EREAL_DISTINCT] THEN
  MP_TAC(SPEC `b:lib_ereal` LIB_EREAL_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[lib_ereal_add; LIB_EREAL_LT;
                                  LIB_EREAL_DISTINCT] THEN
  FIRST
   [MAP_EVERY EXISTS_TAC [`r:real`; `&0`] THEN REAL_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`r - x - &1`; `x + &1`] THEN REAL_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`x + &1`; `r - x - &1`] THEN REAL_ARITH_TAC;
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`x + (r - x - x') / &2`; `x' + (r - x - x') / &2`] THEN
    ASM_REAL_ARITH_TAC]);;

let RH_MOMENTUM_CONTINUOUS_COORD_AMBIENT = prove
 (`continuous_map (rh_momentum_topology,rh_momentum_pi_topology)
                  rh_momentum_coord`,
  ASM_SMT_TAC[RH_MOMENTUM_COORD_HOMEOMORPHIC_MAP;
    HOMEOMORPHIC_IMP_CONTINUOUS_MAP; CONTINUOUS_MAP_IN_SUBTOPOLOGY]);;

let RH_MOMENTUM_PI_PROJECTION = prove
 (`!u:real^2. continuous_map (rh_momentum_pi_topology,lib_ereal_topology)
                             (\f. f u)`,
  ASM_SMT_TAC[rh_momentum_pi_topology; CONTINUOUS_MAP_PRODUCT_PROJECTION]);;

let RH_MOMENTUM_PI_PROJECTION_COMPOSE = prove
 (`!(h:lib_ereal->lib_ereal) u:real^2.
        continuous_map (lib_ereal_topology,lib_ereal_topology) h
        ==> continuous_map (rh_momentum_pi_topology,lib_ereal_topology)
                           (\f. h (f u))`,
  ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; o_DEF; RH_MOMENTUM_PI_PROJECTION]);;

let RH_MOMENTUM_CONTINUOUS_EVAL = prove
 (`!u:real^2. continuous_map (euclidean,lib_ereal_topology)
                             (\x:real^2. lib_ereal(u dot x))`,
  GEN_TAC THEN
  SUBGOAL_THEN `(\x:real^2. lib_ereal(u dot x)) = lib_ereal o (\x. u dot x)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `euclideanreal` THEN
  ASM_SMT_TAC[RH_MOMENTUM_CONTINUOUS_LIB_EREAL; CONTINUOUS_MAP_EQ_LIFT;
              CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN; CONTINUOUS_ON_LIFT_DOT]);;

let RH_MOMENTUM_COORD_EQ_CLOSURE = prove
 (`!FF GG:(real^2->lib_ereal)->lib_ereal.
        continuous_map (rh_momentum_pi_topology,lib_ereal_topology) FF /\
        continuous_map (rh_momentum_pi_topology,lib_ereal_topology) GG /\
        (!x. FF (rh_eval_momentum x) = GG (rh_eval_momentum x))
        ==> !P. FF (rh_momentum_coord P) = GG (rh_momentum_coord P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_MOMENTUM_COORD_IN) THEN
  REWRITE_TAC[rh_momentum] THEN
  SPEC_TAC(`rh_momentum_coord P`,`f:real^2->lib_ereal`) THEN
  MATCH_MP_TAC FORALL_IN_CLOSURE_OF_EQ THEN
  ASM_SMT_TAC[LIB_EREAL_HAUSDORFF_SPACE; FORALL_IN_IMAGE]);;

let RH_MOMENTUM_HAUSDORFF_SPACE = prove
 (`hausdorff_space rh_momentum_topology`,
  ASM_SMT_TAC[RH_MOMENTUM_COORD_HOMEOMORPHIC_MAP;
    HOMEOMORPHIC_MAP_IMP_HOMEOMORPHIC_SPACE; HOMEOMORPHIC_HAUSDORFF_SPACE;
    HAUSDORFF_SPACE_SUBTOPOLOGY; rh_momentum_pi_topology;
    HAUSDORFF_SPACE_PRODUCT_TOPOLOGY; LIB_EREAL_HAUSDORFF_SPACE]);;

let RH_MOMENTUM_COMPACT_SPACE = prove
 (`compact_space rh_momentum_topology`,
  ASM_SMT_TAC[RH_MOMENTUM_COORD_HOMEOMORPHIC_MAP;
    HOMEOMORPHIC_MAP_IMP_HOMEOMORPHIC_SPACE; HOMEOMORPHIC_COMPACT_SPACE;
    COMPACT_SPACE_SUBTOPOLOGY; CLOSED_IN_COMPACT_SPACE; rh_momentum_pi_topology;
    COMPACT_SPACE_PRODUCT_TOPOLOGY; LIB_EREAL_COMPACT_SPACE; rh_momentum;
    CLOSED_IN_CLOSURE_OF]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates of planar momenta and of the zero momentum.                   *)
(* ------------------------------------------------------------------------- *)

let RH_MOMENTUM_OF_ZERO = prove
 (`rh_momentum_of (vec 0) = rh_momentum_zero`,
  REWRITE_TAC[rh_momentum_zero]);;

let RH_MOMENTUM_OF_COORD = prove
 (`!x u:real^2. rh_momentum_coord (rh_momentum_of x) u = lib_ereal(u dot x)`,
  REWRITE_TAC[RH_MOMENTUM_COORD_OF; rh_eval_momentum]);;

let RH_MOMENTUM_OF_S = prove
 (`!x:real^2. rh_momentum_s (rh_momentum_of x) = lib_ereal(x$1)`,
  SIMP_TAC[rh_momentum_s; RH_MOMENTUM_OF_COORD; DOT_BASIS; DIMINDEX_2; ARITH]);;

let RH_MOMENTUM_ZERO_COORD = prove
 (`!u:real^2. rh_momentum_coord rh_momentum_zero u = lib_ereal(&0)`,
  REWRITE_TAC[rh_momentum_zero; RH_MOMENTUM_OF_COORD; DOT_RZERO]);;

let RH_MOMENTUM_ZERO_S = prove
 (`rh_momentum_s rh_momentum_zero = lib_ereal(&0)`,
  REWRITE_TAC[rh_momentum_s; RH_MOMENTUM_ZERO_COORD]);;

let RH_MOMENTUM_EXT = prove
 (`!P Q:momentum.
        (!u. rh_momentum_coord P u = rh_momentum_coord Q u) ==> P = Q`,
  ASM_SMT_TAC[RH_MOMENTUM_COORD_INJ; FUN_EQ_THM]);;

(* ------------------------------------------------------------------------- *)
(* Continuity and density.                                                   *)
(* ------------------------------------------------------------------------- *)

let RH_MOMENTUM_CONTINUOUS_COORD = prove
 (`!u:real^2.
        continuous_map (rh_momentum_topology,lib_ereal_topology)
                       (\P. rh_momentum_coord P u)`,
  ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; o_DEF;
    RH_MOMENTUM_CONTINUOUS_COORD_AMBIENT; RH_MOMENTUM_PI_PROJECTION]);;

let RH_MOMENTUM_CONTINUOUS_S = prove
 (`continuous_map (rh_momentum_topology,lib_ereal_topology) rh_momentum_s`,
  ASM_SMT_TAC[FUN_EQ_THM; rh_momentum_s; RH_MOMENTUM_CONTINUOUS_COORD]);;

let RH_MOMENTUM_CONTINUOUS_OF = prove
 (`continuous_map (euclidean,rh_momentum_topology) rh_momentum_of`,
  MP_TAC RH_MOMENTUM_COORD_HOMEOMORPHIC_MAP THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(real^2->lib_ereal)->momentum`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `rh_momentum_of = g o rh_eval_momentum` SUBST1_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_THM; o_THM; RH_MOMENTUM_COORD_OF;
     RH_MOMENTUM_TOPOLOGY_TOPSPACE];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `subtopology rh_momentum_pi_topology rh_momentum` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; rh_momentum_pi_topology;
      CONTINUOUS_MAP_COMPONENTWISE; SUBSET; IN_EXTENSIONAL; IN_UNIV;
      rh_eval_momentum; RH_MOMENTUM_CONTINUOUS_EVAL; FORALL_IN_IMAGE;
      RH_MOMENTUM_COORD_OF]]);;

let RH_MOMENTUM_DENSE_RANGE_OF = prove
 (`rh_momentum_topology closure_of (IMAGE rh_momentum_of (:real^2)) =
   (:momentum)`,
  REWRITE_TAC[EXTENSION; IN_UNIV; IN_CLOSURE_OF;
              RH_MOMENTUM_TOPOLOGY_TOPSPACE; RH_MOMENTUM_TOPOLOGY_OPEN_IN] THEN
  X_GEN_TAC `P:momentum` THEN X_GEN_TAC `t:momentum->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (X_CHOOSE_THEN `u:(real^2->lib_ereal)->bool` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_MOMENTUM_COORD_IN) THEN
  ASM_SIMP_TAC[rh_momentum; IN_CLOSURE_OF; EXISTS_IN_IMAGE;
    RH_MOMENTUM_COORD_OF]);;

(* ------------------------------------------------------------------------- *)
(* Linear coordinates: negation, positive and negative scaling.              *)
(* ------------------------------------------------------------------------- *)

let RH_MOMENTUM_COORD_NEG = prove
 (`!(P:momentum) u.
        rh_momentum_coord P (--u) = lib_ereal_neg(rh_momentum_coord P u)`,
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN X_GEN_TAC `u:real^2` THEN
  MATCH_MP_TAC RH_MOMENTUM_COORD_EQ_CLOSURE THEN
  ASM_SMT_TAC[RH_MOMENTUM_PI_PROJECTION; RH_MOMENTUM_PI_PROJECTION_COMPOSE;
    RH_MOMENTUM_CONTINUOUS_LIB_EREAL_NEG; rh_eval_momentum; DOT_LNEG;
    lib_ereal_neg]);;

let RH_MOMENTUM_COORD_SMUL = prove
 (`!(P:momentum) (a:real) u.
        rh_momentum_coord P (a % u) =
        lib_ereal_cmul a (rh_momentum_coord P u)`,
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN X_GEN_TAC `a:real` THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN X_GEN_TAC `u:real^2` THEN
  MATCH_MP_TAC RH_MOMENTUM_COORD_EQ_CLOSURE THEN
  ASM_SMT_TAC[RH_MOMENTUM_PI_PROJECTION; RH_MOMENTUM_PI_PROJECTION_COMPOSE;
    RH_MOMENTUM_CONTINUOUS_LIB_EREAL_CMUL; rh_eval_momentum; DOT_LMUL;
    lib_ereal_cmul]);;

(* ------------------------------------------------------------------------- *)
(* Separation by a coordinate threshold (nonnegative after swapping).        *)
(* ------------------------------------------------------------------------- *)

let RH_MOMENTUM_EXISTS_SEPARATING_CUT = prove
 (`!P Q:momentum.
        ~(P = Q)
        ==> ?u (b:real).
              &0 <= b /\
              ((lib_ereal_lt (rh_momentum_coord P u) (lib_ereal b) /\
                lib_ereal_lt (lib_ereal b) (rh_momentum_coord Q u)) \/
               (lib_ereal_lt (rh_momentum_coord Q u) (lib_ereal b) /\
                lib_ereal_lt (lib_ereal b) (rh_momentum_coord P u)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?u. lib_ereal_lt (rh_momentum_coord P u) (rh_momentum_coord Q u)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LIB_EREAL_NOT_LE; RH_MOMENTUM_EXT;
     LIB_EREAL_LE_ANTISYM; RH_MOMENTUM_COORD_NEG; LIB_EREAL_LE_NEG];
    ALL_TAC] THEN
  ASM_SMT_TAC[LIB_EREAL_DENSE; RH_MOMENTUM_COORD_NEG; lib_ereal_neg;
    RH_MOMENTUM_LIB_EREAL_LT_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The closed addition relation.                                             *)
(* ------------------------------------------------------------------------- *)

let RH_MOMENTUM_CUBE_TOPSPACE = prove
 (`topspace (prod_topology rh_momentum_topology
               (prod_topology rh_momentum_topology rh_momentum_topology)) =
   (:momentum#momentum#momentum)`,
  REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; RH_MOMENTUM_TOPOLOGY_TOPSPACE;
              CROSS_UNIV]);;

let RH_MOMENTUM_CUBE_CONTINUOUS = prove
 (`!top (a:A->momentum) b c.
        continuous_map (top,rh_momentum_topology) a /\
        continuous_map (top,rh_momentum_topology) b /\
        continuous_map (top,rh_momentum_topology) c
        ==> continuous_map
              (top,prod_topology rh_momentum_topology
                     (prod_topology rh_momentum_topology rh_momentum_topology))
              (\x. a x,b x,c x)`,
  ASM_SIMP_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; ETA_AX]);;

let RH_MOMENTUM_CUBE_PROJ = prove
 (`continuous_map
     (prod_topology rh_momentum_topology
        (prod_topology rh_momentum_topology rh_momentum_topology),
      rh_momentum_topology) FST /\
   continuous_map
     (prod_topology rh_momentum_topology
        (prod_topology rh_momentum_topology rh_momentum_topology),
      rh_momentum_topology) (\v:momentum#momentum#momentum. FST(SND v)) /\
   continuous_map
     (prod_topology rh_momentum_topology
        (prod_topology rh_momentum_topology rh_momentum_topology),
      rh_momentum_topology) (\v:momentum#momentum#momentum. SND(SND v))`,
  ASM_SMT_TAC[CONTINUOUS_MAP_FST; o_DEF; CONTINUOUS_MAP_COMPOSE;
    CONTINUOUS_MAP_SND]);;

let RH_MOMENTUM_IS_CLOSED_SUMS_TO = prove
 (`closed_in
     (prod_topology rh_momentum_topology
        (prod_topology rh_momentum_topology rh_momentum_topology))
     {q:momentum#momentum#momentum |
        rh_momentum_sums_to (FST q) (FST(SND q)) (SND(SND q))}`,
  REWRITE_TAC[rh_momentum_sums_to; SET_RULE `{x:A | x IN s} = s`;
    CLOSED_IN_CLOSURE_OF]);;

let RH_MOMENTUM_SUMS_TO_OF = prove
 (`!x y:real^2.
        rh_momentum_sums_to (rh_momentum_of x) (rh_momentum_of y)
                            (rh_momentum_of (x + y))`,
  ASM_SMT_TAC[rh_momentum_sums_to; CLOSURE_OF_SUBSET;
    RH_MOMENTUM_CUBE_TOPSPACE]);;

let RH_MOMENTUM_SUMS_TO_INDUCTION = prove
 (`!(p:momentum->momentum->momentum->bool) X Y Z.
        rh_momentum_sums_to X Y Z /\
        closed_in
          (prod_topology rh_momentum_topology
             (prod_topology rh_momentum_topology rh_momentum_topology))
          {v | p (FST v) (FST(SND v)) (SND(SND v))} /\
        (!x y. p (rh_momentum_of x) (rh_momentum_of y)
                 (rh_momentum_of (x + y)))
        ==> p X Y Z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(X,Y,Z) IN {v:momentum#momentum#momentum |
                 p (FST v) (FST(SND v)) (SND(SND v))}`
  MP_TAC THENL [ALL_TAC; REWRITE_TAC[IN_ELIM_THM]] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_momentum_sums_to]) THEN
  MATCH_MP_TAC(SET_RULE
   `(s:momentum#momentum#momentum->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
  ASM_SMT_TAC[CLOSURE_OF_MINIMAL]);;

let RH_MOMENTUM_OPEN_COORD_HALFLINES = prove
 (`!(u:real^2) t.
        open_in rh_momentum_topology
          {P | lib_ereal_lt t (rh_momentum_coord P u)} /\
        open_in rh_momentum_topology
          {P | lib_ereal_lt (rh_momentum_coord P u) t}`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN
  MP_TAC(ISPECL [`\P:momentum. rh_momentum_coord P u`; `rh_momentum_topology`;
                 `lib_ereal_topology`] OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  REWRITE_TAC[RH_MOMENTUM_CONTINUOUS_COORD; RH_MOMENTUM_TOPOLOGY_TOPSPACE;
              IN_UNIV] THEN
  ASM_SMT_TAC[LIB_EREAL_OPEN_HALFLINES]);;

let RH_MOMENTUM_SUMS_TO_OPEN = prove
 (`!X Y Z U V W.
        rh_momentum_sums_to X Y Z /\
        open_in rh_momentum_topology U /\ open_in rh_momentum_topology V /\
        open_in rh_momentum_topology W /\ X IN U /\ Y IN V /\ Z IN W
        ==> ?x y:real^2. rh_momentum_of x IN U /\ rh_momentum_of y IN V /\
                         rh_momentum_of (x + y) IN W`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_momentum_sums_to; IN_CLOSURE_OF] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `(U:momentum->bool) CROSS ((V:momentum->bool) CROSS (W:momentum->bool))`) THEN
  ASM_SMT_TAC[OPEN_IN_CROSS; IN_CROSS]);;

let RH_MOMENTUM_SUMS_TO_COORD_ADD = prove
 (`!(X:momentum) Y Z u.
        rh_momentum_sums_to X Y Z /\
        (~(rh_momentum_coord X u = lib_ereal_top) \/
         ~(rh_momentum_coord Y u = lib_ereal_bot)) /\
        (~(rh_momentum_coord X u = lib_ereal_bot) \/
         ~(rh_momentum_coord Y u = lib_ereal_top))
        ==> rh_momentum_coord Z u =
            lib_ereal_add (rh_momentum_coord X u) (rh_momentum_coord Y u)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[TAUT `~a \/ ~b <=> ~(a /\ b)`] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM LIB_EREAL_LE_ANTISYM; GSYM LIB_EREAL_NOT_LT] THEN
  CONJ_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
    MATCH_MP LIB_EREAL_DENSE) THENL
   (map (fun th -> MP_TAC(ISPECL
      [`rh_momentum_coord X u`; `rh_momentum_coord Y u`; `r:real`] th))
    [RH_MOMENTUM_EREAL_ADD_LT; RH_MOMENTUM_EREAL_ADD_GT]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:real` (X_CHOOSE_THEN `r2:real`
    STRIP_ASSUME_TAC)) THENL
   (map (fun l -> MP_TAC(ISPECL
      ([`X:momentum`; `Y:momentum`; `Z:momentum`] @ l) RH_MOMENTUM_SUMS_TO_OPEN))
    [[`{P | lib_ereal_lt (rh_momentum_coord P u) (lib_ereal r1)}`;
      `{P | lib_ereal_lt (rh_momentum_coord P u) (lib_ereal r2)}`;
      `{P | lib_ereal_lt (lib_ereal r) (rh_momentum_coord P u)}`];
     [`{P | lib_ereal_lt (lib_ereal r1) (rh_momentum_coord P u)}`;
      `{P | lib_ereal_lt (lib_ereal r2) (rh_momentum_coord P u)}`;
      `{P | lib_ereal_lt (rh_momentum_coord P u) (lib_ereal r)}`]]) THEN
  ASM_REWRITE_TAC[RH_MOMENTUM_OPEN_COORD_HALFLINES; IN_ELIM_THM;
                  RH_MOMENTUM_OF_COORD; LIB_EREAL_LT; DOT_RADD] THEN
  ASM_REAL_ARITH_TAC);;

let RH_MOMENTUM_SUMS_TO_ZERO_RIGHT = prove
 (`!X Z:momentum. rh_momentum_sums_to X rh_momentum_zero Z <=> Z = X`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[RH_MOMENTUM_EXT; RH_MOMENTUM_SUMS_TO_COORD_ADD;
                RH_MOMENTUM_ZERO_COORD; LIB_EREAL_ADD_LID];
    DISCH_THEN SUBST1_TAC THEN SPEC_TAC(`X:momentum`,`P:momentum`) THEN
    SUBGOAL_THEN
     `closed_in rh_momentum_topology
        {P:momentum | rh_momentum_sums_to P rh_momentum_zero P}`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`\P:momentum. P,rh_momentum_zero,P`; `rh_momentum_topology`;
        `prod_topology rh_momentum_topology
           (prod_topology rh_momentum_topology rh_momentum_topology)`;
        `{q:momentum#momentum#momentum |
            rh_momentum_sums_to (FST q) (FST(SND q)) (SND(SND q))}`]
       CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ASM_SIMP_TAC[RH_MOMENTUM_IS_CLOSED_SUMS_TO; RH_MOMENTUM_TOPOLOGY_TOPSPACE;
        IN_UNIV; IN_ELIM_THM; RH_MOMENTUM_CUBE_CONTINUOUS; CONTINUOUS_MAP_ID;
        CONTINUOUS_MAP_CONST];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      CLOSURE_OF_MINIMAL)) THEN
    DISCH_THEN(MP_TAC o SPEC `IMAGE rh_momentum_of (:real^2)`) THEN
    REWRITE_TAC[RH_MOMENTUM_DENSE_RANGE_OF] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RH_MOMENTUM_SUMS_TO_OF; VECTOR_ADD_RID; RH_MOMENTUM_OF_ZERO];
      REWRITE_TAC[SUBSET; IN_UNIV; IN_ELIM_THM]]]);;
