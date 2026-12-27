(* ========================================================================= *)
(* The continuous extension of piecewise linear profiles to the              *)
(* compactified momentum space, with values in the extended reals.           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Momenta: RH/rh_activation_transfer_defs.ml and                         *)
(*    RH/rh_activation_transfer_momentum.ml: the type momentum, the planar   *)
(*    momenta rh_momentum_of x, the zero momentum rh_momentum_zero, the      *)
(*    coordinates rh_momentum_coord P u; the topology rh_momentum_topology.  *)
(*  - The extended reals are the type lib_ereal (Tensor/lib_ereal.ml) with   *)
(*    its order topology lib_ereal_topology; the embedding of the reals is   *)
(*    lib_ereal; max, min, negation, addition and the product of a real      *)
(*    with an extended real are lib_ereal_max, lib_ereal_min,                *)
(*    lib_ereal_neg, lib_ereal_add and lib_ereal_cmul (with the conventions  *)
(*    of that file); the order is lib_ereal_le. Continuity is                *)
(*    continuous_map (rh_momentum_topology,lib_ereal_topology).              *)
(*  - PL functions: RH/rh_pressure_pl_basic.ml. The extension of f is        *)
(*    rh_pl_eval f, defined by the choice operator on the property of        *)
(*    RH_PL_EVAL_EXISTS.                                                     *)
(*  - The lemmas up to RH_PL_EVAL_EXISTS (the existence of the extension)    *)
(*    are internal.                                                          *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 22 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_activation_transfer_momentum.ml";;
needs "RH/rh_pressure_pl_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: continuity of the extended real operations (via the      *)
(* order isomorphism lib_ereal_unit), uniqueness and order on the dense      *)
(* image of the plane, and the existence of the extension.                   *)
(* ------------------------------------------------------------------------- *)

let RH_PL_EVAL_CONTINUOUS_UNIT = prove
 (`!top (f:A->lib_ereal).
        continuous_map (top,lib_ereal_topology) f <=>
        continuous_map (top,euclideanreal) (\x. lib_ereal_unit (f x))`,
  REPEAT GEN_TAC THEN
  MP_TAC LIB_EREAL_UNIT_HOMEOMORPHIC_MAP THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real->lib_ereal` STRIP_ASSUME_TAC) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [ASM_SMT_TAC[o_DEF; CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_IN_SUBTOPOLOGY];
    SUBGOAL_THEN
     `f = (g:real->lib_ereal) o (\x. lib_ereal_unit ((f:A->lib_ereal) x))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FUN_EQ_THM; o_THM; LIB_EREAL_TOPSPACE; IN_UNIV];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `subtopology euclideanreal (real_interval[-- &1,&1])` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE;
      IN_REAL_INTERVAL; LIB_EREAL_UNIT_BOUNDS]]);;

let RH_PL_EVAL_UNIT_MAX_MIN = prove
 (`!s t. lib_ereal_unit (lib_ereal_max s t) =
         max (lib_ereal_unit s) (lib_ereal_unit t) /\
         lib_ereal_unit (lib_ereal_min s t) =
         min (lib_ereal_unit s) (lib_ereal_unit t)`,
  ASM_SMT_TAC[lib_ereal_max; lib_ereal_min; LIB_EREAL_UNIT]);;

let RH_PL_EVAL_CONTINUOUS_MAX_MIN = prove
 (`!top (f:A->lib_ereal) g.
        continuous_map (top,lib_ereal_topology) f /\
        continuous_map (top,lib_ereal_topology) g
        ==> continuous_map (top,lib_ereal_topology)
              (\x. lib_ereal_max (f x) (g x)) /\
            continuous_map (top,lib_ereal_topology)
              (\x. lib_ereal_min (f x) (g x))`,
  SIMP_TAC[RH_PL_EVAL_CONTINUOUS_UNIT; RH_PL_EVAL_UNIT_MAX_MIN;
    CONTINUOUS_MAP_REAL_MAX; CONTINUOUS_MAP_REAL_MIN]);;

let RH_PL_EVAL_CONTINUOUS_ADD_CONST = prove
 (`!top (f:A->lib_ereal) c.
        continuous_map (top,lib_ereal_topology) f
        ==> continuous_map (top,lib_ereal_topology)
              (\x. lib_ereal_add (f x) (lib_ereal c))`,
  ASM_SIMP_TAC[CONTINUOUS_MAP_ATPOINTOF; LIB_EREAL_LIMIT_ADD; LIMIT_CONST;
    LIB_EREAL_TOPSPACE; IN_UNIV; LIB_EREAL_DISTINCT]);;

let RH_PL_EVAL_UNIQUE = prove
 (`!g1 g2:momentum->lib_ereal.
        continuous_map (rh_momentum_topology,lib_ereal_topology) g1 /\
        continuous_map (rh_momentum_topology,lib_ereal_topology) g2 /\
        (!x. g1 (rh_momentum_of x) = g2 (rh_momentum_of x))
        ==> !P. g1 P = g2 P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`IMAGE rh_momentum_of (:real^2)`,`s:momentum->bool`]
   (ISPECL [`rh_momentum_topology`; `lib_ereal_topology`;
            `g1:momentum->lib_ereal`; `g2:momentum->lib_ereal`]
    FORALL_IN_CLOSURE_OF_EQ)) THEN
  ASM_SIMP_TAC[LIB_EREAL_HAUSDORFF_SPACE; RH_MOMENTUM_DENSE_RANGE_OF; IN_UNIV;
    FORALL_IN_IMAGE]);;

let RH_PL_EVAL_ORDER = prove
 (`!g1 g2:momentum->lib_ereal.
        continuous_map (rh_momentum_topology,lib_ereal_topology) g1 /\
        continuous_map (rh_momentum_topology,lib_ereal_topology) g2 /\
        (!x. lib_ereal_le (g1 (rh_momentum_of x)) (g2 (rh_momentum_of x)))
        ==> !P. lib_ereal_le (g1 P) (g2 P)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT1 LIB_EREAL_UNIT;
    RH_PL_EVAL_CONTINUOUS_UNIT] THEN
  MP_TAC(ISPECL [`rh_momentum_topology`;
                 `\P. lib_ereal_unit((g1:momentum->lib_ereal) P) -
                      lib_ereal_unit((g2:momentum->lib_ereal) P) <= &0`;
                 `IMAGE rh_momentum_of (:real^2)`] FORALL_IN_CLOSURE_OF) THEN
  REWRITE_TAC[RH_MOMENTUM_DENSE_RANGE_OF; IN_UNIV; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[CLOSED_IN_CONTINUOUS_MAP_PREIMAGE; CONTINUOUS_MAP_REAL_SUB;
    REAL_CLOSED_IN; REAL_CLOSED_HALFSPACE_LE]);;

let RH_PL_EVAL_EXISTS = prove
 (`!f:pl. ?g:momentum->lib_ereal.
        continuous_map (rh_momentum_topology,lib_ereal_topology) g /\
        !x. g (rh_momentum_of x) = lib_ereal (rh_pl_fun f x)`,
  MATCH_MP_TAC RH_PL_INDUCTION THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:real^(2,1)finite_sum` THEN
    EXISTS_TAC `\P. lib_ereal_add (rh_momentum_coord P (rh_pair_site p))
                                  (lib_ereal (rh_pair_b p))` THEN
    ASM_SMT_TAC[RH_MOMENTUM_OF_COORD; lib_ereal_add; RH_PAIR_PL_APPLY;
      rh_pair_eval; RH_PL_EVAL_CONTINUOUS_ADD_CONST;
      RH_MOMENTUM_CONTINUOUS_COORD];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `F1:momentum->lib_ereal` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `G1:momentum->lib_ereal` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `\P. lib_ereal_max ((F1:momentum->lib_ereal) P) (G1 P)` THEN
    ASM_SIMP_TAC[RH_PL_EVAL_CONTINUOUS_MAX_MIN; RH_PL_SUP_APPLY;
                 LIB_EREAL_MAX_MIN_COE];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `F1:momentum->lib_ereal` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `G1:momentum->lib_ereal` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `\P. lib_ereal_min ((F1:momentum->lib_ereal) P) (G1 P)` THEN
    ASM_SIMP_TAC[RH_PL_EVAL_CONTINUOUS_MAX_MIN; RH_PL_INF_APPLY;
                 LIB_EREAL_MAX_MIN_COE]]);;

let rh_pl_eval = new_definition
 `rh_pl_eval (f:pl) =
    @g:momentum->lib_ereal.
       continuous_map (rh_momentum_topology,lib_ereal_topology) g /\
       !x. g (rh_momentum_of x) = lib_ereal (rh_pl_fun f x)`;;

let RH_PL_EVAL_SPEC = prove
 (`!f:pl. continuous_map (rh_momentum_topology,lib_ereal_topology)
                         (rh_pl_eval f) /\
          !x. rh_pl_eval f (rh_momentum_of x) = lib_ereal (rh_pl_fun f x)`,
  ASM_SMT_TAC[rh_pl_eval; RH_PL_EVAL_EXISTS]);;

let RH_PL_CONTINUOUS_EVAL = prove
 (`!f:pl. continuous_map (rh_momentum_topology,lib_ereal_topology)
                         (rh_pl_eval f)`,
  REWRITE_TAC[RH_PL_EVAL_SPEC]);;

let RH_PL_EVAL_OF = prove
 (`!(f:pl) (x:real^2).
        rh_pl_eval f (rh_momentum_of x) = lib_ereal (rh_pl_fun f x)`,
  REWRITE_TAC[RH_PL_EVAL_SPEC]);;

let RH_PL_EVAL_ORIGIN = prove
 (`!f:pl. rh_pl_eval f rh_momentum_zero = lib_ereal (rh_pl_fun f (vec 0))`,
  REWRITE_TAC[GSYM RH_MOMENTUM_OF_ZERO; RH_PL_EVAL_SPEC]);;

let RH_PL_EVAL_EQ = prove
 (`!(f:pl) (g:momentum->lib_ereal) P.
        continuous_map (rh_momentum_topology,lib_ereal_topology) g /\
        (!x. lib_ereal (rh_pl_fun f x) = g (rh_momentum_of x))
        ==> rh_pl_eval f P = g P`,
  ASM_SMT_TAC[RH_PL_EVAL_UNIQUE; RH_PL_EVAL_SPEC]);;

let RH_PL_EVAL_PAIR = prove
 (`!(a:real^(2,1)finite_sum) (P:momentum).
        rh_pl_eval (rh_pair_pl a) P =
        lib_ereal_add (rh_momentum_coord P (rh_pair_site a))
                      (lib_ereal (rh_pair_b a))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RH_PL_EVAL_EQ THEN
  ASM_SMT_TAC[RH_PL_EVAL_CONTINUOUS_ADD_CONST; RH_MOMENTUM_CONTINUOUS_COORD;
    RH_MOMENTUM_OF_COORD; lib_ereal_add; RH_PAIR_PL_APPLY; rh_pair_eval]);;

let RH_PL_EVAL_CONST = prove
 (`!c (P:momentum). rh_pl_eval (rh_pl_const c) P = lib_ereal c`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RH_PL_EVAL_EQ THEN
  REWRITE_TAC[RH_PL_CONST_APPLY; CONTINUOUS_MAP_CONST; LIB_EREAL_TOPSPACE;
              IN_UNIV]);;

let RH_PL_EVAL_MONO = prove
 (`!(f:pl) g (P:momentum).
        rh_pl_le f g ==> lib_ereal_le (rh_pl_eval f P) (rh_pl_eval g P)`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[rh_pl_le; RH_PL_EVAL_ORDER; RH_PL_EVAL_SPEC;
    lib_ereal_le]);;

let RH_PL_EVAL_INF = prove
 (`!(f:pl) g (P:momentum).
        rh_pl_eval (rh_pl_inf f g) P =
        lib_ereal_min (rh_pl_eval f P) (rh_pl_eval g P)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RH_PL_EVAL_EQ THEN
  REWRITE_TAC[RH_PL_EVAL_SPEC; RH_PL_INF_APPLY; LIB_EREAL_MAX_MIN_COE] THEN
  ASM_SMT_TAC[RH_PL_EVAL_CONTINUOUS_MAX_MIN; RH_PL_EVAL_SPEC]);;

let RH_PL_EVAL_NEG = prove
 (`!(f:pl) (P:momentum).
        rh_pl_eval (rh_pl_neg f) P = lib_ereal_neg (rh_pl_eval f P)`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[RH_PL_EVAL_EQ; RH_PL_EVAL_SPEC;
    RH_PL_NEG_APPLY; lib_ereal_neg; o_DEF; CONTINUOUS_MAP_COMPOSE;
    RH_MOMENTUM_CONTINUOUS_LIB_EREAL_NEG]);;

let RH_PL_EVAL_SMUL = prove
 (`!(f:pl) c (P:momentum).
        rh_pl_eval (rh_pl_smul c f) P = lib_ereal_cmul c (rh_pl_eval f P)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RH_PL_EVAL_EQ THEN
  REWRITE_TAC[RH_PL_EVAL_SPEC; RH_PL_SMUL_APPLY; lib_ereal_cmul] THEN
  SUBGOAL_THEN `(\P. lib_ereal_cmul c (rh_pl_eval f P)) =
                lib_ereal_cmul c o rh_pl_eval f` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `lib_ereal_topology` THEN
  REWRITE_TAC[RH_PL_EVAL_SPEC; RH_MOMENTUM_CONTINUOUS_LIB_EREAL_CMUL]);;

let RH_PL_EVAL_ADD_CONST = prove
 (`!(f:pl) c (P:momentum).
        rh_pl_eval (rh_pl_add f (rh_pl_const c)) P =
        lib_ereal_add (rh_pl_eval f P) (lib_ereal c)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RH_PL_EVAL_EQ THEN
  ASM_SIMP_TAC[RH_PL_EVAL_SPEC; RH_PL_ADD_APPLY; RH_PL_CONST_APPLY;
    lib_ereal_add; RH_PL_EVAL_CONTINUOUS_ADD_CONST; ETA_AX]);;
