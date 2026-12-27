(* ========================================================================= *)
(* Readings on products and on finite tuples of families of environments     *)
(* (beal_pc_read_prod, beal_pc_read_pi), what a world sees of them, their    *)
(* costs, and the identity taps on products, tuples and constant atoms. The  *)
(* file is above the probe calculus and uses its public constants and laws   *)
(* only.                                                                     *)
(*                                                                           *)
(*   beal_pc_read_prod L A B R S   the product of two readings, a reading on *)
(*                                 the product of the environments           *)
(*                                 (BEAL_PC_READ_PROD)                       *)
(*   beal_pc_read_pi L J A R       the tuple of the readings R j, a reading  *)
(*                                 on the tuple environment                  *)
(*                                 (BEAL_PC_READ_PI)                         *)
(*   BEAL_PC_WORLD_SEES_LEFT, _SEES_RIGHT, _SEES_PROD                        *)
(*                                 what a world sees of a left reading, of a *)
(*                                 right reading, of a product               *)
(*   BEAL_PC_READ_PROD_COST        the cost of a product is the sum of the   *)
(*                                 costs                                     *)
(*   BEAL_PC_READ_PROD_TAP_ID      the product of two identity taps is the   *)
(*                                 identity tap on the product               *)
(*   BEAL_PC_WORLD_SEES_PI, BEAL_PC_READ_PI_COST, _PI_TAP_ID                 *)
(*                                 the same for tuples (sums over J)         *)
(*   BEAL_PC_READ_COST_TAP_ID_PI   the cost of the identity tap on a tuple   *)
(*   BEAL_PC_READ_COST_TAP_ID_ATOM_UP                                        *)
(*                                 the cost of the identity tap on a         *)
(*                                 constant atom at a height h               *)
(*   BEAL_PC_READ_PI_LOCAL         the projection of a tuple environment to  *)
(*                                 a component is local, eventually along    *)
(*                                 any net (the hypothesis of                *)
(*                                 BEAL_PC_WORLD_SEES_COMAP at a projection) *)
(*   BEAL_PC_READ_PI_APP           the projection maps the carrier of the    *)
(*                                 tuple environment into the carrier of the *)
(*                                 component (the typing of the same map)    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A series is L:beal_series with beal_pc_series L; A, B are families of   *)
(*   environments A:I->beal_env with beal_pc_envs (finite nonempty           *)
(*   carriers); a reading of L on A is R:beal_probe with beal_pc_read L A R  *)
(*   (it implies beal_pc_envs A). That the world W sees R at x is            *)
(*   beal_pc_world_sees W R x.                                               *)
(* - Products: the product of the families A and B is                        *)
(*   \i. beal_cone_env_prod (A i) (B i), with carrier ixprod of the          *)
(*   carriers; a value in it is z:beal_val typed by                          *)
(*   beal_pc_val (\i. ixprod (carrier (A i)) (carrier (B i))) z (the form of *)
(*   BEAL_PC_WORLD_ASSIGNS_PROD), and its components are                     *)
(*   \i w. ixfst (z i w), \i w. ixsnd (z i w).                               *)
(* - Tuples: the index set is a FINITE SET J of idx (it may be empty); a     *)
(*   family of families of environments is A:idx->I->beal_env, used on J     *)
(*   only; the tuple family is \i. beal_cone_env_pi J (\j. A j i) with       *)
(*   carrier ixpi J of the carriers (for FINITE J); a family of readings is  *)
(*   R:idx->beal_probe with !j. j IN J ==> beal_pc_read L (A j) (R j); the   *)
(*   component j of a value x is \i w. ixapp J (x i w) j; a sum over the     *)
(*   index set is sum J.                                                     *)
(* - beal_pc_read_prod and beal_pc_read_pi are definitions from the public   *)
(*   constants, with the series and the families as explicit arguments:      *)
(*   beal_pc_read_prod L A B R S is the sup of beal_pc_read_left L A B R     *)
(*   and beal_pc_read_right L A B S; beal_pc_read_pi L J A R is the finite   *)
(*   sup over J of the comaps of the R j along the projections               *)
(*   \i x. ixapp J x j (the term of the law BEAL_PC_READ_COST_PI). That      *)
(*   they are readings is BEAL_PC_READ_PROD, BEAL_PC_READ_PI.                *)
(* - Costs are sequences I->real up to beal_asym_eq (FST L): an equation     *)
(*   between costs is beal_asym_eq, the sum of two costs is pointwise, a     *)
(*   constant cost c is \i. c.                                               *)
(* - The identity of an identity tap is \(i:I) (x:idx). x, as in the law     *)
(*   files; the height h is beal_cone_up h; the mass of the sector is        *)
(*   beal_cone_sector_mass si; the logarithm of the cardinal of X is         *)
(*   lib_rlog(&(CARD X)) (the law BEAL_PC_READ_COST_TAP_ATOM has this        *)
(*   form).                                                                  *)
(*                                                                           *)
(* Side hypotheses, law by law.                                              *)
(* - BEAL_PC_WORLD_SEES_LEFT, _SEES_RIGHT, _SEES_PROD: the typing of z is a  *)
(*   hypothesis (the right sides type only the components ixfst (z i w),     *)
(*   ixsnd (z i w), not z in the product); beal_pc_world L W is NOT: both    *)
(*   sides imply it (each contains a normalized reading at W), as in         *)
(*   BEAL_PC_WORLD_SEES_COMAP.                                               *)
(* - BEAL_PC_WORLD_SEES_PI: beal_pc_world L W, FINITE J and the typing of x  *)
(*   in ixpi J are hypotheses: at J = {} the right side is void and the      *)
(*   left side is the least reading on the one-point environment.            *)
(* - BEAL_PC_READ_PROD_TAP_ID, _PI_TAP_ID are equations of predicates: both  *)
(*   sides are readings on the product or tuple family under the hypotheses  *)
(*   (so both are false outside the worlds of the series and the typed       *)
(*   values).                                                                *)
(* - BEAL_PC_READ_COST_TAP_ID_ATOM_UP: FINITE X /\ ~(X = {}) and &0 <= h.    *)
(*                                                                           *)
(* Proofs. The statements are proved from the laws of                        *)
(* Beal/beal_probe_calculus_reading_laws.ml: BEAL_PC_WORLD_SEES_COMAP (at    *)
(* the projections, with BEAL_CONE_ENV_LOCAL_FST, _LOCAL_SND and             *)
(* BEAL_PC_READ_PI_LOCAL), BEAL_PC_WORLD_SEES_SUP, _SEES_FINSET_SUP,         *)
(* _SEES_TAP, _SEES_ASSIGNS, BEAL_PC_READ_EXT, BEAL_PC_WORLD_ASSIGNS_PROD,   *)
(* _ASSIGNS_PI, BEAL_PC_WORLD_AT_PAIR, _AT_MAP, _AT_IXPI (the form for       *)
(* values in ixpi J), BEAL_PC_READ_COST_PROD, _COST_PI, _COST_TAP_ATOM, the  *)
(* typing statements of the operations on readings and                       *)
(* BEAL_PC_READ_NORMAL. In BEAL_PC_READ_PROD_TAP_ID the proof maps the pair  *)
(* of values to its code with BEAL_PC_WORLD_AT_MAP and uses the typing of z  *)
(* in the product.                                                           *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_reading_laws.ml (the loader of the       *)
(* reading laws, Beal/beal_probe_calculus_reading_laws_a.ml, _b.ml, _c.ml;   *)
(* through it Beal/beal_probe_calculus_definitions.ml),                      *)
(* Beal/beal_cone_geometry.ml (BEAL_CONE_SECTOR_WIDTH_CONST for              *)
(* BEAL_PC_READ_COST_TAP_ID_ATOM_UP).                                        *)
(* To compare two tuples of readings, unfold beal_pc_read_pi and             *)
(* beal_pc_read_fsup (both are definitions from public constants) and        *)
(* simplify with the equations on J.                                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 18 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_reading_laws.ml";;
needs "Beal/beal_cone_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Readings on a product of two families of environments.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_WORLD_SEES_LEFT = prove
 (`!(L:beal_series) W A B R z.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_envs B /\
        beal_pc_val (\i. ixprod (beal_cone_env_carrier (A i))
                               (beal_cone_env_carrier (B i))) z
        ==> (beal_pc_world_sees W (beal_pc_read_left L A B R) z <=>
             beal_pc_world_assigns L W
               (\i. beal_cone_env_prod (A i) (B i)) z /\
             beal_pc_world_sees W R (\i w. ixfst (z i w)))`,
  ASM_SIMP_TAC[BEAL_PC_READ_ENVS; beal_pc_read_left; BEAL_PC_WORLD_SEES_COMAP;
    BEAL_PCI_READ_PRODUCT_ENVS_PROD; BEAL_CONE_ENV_LOCAL_FST; EVENTUALLY_TRUE;
    BEAL_CONE_ENV_PROD; TR_BASIC_IXPROD_FST_SND]);;

let BEAL_PC_WORLD_SEES_RIGHT = prove
 (`!(L:beal_series) W A B S z.
        beal_pc_series L /\ beal_pc_envs A /\ beal_pc_read L B S /\
        beal_pc_val (\i. ixprod (beal_cone_env_carrier (A i))
                               (beal_cone_env_carrier (B i))) z
        ==> (beal_pc_world_sees W (beal_pc_read_right L A B S) z <=>
             beal_pc_world_assigns L W
               (\i. beal_cone_env_prod (A i) (B i)) z /\
             beal_pc_world_sees W S (\i w. ixsnd (z i w)))`,
  ASM_SIMP_TAC[BEAL_PC_READ_ENVS; beal_pc_read_right; BEAL_PC_WORLD_SEES_COMAP;
    BEAL_PCI_READ_PRODUCT_ENVS_PROD; BEAL_CONE_ENV_LOCAL_SND; EVENTUALLY_TRUE;
    BEAL_CONE_ENV_PROD; TR_BASIC_IXPROD_FST_SND]);;

(* The product of two readings, a reading on the product of the              *)
(* environments                                                              *)
let beal_pc_read_prod = new_definition
 `beal_pc_read_prod (L:beal_series) (A:I->beal_env) (B:I->beal_env)
                    (R:beal_probe) (S:beal_probe) =
    beal_pc_read_sup (beal_pc_read_left L A B R)
                     (beal_pc_read_right L A B S)`;;

(* The product of two readings is a reading on the product *)
let BEAL_PC_READ_PROD = prove
 (`!(L:beal_series) A B R S.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L B S
        ==> beal_pc_read L (\i. beal_cone_env_prod (A i) (B i))
                         (beal_pc_read_prod L A B R S)`,
  ASM_SIMP_TAC[beal_pc_read_prod; BEAL_PC_READ_SUP; BEAL_PC_READ_LEFT;
    BEAL_PC_READ_RIGHT; BEAL_PC_READ_ENVS]);;

let BEAL_PC_WORLD_SEES_PROD = prove
 (`!(L:beal_series) W A B R S z.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L B S /\
        beal_pc_val (\i. ixprod (beal_cone_env_carrier (A i))
                               (beal_cone_env_carrier (B i))) z
        ==> (beal_pc_world_sees W (beal_pc_read_prod L A B R S) z <=>
             beal_pc_world_sees W R (\i w. ixfst (z i w)) /\
             beal_pc_world_sees W S (\i w. ixsnd (z i w)))`,
  ASM_SMT_TAC[BEAL_PC_READ_ENVS; beal_pc_read_prod; BEAL_PC_WORLD_SEES_SUP;
    BEAL_PC_WORLD_SEES_LEFT; BEAL_PC_WORLD_SEES_RIGHT; BEAL_PC_READ_NORMAL;
    beal_pc_world_sees; BEAL_PC_WORLD_ASSIGNS_PROD]);;

let BEAL_PC_READ_PROD_COST = prove
 (`!(L:beal_series) A B R S.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L B S
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L (\i. beal_cone_env_prod (A i) (B i))
                 (beal_pc_read_prod L A B R S))
              (\i. beal_pc_read_cost L A R i +
                   beal_pc_read_cost L B S i)`,
  REWRITE_TAC[beal_pc_read_prod; BEAL_PC_READ_COST_PROD]);;

let BEAL_PC_READ_PROD_TAP_ID = prove
 (`!(L:beal_series) A B a.
        beal_pc_series L /\ beal_pc_envs A /\ beal_pc_envs B
        ==> beal_pc_read_prod L A B
              (beal_pc_read_tap L A a (\(i:I) (x:idx). x))
              (beal_pc_read_tap L B a (\(i:I) (x:idx). x)) =
            beal_pc_read_tap L (\i. beal_cone_env_prod (A i) (B i)) a
                             (\(i:I) (x:idx). x)`,
  REPEAT STRIP_TAC THEN
  BEAL_PC_APPLY_TAC[BEAL_PC_READ_PROD; BEAL_PCI_READ_PRODUCT_ENVS_PROD]
    BEAL_PC_READ_EXT THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `z:beal_val`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_val (\i:I. beal_cone_env_carrier (A i))
                (\i (w:beal_pc_samples). ixfst ((z:beal_val) i w)) /\
    beal_pc_val (\i:I. beal_cone_env_carrier (B i))
                (\i (w:beal_pc_samples). ixsnd ((z:beal_val) i w)) /\
    (\i (w:beal_pc_samples).
        ixpair (ixfst ((z:beal_val) i w)) (ixsnd (z i w))) = z`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_val; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PC_WORLD_ASSIGNS_PROD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_PROD; BEAL_PC_READ_TAP;
    BEAL_PC_WORLD_SEES_TAP; BEAL_PCI_READ_PRODUCT_ENVS_PROD; BEAL_CONE_ENV_PROD;
    ETA_AX] THEN EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`; `a:real^2`;
      `\(i:I) (w:beal_pc_samples). ixfst ((z:beal_val) i w),ixsnd (z i w)`;
      `\(i:I) (p:idx#idx). ixpair (FST p) (SND p)`] BEAL_PC_WORLD_AT_MAP) THEN
    ASM_SIMP_TAC[BEAL_PC_WORLD_AT_PAIR];
    DISCH_TAC THEN CONJ_TAC THEN BEAL_PC_MAP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Readings on a finite tuple of families of environments. The index set is  *)
(* a finite set J of idx.                                                    *)
(* ------------------------------------------------------------------------- *)

(* The tuple of the readings R j, a reading on the tuple environment *)
let beal_pc_read_pi = new_definition
 `beal_pc_read_pi (L:beal_series) (J:idx->bool) (A:idx->I->beal_env)
                  (R:idx->beal_probe) =
    beal_pc_read_fsup L (\i. beal_cone_env_pi J (\j. A j i)) J
      (\j. beal_pc_read_comap L (A j) (\i. beal_cone_env_pi J (\j. A j i))
                              (R j) (\i x. ixapp J x j))`;;

(* The projection of a tuple environment to a component is local *)
let BEAL_PC_READ_PI_LOCAL = prove
 (`!(u:(I)net) J (A:idx->I->beal_env) j.
        FINITE J /\ j IN J
        ==> eventually
              (\i. beal_cone_env_local (beal_cone_env_pi J (\j. A j i))
                                       (A j i) (\x. ixapp J x j)) u`,
  ASM_SIMP_TAC[ALWAYS_EVENTUALLY; beal_cone_env_local; BEAL_CONE_ENV_PI]);;

(* The typing of the projection                                              *)
let BEAL_PC_READ_PI_APP = prove
 (`!J (A:idx->I->beal_env) j i x.
        FINITE J /\ j IN J /\
        x IN beal_cone_env_carrier (beal_cone_env_pi J (\j. A j i))
        ==> ixapp J x j IN beal_cone_env_carrier (A j i)`,
  ASM_SMT_TAC[BEAL_CONE_ENV_PI; TR_BASIC_IXAPP_IN_IXPI]);;

(* The tuple of readings is a reading on the tuple environment *)
let BEAL_PC_READ_PI = prove
 (`!(L:beal_series) J (A:idx->I->beal_env) R.
        beal_pc_series L /\ FINITE J /\
        (!j. j IN J ==> beal_pc_read L (A j) (R j))
        ==> beal_pc_read L (\i. beal_cone_env_pi J (\j. A j i))
                         (beal_pc_read_pi L J A R)`,
  ASM_SMT_TAC[beal_pc_read_pi; BEAL_PCI_READ_PRODUCT_ENVS_PI; BEAL_PC_READ_ENVS;
    BEAL_PC_READ_FSUP; BEAL_PC_READ_COMAP; BEAL_PC_READ_PI_APP]);;

(* For J = {} the right side is void and the left side is the least          *)
(* reading: the world is a hypothesis                                        *)
let BEAL_PC_WORLD_SEES_PI = prove
 (`!(L:beal_series) W J (A:idx->I->beal_env) R x.
        beal_pc_series L /\ beal_pc_world L W /\ FINITE J /\
        (!j. j IN J ==> beal_pc_read L (A j) (R j)) /\
        beal_pc_val (\i. ixpi J (\j. beal_cone_env_carrier (A j i))) x
        ==> (beal_pc_world_sees W (beal_pc_read_pi L J A R) x <=>
             !j. j IN J
                 ==> beal_pc_world_sees W (R j) (\i w. ixapp J (x i w) j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:I. beal_cone_env_pi J (\j. (A:idx->I->beal_env) j i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_READ_PRODUCT_ENVS_PI; BEAL_PC_READ_ENVS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_pc_read_pi; BEAL_PC_WORLD_SEES_FINSET_SUP;
    BEAL_PC_WORLD_SEES_COMAP; BEAL_PC_READ_PI_LOCAL; BEAL_PC_READ_PI_APP;
      BEAL_CONE_ENV_PI] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_ASSIGNS_PI; BEAL_PC_WORLD_SEES_ASSIGNS]);;

let BEAL_PC_READ_PI_COST = prove
 (`!(L:beal_series) J (A:idx->I->beal_env) R.
        beal_pc_series L /\ FINITE J /\
        (!j. j IN J ==> beal_pc_read L (A j) (R j))
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L (\i. beal_cone_env_pi J (\j. A j i))
                 (beal_pc_read_pi L J A R))
              (\i. sum J (\j. beal_pc_read_cost L (A j) (R j) i))`,
  REWRITE_TAC[beal_pc_read_pi; BEAL_PC_READ_COST_PI]);;

let BEAL_PC_READ_PI_TAP_ID = prove
 (`!(L:beal_series) J (A:idx->I->beal_env) a.
        beal_pc_series L /\ FINITE J /\ (!j. j IN J ==> beal_pc_envs (A j))
        ==> beal_pc_read_pi L J A
              (\j. beal_pc_read_tap L (A j) a (\(i:I) (x:idx). x)) =
            beal_pc_read_tap L (\i. beal_cone_env_pi J (\j. A j i)) a
                             (\(i:I) (x:idx). x)`,
  REPEAT STRIP_TAC THEN
  BEAL_PC_APPLY_TAC[BEAL_PC_READ_PI] BEAL_PC_READ_EXT THEN
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[BEAL_CONE_ENV_PI] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_PI; BEAL_PC_READ_TAP;
    BEAL_PCI_READ_PRODUCT_ENVS_PI; BEAL_PC_WORLD_SEES_TAP; BEAL_CONE_ENV_PI;
    ETA_AX] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `a:real^2`; `J:idx->bool`;
    `\(j:idx) (i:I). beal_cone_env_carrier ((A:idx->I->beal_env) j i)`;
    `x:beal_val`] BEAL_PC_WORLD_AT_IXPI) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PC_WORLD_ASSIGNS_PI) THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_SEES_TAP; beal_pc_val; TR_BASIC_IXAPP_IN_IXPI]);;

let BEAL_PC_READ_COST_TAP_ID_PI = prove
 (`!(L:beal_series) J (A:idx->I->beal_env) a.
        beal_pc_series L /\ FINITE J /\ (!j. j IN J ==> beal_pc_envs (A j))
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L (\i. beal_cone_env_pi J (\j. A j i))
                 (beal_pc_read_tap L (\i. beal_cone_env_pi J (\j. A j i)) a
                                   (\(i:I) (x:idx). x)))
              (\i. sum J
                     (\j. beal_pc_read_cost L (A j)
                            (beal_pc_read_tap L (A j) a
                                              (\(i:I) (x:idx). x)) i))`,
  ASM_SMT_TAC[BEAL_PC_READ_PI_TAP_ID; BEAL_PC_READ_PI_COST; BEAL_PC_READ_TAP]);;

(* ------------------------------------------------------------------------- *)
(* The cost of the identity tap on a constant atom at a height.              *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_READ_COST_TAP_ID_ATOM_UP = prove
 (`!(L:beal_series) si (X:idx->bool) h.
        beal_pc_series L /\ FINITE X /\ ~(X = {}) /\ &0 <= h
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L (\i. beal_cone_env_atom si X)
                 (beal_pc_read_tap L (\i. beal_cone_env_atom si X)
                                   (beal_cone_up h) (\(i:I) (x:idx). x)))
              (\i. (beal_cone_sector_mass si * h) * lib_rlog(&(CARD X)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `\i:I. (X:idx->bool)`;
    `beal_cone_up h`] BEAL_PC_READ_COST_TAP_ATOM) THEN
  ASM_SIMP_TAC[BEAL_CONE_TEMP_UP; REAL_ARITH `&0 <= h ==> max h (&0) = h`;
    BEAL_CONE_SECTOR_WIDTH_CONST]);;

type_invention_error := false;;
