(* ========================================================================= *)
(* Momentum dilation (the normalization used in applying the transfer        *)
(* theorem).                                                                 *)
(*                                                                           *)
(* Dilation by a positive scalar c is a homeomorphism of momentum space      *)
(* preserving the addition relation and scaling every coordinate; the        *)
(* spectrum of a spectral algebra pulls back along it.                       *)
(*                                                                           *)
(* Encoding (RH/rh_activation_transfer_defs.ml for momenta and spectral      *)
(* algebras).                                                                *)
(*  - The scaling of the extended reals by c is                              *)
(*    rh_momentum_scale_e c = lib_ereal_cmul c (defined for every c). That   *)
(*    it is an order isomorphism for 0 < c is stated by                      *)
(*    RH_MOMENTUM_SCALE_E_LE, _LT, _INJ and _INV (explicit inverse           *)
(*    rh_momentum_scale_e (inv c)).                                          *)
(*  - The dilation is rh_momentum_dilation c, meaningful for 0 < c;          *)
(*    RH_MOMENTUM_DILATION_CONTINUOUS and RH_MOMENTUM_DILATION_INV           *)
(*    (inverse rh_momentum_dilation (inv c)) state that it is a              *)
(*    homeomorphism, RH_MOMENTUM_DILATION_INJ its injectivity.               *)
(*  - The spectrum pulled back is rh_spectral_algebra_normalize c spec, the  *)
(*    preimage of spec i x under the dilation; that it is again the spectrum *)
(*    of a spectral algebra on the same carrier is                           *)
(*    RH_SPECTRAL_ALGEBRA_NORMALIZE.                                         *)
(*  - The lemmas RH_MOMENTUM_DILATION_AMBIENT_CONTINUOUS (the scaling is     *)
(*    continuous on the ambient product space) and RH_MOMENTUM_DILATION_IN   *)
(*    (for 0 < c it maps rh_momentum into itself) are internal. The proofs   *)
(*    use the theorems on momenta of RH/rh_activation_transfer_momentum.ml.  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 25 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_activation_transfer_defs.ml";;
needs "RH/rh_activation_transfer_momentum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Positive dilation of the extended reals.                                  *)
(* ------------------------------------------------------------------------- *)

let rh_momentum_scale_e = new_definition
 `rh_momentum_scale_e (c:real) (t:lib_ereal) = lib_ereal_cmul c t`;;

let RH_MOMENTUM_SCALE_E_COE = prove
 (`!c x. rh_momentum_scale_e c (lib_ereal x) = lib_ereal(c * x)`,
  REWRITE_TAC[rh_momentum_scale_e; lib_ereal_cmul]);;

let RH_MOMENTUM_SCALE_E_LE = prove
 (`!c s t. &0 < c
           ==> (lib_ereal_le (rh_momentum_scale_e c s) (rh_momentum_scale_e c t)
                <=> lib_ereal_le s t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `s:lib_ereal` LIB_EREAL_CASES) THEN
  MP_TAC(SPEC_ALL LIB_EREAL_CASES) THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_momentum_scale_e; lib_ereal_cmul; LIB_EREAL_LE;
               REAL_LE_LMUL_EQ]);;

let RH_MOMENTUM_SCALE_E_INJ = prove
 (`!c s t. &0 < c
           ==> (rh_momentum_scale_e c s = rh_momentum_scale_e c t <=> s = t)`,
  ASM_SMT_TAC[LIB_EREAL_CASES; rh_momentum_scale_e; lib_ereal_cmul;
    REAL_EQ_MUL_LCANCEL]);;

let RH_MOMENTUM_SCALE_E_LT = prove
 (`!c s t. &0 < c
           ==> (lib_ereal_lt (rh_momentum_scale_e c s) (rh_momentum_scale_e c t)
                <=> lib_ereal_lt s t)`,
  SIMP_TAC[lib_ereal_lt; RH_MOMENTUM_SCALE_E_LE; RH_MOMENTUM_SCALE_E_INJ]);;

let RH_MOMENTUM_SCALE_E_INV = prove
 (`!c t. &0 < c
         ==> rh_momentum_scale_e (inv c) (rh_momentum_scale_e c t) = t /\
             rh_momentum_scale_e c (rh_momentum_scale_e (inv c) t) = t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LIB_EREAL_CASES) THEN ASM_SMT_TAC[rh_momentum_scale_e;
    lib_ereal_cmul; REAL_LT_INV_EQ; REAL_MUL_ASSOC;
    REAL_MUL_RINV; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Dilation of momentum space.                                               *)
(* ------------------------------------------------------------------------- *)

let RH_MOMENTUM_CONTINUOUS_MAP_INTO_PI = prove
 (`!(top:A topology) g.
        continuous_map (top,rh_momentum_pi_topology) g <=>
        !u. continuous_map (top,lib_ereal_topology) (\x. g x u)`,
  REWRITE_TAC[rh_momentum_pi_topology; CONTINUOUS_MAP_COMPONENTWISE;
              SUBSET; IN_EXTENSIONAL; IN_UNIV]);;

let RH_MOMENTUM_DILATION_AMBIENT_CONTINUOUS = prove
 (`!c. continuous_map (rh_momentum_pi_topology,rh_momentum_pi_topology)
                      (\f u. rh_momentum_scale_e c (f u))`,
  ASM_SIMP_TAC[RH_MOMENTUM_CONTINUOUS_MAP_INTO_PI; rh_momentum_scale_e;
    RH_MOMENTUM_PI_PROJECTION_COMPOSE; RH_MOMENTUM_CONTINUOUS_LIB_EREAL_CMUL]);;

let RH_MOMENTUM_DILATION_IN = prove
 (`!c f. &0 < c /\ f IN rh_momentum
         ==> (\u. rh_momentum_scale_e c (f u)) IN rh_momentum`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_momentum_pi_topology`; `rh_momentum_pi_topology`;
                 `\f u:real^2. rh_momentum_scale_e c (f u)`;
                 `IMAGE rh_eval_momentum (:real^2)`]
    CONTINUOUS_MAP_IMAGE_CLOSURE_SUBSET) THEN
  REWRITE_TAC[RH_MOMENTUM_DILATION_AMBIENT_CONTINUOUS; SUBSET;
    FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `f:real^2->lib_ereal`) THEN
  ASM_REWRITE_TAC[GSYM rh_momentum] THEN
  MATCH_MP_TAC(SET_RULE
   `(s:(real^2->lib_ereal)->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
  REWRITE_TAC[rh_momentum] THEN MATCH_MP_TAC CLOSURE_OF_MONO THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
  X_GEN_TAC `x:real^2` THEN REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
  EXISTS_TAC `c % x:real^2` THEN
  REWRITE_TAC[rh_eval_momentum; RH_MOMENTUM_SCALE_E_COE;
              DOT_RMUL]);;

let RH_MOMENTUM_CONTINUOUS_MAP_INTO = prove
 (`!(top:A topology) f.
        continuous_map (top,rh_momentum_topology) f <=>
        continuous_map (top,rh_momentum_pi_topology)
                       (\x. rh_momentum_coord (f x))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [ASM_SIMP_TAC[GSYM o_DEF; CONTINUOUS_MAP_COMPOSE;
      RH_MOMENTUM_CONTINUOUS_COORD_AMBIENT];
    DISCH_TAC THEN
    MP_TAC RH_MOMENTUM_COORD_HOMEOMORPHIC_MAP THEN
    REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:(real^2->lib_ereal)->momentum`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(f:A->momentum) = g o (\x. rh_momentum_coord (f x))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FUN_EQ_THM; o_THM; RH_MOMENTUM_TOPOLOGY_TOPSPACE; IN_UNIV];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `subtopology rh_momentum_pi_topology rh_momentum` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE;
        RH_MOMENTUM_COORD_IN]]]);;

let rh_momentum_dilation = new_definition
 `rh_momentum_dilation (c:real) (P:momentum) =
    rh_momentum_abs (\u. rh_momentum_scale_e c (rh_momentum_coord P u))`;;

let RH_MOMENTUM_COORD_DILATION = prove
 (`!c (P:momentum) u.
        &0 < c
        ==> rh_momentum_coord (rh_momentum_dilation c P) u =
            rh_momentum_scale_e c (rh_momentum_coord P u)`,
  ASM_SMT_TAC[rh_momentum_dilation; RH_MOMENTUM_DILATION_IN;
    RH_MOMENTUM_COORD_IN; RH_MOMENTUM_COORD_ABS]);;

let RH_MOMENTUM_DILATION_OF = prove
 (`!c (x:real^2).
        &0 < c
        ==> rh_momentum_dilation c (rh_momentum_of x) = rh_momentum_of (c % x)`,
  ASM_SMT_TAC[RH_MOMENTUM_EXT; RH_MOMENTUM_COORD_DILATION; RH_MOMENTUM_OF_COORD;
    RH_MOMENTUM_SCALE_E_COE; DOT_RMUL]);;

let RH_MOMENTUM_DILATION_ZERO = prove
 (`!c. &0 < c ==> rh_momentum_dilation c rh_momentum_zero = rh_momentum_zero`,
  SIMP_TAC[GSYM RH_MOMENTUM_OF_ZERO; RH_MOMENTUM_DILATION_OF;
    VECTOR_MUL_RZERO]);;

let RH_MOMENTUM_DILATION_INV = prove
 (`!c (P:momentum).
        &0 < c
        ==> rh_momentum_dilation (inv c) (rh_momentum_dilation c P) = P /\
            rh_momentum_dilation c (rh_momentum_dilation (inv c) P) = P`,
  ASM_SMT_TAC[RH_MOMENTUM_EXT; RH_MOMENTUM_COORD_DILATION; REAL_LT_INV_EQ;
    RH_MOMENTUM_SCALE_E_INV]);;

let RH_MOMENTUM_DILATION_INJ = prove
 (`!c (P:momentum) Q.
        &0 < c
        ==> (rh_momentum_dilation c P = rh_momentum_dilation c Q <=> P = Q)`,
  ASM_SMT_TAC[RH_MOMENTUM_DILATION_INV]);;

let RH_MOMENTUM_DILATION_CONTINUOUS = prove
 (`!c. &0 < c
       ==> continuous_map (rh_momentum_topology,rh_momentum_topology)
                          (rh_momentum_dilation c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RH_MOMENTUM_CONTINUOUS_MAP_INTO] THEN
  SUBGOAL_THEN
   `(\x. rh_momentum_coord (rh_momentum_dilation c x)) =
    (\f u:real^2. rh_momentum_scale_e c (f u)) o rh_momentum_coord`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; o_THM; RH_MOMENTUM_COORD_DILATION];
    ALL_TAC] THEN
  ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; RH_MOMENTUM_CONTINUOUS_COORD_AMBIENT;
    RH_MOMENTUM_DILATION_AMBIENT_CONTINUOUS]);;

let RH_MOMENTUM_CUBE_CONTINUOUS_COMPOSE = prove
 (`!h. continuous_map (rh_momentum_topology,rh_momentum_topology) h
       ==> continuous_map
             (prod_topology rh_momentum_topology
                (prod_topology rh_momentum_topology rh_momentum_topology),
              prod_topology rh_momentum_topology
                (prod_topology rh_momentum_topology rh_momentum_topology))
             (\v. h (FST v),h (FST(SND v)),h (SND(SND v)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_MOMENTUM_CUBE_CONTINUOUS THEN
  ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; o_DEF; RH_MOMENTUM_CUBE_PROJ]);;

let RH_MOMENTUM_DILATION_SUMS_TO_IMP = prove
 (`!c (X:momentum) Y Z.
        &0 < c /\ rh_momentum_sums_to X Y Z
        ==> rh_momentum_sums_to (rh_momentum_dilation c X)
              (rh_momentum_dilation c Y) (rh_momentum_dilation c Z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\X Y Z:momentum.
       rh_momentum_sums_to (rh_momentum_dilation c X)
         (rh_momentum_dilation c Y) (rh_momentum_dilation c Z)`;
    `X:momentum`; `Y:momentum`; `Z:momentum`]
    RH_MOMENTUM_SUMS_TO_INDUCTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\v:momentum#momentum#momentum.
         rh_momentum_dilation c (FST v),rh_momentum_dilation c (FST(SND v)),
         rh_momentum_dilation c (SND(SND v))`;
      `prod_topology rh_momentum_topology
         (prod_topology rh_momentum_topology rh_momentum_topology)`;
      `prod_topology rh_momentum_topology
         (prod_topology rh_momentum_topology rh_momentum_topology)`;
      `{q:momentum#momentum#momentum |
          rh_momentum_sums_to (FST q) (FST(SND q)) (SND(SND q))}`]
     CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    REWRITE_TAC[RH_MOMENTUM_IS_CLOSED_SUMS_TO; RH_MOMENTUM_CUBE_TOPSPACE;
                IN_UNIV; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RH_MOMENTUM_CUBE_CONTINUOUS_COMPOSE THEN
    ASM_SIMP_TAC[RH_MOMENTUM_DILATION_CONTINUOUS; ETA_AX];
    ASM_SIMP_TAC[RH_MOMENTUM_DILATION_OF; VECTOR_ADD_LDISTRIB;
                 RH_MOMENTUM_SUMS_TO_OF]]);;

let RH_MOMENTUM_DILATION_SUMS_TO = prove
 (`!c (X:momentum) Y Z.
        &0 < c
        ==> (rh_momentum_sums_to (rh_momentum_dilation c X)
               (rh_momentum_dilation c Y) (rh_momentum_dilation c Z) <=>
             rh_momentum_sums_to X Y Z)`,
  ASM_SMT_TAC[RH_MOMENTUM_DILATION_SUMS_TO_IMP; REAL_LT_INV_EQ;
    RH_MOMENTUM_DILATION_INV]);;

(* ------------------------------------------------------------------------- *)
(* Pulling a spectral algebra back along the dilation.                       *)
(* ------------------------------------------------------------------------- *)

let rh_spectral_algebra_normalize = new_definition
 `rh_spectral_algebra_normalize (c:real) (spec:num->B->momentum->bool) =
    \i x. {P | rh_momentum_dilation c P IN spec i x}`;;

let RH_SPECTRAL_ALGEBRA_NORMALIZE = prove
 (`!(k:K ring) m (A:B ring) (alg:K->B) spec c.
        rh_spectral_algebra k m A alg spec /\ &0 < c
        ==> rh_spectral_algebra k m A alg
              (rh_spectral_algebra_normalize c spec)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_spectral_algebra; rh_spectral_algebra_normalize] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!Q. rh_momentum_dilation (inv c) Q = rh_momentum_zero <=>
                    Q = rh_momentum_zero` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_MOMENTUM_DILATION_ZERO; RH_MOMENTUM_DILATION_INJ;
     REAL_LT_INV_EQ];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rh_momentum_dilation c`; `rh_momentum_topology`;
                   `rh_momentum_topology`; `(spec:num->B->momentum->bool) i x`]
      CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_SIMP_TAC[RH_MOMENTUM_DILATION_CONTINUOUS;
                 RH_MOMENTUM_TOPOLOGY_TOPSPACE; IN_UNIV];
    ASM_SIMP_TAC[NOT_IN_EMPTY; EMPTY_GSPEC];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[SUBSET];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[SUBSET];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `(spec:num->B->momentum->bool) m x = {}` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `Q:momentum` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `rh_momentum_dilation (inv c) Q`) THEN
      ASM_SIMP_TAC[RH_MOMENTUM_DILATION_INV];
      ASM_REWRITE_TAC[]];
    ASM_SMT_TAC[RH_MOMENTUM_DILATION_ZERO; RH_MOMENTUM_DILATION_INJ];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN
    ASM_MESON_TAC[SUBSET; IN_UNION];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[SUBSET];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`i:num`; `x:B`; `y:B`; `rh_momentum_dilation c P`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `X':momentum` (X_CHOOSE_THEN `Y':momentum`
     (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC
     [`rh_momentum_dilation (inv c) X'`; `rh_momentum_dilation (inv c) Y'`;
      `a:num`; `b:num`] THEN
    ASM_SMT_TAC[RH_MOMENTUM_DILATION_INV; RH_MOMENTUM_DILATION_SUMS_TO];
    REPEAT GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`u:real^2`; `c * t:real`]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `L:B->B` THEN
    MATCH_MP_TAC MONO_EXISTS THEN
    STRIP_TAC THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RH_MOMENTUM_COORD_DILATION; RH_MOMENTUM_SCALE_E_COE;
      RH_MOMENTUM_SCALE_E_LE]]);;

let RH_SPECTRAL_ALGEBRA_NORMALIZE_PASS = prove
 (`!c (spec:num->B->momentum->bool) i x P.
        (rh_spectral_algebra_pass (rh_spectral_algebra_normalize c spec)
           i x P <=>
         rh_spectral_algebra_pass spec i x (rh_momentum_dilation c P))`,
  REWRITE_TAC[rh_spectral_algebra_pass; rh_spectral_algebra_normalize;
              IN_ELIM_THM]);;
