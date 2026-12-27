(* ========================================================================= *)
(* The depth transfer of the ERH paper (RH_RESONANCE_DEPTH_TRANSFER). Unpack *)
(* the input bounds in units of c (cell depths from                          *)
(* rh_probes_depth_supports, the seed depths from                            *)
(* rh_resonance_setup_seeded) into a context                                 *)
(* (rh_resonance_tangent_context: RH_RESONANCE_TANGENT_TRANSFER_CONTEXT)     *)
(* and apply the boost (RH_RESONANCE_TANGENT_CONTEXT_BOOST of                *)
(* RH/rh_resonance_tangent_boost.ml).                                        *)
(*                                                                           *)
(* Encoding: as in RH/rh_resonance_tangent_api.ml. The theorem is stated     *)
(* under the binder (aty:A->bool), which its body does not name: the type A  *)
(* of the depth algebras is a type variable of the statement, and the        *)
(* theorem holds for every A. The lemmas RH_RESONANCE_TANGENT_TRANSFER_...   *)
(* are internal.                                                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_tangent_api.ml";;
needs "RH/rh_resonance_tangent_boost.ml";;
needs "RH/rh_resonance_derived.ml";;
needs "RH/rh_resonance_geometry_support.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_RESONANCE_TANGENT_TRANSFER_LIFT_LANE = prove
 (`!(Es:E->bool) (iota:(E->int)->A) n (x:num->E->int) j.
        j < n
        ==> rh_resonance_tangent_lift iota n (rh_resonance_tangent_restrict Es n x) j =
            iota (RESTRICTION Es (x j))`,
  SIMP_TAC[rh_resonance_tangent_lift; rh_resonance_tangent_restrict;
           RESTRICTION; IN_ELIM_THM]);;

let RH_RESONANCE_TANGENT_TRANSFER_IOTA_IN = prove
 (`!q (Es:E->bool) (r:A ring) iota has (x:E->int).
        rh_probes_depth q Es r iota has /\
        (!e. e IN Es ==> x e IN ring_carrier (integer_mod_ring q))
        ==> RESTRICTION Es x IN ring_carrier (rh_probes_signal_ring q Es) /\
            iota (RESTRICTION Es x) IN ring_carrier r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `RESTRICTION Es (x:E->int) IN ring_carrier (rh_probes_signal_ring q Es)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_probes_signal_ring; PRODUCT_RING; IN_CARTESIAN_PRODUCT; IN;
     RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
                GEN_REWRITE_RULE I [rh_probes_depth]) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let RH_RESONANCE_TANGENT_TRANSFER_CELL_DEPTH = prove
 (`!q p (V:(real^2)view) n (r:A ring) iota has U x.
        rh_resonance_params q p /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_probes_depth_supports q iota has V /\
        rh_cell U /\
        (!a e. a < n /\ e IN rh_view_carrier V
               ==> x a e IN ring_carrier (integer_mod_ring q)) /\
        rh_resonance_held V U n x
        ==> rh_resonance_tangent_deep p has n
              (rh_resonance_tangent_lift iota n
                 (rh_resonance_tangent_restrict (rh_view_carrier V) n x))
              (rh_pl_fun (rh_cell_support U))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_tangent_deep] THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_TRANSFER_LIFT_LANE] THEN
  MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`; `r:A ring`;
                 `iota:(idx->int)->A`; `has:A->(real^2->real)->bool`;
                 `(x:num->idx->int) a`] RH_RESONANCE_TANGENT_TRANSFER_IOTA_IN) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_PROBES_DEPTH_HAS_MONO THEN
  EXISTS_TAC `rh_pl_fun (rh_cell_support U)` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[rh_probes_depth_supports; RH_VIEW_HOLDS_ON_CONGR; RH_VIEW_REL_CENTER;
      RESTRICTION; rh_resonance_held];
    X_GEN_TAC `P:real^2` THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[RH_CELL_SUPPORT_NONNEG_APPLY] THEN
    RH_RESONANCE_PULSE_BOUND_TAC `q:num` `p:num#real` THEN
    ASM_SMT_TAC[REAL_INV_LE_1; REAL_POW_LE_1]]);;

let RH_RESONANCE_TANGENT_TRANSFER_CONTEXT = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has.
        rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_probes_depth_supports q iota has V /\
        rh_resonance_setup_seeded q p V n s iota has
        ==> rh_resonance_tangent_context q p V n s iota has`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_tangent_context] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_TRANSFER_CELL_DEPTH];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_resonance_tangent_lift (iota:(idx->int)->A) n
      (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n x) IN
    ring_carrier (rh_resonance_tangent_vec (r:A ring) n)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_POWER_LIFT_IN; RH_RESONANCE_DERIVED_TYPED];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_resonance_tangent_ready] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_DERIVED_POS];
    ALL_TAC] THEN
  EXISTS_TAC `\P:real^2. max (rh_pl_fun (rh_cell_support (rh_resonance_params_kcom p)) P)
                             (rh_resonance_params_seed_dep q p i P /
                              rh_resonance_params_c p)` THEN
  REPEAT CONJ_TAC THENL
   [RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_SUP THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ETA_AX] THEN
      ASM_SMT_TAC[RH_RESONANCE_TANGENT_TRANSFER_CELL_DEPTH; RH_RESONANCE_PARAMS_CELLS;
        RH_RESONANCE_DERIVED_HELD; RH_RESONANCE_DERIVED_TYPED];
      ASM_SMT_TAC[rh_resonance_tangent_deep; RH_RESONANCE_TANGENT_TRANSFER_LIFT_LANE;
        RH_RESONANCE_TANGENT_TRANSFER_IOTA_IN; RH_PROBES_DEPTH_HAS_MONO;
        rh_resonance_setup_seeded; REAL_DIV_LMUL; RH_RESONANCE_PARAMS_C_POS;
          RH_RESONANCE_DERIVED_TYPED]];
    ASM_SMT_TAC[RH_RESONANCE_PARAMS_KCOM_LOWER; RH_CELL_SUPPORT_NONNEG_APPLY;
                RH_RESONANCE_PARAMS_CELLS; real_max];
    X_GEN_TAC `P:real^2` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `x <= z ==> x <= max y z`) THEN
    ASM_SIMP_TAC[rh_resonance_params_seed_dep; REAL_FIELD `&0 < c ==> (c * x) / c = x`;
      REAL_LE_REFL; RH_RESONANCE_PARAMS_C_POS]]);;

let RH_RESONANCE_DEPTH_TRANSFER = prove
 (`!aty:A->bool.
    !q (p:num#real) (V:(real^2)view) n s (r:A ring) iota has out.
        prime q /\ rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_pulse (integer_mod_ring q) p V n s out /\
        rh_probes_depth_supports q iota has V /\
        rh_resonance_setup_seeded q p V n s iota has
        ==> !j. j < n
                ==> has (iota (RESTRICTION (rh_view_carrier V)
                                 (\e. ring_sub (integer_mod_ring q) (out j e)
                                        (rh_resonance_setup_b s j e))))
                        (rh_resonance_params_boost_dep q p)`,
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_CONTEXT_BOOST;
    RH_RESONANCE_TANGENT_TRANSFER_CONTEXT]);;
