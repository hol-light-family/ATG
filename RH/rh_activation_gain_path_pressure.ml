(* ========================================================================= *)
(* The pressure cost of paths. Path steps (auxiliary masks), even with       *)
(* parallel masks, raise the pressure by at least their dummy and at most    *)
(* their dummy plus their fee, the dummy being shared across pricings; so a  *)
(* mask family can be costed or two pricings and mask families compared in   *)
(* the extended system instead of the original, up to the path cost.         *)
(*                                                                           *)
(*   RH_BOSE_PATH_NORM_PRESS_LE     the cost of a mask family                *)
(*   RH_BOSE_PATH_COMPARE           the comparison of two pricings and mask  *)
(*                                  families                                 *)
(*                                                                           *)
(* Encoding (RH/rh_activation_gain_path.ml, RH/rh_pressure_mask_law.ml,      *)
(* RH/rh_pressure_mask_reindex.ml, RH/rh_pressure_mask_defs.ml).             *)
(*  - Bose systems TT, UU over r:A ring with rows sets of idx; the typing    *)
(*    is explicit: rh_bose r TT, FINITE (rh_bose_l TT) for the labels,       *)
(*    FINITE (rh_bose_x TT) and FINITE (rh_bose_x UU) for the rows. The mask *)
(*    law is not a hypothesis: its lower and upper bound for one mask are    *)
(*    conjuncts of the theorem RH_MASK_LAW (RH/rh_pressure_mask_proof.ml),   *)
(*    cited at the coefficient type A and the field type B of the pricings   *)
(*    pr, pq (rh_pricing r k pr).                                            *)
(*  - The index set of the masks is a FINITE set As of idx; the masks        *)
(*    M, N:idx->rh_mask are valid on As and the signals                      *)
(*    x:idx->idx->(idx->num)->A are in the signal ring of TT on As. The      *)
(*    normalized pressure and the pressure, with the weight 1, are           *)
(*    rh_bose_norm_press r k TT pr t As M x (ring_1 (rh_bose_weights k TT))  *)
(*    and rh_bose_press k TT pr t (ring_1 (rh_bose_weights k TT)); the       *)
(*    renaming of a signal along e is rh_signal_rename r (rh_bose_l TT) e.   *)
(*    The bound C is an extended real, C:lib_ereal; the addition of          *)
(*    extended reals is lib_ereal_add (conventions of Tensor/lib_ereal.ml),  *)
(*    the order lib_ereal_le, the coercion lib_ereal.                        *)
(*  - Internal lemmas: the gap arithmetic                                    *)
(*    (RH_ACTIVATION_GAIN_PATH_PRESSURE_GAP_...), the step bound             *)
(*    (RH_ACTIVATION_GAIN_PATH_PRESSURE_MASK_BOUND) and the uniform cost of  *)
(*    a path (RH_ACTIVATION_GAIN_PATH_PRESSURE_UNIFORM).                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_gain_path.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_pressure_mask_reindex.ml";;
needs "RH/rh_pressure_mask_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lemmas: gap arithmetic in the extended reals, unit weights of masked      *)
(* systems, the step bound and the uniform cost of a path.                   *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_GAIN_PATH_PRESSURE_GAP_REFL = prove
 (`!a e. &0 <= e
         ==> lib_ereal_le (lib_ereal_add a (lib_ereal (&0))) a /\
             lib_ereal_le a
               (lib_ereal_add (lib_ereal_add a (lib_ereal (&0))) (lib_ereal e))`,
  REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_add; LIB_EREAL_LE] THEN
  REAL_ARITH_TAC);;

let RH_ACTIVATION_GAIN_PATH_PRESSURE_GAP_TRANS = prove
 (`!d e d' e' a b c.
        (lib_ereal_le (lib_ereal_add a (lib_ereal d)) b /\
         lib_ereal_le b
           (lib_ereal_add (lib_ereal_add a (lib_ereal d)) (lib_ereal e))) /\
        (lib_ereal_le (lib_ereal_add b (lib_ereal d')) c /\
         lib_ereal_le c
           (lib_ereal_add (lib_ereal_add b (lib_ereal d')) (lib_ereal e')))
        ==> lib_ereal_le (lib_ereal_add a (lib_ereal (d + d'))) c /\
            lib_ereal_le c
              (lib_ereal_add (lib_ereal_add a (lib_ereal (d + d')))
                             (lib_ereal (e + e')))`,
  REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_add; LIB_EREAL_LE;
    LIB_EREAL_DISTINCT_ALL] THEN
  REAL_ARITH_TAC);;

let RH_ACTIVATION_GAIN_PATH_PRESSURE_GAP_SUB = prove
 (`!d e a b c.
        lib_ereal_le (lib_ereal_add a (lib_ereal d)) b /\
        lib_ereal_le b
          (lib_ereal_add (lib_ereal_add a (lib_ereal d)) (lib_ereal e))
        ==> lib_ereal_le
              (lib_ereal_add (lib_ereal_sub a (lib_ereal c)) (lib_ereal d))
              (lib_ereal_sub b (lib_ereal c)) /\
            lib_ereal_le (lib_ereal_sub b (lib_ereal c))
              (lib_ereal_add
                 (lib_ereal_add (lib_ereal_sub a (lib_ereal c)) (lib_ereal d))
                 (lib_ereal e))`,
  REWRITE_TAC[lib_ereal_sub; lib_ereal_neg; LIB_EREAL_FORALL_THM; lib_ereal_add;
    LIB_EREAL_LE; LIB_EREAL_DISTINCT_ALL] THEN
  REAL_ARITH_TAC);;

let RH_ACTIVATION_GAIN_PATH_PRESSURE_GAP_COMPARE = prove
 (`!d e a b a' b' C.
        (lib_ereal_le (lib_ereal_add a (lib_ereal d)) b /\
         lib_ereal_le b
           (lib_ereal_add (lib_ereal_add a (lib_ereal d)) (lib_ereal e))) /\
        (lib_ereal_le (lib_ereal_add a' (lib_ereal d)) b' /\
         lib_ereal_le b'
           (lib_ereal_add (lib_ereal_add a' (lib_ereal d)) (lib_ereal e))) /\
        lib_ereal_le b (lib_ereal_add b' C)
        ==> lib_ereal_le a (lib_ereal_add a' (lib_ereal_add (lib_ereal e) C))`,
  REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_add; LIB_EREAL_LE;
    LIB_EREAL_DISTINCT_ALL] THEN
  REAL_ARITH_TAC);;

let RH_ACTIVATION_GAIN_PATH_PRESSURE_MASKS_CONGR = prove
 (`!(r:A ring) (TT:(A)rh_bose) As M z z'.
        (!i. i IN As ==> z i = z' i)
        ==> rh_bose_masks r TT As M z = rh_bose_masks r TT As M z'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_masks; rh_bose_add_taps] THEN
  AP_TERM_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION; ixsum; IN_UNION; IN_IMAGE;
    ixsigma; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_BASIC_IXCASE; TR_BASIC_IXPAIR]);;

let RH_ACTIVATION_GAIN_PATH_PRESSURE_ONE_MASK = prove
 (`!(r:A ring) (k:B ring) (TT:(A)rh_bose) M z.
        FINITE (rh_bose_x TT)
        ==> rh_bose_weight_rename k (rh_bose_l TT) ixinl
              (ring_1 (rh_bose_weights k TT)) =
            ring_1 (rh_bose_weights k (rh_bose_mask r TT M z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_bose_weights (k:B ring) (rh_bose_mask (r:A ring) TT M z) =
    rh_bose_weight_ring k (rh_bose_l TT) (ixsum (rh_bose_x TT) (rh_mask_y M))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[rh_bose_weights; rh_bose_mask; rh_bose_add_taps; rh_bose_add_rows;
                rh_bose_x; rh_bose_l; rh_bose_label];
    ALL_TAC] THEN
  REWRITE_TAC[rh_bose_weights] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN MATCH_MP_TAC RH_BOSE_WEIGHT_RENAME THEN
  ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM]);;

let RH_ACTIVATION_GAIN_PATH_PRESSURE_MASK_BOUND = prove
 (`!(r:A ring) (k:B ring) pr t (TT:(A)rh_bose) M z g eps.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        rh_mask_valid M /\ z IN ring_carrier (rh_bose_signals r TT) /\
        rh_bose_read r TT z g /\
        rh_pl_fun (rh_mask_profile M) (vec 0) < rh_pl_fun g (vec 0) /\
        rh_bose_integral t
          (\x. max (rh_pl_fun (rh_mask_profile M) x - rh_pl_fun g x) (&0))
        <= eps
        ==> lib_ereal_le
              (lib_ereal_add (rh_bose_press k TT pr t (ring_1 (rh_bose_weights k TT)))
                             (lib_ereal (rh_mask_dummy M t)))
              (rh_bose_press k (rh_bose_mask r TT M z) pr t
                 (ring_1 (rh_bose_weights k (rh_bose_mask r TT M z)))) /\
            lib_ereal_le
              (rh_bose_press k (rh_bose_mask r TT M z) pr t
                 (ring_1 (rh_bose_weights k (rh_bose_mask r TT M z))))
              (lib_ereal_add
                 (lib_ereal_add
                    (rh_bose_press k TT pr t (ring_1 (rh_bose_weights k TT)))
                    (lib_ereal (rh_mask_dummy M t)))
                 (lib_ereal eps))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
    RH_ACTIVATION_GAIN_PATH_PRESSURE_ONE_MASK th)]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1 RH_MASK_LAW) THEN ASM_REWRITE_TAC[RING_1];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (MESON
     [LIB_EREAL_LE_TRANS; LIB_EREAL_LE_ADD2; LIB_EREAL_LE_REFL; LIB_EREAL_LE]
     `i <= e ==> !x a. lib_ereal_le x (lib_ereal_add a (lib_ereal i))
                       ==> lib_ereal_le x (lib_ereal_add a (lib_ereal e))`)) THEN
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 RH_MASK_LAW)) THEN ASM_REWRITE_TAC[RING_1]]);;

let RH_ACTIVATION_GAIN_PATH_PRESSURE_NP_CONGR = prove
 (`!(r:A ring) (k:B ring) TT pr t As M z z' w.
        (!i. i IN As ==> z i = z' i)
        ==> rh_bose_norm_press r k TT pr t As M z w =
            rh_bose_norm_press r k TT pr t As M z' w`,
  ASM_SMT_TAC[rh_bose_norm_press; RH_ACTIVATION_GAIN_PATH_PRESSURE_MASKS_CONGR]);;

let RH_ACTIVATION_GAIN_PATH_PRESSURE_MASKS_FINITE = prove
 (`!(r:A ring) (TT:(A)rh_bose) As M z.
        FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\ FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i))
        ==> FINITE (rh_bose_l (rh_bose_masks r TT As M z)) /\
            FINITE (rh_bose_x (rh_bose_masks r TT As M z))`,
  ASM_SMT_TAC[rh_bose_masks; rh_bose_add_taps; rh_bose_add_rows; rh_bose_x; rh_bose_l;
    rh_bose_label; TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXSIGMA; rh_mask_valid]);;

let RH_ACTIVATION_GAIN_PATH_PRESSURE_ONE_NF = prove
 (`!(k:B ring) (TT:(A)rh_bose).
        ring_1 (rh_bose_weights k TT) =
        RESTRICTION (rh_bose_l TT) (\l. poly_1 k)`,
  REWRITE_TAC[rh_bose_weights; RH_BOSE_WEIGHT_RING]);;

let RH_ACTIVATION_GAIN_PATH_PRESSURE_WR_ONE = prove
 (`!(k:B ring) (Ls:idx->bool) (f:idx->idx).
        rh_bose_weight_rename k Ls f (RESTRICTION Ls (\l. poly_1 k)) =
        RESTRICTION Ls (\l. poly_1 k)`,
  SIMP_TAC[rh_bose_weight_rename; RESTRICTION_EXTENSION; RESTRICTION; poly_1;
    RH_MV_RENAME_CONST; RING_1]);;

let RH_ACTIVATION_GAIN_PATH_PRESSURE_L_MASK = prove
 (`!(r:A ring) (TT:(A)rh_bose) M z.
        rh_bose_l (rh_bose_mask r TT M z) = rh_bose_l TT`,
  REWRITE_TAC[rh_bose_mask; rh_bose_add_taps; rh_bose_add_rows; rh_bose_l;
              rh_bose_label]);;

let RH_ACTIVATION_GAIN_PATH_PRESSURE_L_MASKS = prove
 (`!(r:A ring) (TT:(A)rh_bose) As M z.
        rh_bose_l (rh_bose_masks r TT As M z) = rh_bose_l TT`,
  REWRITE_TAC[rh_bose_masks; rh_bose_add_taps; rh_bose_add_rows; rh_bose_l;
              rh_bose_label]);;

let RH_ACTIVATION_GAIN_PATH_PRESSURE_RENAME_IN = prove
 (`!(r:A ring) (TT:(A)rh_bose) UU e x.
        rh_bose_embeds r TT UU e /\ x IN ring_carrier (rh_bose_signals r TT)
        ==> rh_signal_rename r (rh_bose_l TT) e x IN
            ring_carrier (rh_bose_signals r UU)`,
  REWRITE_TAC[rh_bose_embeds; rh_bose_signals] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`;
                 `rh_bose_x (UU:(A)rh_bose)`; `e:idx->idx`] RH_SIGNAL_RENAME) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let RH_ACTIVATION_GAIN_PATH_PRESSURE_UNIFORM = prove
 (`!(r:A ring) (TT:(A)rh_bose) UU e eps.
        rh_bose_path r TT UU e eps
        ==> rh_bose r TT /\
            FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT)
            ==> !t. &0 < t
                    ==> ?d. !(k:B ring) pr.
                          rh_pricing r k pr
                          ==> (lib_ereal_le
                                 (lib_ereal_add
                                    (rh_bose_press k TT pr t
                                       (ring_1 (rh_bose_weights k TT)))
                                    (lib_ereal d))
                                 (rh_bose_press k UU pr t
                                    (ring_1 (rh_bose_weights k UU))) /\
                               lib_ereal_le
                                 (rh_bose_press k UU pr t
                                    (ring_1 (rh_bose_weights k UU)))
                                 (lib_ereal_add
                                    (lib_ereal_add
                                       (rh_bose_press k TT pr t
                                          (ring_1 (rh_bose_weights k TT)))
                                       (lib_ereal d))
                                    (lib_ereal eps))) /\
                              !As M x.
                                FINITE As /\
                                (!i. i IN As ==> rh_mask_valid (M i)) /\
                                (!i. i IN As
                                     ==> x i IN ring_carrier
                                                  (rh_bose_signals r TT))
                                ==> lib_ereal_le
                                      (lib_ereal_add
                                         (rh_bose_norm_press r k TT pr t As M x
                                            (ring_1 (rh_bose_weights k TT)))
                                         (lib_ereal d))
                                      (rh_bose_norm_press r k UU pr t As M
                                         (\i. rh_signal_rename r
                                                (rh_bose_l TT) e (x i))
                                         (ring_1 (rh_bose_weights k UU))) /\
                                    lib_ereal_le
                                      (rh_bose_norm_press r k UU pr t As M
                                         (\i. rh_signal_rename r
                                                (rh_bose_l TT) e (x i))
                                         (ring_1 (rh_bose_weights k UU)))
                                      (lib_ereal_add
                                         (lib_ereal_add
                                            (rh_bose_norm_press r k TT pr t
                                               As M x
                                               (ring_1 (rh_bose_weights k TT)))
                                            (lib_ereal d))
                                         (lib_ereal eps))`,
  GEN_TAC THEN
  MATCH_MP_TAC(derive_strong_induction(RH_BOSE_PATH_RULES,RH_BOSE_PATH_INDUCT)) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `&0` THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RH_ACTIVATION_GAIN_PATH_PRESSURE_GAP_REFL] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. i IN As
          ==> rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) I
                ((x:idx->idx->(idx->num)->A) i) = x i`
     (fun th -> REWRITE_TAC[MATCH_MP RH_ACTIVATION_GAIN_PATH_PRESSURE_NP_CONGR th])
    THENL
     [ASM_SMT_TAC[RH_SIGNAL_RENAME_ID; rh_bose_signals]; ALL_TAC] THEN
    ASM_SIMP_TAC[RH_ACTIVATION_GAIN_PATH_PRESSURE_GAP_REFL];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN STRIP_TAC THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    EXISTS_TAC `rh_mask_dummy M t` THEN
    REPEAT GEN_TAC THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RH_ACTIVATION_GAIN_PATH_PRESSURE_MASK_BOUND];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`As:idx->bool`; `N:idx->rh_mask`;
                         `x:idx->idx->(idx->num)->A`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
      `rh_bose_masks (r:A ring) TT As N x`; `M:rh_mask`;
      `rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl z`;
      `g:pl`; `eps:real`] RH_ACTIVATION_GAIN_PATH_PRESSURE_MASK_BOUND) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RH_ACTIVATION_GAIN_PATH_PRESSURE_RENAME_IN; RH_BOSE_EMBEDS_READ;
                  RH_BOSE_MASKS; RH_ACTIVATION_GAIN_PATH_PRESSURE_MASKS_FINITE;
                  RH_BOSE_EMBEDS_MASKS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
      `TT:(A)rh_bose`; `ring_1 (rh_bose_weights (k:B ring) (TT:(A)rh_bose))`;
      `As:idx->bool`; `N:idx->rh_mask`; `x:idx->idx->(idx->num)->A`;
      `M:rh_mask`; `z:idx->(idx->num)->A`] RH_BOSE_PRESS_MASKS_MASK_COMM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
    REWRITE_TAC[rh_bose_norm_press; RH_ACTIVATION_GAIN_PATH_PRESSURE_ONE_NF;
                RH_ACTIVATION_GAIN_PATH_PRESSURE_L_MASK;
                RH_ACTIVATION_GAIN_PATH_PRESSURE_L_MASKS;
                RH_ACTIVATION_GAIN_PATH_PRESSURE_WR_ONE] THEN
    ASM_SMT_TAC[RH_ACTIVATION_GAIN_PATH_PRESSURE_GAP_SUB];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`TT:(A)rh_bose`; `UU:(A)rh_bose`; `VV:(A)rh_bose`;
                       `e:idx->idx`; `f:idx->idx`; `eps:real`; `dl:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih1"))
                             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih2"))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_bose (r:A ring) UU /\ FINITE (rh_bose_l UU) /\ FINITE (rh_bose_x UU) /\
    rh_bose_l UU = rh_bose_l TT /\ rh_bose_embeds r TT UU e`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_PATH_BOSE; RH_BOSE_PATH_L; RH_BOSE_PATH_FINITE;
                  RH_BOSE_PATH_EMBEDS];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MAP_EVERY (fun (l,d) ->
    REMOVE_THEN l MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC d)) ["ih2",`d2:real`; "ih1",`d1:real`] THEN
  EXISTS_TAC `d1 + d2:real` THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `rh_pricing (r:A ring) (k:B ring) pr`))) THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[RH_ACTIVATION_GAIN_PATH_PRESSURE_GAP_TRANS]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN As
        ==> rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (f:idx->idx)
              (rh_signal_rename r (rh_bose_l TT) (e:idx->idx)
                 ((x:idx->idx->(idx->num)->A) i)) =
            rh_signal_rename r (rh_bose_l TT) (f o e) (x i)`
   (fun th -> REWRITE_TAC[GSYM(MATCH_MP
      RH_ACTIVATION_GAIN_PATH_PRESSURE_NP_CONGR th)]) THENL
   [REPEAT STRIP_TAC THEN ASM_SMT_TAC[RH_SIGNAL_RENAME_RENAME; rh_bose_signals];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_ACTIVATION_GAIN_PATH_PRESSURE_GAP_TRANS;
    RH_ACTIVATION_GAIN_PATH_PRESSURE_RENAME_IN]);;

let RH_BOSE_PATH_NORM_PRESS_LE = prove
 (`!(r:A ring) (k:B ring) (TT:(A)rh_bose) (UU:(A)rh_bose) (e:idx->idx)
    (eps:real) (t:real)
    (pr:pricing)
    (As:idx->bool) (M:idx->rh_mask) (x:idx->idx->(idx->num)->A)
    (C:lib_ereal).
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        FINITE (rh_bose_x UU) /\
        rh_bose_path r TT UU e eps /\ &0 < t /\ rh_pricing r k pr /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i. i IN As ==> x i IN ring_carrier (rh_bose_signals r TT)) /\
        lib_ereal_le
          (rh_bose_norm_press r k UU pr t As M
             (\i. rh_signal_rename r (rh_bose_l TT) e (x i))
             (ring_1 (rh_bose_weights k UU)))
          (lib_ereal_add
             (rh_bose_press k UU pr t (ring_1 (rh_bose_weights k UU))) C)
        ==> lib_ereal_le
              (rh_bose_norm_press r k TT pr t As M x
                 (ring_1 (rh_bose_weights k TT)))
              (lib_ereal_add
                 (rh_bose_press k TT pr t (ring_1 (rh_bose_weights k TT)))
                 (lib_ereal_add (lib_ereal eps) C))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_GAIN_PATH_PRESSURE_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `t:real`) THEN
  ASM_SMT_TAC[RH_ACTIVATION_GAIN_PATH_PRESSURE_GAP_COMPARE]);;

let RH_BOSE_PATH_COMPARE = prove
 (`!(r:A ring) (k:B ring) (TT:(A)rh_bose) (UU:(A)rh_bose) (e:idx->idx)
    (eps:real) (t:real)
    (pr:pricing)
    (pq:pricing)
    (As:idx->bool) (M:idx->rh_mask) (N:idx->rh_mask)
    (x:idx->idx->(idx->num)->A) (C:lib_ereal).
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        FINITE (rh_bose_x UU) /\
        rh_bose_path r TT UU e eps /\ &0 < t /\
        rh_pricing r k pr /\ rh_pricing r k pq /\
        FINITE As /\
        (!i. i IN As ==> rh_mask_valid (M i) /\ rh_mask_valid (N i)) /\
        (!i. i IN As ==> x i IN ring_carrier (rh_bose_signals r TT)) /\
        lib_ereal_le
          (rh_bose_norm_press r k UU pr t As M
             (\i. rh_signal_rename r (rh_bose_l TT) e (x i))
             (ring_1 (rh_bose_weights k UU)))
          (lib_ereal_add
             (rh_bose_norm_press r k UU pq t As N
                (\i. rh_signal_rename r (rh_bose_l TT) e (x i))
                (ring_1 (rh_bose_weights k UU))) C)
        ==> lib_ereal_le
              (rh_bose_norm_press r k TT pr t As M x
                 (ring_1 (rh_bose_weights k TT)))
              (lib_ereal_add
                 (rh_bose_norm_press r k TT pq t As N x
                    (ring_1 (rh_bose_weights k TT)))
                 (lib_ereal_add (lib_ereal eps) C))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_GAIN_PATH_PRESSURE_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `t:real`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:real` (fun th ->
    MP_TAC(SPECL [`As:idx->bool`; `M:idx->rh_mask`; `x:idx->idx->(idx->num)->A`]
      (CONJUNCT2(MATCH_MP th (ASSUME `rh_pricing (r:A ring) (k:B ring) pr`)))) THEN
    MP_TAC(SPECL [`As:idx->bool`; `N:idx->rh_mask`; `x:idx->idx->(idx->num)->A`]
      (CONJUNCT2(MATCH_MP th (ASSUME `rh_pricing (r:A ring) (k:B ring) pq`)))))) THEN
  ASM_SMT_TAC[RH_ACTIVATION_GAIN_PATH_PRESSURE_GAP_COMPARE]);;
