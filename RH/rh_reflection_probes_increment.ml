(* ========================================================================= *)
(* The cost increment for one probe. For an implementation of the batch      *)
(* with a new probe (x,f), in a world realizing the old probes to            *)
(* sufficient precision we can pass to a future reaching a forced bound g    *)
(* of the signal x; adding the masks there costs at most the radial          *)
(* integral of the deficit (f - g)^+, the margin of the implementation       *)
(* absorbing all precision errors. So upper bounds of the rates propagate    *)
(* upon inserting a probe (RH_PROBES_INSERT_BOUND).                          *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_probes_implementation.ml,                      *)
(* RH/rh_reflection_probes_forced.ml, RH/rh_reflection_probes_tariff.ml).    *)
(* - The modulus is prime (prime q), the labels are the carrier of the view  *)
(*   Tv, FINITE and nonempty, and the cold price is J with                   *)
(*   rh_cold_price (integer_mod_ring q) J.                                   *)
(* - A good batch is X IN rh_probes_batch q (rh_view_carrier Tv) with        *)
(*   rh_probes_good X; a probe is f with rh_probes_is_probe f; the signal x  *)
(*   is in the signal ring rh_probes_signal_ring q (rh_view_carrier Tv) (as  *)
(*   in the conjunct of rh_probes_tariff on inserting a probe); that g is    *)
(*   measurable is (lift o g) measurable_on (:real^2); that c is an upper    *)
(*   bound of a set s is (!w. w IN s ==> w <= c); the batch with the new     *)
(*   probe is (x,f) INSERT X; the radial integral is rh_radial_integral.     *)
(* - RH_PROBES_INCREMENT_EXISTS_BASED and                                    *)
(*   RH_PROBES_INCREMENT_NORM_PRESS_BOUND are internal.                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_probes_implementation.ml";;
needs "RH/rh_reflection_probes_forced.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_reflection_probes_integrable.ml";;
needs "RH/rh_activation_mask_price_basic.ml";;
needs "RH/rh_activation_mask_price_read.ml";;
needs "RH/rh_activation_gain_path_pressure.ml";;
needs "RH/rh_pressure_measure_radial.ml";;
needs "RH/rh_pressure_mask_envelope.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the validity of the view mask system, the read given by  *)
(* a reach, arbitrarily good implementations of a finite batch (indexed by   *)
(* codes of its elements in idx) and the bound for rh_bose_norm_press.       *)
(* ------------------------------------------------------------------------- *)

let RH_PROBES_INCREMENT_MASK_BOSE = prove
 (`!q (Tv:(real^2)view) (Bs:idx->bool) (n:idx->rh_mask) (z:idx->idx->int).
        FINITE Bs /\ (!i. i IN Bs ==> rh_mask_valid (n i)) /\
        (!i e. i IN Bs /\ e IN rh_view_carrier Tv
               ==> z i e IN ring_carrier (integer_mod_ring q))
        ==> rh_bose (integer_mod_ring q)
              (rh_view_mask_bose (integer_mod_ring q) Tv Bs n z) /\
            rh_bose_l (rh_view_mask_bose (integer_mod_ring q) Tv Bs n z) =
            rh_view_carrier Tv /\
            rh_bose_label (rh_view_mask_bose (integer_mod_ring q) Tv Bs n z) =
            Tv /\
            FINITE (rh_bose_x
                      (rh_view_mask_bose (integer_mod_ring q) Tv Bs n z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_view_mask_bose; RH_ACTIVATION_GAIN_PATH_PRESSURE_L_MASKS;
              RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_MASKS; RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY;
     RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN];
    REWRITE_TAC[rh_bose_masks; rh_bose_add_taps; rh_bose_add_rows;
                rh_bose_label; rh_bose_empty];
    ASM_SMT_TAC[rh_bose_masks; rh_bose_add_taps; rh_bose_add_rows; rh_bose_x;
      RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY; TR_BASIC_FINITE_IXSUM; FINITE_EMPTY;
      TR_BASIC_FINITE_IXSIGMA; rh_mask_valid]]);;

let RH_PROBES_INCREMENT_REACH_READ = prove
 (`!(r:A ring) (W:(A)rh_bose) x f e (u:pl).
        rh_probes_reach r W x f e
        ==> ?v. rh_bose_read r W x v /\
                !P. min (f P) (rh_pl_fun u P) <= rh_pl_fun v P + e`,
  REWRITE_TAC[rh_probes_reach] THEN REPEAT STRIP_TAC THENL
   [EXISTS_TAC `rh_pl_sub u (rh_pl_const e)` THEN
    ASM_REWRITE_TAC[RH_BOSE_READ_ZERO; RH_PL_SUB_APPLY; RH_PL_CONST_APPLY] THEN
    REAL_ARITH_TAC;
    EXISTS_TAC `v:pl` THEN ASM_SMT_TAC[]]);;

let RH_PROBES_INCREMENT_EXISTS_BASED = prove
 (`!q (Tv:(real^2)view) (X:((idx->int)#pl)->bool) eps.
        FINITE X /\ X IN rh_probes_batch q (rh_view_carrier Tv) /\ &0 < eps
        ==> ?Bs n z.
              FINITE Bs /\ (!i. i IN Bs ==> rh_mask_valid (n i)) /\
              (!i e. i IN Bs /\ e IN rh_view_carrier Tv
                     ==> z i e IN ring_carrier (integer_mod_ring q)) /\
              rh_probes_implements X Bs n z /\
              rh_probes_based q Tv X
                (rh_view_mask_bose (integer_mod_ring q) Tv Bs n z) eps`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `code:(idx->int)#pl->idx`
    (X_CHOOSE_TAC `dec:idx->(idx->int)#pl`) o
    MATCH_MP TR_TENSOR_SENSOR_TWO_IDX_CODE_LEMMA) THEN
  MP_TAC(GEN `w:(idx->int)#pl`
    (MP (ISPECL [`SND (w:(idx->int)#pl)`; `eps:real`] RH_PROBES_EXISTS_MASK)
        (ASSUME `&0 < eps`))) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `mk:(idx->int)#pl->rh_mask` (LABEL_TAC "mk")) THEN
  SUBGOAL_THEN
   `!w e. w IN X /\ e IN rh_view_carrier (Tv:(real^2)view)
          ==> FST (w:(idx->int)#pl) e IN ring_carrier (integer_mod_ring q)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(X:((idx->int)#pl)->bool) IN
                 rh_probes_batch q (rh_view_carrier (Tv:(real^2)view))` THEN
    ASM_SIMP_TAC[rh_probes_batch; IN_ELIM_THM; PRODUCT_RING; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  ABBREV_TAC `Bs = IMAGE (code:(idx->int)#pl->idx) X` THEN
  ABBREV_TAC
   `n = \c:idx. (mk:(idx->int)#pl->rh_mask) ((dec:idx->(idx->int)#pl) c)` THEN
  ABBREV_TAC `z = \c:idx. FST ((dec:idx->(idx->int)#pl) c)` THEN
  SUBGOAL_THEN `FINITE (Bs:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN Bs ==> rh_mask_valid ((n:idx->rh_mask) i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i e. i IN Bs /\ e IN rh_view_carrier (Tv:(real^2)view)
          ==> (z:idx->idx->int) i e IN ring_carrier (integer_mod_ring q)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`Bs:idx->bool`; `n:idx->rh_mask`; `z:idx->idx->int`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[rh_probes_implements] THEN
    EXPAND_TAC "Bs" THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_PROBES_INCREMENT_MASK_BOSE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "bl") STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[rh_probes_based; RH_VIEW_LE_REFL] THEN
  X_GEN_TAC `w:(idx->int)#pl` THEN ASM_SMT_TAC[RH_PROBES_REACH_GENUINE;
    RH_VIEW_READ_MASK_BOSE; FUN_IN_IMAGE]);;

let RH_PROBES_INCREMENT_NORM_PRESS_BOUND = prove
 (`!q (J:plane_price_int) (Tv:(real^2)view)
    (X:((idx->int)#pl)->bool) (x:idx->int) (f:pl) (g:real^2->real)
    t (V:(int)rh_bose) (As:idx->bool) (m:idx->rh_mask) (y:idx->idx->int)
    dl eps.
        rh_cold_price (integer_mod_ring q) J /\
        FINITE (rh_view_carrier Tv) /\ &0 < t /\
        FINITE (rh_bose_x V) /\ FINITE As /\
        (!i. i IN As ==> rh_mask_valid (m i)) /\
        (!i e. i IN As /\ e IN rh_view_carrier Tv
               ==> y i e IN ring_carrier (integer_mod_ring q)) /\
        eps < dl /\ rh_probes_is_probe f /\
        (lift o g) measurable_on (:real^2) /\ (!P. &0 <= g P) /\
        x IN ring_carrier (rh_probes_signal_ring q (rh_view_carrier Tv)) /\
        rh_probes_based q Tv X V eps /\
        rh_probes_reach (integer_mod_ring q) V
          (rh_signal_c (integer_mod_ring q) (rh_bose_l V) x) g eps /\
        (!i. i IN As
             ==> ?v. (y i,v) IN (x,f) INSERT X /\
                     !P. rh_pl_fun (rh_mask_profile (m i)) P <=
                         rh_pl_fun v P - dl)
        ==> lib_ereal_le
              (rh_bose_norm_press (integer_mod_ring q) (integer_mod_ring q) V
                 (rh_cold_price_pricing (integer_mod_ring q) J) t As m
                 (\i. rh_signal_c (integer_mod_ring q) (rh_bose_l V) (y i))
                 (ring_1 (rh_bose_weights (integer_mod_ring q) V)))
              (lib_ereal_add
                 (rh_bose_press (integer_mod_ring q) V
                    (rh_cold_price_pricing (integer_mod_ring q) J) t
                    (ring_1 (rh_bose_weights (integer_mod_ring q) V)))
                 (lib_ereal (rh_radial_integral
                               (\P. max (rh_pl_fun f P - g P) (&0)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `b = \P:real^2. max (rh_pl_fun f P - g P) (&0)` THEN
  SUBGOAL_THEN `rh_radial_integrable (b:real^2->real)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PROBES_IS_PROBE_INTEGRABLE_DEFICIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!P:real^2. &0 <= b P` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`t:real`; `b:real^2->real`] RH_BOSE_LE_RADIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_bose (integer_mod_ring q) (V:(int)rh_bose) /\
    rh_view_carrier (Tv:(real^2)view) = rh_bose_l V`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_probes_based]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (rh_bose_l (V:(int)rh_bose))` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN rh_bose_l (V:(int)rh_bose)
        ==> (x:idx->int) e IN ring_carrier (integer_mod_ring q)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_probes_signal_ring; PRODUCT_RING; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `b (vec 0:real^2) = &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PROBES_IS_PROBE_ZERO];
    ALL_TAC] THEN
  TRANS_TAC LIB_EREAL_LE_TRANS `lib_ereal_add (rh_bose_press (integer_mod_ring q) V
    (rh_cold_price_pricing (integer_mod_ring q) J) t (ring_1 (rh_bose_weights
    (integer_mod_ring q) (V:(int)rh_bose)))) (lib_ereal (sum {0} (\j:num.
    rh_bose_integral t b)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[SUM_SING; LIB_EREAL_LE_ADD2; LIB_EREAL_LE_REFL; LIB_EREAL_LE]] THEN
  MATCH_MP_TAC RH_BOSE_NORM_PRESS_LE_BASE_BUDGET THEN
  EXISTS_TAC `\j:num. (rh_signal_c (integer_mod_ring q) (rh_bose_l (V:(int)rh_bose))
                         (x:idx->int):idx->(idx->num)->int)` THEN
  ASM_SIMP_TAC[RH_COLD_PRICE_PRICING; RING_1; FINITE_SING; IN_SING] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; RH_ACTIVATION_HOLDS_SIGNAL_C_IN];
    ASM_SMT_TAC[rh_bose_signals; RH_ACTIVATION_HOLDS_SIGNAL_C_IN];
    ALL_TAC] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(i:idx) IN As`) o check (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = "INSERT"))
        (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:pl` (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "lo"))) THEN
  REWRITE_TAC[IN_INSERT; PAIR_EQ] THEN STRIP_TAC THENL
   [UNDISCH_THEN `v:pl = f` SUBST_ALL_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `u:pl` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hu")) o
      SPEC `f:pl` o MATCH_MP RH_PROBES_INCREMENT_REACH_READ) THEN
    EXISTS_TAC `u:pl` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `((y:idx->idx->int) i,(v:pl))` o
    last o CONJUNCTS o GEN_REWRITE_RULE I [rh_probes_based]) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:pl` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hu")) o
    SPEC `v:pl` o MATCH_MP RH_PROBES_INCREMENT_REACH_READ) THEN
  EXISTS_TAC `u:pl` THEN ASM_SMT_TAC[rh_pl_le]);;

let RH_PROBES_INSERT_BOUND = prove
 (`!q (J:plane_price_int) (Tv:(real^2)view)
    (X:((idx->int)#pl)->bool) (x:idx->int) (f:pl) (g:real^2->real) (c:real).
        prime q /\
        rh_cold_price (integer_mod_ring q) J /\
        FINITE (rh_view_carrier Tv) /\ ~(rh_view_carrier Tv = {}) /\
        X IN rh_probes_batch q (rh_view_carrier Tv) /\ rh_probes_good X /\
        rh_probes_is_probe f /\
        x IN ring_carrier (rh_probes_signal_ring q (rh_view_carrier Tv)) /\
        (lift o g) measurable_on (:real^2) /\ (!P. &0 <= g P) /\
        rh_probes_forced q Tv X x g /\
        (!w. w IN rh_probes_rates q J Tv X ==> w <= c)
        ==> !w. w IN rh_probes_rates q J Tv ((x,f) INSERT X)
                ==> w <= c + rh_radial_integral
                               (\P. max (rh_pl_fun f P - g P) (&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:real` THEN
  REWRITE_TAC[rh_probes_rates; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` (X_CHOOSE_THEN `As:idx->bool`
    (X_CHOOSE_THEN `m:idx->rh_mask` (X_CHOOSE_THEN `y:idx->idx->int`
      STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `dl:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hm")) o
    MATCH_MP RH_PROBES_IMPLEMENTS_MARGIN o CONJ (ASSUME `FINITE (As:idx->bool)`)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `dl / &2` o GEN_REWRITE_RULE I [rh_probes_forced]) THEN
  ANTS_TAC THENL [UNDISCH_TAC `&0 < dl` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "hforce"))) THEN
  MP_TAC(ISPECL [`q:num`; `Tv:(real^2)view`; `X:((idx->int)#pl)->bool`;
                 `min e1 (dl / &2)`] RH_PROBES_INCREMENT_EXISTS_BASED) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_probes_good];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bs:idx->bool` (X_CHOOSE_THEN `n:idx->rh_mask`
    (X_CHOOSE_THEN `z:idx->idx->int` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPEC_ALL RH_PROBES_INCREMENT_MASK_BOSE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `W = rh_view_mask_bose (integer_mod_ring q) Tv Bs n z` THEN
  STRIP_TAC THEN
  USE_THEN "hforce" (MP_TAC o SPEC `W:(int)rh_bose`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_PROBES_BASED_RELAX]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(int)rh_bose` (X_CHOOSE_THEN `e:idx->idx`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `rh_probes_based q Tv X (V:(int)rh_bose) (dl / &2)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PROBES_BASED_RELAX; RH_PROBES_BASED_FUTURE];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (rh_bose_x (V:(int)rh_bose))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_PATH_FINITE; rh_probes_future]; ALL_TAC] THEN
  MP_TAC(INST [`dl / &2`,`eps:real`]
    (SPEC_ALL RH_PROBES_INCREMENT_NORM_PRESS_BOUND)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < dl` THEN REAL_ARITH_TAC;
    DISCH_TAC] THEN
  ABBREV_TAC `d = rh_radial_integral (\P. max (rh_pl_fun f P - g P) (&0))` THEN
  MP_TAC(ISPECL
   [`integer_mod_ring q`; `integer_mod_ring q`; `W:(int)rh_bose`;
    `V:(int)rh_bose`; `e:idx->idx`; `&0`; `t:real`;
    `rh_cold_price_pricing (integer_mod_ring q) J`; `As:idx->bool`;
    `m:idx->rh_mask`;
    `\i. (rh_signal_c (integer_mod_ring q) (rh_bose_l (W:(int)rh_bose))
            ((y:idx->idx->int) i):idx->(idx->num)->int)`;
    `lib_ereal d`] RH_BOSE_PATH_NORM_PRESS_LE) THEN
  REWRITE_TAC[LIB_EREAL_ADD_LID] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[GSYM rh_probes_future] THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RH_COLD_PRICE_PRICING THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_SMT_TAC[rh_bose_signals; RH_ACTIVATION_HOLDS_SIGNAL_C_IN];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "rh_bose_norm_press")) (concl th))) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_BASIC_NORM_PRESS_CONG;
      RH_PROBES_FORCED_RENAME_C; RH_PROBES_FORCED_FUTURE_FACTS];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring q`; `integer_mod_ring q`;
    `rh_cold_price_pricing (integer_mod_ring q) J`; `t:real`;
    `rh_bose_empty (Tv:(real^2)view):(int)rh_bose`;
    `ring_1 (rh_bose_weights (integer_mod_ring q)
               (rh_bose_empty (Tv:(real^2)view):(int)rh_bose))`;
    `As:idx->bool`; `m:idx->rh_mask`;
    `\i. (rh_signal_c (integer_mod_ring q) (rh_view_carrier (Tv:(real^2)view))
            ((y:idx->idx->int) i):idx->(idx->num)->int)`;
    `Bs:idx->bool`; `n:idx->rh_mask`;
    `\i. (rh_signal_c (integer_mod_ring q) (rh_view_carrier (Tv:(real^2)view))
            ((z:idx->idx->int) i):idx->(idx->num)->int)`;
    `lib_ereal d`] RH_BOSE_NORM_PRESS_COMPARE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_COLD_PRICE_PRICING; RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY;
                 RING_1; FINITE_EMPTY] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN];
      ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_DEFS_SIGNAL_C_IN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `rh_bose_masks (integer_mod_ring q) (rh_bose_empty (Tv:(real^2)view))
        Bs n (\i. rh_signal_c (integer_mod_ring q) (rh_view_carrier Tv)
                    ((z:idx->idx->int) i)) = W`
    SUBST1_TAC THENL
     [EXPAND_TAC "W" THEN REWRITE_TAC[rh_view_mask_bose]; ALL_TAC] THEN
    REWRITE_TAC[RH_ACTIVATION_GAIN_PATH_PRESSURE_ONE_NF;
                RH_ACTIVATION_GAIN_PATH_PRESSURE_WR_ONE;
                RH_ACTIVATION_MASK_PRICE_DEFS_EMPTY] THEN
    SUBGOAL_THEN
     `RESTRICTION (rh_view_carrier (Tv:(real^2)view))
        (\l. poly_1 (integer_mod_ring q)) =
      ring_1 (rh_bose_weights (integer_mod_ring q) (W:(int)rh_bose))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[RH_ACTIVATION_GAIN_PATH_PRESSURE_ONE_NF]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "rh_radial_integral")) (concl th) = false &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "rh_bose_norm_press")) (concl th) &&
      can (find_term ((=) `W:(int)rh_bose`)) (concl th))) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[RH_ACTIVATION_MASK_PRICE_BASIC_NORM_PRESS_CONG; RH_SIGNAL_RENAME_C];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN As
        ==> rh_pl_fun (rh_mask_profile ((m:idx->rh_mask) i)) (vec 0) < &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PROBES_IMPLEMENTS_NEG; RH_PROBES_GOOD_INSERT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RH_PRICING_COE_MASK_PRICE; RH_COLD_PRICE_PRICING;
    RH_PROBES_IMPLEMENTS_NEG; lib_ereal_add; lib_ereal_le] THEN
  ASM_SMT_TAC[RH_PROBES_RATE_MEM]);;
