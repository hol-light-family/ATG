(* ========================================================================= *)
(* The mask theorem from the Bose law: the mask law RH_MASK_LAW. Upper       *)
(* bound: pay for the side rows by the scalar formula                        *)
(* (RH_BOSE_INSERTION_SETUP_SCALAR_EQ), then add the head taps by the tap    *)
(* bound (RH_BOSE_INSERTION_SETUP_TAPS). Lower bound: the dummy system costs *)
(* at least the dummy integral, by completion (tap each side variable also   *)
(* at the head profile, one at a time; at full completion the scalar         *)
(* formula applies again). The tap conjunct is the tap bound for one tap.    *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_law.ml, RH/rh_pressure_mask_proof_tap.ml,   *)
(* RH/rh_pressure_mask_read.ml).                                             *)
(*  - RH_MASK_LAW states the lower bound, the upper bound and the tap bound  *)
(*    of the mask law as a conjunction, for the coefficient type A and the   *)
(*    field type B (the encoding notes of the statement are in the header    *)
(*    of RH/rh_pressure_mask_law.ml). The Bose law is not a hypothesis: the  *)
(*    theorem RH_BOSE_LAW (RH/rh_pressure_bose_proof.ml) is cited, only at   *)
(*    the same r and k, through the setup                                    *)
(*    (RH_BOSE_INSERTION_PROOF_SETUP_OF_LAW).                                *)
(*  - RH_BOSE_INSERTION_SETUP_EXCESS is a real identity, with the positive   *)
(*    part as max x (&0) and the infimum as min.                             *)
(*  - Internal definitions: the side cost rh_bose_insertion_setup_side M (a  *)
(*    function on the plane), the completion                                 *)
(*    rh_bose_insertion_setup_complete M y (the clause index sets are        *)
(*    ixsum (rh_mask_j M x) (if x = y then rh_mask_i M else {}), the extra   *)
(*    side facets are the head facets, through ixcase), the reach            *)
(*    rh_bose_insertion_setup_reach M y and the coefficients                 *)
(*    rh_bose_insertion_setup_coeff r of the dummy model. The family of all  *)
(*    side facets is written out: the index set                              *)
(*    ixsigma (rh_mask_y M) (\y. ixoption (rh_mask_j M y)) with the side     *)
(*    facets.                                                                *)
(*  - Internal theorems RH_BOSE_INSERTION_PROOF_...: _SETUP_OF_LAW; _UPPER,  *)
(*    _LOWER and _TAP (the three bounds for a setup); _SIDE_FORMULA (the     *)
(*    cost of the side rows); _DUMMY_LE (the bound of the dummy integral),   *)
(*    with _READ_REACH, _APPLIED_COMPLETE, _COMPLETE_DUMMY,                  *)
(*    _COMPLETE_PROFILE and _COMPLETE_SIDE (the pointwise formula for the    *)
(*    side profiles of a completion); _MASK_AFFINE (the mask taps as affine  *)
(*    taps) and _MODEL_APPLIED (the dummy model carries the mask taps). The  *)
(*    systems of the upper bound are written out in _HU, _HR and _HV; the    *)
(*    identity of its integrals is _CHARGE_UPPER.                            *)
(*  - The pressure at the default weight 1 is                                *)
(*    rh_bose_press k TT pr t (ring_1 (rh_bose_weights k TT)). In            *)
(*    RH_BOSE_INSERTION_PROOF_DUMMY_LE the system is a valid TT with         *)
(*    rh_bose_l TT = {ixunit}, FINITE rows and                               *)
(*    rh_mask_applied r M TT I (ring_0 (rh_bose_signals r TT)); the list l   *)
(*    of rows to complete is a list of idx (members outside the rows are     *)
(*    skipped), initially list_of_set (rh_mask_y M).                         *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_pressure_mask_proof_tap.ml";;
needs "RH/rh_pressure_mask_read.ml";;
needs "RH/rh_pressure_bose_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Side costs.                                                               *)
(* ------------------------------------------------------------------------- *)

let rh_bose_insertion_setup_side = new_definition
 `rh_bose_insertion_setup_side (M:rh_mask) =
    \p:real^2. sum (rh_mask_y M)
                 (\y. rh_pl_fun (rh_mask_side_profile M y) p -
                      rh_pair_eval (rh_mask_row M y) p)`;;

let RH_BOSE_INSERTION_PROOF_SETUP_OF_LAW = prove
 (`!(r:A ring) (k:B ring) pr t.
        rh_pricing r k pr /\ &0 < t
        ==> rh_bose_insertion_setup r k pr t`,
  SIMP_TAC[RH_BOSE_LAW; rh_bose_insertion_setup]);;

let RH_BOSE_INSERTION_PROOF_VALID = prove
 (`!M:rh_mask.
        rh_mask_valid M
        ==> FINITE (rh_mask_y M) /\ FINITE (rh_mask_i M) /\ ~(rh_mask_i M = {}) /\
            (!y. y IN rh_mask_y M ==> FINITE (rh_mask_j M y)) /\
            (!y. y IN rh_mask_y M ==> FINITE (ixoption (rh_mask_j M y))) /\
            (!i y. i IN rh_mask_i M /\ y IN rh_mask_y M
                   ==> rh_pair_b (rh_mask_head M i) < rh_pair_b (rh_mask_row M y)) /\
            (!y j. y IN rh_mask_y M /\ j IN rh_mask_j M y
                   ==> rh_pair_b (rh_mask_side M y j) < rh_pair_b (rh_mask_row M y))`,
  ASM_SMT_TAC[rh_mask_valid; RH_MASK_IXOPTION_LEMMA]);;

let RH_BOSE_INSERTION_PROOF_SIDE_ENV = prove
 (`!(M:rh_mask) y.
        rh_bose_insertion_env (ixoption (rh_mask_j M y)) (rh_mask_side_facet M y) =
        rh_mask_side_profile M y`,
  REWRITE_TAC[rh_bose_insertion_env; rh_mask_side_profile]);;

let RH_BOSE_INSERTION_PROOF_SIDE_TOP_TAP = prove
 (`!(M:rh_mask) y.
        rh_mask_valid M /\ y IN rh_mask_y M
        ==> rh_bose_insertion_top_tap (ixoption (rh_mask_j M y))
              (rh_mask_side_facet M y) (rh_mask_row M y)`,
  ASM_SMT_TAC[rh_bose_insertion_top_tap; RH_MASK_IXOPTION_LEMMA; RH_MASK_SIDE_FACET_NONE;
    RH_MASK_SIDE_FACET_SOME; rh_bose_insertion_below; rh_mask_valid]);;

let RH_BOSE_INSERTION_PROOF_SIDE_INTEGRABLE = prove
 (`!(M:rh_mask) t.
        rh_mask_valid M
        ==> rh_bose_integrable t (rh_bose_insertion_setup_side M) /\
            rh_bose_integral t (rh_bose_insertion_setup_side M) =
            sum (rh_mask_y M)
              (\y. rh_bose_integral t
                     (\p. rh_pl_fun (rh_mask_side_profile M y) p -
                          rh_pair_eval (rh_mask_row M y) p))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_VALID) THEN
  REWRITE_TAC[rh_bose_insertion_setup_side] THEN
  MP_TAC(ISPECL [`t:real`; `rh_mask_y M`;
    `\y p. rh_pl_fun (rh_mask_side_profile M y) p - rh_pair_eval (rh_mask_row M y) p`]
    RH_BOSE_INSERTION_EXT_INTEGRAL_SUM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM RH_BOSE_INSERTION_PROOF_SIDE_ENV] THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_TOP_TAP_INTEGRABLE THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_PROOF_SIDE_TOP_TAP]);;

let RH_BOSE_INSERTION_PROOF_SIDE_FORMULA = prove
 (`!(r:A ring) (k:B ring) pr t M.
        rh_bose_insertion_setup r k pr t /\ rh_mask_valid M
        ==> rh_bose_insertion_setup_cost r k pr t (rh_mask_y M) (rh_mask_row M)
              (ixsigma (rh_mask_y M) (\y. ixoption (rh_mask_j M y)))
              (\q. rh_mask_side_facet M (ixfst q) (ixsnd q))
              (\q. rh_bose_insertion_coord r (ixfst q)) =
            lib_ereal (rh_bose_integral t (rh_bose_insertion_setup_side M))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_VALID) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
    `rh_mask_y M`; `rh_mask_row M`; `\y. ixoption (rh_mask_j M y)`;
    `rh_mask_side_facet M`] RH_BOSE_INSERTION_SETUP_DIAGONAL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_PROOF_SIDE_INTEGRABLE] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (rand o rand) RH_BOSE_INSERTION_EXT_ITERATE_EREAL
     (rand w))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(MATCH_MP ITERATE_EQ RH_BOSE_INSERTION_EXT_MONOIDAL_EREAL) THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_PROOF_SIDE_ENV; RH_BOSE_INSERTION_SETUP_SCALAR_EQ;
    RH_BOSE_INSERTION_PROOF_SIDE_TOP_TAP]);;

let RH_BOSE_INSERTION_SETUP_EXCESS = prove
 (`!a b:real. max (a - b) (&0) = a - min a b`,
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Profiles of a mask, pointwise.                                            *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_INSERTION_PROOF_FORALL_IXOPTION = prove
 (`!X (P:idx->bool).
        (!oy. oy IN ixoption X ==> P oy) <=> P ixnone /\ (!y. y IN X ==> P (ixsome y))`,
  REWRITE_TAC[RH_MASK_IXOPTION_LEMMA] THEN MESON_TAC[]);;

let RH_BOSE_INSERTION_PROOF_IXOPTION_FINITE = prove
 (`!X:idx->bool. FINITE X ==> FINITE (ixoption X) /\ ~(ixoption X = {})`,
  SIMP_TAC[RH_MASK_IXOPTION_LEMMA]);;

let RH_BOSE_INSERTION_PROOF_PROFILE_APPLY = prove
 (`!(M:rh_mask) p.
        rh_mask_valid M
        ==> rh_pl_fun (rh_mask_profile M) p =
            rh_fin_inf (ixoption (rh_mask_y M)) (\oy. rh_pl_fun (rh_mask_clause M oy) p)`,
  ASM_SMT_TAC[RH_BOSE_INSERTION_PROOF_VALID; rh_mask_profile; RH_PL_FIN_INF_APPLY;
    RH_MASK_IXOPTION_LEMMA]);;

let RH_BOSE_INSERTION_PROOF_LE_PROFILE = prove
 (`!(M:rh_mask) p u.
        rh_mask_valid M
        ==> (u <= rh_pl_fun (rh_mask_profile M) p <=>
             u <= rh_pl_fun (rh_mask_head_profile M) p /\
             !y. y IN rh_mask_y M ==> u <= rh_pl_fun (rh_mask_side_profile M y) p)`,
  ASM_SIMP_TAC[RH_BOSE_INSERTION_PROOF_VALID; RH_BOSE_INSERTION_PROOF_PROFILE_APPLY;
    RH_LE_FIN_INF_IFF; RH_BOSE_INSERTION_PROOF_IXOPTION_FINITE;
    RH_BOSE_INSERTION_PROOF_FORALL_IXOPTION; RH_MASK_CLAUSE_NONE; RH_MASK_CLAUSE_SOME]);;

let RH_BOSE_INSERTION_PROOF_LE_UPPER_INF = prove
 (`!(M:rh_mask) (g:pl) p u.
        rh_mask_valid M
        ==> (u <= rh_pl_fun (rh_pl_finset_inf (ixoption (rh_mask_y M))
                   (\oy. if oy = ixnone then g else rh_mask_clause M oy)) p <=>
             u <= rh_pl_fun g p /\
             !y. y IN rh_mask_y M ==> u <= rh_pl_fun (rh_mask_side_profile M y) p)`,
  ASM_SIMP_TAC[RH_BOSE_INSERTION_PROOF_VALID; RH_PL_FIN_INF_APPLY; RH_LE_FIN_INF_IFF;
    RH_BOSE_INSERTION_PROOF_IXOPTION_FINITE; RH_BOSE_INSERTION_PROOF_FORALL_IXOPTION;
    TR_BASIC_IXOPTION_INJ; RH_MASK_CLAUSE_SOME]);;

let RH_BOSE_INSERTION_PROOF_MIN_EQ = prove
 (`!(M:rh_mask) (g:pl) p.
        rh_mask_valid M
        ==> min (rh_pl_fun (rh_mask_head_profile M) p)
                (rh_pl_fun (rh_pl_finset_inf (ixoption (rh_mask_y M))
                   (\oy. if oy = ixnone then g else rh_mask_clause M oy)) p) =
            min (rh_pl_fun (rh_mask_profile M) p) (rh_pl_fun g p)`,
  ASM_SMT_TAC[RH_BOSE_INSERTION_PROOF_LE_UPPER_INF;
    RH_BOSE_INSERTION_PROOF_LE_PROFILE]);;

(* ------------------------------------------------------------------------- *)
(* Mask upper bound.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_INSERTION_PROOF_HEAD_LT_RR = prove
 (`!(M:rh_mask) (g:pl).
        rh_mask_valid M /\
        rh_pl_fun (rh_mask_profile M) (vec 0) < rh_pl_fun g (vec 0)
        ==> rh_pl_fun (rh_mask_head_profile M) (vec 0) <
            rh_pl_fun (rh_pl_finset_inf (ixoption (rh_mask_y M))
               (\oy. if oy = ixnone then g else rh_mask_clause M oy)) (vec 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_VALID) THEN
  ASM_SIMP_TAC[RH_PL_FIN_INF_APPLY; RH_LT_FIN_INF_IFF;
    RH_BOSE_INSERTION_PROOF_IXOPTION_FINITE; RH_BOSE_INSERTION_PROOF_FORALL_IXOPTION;
    TR_BASIC_IXOPTION_INJ; RH_MASK_CLAUSE_SOME] THEN
  ASM_SMT_TAC[RH_MASK_PROFILE_ZERO; RH_MASK_SIDE_PROFILE_ZERO; RH_MASK_HEAD_PROFILE_LT]);;

let RH_BOSE_INSERTION_PROOF_CHARGE_UPPER = prove
 (`!(M:rh_mask) (g:pl) t.
        rh_mask_valid M /\
        rh_pl_fun (rh_mask_profile M) (vec 0) < rh_pl_fun g (vec 0)
        ==> rh_bose_integral t (rh_bose_insertion_setup_side M) +
            rh_bose_integral t
              (\p. max (rh_pl_fun (rh_mask_head_profile M) p -
                        rh_pl_fun (rh_pl_finset_inf (ixoption (rh_mask_y M))
                           (\oy. if oy = ixnone then g else rh_mask_clause M oy)) p)
                       (&0)) =
            rh_mask_dummy M t +
            rh_bose_integral t
              (\p. max (rh_pl_fun (rh_mask_profile M) p - rh_pl_fun g p) (&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_VALID) THEN
  REWRITE_TAC[rh_mask_dummy] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (rand o rand)
     RH_PRESSURE_MEASURE_HINGE_INTEGRAL_ADD (lhand w))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_INSERTION_PROOF_SIDE_INTEGRABLE; RH_PL_INTEGRABLE_EXCESS;
     RH_BOSE_INSERTION_PROOF_HEAD_LT_RR];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (rand o rand)
     RH_PRESSURE_MEASURE_HINGE_INTEGRAL_ADD (rand w))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_MASK_INTEGRABLE_DUMMY_PROFILE; RH_PL_INTEGRABLE_EXCESS];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[FUN_EQ_THM; RH_BOSE_INSERTION_SETUP_EXCESS;
    RH_BOSE_INSERTION_PROOF_MIN_EQ; RH_MASK_DUMMY_PROFILE_APPLY;
    rh_bose_insertion_setup_side]);;

let RH_BOSE_INSERTION_PROOF_ADD_PROJ = prove
 (`(!(r:A ring) TT Ys rw.
        rh_bose_l (rh_bose_add_rows r TT Ys rw) = rh_bose_l TT /\
        rh_bose_x (rh_bose_add_rows r TT Ys rw) = ixsum (rh_bose_x TT) Ys) /\
   (!(TT:(A)rh_bose) J b z.
        rh_bose_l (rh_bose_add_taps TT J b z) = rh_bose_l TT /\
        rh_bose_x (rh_bose_add_taps TT J b z) = rh_bose_x TT /\
        rh_bose_row (rh_bose_add_taps TT J b z) = rh_bose_row TT) /\
   (!(r:A ring) TT M z.
        rh_bose_l (rh_bose_mask r TT M z) = rh_bose_l TT /\
        rh_bose_x (rh_bose_mask r TT M z) = ixsum (rh_bose_x TT) (rh_mask_y M))`,
  REWRITE_TAC[rh_bose_mask; rh_bose_add_rows; rh_bose_add_taps; rh_bose_l;
              rh_bose_x; rh_bose_label; rh_bose_row]);;

let RH_BOSE_INSERTION_PROOF_ROWS_TAPS = prove
 (`!(r:A ring) TT Ys rw J b z.
        rh_bose r TT /\ FINITE J /\
        (!j. j IN J
             ==> z j IN ring_carrier
                   (rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) Ys)))
        ==> rh_bose r (rh_bose_add_taps (rh_bose_add_rows r TT Ys rw) J b z) /\
            rh_bose_l (rh_bose_add_taps (rh_bose_add_rows r TT Ys rw) J b z) =
            rh_bose_l TT /\
            rh_bose_x (rh_bose_add_taps (rh_bose_add_rows r TT Ys rw) J b z) =
            ixsum (rh_bose_x TT) Ys /\
            rh_bose_row (rh_bose_add_taps (rh_bose_add_rows r TT Ys rw) J b z) =
            rh_bose_row (rh_bose_add_rows r TT Ys rw) /\
            rh_bose_embeds r TT
              (rh_bose_add_taps (rh_bose_add_rows r TT Ys rw) J b z) ixinl`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RH_BOSE_INSERTION_PROOF_ADD_PROJ] THEN
  ASM_SMT_TAC[RH_BOSE_ADD_TAPS; RH_BOSE_EMBEDS_TRANS; I_O_ID; RH_BOSE_EMBEDS_ADD_ROWS;
    RH_BOSE_EMBEDS_ADD_TAPS; rh_bose_signals; RH_BOSE_INSERTION_PROOF_ADD_PROJ;
      RH_BOSE_ADD_ROWS]);;

let RH_BOSE_INSERTION_PROOF_W_IN = prove
 (`!(k:B ring) (TT:(A)rh_bose) Ys w.
        FINITE (rh_bose_x TT) /\ w IN ring_carrier (rh_bose_weights k TT)
        ==> rh_bose_weight_rename k (rh_bose_l TT) ixinl w IN
            ring_carrier (rh_bose_weight_ring k (rh_bose_l TT)
                            (ixsum (rh_bose_x TT) Ys))`,
  REWRITE_TAC[rh_bose_weights; RH_BOSE_REINDEX_WEIGHT_INL]);;

let RH_BOSE_INSERTION_PROOF_U_TAPS = prove
 (`!(r:A ring) TT M y j.
        rh_mask_valid M /\ y IN rh_mask_y M /\ j IN ixoption (rh_mask_j M y)
        ==> rh_bose_taps r
              (rh_bose_add_taps
                 (rh_bose_add_rows r TT (rh_mask_y M) (rh_mask_row M))
                 (ixsigma (rh_mask_y M) (\y. ixoption (rh_mask_j M y)))
                 (\q. rh_mask_side_facet M (ixfst q) (ixsnd q))
                 (\q. rh_signal_lin r (rh_bose_l TT)
                        (ixsum (rh_bose_x TT) (rh_mask_y M)) (rh_mask_y M)
                        (rh_bose_insertion_coord r (ixfst q))
                        (\y. rh_signal_var r (rh_bose_l TT) (ixinr y))))
              (rh_signal_var r (rh_bose_l TT) (ixinr y))
              (rh_mask_side_facet M y j)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_VALID) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `rh_bose_add_rows (r:A ring) TT (rh_mask_y M) (rh_mask_row M)`;
    `ixsigma (rh_mask_y M) (\y. ixoption (rh_mask_j M y))`;
    `\q. rh_mask_side_facet M (ixfst q) (ixsnd q)`;
    `\q. rh_signal_lin (r:A ring) (rh_bose_l (TT:(A)rh_bose))
           (ixsum (rh_bose_x TT) (rh_mask_y M)) (rh_mask_y M)
           (rh_bose_insertion_coord r (ixfst q))
           (\y. rh_signal_var r (rh_bose_l TT) (ixinr y))`;
    `ixpair y j`] RH_BOSE_TAPS_ADD_TAPS) THEN
  ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXSIGMA; TR_BASIC_IXPAIR; RH_BOSE_INSERTION_LIN_COORD;
    RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM]);;

let RH_BOSE_INSERTION_PROOF_HU = prove
 (`!(r:A ring) (k:B ring) pr t TT w M.
        rh_bose_insertion_setup r k pr t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\ rh_mask_valid M
        ==> rh_bose_press k
              (rh_bose_add_taps
                 (rh_bose_add_rows r TT (rh_mask_y M) (rh_mask_row M))
                 (ixsigma (rh_mask_y M) (\y. ixoption (rh_mask_j M y)))
                 (\q. rh_mask_side_facet M (ixfst q) (ixsnd q))
                 (\q. rh_signal_lin r (rh_bose_l TT)
                        (ixsum (rh_bose_x TT) (rh_mask_y M)) (rh_mask_y M)
                        (rh_bose_insertion_coord r (ixfst q))
                        (\y. rh_signal_var r (rh_bose_l TT) (ixinr y))))
              pr t (rh_bose_weight_rename k (rh_bose_l TT) ixinl w) =
            lib_ereal_add (rh_bose_press k TT pr t w)
              (lib_ereal (rh_bose_integral t (rh_bose_insertion_setup_side M)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_VALID) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
    `TT:(A)rh_bose`; `rh_mask_y M`; `rh_mask_row M`;
    `ixsigma (rh_mask_y M) (\y. ixoption (rh_mask_j M y))`;
    `\q. rh_mask_side_facet M (ixfst q) (ixsnd q)`;
    `\q. rh_bose_insertion_coord (r:A ring) (ixfst q)`;
    `w:idx->(idx->num)->B`] RH_BOSE_LAW_AT_PRESS_ADD_MODEL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_bose_insertion_setup; TR_BASIC_FINITE_IXSIGMA; rh_bose_insertion_coord;
     RING_0; RING_1];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  AP_TERM_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_INSERTION_PROOF_SIDE_FORMULA) THEN
  ASM_REWRITE_TAC[rh_bose_insertion_setup_cost]);;

let RH_BOSE_INSERTION_PROOF_HR = prove
 (`!(r:A ring) TT M z g.
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        rh_mask_valid M /\ rh_bose_read r TT z g
        ==> rh_bose_read r
              (rh_bose_add_taps
                 (rh_bose_add_rows r TT (rh_mask_y M) (rh_mask_row M))
                 (ixsigma (rh_mask_y M) (\y. ixoption (rh_mask_j M y)))
                 (\q. rh_mask_side_facet M (ixfst q) (ixsnd q))
                 (\q. rh_signal_lin r (rh_bose_l TT)
                        (ixsum (rh_bose_x TT) (rh_mask_y M)) (rh_mask_y M)
                        (rh_bose_insertion_coord r (ixfst q))
                        (\y. rh_signal_var r (rh_bose_l TT) (ixinr y))))
              (rh_mask_share r (rh_bose_l TT)
                 (ixsum (rh_bose_x TT) (rh_mask_y M)) M ixinr
                 (rh_signal_rename r (rh_bose_l TT) ixinl z) ixnone)
              (rh_pl_finset_inf (ixoption (rh_mask_y M))
                 (\oy. if oy = ixnone then g else rh_mask_clause M oy))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_VALID) THEN
  REWRITE_TAC[RH_MASK_SHARE_NONE] THEN
  W(fun (asl,w) ->
     let uu = rand(rator(rator w)) in
     SUBGOAL_THEN
      (mk_eq(`rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose))
                (ixsum (rh_bose_x TT) (rh_mask_y M))`,
             mk_comb(`rh_bose_signals (r:A ring)`, uu)))
      SUBST1_TAC) THENL
   [ASM_SIMP_TAC[rh_bose_signals; RH_BOSE_INSERTION_PROOF_ROWS_TAPS; RH_SIGNAL_LIN;
      TR_BASIC_FINITE_IXSIGMA]; ALL_TAC] THEN
  MATCH_MP_TAC (el 3 (CONJUNCTS (SPEC_ALL RH_BOSE_READ_RULES))) THEN
  EXISTS_TAC
   `rh_pl_inf g (rh_pl_finset_inf (ixoption (rh_mask_y M))
                  (\oy. if oy = ixnone then g else rh_mask_clause M oy))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_READ_SUB THEN ASM_SIMP_TAC[RH_BOSE_INSERTION_PROOF_ROWS_TAPS;
      RH_SIGNAL_LIN; TR_BASIC_FINITE_IXSIGMA] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RH_BOSE_EMBEDS_READ THEN ASM_SIMP_TAC[RH_BOSE_INSERTION_PROOF_ROWS_TAPS;
        RH_SIGNAL_LIN; TR_BASIC_FINITE_IXSIGMA];
      MATCH_MP_TAC RH_BOSE_READ_SUM THEN ASM_SIMP_TAC[RH_BOSE_INSERTION_PROOF_ROWS_TAPS;
        RH_SIGNAL_LIN; TR_BASIC_FINITE_IXSIGMA] THEN
      X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
      MATCH_MP_TAC (el 3 (CONJUNCTS (SPEC_ALL RH_BOSE_READ_RULES))) THEN
      EXISTS_TAC `rh_mask_side_profile M y` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[rh_mask_side_profile; RH_BOSE_READ_SUP_PRIME;
          RH_BOSE_INSERTION_PROOF_IXOPTION_FINITE; RH_BOSE_READ_RULES;
          RH_BOSE_INSERTION_PROOF_U_TAPS];
        MP_TAC(ISPECL
         [`ixoption (rh_mask_y M)`;
          `\oy. if oy = ixnone then (g:pl) else rh_mask_clause M oy`;
          `ixsome y`] RH_PL_FIN_INF_LE) THEN
        ASM_SIMP_TAC[RH_BOSE_INSERTION_PROOF_IXOPTION_FINITE;
                     el 1 (CONJUNCTS RH_MASK_IXOPTION_LEMMA);
                     TR_BASIC_IXOPTION_INJ; RH_MASK_CLAUSE_SOME]]];
    MP_TAC(ISPECL
     [`ixoption (rh_mask_y M)`;
      `\oy. if oy = ixnone then (g:pl) else rh_mask_clause M oy`;
      `ixnone`] RH_PL_FIN_INF_LE) THEN
    ASM_SMT_TAC[RH_MASK_IXOPTION_LEMMA; rh_pl_le;
      RH_PL_INF_APPLY]]);;

let RH_BOSE_INSERTION_PROOF_HV = prove
 (`!(r:A ring) TT M z.
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        rh_mask_valid M /\ z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_bose r
              (rh_bose_add_taps
                 (rh_bose_add_taps
                    (rh_bose_add_rows r TT (rh_mask_y M) (rh_mask_row M))
                    (ixsigma (rh_mask_y M) (\y. ixoption (rh_mask_j M y)))
                    (\q. rh_mask_side_facet M (ixfst q) (ixsnd q))
                    (\q. rh_signal_lin r (rh_bose_l TT)
                           (ixsum (rh_bose_x TT) (rh_mask_y M)) (rh_mask_y M)
                           (rh_bose_insertion_coord r (ixfst q))
                           (\y. rh_signal_var r (rh_bose_l TT) (ixinr y))))
                 (rh_mask_i M) (rh_mask_head M)
                 (\i. rh_mask_share r (rh_bose_l TT)
                        (ixsum (rh_bose_x TT) (rh_mask_y M)) M ixinr
                        (rh_signal_rename r (rh_bose_l TT) ixinl z) ixnone)) /\
            rh_bose_embeds r (rh_bose_mask r TT M z)
              (rh_bose_add_taps
                 (rh_bose_add_taps
                    (rh_bose_add_rows r TT (rh_mask_y M) (rh_mask_row M))
                    (ixsigma (rh_mask_y M) (\y. ixoption (rh_mask_j M y)))
                    (\q. rh_mask_side_facet M (ixfst q) (ixsnd q))
                    (\q. rh_signal_lin r (rh_bose_l TT)
                           (ixsum (rh_bose_x TT) (rh_mask_y M)) (rh_mask_y M)
                           (rh_bose_insertion_coord r (ixfst q))
                           (\y. rh_signal_var r (rh_bose_l TT) (ixinr y))))
                 (rh_mask_i M) (rh_mask_head M)
                 (\i. rh_mask_share r (rh_bose_l TT)
                        (ixsum (rh_bose_x TT) (rh_mask_y M)) M ixinr
                        (rh_signal_rename r (rh_bose_l TT) ixinl z) ixnone))
              I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_VALID) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `TT:(A)rh_bose`; `rh_mask_y M`; `rh_mask_row M`;
    `ixsigma (rh_mask_y M) (\y. ixoption (rh_mask_j M y))`;
    `\q. rh_mask_side_facet M (ixfst q) (ixsnd q)`;
    `\q. rh_signal_lin (r:A ring) (rh_bose_l (TT:(A)rh_bose))
           (ixsum (rh_bose_x TT) (rh_mask_y M)) (rh_mask_y M)
           (rh_bose_insertion_coord r (ixfst q))
           (\y. rh_signal_var r (rh_bose_l TT) (ixinr y))`]
    RH_BOSE_INSERTION_PROOF_ROWS_TAPS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_SIGNAL_LIN; TR_BASIC_FINITE_IXSIGMA];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `rh_mask_share (r:A ring) (rh_bose_l (TT:(A)rh_bose))
      (ixsum (rh_bose_x TT) (rh_mask_y M)) M ixinr
      (rh_signal_rename r (rh_bose_l TT) ixinl z) ixnone IN
    ring_carrier (rh_signal_ring r (rh_bose_l TT)
                    (ixsum (rh_bose_x TT) (rh_mask_y M)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_MASK_SHARE_NONE] THEN MATCH_MP_TAC RING_SUB THEN
    REWRITE_TAC[RING_SUM] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose))
                  (rh_bose_x TT)` THEN
    ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  W(fun (asl,w) ->
     let vv = rand(rator(rand w)) in
     let args = snd(strip_comb vv) in
     MP_TAC(CONJ (ISPECL (`r:A ring`::args) RH_BOSE_ADD_TAPS)
                 (ISPECL (`r:A ring`::args) RH_BOSE_EMBEDS_ADD_TAPS))) THEN
  ASM_REWRITE_TAC[rh_bose_signals] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
     let vv = rand(rator w) in
     MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; vv; `M:rh_mask`;
                    `z:idx->(idx->num)->A`; `I:idx->idx`]
       RH_BOSE_MASK_EMBEDS_IFF)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[I_THM] THEN MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[I_O_ID] THEN CONJ_TAC THENL
   [W(fun (asl,w) ->
       let vv = rand(rator w) in
       let uu = hd(snd(strip_comb vv)) in
       MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; uu; vv; `ixinl`; `I:idx->idx`]
         RH_BOSE_EMBEDS_TRANS)) THEN
    REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[rh_mask_applied; RH_BOSE_INSERTION_PROOF_ADD_PROJ] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXINL_IN_IXSUM; RH_BOSE_INSERTION_PM_ADD_ROWS_ROW];
    ALL_TAC] THEN
  REWRITE_TAC[rh_mask_tap; RH_BOSE_INSERTION_EXT_FORALL_IXSUM;
    RH_BOSE_INSERTION_EXT_FORALL_IXSIGMA; rh_mask_tap_sig; TR_BASIC_IXCASE; TR_BASIC_IXPAIR;
    RH_MASK_TAP_LOC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_TAPS_ADD_TAPS];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `M:rh_mask`; `a:idx`; `ixsome b`]
    RH_BOSE_INSERTION_PROOF_U_TAPS) THEN
  ASM_REWRITE_TAC[el 1 (CONJUNCTS RH_MASK_IXOPTION_LEMMA); RH_MASK_SIDE_FACET_SOME] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) I
      (rh_signal_var r (rh_bose_l TT) (ixinr a)) =
    rh_signal_var r (rh_bose_l TT) (ixinr a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_SIGNAL_RENAME_ID THEN
    ASM_SMT_TAC[RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_BOSE_EMBEDS_TAPS]);;

let RH_BOSE_INSERTION_PROOF_HEAD_ENV = prove
 (`!M:rh_mask.
        rh_bose_insertion_env (rh_mask_i M) (rh_mask_head M) =
        rh_mask_head_profile M`,
  REWRITE_TAC[rh_bose_insertion_env; rh_mask_head_profile]);;

let RH_BOSE_INSERTION_PROOF_UPPER = prove
 (`!(r:A ring) (k:B ring) pr t TT w M z g.
        rh_bose_insertion_setup r k pr t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\ rh_mask_valid M /\
        z IN ring_carrier (rh_bose_signals r TT) /\ rh_bose_read r TT z g /\
        rh_pl_fun (rh_mask_profile M) (vec 0) < rh_pl_fun g (vec 0)
        ==> lib_ereal_le
              (rh_bose_press k (rh_bose_mask r TT M z) pr t
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))
              (lib_ereal_add
                 (lib_ereal_add (rh_bose_press k TT pr t w)
                                (lib_ereal (rh_mask_dummy M t)))
                 (lib_ereal
                    (rh_bose_integral t
                       (\x. max (rh_pl_fun (rh_mask_profile M) x -
                                 rh_pl_fun g x) (&0)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_VALID) THEN
  SUBGOAL_THEN `rh_bose_law_at (r:A ring) (k:B ring) pr t` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_insertion_setup]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `TT:(A)rh_bose`; `rh_mask_y M`; `rh_mask_row M`;
    `ixsigma (rh_mask_y M) (\y. ixoption (rh_mask_j M y))`;
    `\q. rh_mask_side_facet M (ixfst q) (ixsnd q)`;
    `\q. rh_signal_lin (r:A ring) (rh_bose_l (TT:(A)rh_bose))
           (ixsum (rh_bose_x TT) (rh_mask_y M)) (rh_mask_y M)
           (rh_bose_insertion_coord r (ixfst q))
           (\y. rh_signal_var r (rh_bose_l TT) (ixinr y))`]
    RH_BOSE_INSERTION_PROOF_ROWS_TAPS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_SIGNAL_LIN; TR_BASIC_FINITE_IXSIGMA];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `rh_mask_share (r:A ring) (rh_bose_l (TT:(A)rh_bose))
      (ixsum (rh_bose_x TT) (rh_mask_y M)) M ixinr
      (rh_signal_rename r (rh_bose_l TT) ixinl z) ixnone IN
    ring_carrier (rh_signal_ring r (rh_bose_l TT)
                    (ixsum (rh_bose_x TT) (rh_mask_y M)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_MASK_SHARE_NONE] THEN MATCH_MP_TAC RING_SUB THEN
    REWRITE_TAC[RING_SUM] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose))
                  (rh_bose_x TT)` THEN
    ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_BOSE_INSERTION_PROOF_HR) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  TRANS_TAC LIB_EREAL_LE_TRANS `rh_bose_press (k:B ring) (rh_bose_add_taps (rh_bose_add_taps
    (rh_bose_add_rows (r:A ring) TT (rh_mask_y M) (rh_mask_row M)) (ixsigma (rh_mask_y M)
    (\y. ixoption (rh_mask_j M y))) (\q. rh_mask_side_facet M (ixfst q) (ixsnd q)) (\q.
    rh_signal_lin r (rh_bose_l TT) (ixsum (rh_bose_x TT) (rh_mask_y M)) (rh_mask_y M)
    (rh_bose_insertion_coord r (ixfst q)) (\y. rh_signal_var r (rh_bose_l TT) (ixinr y))))
    (rh_mask_i M) (rh_mask_head M) (\i. rh_mask_share r (rh_bose_l TT) (ixsum (rh_bose_x TT)
    (rh_mask_y M)) M ixinr (rh_signal_rename r (rh_bose_l TT) ixinl z) ixnone)) pr t
    (rh_bose_weight_rename k (rh_bose_l TT) ixinl w)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_LAW_AT_PRESS_MONO_ID; RH_BOSE_MASK;
      RH_BOSE_INSERTION_PROOF_ADD_PROJ; TR_BASIC_FINITE_IXSUM; rh_bose_weights;
        RH_BOSE_INSERTION_PROOF_W_IN; RH_BOSE_INSERTION_PROOF_HV];
    ALL_TAC] THEN
  TRANS_TAC LIB_EREAL_LE_TRANS `lib_ereal_add (rh_bose_press (k:B ring) (rh_bose_add_taps
    (rh_bose_add_rows (r:A ring) TT (rh_mask_y M) (rh_mask_row M)) (ixsigma (rh_mask_y M)
    (\y. ixoption (rh_mask_j M y))) (\q. rh_mask_side_facet M (ixfst q) (ixsnd q)) (\q.
    rh_signal_lin r (rh_bose_l TT) (ixsum (rh_bose_x TT) (rh_mask_y M)) (rh_mask_y M)
    (rh_bose_insertion_coord r (ixfst q)) (\y. rh_signal_var r (rh_bose_l TT) (ixinr y))))
    pr t (rh_bose_weight_rename k (rh_bose_l TT) ixinl w)) (lib_ereal (rh_bose_integral t
    (\p. max (rh_pl_fun (rh_mask_head_profile M) p - rh_pl_fun (rh_pl_finset_inf (ixoption
    (rh_mask_y M)) (\oy. if oy = ixnone then g else rh_mask_clause M oy)) p) (&0))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM RH_BOSE_INSERTION_PROOF_HEAD_ENV] THEN
    ASM_SIMP_TAC[RH_BOSE_INSERTION_SETUP_TAPS; RH_BOSE_INSERTION_PROOF_HEAD_ENV;
      rh_bose_weights; rh_bose_signals; TR_BASIC_FINITE_IXSUM;
        RH_BOSE_INSERTION_PROOF_W_IN; RH_BOSE_INSERTION_PROOF_HEAD_LT_RR];
    ASM_SIMP_TAC[GSYM LIB_EREAL_ADD_ASSOC; RH_BOSE_INSERTION_EXT_EREAL_ADD_COE;
                    LIB_EREAL_LE_REFL; RH_BOSE_INSERTION_PROOF_CHARGE_UPPER;
                      RH_BOSE_INSERTION_PROOF_HU]]);;

(* ------------------------------------------------------------------------- *)
(* One-coordinate completion.                                                *)
(* ------------------------------------------------------------------------- *)

let rh_bose_insertion_setup_complete = new_definition
 `rh_bose_insertion_setup_complete (M:rh_mask) (y:idx) =
    RhMask (rh_mask_y M) (rh_mask_i M)
      (\x. ixsum (rh_mask_j M x) (if x = y then rh_mask_i M else {}))
      (rh_mask_row M) (rh_mask_head M)
      (\x. ixcase (rh_mask_side M x) (rh_mask_head M))`;;

let rh_bose_insertion_setup_reach = new_definition
 `rh_bose_insertion_setup_reach (M:rh_mask) (y:idx) =
    rh_pl_sup (rh_mask_side_profile M y)
              (rh_mask_profile (rh_bose_insertion_setup_complete M y))`;;

let RH_BOSE_INSERTION_PROOF_COMPLETE_ACCESS = prove
 (`!(M:rh_mask) y.
        rh_mask_y (rh_bose_insertion_setup_complete M y) = rh_mask_y M /\
        rh_mask_i (rh_bose_insertion_setup_complete M y) = rh_mask_i M /\
        rh_mask_j (rh_bose_insertion_setup_complete M y) =
          (\x. ixsum (rh_mask_j M x) (if x = y then rh_mask_i M else {})) /\
        rh_mask_row (rh_bose_insertion_setup_complete M y) = rh_mask_row M /\
        rh_mask_head (rh_bose_insertion_setup_complete M y) = rh_mask_head M /\
        rh_mask_side (rh_bose_insertion_setup_complete M y) =
          (\x. ixcase (rh_mask_side M x) (rh_mask_head M))`,
  REWRITE_TAC[rh_bose_insertion_setup_complete; rh_mask_y; rh_mask_i; rh_mask_j;
              rh_mask_row; rh_mask_head; rh_mask_side]);;

let RH_BOSE_INSERTION_PROOF_COMPLETE_HEAD = prove
 (`!(M:rh_mask) y.
        rh_mask_head_profile (rh_bose_insertion_setup_complete M y) =
        rh_mask_head_profile M`,
  REWRITE_TAC[rh_mask_head_profile; RH_BOSE_INSERTION_PROOF_COMPLETE_ACCESS]);;

let RH_BOSE_INSERTION_PROOF_COMPLETE_VALID = prove
 (`!(M:rh_mask) y.
        rh_mask_valid M
        ==> rh_mask_valid (rh_bose_insertion_setup_complete M y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_mask_valid; RH_BOSE_INSERTION_PROOF_COMPLETE_ACCESS] THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXSUM; FINITE_EMPTY; TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE]);;

let RH_BOSE_INSERTION_PROOF_SIDE_LE_IFF = prove
 (`!(N:rh_mask) x p u.
        rh_mask_valid N /\ x IN rh_mask_y N
        ==> (rh_pl_fun (rh_mask_side_profile N x) p <= u <=>
             rh_pair_eval (rh_mask_row N x) p <= u /\
             !j. j IN rh_mask_j N x ==> rh_pair_eval (rh_mask_side N x j) p <= u)`,
  ASM_SIMP_TAC[RH_BOSE_INSERTION_PROOF_VALID; rh_mask_side_profile; RH_PL_FIN_SUP_APPLY;
    RH_FIN_SUP_LE_IFF; RH_BOSE_INSERTION_PROOF_IXOPTION_FINITE;
    RH_BOSE_INSERTION_PROOF_FORALL_IXOPTION; RH_PAIR_PL_APPLY; RH_MASK_SIDE_FACET_NONE;
    RH_MASK_SIDE_FACET_SOME]);;

let RH_BOSE_INSERTION_PROOF_HEAD_LE_IFF = prove
 (`!(N:rh_mask) p u.
        rh_mask_valid N
        ==> (rh_pl_fun (rh_mask_head_profile N) p <= u <=>
             !i. i IN rh_mask_i N ==> rh_pair_eval (rh_mask_head N i) p <= u)`,
  ASM_SMT_TAC[RH_BOSE_INSERTION_PROOF_VALID; rh_mask_head_profile; RH_PL_FIN_SUP_APPLY;
    RH_FIN_SUP_LE_IFF; RH_PAIR_PL_APPLY]);;

let RH_BOSE_INSERTION_PROOF_REAL_EQ_LE = prove
 (`!a b:real. (!u. a <= u <=> b <= u) ==> a = b`,
  ASM_SMT_TAC[]);;

let RH_BOSE_INSERTION_PROOF_REAL_EQ_GE = prove
 (`!a b:real. (!u. u <= a <=> u <= b) ==> a = b`,
  ASM_SMT_TAC[]);;

let RH_BOSE_INSERTION_PROOF_COMPLETE_SIDE = prove
 (`!(M:rh_mask) y x p.
        rh_mask_valid M /\ x IN rh_mask_y M
        ==> rh_pl_fun (rh_mask_side_profile
                         (rh_bose_insertion_setup_complete M y) x) p =
            if x = y
            then max (rh_pl_fun (rh_mask_side_profile M x) p)
                     (rh_pl_fun (rh_mask_head_profile M) p)
            else rh_pl_fun (rh_mask_side_profile M x) p`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_PROOF_REAL_EQ_LE THEN X_GEN_TAC `u:real` THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_PROOF_SIDE_LE_IFF; RH_BOSE_INSERTION_PROOF_COMPLETE_VALID;
    RH_BOSE_INSERTION_PROOF_COMPLETE_ACCESS; RH_BOSE_INSERTION_EXT_FORALL_IXSUM;
    TR_BASIC_IXCASE] THEN
  ASM_SMT_TAC[RH_BOSE_INSERTION_PROOF_SIDE_LE_IFF; RH_BOSE_INSERTION_PROOF_HEAD_LE_IFF;
    REAL_MAX_LE; NOT_IN_EMPTY]);;

let RH_BOSE_INSERTION_PROOF_COMPLETE_PROFILE = prove
 (`!(M:rh_mask) y p.
        rh_mask_valid M /\ y IN rh_mask_y M
        ==> rh_pl_fun (rh_mask_profile M) p =
            min (rh_pl_fun (rh_mask_side_profile M y) p)
                (rh_pl_fun (rh_mask_profile
                              (rh_bose_insertion_setup_complete M y)) p)`,
  ASM_SMT_TAC[RH_BOSE_INSERTION_PROOF_REAL_EQ_GE; REAL_LE_MIN;
    RH_BOSE_INSERTION_PROOF_LE_PROFILE; RH_BOSE_INSERTION_PROOF_COMPLETE_VALID;
    RH_BOSE_INSERTION_PROOF_COMPLETE_ACCESS; RH_BOSE_INSERTION_PROOF_COMPLETE_HEAD;
    RH_BOSE_INSERTION_PROOF_COMPLETE_SIDE; REAL_LE_MAX]);;

let RH_BOSE_INSERTION_PROOF_REACH_APPLY = prove
 (`!(M:rh_mask) y p.
        rh_pl_fun (rh_bose_insertion_setup_reach M y) p =
        max (rh_pl_fun (rh_mask_side_profile M y) p)
            (rh_pl_fun (rh_mask_profile
                          (rh_bose_insertion_setup_complete M y)) p)`,
  REWRITE_TAC[rh_bose_insertion_setup_reach; RH_PL_SUP_APPLY]);;

let RH_BOSE_INSERTION_PROOF_REACH_ZERO = prove
 (`!(M:rh_mask) y.
        rh_mask_valid M /\ y IN rh_mask_y M
        ==> rh_pl_fun (rh_mask_head_profile M) (vec 0) <
            rh_pl_fun (rh_bose_insertion_setup_reach M y) (vec 0)`,
  ASM_SMT_TAC[RH_BOSE_INSERTION_PROOF_REACH_APPLY; RH_MASK_SIDE_PROFILE_ZERO;
    RH_MASK_HEAD_PROFILE_LT]);;

let RH_BOSE_INSERTION_PROOF_COMPLETE_DUMMY = prove
 (`!(M:rh_mask) y t.
        rh_mask_valid M /\ y IN rh_mask_y M
        ==> rh_mask_dummy (rh_bose_insertion_setup_complete M y) t =
            rh_mask_dummy M t +
            rh_bose_integral t
              (\p. max (rh_pl_fun (rh_mask_head_profile M) p -
                        rh_pl_fun (rh_bose_insertion_setup_reach M y) p) (&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_VALID) THEN
  REWRITE_TAC[rh_mask_dummy] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (rand o rand)
     RH_PRESSURE_MEASURE_HINGE_INTEGRAL_ADD (rand w))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_MASK_INTEGRABLE_DUMMY_PROFILE; RH_PL_INTEGRABLE_EXCESS;
     RH_BOSE_INSERTION_PROOF_REACH_ZERO];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `p:real^2` THEN
  ASM_SIMP_TAC[RH_MASK_DUMMY_PROFILE_APPLY;
               RH_BOSE_INSERTION_PROOF_COMPLETE_VALID] THEN
  REWRITE_TAC[RH_BOSE_INSERTION_PROOF_COMPLETE_ACCESS;
              RH_BOSE_INSERTION_PROOF_COMPLETE_HEAD] THEN
  SUBGOAL_THEN
   `sum (rh_mask_y M)
      (\x. rh_pl_fun (rh_mask_side_profile
                        (rh_bose_insertion_setup_complete M y) x) p -
           rh_pair_eval (rh_mask_row M x) p) =
    sum (rh_mask_y M)
      (\x. rh_pl_fun (rh_mask_side_profile M x) p -
           rh_pair_eval (rh_mask_row M x) p) +
    (max (rh_pl_fun (rh_mask_side_profile M y) p)
         (rh_pl_fun (rh_mask_head_profile M) p) -
     rh_pl_fun (rh_mask_side_profile M y) p)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `sum (rh_mask_y M) (\x. (rh_pl_fun (rh_mask_side_profile M x) p -
      rh_pair_eval (rh_mask_row M x) p) + (if x = y then max (rh_pl_fun
      (rh_mask_side_profile M y) p) (rh_pl_fun (rh_mask_head_profile M) p) - rh_pl_fun
      (rh_mask_side_profile M y) p else &0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN ASM_SMT_TAC[RH_BOSE_INSERTION_PROOF_COMPLETE_SIDE];
      ASM_SIMP_TAC[SUM_ADD; SUM_DELTA]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_BOSE_INSERTION_PROOF_COMPLETE_PROFILE; RH_BOSE_INSERTION_PROOF_REACH_APPLY;
    RH_MASK_PROFILE_LE_HEAD; RH_BOSE_INSERTION_PROOF_COMPLETE_VALID;
    RH_BOSE_INSERTION_PROOF_COMPLETE_HEAD; rh_pl_le]);;

let RH_BOSE_INSERTION_PROOF_APPLIED_ROWS = prove
 (`!(r:A ring) M TT z.
        rh_mask_applied r M TT I z
        ==> !x. x IN rh_mask_y M ==> x IN rh_bose_x TT`,
  REWRITE_TAC[rh_mask_applied; I_THM] THEN MESON_TAC[]);;

let RH_BOSE_INSERTION_PROOF_READ_REACH = prove
 (`!(r:A ring) M TT y.
        rh_mask_valid M /\ y IN rh_mask_y M /\ rh_bose r TT /\
        rh_mask_applied r M TT I (ring_0 (rh_bose_signals r TT))
        ==> rh_bose_read r TT (rh_signal_var r (rh_bose_l TT) y)
              (rh_bose_insertion_setup_reach M y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_VALID) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_APPLIED_ROWS) THEN
  REWRITE_TAC[rh_bose_insertion_setup_reach] THEN
  MATCH_MP_TAC (el 2 (CONJUNCTS (SPEC_ALL RH_BOSE_READ_RULES))) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `M:rh_mask`; `TT:(A)rh_bose`; `I:idx->idx`;
                   `ring_0 (rh_bose_signals (r:A ring) TT)`; `ixsome y`]
      RH_MASK_APPLIED_TAPPED_SHARE) THEN
    ASM_SMT_TAC[RH_MASK_IXOPTION_LEMMA; RH_MASK_SHARE_SOME; RH_MASK_CLAUSE_SOME; I_THM;
      RH_BOSE_TAPPED_READ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_signal_var (r:A ring) (rh_bose_l (TT:(A)rh_bose)) y =
    ring_neg (rh_bose_signals r TT)
      (ring_sum (rh_bose_signals r TT) (ixoption (rh_mask_y M) DELETE ixsome y)
         (rh_mask_share r (rh_bose_l TT) (rh_bose_x TT) M I
            (ring_0 (rh_bose_signals r TT))))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; RH_MASK_SUM_SHARE; I_THM; RING_0; RING_SUM_DELETE;
     RH_MASK_IXOPTION_LEMMA; RH_MASK_SHARE_SOME;
     RH_SIGNAL_VAR; RING_SUB_LZERO; RING_NEG_NEG];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_READ_NEG THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RH_BOSE_READ_SUM THEN
  ASM_SIMP_TAC[FINITE_DELETE; RH_BOSE_INSERTION_PROOF_IXOPTION_FINITE] THEN
  X_GEN_TAC `c:idx` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
  MATCH_MP_TAC (el 3 (CONJUNCTS (SPEC_ALL RH_BOSE_READ_RULES))) THEN
  EXISTS_TAC `rh_mask_clause M c` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_TAPPED_READ; RH_MASK_APPLIED_TAPPED_SHARE];
    ALL_TAC] THEN
  UNDISCH_TAC `c IN ixoption (rh_mask_y M)` THEN
  REWRITE_TAC[RH_MASK_IXOPTION_LEMMA] THEN ASM_SMT_TAC[RH_MASK_CLAUSE_NONE;
    RH_MASK_CLAUSE_SOME; RH_MASK_PROFILE_LE_HEAD; RH_BOSE_INSERTION_PROOF_COMPLETE_VALID;
    RH_BOSE_INSERTION_PROOF_COMPLETE_HEAD; RH_MASK_PROFILE_LE_SIDE;
    RH_BOSE_INSERTION_PROOF_COMPLETE_ACCESS; rh_pl_le;
    RH_BOSE_INSERTION_PROOF_COMPLETE_SIDE]);;

let RH_BOSE_INSERTION_PROOF_APPLIED_COMPLETE = prove
 (`!(r:A ring) M TT y.
        rh_mask_valid M /\ y IN rh_mask_y M /\ rh_bose r TT /\
        rh_mask_applied r M TT I (ring_0 (rh_bose_signals r TT))
        ==> rh_bose r (rh_bose_add_taps TT (rh_mask_i M) (rh_mask_head M)
                         (\i. rh_signal_var r (rh_bose_l TT) y)) /\
            rh_mask_applied r (rh_bose_insertion_setup_complete M y)
              (rh_bose_add_taps TT (rh_mask_i M) (rh_mask_head M)
                 (\i. rh_signal_var r (rh_bose_l TT) y))
              I (ring_0 (rh_bose_signals r TT))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_VALID) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_APPLIED_ROWS) THEN
  SUBGOAL_THEN
   `rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) I
      (ring_0 (rh_bose_signals r TT)) = ring_0 (rh_bose_signals r TT)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_SIGNAL_RENAME_ID; rh_bose_signals; RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:rh_mask`; `TT:(A)rh_bose`;
                 `rh_bose_add_taps TT (rh_mask_i M) (rh_mask_head M)
                    (\i:idx. rh_signal_var (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (y:idx))`;
                 `I:idx->idx`; `ring_0 (rh_bose_signals (r:A ring) TT)`;
                 `I:idx->idx`] RH_MASK_APPLIED_RENAME) THEN
  ASM_SIMP_TAC[RING_0; I_O_ID; rh_bose_signals; RH_SIGNAL_VAR; RH_BOSE_EMBEDS_ADD_TAPS;
    RH_BOSE_ADD_TAPS] THEN
  REWRITE_TAC[rh_mask_applied; rh_mask_tap; rh_mask_tap_loc; rh_mask_tap_sig;
              RH_MASK_SHARE_NONE; RH_BOSE_INSERTION_PROOF_COMPLETE_ACCESS;
              RH_BOSE_INSERTION_PROOF_ADD_PROJ] THEN
  REWRITE_TAC[RH_BOSE_INSERTION_EXT_FORALL_IXSUM;
              RH_BOSE_INSERTION_EXT_FORALL_IXSIGMA; TR_BASIC_IXCASE;
              TR_BASIC_IXPAIR; I_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  REPEAT GEN_TAC THEN
  ASM_SMT_TAC[TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE; RH_BOSE_TAPS_ADD_TAPS]);;

(* ------------------------------------------------------------------------- *)
(* Mask lower bound.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_INSERTION_PROOF_ADD_TAPS_RINGS = prove
 (`(!(r:A ring) TT J b z.
        rh_bose_signals r (rh_bose_add_taps TT J b z) = rh_bose_signals r TT) /\
   (!(k:B ring) (TT:(A)rh_bose) J b z.
        rh_bose_weights k (rh_bose_add_taps TT J b z) = rh_bose_weights k TT)`,
  REWRITE_TAC[rh_bose_signals; rh_bose_weights; RH_BOSE_INSERTION_PROOF_ADD_PROJ]);;

let RH_BOSE_INSERTION_PROOF_DUMMY_LE = prove
 (`!(r:A ring) (k:B ring) pr t l M TT.
        rh_bose_insertion_setup r k pr t /\ rh_mask_valid M /\
        rh_bose r TT /\ rh_bose_l TT = {ixunit} /\ FINITE (rh_bose_x TT) /\
        rh_mask_applied r M TT I (ring_0 (rh_bose_signals r TT)) /\
        (!y. y IN rh_mask_y M /\ ~MEM y l
             ==> rh_pl_le (rh_mask_head_profile M) (rh_mask_side_profile M y))
        ==> lib_ereal_le (lib_ereal (rh_mask_dummy M t))
              (rh_bose_press k TT pr t (ring_1 (rh_bose_weights k TT)))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MEM] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_VALID) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_APPLIED_ROWS) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_EXT_SETUP_LAW) THEN
    SUBGOAL_THEN
     `rh_mask_dummy M t = rh_bose_integral t (rh_bose_insertion_setup_side M)`
    SUBST1_TAC THENL
     [REWRITE_TAC[rh_mask_dummy] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      ASM_SMT_TAC[RH_MASK_DUMMY_PROFILE_APPLY; rh_bose_insertion_setup_side;
        RH_BOSE_INSERTION_PROOF_LE_PROFILE; rh_pl_le];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RH_BOSE_INSERTION_PROOF_SIDE_FORMULA;
      rh_bose_insertion_setup_cost] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
      `rh_bose_model (r:A ring) (rh_mask_y M) (rh_mask_row M)
         (ixsigma (rh_mask_y M) (\y. ixoption (rh_mask_j M y)))
         (\q. rh_mask_side_facet M (ixfst q) (ixsnd q))
         (\q. rh_bose_insertion_coord r (ixfst q))`;
      `TT:(A)rh_bose`; `I:idx->idx`] RH_BOSE_LAW_AT_PRESS_MONO_ONE) THEN
    REWRITE_TAC[RH_BOSE_INSERTION_EXT_MODEL_WEIGHTS] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RH_BOSE_MODEL; RH_BOSE_INSERTION_EXT_MODEL_ACCESS; FINITE_SING;
      TR_BASIC_FINITE_IXSIGMA] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `rh_mask_y M`; `rh_mask_row M`;
      `ixsigma (rh_mask_y M) (\y. ixoption (rh_mask_j M y))`;
      `\q. rh_mask_side_facet M (ixfst q) (ixsnd q)`;
      `\q. rh_bose_insertion_coord (r:A ring) (ixfst q)`;
      `TT:(A)rh_bose`; `I:idx->idx`] RH_BOSE_INSERTION_MODEL_EMBEDS_IFF) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[I_THM; rh_bose_insertion_coord; TR_BASIC_FINITE_IXSIGMA] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      DISCH_THEN SUBST1_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[rh_mask_applied]; ALL_TAC] THEN
    REWRITE_TAC[RH_BOSE_INSERTION_EXT_FORALL_IXSIGMA; TR_BASIC_IXPAIR; I_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `{ixunit}`; `rh_bose_x (TT:(A)rh_bose)`;
                   `rh_mask_y M`; `a:idx`;
                   `\y:idx. rh_signal_var (r:A ring) {ixunit} y`]
      RH_BOSE_INSERTION_LIN_COORD) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RH_SIGNAL_VAR];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[RH_MASK_APPLIED_SIDE_FACET; I_THM];
    ALL_TAC] THEN
  REWRITE_TAC[MEM; DE_MORGAN_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_VALID) THEN
  ASM_CASES_TAC `(h:idx) IN rh_mask_y M` THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_APPLIED_ROWS) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:rh_mask`; `TT:(A)rh_bose`; `h:idx`]
    RH_BOSE_INSERTION_PROOF_APPLIED_COMPLETE) THEN
  ASM_SIMP_TAC[rh_bose_signals] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:rh_mask`; `TT:(A)rh_bose`; `h:idx`]
    RH_BOSE_INSERTION_PROOF_READ_REACH) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`rh_bose_insertion_setup_complete M h`;
    `rh_bose_add_taps TT (rh_mask_i M) (rh_mask_head M)
       (\i:idx. rh_signal_var (r:A ring) {ixunit} (h:idx))`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_INSERTION_PROOF_COMPLETE_VALID;
                 RH_BOSE_INSERTION_PROOF_ADD_PROJ;
                 RH_BOSE_INSERTION_PROOF_COMPLETE_ACCESS;
                 RH_BOSE_INSERTION_PROOF_COMPLETE_HEAD; rh_bose_signals] THEN
    ASM_SMT_TAC[rh_pl_le; RH_BOSE_INSERTION_PROOF_COMPLETE_SIDE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_PROOF_COMPLETE_DUMMY;
               GSYM RH_BOSE_INSERTION_EXT_EREAL_ADD_COE;
               RH_BOSE_INSERTION_PROOF_ADD_TAPS_RINGS] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
    `TT:(A)rh_bose`; `ring_1 (rh_bose_weights (k:B ring) (TT:(A)rh_bose))`;
    `rh_mask_i M`; `rh_mask_head M`; `rh_signal_var (r:A ring) {ixunit} (h:idx)`;
    `rh_bose_insertion_setup_reach M h`] RH_BOSE_INSERTION_SETUP_TAPS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_1; FINITE_SING; RH_BOSE_INSERTION_PROOF_HEAD_ENV;
                 RH_BOSE_INSERTION_PROOF_REACH_ZERO; rh_bose_signals; RH_SIGNAL_VAR];
    REWRITE_TAC[RH_BOSE_INSERTION_PROOF_HEAD_ENV] THEN DISCH_TAC] THEN
  ASM_SMT_TAC[RH_BOSE_INSERTION_INS_EREAL_CANCEL; LIB_EREAL_LE_TRANS]);;

let rh_bose_insertion_setup_coeff = new_definition
 `rh_bose_insertion_setup_coeff (r:A ring) =
    ixcase (\i:idx y:idx. ring_neg r (ring_1 r))
           (\q. rh_bose_insertion_coord r (ixfst q))`;;

let RH_BOSE_INSERTION_PROOF_COEFF_IN = prove
 (`!(r:A ring) X Y i y.
        i IN ixsum X Y
        ==> rh_bose_insertion_setup_coeff r i y IN ring_carrier r`,
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_bose_insertion_setup_coeff; TR_BASIC_IXCASE;
                  rh_bose_insertion_coord] THEN
  ASM_SMT_TAC[RING_NEG; RING_1; RING_0]);;

let RH_BOSE_INSERTION_PROOF_LIN_NEG_ONE = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) (Ys:K->bool) z.
        FINITE Ys /\
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs))
        ==> rh_signal_lin r Ls Xs Ys (\y. ring_neg r (ring_1 r)) z =
            ring_neg (rh_signal_ring r Ls Xs)
              (ring_sum (rh_signal_ring r Ls Xs) Ys z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_signal_lin (r:A ring) (Ls:L->bool) (Xs:X->bool) (Ys:K->bool)
      (\y. ring_neg r (ring_1 r)) z =
    rh_signal_lin r Ls Xs Ys
      (\u. ring_sub r (if u IN {} then ring_1 r else ring_0 r)
                      (if u IN Ys then ring_1 r else ring_0 r)) z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_EXT_LIN_CONG THEN
    SIMP_TAC[NOT_IN_EMPTY; RING_SUB_LZERO; RING_1];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_INSERTION_PATH_LIN_SUB o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0; RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_PATH_LIN_COEFF; EMPTY_SUBSET; SUBSET_REFL] THEN
  ASM_SMT_TAC[RING_SUM_CLAUSES; RING_SUB_LZERO; RING_SUM]);;

let RH_BOSE_INSERTION_PROOF_ADD_TAPS_CONG = prove
 (`!(TT:(A)rh_bose) J b z z'.
        (!j. j IN J ==> z j = z' j)
        ==> rh_bose_add_taps TT J b z = rh_bose_add_taps TT J b z'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_add_taps] THEN
  AP_TERM_TAC THEN
  ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION; TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE]);;

let RH_BOSE_INSERTION_PROOF_MODEL_APPLIED = prove
 (`!(r:A ring) M.
        rh_mask_valid M
        ==> rh_mask_applied r M
              (rh_bose_model r (rh_mask_y M) (rh_mask_row M) (rh_mask_tap M)
                 (rh_mask_tap_loc M) (rh_bose_insertion_setup_coeff r))
              I (ring_0 (rh_bose_signals r
                   (rh_bose_model r (rh_mask_y M) (rh_mask_row M) (rh_mask_tap M)
                      (rh_mask_tap_loc M) (rh_bose_insertion_setup_coeff r))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_VALID) THEN
  SIMP_TAC[rh_mask_applied; RH_BOSE_INSERTION_EXT_MODEL_ACCESS;
    RH_BOSE_INSERTION_EXT_MODEL_SIGNALS; I_THM; RESTRICTION] THEN X_GEN_TAC `i:idx` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_mask_y M`; `rh_mask_row M`; `rh_mask_tap M`;
                 `rh_mask_tap_loc M`; `rh_bose_insertion_setup_coeff (r:A ring)`;
                 `i:idx`] RH_BOSE_INSERTION_MODEL_TAPS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `i IN rh_mask_tap M` THEN
  REWRITE_TAC[rh_mask_tap; TR_BASIC_IN_IXSUM; TR_BASIC_IN_IXSIGMA] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[rh_mask_tap_sig; TR_BASIC_IXCASE; RH_MASK_SHARE_NONE;
    rh_bose_insertion_setup_coeff; TR_BASIC_IXPAIR; I_THM;
    RH_BOSE_INSERTION_PROOF_LIN_NEG_ONE; RH_SIGNAL_VAR; ETA_AX; RING_SUB_LZERO; RING_SUM;
    RH_BOSE_INSERTION_LIN_COORD]);;

let RH_BOSE_INSERTION_PROOF_MASK_AFFINE = prove
 (`!(r:A ring) TT M z.
        rh_bose r TT /\ rh_mask_valid M /\
        z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_bose_mask r TT M z =
            rh_bose_add_taps
              (rh_bose_add_rows r TT (rh_mask_y M) (rh_mask_row M))
              (rh_mask_tap M) (rh_mask_tap_loc M)
              (\i. ring_add
                     (rh_signal_ring r (rh_bose_l TT)
                        (ixsum (rh_bose_x TT) (rh_mask_y M)))
                     (rh_signal_lin r (rh_bose_l TT)
                        (ixsum (rh_bose_x TT) (rh_mask_y M)) (rh_mask_y M)
                        (rh_bose_insertion_setup_coeff r i)
                        (\y. rh_signal_var r (rh_bose_l TT) (ixinr y)))
                     (rh_signal_rename r (rh_bose_l TT) ixinl
                        (ixcase (\i. z) (\q. ring_0 (rh_bose_signals r TT)) i)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_VALID) THEN
  SUBGOAL_THEN
   `ring_homomorphism
      (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (rh_bose_x TT),
       rh_signal_ring r (rh_bose_l TT) (ixsum (rh_bose_x TT) (rh_mask_y M)))
      (rh_signal_rename r (rh_bose_l TT) ixinl)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_SIGNAL_RENAME THEN REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl z IN
    ring_carrier (rh_signal_ring r (rh_bose_l TT)
                    (ixsum (rh_bose_x TT) (rh_mask_y M)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; rh_bose_signals];
    ALL_TAC] THEN
  REWRITE_TAC[rh_bose_mask] THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_PROOF_ADD_TAPS_CONG THEN
  REWRITE_TAC[rh_mask_tap; TR_BASIC_IN_IXSUM; TR_BASIC_IN_IXSIGMA] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_mask_tap_sig; TR_BASIC_IXCASE; RH_MASK_SHARE_NONE;
                  rh_bose_insertion_setup_coeff; TR_BASIC_IXPAIR] THENL
   [ASM_SIMP_TAC[RH_BOSE_INSERTION_PROOF_LIN_NEG_ONE; RH_SIGNAL_VAR;
      TR_BASIC_IXINL_IN_IXSUM; RING_SUM; RING_RULE `ring_sub r (x:A) y = ring_add r
      (ring_neg r y) x`];
    ASM_SMT_TAC[RH_BOSE_INSERTION_LIN_COORD; RH_SIGNAL_VAR; TR_BASIC_IXINL_IN_IXSUM;
      rh_bose_signals; RING_HOMOMORPHISM_0; RING_ADD_RZERO]]);;

let RH_BOSE_INSERTION_PROOF_LOWER = prove
 (`!(r:A ring) (k:B ring) pr t TT w M z.
        rh_bose_insertion_setup r k pr t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\ rh_mask_valid M /\
        z IN ring_carrier (rh_bose_signals r TT)
        ==> lib_ereal_le
              (lib_ereal_add (rh_bose_press k TT pr t w)
                             (lib_ereal (rh_mask_dummy M t)))
              (rh_bose_press k (rh_bose_mask r TT M z) pr t
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_INSERTION_PROOF_VALID) THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_PROOF_MASK_AFFINE] THEN
  TRANS_TAC LIB_EREAL_LE_TRANS `lib_ereal_add (rh_bose_press (k:B ring) (TT:(A)rh_bose) pr t
    w) (rh_bose_press k (rh_bose_model (r:A ring) (rh_mask_y M) (rh_mask_row M) (rh_mask_tap
    M) (rh_mask_tap_loc M) (rh_bose_insertion_setup_coeff r)) pr t (ring_1
    (rh_bose_weight_ring k {ixunit} (rh_mask_y M))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LIB_EREAL_LE_ADD2 THEN REWRITE_TAC[LIB_EREAL_LE_REFL] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
      `list_of_set (rh_mask_y M)`; `M:rh_mask`;
      `rh_bose_model (r:A ring) (rh_mask_y M) (rh_mask_row M) (rh_mask_tap M)
         (rh_mask_tap_loc M) (rh_bose_insertion_setup_coeff r)`]
      RH_BOSE_INSERTION_PROOF_DUMMY_LE) THEN
    ASM_SMT_TAC[RH_BOSE_INSERTION_EXT_MODEL_WEIGHTS; RH_BOSE_MODEL;
      RH_BOSE_INSERTION_EXT_MODEL_ACCESS; RH_BOSE_INSERTION_PROOF_MODEL_APPLIED;
      MEM_LIST_OF_SET; rh_mask_tap; TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXSIGMA];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_BOSE_LAW_AT_AFFINE_FIELD o
              CONJUNCT2 o CONJUNCT2 o MATCH_MP RH_BOSE_INSERTION_EXT_SETUP_LAW) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`TT:(A)rh_bose`; `rh_mask_y M`; `rh_mask_row M`; `rh_mask_tap M`;
    `rh_mask_tap_loc M`; `rh_bose_insertion_setup_coeff (r:A ring)`;
    `ixcase (\i:idx. (z:idx->(idx->num)->A))
            (\q. ring_0 (rh_bose_signals (r:A ring) TT))`;
    `w:idx->(idx->num)->B`]) THEN
  ASM_SMT_TAC[rh_mask_tap; RH_BOSE_INSERTION_PROOF_COEFF_IN; TR_BASIC_IN_IXSUM;
    TR_BASIC_IXCASE; RING_0; TR_BASIC_FINITE_IXSUM; TR_BASIC_FINITE_IXSIGMA]);;

let RH_BOSE_INSERTION_PROOF_TAP = prove
 (`!(r:A ring) (k:B ring) pr t TT w a z g.
        rh_bose_insertion_setup r k pr t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        z IN ring_carrier (rh_bose_signals r TT) /\ rh_bose_read r TT z g /\
        rh_pair_b a < rh_pl_fun g (vec 0)
        ==> lib_ereal_le
              (rh_bose_press k (rh_bose_add_tap TT a z) pr t w)
              (lib_ereal_add (rh_bose_press k TT pr t w)
                 (lib_ereal
                    (rh_bose_integral t
                       (\x. max (rh_pair_eval a x - rh_pl_fun g x) (&0)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
    `TT:(A)rh_bose`; `w:idx->(idx->num)->B`; `{ixunit}`;
    `\j:idx. (a:real^(2,1)finite_sum)`; `z:idx->(idx->num)->A`; `g:pl`]
    RH_BOSE_INSERTION_SETUP_TAPS) THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_ENV_CONST; FINITE_SING; NOT_INSERT_EMPTY;
               RH_PAIR_PL_APPLY; RH_PAIR_APPLY_ZERO; rh_bose_add_tap]);;

(* ------------------------------------------------------------------------- *)
(* The mask theorem from the Bose law.                                       *)
(* ------------------------------------------------------------------------- *)

let RH_MASK_LAW = prove
 (`(!(r:A ring) (k:B ring) pr t TT w M z.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\ rh_mask_valid M /\
        z IN ring_carrier (rh_bose_signals r TT)
        ==> lib_ereal_le
              (lib_ereal_add (rh_bose_press k TT pr t w)
                             (lib_ereal (rh_mask_dummy M t)))
              (rh_bose_press k (rh_bose_mask r TT M z) pr t
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))) /\
    (!(r:A ring) (k:B ring) pr t TT w M z g.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\ rh_mask_valid M /\
        z IN ring_carrier (rh_bose_signals r TT) /\ rh_bose_read r TT z g /\
        rh_pl_fun (rh_mask_profile M) (vec 0) < rh_pl_fun g (vec 0)
        ==> lib_ereal_le
              (rh_bose_press k (rh_bose_mask r TT M z) pr t
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))
              (lib_ereal_add
                 (lib_ereal_add (rh_bose_press k TT pr t w)
                                (lib_ereal (rh_mask_dummy M t)))
                 (lib_ereal
                    (rh_bose_integral t
                       (\x. max (rh_pl_fun (rh_mask_profile M) x -
                                 rh_pl_fun g x) (&0)))))) /\
    (!(r:A ring) (k:B ring) pr t TT w a z g.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        z IN ring_carrier (rh_bose_signals r TT) /\ rh_bose_read r TT z g /\
        rh_pair_b a < rh_pl_fun g (vec 0)
        ==> lib_ereal_le
              (rh_bose_press k (rh_bose_add_tap TT a z) pr t w)
              (lib_ereal_add (rh_bose_press k TT pr t w)
                 (lib_ereal
                    (rh_bose_integral t
                       (\x. max (rh_pair_eval a x - rh_pl_fun g x) (&0))))))`,
  REPEAT CONJ_TAC THEN
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_INSERTION_PROOF_LOWER; RH_BOSE_INSERTION_PROOF_SETUP_OF_LAW];
    ASM_SIMP_TAC[RH_BOSE_INSERTION_PROOF_UPPER; RH_BOSE_INSERTION_PROOF_SETUP_OF_LAW];
    MATCH_MP_TAC RH_BOSE_INSERTION_PROOF_TAP THEN EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[RH_BOSE_INSERTION_PROOF_SETUP_OF_LAW]]);;
