(* ========================================================================= *)
(* The abstract insertion bound (RH_BOSE_INSERTION_SETUP_COST_INSERTION).    *)
(* Adding to a full regular model a family of taps of one form Bm (keeping   *)
(* regularity) costs at most the Bose integral of the excess of their        *)
(* envelope over g, when after extrusion by a list of shifts the model taps  *)
(* Bm along a family v with a top tap whose envelope majorizes g plus the    *)
(* hinge sum. Transferred to actual systems whose taps meet all requests of  *)
(* the model (RH_BOSE_INSERTION_SETUP_INSERTION).                            *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_proof_scalar.ml).                           *)
(*  - Both theorems have as hypotheses the setup (data pr, t), the model     *)
(*    rows Ys, taps Is, the added taps Js (not empty) and the index set Ds   *)
(*    of the family v, all FINITE sets of idx (that Ds is not empty follows  *)
(*    from the top tap and is omitted), and the form coefficients Am i y     *)
(*    and Bm y in the carrier of r.                                          *)
(*  - The forms of the old and the added taps together are                   *)
(*    ixcase Am (\j. Bm): the form of every added tap is Bm. The sum of g    *)
(*    and the hinge sum is rh_pl_add g (rh_hinges l), the order of PL        *)
(*    functions is rh_pl_le, the value of the envelope of b at 0 is          *)
(*    rh_pl_fun (rh_bose_insertion_env Js b) (vec 0).                        *)
(*  - The form Bm as a signal of the model is                                *)
(*    rh_signal_lin r {ixunit} Ys Ys Bm (rh_signal_var r {ixunit}); in the   *)
(*    system TT it is rh_signal_lin r (rh_bose_l TT) (rh_bose_x TT) Ys Bm z, *)
(*    with z y in the signal ring of TT.                                     *)
(*  - Auxiliary lemmas: RH_BOSE_INSERTION_INS_EREAL_CANCEL (cancel a real in *)
(*    the extended reals), _INS_BOXED_LE (the bound after extrusion by the   *)
(*    list).                                                                 *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 5 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_proof_scalar.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The insertion bound for models.                                           *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_INSERTION_INS_EREAL_CANCEL = prove
 (`!u y c. lib_ereal_le (lib_ereal_add u (lib_ereal c))
                        (lib_ereal_add y (lib_ereal c))
           ==> lib_ereal_le u y`,
  REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_add; LIB_EREAL_LE] THEN REAL_ARITH_TAC);;

let RH_BOSE_INSERTION_INS_BOXED_LE = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am Bm Js b g l
    (Ds:idx->bool) v c.
        rh_bose_insertion_setup r k pr t /\
        FINITE Ys /\ FINITE Is /\ FINITE Js /\ ~(Js = {}) /\ FINITE Ds /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        (!y. y IN Ys ==> Bm y IN ring_carrier r) /\
        rh_pl_fun (rh_bose_insertion_env Js b) (vec 0) < rh_pl_fun g (vec 0) /\
        (!d. MEM d l ==> rh_pair_b d < &0) /\
        rh_bose_insertion_top_tap Ds v c /\
        rh_pl_le (rh_pl_add g (rh_hinges l)) (rh_bose_insertion_env Ds v) /\
        (!i. i IN Ds
             ==> rh_bose_taps r
                   (rh_bose_model r Ys rw (rh_bose_insertion_box_index Is l)
                      (rh_bose_insertion_boxed a) (\ix. Am (ixfst ix)))
                   (rh_signal_lin r {ixunit} Ys Ys Bm (rh_signal_var r {ixunit}))
                   (v i))
        ==> lib_ereal_le
              (rh_bose_insertion_setup_cost r k pr t Ys rw
                 (rh_bose_insertion_box_index (ixsum Is Js) l)
                 (rh_bose_insertion_boxed (ixcase a b))
                 (\ix. ixcase Am (\j. Bm) (ixfst ix)))
              (lib_ereal_add
                 (rh_bose_insertion_setup_cost r k pr t Ys rw
                    (rh_bose_insertion_box_index Is l)
                    (rh_bose_insertion_boxed a) (\ix. Am (ixfst ix)))
                 (lib_ereal
                    (rh_bose_integral t
                       (\p. max (rh_pl_fun (rh_bose_insertion_env Js b) p -
                                 rh_pl_fun g p) (&0)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_pl_fun (rh_bose_insertion_env (rh_bose_insertion_box_index Js l)
                 (rh_bose_insertion_boxed (b:idx->real^(2,1)finite_sum))) (vec 0) <
    rh_pl_fun (rh_bose_insertion_env (Ds:idx->bool) v) (vec 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_INSERTION_ENV_BOXED; RH_PL_ADD_APPLY; rh_pl_le];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_pl_fun (rh_bose_insertion_env (Ds:idx->bool) v) (vec 0) = rh_pair_b c`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_INSERTION_TOP_TAP_NEAR; NORM_0; RH_PL_SUB_APPLY; RH_PAIR_PL_APPLY;
     RH_PAIR_APPLY_ZERO];
    ALL_TAC] THEN
  TRANS_TAC LIB_EREAL_LE_TRANS `rh_bose_insertion_setup_cost (r:A ring) (k:B ring) pr t Ys rw
    (ixsum (rh_bose_insertion_box_index Is l) (rh_bose_insertion_box_index Js l)) (ixcase
    (rh_bose_insertion_boxed a) (rh_bose_insertion_boxed b)) (ixcase (\ix. (Am:idx->idx->A) (ixfst
    ix)) (\j. Bm))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_SETUP_COST_MONO_REINDEX THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; RH_BOSE_INSERTION_BOX_INDEX_FINITE] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RH_BOSE_INSERTION_BOX_TYPING THEN
      MATCH_MP_TAC RH_BOSE_INSERTION_EXT_IXCASE_TYPING THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RH_BOSE_INSERTION_EXT_IXCASE_TYPING THEN BETA_TAC THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RH_BOSE_INSERTION_BOX_TYPING THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RH_BOSE_INSERTION_BOX_INDEX; LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`ix:idx`; `i:idx`; `x:real^(2,1)finite_sum`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[RH_BOSE_INSERTION_BOXED_APPLY; TR_BASIC_IXPAIR] THEN
      UNDISCH_TAC `i IN ixsum Is Js` THEN REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[TR_BASIC_IXCASE] THENL
       [EXISTS_TAC `ixinl (ixpair x' (rh_bose_insertion_pair_code x)):idx`;
        EXISTS_TAC `ixinr (ixpair y (rh_bose_insertion_pair_code x)):idx`] THEN
      REWRITE_TAC[RH_BOSE_INSERTION_BOX_INDEX; TR_BASIC_IXCASE;
                  RH_BOSE_INSERTION_BOXED_APPLY; TR_BASIC_IXPAIR] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[rh_bose_insertion_setup_cost; GSYM RH_BOSE_MODEL_ADD_TAPS] THEN
  TRANS_TAC LIB_EREAL_LE_TRANS `lib_ereal_add (rh_bose_press (k:B ring) (rh_bose_model (r:A ring)
    Ys rw (rh_bose_insertion_box_index Is l) (rh_bose_insertion_boxed a) (\ix. (Am:idx->idx->A)
    (ixfst ix))) pr t (ring_1 (rh_bose_weight_ring k {ixunit} (Ys:idx->bool)))) (lib_ereal
    (rh_bose_integral t (\p. max (rh_pl_fun (rh_bose_insertion_env (rh_bose_insertion_box_index Js
    l) (rh_bose_insertion_boxed b)) p - rh_pl_fun (rh_bose_insertion_env (Ds:idx->bool) v) p)
    (&0))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_SETUP_LE_ADD_EXCESS THEN MAP_EVERY EXISTS_TAC [`r:A ring`;
      `c:real^(2,1)finite_sum`] THEN ASM_SIMP_TAC[RH_BOSE_INSERTION_EXT_MODEL_ACCESS;
      RH_BOSE_INSERTION_EXT_MODEL_WEIGHTS; RH_BOSE_INSERTION_EXT_MODEL_SIGNALS; RH_SIGNAL_LIN;
      RING_1; FINITE_SING; RH_BOSE_MODEL; RH_BOSE_INSERTION_BOX_INDEX_FINITE;
      RH_BOSE_INSERTION_SC_BOX_INDEX_NONEMPTY] THEN
    REWRITE_TAC[RH_BOSE_INSERTION_BOX_INDEX; LEFT_IMP_EXISTS_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RH_BOSE_INSERTION_BOXED_APPLY;
      rh_bose_insertion_below] THEN DISJ2_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (can (find_term ((=)
      `rh_pair_b (c:real^(2,1)finite_sum)`)) o concl)) THEN
    TRANS_TAC REAL_LET_TRANS `rh_pl_fun (rh_bose_insertion_env (rh_bose_insertion_box_index Js l)
      (rh_bose_insertion_boxed (b:idx->real^(2,1)finite_sum))) (vec 0)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`rh_bose_insertion_box_index Js (l:(real^(2,1)finite_sum)list)`;
      `rh_bose_insertion_boxed (b:idx->real^(2,1)finite_sum)`;
      `ixpair i (rh_bose_insertion_pair_code x)`] RH_BOSE_INSERTION_LE_ENV) THEN
    ASM_SIMP_TAC[RH_BOSE_INSERTION_BOX_INDEX_FINITE; RH_BOSE_INSERTION_BOXED_APPLY] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RH_BOSE_INSERTION_BOX_INDEX];
      REWRITE_TAC[rh_pl_le; RH_PAIR_PL_APPLY] THEN
      DISCH_THEN(MP_TAC o SPEC `vec 0:real^2`) THEN
      REWRITE_TAC[RH_PAIR_APPLY_ZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC LIB_EREAL_LE_ADD2 THEN REWRITE_TAC[LIB_EREAL_LE_REFL; LIB_EREAL_LE] THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_EXT_INTEGRAL_MONO THEN
  ASM_SIMP_TAC[RH_PL_INTEGRABLE_EXCESS] THEN ASM_SMT_TAC[RH_BOSE_INSERTION_ENV_BOXED;
    RH_PL_ADD_APPLY; rh_pl_le]);;

let RH_BOSE_INSERTION_SETUP_COST_INSERTION = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am Bm Js b g l
    (Ds:idx->bool) v c.
        rh_bose_insertion_setup r k pr t /\
        FINITE Ys /\ FINITE Is /\ FINITE Js /\ ~(Js = {}) /\ FINITE Ds /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        (!y. y IN Ys ==> Bm y IN ring_carrier r) /\
        rh_bose_insertion_regular r Ys rw Is a Am /\
        rh_bose_insertion_full r Ys rw Is a Am /\
        rh_bose_insertion_regular r Ys rw Js b (\j. Bm) /\
        rh_pl_fun (rh_bose_insertion_env Js b) (vec 0) < rh_pl_fun g (vec 0) /\
        (!d. MEM d l ==> rh_pair_b d < &0) /\
        rh_bose_insertion_top_tap Ds v c /\
        rh_pl_le (rh_pl_add g (rh_hinges l)) (rh_bose_insertion_env Ds v) /\
        (!i. i IN Ds
             ==> rh_bose_taps r
                   (rh_bose_model r Ys rw (rh_bose_insertion_box_index Is l)
                      (rh_bose_insertion_boxed a) (\ix. Am (ixfst ix)))
                   (rh_signal_lin r {ixunit} Ys Ys Bm (rh_signal_var r {ixunit}))
                   (v i))
        ==> lib_ereal_le
              (rh_bose_insertion_setup_cost r k pr t Ys rw (ixsum Is Js)
                 (ixcase a b) (ixcase Am (\j. Bm)))
              (lib_ereal_add
                 (rh_bose_insertion_setup_cost r k pr t Ys rw Is a Am)
                 (lib_ereal
                    (rh_bose_integral t
                       (\p. max (rh_pl_fun (rh_bose_insertion_env Js b) p -
                                 rh_pl_fun g p) (&0)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i y. i IN ixsum Is Js /\ y IN Ys
                      ==> ixcase (Am:idx->idx->A) (\j. Bm) i y IN ring_carrier r`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_EXT_IXCASE_TYPING THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_bose_insertion_full (r:A ring) Ys rw (ixsum Is Js) (ixcase a b)
                  (ixcase Am (\j. Bm))` ASSUME_TAC THENL
   [UNDISCH_TAC `rh_bose_insertion_full (r:A ring) Ys rw Is a Am` THEN
    REWRITE_TAC[rh_bose_insertion_full] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `y:idx` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:idx` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ixinl i:idx` THEN
    ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_BOSE_INSERTION_INS_BOXED_LE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
    `Ys:idx->bool`; `rw:idx->real^(2,1)finite_sum`; `ixsum Is Js`;
    `ixcase (a:idx->real^(2,1)finite_sum) b`; `ixcase (Am:idx->idx->A) (\j. Bm)`;
    `l:(real^(2,1)finite_sum)list`] RH_BOSE_INSERTION_SETUP_COST_BOXED) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; RH_BOSE_INSERTION_REGULAR_JOIN] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_SETUP_COST_BOXED] THEN
  ASM_SMT_TAC[RH_BOSE_INSERTION_INS_EREAL_CANCEL; RH_BOSE_INSERTION_EXT_EREAL_ADD_AC]);;

(* ------------------------------------------------------------------------- *)
(* Transfer to systems.                                                      *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_INSERTION_SETUP_INSERTION = prove
 (`!(r:A ring) (k:B ring) pr t Ys rw Is a Am Bm Js b g l
    (Ds:idx->bool) v c TT z w.
        rh_bose_insertion_setup r k pr t /\
        FINITE Ys /\ FINITE Is /\ FINITE Js /\ ~(Js = {}) /\ FINITE Ds /\
        (!i y. i IN Is /\ y IN Ys ==> Am i y IN ring_carrier r) /\
        (!y. y IN Ys ==> Bm y IN ring_carrier r) /\
        rh_bose_insertion_regular r Ys rw Is a Am /\
        rh_bose_insertion_full r Ys rw Is a Am /\
        rh_bose_insertion_regular r Ys rw Js b (\j. Bm) /\
        rh_pl_fun (rh_bose_insertion_env Js b) (vec 0) < rh_pl_fun g (vec 0) /\
        (!d. MEM d l ==> rh_pair_b d < &0) /\
        rh_bose_insertion_top_tap Ds v c /\
        rh_pl_le (rh_pl_add g (rh_hinges l)) (rh_bose_insertion_env Ds v) /\
        (!i. i IN Ds
             ==> rh_bose_taps r
                   (rh_bose_model r Ys rw (rh_bose_insertion_box_index Is l)
                      (rh_bose_insertion_boxed a) (\ix. Am (ixfst ix)))
                   (rh_signal_lin r {ixunit} Ys Ys Bm (rh_signal_var r {ixunit}))
                   (v i)) /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        (!y. y IN Ys ==> z y IN ring_carrier (rh_bose_signals r TT)) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        (!y. y IN Ys ==> rh_bose_taps r TT (z y) (rw y)) /\
        (!i. i IN Is
             ==> rh_bose_taps r TT
                   (rh_signal_lin r (rh_bose_l TT) (rh_bose_x TT) Ys (Am i) z)
                   (a i))
        ==> lib_ereal_le
              (rh_bose_press k
                 (rh_bose_add_taps TT Js b
                    (\j. rh_signal_lin r (rh_bose_l TT) (rh_bose_x TT) Ys Bm z))
                 pr t w)
              (lib_ereal_add (rh_bose_press k TT pr t w)
                 (lib_ereal
                    (rh_bose_integral t
                       (\p. max (rh_pl_fun (rh_bose_insertion_env Js b) p -
                                 rh_pl_fun g p) (&0)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_INSERTION_SETUP_EXISTS_COST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c0:real`) THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_INS_EREAL_CANCEL THEN EXISTS_TAC `c0:real` THEN
  TRANS_TAC LIB_EREAL_LE_TRANS `lib_ereal_add (rh_bose_press (k:B ring) TT pr t w)
    (rh_bose_insertion_setup_cost (r:A ring) k pr t Ys rw (ixsum Is Js) (ixcase a b) (ixcase Am
    (\j. (Bm:idx->A))))` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RH_BOSE_INSERTION_SETUP_INCREMENT];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM LIB_EREAL_ADD_ASSOC] THEN
  MATCH_MP_TAC LIB_EREAL_LE_ADD2 THEN REWRITE_TAC[LIB_EREAL_LE_REFL] THEN
  ONCE_REWRITE_TAC[LIB_EREAL_ADD_SYM] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_SETUP_COST_INSERTION THEN
  ASM_SMT_TAC[]);;
