(* ========================================================================= *)
(* Local operations on taps. The pressure with a tap that holds a classical  *)
(* value, a row variable, a product or a sum is bounded by the pressure with *)
(* the taps needed to produce it (coefficient-level pull, copy and branch    *)
(* rules; addition branches by binomial expansion):                          *)
(* RH_BOSE_PRESS_ADD_TAP_C, _ADD_TAP_ROW, _ADD_TAP_MUL, _ADD_TAP_ADD.        *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_bridge.ml, RH/rh_pressure_bose_split.ml).   *)
(*  - The degrees of the system with one more tap, rh_bose_add_tap TT a z,   *)
(*    are rh_graded_degs (rh_bose_x TT) (ixsum (rh_bose_i TT) {ixunit});     *)
(*    rh_graded_split_tap takes such a degree to a degree of TT and the new  *)
(*    exponent (inverse rh_graded_split_tap_symm).                           *)
(*  - The relation of the seat on degrees is the relation of rh_bose_seat    *)
(*    on the codes rh_bose_deg_code (RH/rh_pressure_bose_bridge.ml).         *)
(*  - A classical value z is held as the signal rh_signal_c r (rh_bose_l TT) *)
(*    z, with z typed on the labels; that it is zero is z vanishing on the   *)
(*    labels; a pair is rh_pair_mk s a; the degree with the exponent n at    *)
(*    the row x alone (and no taps) is                                       *)
(*    ((\y. if y = x then n else 0),(\i. 0)).                                *)
(*  - The typing is explicit: valid system and pricing, FINITE labels and    *)
(*    rows, signals and weights in their rings.                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 28 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_bridge.ml";;
needs "RH/rh_pressure_bose_split.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Single-tap formulas.                                                      *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_GATES_FIELDS = prove
 (`!(r:A ring) (k:B ring) TT a z.
        rh_bose_l (rh_bose_add_tap TT a z) = rh_bose_l TT /\
        rh_bose_x (rh_bose_add_tap TT a z) = rh_bose_x TT /\
        rh_bose_label (rh_bose_add_tap TT a z) = rh_bose_label TT /\
        rh_bose_row (rh_bose_add_tap TT a z) = rh_bose_row TT /\
        rh_bose_i (rh_bose_add_tap TT a z) = ixsum (rh_bose_i TT) {ixunit} /\
        rh_bose_loc (rh_bose_add_tap TT a z) =
          RESTRICTION (ixsum (rh_bose_i TT) {ixunit})
                      (ixcase (rh_bose_loc TT) (\j. a)) /\
        rh_bose_signals r (rh_bose_add_tap TT a z) = rh_bose_signals r TT /\
        rh_bose_weights k (rh_bose_add_tap TT a z) = rh_bose_weights k TT /\
        rh_bose_degrees (rh_bose_add_tap TT a z) =
          rh_graded_degs (rh_bose_x TT) (ixsum (rh_bose_i TT) {ixunit})`,
  REWRITE_TAC[rh_bose_add_tap; rh_bose_add_taps; rh_bose_l; rh_bose_x;
              rh_bose_label; rh_bose_row; rh_bose_i; rh_bose_loc;
              rh_bose_signals; rh_bose_weights; rh_bose_degrees]);;

let RH_BOSE_GATES_SEAT_CODE = prove
 (`!(TT:(A)rh_bose) c.
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_i TT) /\
        c IN rh_view_carrier (rh_bose_seat TT)
        ==> rh_bose_deg_decode TT c IN rh_bose_degrees TT /\
            rh_bose_deg_code TT (rh_bose_deg_decode TT c) = c`,
  MESON_TAC[RH_BOSE_SEAT_CODE]);;

let RH_BOSE_GATES_SIGNAL_C_IN = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) z.
        (!l. l IN Ls ==> z l IN ring_carrier r)
        ==> rh_signal_c r Ls z IN ring_carrier (rh_signal_ring r Ls Xs)`,
  MATCH_ACCEPT_TAC RH_BOSE_SIGNAL_C_IN);;

let RH_BOSE_GATES_SPLIT = prove
 (`!(Xs:idx->bool) Is e.
        e IN rh_graded_degs Xs (ixsum Is {ixunit})
        ==> FST (rh_graded_split_tap e) IN rh_graded_degs Xs Is /\
            FST (FST (rh_graded_split_tap e)) = FST e /\
            rh_graded_split_tap_symm Is (rh_graded_split_tap e) = e /\
            SND e = rh_graded_sum_elim Is {ixunit}
                      (SND (FST (rh_graded_split_tap e)))
                      (\u. SND (rh_graded_split_tap e))`,
  ASM_SMT_TAC[RH_GRADED_SPLIT_TAP; rh_graded_split_tap_symm]);;

let RH_BOSE_GATES_SPLIT_SYMM = prove
 (`!(Xs:idx->bool) Is p.
        FST p IN rh_graded_degs Xs Is
        ==> rh_graded_split_tap_symm Is p IN rh_graded_degs Xs (ixsum Is {ixunit}) /\
            rh_graded_split_tap (rh_graded_split_tap_symm Is p) = p /\
            FST (rh_graded_split_tap_symm Is p) = FST (FST p)`,
  ASM_SMT_TAC[RH_GRADED_SPLIT_TAP; rh_graded_split_tap_symm]);;
let RH_BOSE_GATES_ENTRY = prove
 (`!(r:A ring) (k:B ring) TT
    (pr:pricing)
    w a z l e.
        rh_bose r TT /\ z IN ring_carrier (rh_bose_signals r TT) /\
        e IN rh_graded_degs (rh_bose_x TT) (ixsum (rh_bose_i TT) {ixunit})
        ==> rh_bose_entry r k (rh_bose_add_tap TT a z) pr w l e =
            poly_mul k (w l)
              (rh_bose_series pr l
                 (ring_mul (rh_bose_signals r TT)
                    (rh_bose_powers r TT (SND (FST (rh_graded_split_tap e))))
                    (ring_pow (rh_bose_signals r TT) z (SND (rh_graded_split_tap e)))))
              (FST e)`,
  ASM_SMT_TAC[RH_BOSE_GATES_SPLIT; rh_bose_entry; RH_BOSE_POWERS_ADD_TAP]);;
let RH_BOSE_GATES_POW_CONST = prove
 (`!(k:A ring) c n.
        c IN ring_carrier k
        ==> poly_pow k (poly_const k c:(V->num)->A) n = poly_const k (ring_pow k c n)`,
  MATCH_ACCEPT_TAC RH_BOSE_POLY_POW_CONST);;

let RH_BOSE_GATES_VAR_POW_MUL = prove
 (`!(k:A ring) (x:V) n Q.
        ring_powerseries k Q
        ==> poly_mul k (poly_pow k (poly_var k x) n) Q =
            \m. if n <= m x then Q (\y. m y - (if y = x then n else 0))
                else ring_0 k`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[POLY_POW; POLY_MUL_LID; LE_0; COND_ID; SUB_0; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[POLY_POW] THEN
  SUBGOAL_THEN
   `poly_mul k (poly_mul k (poly_var k (x:V)) (poly_pow k (poly_var k x) n))
               (Q:(V->num)->A) =
    poly_mul k (poly_var k x) (poly_mul k (poly_pow k (poly_var k x) n) Q)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[POLY_MUL_ASSOC; RING_POWERSERIES_VAR; RING_POWERSERIES_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_powerseries k (poly_mul k (poly_pow k (poly_var k (x:V)) n) (Q:(V->num)->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_POWERSERIES_MUL THEN ASM_SIMP_TAC[RING_POWERSERIES_POW; RING_POWERSERIES_VAR];
      ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP POWSER_VAR_MUL th]) THEN
  FIRST_X_ASSUM(let tm = `ring_powerseries k (Q:(V->num)->A)` in fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME tm)]) THEN
  REWRITE_TAC[FUN_EQ_THM; monomial_divides; monomial_div; monomial_var] THEN
  X_GEN_TAC `m:V->num` THEN
  SUBGOAL_THEN `(!i:V. (if i = x then 1 else 0) <= m i) <=> 1 <= m x`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MESON[] `(if a then (if b then (X:A) else Z) else Z) =
                       (if a /\ b then X else Z)`;
              ARITH_RULE `1 <= a /\ n <= a - 1 <=> SUC n <= a`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN ARITH_TAC);;

let RH_BOSE_GATES_MUL_SUM = prove
 (`!(k:A ring) (Xs:V->bool) W (s:J->bool) G m.
        ring_powerseries k W /\ FINITE s /\
        (!j. j IN s ==> G j IN ring_carrier (poly_ring k Xs))
        ==> poly_mul k W (ring_sum (poly_ring k Xs) s G) m =
            ring_sum k s (\j. poly_mul k W (G j) m)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_CLAUSES; POLY_RING; POWSER_MUL_0; poly_0; poly_const];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:J`; `s:J->bool`] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `G:J->(V->num)->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN X_GEN_TAC `m:V->num` THEN
  SUBGOAL_THEN `poly_mul k (W:(V->num)->A) (G (a:J)) m IN ring_carrier k`
  ASSUME_TAC THENL [REWRITE_TAC[poly_mul; RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sum (poly_ring k Xs) s (G:J->(V->num)->A) IN
                ring_carrier (poly_ring k (Xs:V->bool))`
  ASSUME_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; POLY_RING] THEN
  MP_TAC(ISPECL [`k:A ring`; `W:(V->num)->A`; `(G:J->(V->num)->A) a`;
                 `ring_sum (poly_ring k (Xs:V->bool)) s (G:J->(V->num)->A)`]
    POLY_ADD_LDISTRIB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
    RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING; IN_ELIM_THM]) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[poly_add]);;

let RH_BOSE_GATES_FORALL_IXSUM = prove
 (`!(Is:idx->bool) (P:idx->bool).
        (!i. i IN ixsum Is {ixunit} ==> P i) <=>
        (!j. j IN Is ==> P (ixinl j)) /\ P (ixinr ixunit)`,
  REWRITE_TAC[TR_BASIC_IN_IXSUM; IN_SING] THEN MESON_TAC[]);;

let RH_BOSE_GATES_MUL_CONST_ASSOC = prove
 (`!(k:A ring) W P c (m:V->num).
        ring_powerseries k W /\ ring_powerseries k P /\ c IN ring_carrier k
        ==> poly_mul k W (poly_mul k P (poly_const k c)) m =
            ring_mul k (poly_mul k W P m) c`,
  ASM_SMT_TAC[POLY_MUL_ASSOC; RING_POWERSERIES_CONST; POLY_MUL_SYM; POWSER_MUL_CONST;
    RING_POWERSERIES_MUL; RING_MUL_SYM; poly_mul; RING_SUM]);;

let RH_BOSE_GATES_MUL_VAR_ASSOC = prove
 (`!(k:A ring) W P (x:V) n m.
        ring_powerseries k W /\ ring_powerseries k P
        ==> poly_mul k W (poly_mul k P (poly_pow k (poly_var k x) n)) m =
            if n <= m x then poly_mul k W P (\y. m y - (if y = x then n else 0))
            else ring_0 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_mul k (W:(V->num)->A) (poly_mul k P (poly_pow k (poly_var k x) n)) =
    poly_mul k (poly_pow k (poly_var k x) n) (poly_mul k W P)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[POLY_MUL_ASSOC; POLY_MUL_SYM; RING_POWERSERIES_POW; RING_POWERSERIES_VAR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_GATES_VAR_POW_MUL; RING_POWERSERIES_MUL]);;
let RH_BOSE_GATES_ROW_REQ = prove
 (`!(Xs:idx->bool) Is x e.
        e IN rh_graded_degs Xs (ixsum Is {ixunit})
        ==> ((\y. FST e y - (if y = x then SND (rh_graded_split_tap e) else 0)),
             SND (FST (rh_graded_split_tap e))) IN rh_graded_degs Xs Is`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_GATES_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (K ALL_TAC)) THEN
  UNDISCH_TAC `(e:(idx->num)#(idx->num)) IN rh_graded_degs Xs (ixsum Is {ixunit})` THEN
  ASM_SIMP_TAC[rh_graded_degs; IN_ELIM_THM; SUB_0]);;

let RH_BOSE_GATES_MUL_LCONST = prove
 (`!(k:A ring) W R c (m:V->num).
        ring_powerseries k W /\ ring_powerseries k R /\ c IN ring_carrier k
        ==> poly_mul k W (poly_mul k (poly_const k c) R) m =
            ring_mul k (poly_mul k W R m) c`,
  ASM_SMT_TAC[POLY_MUL_SYM; RING_POWERSERIES_CONST; RH_BOSE_GATES_MUL_CONST_ASSOC]);;

let RH_BOSE_GATES_BINOM = prove
 (`!(S:A ring) P x y n.
        P IN ring_carrier S /\ x IN ring_carrier S /\ y IN ring_carrier S
        ==> ring_mul S P (ring_pow S (ring_add S x y) n) =
            ring_sum S (0..n)
              (\j. ring_mul S (ring_of_num S (binom(n,j)))
                     (ring_mul S (ring_mul S P (ring_pow S x j))
                                 (ring_pow S y (n - j))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_BINOMIAL_THEOREM] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_OF_NUM; RING_POW];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
  RING_TAC);;

let RH_BOSE_GATES_SERIES_SCALE = prove
 (`!(r:A ring) (k:B ring) (TT:(A)rh_bose)
    (pr:pricing) l c Q.
        rh_pricing r k pr /\ l IN rh_bose_l TT /\
        Q IN ring_carrier (rh_bose_signals r TT)
        ==> rh_bose_series pr l
              (ring_mul (rh_bose_signals r TT) (ring_of_num (rh_bose_signals r TT) c) Q) =
            poly_mul k (poly_const k (ring_of_num k c)) (rh_bose_series pr l Q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (rh_bose_signals r (TT:(A)rh_bose),poly_ring k (rh_bose_x TT))
                      (rh_bose_series
                         (pr:pricing)
                         (l:idx))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; RH_BOSE_GATES_SERIES_HOM];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_OF_NUM; RING_HOMOMORPHISM_RING_OF_NUM; POLY_RING;
    RING_OF_NUM_POLY_RING]);;
let RH_BOSE_GATES_BRANCH_SUM = prove
 (`!(r:A ring) (k:B ring) (TT:(A)rh_bose) (pr:pricing) W l P x y n (m:idx->num).
        rh_pricing r k pr /\ l IN rh_bose_l TT /\ ring_powerseries k W /\
        P IN ring_carrier (rh_bose_signals r TT) /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        y IN ring_carrier (rh_bose_signals r TT)
        ==> poly_mul k W
              (rh_bose_series pr l
                 (ring_mul (rh_bose_signals r TT) P
                    (ring_pow (rh_bose_signals r TT)
                       (ring_add (rh_bose_signals r TT) x y) n))) m =
            ring_sum k (:num)
              (\j. ring_mul k
                     (poly_mul k W
                        (rh_bose_series pr l
                           (ring_mul (rh_bose_signals r TT)
                              (ring_mul (rh_bose_signals r TT) P
                                 (ring_pow (rh_bose_signals r TT) x j))
                              (ring_pow (rh_bose_signals r TT) y (n - j)))) m)
                     (rh_pricing_map pr (ring_of_num r (binom(n,j)))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_BOSE_GATES_BINOM] THEN
  SUBGOAL_THEN
   `ring_homomorphism (rh_bose_signals r (TT:(A)rh_bose),poly_ring k (rh_bose_x TT))
                      (rh_bose_series (pr:pricing) (l:idx))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; RH_BOSE_GATES_SERIES_HOM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (r:A ring,k:B ring) (rh_pricing_map (pr:pricing))`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_pricing]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ring_mul (rh_bose_signals r TT)
          (ring_mul (rh_bose_signals r TT) P (ring_pow (rh_bose_signals r TT) x j))
          (ring_pow (rh_bose_signals r TT) y (n - j)) IN
        ring_carrier (rh_bose_signals (r:A ring) (TT:(A)rh_bose))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rh_bose_signals r (TT:(A)rh_bose)`;
                 `poly_ring (k:B ring) (rh_bose_x (TT:(A)rh_bose))`;
                 `rh_bose_series (pr:pricing) (l:idx):(idx->(idx->num)->A)->(idx->num)->B`]
    (INST_TYPE [`:num`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`\j. ring_mul (rh_bose_signals r TT)
          (ring_of_num (rh_bose_signals r TT) (binom (n,j)))
          (ring_mul (rh_bose_signals r TT)
             (ring_mul (rh_bose_signals r TT) P (ring_pow (rh_bose_signals r TT) x j))
             (ring_pow (rh_bose_signals (r:A ring) (TT:(A)rh_bose)) y (n - j)))`;
    `0..n`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_OF_NUM];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_BOSE_GATES_MUL_SUM o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_NUMSEG; o_THM; RING_HOMOMORPHISM_IN_CARRIER; RING_MUL; RING_OF_NUM];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (0..n)
      (\j. ring_mul k
             (poly_mul k W
                (rh_bose_series (pr:pricing) l
                   (ring_mul (rh_bose_signals r TT)
                      (ring_mul (rh_bose_signals r TT) P
                         (ring_pow (rh_bose_signals r TT) x j))
                      (ring_pow (rh_bose_signals r TT) y (n - j)))) m)
             (rh_pricing_map pr (ring_of_num r (binom(n,j)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[o_THM; RH_BOSE_GATES_SERIES_SCALE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; RH_BOSE_GATES_MUL_LCONST; RING_OF_NUM;
      RH_BOSE_GATES_SIGNAL_SERIES];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_NUMSEG; LE_0; NOT_LE] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BINOM_LT; RING_OF_NUM_0; RING_HOMOMORPHISM_0] THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN REWRITE_TAC[poly_mul; RING_SUM]]);;
let RH_BOSE_GATES_REQ2 = prove
 (`!(Xs:idx->bool) Is e j.
        e IN rh_graded_degs Xs (ixsum Is {ixunit})
        ==> rh_graded_split_tap_symm Is (FST (rh_graded_split_tap e),j) IN
              rh_graded_degs Xs (ixsum Is {ixunit}) /\
            rh_graded_split_tap
              (rh_graded_split_tap_symm Is (FST (rh_graded_split_tap e),j)) =
              (FST (rh_graded_split_tap e),j) /\
            SND (rh_graded_split_tap_symm Is (FST (rh_graded_split_tap e),j)) =
              rh_graded_sum_elim Is {ixunit}
                (SND (FST (rh_graded_split_tap e))) (\u. j) /\
            rh_graded_split_tap_symm (ixsum Is {ixunit})
              (rh_graded_split_tap_symm Is (FST (rh_graded_split_tap e),j),
               SND (rh_graded_split_tap e) - j) IN
              rh_graded_degs Xs (ixsum (ixsum Is {ixunit}) {ixunit}) /\
            rh_graded_split_tap
              (rh_graded_split_tap_symm (ixsum Is {ixunit})
                 (rh_graded_split_tap_symm Is (FST (rh_graded_split_tap e),j),
                  SND (rh_graded_split_tap e) - j)) =
              (rh_graded_split_tap_symm Is (FST (rh_graded_split_tap e),j),
               SND (rh_graded_split_tap e) - j) /\
            FST (rh_graded_split_tap_symm (ixsum Is {ixunit})
                   (rh_graded_split_tap_symm Is (FST (rh_graded_split_tap e),j),
                    SND (rh_graded_split_tap e) - j)) = FST e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_GATES_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`Xs:idx->bool`; `Is:idx->bool`;
                 `(FST (rh_graded_split_tap (e:(idx->num)#(idx->num))),(j:num))`]
    RH_BOSE_GATES_SPLIT_SYMM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Xs:idx->bool`; `ixsum Is {ixunit}`;
                 `(rh_graded_split_tap_symm Is
                     (FST (rh_graded_split_tap (e:(idx->num)#(idx->num))),(j:num)),
                   SND (rh_graded_split_tap e) - j)`]
    RH_BOSE_GATES_SPLIT_SYMM) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[rh_graded_split_tap_symm]);;

let RH_BOSE_SCORE_SPLIT = prove
 (`!(r:A ring) TT a z t d.
        rh_bose r TT /\
        d IN rh_graded_degs (rh_bose_x TT) (ixsum (rh_bose_i TT) {ixunit})
        ==> rh_bose_score (rh_bose_add_tap TT a z) t d =
            rh_bose_score TT t (FST (rh_graded_split_tap d)) +
            (&(SND (rh_graded_split_tap d)) * rh_pair_b a) / t`,
  ASM_SMT_TAC[RH_BOSE_GATES_SPLIT; RH_BOSE_SCORE_ADD_TAP]);;

let RH_BOSE_SEAT_ADD_TAP = prove
 (`!(r:A ring) TT a z s d e.
        rh_bose r TT /\ FINITE (rh_bose_x TT) /\
        d IN rh_graded_degs (rh_bose_x TT) (ixsum (rh_bose_i TT) {ixunit}) /\
        e IN rh_graded_degs (rh_bose_x TT) (ixsum (rh_bose_i TT) {ixunit})
        ==> (rh_view_rel (rh_bose_seat (rh_bose_add_tap TT a z)) s
               (rh_bose_deg_code (rh_bose_add_tap TT a z) d)
               (rh_bose_deg_code (rh_bose_add_tap TT a z) e) <=>
             rh_view_rel (rh_bose_seat TT) s
               (rh_bose_deg_code TT (FST (rh_graded_split_tap d)))
               (rh_bose_deg_code TT (FST (rh_graded_split_tap e))) /\
             (s = rh_pair_site a
              ==> SND (rh_graded_split_tap d) = SND (rh_graded_split_tap e)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose))` ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_bose]; ALL_TAC] THEN
  ASSUME_TAC(ISPECL [`r:A ring`; `r:A ring`] RH_BOSE_GATES_FIELDS) THEN
  MP_TAC(ISPECL [`rh_bose_x (TT:(A)rh_bose)`; `rh_bose_i (TT:(A)rh_bose)`;
                 `d:(idx->num)#(idx->num)`] RH_BOSE_GATES_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`rh_bose_x (TT:(A)rh_bose)`; `rh_bose_i (TT:(A)rh_bose)`;
                 `e:(idx->num)#(idx->num)`] RH_BOSE_GATES_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`rh_bose_add_tap (TT:(A)rh_bose) a z`; `s:real^2`;
                 `d:(idx->num)#(idx->num)`; `e:(idx->num)#(idx->num)`]
    RH_BOSE_SEAT_REL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; FINITE_SING]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`TT:(A)rh_bose`; `s:real^2`;
                 `FST (rh_graded_split_tap (d:(idx->num)#(idx->num)))`;
                 `FST (rh_graded_split_tap (e:(idx->num)#(idx->num)))`]
    RH_BOSE_SEAT_REL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[rh_bose_degrees] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RH_GRADED_SPLIT_TAP_TAP; RH_GRADED_SPLIT_TAP_NEW; IMP_CONJ;
    RH_BOSE_GATES_FORALL_IXSUM; RESTRICTION; TR_BASIC_IXCASE;
    CONJ_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Held values.                                                              *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_GATES_ROW_SEAT = prove
 (`!(r:A ring) TT zz x s d1 d2.
        rh_bose r TT /\ FINITE (rh_bose_x TT) /\ x IN rh_bose_x TT /\
        d1 IN rh_graded_degs (rh_bose_x TT) (ixsum (rh_bose_i TT) {ixunit}) /\
        d2 IN rh_graded_degs (rh_bose_x TT) (ixsum (rh_bose_i TT) {ixunit}) /\
        rh_view_rel (rh_bose_seat (rh_bose_add_tap TT (rh_bose_row TT x) zz)) s
          (rh_bose_deg_code (rh_bose_add_tap TT (rh_bose_row TT x) zz) d1)
          (rh_bose_deg_code (rh_bose_add_tap TT (rh_bose_row TT x) zz) d2)
        ==> rh_view_rel (rh_bose_seat TT) s
              (rh_bose_deg_code TT
                 ((\y. FST d1 y - (if y = x then SND (rh_graded_split_tap d1) else 0)),
                  SND (FST (rh_graded_split_tap d1))))
              (rh_bose_deg_code TT
                 ((\y. FST d2 y - (if y = x then SND (rh_graded_split_tap d2) else 0)),
                  SND (FST (rh_graded_split_tap d2)))) /\
            (s = rh_pair_site (rh_bose_row TT x)
             ==> SND (rh_graded_split_tap d1) = SND (rh_graded_split_tap d2) /\
                 FST d1 x = FST d2 x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose))` ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_bose]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `rh_bose_row (TT:(A)rh_bose) x`;
                 `zz:idx->(idx->num)->A`; `s:real^2`;
                 `d1:(idx->num)#(idx->num)`; `d2:(idx->num)#(idx->num)`]
    RH_BOSE_SEAT_ADD_TAP) THEN
  ASM_SIMP_TAC[RH_BOSE_GATES_SPLIT; RH_BOSE_SEAT_REL; rh_bose_degrees; RH_BOSE_GATES_ROW_REQ]);;
let RH_BOSE_GATES_ROW_SCORE = prove
 (`!(r:A ring) TT zz t x e.
        rh_bose r TT /\ FINITE (rh_bose_x TT) /\ x IN rh_bose_x TT /\
        e IN rh_graded_degs (rh_bose_x TT) (ixsum (rh_bose_i TT) {ixunit}) /\
        SND (rh_graded_split_tap e) <= FST e x
        ==> rh_bose_score (rh_bose_add_tap TT (rh_bose_row TT x) zz) t e =
            rh_bose_score TT t
              ((\y. FST e y - (if y = x then SND (rh_graded_split_tap e) else 0)),
               SND (FST (rh_graded_split_tap e)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose))` ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_bose]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_SCORE_SPLIT] THEN
  MP_TAC(ISPECL [`rh_bose_x (TT:(A)rh_bose)`; `rh_bose_i (TT:(A)rh_bose)`;
                 `e:(idx->num)#(idx->num)`] RH_BOSE_GATES_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  ASM_SIMP_TAC[RH_BOSE_SCORE_FINITE] THEN
  ABBREV_TAC `n = SND (rh_graded_split_tap (e:(idx->num)#(idx->num)))` THEN
  SUBGOAL_THEN
   `sum (rh_bose_x (TT:(A)rh_bose))
        (\y. &(FST (e:(idx->num)#(idx->num)) y - (if y = x then n else 0)) *
             rh_pair_b (rh_bose_row TT y)) =
    sum (rh_bose_x TT) (\y. &(FST e y) * rh_pair_b (rh_bose_row TT y)) -
    sum (rh_bose_x TT) (\y. if y = x then &n * rh_pair_b (rh_bose_row TT x) else &0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_SUB; SUM_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[SUM_DELTA] THEN ASM_SMT_TAC[]);;
let RH_BOSE_GATES_ADD_SEAT = prove
 (`!(r:A ring) TT a x y z s dT1 dT2 dU1 dU2.
        rh_bose r TT /\ FINITE (rh_bose_x TT) /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        dT1 IN rh_graded_degs (rh_bose_x TT) (ixsum (ixsum (rh_bose_i TT) {ixunit}) {ixunit}) /\
        dT2 IN rh_graded_degs (rh_bose_x TT) (ixsum (ixsum (rh_bose_i TT) {ixunit}) {ixunit}) /\
        dU1 IN rh_graded_degs (rh_bose_x TT) (ixsum (rh_bose_i TT) {ixunit}) /\
        dU2 IN rh_graded_degs (rh_bose_x TT) (ixsum (rh_bose_i TT) {ixunit}) /\
        rh_view_rel (rh_bose_seat (rh_bose_add_tap (rh_bose_add_tap (TT:(A)rh_bose) a (x:idx->(idx->num)->A)) a (y:idx->(idx->num)->A))) s
          (rh_bose_deg_code (rh_bose_add_tap (rh_bose_add_tap (TT:(A)rh_bose) a (x:idx->(idx->num)->A)) a (y:idx->(idx->num)->A)) dT1) (rh_bose_deg_code (rh_bose_add_tap (rh_bose_add_tap (TT:(A)rh_bose) a (x:idx->(idx->num)->A)) a (y:idx->(idx->num)->A)) dT2) /\
        rh_view_rel (rh_bose_seat (rh_bose_add_tap (TT:(A)rh_bose) a (z:idx->(idx->num)->A))) s
          (rh_bose_deg_code (rh_bose_add_tap (TT:(A)rh_bose) a (z:idx->(idx->num)->A)) dU1) (rh_bose_deg_code (rh_bose_add_tap (TT:(A)rh_bose) a (z:idx->(idx->num)->A)) dU2)
        ==> rh_view_rel (rh_bose_seat (rh_bose_add_tap (rh_bose_add_tap (TT:(A)rh_bose) a (x:idx->(idx->num)->A)) a (y:idx->(idx->num)->A))) s
              (rh_bose_deg_code (rh_bose_add_tap (rh_bose_add_tap (TT:(A)rh_bose) a (x:idx->(idx->num)->A)) a (y:idx->(idx->num)->A)) (rh_graded_split_tap_symm (ixsum (rh_bose_i (TT:(A)rh_bose)) {ixunit}) (rh_graded_split_tap_symm (rh_bose_i (TT:(A)rh_bose)) (FST (rh_graded_split_tap (dU1:(idx->num)#(idx->num))),SND (rh_graded_split_tap (FST (rh_graded_split_tap (dT1:(idx->num)#(idx->num)))))),SND (rh_graded_split_tap (dU1:(idx->num)#(idx->num))) - SND (rh_graded_split_tap (FST (rh_graded_split_tap (dT1:(idx->num)#(idx->num)))))))) (rh_bose_deg_code (rh_bose_add_tap (rh_bose_add_tap (TT:(A)rh_bose) a (x:idx->(idx->num)->A)) a (y:idx->(idx->num)->A)) (rh_graded_split_tap_symm (ixsum (rh_bose_i (TT:(A)rh_bose)) {ixunit}) (rh_graded_split_tap_symm (rh_bose_i (TT:(A)rh_bose)) (FST (rh_graded_split_tap (dU2:(idx->num)#(idx->num))),SND (rh_graded_split_tap (FST (rh_graded_split_tap (dT2:(idx->num)#(idx->num)))))),SND (rh_graded_split_tap (dU2:(idx->num)#(idx->num))) - SND (rh_graded_split_tap (FST (rh_graded_split_tap (dT2:(idx->num)#(idx->num)))))))) /\
            (s = rh_pair_site a
             ==> SND (rh_graded_split_tap dU1) = SND (rh_graded_split_tap dU2) /\
                 SND (rh_graded_split_tap (FST (rh_graded_split_tap dT1))) =
                 SND (rh_graded_split_tap (FST (rh_graded_split_tap dT2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose r (rh_bose_add_tap (TT:(A)rh_bose) a (x:idx->(idx->num)->A))` ASSUME_TAC
    THENL
   [MATCH_MP_TAC RH_BOSE_ADD_TAP THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASSUME_TAC(ISPECL [`r:A ring`; `r:A ring`] RH_BOSE_GATES_FIELDS) THEN
  MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `a:real^(2,1)finite_sum`;
                 `z:idx->(idx->num)->A`; `s:real^2`;
                 `dU1:(idx->num)#(idx->num)`; `dU2:(idx->num)#(idx->num)`]
    RH_BOSE_SEAT_ADD_TAP) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_add_tap (TT:(A)rh_bose) a (x:idx->(idx->num)->A)`; `a:real^(2,1)finite_sum`;
                 `y:idx->(idx->num)->A`; `s:real^2`;
                 `dT1:(idx->num)#(idx->num)`; `dT2:(idx->num)#(idx->num)`]
    RH_BOSE_SEAT_ADD_TAP) THEN
  ASM_SIMP_TAC[RH_BOSE_GATES_SPLIT; RH_BOSE_SEAT_ADD_TAP; RH_BOSE_GATES_REQ2]);;

let RH_BOSE_PRESS_ADD_TAP_C = prove
 (`!(r:A ring) (k:B ring) TT pr t w a z.
        rh_pricing r k pr /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        (!l. l IN rh_bose_l TT ==> z l IN ring_carrier r) /\
        rh_view_has (rh_view_center (rh_bose_label TT)) (rh_pair_site a) z /\
        (rh_pair_b a = &0 \/ (!l. l IN rh_bose_l TT ==> z l = ring_0 r))
        ==> lib_ereal_le
              (rh_bose_press k
                 (rh_bose_add_tap TT a (rh_signal_c r (rh_bose_l TT) z)) pr t w)
              (rh_bose_press k TT pr t w)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_pricing]) THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  SUBGOAL_THEN `(rh_signal_c r (rh_bose_l (TT:(A)rh_bose)) (z:idx->A):idx->(idx->num)->A) IN ring_carrier (rh_bose_signals r (TT:(A)rh_bose))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; RH_BOSE_GATES_SIGNAL_C_IN];
    ALL_TAC] THEN
  ASSUME_TAC(ISPECL [`r:A ring`; `k:B ring`] RH_BOSE_GATES_FIELDS) THEN
  MATCH_MP_TAC RH_BOSE_PRESS_LE_PULL THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `\e:(idx->num)#(idx->num). FST (rh_graded_split_tap e)`;
    `\(l:idx) (e:(idx->num)#(idx->num)).
        ring_pow r ((z:idx->A) l) (SND (rh_graded_split_tap e))`] THEN
  ASM_SIMP_TAC[RH_BOSE_ADD_TAP; RH_VIEW_LE_REFL] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_bose_degrees] THEN MESON_TAC[RH_BOSE_GATES_SPLIT];
    ASM_SMT_TAC[rh_view_le; RH_VIEW_REL_COMAP; RH_VIEW_REL_IN; RH_BOSE_GATES_SEAT_CODE;
      TR_BASIC_FINITE_IXSUM; FINITE_SING; RH_BOSE_SEAT_ADD_TAP];
    MATCH_MP_TAC RH_VIEW_HAS_PURE THEN EXISTS_TAC `rh_pair_site a` THEN
    ASM_SMT_TAC[rh_view_has; RH_VIEW_REL_PROD; RH_BOSE_GATES_SEAT_CODE; TR_BASIC_FINITE_IXSUM;
      FINITE_SING; RH_BOSE_SEAT_ADD_TAP;
      RH_VIEW_REL_CENTER; TR_BASIC_IXPROD_FST_SND; rh_bose_l; RING_POW];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rh_bose_x (TT:(A)rh_bose)`; `rh_bose_i (TT:(A)rh_bose)`;
                   `e:(idx->num)#(idx->num)`] RH_BOSE_GATES_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    ASM_SIMP_TAC[RH_BOSE_GATES_ENTRY; rh_bose_entry] THEN
    SUBGOAL_THEN `rh_pricing_map (pr:pricing) ((z:idx->A) l) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                   `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`; `l:idx`]
      RH_BOSE_GATES_SERIES_HOM) THEN
    ASM_REWRITE_TAC[GSYM rh_bose_signals] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC
     [MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP RING_HOMOMORPHISM_POW th;
      RING_HOMOMORPHISM_POW; RH_BOSE_POWERS_IN; RING_POW]) THEN
    ASM_SIMP_TAC[POLY_RING; RH_BOSE_GATES_POLY_RING_POW; RH_BOSE_SERIES_C;
      RH_BOSE_GATES_POW_CONST] THEN
    ASM_SMT_TAC[RH_BOSE_GATES_MUL_CONST_ASSOC; RING_POW; RH_BOSE_GATES_WEIGHT_POWSER;
      RH_BOSE_GATES_SIGNAL_SERIES; RH_BOSE_POWERS_IN];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RH_BOSE_SCORE_SPLIT] THEN
    MATCH_MP_TAC(REAL_ARITH `c = &0 ==> a + c <= a`) THEN
    FIRST_X_ASSUM DISJ_CASES_TAC THENL
     [ASM_REWRITE_TAC[REAL_MUL_RZERO; real_div; REAL_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `SND (rh_graded_split_tap (e:(idx->num)#(idx->num))) = 0`
      (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO; real_div]) THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      is_eq(rand(concl th)) && rand(rand(concl th)) = `ring_0 (k:B ring)`)) THEN
    ASM_SIMP_TAC[RING_POW_ZERO; RING_HOMOMORPHISM_0] THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN REWRITE_TAC[rh_bose_entry; poly_mul; RING_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* Row variables.                                                            *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_PRESS_ADD_TAP_ROW = prove
 (`!(r:A ring) (k:B ring) TT pr t w x.
        rh_pricing r k pr /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\ x IN rh_bose_x TT
        ==> lib_ereal_le
              (rh_bose_press k
                 (rh_bose_add_tap TT (rh_bose_row TT x)
                    (rh_signal_var r (rh_bose_l TT) x)) pr t w)
              (rh_bose_press k TT pr t w)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_pricing]) THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  SUBGOAL_THEN `(rh_signal_var r (rh_bose_l (TT:(A)rh_bose)) (x:idx):idx->(idx->num)->A) IN ring_carrier (rh_bose_signals r (TT:(A)rh_bose))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_VAR];
    ALL_TAC] THEN
  ASSUME_TAC(ISPECL [`r:A ring`; `k:B ring`] RH_BOSE_GATES_FIELDS) THEN
  MATCH_MP_TAC RH_BOSE_PRESS_LE_PULL THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `\e:(idx->num)#(idx->num).
        ((\y. FST e y - (if y = x then SND (rh_graded_split_tap e) else 0)),
         SND (FST (rh_graded_split_tap e)))`;
    `\(l:idx) (e:(idx->num)#(idx->num)).
        if SND (rh_graded_split_tap e) <= FST e x then ring_1 r else ring_0 (r:A ring)`] THEN
  ASM_SIMP_TAC[RH_BOSE_ADD_TAP; RH_VIEW_LE_REFL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_bose_degrees; RH_BOSE_GATES_ROW_REQ];
    ASM_SMT_TAC[rh_view_le; RH_VIEW_REL_COMAP; RH_VIEW_REL_IN; RH_BOSE_GATES_SEAT_CODE;
      TR_BASIC_FINITE_IXSUM; FINITE_SING; RH_BOSE_GATES_ROW_SEAT];
    MATCH_MP_TAC RH_VIEW_HAS_PURE THEN
    EXISTS_TAC `rh_pair_site (rh_bose_row (TT:(A)rh_bose) x)` THEN
    ASM_SMT_TAC[rh_view_has; RH_VIEW_REL_PROD; RH_VIEW_REL_IN; RH_BOSE_GATES_SEAT_CODE;
      TR_BASIC_FINITE_IXSUM; FINITE_SING; RH_BOSE_GATES_ROW_SEAT; RING_0; RING_1];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rh_bose_x (TT:(A)rh_bose)`; `rh_bose_i (TT:(A)rh_bose)`;
                   `e:(idx->num)#(idx->num)`] RH_BOSE_GATES_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    ASM_SIMP_TAC[RH_BOSE_GATES_ENTRY; rh_bose_entry] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                   `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`; `l:idx`]
      RH_BOSE_GATES_SERIES_HOM) THEN
    ASM_REWRITE_TAC[GSYM rh_bose_signals] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC
     [MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP RING_HOMOMORPHISM_POW th;
      RH_BOSE_POWERS_IN; RING_POW]) THEN
    ASM_SIMP_TAC[POLY_RING; RH_BOSE_GATES_POLY_RING_POW; RH_BOSE_SERIES_VAR] THEN
    SUBGOAL_THEN
     `ring_powerseries k ((w:idx->(idx->num)->B) l) /\
      ring_powerseries k
        (rh_bose_series (pr:pricing) l
           (rh_bose_powers r (TT:(A)rh_bose)
              (SND (FST (rh_graded_split_tap (e:(idx->num)#(idx->num)))))))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_BOSE_GATES_WEIGHT_POWSER; RH_BOSE_GATES_SIGNAL_SERIES; RH_BOSE_POWERS_IN];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RH_BOSE_GATES_MUL_VAR_ASSOC] THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0; RING_MUL_RID; poly_mul; RING_SUM;
      RING_MUL_RZERO];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `SND (rh_graded_split_tap (e:(idx->num)#(idx->num))) <= FST e x` THENL
     [ASM_SMT_TAC[RH_BOSE_GATES_ROW_SCORE];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      is_eq(rand(concl th)) && rand(rand(concl th)) = `ring_0 (k:B ring)`)) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_0; RING_MUL_RZERO; rh_bose_entry; poly_mul; RING_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* Products and sums.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_PRESS_ADD_TAP_MUL = prove
 (`!(r:A ring) (k:B ring) TT pr t w x y s a b.
        rh_pricing r k pr /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        y IN ring_carrier (rh_bose_signals r TT)
        ==> lib_ereal_le
              (rh_bose_press k
                 (rh_bose_add_tap TT (rh_pair_mk s (a + b))
                    (ring_mul (rh_bose_signals r TT) x y)) pr t w)
              (rh_bose_press k
                 (rh_bose_add_tap (rh_bose_add_tap TT (rh_pair_mk s a) x)
                    (rh_pair_mk s b) y) pr t w)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mul (rh_bose_signals (r:A ring) (TT:(A)rh_bose)) x (y:idx->(idx->num)->A)) IN
                ring_carrier (rh_bose_signals (r:A ring) (TT:(A)rh_bose))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ASSUME_TAC(ISPECL [`r:A ring`; `k:B ring`] RH_BOSE_GATES_FIELDS) THEN
  SUBGOAL_THEN `rh_bose r (rh_bose_add_tap (TT:(A)rh_bose) (rh_pair_mk s a) (x:idx->(idx->num)->A)) /\ rh_bose r (rh_bose_add_tap (rh_bose_add_tap (TT:(A)rh_bose) (rh_pair_mk s a) (x:idx->(idx->num)->A)) (rh_pair_mk s b) (y:idx->(idx->num)->A)) /\ rh_bose r (rh_bose_add_tap (TT:(A)rh_bose) (rh_pair_mk s (a + b)) (ring_mul (rh_bose_signals r TT) x (y:idx->(idx->num)->A)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_ADD_TAP];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_PRESS_LE_COPY THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `\e:(idx->num)#(idx->num).
        rh_graded_split_tap_symm (ixsum (rh_bose_i (TT:(A)rh_bose)) {ixunit})
          (e,SND (rh_graded_split_tap e))`] THEN
  ASM_REWRITE_TAC[RH_VIEW_LE_REFL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_GATES_SPLIT_SYMM];
    ASM_SMT_TAC[rh_view_le; RH_VIEW_REL_COMAP; RH_VIEW_REL_IN; RH_BOSE_GATES_SEAT_CODE;
      TR_BASIC_FINITE_IXSUM; FINITE_SING; RH_BOSE_SEAT_ADD_TAP; RH_PAIR_MK_PROJ;
      RH_BOSE_GATES_SPLIT_SYMM];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rh_bose_x (TT:(A)rh_bose)`; `ixsum (rh_bose_i (TT:(A)rh_bose)) {ixunit}`;
                   `(e:(idx->num)#(idx->num)),SND (rh_graded_split_tap e)`]
      RH_BOSE_GATES_SPLIT_SYMM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `rh_bose_add_tap (TT:(A)rh_bose) (rh_pair_mk s a) (x:idx->(idx->num)->A)`; `(pr:pricing)`;
                   `w:idx->(idx->num)->B`; `rh_pair_mk s b`; `y:idx->(idx->num)->A`;
                   `l:idx`;
                   `rh_graded_split_tap_symm (ixsum (rh_bose_i (TT:(A)rh_bose)) {ixunit})
                      ((e:(idx->num)#(idx->num)),SND (rh_graded_split_tap e))`]
      RH_BOSE_GATES_ENTRY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RH_BOSE_GATES_ENTRY] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [th]) THEN
    ASM_SIMP_TAC[RH_BOSE_POWERS_ADD_TAP; RH_BOSE_GATES_SPLIT; RING_MUL_POW; RING_MUL_ASSOC;
      RING_POW; RH_BOSE_POWERS_IN];
    ASM_SMT_TAC[RH_BOSE_SCORE_SPLIT; RH_BOSE_SCORE_ADD_TAP; RH_PAIR_MK_PROJ; real_div]]);;

let RH_BOSE_PRESS_ADD_TAP_ADD = prove
 (`!(r:A ring) (k:B ring) TT pr t w x y a.
        rh_pricing r k pr /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        y IN ring_carrier (rh_bose_signals r TT)
        ==> lib_ereal_le
              (rh_bose_press k
                 (rh_bose_add_tap TT a (ring_add (rh_bose_signals r TT) x y))
                 pr t w)
              (rh_bose_press k (rh_bose_add_tap (rh_bose_add_tap TT a x) a y)
                 pr t w)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_add (rh_bose_signals (r:A ring) (TT:(A)rh_bose)) x (y:idx->(idx->num)->A)) IN ring_carrier (rh_bose_signals (r:A ring) (TT:(A)rh_bose))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
  ASSUME_TAC(ISPECL [`r:A ring`; `k:B ring`] RH_BOSE_GATES_FIELDS) THEN
  SUBGOAL_THEN `rh_bose r (rh_bose_add_tap (TT:(A)rh_bose) a (x:idx->(idx->num)->A)) /\ rh_bose r (rh_bose_add_tap (rh_bose_add_tap (TT:(A)rh_bose) a (x:idx->(idx->num)->A)) a (y:idx->(idx->num)->A)) /\ rh_bose r (rh_bose_add_tap (TT:(A)rh_bose) a (ring_add (rh_bose_signals r TT) x (y:idx->(idx->num)->A)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_ADD_TAP];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:J`] RH_BOSE_PRESS_LE_BRANCH) THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `\(e:(idx->num)#(idx->num)) (j:num).
        rh_graded_split_tap_symm (ixsum (rh_bose_i (TT:(A)rh_bose)) {ixunit})
          (rh_graded_split_tap_symm (rh_bose_i TT) (FST (rh_graded_split_tap e),j),
           SND (rh_graded_split_tap e) - j)`;
    `\d:(idx->num)#(idx->num). SND (rh_graded_split_tap (FST (rh_graded_split_tap d)))`;
    `\(l:idx) (e:(idx->num)#(idx->num)) (j:num).
        ring_of_num (r:A ring) (binom(SND (rh_graded_split_tap e),j))`] THEN
  ASM_REWRITE_TAC[RH_VIEW_LE_REFL; RING_OF_NUM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_pricing]) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_BOSE_GATES_REQ2];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_BOSE_GATES_REQ2];
    ASM_SMT_TAC[rh_view_le; RH_VIEW_REL_COMAP; RH_VIEW_REL_IN; RH_VIEW_REL_PROD;
      RH_BOSE_GATES_SEAT_CODE; TR_BASIC_FINITE_IXSUM; FINITE_SING; RH_BOSE_GATES_ADD_SEAT];
    MATCH_MP_TAC RH_VIEW_HAS_PURE THEN EXISTS_TAC `rh_pair_site a` THEN
    REWRITE_TAC[RING_OF_NUM; rh_view_has; RH_VIEW_REL_PROD] THEN
    MAP_EVERY X_GEN_TAC [`p:idx`; `q:idx`] THEN STRIP_TAC THEN
    MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_VIEW_REL_IN o
                                    check (fun th -> free_in t (concl th) &&
                                                     is_comb(concl th) &&
                                                     fst(strip_comb(concl th)) = `rh_view_rel:(real^2)view->real^2->idx->idx->bool`)))
     [`ixfst (ixsnd (p:idx))`; `ixsnd (ixsnd (p:idx))`] THEN
    MP_TAC(ISPECL [`rh_bose_add_tap (TT:(A)rh_bose) a (ring_add (rh_bose_signals r TT) x (y:idx->(idx->num)->A))`; `ixsnd (ixsnd (p:idx))`] RH_BOSE_GATES_SEAT_CODE) THEN
    MP_TAC(ISPECL [`rh_bose_add_tap (TT:(A)rh_bose) a (ring_add (rh_bose_signals r TT) x (y:idx->(idx->num)->A))`; `ixsnd (ixsnd (q:idx))`] RH_BOSE_GATES_SEAT_CODE) THEN
    MP_TAC(ISPECL [`rh_bose_add_tap (rh_bose_add_tap (TT:(A)rh_bose) a (x:idx->(idx->num)->A)) a (y:idx->(idx->num)->A)`; `ixfst (ixsnd (p:idx))`] RH_BOSE_GATES_SEAT_CODE) THEN
    MP_TAC(ISPECL [`rh_bose_add_tap (rh_bose_add_tap (TT:(A)rh_bose) a (x:idx->(idx->num)->A)) a (y:idx->(idx->num)->A)`; `ixfst (ixsnd (q:idx))`] RH_BOSE_GATES_SEAT_CODE) THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; FINITE_SING] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `a:real^(2,1)finite_sum`;
                   `x:idx->(idx->num)->A`; `y:idx->(idx->num)->A`; `(ring_add (rh_bose_signals (r:A ring) (TT:(A)rh_bose)) x (y:idx->(idx->num)->A))`;
                   `rh_pair_site a`;
                   `rh_bose_deg_decode (rh_bose_add_tap (rh_bose_add_tap (TT:(A)rh_bose) a (x:idx->(idx->num)->A)) a (y:idx->(idx->num)->A)) (ixfst (ixsnd p))`;
                   `rh_bose_deg_decode (rh_bose_add_tap (rh_bose_add_tap (TT:(A)rh_bose) a (x:idx->(idx->num)->A)) a (y:idx->(idx->num)->A)) (ixfst (ixsnd q))`;
                   `rh_bose_deg_decode (rh_bose_add_tap (TT:(A)rh_bose) a (ring_add (rh_bose_signals r TT) x (y:idx->(idx->num)->A))) (ixsnd (ixsnd p))`;
                   `rh_bose_deg_decode (rh_bose_add_tap (TT:(A)rh_bose) a (ring_add (rh_bose_signals r TT) x (y:idx->(idx->num)->A))) (ixsnd (ixsnd q))`] RH_BOSE_GATES_ADD_SEAT) THEN
    ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `0..SND (rh_graded_split_tap (e:(idx->num)#(idx->num)))` THEN
    REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `j:num` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_LE] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BINOM_LT; RING_OF_NUM_0; RING_HOMOMORPHISM_0] THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN REWRITE_TAC[rh_bose_entry; poly_mul; RING_SUM];
    ASM_SIMP_TAC[RH_BOSE_GATES_ENTRY; RH_BOSE_GATES_REQ2;
      RH_BOSE_POWERS_ADD_TAP; RH_BOSE_GATES_BRANCH_SUM; RH_BOSE_POWERS_IN;
      RH_BOSE_GATES_WEIGHT_POWSER];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `j <= SND (rh_graded_split_tap (e:(idx->num)#(idx->num)))` ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
      DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_LE]) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
        is_eq(rand(concl th)) && rand(rand(concl th)) = `ring_0 (k:B ring)`)) THEN
      ASM_SIMP_TAC[BINOM_LT; RING_OF_NUM_0; RING_HOMOMORPHISM_0] THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN REWRITE_TAC[rh_bose_entry; poly_mul; RING_SUM];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_BOSE_GATES_REQ2; RH_BOSE_SCORE_SPLIT; real_div]]);;
