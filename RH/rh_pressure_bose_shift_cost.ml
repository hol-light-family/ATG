(* ========================================================================= *)
(* The pressure bound under row shifts. Given compatibility of the weights   *)
(* at the coefficient level (rh_slices_has_shift), shifting the taps does    *)
(* not increase pressure when each shift signal is available at its row      *)
(* (RH_BOSE_SHIFT_COST); and monotonicity along an embedding by the          *)
(* identity of the rows (RH_BOSE_PRESS_MONO_SAME_ROWS).                      *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_mono.ml, RH/rh_pressure_bose_shift.ml,      *)
(* RH/rh_pressure_bose_slices.ml).                                           *)
(*  - The system is a valid system TT with rh_bose_x TT = ixsum Xs Ys; the   *)
(*    shift signals are z:idx->idx->(idx->num)->A with z y in                *)
(*    rh_signal_ring r (rh_bose_l TT) Xs for y IN Ys; the shifted system     *)
(*    and the shift of signals are rh_bose_shift r TT z and                  *)
(*    rh_signal_shift r (rh_bose_l TT) z (RH/rh_pressure_bose_shift.ml).     *)
(*  - rh_slices_has_shift (for a discrete field: the discrete topology is    *)
(*    built into its encoding) is stated over the HOL sum type X + Y with    *)
(*    INL, INR, while the rows here are idx codes ixinl, ixinr: the series   *)
(*    of the system are carried over by rh_mv_rename k (ixcase INL INR)      *)
(*    (the code bijection of ixsum onto the HOL sum type); the shift family  *)
(*    is the series of the z y (variables in Xs, any values off Ys).         *)
(*  - The hypothesis rh_slices_has_shift ranges over the labels l and the    *)
(*    signals p of TT; the product of w l and the series of p at l is        *)
(*    poly_mul k (w l) (rh_bose_series pr l p).                              *)
(*  - RH_BOSE_PRESS_MONO_SAME_ROWS only needs the embedding by I (which      *)
(*    maps the rows of TT into those of UU).                                 *)
(*  - Internal: RH_BOSE_SHIFT_COST_... (the powers of the shifted system:    *)
(*    RH_BOSE_SHIFT_COST_POWERS; the score: RH_BOSE_SHIFT_COST_SCORE). The   *)
(*    branch rule (RH_BOSE_PRESS_LE_BRANCH) is applied with an index type J  *)
(*    in bijection with the Y-degrees (J = 1 when Ys is empty, J = num       *)
(*    otherwise, RH_BOSE_SHIFT_COST_COUNT), and rh_slices_has_shift is       *)
(*    first restricted to the shift family on Ys                             *)
(*    (RH_BOSE_SHIFT_COST_HAS_SHIFT_CONGR).                                  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_mono.ml";;
needs "RH/rh_pressure_bose_shift.ml";;
needs "RH/rh_pressure_bose_slices.ml";;
needs "RH/rh_pressure_bose_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_BOSE_PRESS_MONO_SAME_ROWS = prove
 (`!(r:A ring) (k:B ring) TT UU pr t w.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ rh_bose r UU /\ FINITE (rh_bose_l TT) /\
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_x UU) /\
        rh_bose_embeds r TT UU I /\ w IN ring_carrier (rh_bose_weights k TT)
        ==> lib_ereal_le (rh_bose_press k TT pr t w)
                         (rh_bose_press k UU pr t w)`,
  ASM_SMT_TAC[RH_BOSE_PRESS_MONO; rh_bose_weights; RH_BOSE_WEIGHT_RENAME_ID]);;

let RH_BOSE_SHIFT_COST_SERIES_IN = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (Ls:L->bool) (Xs:X->bool) l z.
        rh_pricing r k pr /\ l IN Ls /\ z IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> rh_bose_series pr l z IN ring_carrier (poly_ring k Xs) /\
            rh_bose_series pr l z IN ring_carrier (powser_ring k Xs) /\
            ring_powerseries k (rh_bose_series pr l z) /\
            poly_vars k (rh_bose_series pr l z) SUBSET Xs`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RH_BOSE_GATES_SERIES_IN) THEN
  SIMP_TAC[POLY_RING; POWSER_RING; IN_ELIM_THM]);;

let RH_BOSE_SHIFT_COST_POWSER_RING_POW = prove
 (`!(k:A ring) (Xs:V->bool) p n. ring_pow (powser_ring k Xs) p n = poly_pow k p n`,
  REWRITE_TAC[POWSER_RING_CLAUSES]);;

let RH_BOSE_SHIFT_COST_POWERS = prove
 (`!(r:A ring) TT Xs Ys z d.
        rh_bose r TT /\ rh_bose_x TT = ixsum Xs Ys /\
        (!y. y IN Ys
             ==> z y IN ring_carrier (rh_signal_ring r (rh_bose_l TT) Xs))
        ==> rh_bose_powers r (rh_bose_shift r TT z) d =
            rh_signal_shift r (rh_bose_l TT) z (rh_bose_powers r TT d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_POWERS_HOM_LEMMA THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_l (TT:(A)rh_bose)`; `Xs:idx->bool`;
                 `Ys:idx->bool`; `z:idx->idx->(idx->num)->A`] RH_SIGNAL_SHIFT) THEN
  ASM_SIMP_TAC[rh_bose_signals; rh_bose_shift; rh_bose_l; rh_bose_label; rh_bose_x;
               rh_bose_i; rh_bose_tap; RESTRICTION]);;

let RH_BOSE_SHIFT_COST_HAS_SHIFT_CONGR = prove
 (`!(k:K ring) (a:Y->(X->num)->K) a' FF GG (Ys:Y->bool).
        (!y. y IN Ys ==> a' y = a y) /\
        (!n. ~(FF n = ring_0 k) ==> !y. ~(y IN Ys) ==> n (INR y) = 0) /\
        rh_slices_has_shift k a FF GG
        ==> rh_slices_has_shift k a' FF GG`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!e:Y->num.
      tr_mv_polynomial_translate (powser_ring (k:K ring) (:X)) (a:Y->(X->num)->K)
        (tr_mv_polynomial_monomial (powser_ring k (:X)) e
           (rh_slices_slice (FF:(X+Y->num)->K) e)) =
      tr_mv_polynomial_translate (powser_ring k (:X)) a'
        (tr_mv_polynomial_monomial (powser_ring k (:X)) e (rh_slices_slice FF e))`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:Y->num` THEN
    REWRITE_TAC[tr_mv_polynomial_translate; poly_extend] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:Y->num` THEN
    REWRITE_TAC[IN_ELIM_THM; tr_mv_polynomial_monomial] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
    X_GEN_TAC `y:Y` THEN REWRITE_TAC[monomial_vars; IN_ELIM_THM] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(a':Y->(X->num)->K) y = a y` (fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `~(rh_slices_slice (FF:(X+Y->num)->K) e =
                   ring_0 (powser_ring (k:K ring) (:X)))` THEN
    REWRITE_TAC[rh_slices_slice; rh_series_blocks_sum_equiv_right; POWSER_RING;
                poly_0; poly_const; COND_ID; FUN_EQ_THM; NOT_FORALL_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `s:X->num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `rh_series_blocks_sum_index (s:X->num,e:Y->num)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:Y`) THEN
    REWRITE_TAC[rh_series_blocks_sum_index] THEN ASM_MESON_TAC[];
    UNDISCH_TAC `rh_slices_has_shift (k:K ring) (a:Y->(X->num)->K) FF GG` THEN
    ASM_REWRITE_TAC[rh_slices_has_shift]]);;

let RH_BOSE_SHIFT_COST_PUSH_IXCASE = prove
 (`!(m:idx->num) Xs Ys.
        FINITE (monomial_vars m) /\ monomial_vars m SUBSET ixsum Xs Ys
        ==> rh_mv_push (ixcase INL INR:idx->idx+idx) m =
            rh_series_blocks_sum_index ((\x. m (ixinl x)),(\y. m (ixinr y)))`,
  let SIDE_TAC (u,z) =
    SUBGOAL_THEN
     (vsubst [u,`u:idx+idx`; z,`z:idx`]
       `{c:idx | (ixcase INL INR:idx->idx+idx) c = u /\ ~((m:idx->num) c = 0)} =
        {c | c = z /\ ~(m c = 0)}`)
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `c:idx` THEN
      EQ_TAC THENL
       [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(c:idx) IN ixsum Xs Ys` MP_TAC THENL
         [UNDISCH_TAC `monomial_vars (m:idx->num) SUBSET ixsum Xs Ys` THEN
          REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN ASM_MESON_TAC[];
          ALL_TAC] THEN
        ASM_SMT_TAC[TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE];
        STRIP_TAC THEN ASM_REWRITE_TAC[TR_BASIC_IXCASE]];
      ASM_CASES_TAC (vsubst [z,`z:idx`] `(m:idx->num) z = 0`) THENL
       [SUBGOAL_THEN (vsubst [z,`z:idx`] `{c:idx | c = z /\ ~((m:idx->num) c = 0)} = {}`)
        SUBST1_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[NSUM_CLAUSES]];
        SUBGOAL_THEN (vsubst [z,`z:idx`] `{c:idx | c = z /\ ~((m:idx->num) c = 0)} = {z}`)
        SUBST1_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[NSUM_SING]]]] in
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; rh_mv_push] THEN
  MATCH_MP_TAC sum_INDUCT THEN REWRITE_TAC[rh_series_blocks_sum_index] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:idx` THEN SIDE_TAC (`INL x:idx+idx`,`ixinl x`);
    X_GEN_TAC `y:idx` THEN SIDE_TAC (`INR y:idx+idx`,`ixinr y`)]);;

let RH_BOSE_SHIFT_COST_VARS_SUBSET = prove
 (`!(k:K ring) (H:(V->num)->K) m.
        ~(H m = ring_0 k) ==> monomial_vars m SUBSET poly_vars k H`,
  REWRITE_TAC[poly_vars] THEN SET_TAC[]);;

let RH_BOSE_SHIFT_COST_RENAME_COEFF = prove
 (`!(k:K ring) Xs Ys (H:(idx->num)->K) d e.
        ring_powerseries k H /\ poly_vars k H SUBSET ixsum Xs Ys /\
        (!x. ~(x IN Xs) ==> d x = 0) /\ (!y. ~(y IN Ys) ==> e y = 0)
        ==> rh_mv_rename k (ixcase INL INR:idx->idx+idx) H
              (rh_series_blocks_sum_index (d,e)) =
            H (rh_graded_sum_elim Xs Ys d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RH_MV_RENAME_SUPPORT] THEN
  SUBGOAL_THEN
   `{m | FINITE (monomial_vars m) /\
         rh_mv_push (ixcase INL INR:idx->idx+idx) m =
         rh_series_blocks_sum_index (d,e) /\
         ~((H:(idx->num)->K) m = ring_0 k)} =
    {m | m = rh_graded_sum_elim Xs Ys d e /\ FINITE (monomial_vars m) /\
         ~(H m = ring_0 k)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `m:idx->num` THEN
    ASM_CASES_TAC `FINITE (monomial_vars (m:idx->num)) /\ ~((H:(idx->num)->K) m = ring_0 k)`
    THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `monomial_vars (m:idx->num) SUBSET ixsum Xs Ys` ASSUME_TAC THENL
     [ASM_MESON_TAC[RH_BOSE_SHIFT_COST_VARS_SUBSET; SUBSET_TRANS]; ALL_TAC] THEN
    ASM_SIMP_TAC[RH_BOSE_SHIFT_COST_PUSH_IXCASE; FUN_EQ_THM] THEN
    SUBGOAL_THEN
     `(!t. rh_series_blocks_sum_index ((\x. (m:idx->num) (ixinl x)),(\y. m (ixinr y))) t =
           rh_series_blocks_sum_index ((d:idx->num),(e:idx->num)) t) <=>
      (!x. m (ixinl x) = d x) /\ (!y. m (ixinr y) = e y)`
    SUBST1_TAC THENL
     [EQ_TAC THENL
       [DISCH_TAC THEN CONJ_TAC THENL
         [X_GEN_TAC `x:idx` THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `INL (x:idx):idx+idx`);
          X_GEN_TAC `y:idx` THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `INR (y:idx):idx+idx`)] THEN
        REWRITE_TAC[rh_series_blocks_sum_index];
        STRIP_TAC THEN MATCH_MP_TAC sum_INDUCT THEN
        ASM_REWRITE_TAC[rh_series_blocks_sum_index]];
      ALL_TAC] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN X_GEN_TAC `c:idx` THEN REWRITE_TAC[rh_graded_sum_elim] THEN
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TR_BASIC_IN_IXSUM]) THEN
        ASM_REWRITE_TAC[TR_BASIC_IXCASE];
        UNDISCH_TAC `monomial_vars (m:idx->num) SUBSET ixsum Xs Ys` THEN
        REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN ASM_MESON_TAC[]];
      DISCH_TAC THEN ASM_REWRITE_TAC[rh_graded_sum_elim] THEN
      ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE]];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `FINITE (monomial_vars (rh_graded_sum_elim Xs Ys d e)) /\
    ~((H:(idx->num)->K) (rh_graded_sum_elim Xs Ys d e) = ring_0 k)` THENL
   [SUBGOAL_THEN
     `{m | m = rh_graded_sum_elim Xs Ys d e /\ FINITE (monomial_vars m) /\
           ~((H:(idx->num)->K) m = ring_0 k)} = {rh_graded_sum_elim Xs Ys d e}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_SUM_SING; ring_powerseries];
    SUBGOAL_THEN
     `{m | m = rh_graded_sum_elim Xs Ys d e /\ FINITE (monomial_vars m) /\
           ~((H:(idx->num)->K) m = ring_0 k)} = {}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_SUM_CLAUSES; ring_powerseries; INFINITE]]);;

let RH_BOSE_SHIFT_COST_JSUM = prove
 (`!(k:K ring) (g:J->idx->num) ginv (Ys:idx->bool) (FF:(idx->num)->K).
        FINITE Ys /\ (!j y. ~(y IN Ys) ==> g j y = 0) /\ (!j. ginv (g j) = j) /\
        (!jj. (!y. ~(y IN Ys) ==> jj y = 0) ==> g (ginv jj) = jj) /\
        (!jj. FINITE (monomial_vars jj) /\ ~(!y. ~(y IN Ys) ==> jj y = 0)
              ==> FF jj = ring_0 k) /\
        FINITE {jj | FINITE (monomial_vars jj) /\ ~(FF jj = ring_0 k)}
        ==> ring_sum k {jj | FINITE (monomial_vars jj)} FF =
            ring_sum k (:J) (\j. FF (g j)) /\
            FINITE {j | ~(FF (g j) = ring_0 k)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!jj:idx->num. (!y. ~(y IN Ys) ==> jj y = 0)
                              ==> FINITE (monomial_vars jj)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `Ys:idx->bool` THEN
    ASM_REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (g:J->idx->num) (:J) = {jj | !y. ~(y IN Ys) ==> jj y = 0}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `g:J->idx->num`; `FF:(idx->num)->K`; `(:J)`]
           RING_SUM_IMAGE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (ginv:(idx->num)->J)
                  {jj | FINITE (monomial_vars jj) /\ ~((FF:(idx->num)->K) jj = ring_0 k)}` THEN
    ASM_SMT_TAC[FINITE_IMAGE; IN_IMAGE]]);;

let RH_BOSE_SHIFT_COST_FIELDS = prove
 (`!(r:A ring) (k:B ring) TT J a (zz:idx->idx->(idx->num)->A) z.
        rh_bose_l (rh_bose_add_taps TT J a zz) = rh_bose_l TT /\
        rh_bose_x (rh_bose_add_taps TT J a zz) = rh_bose_x TT /\
        rh_bose_label (rh_bose_add_taps TT J a zz) = rh_bose_label TT /\
        rh_bose_row (rh_bose_add_taps TT J a zz) = rh_bose_row TT /\
        rh_bose_i (rh_bose_add_taps TT J a zz) = ixsum (rh_bose_i TT) J /\
        rh_bose_loc (rh_bose_add_taps TT J a zz) =
          RESTRICTION (ixsum (rh_bose_i TT) J) (ixcase (rh_bose_loc TT) a) /\
        rh_bose_signals r (rh_bose_add_taps TT J a zz) = rh_bose_signals r TT /\
        rh_bose_weights k (rh_bose_add_taps TT J a zz) = rh_bose_weights k TT /\
        rh_bose_degrees (rh_bose_add_taps TT J a zz) =
          rh_graded_degs (rh_bose_x TT) (ixsum (rh_bose_i TT) J) /\
        rh_bose_l (rh_bose_shift r TT z) = rh_bose_l TT /\
        rh_bose_x (rh_bose_shift r TT z) = rh_bose_x TT /\
        rh_bose_label (rh_bose_shift r TT z) = rh_bose_label TT /\
        rh_bose_row (rh_bose_shift r TT z) = rh_bose_row TT /\
        rh_bose_i (rh_bose_shift r TT z) = rh_bose_i TT /\
        rh_bose_loc (rh_bose_shift r TT z) = rh_bose_loc TT /\
        rh_bose_signals r (rh_bose_shift r TT z) = rh_bose_signals r TT /\
        rh_bose_weights k (rh_bose_shift r TT z) = rh_bose_weights k TT /\
        rh_bose_degrees (rh_bose_shift r TT z) = rh_bose_degrees TT`,
  REWRITE_TAC[rh_bose_add_taps; rh_bose_shift; rh_bose_l; rh_bose_x;
              rh_bose_label; rh_bose_row; rh_bose_i; rh_bose_loc;
              rh_bose_signals; rh_bose_weights; rh_bose_degrees]);;

let RH_BOSE_SHIFT_COST_TRANSFER = prove
 (`!(r1:A ring) r2 (f:K->A) s.
        FINITE s /\ (!i. i IN s ==> f i IN ring_carrier r1) /\
        ring_carrier r1 SUBSET ring_carrier r2 /\ ring_1 r1 = ring_1 r2 /\
        (!x y. x IN ring_carrier r1 /\ y IN ring_carrier r1
               ==> ring_mul r1 x y = ring_mul r2 x y)
        ==> ring_product r1 s f = ring_product r2 s f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `!i. i IN s ==> (f:K->A) i IN ring_carrier r1` THEN
  UNDISCH_TAC `FINITE (s:K->bool)` THEN SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[RING_PRODUCT]);;

let RH_BOSE_SHIFT_COST_SERIES_HOM_POWSER = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (Ls:L->bool) (Xs:X->bool) l.
        rh_pricing r k pr /\ l IN Ls
        ==> ring_homomorphism (rh_signal_ring r Ls Xs,powser_ring k Xs)
                              (rh_bose_series pr l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_GATES_SERIES_HOM) THEN
  ASM_REWRITE_TAC[ring_homomorphism; POLY_RING; POWSER_RING] THEN
  ASM_SMT_TAC[RING_POLYNOMIAL_IMP_POWERSERIES]);;

let RH_BOSE_SHIFT_COST_TERM = prove
 (`!(r:A ring) (k:B ring) pr TT Xs Ys z w l e jj.
     rh_pricing r k pr /\ rh_bose r TT /\ rh_bose_x TT = ixsum Xs Ys /\
     FINITE Xs /\ FINITE Ys /\
     (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r (rh_bose_l TT) Xs)) /\
     w IN ring_carrier (rh_bose_weights k TT) /\ l IN rh_bose_l TT /\
     e IN rh_bose_degrees TT /\ (!y. ~(y IN Ys) ==> jj y = 0)
     ==> poly_mul k (rh_mv_rename k (ixcase INL INR:idx->idx+idx) (poly_mul (k:B ring) ((w:idx->(idx->num)->B) l) (rh_bose_series (pr:pricing) l (rh_bose_powers (r:A ring) (TT:(A)rh_bose) (SND (e:(idx->num)#(idx->num)))))))
           (rh_mv_rename k (INL:idx->idx+idx) (ring_product (powser_ring (k:B ring) (:idx)) (monomial_vars (jj:idx->num)) (\y. ring_pow (powser_ring k (:idx)) (if y IN Ys then rh_bose_series (pr:pricing) l ((z:idx->idx->(idx->num)->A) y) else poly_0 k) (jj y))))
           (rh_series_blocks_sum_index
              ((\x. FST e (ixinl x)),monomial_mul (\y. FST e (ixinr y)) jj)) =
         rh_bose_entry r k (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) y))) pr w l (((\c. FST (e:(idx->num)#(idx->num)) c + rh_graded_sum_elim Xs Ys (\x. 0) jj c),rh_graded_sum_elim (rh_bose_i (TT:(A)rh_bose)) Ys (SND e) jj))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ixsum Xs Ys)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_signals (r:A ring) (TT:(A)rh_bose) =
    rh_signal_ring r (rh_bose_l TT) (ixsum Xs Ys)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[rh_bose_signals]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN Ys
        ==> rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl
              ((z:idx->idx->(idx->num)->A) y) IN
            ring_carrier (rh_signal_ring r (rh_bose_l TT) (ixsum Xs Ys))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (Xs:idx->bool)` THEN
    ASM_SIMP_TAC[RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `rh_bose_l (TT:(A)rh_bose)`; `ixsum Xs Ys`; `l:idx`]
         RH_BOSE_SHIFT_COST_SERIES_HOM_POWSER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!y. y IN Ys
         ==> rh_bose_series pr l ((z:idx->idx->(idx->num)->A) y) IN
             ring_carrier (powser_ring (k:B ring) Xs)) /\
    (w:idx->(idx->num)->B) l IN ring_carrier (powser_ring k (ixsum Xs Ys)) /\
    rh_bose_powers (r:A ring) TT (SND (e:(idx->num)#(idx->num))) IN
    ring_carrier (rh_signal_ring r (rh_bose_l TT) (ixsum Xs Ys))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_BOSE_SHIFT_COST_SERIES_IN; rh_bose_weights;
                  RH_BOSE_WEIGHT_RING_APPLY; RH_BOSE_POWERS_IN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_bose_entry; RH_BOSE_POWERS_ADD_TAPS] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_PRODUCT;
                 RING_HOMOMORPHISM_PRODUCT_POW]) THEN
  ABBREV_TAC
   `px = ring_product (powser_ring (k:B ring) Xs) Ys
           (\y. ring_pow (powser_ring k Xs)
                  (rh_bose_series pr l ((z:idx->idx->(idx->num)->A) y))
                  ((jj:idx->num) y))` THEN
  SUBGOAL_THEN
   `ring_product (powser_ring (k:B ring) (:idx)) (monomial_vars (jj:idx->num))
      (\y. ring_pow (powser_ring k (:idx))
             (if y IN Ys then rh_bose_series pr l ((z:idx->idx->(idx->num)->A) y)
              else poly_0 k) (jj y)) = px /\
    ring_product (powser_ring k (ixsum Xs Ys)) Ys
      (\y. ring_pow (powser_ring k (ixsum Xs Ys))
             (rh_bose_series pr l
                (rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl (z y)))
             (jj y)) = rh_mv_rename k ixinl px`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "px" THEN CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `ring_product (powser_ring (k:B ring) (:idx)) Ys (\y. ring_pow (powser_ring
        k (:idx)) (if y IN Ys then rh_bose_series pr l ((z:idx->idx->(idx->num)->A) y) else poly_0
        k) ((jj:idx->num) y))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_PRODUCT_SUPERSET THEN
        REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN CONJ_TAC THENL
         [ASM_SMT_TAC[]; REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RING_POW_0]];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `ring_product (powser_ring (k:B ring) (:idx)) Ys (\y. ring_pow (powser_ring
        k Xs) (rh_bose_series pr l ((z:idx->idx->(idx->num)->A) y)) ((jj:idx->num) y))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RH_BOSE_SHIFT_COST_POWSER_RING_POW];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RH_BOSE_SHIFT_COST_TRANSFER THEN
        ASM_SIMP_TAC[RING_POW] THEN REWRITE_TAC[POWSER_RING] THEN SET_TAC[]];
      MP_TAC(ISPECL
       [`powser_ring (k:B ring) (Xs:idx->bool)`; `powser_ring (k:B ring) (ixsum Xs Ys)`;
        `rh_mv_rename (k:B ring) ixinl`; `Ys:idx->bool`;
        `\y. rh_bose_series pr (l:idx) ((z:idx->idx->(idx->num)->A) y):(idx->num)->B`;
        `jj:idx->num`] RING_HOMOMORPHISM_PRODUCT_POW) THEN
      ASM_SMT_TAC[RH_MV_RENAME_POWSER_HOM; TR_BASIC_IXINL_IN_IXSUM; RING_PRODUCT_EQ;
        RH_BOSE_SERIES_RENAME]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_series pr l (rh_bose_powers (r:A ring) TT (SND (e:(idx->num)#(idx->num)))) IN
    ring_carrier (powser_ring (k:B ring) (ixsum Xs Ys)) /\
    (px:(idx->num)->B) IN ring_carrier (powser_ring k Xs)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "px" THEN ASM_SIMP_TAC[RING_PRODUCT; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `sP = rh_bose_series pr l
           (rh_bose_powers (r:A ring) TT (SND (e:(idx->num)#(idx->num)))):(idx->num)->B` THEN
  MP_TAC(ISPECL [`k:B ring`; `ixinl:idx->idx`; `ixcase INL INR:idx->idx+idx`;
                 `px:(idx->num)->B`] RH_MV_RENAME_RENAME) THEN
  SUBGOAL_THEN `(ixcase INL INR:idx->idx+idx) o ixinl = INL` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; TR_BASIC_IXCASE]; ALL_TAC] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RH_MV_RENAME_FF_POWSER THEN
    EXISTS_TAC `Xs:idx->bool` THEN
    UNDISCH_TAC `(px:(idx->num)->B) IN ring_carrier (powser_ring k Xs)` THEN
    ASM_SIMP_TAC[POWSER_RING; IN_ELIM_THM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `rh_mv_rename (k:B ring) ixinl (px:(idx->num)->B) IN
    ring_carrier (powser_ring k (ixsum Xs Ys))`
  MP_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `powser_ring (k:B ring) (Xs:idx->bool)` THEN
    ASM_SIMP_TAC[RH_MV_RENAME_POWSER_HOM; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  SPEC_TAC(`rh_mv_rename (k:B ring) ixinl (px:(idx->num)->B)`,`q:(idx->num)->B`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `ixsum Xs Ys`; `(:idx+idx)`; `ixcase INL INR:idx->idx+idx`]
         RH_MV_RENAME_POWSER_HOM) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`poly_mul (k:B ring) ((w:idx->(idx->num)->B) l) sP`; `q:(idx->num)->B`] o
   MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[RH_SERIES_BLOCKS_POWSER_MUL; POWSER_RING] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `!c. ~(c IN ixsum Xs Ys) ==> FST (e:(idx->num)#(idx->num)) c = 0`
  ASSUME_TAC THENL
   [UNDISCH_TAC `e IN rh_bose_degrees (TT:(A)rh_bose)` THEN
    ASM_SIMP_TAC[rh_bose_degrees; rh_graded_degs; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `Xs:idx->bool`; `Ys:idx->bool`;
                 `poly_mul (k:B ring) (poly_mul k ((w:idx->(idx->num)->B) l) sP) q`;
                 `\x. FST (e:(idx->num)#(idx->num)) (ixinl x)`;
                 `monomial_mul (\y. FST (e:(idx->num)#(idx->num)) (ixinr y)) jj`]
         RH_BOSE_SHIFT_COST_RENAME_COEFF) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN
     `poly_mul (k:B ring) (poly_mul k ((w:idx->(idx->num)->B) l) sP) q IN
      ring_carrier (powser_ring k (ixsum Xs Ys))`
    MP_TAC THENL [ASM_SIMP_TAC[RH_SERIES_BLOCKS_POWSER_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[POWSER_RING; IN_ELIM_THM; monomial_mul; TR_BASIC_IXINL_IN_IXSUM; ADD_CLAUSES];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `rh_graded_sum_elim Xs Ys (\x. FST (e:(idx->num)#(idx->num)) (ixinl x))
      (monomial_mul (\y. FST e (ixinr y)) jj) =
    (\c. FST e c + rh_graded_sum_elim Xs Ys (\x. 0) jj c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; rh_graded_sum_elim; monomial_mul] THEN
    ASM_SMT_TAC[TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE];
    ALL_TAC] THEN
  AP_THM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC POLY_MUL_ASSOC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[POWSER_RING; IN_ELIM_THM]) THEN ASM_REWRITE_TAC[]);;

let RH_BOSE_SHIFT_COST_TERM_ZERO = prove
 (`!(k:B ring) FF (a:idx->(idx->num)->B) Ys jj d e c.
        ring_powerseries k FF /\ FINITE (monomial_vars jj) /\
        (!y. ~(y IN Ys) ==> a y = poly_0 k) /\
        ~(!y. ~(y IN Ys) ==> jj y = 0)
        ==> ring_mul k
              (poly_mul k FF
                 (rh_mv_rename k (INL:idx->idx+idx)
                    (ring_product (powser_ring k (:idx)) (monomial_vars jj)
                       (\y. ring_pow (powser_ring k (:idx)) (a y) (jj y))))
                 (rh_series_blocks_sum_index (d,e)))
              (ring_of_num k c) = ring_0 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y0:idx` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `ring_product (powser_ring (k:B ring) (:idx)) (monomial_vars jj)
      (\y. ring_pow (powser_ring k (:idx)) ((a:idx->(idx->num)->B) y) (jj y)) =
    poly_0 k`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `ring_0 (powser_ring (k:B ring) (:idx))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `y0:idx` THEN
      ASM_SIMP_TAC[monomial_vars; IN_ELIM_THM] THEN
      ASM_SMT_TAC[POWSER_RING; RING_POW_ZERO];
      REWRITE_TAC[POWSER_RING]];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_mv_rename (k:B ring) (INL:idx->idx+idx) (poly_0 k) = poly_0 k`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[rh_mv_rename; poly_0; poly_const; COND_ID; RING_SUM_0];
    ALL_TAC] THEN
  ASM_SMT_TAC[POWSER_MUL_0; poly_0; poly_const; RING_MUL_LZERO; RING_OF_NUM]);;

let RH_BOSE_SHIFT_COST_ENTRY_SUM = prove
 (`!(r:A ring) (k:B ring) pr TT Xs Ys z w v (g:J->idx->num) ginv l e.
     rh_pricing r k pr /\ rh_bose r TT /\ rh_bose_x TT = ixsum Xs Ys /\
     FINITE Xs /\ FINITE Ys /\
     (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r (rh_bose_l TT) Xs)) /\
     w IN ring_carrier (rh_bose_weights k TT) /\
     v IN ring_carrier (rh_bose_weights k TT) /\
     (!l p. l IN rh_bose_l TT /\ p IN ring_carrier (rh_bose_signals r TT)
            ==> rh_slices_has_shift k (\y. rh_bose_series pr l (z y))
                  (rh_mv_rename k (ixcase INL INR:idx->idx+idx)
                     (poly_mul k (w l) (rh_bose_series pr l p)))
                  (rh_mv_rename k (ixcase INL INR:idx->idx+idx)
                     (poly_mul k (v l)
                        (rh_bose_series pr l
                           (rh_signal_shift r (rh_bose_l TT) z p))))) /\
     (!j y. ~(y IN Ys) ==> g j y = 0) /\ (!j. ginv (g j) = j) /\
     (!jj. (!y. ~(y IN Ys) ==> jj y = 0) ==> g (ginv jj) = jj) /\
     l IN rh_bose_l TT /\ e IN rh_bose_degrees TT
     ==> rh_bose_entry r k (rh_bose_shift r TT z) pr v l e =
         ring_sum k (:J)
           (\j. ring_mul k (rh_bose_entry r k (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) y))) pr w l (((\c. FST (e:(idx->num)#(idx->num)) c + rh_graded_sum_elim Xs Ys (\x. 0) ((g:J->idx->num) j) c),rh_graded_sum_elim (rh_bose_i (TT:(A)rh_bose)) Ys (SND e) (g j))))
                           (rh_pricing_map pr (ring_of_num r (tr_finsupp_choose (monomial_mul (\y. FST (e:(idx->num)#(idx->num)) (ixinr y)) ((g:J->idx->num) j)) (\y. FST e (ixinr y)))))) /\
         FINITE {j | ~(ring_mul k (rh_bose_entry r k (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) y))) pr w l (((\c. FST (e:(idx->num)#(idx->num)) c + rh_graded_sum_elim Xs Ys (\x. 0) ((g:J->idx->num) j) c),rh_graded_sum_elim (rh_bose_i (TT:(A)rh_bose)) Ys (SND e) (g j))))
                                  (rh_pricing_map pr (ring_of_num r (tr_finsupp_choose (monomial_mul (\y. FST (e:(idx->num)#(idx->num)) (ixinr y)) ((g:J->idx->num) j)) (\y. FST e (ixinr y))))) =
                       ring_0 k)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`l:idx`; `rh_bose_powers (r:A ring) TT (SND (e:(idx->num)#(idx->num)))`]) THEN
  ASM_REWRITE_TAC[RH_BOSE_POWERS_IN] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_bose_signals (r:A ring) (TT:(A)rh_bose) =
    rh_signal_ring r (rh_bose_l TT) (ixsum Xs Ys)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[rh_bose_signals]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `rh_bose_l (TT:(A)rh_bose)`; `ixsum Xs Ys`; `l:idx`]
         RH_BOSE_SHIFT_COST_SERIES_HOM_POWSER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(w:idx->(idx->num)->B) l IN ring_carrier (powser_ring (k:B ring) (ixsum Xs Ys)) /\
    (v:idx->(idx->num)->B) l IN ring_carrier (powser_ring k (ixsum Xs Ys)) /\
    rh_bose_powers (r:A ring) TT (SND (e:(idx->num)#(idx->num))) IN
    ring_carrier (rh_signal_ring r (rh_bose_l TT) (ixsum Xs Ys)) /\
    rh_signal_shift r (rh_bose_l TT) z (rh_bose_powers r TT (SND e)) IN
    ring_carrier (rh_signal_ring r (rh_bose_l TT) (ixsum Xs Ys))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_weights; RH_BOSE_WEIGHT_RING_APPLY; RH_BOSE_POWERS_IN;
      RH_SIGNAL_SHIFT; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul (k:B ring) ((w:idx->(idx->num)->B) l)
      (rh_bose_series pr l
         (rh_bose_powers (r:A ring) TT (SND (e:(idx->num)#(idx->num))))) IN
    ring_carrier (powser_ring k (ixsum Xs Ys)) /\
    poly_mul k ((v:idx->(idx->num)->B) l)
      (rh_bose_series pr l
         (rh_signal_shift r (rh_bose_l TT) z (rh_bose_powers r TT (SND e)))) IN
    ring_carrier (powser_ring k (ixsum Xs Ys))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_SERIES_BLOCKS_POWSER_MUL; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `A = poly_mul (k:B ring) ((w:idx->(idx->num)->B) l)
          (rh_bose_series pr l
             (rh_bose_powers (r:A ring) TT (SND (e:(idx->num)#(idx->num)))))` THEN
  ABBREV_TAC
   `Bv = poly_mul (k:B ring) ((v:idx->(idx->num)->B) l)
           (rh_bose_series pr l
              (rh_signal_shift (r:A ring) (rh_bose_l TT) z
                 (rh_bose_powers r TT (SND (e:(idx->num)#(idx->num))))))` THEN
  SUBGOAL_THEN `!c. ~(c IN ixsum Xs Ys) ==> FST (e:(idx->num)#(idx->num)) c = 0`
  ASSUME_TAC THENL
   [UNDISCH_TAC `e IN rh_bose_degrees (TT:(A)rh_bose)` THEN
    ASM_SIMP_TAC[rh_bose_degrees; rh_graded_degs; IN_ELIM_THM];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [rh_bose_entry] THEN
  MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `Xs:idx->bool`; `Ys:idx->bool`;
                 `z:idx->idx->(idx->num)->A`] RH_BOSE_SHIFT_COST_POWERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `\y. if y IN Ys
         then rh_bose_series pr (l:idx) ((z:idx->idx->(idx->num)->A) y):(idx->num)->B
         else poly_0 (k:B ring)`;
    `rh_mv_rename (k:B ring) (ixcase INL INR:idx->idx+idx) A`;
    `rh_mv_rename (k:B ring) (ixcase INL INR:idx->idx+idx) Bv`;
    `\x. FST (e:(idx->num)#(idx->num)) (ixinl x)`;
    `\y. FST (e:(idx->num)#(idx->num)) (ixinr y)`]
   RH_SLICES_HAS_SHIFT_COEFF_FORMULA) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:idx` THEN COND_CASES_TAC THENL
       [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV] THEN
        ASM_MESON_TAC[RH_BOSE_SHIFT_COST_SERIES_IN];
        MESON_TAC[POWSER_RING; RING_0]];
      ASM_SIMP_TAC[RH_MV_RENAME_IN_POWSER; IN_UNIV];
      MATCH_MP_TAC RH_BOSE_SHIFT_COST_HAS_SHIFT_CONGR THEN
      MAP_EVERY EXISTS_TAC
       [`\y. rh_bose_series pr (l:idx) ((z:idx->idx->(idx->num)->A) y):(idx->num)->B`;
        `Ys:idx->bool`] THEN
      ASM_SIMP_TAC[] THEN
      X_GEN_TAC `n:idx+idx->num` THEN DISCH_TAC THEN X_GEN_TAC `y:idx` THEN
      DISCH_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:B ring`; `ixcase INL INR:idx->idx+idx`; `A:(idx->num)->B`]
             RH_MV_RENAME_POLY_VARS) THEN
      MP_TAC(ISPECL [`k:B ring`;
                     `rh_mv_rename (k:B ring) (ixcase INL INR:idx->idx+idx) A`;
                     `n:idx+idx->num`] RH_BOSE_SHIFT_COST_VARS_SUBSET) THEN
      UNDISCH_TAC
       `(A:(idx->num)->B) IN ring_carrier (powser_ring k (ixsum Xs Ys))` THEN
      ASM_REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET; monomial_vars; IN_IMAGE] THEN
      ASM_SMT_TAC[TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `Xs:idx->bool` THEN
      ASM_REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN
      ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `Ys:idx->bool` THEN
      ASM_REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN
      ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM]];
    ALL_TAC] THEN
  REWRITE_TAC[rh_slices_has_sum] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin") MP_TAC) THEN
  MP_TAC(ISPECL [`k:B ring`; `Xs:idx->bool`; `Ys:idx->bool`; `Bv:(idx->num)->B`;
                 `\x. FST (e:(idx->num)#(idx->num)) (ixinl x)`;
                 `\y. FST (e:(idx->num)#(idx->num)) (ixinr y)`]
         RH_BOSE_SHIFT_COST_RENAME_COEFF) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `(Bv:(idx->num)->B) IN ring_carrier (powser_ring k (ixsum Xs Ys))` THEN
    ASM_SIMP_TAC[POWSER_RING; IN_ELIM_THM; TR_BASIC_IXINL_IN_IXSUM];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `rh_graded_sum_elim Xs Ys (\x. FST (e:(idx->num)#(idx->num)) (ixinl x))
      (\y. FST e (ixinr y)) = FST e`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_THM; rh_graded_sum_elim; TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `ring_homomorphism (r:A ring,k:B ring) (rh_pricing_map pr)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_pricing]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RH_BOSE_SHIFT_COST_TERM; RING_HOMOMORPHISM_RING_OF_NUM] THEN
  USE_THEN "fin" (MP_TAC o
    SPECL [`g:J->idx->num`; `ginv:(idx->num)->J`; `Ys:idx->bool`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] RH_BOSE_SHIFT_COST_JSUM)) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_SHIFT_COST_TERM_ZERO THEN
    EXISTS_TAC `Ys:idx->bool` THEN ASM_SIMP_TAC[RH_MV_RENAME_POWERSERIES];
    ASM_SIMP_TAC[]]);;

let RH_BOSE_SHIFT_COST_SUM_IXSUM = prove
 (`!(f:idx->real) X Y.
        FINITE X /\ FINITE Y
        ==> sum (ixsum X Y) f = sum X (\x. f (ixinl x)) + sum Y (\y. f (ixinr y))`,
  ASM_SMT_TAC[RH_BOSE_IXSUM_UNION_LEMMA; SUM_UNION; FINITE_IMAGE; SUM_IMAGE; TR_BASIC_IXSUM_INJ;
    o_DEF]);;

let RH_BOSE_SHIFT_COST_REQ = prove
 (`!(TT:(A)rh_bose) Xs Ys (e:(idx->num)#(idx->num)) jj.
        rh_bose_x TT = ixsum Xs Ys /\ (!y. ~(y IN Ys) ==> jj y = 0) /\
        e IN rh_graded_degs (rh_bose_x TT) (rh_bose_i TT)
        ==> ((\c. FST e c + rh_graded_sum_elim Xs Ys (\x. 0) jj c),
             rh_graded_sum_elim (rh_bose_i TT) Ys (SND e) jj) IN
            rh_graded_degs (rh_bose_x TT) (ixsum (rh_bose_i TT) Ys) /\
            (\y. SND ((\c. FST e c + rh_graded_sum_elim Xs Ys (\x. 0) jj c),
                      rh_graded_sum_elim (rh_bose_i TT) Ys (SND e) jj) (ixinr y)) =
            jj /\
            ((\c. FST e c + rh_graded_sum_elim Xs Ys (\x. 0) jj c),
             rh_graded_sum_elim (rh_bose_i TT) Ys (SND e) jj) =
            rh_graded_split_taps_symm (rh_bose_i TT) Ys
              (((\c. FST e c + rh_graded_sum_elim Xs Ys (\x. 0) jj c),SND e),jj)`,
  REPEAT GEN_TAC THEN ASM_SIMP_TAC[rh_graded_degs; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_graded_split_taps_symm; RH_BOSE_SUM_ELIM_IXCASE] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[rh_graded_sum_elim; ADD_CLAUSES];
    SIMP_TAC[rh_graded_sum_elim];
    ASM_SMT_TAC[]]);;

let RH_BOSE_SHIFT_COST_SCORE = prove
 (`!(r:A ring) TT Xs Ys (zz:idx->idx->(idx->num)->A) t (e:(idx->num)#(idx->num)) jj.
        rh_bose r TT /\ rh_bose_x TT = ixsum Xs Ys /\ FINITE Xs /\ FINITE Ys /\
        (!y. ~(y IN Ys) ==> jj y = 0) /\
        e IN rh_graded_degs (rh_bose_x TT) (rh_bose_i TT)
        ==> rh_bose_score
              (rh_bose_add_taps TT Ys (\y. rh_bose_row TT (ixinr y)) zz) t
              ((\c. FST e c + rh_graded_sum_elim Xs Ys (\x. 0) jj c),
               rh_graded_sum_elim (rh_bose_i TT) Ys (SND e) jj) =
            rh_bose_score TT t e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_SHIFT_COST_REQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC)) THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\c. FST (e:(idx->num)#(idx->num)) c + rh_graded_sum_elim Xs Ys (\x. 0) jj c),
     SND e) IN rh_graded_degs (rh_bose_x (TT:(A)rh_bose)) (rh_bose_i TT)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `e IN rh_graded_degs (rh_bose_x (TT:(A)rh_bose)) (rh_bose_i TT)` THEN
    ASM_SIMP_TAC[rh_graded_degs; IN_ELIM_THM; rh_graded_sum_elim; ADD_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `TT:(A)rh_bose`; `Ys:idx->bool`;
                 `\y. rh_bose_row (TT:(A)rh_bose) (ixinr y)`; `zz:idx->idx->(idx->num)->A`;
                 `t:real`;
                 `((\c. FST (e:(idx->num)#(idx->num)) c + rh_graded_sum_elim Xs Ys (\x. 0) jj c),
                   SND e)`; `jj:idx->num`] RH_BOSE_SCORE_ADD_TAPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RH_BOSE_SCORE_FINITE; TR_BASIC_FINITE_IXSUM] THEN
  SUBGOAL_THEN
   `sum {y | y IN Ys /\ ~(jj y = 0)}
        (\y. &(jj y) * rh_pair_b (rh_bose_row (TT:(A)rh_bose) (ixinr y))) =
    sum Ys (\y. &(jj y) * rh_pair_b (rh_bose_row TT (ixinr y)))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `y:idx` THEN ASM_CASES_TAC `(jj:idx->num) y = 0` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_ADD; REAL_ADD_RDISTRIB; RH_BOSE_SHIFT_COST_SUM_IXSUM;
    RH_BOSE_SUM_ELIM_IXCASE; REAL_MUL_LZERO; REAL_ADD_RID; SUM_ADD] THEN
  ASM_SMT_TAC[]);;

let RH_BOSE_SHIFT_COST_RING_OF_NUM_NPRODUCT = prove
 (`!(r:A ring) (f:K->num) s.
        FINITE s
        ==> ring_of_num r (nproduct s f) = ring_product r s (\i. ring_of_num r (f i))`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[NPRODUCT_CLAUSES; RING_PRODUCT_CLAUSES; RING_OF_NUM_1; RING_OF_NUM;
           RING_OF_NUM_MUL]);;

let RH_BOSE_SHIFT_COST_SEAT_DECODE = prove
 (`!(TT:(A)rh_bose) s c c'.
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_i TT) /\
        rh_view_rel (rh_bose_seat TT) s c c'
        ==> rh_bose_deg_decode TT c IN rh_bose_degrees TT /\
            rh_bose_deg_decode TT c' IN rh_bose_degrees TT /\
            (!x. x IN rh_bose_x TT /\ s = rh_pair_site (rh_bose_row TT x)
                 ==> FST (rh_bose_deg_decode TT c) x =
                     FST (rh_bose_deg_decode TT c') x) /\
            (!i. i IN rh_bose_i TT /\ s = rh_pair_site (rh_bose_loc TT i)
                 ==> SND (rh_bose_deg_decode TT c) i =
                     SND (rh_bose_deg_decode TT c') i)`,
  ASM_SMT_TAC[RH_VIEW_REL_IN; RH_BOSE_GATES_SEAT_CODE; RH_BOSE_SEAT_REL]);;

let RH_BOSE_SHIFT_COST_LOCAL_CORE = prove
 (`!(TT:(A)rh_bose) Xs Ys zz s dp dq up uq.
     rh_bose_x TT = ixsum Xs Ys /\ FINITE Xs /\ FINITE Ys /\ FINITE (rh_bose_i TT) /\
     dp IN rh_graded_degs (rh_bose_x TT) (rh_bose_i TT) /\
     dq IN rh_graded_degs (rh_bose_x TT) (rh_bose_i TT) /\
     up IN rh_graded_degs (rh_bose_x TT) (ixsum (rh_bose_i TT) Ys) /\
     uq IN rh_graded_degs (rh_bose_x TT) (ixsum (rh_bose_i TT) Ys) /\
     (!x. x IN rh_bose_x TT /\ s = rh_pair_site (rh_bose_row TT x)
          ==> FST dp x = FST dq x) /\
     (!i. i IN rh_bose_i TT /\ s = rh_pair_site (rh_bose_loc TT i)
          ==> SND dp i = SND dq i) /\
     (!i. i IN ixsum (rh_bose_i TT) Ys /\
          s = rh_pair_site (RESTRICTION (ixsum (rh_bose_i TT) Ys)
                              (ixcase (rh_bose_loc TT) (\y. rh_bose_row TT (ixinr y))) i)
          ==> SND up i = SND uq i)
     ==> rh_view_rel (rh_bose_seat (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (zz:idx->idx->(idx->num)->A))) s
           (rh_bose_deg_code (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (zz:idx->idx->(idx->num)->A)) (((\c. FST (dp:(idx->num)#(idx->num)) c + rh_graded_sum_elim Xs Ys (\x. 0) (\y. SND (up:(idx->num)#(idx->num)) (ixinr y)) c),rh_graded_sum_elim (rh_bose_i (TT:(A)rh_bose)) Ys (SND dp) (\y. SND up (ixinr y))))) (rh_bose_deg_code (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (zz:idx->idx->(idx->num)->A)) (((\c. FST (dq:(idx->num)#(idx->num)) c + rh_graded_sum_elim Xs Ys (\x. 0) (\y. SND (uq:(idx->num)#(idx->num)) (ixinr y)) c),rh_graded_sum_elim (rh_bose_i (TT:(A)rh_bose)) Ys (SND dq) (\y. SND uq (ixinr y)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!d:(idx->num)#(idx->num).
      d IN rh_graded_degs (rh_bose_x (TT:(A)rh_bose)) (ixsum (rh_bose_i TT) Ys)
      ==> !y. ~(y IN Ys) ==> SND d (ixinr y) = 0`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_graded_degs; IN_ELIM_THM; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`TT:(A)rh_bose`; `Xs:idx->bool`; `Ys:idx->bool`;
                 `dp:(idx->num)#(idx->num)`; `\y. SND (up:(idx->num)#(idx->num)) (ixinr y)`]
         RH_BOSE_SHIFT_COST_REQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))] THEN
  MP_TAC(ISPECL [`TT:(A)rh_bose`; `Xs:idx->bool`; `Ys:idx->bool`;
                 `dq:(idx->num)#(idx->num)`; `\y. SND (uq:(idx->num)#(idx->num)) (ixinr y)`]
         RH_BOSE_SHIFT_COST_REQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))] THEN
  MP_TAC(ISPECL [`rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (zz:idx->idx->(idx->num)->A)`; `s:real^2`; `((\c. FST (dp:(idx->num)#(idx->num)) c + rh_graded_sum_elim Xs Ys (\x. 0) (\y. SND (up:(idx->num)#(idx->num)) (ixinr y)) c),rh_graded_sum_elim (rh_bose_i (TT:(A)rh_bose)) Ys (SND dp) (\y. SND up (ixinr y)))`; `((\c. FST (dq:(idx->num)#(idx->num)) c + rh_graded_sum_elim Xs Ys (\x. 0) (\y. SND (uq:(idx->num)#(idx->num)) (ixinr y)) c),rh_graded_sum_elim (rh_bose_i (TT:(A)rh_bose)) Ys (SND dq) (\y. SND uq (ixinr y)))`] RH_BOSE_SEAT_REL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_SHIFT_COST_FIELDS; TR_BASIC_FINITE_IXSUM];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_SHIFT_COST_FIELDS];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RH_BOSE_SHIFT_COST_FIELDS] THEN ASM_SMT_TAC[TR_BASIC_IN_IXSUM;
    RH_BOSE_SUM_ELIM_IXCASE; RESTRICTION; TR_BASIC_IXCASE]);;

let RH_BOSE_SHIFT_COST_LOCAL = prove
 (`!(r:A ring) TT Xs Ys z (g:J->idx->num) ginv.
     rh_bose r TT /\ rh_bose_x TT = ixsum Xs Ys /\ FINITE Xs /\ FINITE Ys /\
     (!j y. ~(y IN Ys) ==> g j y = 0) /\
     (!jj. (!y. ~(y IN Ys) ==> jj y = 0) ==> g (ginv jj) = jj)
     ==> rh_view_le
           (rh_view_comap
              (rh_view_carrier (rh_view_prod (rh_bose_seat (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) y)))) (rh_bose_seat (rh_bose_shift (r:A ring) (TT:(A)rh_bose) (z:idx->idx->(idx->num)->A)))))
              (rh_bose_seat (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) y))))
              (\p. rh_bose_deg_code (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) y))) (((\c. FST (rh_bose_deg_decode (rh_bose_shift (r:A ring) (TT:(A)rh_bose) (z:idx->idx->(idx->num)->A)) (ixsnd p)) c + rh_graded_sum_elim Xs Ys (\x. 0) ((g:J->idx->num) ((ginv:(idx->num)->J) (\y. SND (rh_bose_deg_decode (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) y))) (ixfst p)) (ixinr y)))) c),rh_graded_sum_elim (rh_bose_i (TT:(A)rh_bose)) Ys (SND (rh_bose_deg_decode (rh_bose_shift (r:A ring) (TT:(A)rh_bose) (z:idx->idx->(idx->num)->A)) (ixsnd p))) ((g:J->idx->num) ((ginv:(idx->num)->J) (\y. SND (rh_bose_deg_decode (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) y))) (ixfst p)) (ixinr y))))))))
           (rh_view_prod (rh_bose_seat (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) y)))) (rh_bose_seat (rh_bose_shift (r:A ring) (TT:(A)rh_bose) (z:idx->idx->(idx->num)->A))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose)) /\ FINITE (rh_bose_x TT)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXSUM; rh_bose]; ALL_TAC] THEN
  REWRITE_TAC[rh_view_le; RH_VIEW_REL_COMAP] THEN
  MAP_EVERY X_GEN_TAC [`s:real^2`; `p:idx`; `q:idx`] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(MATCH_MP RH_VIEW_REL_IN th) THEN
                       ASM_REWRITE_TAC[] THEN MP_TAC th) THEN
  REWRITE_TAC[RH_VIEW_REL_PROD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) y))`; `s:real^2`; `ixfst (p:idx)`; `ixfst (q:idx)`]
         RH_BOSE_SHIFT_COST_SEAT_DECODE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_SHIFT_COST_FIELDS; TR_BASIC_FINITE_IXSUM];
    REWRITE_TAC[RH_BOSE_SHIFT_COST_FIELDS] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`rh_bose_shift (r:A ring) (TT:(A)rh_bose) (z:idx->idx->(idx->num)->A)`; `s:real^2`; `ixsnd (p:idx)`; `ixsnd (q:idx)`]
         RH_BOSE_SHIFT_COST_SEAT_DECODE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RH_BOSE_SHIFT_COST_FIELDS] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[RH_BOSE_SHIFT_COST_FIELDS; rh_bose_degrees] THEN STRIP_TAC] THEN
  FIRST_ASSUM(let tm = `rh_bose_x (TT:(A)rh_bose) = ixsum Xs Ys` in fun th ->
    if concl th = tm
    then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th else NO_TAC) THEN
  SUBGOAL_THEN
   `!d:(idx->num)#(idx->num).
      d IN rh_graded_degs (ixsum Xs Ys) (ixsum (rh_bose_i (TT:(A)rh_bose)) Ys)
      ==> (g:J->idx->num) ((ginv:(idx->num)->J) (\y. SND d (ixinr y))) =
          (\y. SND d (ixinr y))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_graded_degs; IN_ELIM_THM; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_SHIFT_COST_LOCAL_CORE]);;

let RH_BOSE_SHIFT_COST_PURE = prove
 (`!(r:A ring) TT Xs Ys z (g:J->idx->num) ginv.
     rh_bose r TT /\ rh_bose_x TT = ixsum Xs Ys /\ FINITE Xs /\ FINITE Ys /\
     (!jj. (!y. ~(y IN Ys) ==> jj y = 0) ==> g (ginv jj) = jj)
     ==> rh_view_pure r (rh_view_prod (rh_view_center (rh_bose_label (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) y))))) (rh_view_prod (rh_bose_seat (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) y)))) (rh_bose_seat (rh_bose_shift (r:A ring) (TT:(A)rh_bose) (z:idx->idx->(idx->num)->A)))))
           (\c0. ring_of_num r
                  (tr_finsupp_choose
                     (monomial_mul (\y. FST (rh_bose_deg_decode (rh_bose_shift (r:A ring) (TT:(A)rh_bose) (z:idx->idx->(idx->num)->A)) (ixsnd (ixsnd c0))) (ixinr y))
                        (g (ginv (\y. SND (rh_bose_deg_decode (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) y))) (ixfst (ixsnd c0))) (ixinr y)))))
                     (\y. FST (rh_bose_deg_decode (rh_bose_shift (r:A ring) (TT:(A)rh_bose) (z:idx->idx->(idx->num)->A)) (ixsnd (ixsnd c0))) (ixinr y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose)) /\ FINITE (rh_bose_x TT)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXSUM; rh_bose]; ALL_TAC] THEN
  MATCH_MP_TAC RH_VIEW_PURE_CONGR THEN
  EXISTS_TAC
   `\c0. ring_product (r:A ring) Ys
          (\y. ring_of_num r
                 (binom(FST (rh_bose_deg_decode (rh_bose_shift (r:A ring) (TT:(A)rh_bose) (z:idx->idx->(idx->num)->A)) (ixsnd (ixsnd c0))) (ixinr y) + SND (rh_bose_deg_decode (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) y))) (ixfst (ixsnd c0))) (ixinr y),
                        FST (rh_bose_deg_decode (rh_bose_shift (r:A ring) (TT:(A)rh_bose) (z:idx->idx->(idx->num)->A)) (ixsnd (ixsnd c0))) (ixinr y))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_PURE_PROD THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_VIEW_HAS_PURE THEN
    EXISTS_TAC `rh_pair_site (rh_bose_row (TT:(A)rh_bose) (ixinr y))` THEN
    REWRITE_TAC[RING_OF_NUM; rh_view_has; RH_VIEW_REL_PROD] THEN
    MAP_EVERY X_GEN_TAC [`p:idx`; `q:idx`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) y))`; `rh_pair_site (rh_bose_row (TT:(A)rh_bose) (ixinr y))`;
                   `ixfst (ixsnd (p:idx))`; `ixfst (ixsnd (q:idx))`]
           RH_BOSE_SHIFT_COST_SEAT_DECODE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RH_BOSE_SHIFT_COST_FIELDS; TR_BASIC_FINITE_IXSUM];
      REWRITE_TAC[RH_BOSE_SHIFT_COST_FIELDS] THEN STRIP_TAC] THEN
    ASM_SMT_TAC[RH_BOSE_SHIFT_COST_SEAT_DECODE; RH_BOSE_SHIFT_COST_FIELDS; TR_BASIC_IXINL_IN_IXSUM;
      RESTRICTION; TR_BASIC_IXCASE];
    ALL_TAC] THEN
  X_GEN_TAC `c0:idx` THEN
  REWRITE_TAC[RH_VIEW_REL_PROD; RH_VIEW_REL_CENTER; TR_BASIC_IN_IXPROD] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  MP_TAC(ISPECL
         [`rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y))
           (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl
            ((z:idx->idx->(idx->num)->A) y))`; `x':idx`]
         RH_BOSE_GATES_SEAT_CODE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_SHIFT_COST_FIELDS; TR_BASIC_FINITE_IXSUM];
    REWRITE_TAC[RH_BOSE_SHIFT_COST_FIELDS; rh_graded_degs;
                IN_ELIM_THM] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL
         [`rh_bose_shift (r:A ring) (TT:(A)rh_bose)
           (z:idx->idx->(idx->num)->A)`; `y':idx`]
         RH_BOSE_GATES_SEAT_CODE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RH_BOSE_SHIFT_COST_FIELDS] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[RH_BOSE_SHIFT_COST_FIELDS; rh_bose_degrees; rh_graded_degs;
                IN_ELIM_THM] THEN STRIP_TAC] THEN
  ABBREV_TAC
   `dU = rh_bose_deg_decode (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y))
          (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl (z y))) x'` THEN
  ABBREV_TAC `dS = rh_bose_deg_decode (rh_bose_shift (r:A ring) TT z) y'` THEN
  ASM_SIMP_TAC[TR_BASIC_IXINL_IN_IXSUM; tr_finsupp_choose; monomial_mul] THEN
  SUBGOAL_THEN
   `nproduct (monomial_vars (\y. FST (dS:(idx->num)#(idx->num)) (ixinr y)))
      (\i. binom (FST dS (ixinr i) + SND (dU:(idx->num)#(idx->num)) (ixinr i),FST dS (ixinr i))) =
    nproduct Ys (\i. binom (FST dS (ixinr i) + SND dU (ixinr i),FST dS (ixinr i)))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NPRODUCT_SUPERSET THEN
    REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM;
      binom];
    ASM_SIMP_TAC[RH_BOSE_SHIFT_COST_RING_OF_NUM_NPRODUCT]]);;

let RH_BOSE_SHIFT_COST_CORE = prove
 (`!(r:A ring) (k:B ring) pr t TT Xs Ys z w v (g:J->idx->num) ginv.
     rh_pricing r k pr /\ &0 < t /\
     rh_bose r TT /\ rh_bose_x TT = ixsum Xs Ys /\
     FINITE (rh_bose_l TT) /\ FINITE Xs /\ FINITE Ys /\
     (!y. y IN Ys
          ==> z y IN ring_carrier (rh_signal_ring r (rh_bose_l TT) Xs)) /\
     (!y. y IN Ys
          ==> rh_bose_taps r TT
                (rh_signal_rename r (rh_bose_l TT) ixinl (z y))
                (rh_bose_row TT (ixinr y))) /\
     w IN ring_carrier (rh_bose_weights k TT) /\
     v IN ring_carrier (rh_bose_weights k TT) /\
     (!l p. l IN rh_bose_l TT /\ p IN ring_carrier (rh_bose_signals r TT)
            ==> rh_slices_has_shift k (\y. rh_bose_series pr l (z y))
                  (rh_mv_rename k (ixcase INL INR:idx->idx+idx)
                     (poly_mul k (w l) (rh_bose_series pr l p)))
                  (rh_mv_rename k (ixcase INL INR:idx->idx+idx)
                     (poly_mul k (v l)
                        (rh_bose_series pr l
                           (rh_signal_shift r (rh_bose_l TT) z p))))) /\
     (!j y. ~(y IN Ys) ==> g j y = 0) /\ (!j. ginv (g j) = j) /\
     (!jj. (!y. ~(y IN Ys) ==> jj y = 0) ==> g (ginv jj) = jj)
     ==> lib_ereal_le (rh_bose_press k (rh_bose_shift r TT z) pr t v)
                      (rh_bose_press k TT pr t w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose)) /\ FINITE (rh_bose_x TT)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[TR_BASIC_FINITE_IXSUM; rh_bose]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN Ys
        ==> rh_signal_rename (r:A ring) (rh_bose_l (TT:(A)rh_bose)) ixinl ((z:idx->idx->(idx->num)->A) y) IN
            ring_carrier (rh_bose_signals r TT)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rh_bose_signals] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (Xs:idx->bool)` THEN
    ASM_SIMP_TAC[RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_bose (r:A ring) (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) y))) /\ rh_bose r (rh_bose_shift (r:A ring) (TT:(A)rh_bose) (z:idx->idx->(idx->num)->A))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_ADD_TAPS; RH_BOSE_SHIFT];
    ALL_TAC] THEN
  MATCH_MP_TAC LIB_EREAL_LE_TRANS THEN
  EXISTS_TAC `rh_bose_press (k:B ring) (rh_bose_add_taps (TT:(A)rh_bose) Ys (\y. rh_bose_row TT (ixinr y)) (\y. rh_signal_rename (r:A ring) (rh_bose_l TT) ixinl ((z:idx->idx->(idx->num)->A) y))) (pr:pricing) t (w:idx->(idx->num)->B)` THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_BOSE_PRESS_MONO_SAME_ROWS; RH_BOSE_SHIFT_COST_FIELDS;
      RH_BOSE_EMBEDS_DOT_ADD_TAPS; RH_BOSE_EMBEDS_REFL; RH_SIGNAL_RENAME_ID; rh_bose_signals]] THEN
  MATCH_MP_TAC RH_BOSE_PRESS_LE_BRANCH THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `\(e:(idx->num)#(idx->num)) (j:J). ((\c. FST e c + rh_graded_sum_elim Xs Ys (\x. 0) ((g:J->idx->num) j) c),rh_graded_sum_elim (rh_bose_i (TT:(A)rh_bose)) Ys (SND e) (g j))`; `\d:(idx->num)#(idx->num). (ginv:(idx->num)->J) (\y. SND d (ixinr y))`; `\(l:idx) (e:(idx->num)#(idx->num)) (j:J). ring_of_num (r:A ring) (tr_finsupp_choose (monomial_mul (\y. FST e (ixinr y)) ((g:J->idx->num) j)) (\y. FST e (ixinr y)))`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[RH_BOSE_SHIFT_COST_FIELDS];
    ASM_REWRITE_TAC[RH_BOSE_SHIFT_COST_FIELDS];
    ASM_SIMP_TAC[RH_BOSE_SHIFT_COST_FIELDS; TR_BASIC_FINITE_IXSUM];
    ASM_SIMP_TAC[RH_BOSE_SHIFT_COST_FIELDS; TR_BASIC_FINITE_IXSUM];
    ASM_REWRITE_TAC[RH_BOSE_SHIFT_COST_FIELDS];
    ASM_REWRITE_TAC[RH_BOSE_SHIFT_COST_FIELDS];
    REWRITE_TAC[RH_BOSE_SHIFT_COST_FIELDS; rh_bose_degrees] THEN
    ASM_SIMP_TAC[RH_BOSE_SHIFT_COST_REQ];
    REWRITE_TAC[RING_OF_NUM];
    REWRITE_TAC[RH_BOSE_SHIFT_COST_FIELDS; RH_VIEW_LE_REFL];
    REWRITE_TAC[RH_BOSE_SHIFT_COST_FIELDS; rh_bose_degrees] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`TT:(A)rh_bose`; `Xs:idx->bool`; `Ys:idx->bool`;
                   `e:(idx->num)#(idx->num)`; `(g:J->idx->num) j`]
           RH_BOSE_SHIFT_COST_REQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]] THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RH_BOSE_SHIFT_COST_LOCAL];
    ASM_SIMP_TAC[RH_BOSE_SHIFT_COST_PURE];
    REWRITE_TAC[RH_BOSE_SHIFT_COST_FIELDS] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL RH_BOSE_SHIFT_COST_ENTRY_SUM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    REWRITE_TAC[RH_BOSE_SHIFT_COST_FIELDS] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL RH_BOSE_SHIFT_COST_ENTRY_SUM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ASM_SIMP_TAC[RH_BOSE_SHIFT_COST_FIELDS; rh_bose_degrees; RH_BOSE_SHIFT_COST_SCORE;
      rh_bose_score; REAL_LE_REFL]]);;

let RH_BOSE_SHIFT_COST_COUNT = prove
 (`!Ys:idx->bool.
        FINITE Ys /\ ~(Ys = {})
        ==> ?f:num->idx->num.
              {jj | !y. ~(y IN Ys) ==> jj y = 0} = IMAGE f (:num) /\
              (!m n. f m = f n ==> m = n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COUNTABLE_AS_INJECTIVE_IMAGE THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COUNTABLE_SUBSET THEN
    EXISTS_TAC `{f:idx->num | IMAGE f Ys SUBSET (:num) /\
                              {x | ~(f x = (\y:idx. 0) x)} SUBSET Ys /\
                              FINITE {x | ~(f x = (\y:idx. 0) x)}}` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[COUNTABLE_RESTRICTED_FUNSPACE; FINITE_IMP_COUNTABLE; NUM_COUNTABLE];
      ASM_SMT_TAC[FINITE_SUBSET]];
    FIRST_X_ASSUM(X_CHOOSE_TAC `y0:idx` o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    MATCH_MP_TAC INFINITE_SUPERSET THEN
    EXISTS_TAC `IMAGE (\n:num. \y:idx. if y = y0 then n else 0) (:num)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[INFINITE_IMAGE_INJ; num_INFINITE];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
      ASM_MESON_TAC[]]]);;

let RH_BOSE_SHIFT_COST = prove
 (`!(r:A ring) (k:B ring) pr t TT Xs Ys z w v.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ rh_bose_x TT = ixsum Xs Ys /\
        FINITE (rh_bose_l TT) /\ FINITE Xs /\ FINITE Ys /\
        (!y. y IN Ys
             ==> z y IN ring_carrier (rh_signal_ring r (rh_bose_l TT) Xs)) /\
        (!y. y IN Ys
             ==> rh_bose_taps r TT
                   (rh_signal_rename r (rh_bose_l TT) ixinl (z y))
                   (rh_bose_row TT (ixinr y))) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        v IN ring_carrier (rh_bose_weights k TT) /\
        (!l p. l IN rh_bose_l TT /\ p IN ring_carrier (rh_bose_signals r TT)
               ==> rh_slices_has_shift k (\y. rh_bose_series pr l (z y))
                     (rh_mv_rename k (ixcase INL INR:idx->idx+idx)
                        (poly_mul k (w l) (rh_bose_series pr l p)))
                     (rh_mv_rename k (ixcase INL INR:idx->idx+idx)
                        (poly_mul k (v l)
                           (rh_bose_series pr l
                              (rh_signal_shift r (rh_bose_l TT) z p)))))
        ==> lib_ereal_le (rh_bose_press k (rh_bose_shift r TT z) pr t v)
                         (rh_bose_press k TT pr t w)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `Ys:idx->bool = {}` THENL
   [MATCH_MP_TAC(INST_TYPE [`:1`,`:J`] RH_BOSE_SHIFT_COST_CORE) THEN
    MAP_EVERY EXISTS_TAC [`Xs:idx->bool`; `Ys:idx->bool`;
                          `\j:1. \y:idx. 0`; `\jj:idx->num. one`] THEN
    ASM_SMT_TAC[one];
    MP_TAC(SPEC_ALL RH_BOSE_SHIFT_COST_COUNT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:num->idx->num` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC(INST_TYPE [`:num`,`:J`] RH_BOSE_SHIFT_COST_CORE) THEN
    MAP_EVERY EXISTS_TAC [`Xs:idx->bool`; `Ys:idx->bool`; `f:num->idx->num`;
                          `\jj:idx->num. @n:num. f n = jj`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `{jj:idx->num | !y. ~(y IN Ys) ==> jj y = 0} = IMAGE f (:num)` THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN ASM_SMT_TAC[]]);;
