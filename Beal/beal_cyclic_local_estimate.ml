(* ========================================================================= *)
(* Beal's conjecture, the bridge, second half: THE LOCAL BRIDGE. The slope   *)
(* of the row of the cover at a flag near a target row, and from it and      *)
(* from the inactive case the local bridge (the theorem                      *)
(* BEAL_CYCLIC_LOCAL_BRIDGE).                                                *)
(*                                                                           *)
(* BEAL_CYCLIC_LOCAL_BRIDGE is proved from the statements of this file and   *)
(* of Beal/beal_cyclic_local_witness.ml, _local_inactive.ml, _directions.ml  *)
(* and of the first half of the bridge, by the three cases of the local      *)
(* predicate (inactive: BEAL_CYCLIC_SHAPE_WITNESS_INACTIVE of                *)
(* Beal/beal_cyclic_local_inactive.ml; active:                               *)
(* BEAL_CYCLIC_SHAPE_ACTIVE_SLOPE and BEAL_CYCLIC_SHAPE_WITNESS_MARK; light: *)
(* BEAL_CYCLIC_SHAPE_ACTIVE_SLOPE and BEAL_CYCLIC_SHAPE_WITNESS_ZERO).       *)
(*                                                                           *)
(* Representation: Beal/beal_cyclic_jets.ml, Beal/beal_spectral.ml,          *)
(* Beal/beal_cyclic_directions.ml.                                           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - BEAL_CYCLIC_SHAPE_TARGET_ROW_CROSS_EQ is an identity of complex         *)
(*   numbers under the two equations of the target row; it needs no          *)
(*   absolute value (the predicate beal_cyclic_shape_target_row carries      *)
(*   p f, which are not used).                                               *)
(* - No typing hypotheses on w, x, z, mm, pp: see the headers of             *)
(*   Beal/beal_cyclic_directions.ml and Beal/beal_cyclic_local_nearest.ml    *)
(*   (the predicates contain that their elements are algebraic).             *)
(* - The statement of BEAL_CYCLIC_LOCAL_BRIDGE: w is algebraic because it    *)
(*   is a root of the shape, z algebraic is a hypothesis, t = z pow n; the   *)
(*   prime with its absolute value is beal_pabs p f, and &1 < q is a         *)
(*   hypothesis.                                                             *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_directions.ml,                                   *)
(* Beal/beal_cyclic_local_inactive.ml and through them the whole local       *)
(* bridge; Beal/beal_cyclic_shape.ml, Beal/beal_cyclic_local_root.ml         *)
(* (BEAL_CYCLIC_SHAPE_VF_LE, _DEPTH_POS, the jets of det w and vel w:        *)
(* _ROOT_JET_DET, _ROOT_JET_VEL), Beal/beal_cyclic_jets_algebra.ml (the      *)
(* calculus of beal_jbound).                                                 *)
(* Used in Beal/beal_cyclic_bridge_bounds.ml                                 *)
(* (BEAL_CYCLIC_BRIDGE_CHOOSE_FLAGS cites BEAL_CYCLIC_LOCAL_BRIDGE).         *)
(* The proofs.                                                               *)
(* - BEAL_CYCLIC_SHAPE_TARGET_ROW_CROSS_EQ, _TARGET_ROW_PIVOT_ERR: the ring  *)
(*   identities are BEAL_CYCLIC_LOCAL_ESTIMATE_CROSS_ALG and _PIVOT_ALG,     *)
(*   applied to the two equations of the target row and to the determinant   *)
(*   of the flag cast to complex numbers.                                    *)
(* - BEAL_CYCLIC_SHAPE_TARGET_ROW_SLOPE: the cancellation of the content is  *)
(*   BEAL_CYCLIC_LOCAL_ESTIMATE_DIV_CANCEL, which holds also when the pivot  *)
(*   vanishes (inv(Cx(&0)) = Cx(&0)).                                        *)
(* - The indices of the jet bounds are brought to the syntactic form of the  *)
(*   calculus lemmas by real arithmetic.                                     *)
(* Auxiliary lemmas: BEAL_CYCLIC_LOCAL_ESTIMATE_CROSS_ALG, _PIVOT_ALG,       *)
(* _DIV_CANCEL.                                                              *)
(* Priority: num (every binder is annotated).                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cyclic_directions.ml";;
needs "Beal/beal_cyclic_local_inactive.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* The ring identities of BEAL_CYCLIC_SHAPE_TARGET_ROW_CROSS_EQ and          *)
(* _TARGET_ROW_PIVOT_ERR, and the cancellation of the content in the slope   *)
(* (it holds also when the denominator vanishes).                            *)
let BEAL_CYCLIC_LOCAL_ESTIMATE_CROSS_ALG = prove
 (`!(w:complex) (v:complex) (x:complex) (z:complex) (mm:complex)
    (a0:complex) (a1:complex).
        Cx(&1) - x = mm * a0 /\ w + v * x = mm * a1
        ==> mm * (a0 * (w + v * z) - a1 * (Cx(&1) - z)) =
            (w + v) * (z - x)`,
  CONV_TAC COMPLEX_RING);;

let BEAL_CYCLIC_LOCAL_ESTIMATE_PIVOT_ALG = prove
 (`!(w:complex) (v:complex) (x:complex) (z:complex) (mm:complex)
    (a0:complex) (a1:complex) (b0:complex) (b1:complex).
        a0 * b1 - a1 * b0 = Cx(&1) /\
        Cx(&1) - x = mm * a0 /\ w + v * x = mm * a1
        ==> ((Cx(&1) - z) * b1 - (w + v * z) * b0) - mm =
            (z - x) * (--b1 - v * b0)`,
  CONV_TAC COMPLEX_RING);;

let BEAL_CYCLIC_LOCAL_ESTIMATE_DIV_CANCEL = prove
 (`!(m:complex) (c:complex) (q:complex) (d:complex).
        ~(m = Cx(&0)) /\ m * c = d ==> c / q = d / (m * q)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[complex_div; COMPLEX_INV_MUL] THEN
  SPEC_TAC(`inv q:complex`,`r:complex`) THEN GEN_TAC THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

let BEAL_CYCLIC_SHAPE_TARGET_ROW_CROSS_EQ = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (w:complex) (x:complex)
    (b:bool) (fl:beal_flag) (mm:complex) (z:complex).
        beal_cyclic_shape_target_row s p f w x b fl mm
        ==> mm * beal_spectral_flag_cross fl (beal_cyclic_shape_row s w z) =
            beal_cyclic_shape_det s w * (z - x)`,
  ASM_SMT_TAC[beal_cyclic_shape_target_row; beal_spectral_flag_cross;
    BEAL_CYCLIC_SHAPE_ROW_ZERO; BEAL_CYCLIC_SHAPE_ROW_ONE;
    beal_cyclic_shape_det; BEAL_CYCLIC_LOCAL_ESTIMATE_CROSS_ALG]);;

let BEAL_CYCLIC_SHAPE_TARGET_ROW_PIVOT_ERR = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (w:complex) (x:complex)
    (b:bool) (fl:beal_flag) (mm:complex) (z:complex) (t:real).
        beal_pabs p f /\
        beal_cyclic_shape_target_row s p f w x b fl mm /\
        beal_cyclic_shape_root s w /\
        beal_jbound p f (z - x) t (t - &1)
        ==> beal_jbound p f
              (beal_spectral_flag_pivot fl (beal_cyclic_shape_row s w z) -
               mm) t (t - &1)`,
  (* BEAL_JBOUND_MUL_LOSS for x * y at the bounds a and 0 with the loss 1 *)
  let mul_loss x y a : tactic =
    MP_TAC(SPECL [`p:num`; `f:complex->real`; x; y; a; `&0:real`; `&1:real`]
      BEAL_JBOUND_MUL_LOSS) THEN
    REWRITE_TAC[REAL_ADD_RID; REAL_ARITH `(t:real) + &0 - &1 = t - &1`] THEN
    DISCH_THEN MATCH_MP_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_cyclic_shape_target_row]) THEN
  SUBGOAL_THEN
   `beal_spectral_flag_pivot fl (beal_cyclic_shape_row s w z) - mm =
    (z - x) *
    (--Cx(real_of_int(SND(beal_spectral_flag_beta fl))) -
     beal_cyclic_shape_vel s w *
     Cx(real_of_int(FST(beal_spectral_flag_beta fl))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_spectral_flag_pivot; BEAL_CYCLIC_SHAPE_ROW_ZERO;
                BEAL_CYCLIC_SHAPE_ROW_ONE] THEN
    MATCH_MP_TAC BEAL_CYCLIC_LOCAL_ESTIMATE_PIVOT_ALG THEN
    MAP_EVERY EXISTS_TAC
     [`Cx(real_of_int(FST(beal_spectral_flag_alpha fl)))`;
      `Cx(real_of_int(SND(beal_spectral_flag_alpha fl)))`] THEN
    ASM_SMT_TAC[BEAL_SPECTRAL_FLAG_DET; CX_SUB; CX_MUL];
    ALL_TAC] THEN
  mul_loss `z - x:complex`
   `--Cx(real_of_int(SND(beal_spectral_flag_beta fl))) -
    beal_cyclic_shape_vel s w *
    Cx(real_of_int(FST(beal_spectral_flag_beta fl)))` `t:real` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_JBOUND_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_JBOUND_NEG; BEAL_JBOUND_MONO; BEAL_JBOUND_INTCAST];
    mul_loss `beal_cyclic_shape_vel s w`
     `Cx(real_of_int(FST(beal_spectral_flag_beta fl)))` `&0:real` THEN
    ASM_SMT_TAC[BEAL_JBOUND_MONO; BEAL_CYCLIC_SHAPE_ROOT_JET_VEL;
      BEAL_CYCLIC_SHAPE_VD_LE; BEAL_JBOUND_INTCAST]]);;

let BEAL_CYCLIC_SHAPE_DENOM = prove
 (`!(p:num) (f:complex->real) (mm:complex) (pp:complex) (t:real) (r:real)
    (dl:real).
        beal_pabs p f /\ beal_cyclic_shape_content p f mm r dl /\
        beal_jbound p f (pp - mm) t (t - &1) /\ r <= dl /\ dl < t
        ==> beal_jexact p f (mm * pp) (&2 * r) (&2 * r - &1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_shape_content] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(mm:complex) * pp = mm pow 2 + mm * (pp - mm)` SUBST1_TAC
  THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JEXACT_MONO THEN
  EXISTS_TAC
   `min (&2 * r - &1)
        (min (r + t - &1) (t + &2 * r - dl - &1)):real` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JEXACT_ADD_OF_LT THEN EXISTS_TAC `r + t:real` THEN
    ASM_SMT_TAC[BEAL_JBOUND_MUL; BEAL_JEXACT_BOUND];
    ASM_REAL_ARITH_TAC]);;

let BEAL_CYCLIC_SHAPE_TARGET_ROW_SLOPE = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (w:complex) (x:complex)
    (b:bool) (fl:beal_flag) (mm:complex) (z:complex) (m:real).
        beal_pabs p f /\
        beal_cyclic_shape_target_row s p f w x b fl mm /\
        beal_cyclic_shape_root s w /\
        beal_jbound p f (z - x)
          (m - beal_cyclic_shape_wild s p)
          (m - beal_cyclic_shape_wild s p - &1) /\
        beal_cyclic_shape_vd s p < m - beal_cyclic_shape_wild s p
        ==> beal_jbound p f
              (beal_spectral_flag_slope fl (beal_cyclic_shape_row s w z))
              (beal_cyclic_shape_depth s p b m)
              (beal_cyclic_shape_depth s p b m - &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_cyclic_shape_target_row]) THEN
  MP_TAC(SPECL
   [`p:num`; `f:complex->real`; `mm:complex`;
    `beal_spectral_flag_pivot fl (beal_cyclic_shape_row s w z)`;
    `m - beal_cyclic_shape_wild s p`; `beal_cyclic_shape_vf s p b`;
    `beal_cyclic_shape_vd s p`] BEAL_CYCLIC_SHAPE_DENOM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_CYCLIC_SHAPE_VF_LE;
      BEAL_CYCLIC_SHAPE_TARGET_ROW_PIVOT_ERR];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `beal_spectral_flag_slope fl (beal_cyclic_shape_row s w z) =
    ((z - x) * beal_cyclic_shape_det s w) /
    (mm * beal_spectral_flag_pivot fl (beal_cyclic_shape_row s w z))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_spectral_flag_slope;
     BEAL_CYCLIC_LOCAL_ESTIMATE_DIV_CANCEL; COMPLEX_MUL_SYM;
     BEAL_CYCLIC_SHAPE_TARGET_ROW_CROSS_EQ; BEAL_VEXACT_NE;
       beal_cyclic_shape_content; beal_jexact];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cyclic_shape_depth s p b m =
    (m - beal_cyclic_shape_wild s p + beal_cyclic_shape_vd s p) -
    &2 * beal_cyclic_shape_vf s p b`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_cyclic_shape_depth] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JBOUND_DIV_LOSS THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`p:num`; `f:complex->real`; `z - x:complex`;
    `beal_cyclic_shape_det s w`; `m - beal_cyclic_shape_wild s p`;
    `beal_cyclic_shape_vd s p`; `&1:real`] BEAL_JBOUND_MUL_LOSS) THEN
  REWRITE_TAC[REAL_ARITH `(a:real) + c - &1 = (a + c) - &1`] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[BEAL_JEXACT_BOUND;
    BEAL_CYCLIC_SHAPE_ROOT_JET_DET]);;

let BEAL_CYCLIC_SHAPE_ACTIVE_SLOPE = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (w:complex) (z:complex)
    (b:bool) (m:real).
        beal_pabs p f /\ beal_cyclic_shape_root s w /\
        beal_jbound p f (z pow (beal_cyclic_shape_n s) -
                         beal_cyclic_shape_eps b) m (m - &1) /\
        beal_cyclic_shape_vd s p < m - beal_cyclic_shape_wild s p /\
        ~(z pow (beal_cyclic_shape_n s) = beal_cyclic_shape_eps b)
        ==> beal_cyclic_shape_corr s f w z =
            beal_cyclic_shape_vf s p b * log(&p) /\
            f(z pow (beal_cyclic_shape_n s) - beal_cyclic_shape_eps b) < &1 /\
            ?fl:beal_flag.
                 beal_cyclic_shape_penalty s fl =
                 beal_cyclic_shape_weight_log s b /\
                 ~(beal_spectral_flag_pivot fl
                     (beal_cyclic_shape_row s w z) = Cx(&0)) /\
                 ~(beal_spectral_flag_cross fl
                     (beal_cyclic_shape_row s w z) = Cx(&0)) /\
                 beal_jbound p f
                   (beal_spectral_flag_slope fl
                      (beal_cyclic_shape_row s w z))
                   (beal_cyclic_shape_depth s p b m)
                   (beal_cyclic_shape_depth s p b m - &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_VD_NONNEG) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_WILD_NONNEG) THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_EXISTS_NEAR_TARGET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:complex` (X_CHOOSE_THEN `fl:beal_flag`
   (X_CHOOSE_THEN `mm:complex` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_cyclic_shape_target_row]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_cyclic_shape_content]) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_TARGET_ROW_SLOPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(INST [`m - beal_cyclic_shape_wild s p`,`t:real`]
    (SPEC_ALL BEAL_CYCLIC_SHAPE_TARGET_ROW_PIVOT_ERR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_vexact p f
      (beal_spectral_flag_pivot fl (beal_cyclic_shape_row s w z))
      (beal_cyclic_shape_vf s p b)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `beal_spectral_flag_pivot fl (beal_cyclic_shape_row s w z) =
      mm + (beal_spectral_flag_pivot fl (beal_cyclic_shape_row s w z) - mm)`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_VEXACT_ADD_OF_LT THEN
    EXISTS_TAC `m - beal_cyclic_shape_wild s p` THEN
    ASM_SMT_TAC[beal_jexact; beal_jbound; BEAL_CYCLIC_SHAPE_VF_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_vexact p f z (&0)` ASSUME_TAC THENL
   [SUBGOAL_THEN `z:complex = x + (z - x)` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_VEXACT_ADD_OF_LT THEN
    EXISTS_TAC `m - beal_cyclic_shape_wild s p` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_EXACT_TARGET) THEN
      ASM_SIMP_TAC[beal_jexact];
      ASM_SMT_TAC[beal_jbound];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(beal_spectral_flag_pivot fl (beal_cyclic_shape_row s w z) = Cx(&0))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_VEXACT_NE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(INST [`&0:real`,`t:real`; `beal_cyclic_shape_vf s p b`,`b:real`]
      (SPEC_ALL BEAL_CYCLIC_SHAPE_CORR_EQ)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[BEAL_CYCLIC_SHAPE_ROOT_ALGEBRAIC];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `beal_spectral_flag_cross fl (beal_cyclic_shape_row s w z) =
        beal_spectral_flag_slope fl (beal_cyclic_shape_row s w z) *
        beal_spectral_flag_pivot fl (beal_cyclic_shape_row s w z)`
      SUBST1_TAC THENL
       [REWRITE_TAC[beal_spectral_flag_slope] THEN
        UNDISCH_TAC
         `~(beal_spectral_flag_pivot fl (beal_cyclic_shape_row s w z) =
            Cx(&0))` THEN
        CONV_TAC COMPLEX_FIELD;
        ALL_TAC] THEN
      MP_TAC(SPECL
       [`p:num`; `f:complex->real`;
        `beal_spectral_flag_slope fl (beal_cyclic_shape_row s w z)`;
        `beal_spectral_flag_pivot fl (beal_cyclic_shape_row s w z)`;
        `&0:real`; `beal_cyclic_shape_vf s p b`] BEAL_VBOUND_MUL) THEN
      REWRITE_TAC[REAL_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[BEAL_VEXACT_BOUND] THEN
      MATCH_MP_TAC BEAL_VBOUND_MONO THEN
      EXISTS_TAC `beal_cyclic_shape_depth s p b m` THEN
      ASM_SMT_TAC[beal_jbound; BEAL_CYCLIC_SHAPE_DEPTH_POS];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[REAL_ARITH `min (&0) (&0) = &0`; REAL_SUB_RZERO]];
    ASM_SMT_TAC[BEAL_VEXACT_NORM_LT; BEAL_PABS_CLAUSES; BEAL_VEXACT_ONE;
      beal_jbound];
    EXISTS_TAC `fl:beal_flag` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_TARGET_ROW_CROSS_EQ) THEN
    ASM_SMT_TAC[COMPLEX_ENTIRE; COMPLEX_SUB_0; BEAL_VEXACT_NE;
      BEAL_CYCLIC_SHAPE_ROOT_VAL_DET]]);;

(* The local bridge, from the statements above *)
let BEAL_CYCLIC_LOCAL_BRIDGE = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (q:real)
     (w:complex) (z:complex) (t:complex) (d:real).
        beal_pabs p f /\ &1 < q /\
        beal_cyclic_shape_root s w /\
        z IN ring_carrier algebraic_numbers /\
        z pow (beal_cyclic_shape_n s) = t /\
        ~(t = Cx(&0)) /\ ~(t = Cx(&1)) /\ ~(t = --Cx(&1)) /\
        beal_cyclic_shape_local s p f q t d
        ==> beal_cyclic_shape_corr s f w z <=
            beal_cyclic_shape_vd s p * log(&p) /\
            ?fl. beal_spectral_flag_fits_local p f fl
                   (beal_cyclic_shape_row s w z) /\
                 beal_cyclic_credible fl (beal_cyclic_shape_penalty s fl) q
                   (d * log(&p) - &2 * beal_cyclic_shape_corr s f w z) /\
                 (&0 < beal_spectral_flag_w fl
                  ==> ~(beal_spectral_flag_cross fl
                          (beal_cyclic_shape_row s w z) = Cx(&0))) /\
                 (~(p = beal_cyclic_shape_n s) /\
                  f(t - Cx(&1)) = &1 /\ f(t + Cx(&1)) = &1
                  ==> d <= &0 /\ (d = &0 ==> beal_spectral_flag_null fl))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_eq o concl)) THEN
  SUBGOAL_THEN `beal_cyclic_shape_witness s p f q w z d` MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[beal_cyclic_shape_witness]] THEN
  SUBGOAL_THEN
   `!b:bool. ~(z pow (beal_cyclic_shape_n s) = beal_cyclic_shape_eps b)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cyclic_shape_eps];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_cyclic_shape_local]) THEN
  DISCH_THEN(DISJ_CASES_THEN2 MP_TAC (DISJ_CASES_THEN MP_TAC)) THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_WITNESS_INACTIVE];
    DISCH_THEN(X_CHOOSE_THEN `b:bool` (X_CHOOSE_THEN `m:real`
     (X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `d':real` STRIP_ASSUME_TAC)))) THEN
    MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_ACTIVE_SLOPE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `fl:beal_flag` STRIP_ASSUME_TAC))) THEN
    MATCH_MP_TAC BEAL_CYCLIC_SHAPE_WITNESS_MARK THEN
    MAP_EVERY EXISTS_TAC
     [`beal_cyclic_shape_vf s p b`; `fl:beal_flag`; `c:real`; `d':real`;
      `b:bool`] THEN
    ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_VF_LE; BEAL_CYCLIC_SHAPE_WEIGHT_LOG_NONNEG;
      BEAL_JBOUND_MONO];
    DISCH_THEN(X_CHOOSE_THEN `b:bool` (X_CHOOSE_THEN `m:real`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_ACTIVE_SLOPE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `fl:beal_flag` STRIP_ASSUME_TAC))) THEN
    MATCH_MP_TAC BEAL_CYCLIC_SHAPE_WITNESS_ZERO THEN
    MAP_EVERY EXISTS_TAC [`beal_cyclic_shape_vf s p b`; `fl:beal_flag`] THEN
    ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_VF_LE; BEAL_JBOUND_MONO;
      BEAL_CYCLIC_SHAPE_DEPTH_POS]]);;

type_invention_error := false;;
