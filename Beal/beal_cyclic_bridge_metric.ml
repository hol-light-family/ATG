(* ========================================================================= *)
(* Beal's conjecture, the bridge, second half: the metric of a shape. The    *)
(* Hermitian form Q of the shape on pairs of complex numbers, the target     *)
(* matrix (the normalized Gram matrix of the cover), and the limit of the    *)
(* fees of a flag along matrices that converge to the target after scaling:  *)
(* the fee tends to the penalty of the flag                                  *)
(* (BEAL_CYCLIC_SHAPE_TENDSTO_FEES).                                         *)
(*                                                                           *)
(*   beal_cyclic_shape_d s            the unscaled discriminant length D     *)
(*   beal_cyclic_shape_q s y          the form Q                             *)
(*   beal_cyclic_shape_target s       the target matrix                      *)
(*   beal_cyclic_shape_adj_quad fl M  a adj(M) a^T for the first row a of    *)
(*                                    the flag fl                            *)
(*   beal_cyclic_bridge_msmul r M     the multiple of a matrix by a scalar   *)
(*   beal_cyclic_bridge_mtendsto M L  the sequence M of matrices tends to L  *)
(* Theorems: BEAL_CYCLIC_SHAPE_D_POS, _D_SQ, _DELTA_EQ; _Q_POS, _Q_SMUL,     *)
(* _Q_CONJ, _Q_ROW, _Q_ALPHA; _PENALTY_EQ, _WEDGE_LE;                        *)
(* _DET_TARGET; _ADJ_QUAD_TARGET, _ADJ_QUAD_SMUL; _LOGDET_SMUL, _FEE_EQ;     *)
(* _TENDSTO_FEES.                                                            *)
(*                                                                           *)
(* Encoding (as in Beal/beal_spectral.ml).                                   *)
(* - A vector is a pair y:complex#complex.                                   *)
(* - A complex 2 by 2 matrix is the pair of its rows,                        *)
(*   M:(complex#complex)#(complex#complex); the determinant is               *)
(*   beal_spectral_det2 M. Scalar multiplication and convergence of a        *)
(*   sequence of matrices have no constant in the tree: they are             *)
(*   beal_cyclic_bridge_msmul and beal_cyclic_bridge_mtendsto (entrywise).   *)
(* - The first row al = beal_spectral_flag_alpha fl of a flag, as a complex  *)
(*   vector, is (Cx(real_of_int(FST al)),Cx(real_of_int(SND al))).           *)
(* - BEAL_CYCLIC_SHAPE_TENDSTO_FEES is stated for sequences (it is used for  *)
(*   sequences only: BEAL_CYCLIC_BRIDGE_STABLE_LE of                         *)
(*   Beal/beal_cyclic_bridge_frame.ml). That r i is eventually positive is   *)
(*   ?n0. !i. n0 <= i ==> &0 < r i.                                          *)
(* - Logarithms: the logarithm of the norm of a determinant or of an         *)
(*   adjugate form is lib_rlog where no hypothesis makes the argument        *)
(*   nonzero (BEAL_CYCLIC_SHAPE_TENDSTO_FEES: the matrices M i may be        *)
(*   singular for small i), and log where a hypothesis does                  *)
(*   (BEAL_CYCLIC_SHAPE_LOGDET_SMUL, _FEE_EQ: the norms are nonzero;         *)
(*   log (r i) in _TENDSTO_FEES: only the tail of the sequence matters for   *)
(*   a limit, and r i is eventually positive).                               *)
(* - beal_cyclic_shape_adj_quad is the numerator of the second term of       *)
(*   beal_spectral_flag_fee (a M^-1 a^T written with the adjugate,           *)
(*   Beal/beal_spectral.ml).                                                 *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_shape.ml (the shape),                            *)
(* Beal/beal_cyclic_local_bridge.ml (the penalty),                           *)
(* Beal/beal_spectral_basic.ml (flags, the fee).                             *)
(* The proofs.                                                               *)
(* - BEAL_CYCLIC_SHAPE_Q_ROW: the identity                                   *)
(*   |1 - z|^2 + |1 + z|^2 = 2 + 2 |z|^2 is proved through real and          *)
(*   imaginary parts (COMPLEX_SQNORM).                                       *)
(* - BEAL_CYCLIC_SHAPE_WEDGE_LE: from the real lemma                         *)
(*   BEAL_CYCLIC_BRIDGE_METRIC_WEDGE_REAL.                                   *)
(* - BEAL_CYCLIC_SHAPE_LOGDET_SMUL, _FEE_EQ: the determinant of a multiple   *)
(*   is BEAL_CYCLIC_BRIDGE_METRIC_DET_SMUL; the nonvanishing of the          *)
(*   determinant and of the adjugate form of M itself is read off the        *)
(*   hypotheses once (BEAL_CYCLIC_BRIDGE_METRIC_DET_POS, _ADJ_POS).          *)
(* - BEAL_CYCLIC_SHAPE_TENDSTO_FEES: the determinant and the adjugate form   *)
(*   converge by the limits of the entries                                   *)
(*   (BEAL_CYCLIC_BRIDGE_METRIC_DET_LIM, _ADJ_LIM); the logarithm of the     *)
(*   norm along a sequence with a nonzero limit is                           *)
(*   BEAL_CYCLIC_BRIDGE_METRIC_LOG_NORM_LIM; the passage to the tail of a    *)
(*   sequence is REALLIM_TRANSFORM_EVENTUALLY.                               *)
(* Priority: num (every binder is annotated).                                *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 30 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cyclic_shape.ml";;
needs "Beal/beal_cyclic_local_bridge.ml";;
needs "Beal/beal_spectral_basic.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* The unscaled discriminant length *)
let beal_cyclic_shape_d = new_definition
 `beal_cyclic_shape_d (s:beal_cyclic_shape) =
        sqrt(&4 - &(beal_cyclic_shape_e s) pow 2)`;;

let BEAL_CYCLIC_SHAPE_D_POS = prove
 (`!s:beal_cyclic_shape. &0 < beal_cyclic_shape_d s`,
  ASM_SMT_TAC[beal_cyclic_shape_d; beal_cyclic_shape_INDUCT;
    beal_cyclic_shape_e; SQRT_POS_LT]);;

let BEAL_CYCLIC_SHAPE_D_SQ = prove
 (`!s:beal_cyclic_shape.
        beal_cyclic_shape_d s pow 2 = &4 - &(beal_cyclic_shape_e s) pow 2`,
  ASM_SMT_TAC[beal_cyclic_shape_d; beal_cyclic_shape_INDUCT;
    beal_cyclic_shape_e; SQRT_POW_2]);;

let BEAL_CYCLIC_SHAPE_DELTA_EQ = prove
 (`!s:beal_cyclic_shape.
        beal_cyclic_shape_delta s = log(beal_cyclic_shape_d s)`,
  REWRITE_TAC[beal_cyclic_shape_delta; beal_cyclic_shape_d]);;

(* The squared norm of a complex row *)
let beal_cyclic_shape_q = new_definition
 `beal_cyclic_shape_q (s:beal_cyclic_shape) (y:complex#complex) =
        ((beal_cyclic_shape_d s * norm(FST y)) pow 2 +
         norm(Cx(&2) * SND y + Cx(&(beal_cyclic_shape_e s)) * FST y) pow 2) /
        (&2 * beal_cyclic_shape_d s)`;;

let BEAL_CYCLIC_SHAPE_Q_POS = prove
 (`!(s:beal_cyclic_shape) (y:complex#complex).
        ~(y = (Cx(&0),Cx(&0))) ==> &0 < beal_cyclic_shape_q s y`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; beal_cyclic_shape_q] THEN
  MAP_EVERY X_GEN_TAC [`s:beal_cyclic_shape`; `a:complex`; `b:complex`] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_D_POS) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC REAL_LT_DIV THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  ASM_CASES_TAC `a = Cx(&0)` THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ &0 < y ==> &0 < x + y`) THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_POW_LT THEN
    REWRITE_TAC[COMPLEX_NORM_NZ] THEN
    UNDISCH_TAC `~(a = Cx(&0) /\ b = Cx(&0))` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ASM_SMT_TAC[REAL_LE_POW_2; REAL_LT_MUL; COMPLEX_NORM_NZ]]);;

let BEAL_CYCLIC_SHAPE_Q_SMUL = prove
 (`!(s:beal_cyclic_shape) (a:complex) (y:complex#complex).
        beal_cyclic_shape_q s (a * FST y,a * SND y) =
        norm a pow 2 * beal_cyclic_shape_q s y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_shape_q] THEN
  SUBGOAL_THEN
   `Cx(&2) * a * SND(y:complex#complex) +
    Cx(&(beal_cyclic_shape_e s)) * a * FST y =
    a * (Cx(&2) * SND y + Cx(&(beal_cyclic_shape_e s)) * FST y)`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; real_div] THEN CONV_TAC REAL_RING);;

let BEAL_CYCLIC_SHAPE_Q_CONJ = prove
 (`!(s:beal_cyclic_shape) (y:complex#complex).
        beal_cyclic_shape_q s (cnj(FST y),cnj(SND y)) =
        beal_cyclic_shape_q s y`,
  ASM_SMT_TAC[beal_cyclic_shape_q; CNJ_ADD; CNJ_MUL; CNJ_CX;
    COMPLEX_NORM_CNJ]);;

let BEAL_CYCLIC_SHAPE_Q_ROW = prove
 (`!(s:beal_cyclic_shape) (w:complex) (z:complex).
        beal_cyclic_shape_root s w
        ==> beal_cyclic_shape_q s (beal_cyclic_shape_row s w z) =
            beal_cyclic_shape_d s * (&1 + norm z pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_cyclic_shape_q; beal_cyclic_shape_row] THEN
  SUBGOAL_THEN
   `Cx(&2) * (w - (--w - Cx(&(beal_cyclic_shape_e s))) * z) +
    Cx(&(beal_cyclic_shape_e s)) * (Cx(&1) - z) =
    (Cx(&2) * w + Cx(&(beal_cyclic_shape_e s))) * (Cx(&1) + z)`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; REAL_POW_MUL] THEN
  SUBGOAL_THEN
   `norm(Cx(&2) * w + Cx(&(beal_cyclic_shape_e s))) pow 2 =
    beal_cyclic_shape_d s pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_POW] THEN
    SUBGOAL_THEN
     `(Cx(&2) * w + Cx(&(beal_cyclic_shape_e s))) pow 2 =
      Cx(--(beal_cyclic_shape_d s pow 2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[BEAL_CYCLIC_SHAPE_D_SQ] THEN
      REWRITE_TAC[CX_NEG; CX_SUB; CX_POW] THEN
      UNDISCH_TAC `beal_cyclic_shape_root s w` THEN
      REWRITE_TAC[beal_cyclic_shape_root] THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NEG; REAL_ABS_POW;
                  REAL_POW2_ABS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(Cx(&1) - z) pow 2 + norm(Cx(&1) + z) pow 2 =
    &2 + &2 * norm(z:complex) pow 2`
  MP_TAC THENL
   [REWRITE_TAC[COMPLEX_SQNORM; RE_SUB; RE_ADD; IM_SUB; IM_ADD; RE_CX;
                IM_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_D_POS) THEN
  CONV_TAC REAL_FIELD);;

let BEAL_CYCLIC_SHAPE_Q_ALPHA = prove
 (`!(s:beal_cyclic_shape) (fl:beal_flag).
        beal_cyclic_shape_q s
          (Cx(real_of_int(FST(beal_spectral_flag_alpha fl))),
           Cx(real_of_int(SND(beal_spectral_flag_alpha fl)))) =
        (&2 * (real_of_int(FST(beal_spectral_flag_alpha fl)) pow 2 +
               &(beal_cyclic_shape_e s) *
               real_of_int(FST(beal_spectral_flag_alpha fl)) *
               real_of_int(SND(beal_spectral_flag_alpha fl)) +
               real_of_int(SND(beal_spectral_flag_alpha fl)) pow 2)) /
        beal_cyclic_shape_d s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_shape_q; GSYM CX_MUL;
    GSYM CX_ADD; COMPLEX_NORM_CX; REAL_POW_MUL; REAL_POW2_ABS] THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_D_SQ) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_SHAPE_D_POS) THEN
  CONV_TAC REAL_FIELD);;

let BEAL_CYCLIC_SHAPE_PENALTY_EQ = prove
 (`!(s:beal_cyclic_shape) (fl:beal_flag).
        beal_cyclic_shape_penalty s fl =
        log(beal_cyclic_shape_q s
              (Cx(real_of_int(FST(beal_spectral_flag_alpha fl))),
               Cx(real_of_int(SND(beal_spectral_flag_alpha fl))))) / &2`,
  ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_Q_POS; BEAL_SPECTRAL_FLAG_ALPHA_NE_ZERO;
    BEAL_CYCLIC_SHAPE_Q_ALPHA; BEAL_CYCLIC_SHAPE_D_POS; REAL_LT_RDIV_EQ;
    beal_cyclic_shape_penalty; BEAL_CYCLIC_SHAPE_DELTA_EQ;
    LOG_DIV; LOG_MUL]);;

(* The real inequality behind BEAL_CYCLIC_SHAPE_WEDGE_LE: Cauchy-Schwarz     *)
(* for the pairs (a,b), (dd,c) after scaling by d                            *)
let BEAL_CYCLIC_BRIDGE_METRIC_WEDGE_REAL = prove
 (`!(d:real) (a:real) (b:real) (c:real) (dd:real) (w:real).
        &0 < d /\ &0 <= w /\ &2 * w <= a * dd + b * c
        ==> w pow 2 <=
            ((d * a) pow 2 + b pow 2) / (&2 * d) *
            ((d * c) pow 2 + dd pow 2) / (&2 * d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(&2 * d * w) pow 2 <=
    ((d * a) pow 2 + b pow 2) * ((d * c) pow 2 + dd pow 2)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `((d * a) * dd + b * (d * c)) pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_LE_MUL];
        MATCH_MP_TAC(REAL_ARITH
         `d * (&2 * w) <= d * (a * dd + b * c)
          ==> &2 * d * w <= (d * a) * dd + b * (d * c)`) THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
      MP_TAC(SPEC `((d:real) * a) * (d * c) - b * dd` REAL_LE_POW_2) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(u:real) (v:real).
        u / (&2 * d) * v / (&2 * d) = (u * v) / (&2 * d) pow 2`
   (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN
    UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT]);;

let BEAL_CYCLIC_SHAPE_WEDGE_LE = prove
 (`!(s:beal_cyclic_shape) (x:complex#complex) (y:complex#complex).
        norm(FST x * SND y - SND x * FST y) pow 2 <=
        beal_cyclic_shape_q s x * beal_cyclic_shape_q s y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_shape_q] THEN
  MATCH_MP_TAC BEAL_CYCLIC_BRIDGE_METRIC_WEDGE_REAL THEN
  REWRITE_TAC[BEAL_CYCLIC_SHAPE_D_POS; NORM_POS_LE] THEN
  SUBGOAL_THEN
   `&2 * norm(FST x * SND y - SND x * FST(y:complex#complex)) =
    norm(FST(x:complex#complex) *
         (Cx(&2) * SND y + Cx(&(beal_cyclic_shape_e s)) * FST y) -
         (Cx(&2) * SND x + Cx(&(beal_cyclic_shape_e s)) * FST x) * FST y)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `norm(Cx(&2) * (FST x * SND y - SND x *
      FST(y:complex#complex)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM];
      AP_TERM_TAC THEN CONV_TAC COMPLEX_RING];
    REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN CONV_TAC NORM_ARITH]);;

(* The target graph matrix after normalization to determinant one,           *)
(* (1 / D) (2, -e; -e, 2)                                                    *)
let beal_cyclic_shape_target = new_definition
 `beal_cyclic_shape_target (s:beal_cyclic_shape) =
        ((inv(Cx(beal_cyclic_shape_d s)) * Cx(&2),
          inv(Cx(beal_cyclic_shape_d s)) * --Cx(&(beal_cyclic_shape_e s))),
         (inv(Cx(beal_cyclic_shape_d s)) * --Cx(&(beal_cyclic_shape_e s)),
          inv(Cx(beal_cyclic_shape_d s)) * Cx(&2)))`;;

let BEAL_CYCLIC_SHAPE_DET_TARGET = prove
 (`!s:beal_cyclic_shape.
        beal_spectral_det2 (beal_cyclic_shape_target s) = Cx(&1)`,
  GEN_TAC THEN REWRITE_TAC[beal_spectral_det2; beal_cyclic_shape_target] THEN
  SUBGOAL_THEN
   `~(Cx(beal_cyclic_shape_d s) = Cx(&0)) /\
    Cx(beal_cyclic_shape_d s) pow 2 =
    Cx(&4) - Cx(&(beal_cyclic_shape_e s)) pow 2`
  MP_TAC THENL
   [ASM_SMT_TAC[CX_POW; CX_SUB; CX_INJ; BEAL_CYCLIC_SHAPE_D_SQ;
     BEAL_CYCLIC_SHAPE_D_POS];
    CONV_TAC COMPLEX_FIELD]);;

(* The multiple of a 2 by 2 matrix by a scalar *)
let beal_cyclic_bridge_msmul = new_definition
 `beal_cyclic_bridge_msmul (r:complex)
                           (M:(complex#complex)#(complex#complex)) =
        ((r * FST(FST M),r * SND(FST M)),(r * FST(SND M),r * SND(SND M)))`;;

(* A sequence of 2 by 2 matrices tends to a matrix (entrywise) *)
let beal_cyclic_bridge_mtendsto = new_definition
 `beal_cyclic_bridge_mtendsto (M:num->(complex#complex)#(complex#complex))
                              (L:(complex#complex)#(complex#complex)) <=>
        ((\i. FST(FST(M i))) --> FST(FST L)) sequentially /\
        ((\i. SND(FST(M i))) --> SND(FST L)) sequentially /\
        ((\i. FST(SND(M i))) --> FST(SND L)) sequentially /\
        ((\i. SND(SND(M i))) --> SND(SND L)) sequentially`;;

(* a adj(M) a^T for the first row a of the flag *)
let beal_cyclic_shape_adj_quad = new_definition
 `beal_cyclic_shape_adj_quad (fl:beal_flag)
                             (M:(complex#complex)#(complex#complex)) =
        Cx(real_of_int(FST(beal_spectral_flag_alpha fl))) pow 2 *
        SND(SND M) -
        Cx(real_of_int(FST(beal_spectral_flag_alpha fl))) *
        Cx(real_of_int(SND(beal_spectral_flag_alpha fl))) *
        (SND(FST M) + FST(SND M)) +
        Cx(real_of_int(SND(beal_spectral_flag_alpha fl))) pow 2 *
        FST(FST M)`;;

let BEAL_CYCLIC_SHAPE_ADJ_QUAD_TARGET = prove
 (`!(s:beal_cyclic_shape) (fl:beal_flag).
        beal_cyclic_shape_adj_quad fl (beal_cyclic_shape_target s) =
        Cx(beal_cyclic_shape_q s
             (Cx(real_of_int(FST(beal_spectral_flag_alpha fl))),
              Cx(real_of_int(SND(beal_spectral_flag_alpha fl)))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_CYCLIC_SHAPE_Q_ALPHA; beal_cyclic_shape_adj_quad;
    beal_cyclic_shape_target; CX_DIV; CX_MUL; CX_ADD; CX_POW] THEN
  SUBGOAL_THEN `~(Cx(beal_cyclic_shape_d s) = Cx(&0))` MP_TAC THENL
   [ASM_SMT_TAC[CX_INJ; BEAL_CYCLIC_SHAPE_D_POS];
    CONV_TAC COMPLEX_FIELD]);;

let BEAL_CYCLIC_SHAPE_ADJ_QUAD_SMUL = prove
 (`!(fl:beal_flag) (r:complex) (M:(complex#complex)#(complex#complex)).
        beal_cyclic_shape_adj_quad fl (beal_cyclic_bridge_msmul r M) =
        r * beal_cyclic_shape_adj_quad fl M`,
  REWRITE_TAC[beal_cyclic_shape_adj_quad; beal_cyclic_bridge_msmul] THEN
  CONV_TAC COMPLEX_RING);;

(* The determinant of a multiple, and what the hypotheses of                 *)
(* BEAL_CYCLIC_SHAPE_LOGDET_SMUL and _FEE_EQ give for the matrix itself      *)
let BEAL_CYCLIC_BRIDGE_METRIC_DET_SMUL = prove
 (`!(r:complex) (M:(complex#complex)#(complex#complex)).
        beal_spectral_det2(beal_cyclic_bridge_msmul r M) =
        r pow 2 * beal_spectral_det2 M`,
  REWRITE_TAC[beal_spectral_det2; beal_cyclic_bridge_msmul] THEN
  CONV_TAC COMPLEX_RING);;

let BEAL_CYCLIC_BRIDGE_METRIC_DET_POS = prove
 (`!(r:real) (M:(complex#complex)#(complex#complex)).
        ~(norm(beal_spectral_det2(beal_cyclic_bridge_msmul (Cx r) M)) = &0)
        ==> &0 < norm(beal_spectral_det2 M)`,
  ASM_SMT_TAC[BEAL_CYCLIC_BRIDGE_METRIC_DET_SMUL; COMPLEX_ENTIRE;
    COMPLEX_NORM_ZERO;
    COMPLEX_NORM_NZ]);;

let BEAL_CYCLIC_BRIDGE_METRIC_ADJ_POS = prove
 (`!(fl:beal_flag) (r:real) (M:(complex#complex)#(complex#complex)).
        ~(norm(beal_cyclic_shape_adj_quad fl
                 (beal_cyclic_bridge_msmul (Cx r) M)) = &0)
        ==> &0 < norm(beal_cyclic_shape_adj_quad fl M)`,
  ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_ADJ_QUAD_SMUL; COMPLEX_ENTIRE;
    COMPLEX_NORM_ZERO; COMPLEX_NORM_NZ]);;

let BEAL_CYCLIC_SHAPE_LOGDET_SMUL = prove
 (`!(r:real) (M:(complex#complex)#(complex#complex)).
        &0 < r /\
        ~(norm(beal_spectral_det2(beal_cyclic_bridge_msmul (Cx r) M)) = &0)
        ==> log(norm(beal_spectral_det2(beal_cyclic_bridge_msmul (Cx r) M))) =
            &2 * log r + log(norm(beal_spectral_det2 M))`,
  ASM_SMT_TAC[BEAL_CYCLIC_BRIDGE_METRIC_DET_POS;
    BEAL_CYCLIC_BRIDGE_METRIC_DET_SMUL; COMPLEX_NORM_MUL; COMPLEX_NORM_POW;
    COMPLEX_NORM_CX; LOG_MUL; REAL_POW_LT; LOG_POW]);;

let BEAL_CYCLIC_SHAPE_FEE_EQ = prove
 (`!(fl:beal_flag) (r:real) (M:(complex#complex)#(complex#complex)).
        &0 < r /\
        ~(norm(beal_spectral_det2(beal_cyclic_bridge_msmul (Cx r) M)) = &0) /\
        ~(norm(beal_cyclic_shape_adj_quad fl
                 (beal_cyclic_bridge_msmul (Cx r) M)) = &0)
        ==> beal_spectral_flag_fee fl M =
            log(norm(beal_cyclic_shape_adj_quad fl
                       (beal_cyclic_bridge_msmul (Cx r) M))) / &2 -
            log(norm(beal_spectral_det2
                       (beal_cyclic_bridge_msmul (Cx r) M))) / &4`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_LOGDET_SMUL;
    BEAL_CYCLIC_BRIDGE_METRIC_DET_POS; BEAL_CYCLIC_BRIDGE_METRIC_ADJ_POS;
    BEAL_CYCLIC_SHAPE_ADJ_QUAD_SMUL; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
    beal_spectral_flag_fee; beal_cyclic_shape_adj_quad; COMPLEX_NORM_DIV;
    LIB_RLOG_DIV; LIB_RLOG_POS; LOG_MUL]);;

(* Lemmas for BEAL_CYCLIC_SHAPE_TENDSTO_FEES: the determinant and the        *)
(* adjugate form along a convergent sequence of matrices, and the logarithm  *)
(* of the norm along a sequence with a nonzero limit                         *)
let BEAL_CYCLIC_BRIDGE_METRIC_DET_LIM = prove
 (`!(P:num->(complex#complex)#(complex#complex))
    (L:(complex#complex)#(complex#complex)).
        beal_cyclic_bridge_mtendsto P L
        ==> ((\i. beal_spectral_det2(P i)) --> beal_spectral_det2 L)
            sequentially`,
  ASM_SIMP_TAC[beal_cyclic_bridge_mtendsto; beal_spectral_det2; LIM_SUB;
    LIM_COMPLEX_MUL]);;

let BEAL_CYCLIC_BRIDGE_METRIC_ADJ_LIM = prove
 (`!(fl:beal_flag) (P:num->(complex#complex)#(complex#complex))
    (L:(complex#complex)#(complex#complex)).
        beal_cyclic_bridge_mtendsto P L
        ==> ((\i. beal_cyclic_shape_adj_quad fl (P i)) -->
             beal_cyclic_shape_adj_quad fl L) sequentially`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cyclic_bridge_mtendsto; beal_cyclic_shape_adj_quad] THEN
  STRIP_TAC THEN MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_SUB THEN ASM_SIMP_TAC[LIM_COMPLEX_LMUL; LIM_ADD];
    MATCH_MP_TAC LIM_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]]);;

let BEAL_CYCLIC_BRIDGE_METRIC_LOG_NORM_LIM = prove
 (`!(f:num->complex) (l:complex).
        (f --> l) sequentially /\ ~(l = Cx(&0))
        ==> ((\i. log(norm(f i))) ---> log(norm l)) sequentially /\
            ?n1:num. !i. n1 <= i ==> ~(norm(f i) = &0)`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[REALLIM_REAL_CONTINUOUS_FUNCTION; REAL_CONTINUOUS_AT_LOG;
      COMPLEX_NORM_NZ; LIM_NORM; TENDSTO_REAL; o_DEF];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LIM_SEQUENTIALLY]) THEN
    DISCH_THEN(MP_TAC o SPEC `norm(l:complex)`) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_NZ] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n1:num` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:num` THEN
    MATCH_MP_TAC MONO_IMP THEN
    REWRITE_TAC[COMPLEX_NORM_ZERO; GSYM COMPLEX_VEC_0] THEN
    CONV_TAC NORM_ARITH]);;

(* The limit of the fees (for sequences: see the header) *)
let BEAL_CYCLIC_SHAPE_TENDSTO_FEES = prove
 (`!(s:beal_cyclic_shape) (M:num->(complex#complex)#(complex#complex))
    (r:num->real).
        (?n0:num. !i. n0 <= i ==> &0 < r i) /\
        beal_cyclic_bridge_mtendsto
          (\i. beal_cyclic_bridge_msmul (Cx(r i)) (M i))
          (beal_cyclic_shape_target s)
        ==> ((\i. lib_rlog(norm(beal_spectral_det2(M i))) / &2 + log(r i))
             ---> &0) sequentially /\
            !fl:beal_flag.
                ((\i. beal_spectral_flag_fee fl (M i)) --->
                 beal_cyclic_shape_penalty s fl) sequentially`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `n0:num`) ASSUME_TAC) THEN
  (* hd: the norms of the determinants of P i = r i M i tend to 1 *)
  MP_TAC(ISPECL
   [`\i:num. beal_spectral_det2
               (beal_cyclic_bridge_msmul (Cx(r i))
                  ((M:num->(complex#complex)#(complex#complex)) i))`;
    `Cx(&1)`] BEAL_CYCLIC_BRIDGE_METRIC_LOG_NORM_LIM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_BRIDGE_METRIC_DET_LIM;
     BEAL_CYCLIC_SHAPE_DET_TARGET; CX_INJ];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; LOG_1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hd") (X_CHOOSE_TAC `n1:num`)) THEN
  CONJ_TAC THENL
   [USE_THEN "hd" (MP_TAC o SPEC `inv(&2)` o MATCH_MP REALLIM_RMUL) THEN
    REWRITE_TAC[REAL_MUL_LZERO; GSYM real_div] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REALLIM_TRANSFORM_EVENTUALLY) THEN
    ASM_SMT_TAC[EVENTUALLY_SEQUENTIALLY; BEAL_CYCLIC_BRIDGE_METRIC_DET_POS;
      BEAL_CYCLIC_SHAPE_LOGDET_SMUL; LIB_RLOG_POS];
    ALL_TAC] THEN
  (* ha: the norms of the adjugate forms tend to b = Q alpha > 0 *)
  X_GEN_TAC `fl:beal_flag` THEN
  REWRITE_TAC[BEAL_CYCLIC_SHAPE_PENALTY_EQ] THEN
  MP_TAC(ISPECL
   [`s:beal_cyclic_shape`;
    `(Cx(real_of_int(FST(beal_spectral_flag_alpha fl))),
      Cx(real_of_int(SND(beal_spectral_flag_alpha fl))))`]
   BEAL_CYCLIC_SHAPE_Q_POS) THEN
  REWRITE_TAC[BEAL_SPECTRAL_FLAG_ALPHA_NE_ZERO] THEN
  ABBREV_TAC
   `b = beal_cyclic_shape_q s
          (Cx(real_of_int(FST(beal_spectral_flag_alpha fl))),
           Cx(real_of_int(SND(beal_spectral_flag_alpha fl))))` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\i:num. beal_cyclic_shape_adj_quad fl
               (beal_cyclic_bridge_msmul (Cx(r i))
                  ((M:num->(complex#complex)#(complex#complex)) i))`;
    `Cx b`] BEAL_CYCLIC_BRIDGE_METRIC_LOG_NORM_LIM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_BRIDGE_METRIC_ADJ_LIM;
     BEAL_CYCLIC_SHAPE_ADJ_QUAD_TARGET; CX_INJ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ARITH `&0 < b ==> abs b = b`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ha") (X_CHOOSE_TAC `n2:num`)) THEN
  USE_THEN "ha" (fun ha -> USE_THEN "hd" (fun hd -> MP_TAC(MATCH_MP REALLIM_SUB
   (CONJ (SPEC `inv(&2)` (MATCH_MP REALLIM_RMUL ha))
         (SPEC `inv(&4)` (MATCH_MP REALLIM_RMUL hd)))))) THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_SUB_RZERO; GSYM real_div] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REALLIM_TRANSFORM_EVENTUALLY) THEN
  ASM_SMT_TAC[EVENTUALLY_SEQUENTIALLY; BEAL_CYCLIC_SHAPE_FEE_EQ]);;

type_invention_error := false;;
