(* ========================================================================= *)
(* Beal's conjecture, the bridge, second half: the conclusion of the local   *)
(* bridge as a predicate (beal_cyclic_shape_witness), the value of the       *)
(* height correction at a flag whose pivot dominates, and the two ways to    *)
(* produce a witness from a slope bound: with weight 0, and with the chosen  *)
(* weight near a root of +-1.                                                *)
(*                                                                           *)
(*   beal_cyclic_shape_bare al be     a spectral flag with only its matrix   *)
(*                                    specified (al, be the rows)            *)
(*   beal_cyclic_shape_witness s p f q w z g                                 *)
(*                                    the conclusion of the local bridge     *)
(*   BEAL_CYCLIC_SHAPE_BARE           the components of a bare flag          *)
(*   BEAL_CYCLIC_SHAPE_NORM_PIVOT     the pivot controls the norm of the     *)
(*                                    vector                                 *)
(*   BEAL_CYCLIC_SHAPE_CORR_EQ        the value of the height correction     *)
(*   BEAL_CYCLIC_SHAPE_WITNESS_ZERO   a witness with weight 0                *)
(*   BEAL_CYCLIC_SHAPE_WITNESS_MARK   a witness with the chosen weight       *)
(*                                                                           *)
(* Encoding: as Beal/beal_cyclic_jets.ml, Beal/beal_spectral.ml,             *)
(* Beal/beal_cyclic_local_bridge.ml. A vector is a pair of algebraic         *)
(* numbers; an integer matrix of determinant 1 is the pair of its rows       *)
(* al, be : int#int.                                                         *)
(* - beal_cyclic_shape_bare al be is beal_spectral_flag_mk al be 0 0 0,      *)
(*   whose components are as expected when the determinant is 1              *)
(*   (BEAL_CYCLIC_SHAPE_BARE) and unspecified otherwise.                     *)
(* - beal_cyclic_shape_witness is the conclusion of                          *)
(*   BEAL_CYCLIC_LOCAL_BRIDGE with z pow n in place of t; 1 < q is not part  *)
(*   of it (the statements that produce a witness have the hypothesis        *)
(*   &1 < q).                                                                *)
(* - BEAL_CYCLIC_SHAPE_NORM_PIVOT, _CORR_EQ: the entries of the vector are   *)
(*   algebraic numbers. In the first this is a hypothesis on FST z, SND z;   *)
(*   in the second the hypothesis is w algebraic (z is algebraic by          *)
(*   beal_vexact p f z t, and then the entries of the row are).              *)
(* - BEAL_CYCLIC_SHAPE_WITNESS_ZERO, _WITNESS_MARK have no typing hypothesis *)
(*   on w and z: the conclusion contains no typing, and the proofs use the   *)
(*   hypotheses only (the value of corr, the pivot, the bound of the slope,  *)
(*   which contains that the slope is algebraic).                            *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_gain.ml (BEAL_CYCLIC_CREDIBLE_ZERO,              *)
(* BEAL_CYCLIC_CREDIBLE_CHOSEN), Beal/beal_cyclic_score.ml                   *)
(* (BEAL_CYCLIC_SHAPE_SCORE_SCALE), Beal/beal_cyclic_local_root.ml,          *)
(* Beal/beal_spectral_basic.ml (BEAL_SPECTRAL_FLAG_COORDS).                  *)
(* Proofs.                                                                   *)
(* - BEAL_CYCLIC_SHAPE_NORM_PIVOT: the bound of an integer multiple and the  *)
(*   ultrametric inequality are PBEAL_M3_PABS_MUL_LE, PBEAL_M3_PABS_NUM_LE,  *)
(*   PBEAL_M3_PABS_ULTRA in the forms BEAL_CYCLIC_LOCAL_WITNESS_INT_MUL_LE,  *)
(*   _ULTRA.                                                                 *)
(* - BEAL_CYCLIC_SHAPE_CORR_EQ: the two cases norm z <= 1, 1 <= norm z are   *)
(*   the cases 0 <= t, t <= 0 of log(max 1 (exp u)) = max 0 u                *)
(*   (BEAL_CYCLIC_LOCAL_WITNESS_LOG_MAX) after writing the norms as          *)
(*   exponentials; lib_rlog is log at the positive number p rpow --b.        *)
(* - BEAL_CYCLIC_SHAPE_WITNESS_ZERO, _WITNESS_MARK: the flag of the witness  *)
(*   is beal_spectral_flag_mk with the rows of fl;                           *)
(*   BEAL_CYCLIC_LOCAL_WITNESS_SAME transfers pivot, cross, slope and        *)
(*   penalty. The last clause of BEAL_CYCLIC_SHAPE_WITNESS_ZERO uses         *)
(*   BEAL_CYCLIC_LOCAL_WITNESS_VD_ZERO (vd s p = 0 for p other than n).      *)
(* Priority: num (every binder is annotated).                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cyclic_gain.ml";;
needs "Beal/beal_cyclic_score.ml";;
needs "Beal/beal_cyclic_local_root.ml";;
needs "Beal/beal_spectral_basic.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* A spectral flag with only its matrix specified *)
let beal_cyclic_shape_bare = new_definition
 `beal_cyclic_shape_bare (al:int#int) (be:int#int) =
        beal_spectral_flag_mk al be (&0) (&0) (&0)`;;

(* The components of a bare flag *)
let BEAL_CYCLIC_SHAPE_BARE = prove
 (`!(al:int#int) (be:int#int).
        FST al * SND be - SND al * FST be = &1
        ==> beal_spectral_flag_alpha(beal_cyclic_shape_bare al be) = al /\
            beal_spectral_flag_beta(beal_cyclic_shape_bare al be) = be /\
            beal_spectral_flag_w(beal_cyclic_shape_bare al be) = &0 /\
            beal_spectral_flag_c(beal_cyclic_shape_bare al be) = &0 /\
            beal_spectral_flag_d(beal_cyclic_shape_bare al be) = &0`,
  ASM_SMT_TAC[beal_cyclic_shape_bare; BEAL_SPECTRAL_FLAG_MK]);;

let BEAL_CYCLIC_SHAPE_LOG_PRIME_POS = prove
 (`!p:num. prime p ==> &0 < log(&p)`,
  ASM_SMT_TAC[LOG_POS_LT; PRIME_GE_2]);;

(* An integer multiple is not larger; the ultrametric inequality with a      *)
(* bound (two conjuncts each, for use with MATCH_MP_TAC)                     *)
let BEAL_CYCLIC_LOCAL_WITNESS_INT_MUL_LE = prove
 (`(!(p:num) (f:complex->real) (x:complex) (i:int) (r:real).
        beal_pabs p f /\ x IN ring_carrier algebraic_numbers /\ f x <= r
        ==> f(x * Cx(real_of_int i)) <= r) /\
   (!(p:num) (f:complex->real) (x:complex) (i:int) (r:real).
        beal_pabs p f /\ x IN ring_carrier algebraic_numbers /\ f x <= r
        ==> f(Cx(real_of_int i) * x) <= r)`,
  ASM_SMT_TAC[BEAL_PABS_PBEAL; PBEAL_M3_PABS_MUL_LE; PBEAL_M3_ALG_INT;
    PBEAL_M3_PABS_NUM_LE]);;

let BEAL_CYCLIC_LOCAL_WITNESS_ULTRA = prove
 (`(!(p:num) (f:complex->real) (a:complex) (b:complex) (r:real).
        beal_pabs p f /\
        a IN ring_carrier algebraic_numbers /\
        b IN ring_carrier algebraic_numbers /\ f a <= r /\ f b <= r
        ==> f(a + b) <= r) /\
   (!(p:num) (f:complex->real) (a:complex) (b:complex) (r:real).
        beal_pabs p f /\
        a IN ring_carrier algebraic_numbers /\
        b IN ring_carrier algebraic_numbers /\ f a <= r /\ f b <= r
        ==> f(a - b) <= r)`,
  ASM_SMT_TAC[PBEAL_M3_PABS_ULTRA; BEAL_PABS_PBEAL]);;

(* Given a pivot-valid flag, the pivot controls the norm of the vector       *)
let BEAL_CYCLIC_SHAPE_NORM_PIVOT = prove
 (`!(p:num) (f:complex->real) (fl:beal_flag) (z:complex#complex).
        beal_pabs p f /\
        FST z IN ring_carrier algebraic_numbers /\
        SND z IN ring_carrier algebraic_numbers /\
        f(beal_spectral_flag_cross fl z) <= f(beal_spectral_flag_pivot fl z)
        ==> max (f(FST z)) (f(SND z)) = f(beal_spectral_flag_pivot fl z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_spectral_flag_pivot fl z IN ring_carrier algebraic_numbers /\
    beal_spectral_flag_cross fl z IN ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[beal_spectral_flag_pivot; beal_spectral_flag_cross] THEN
    CONJ_TAC THEN PBEAL_M3_ALG_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f(beal_spectral_flag_pivot fl z) <= max (f(FST z)) (f(SND z))`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_spectral_flag_pivot] THEN
    MATCH_MP_TAC(CONJUNCT2 BEAL_CYCLIC_LOCAL_WITNESS_ULTRA) THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY PBEAL_M3_ALG_TAC THEN
    ASM_SMT_TAC[BEAL_CYCLIC_LOCAL_WITNESS_INT_MUL_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:complex->real)(FST(z:complex#complex)) <=
    f(beal_spectral_flag_pivot fl z) /\
    f(SND z) <= f(beal_spectral_flag_pivot fl z)`
  MP_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_SPECTRAL_FLAG_COORDS) THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (BINOP_CONV o LAND_CONV o RAND_CONV) [th]) THEN
    CONJ_TAC THEN
    MATCH_MP_TAC(CONJUNCT1 BEAL_CYCLIC_LOCAL_WITNESS_ULTRA) THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY PBEAL_M3_ALG_TAC THEN
    ASM_SIMP_TAC[BEAL_CYCLIC_LOCAL_WITNESS_INT_MUL_LE; REAL_LE_REFL];
    ASM_REAL_ARITH_TAC]);;

let beal_cyclic_shape_witness = new_definition
 `beal_cyclic_shape_witness (s:beal_cyclic_shape) (p:num) (f:complex->real)
                            (q:real) (w:complex) (z:complex) (g:real) <=>
        beal_cyclic_shape_corr s f w z <=
        beal_cyclic_shape_vd s p * log(&p) /\
        ?fl. beal_spectral_flag_fits_local p f fl
               (beal_cyclic_shape_row s w z) /\
             beal_cyclic_credible fl (beal_cyclic_shape_penalty s fl) q
               (g * log(&p) - &2 * beal_cyclic_shape_corr s f w z) /\
             (&0 < beal_spectral_flag_w fl
              ==> ~(beal_spectral_flag_cross fl
                      (beal_cyclic_shape_row s w z) = Cx(&0))) /\
             (~(p = beal_cyclic_shape_n s) /\
              f(z pow (beal_cyclic_shape_n s) - Cx(&1)) = &1 /\
              f(z pow (beal_cyclic_shape_n s) + Cx(&1)) = &1
              ==> g <= &0 /\ (g = &0 ==> beal_spectral_flag_null fl))`;;

(* log(max 1 x) for x = exp u *)
let BEAL_CYCLIC_LOCAL_WITNESS_LOG_MAX = prove
 (`!(u:real). log(max (&1) (exp u)) = max (&0) u`,
  ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LE; LOG_EXP]);;

let BEAL_CYCLIC_SHAPE_CORR_EQ = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (w:complex) (z:complex)
    (fl:beal_flag) (t:real) (b:real).
        beal_pabs p f /\ w IN ring_carrier algebraic_numbers /\
        beal_vexact p f z t /\
        beal_vexact p f
          (beal_spectral_flag_pivot fl (beal_cyclic_shape_row s w z)) b /\
        beal_vbound p f
          (beal_spectral_flag_cross fl (beal_cyclic_shape_row s w z)) b
        ==> beal_cyclic_shape_corr s f w z = (b - min (&0) t) * log(&p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_vexact; beal_vbound] THEN
  STRIP_TAC THEN BEAL_JETS_TAC THEN
  SUBGOAL_THEN
   `FST(beal_cyclic_shape_row s w z) IN ring_carrier algebraic_numbers /\
    SND(beal_cyclic_shape_row s w z) IN ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[beal_cyclic_shape_row] THEN CONJ_TAC THEN PBEAL_M3_ALG_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `f:complex->real`; `fl:beal_flag`;
                 `beal_cyclic_shape_row s w z`]
    BEAL_CYCLIC_SHAPE_NORM_PIVOT) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[beal_cyclic_shape_corr; LIB_RLOG_POS; RPOW_POS_LT;
    LOG_RPOW] THEN
  ASM_SIMP_TAC[rpow; BEAL_CYCLIC_LOCAL_WITNESS_LOG_MAX] THEN
  DISJ_CASES_TAC(REAL_ARITH `&0 <= t \/ t <= &0`) THENL
   [MP_TAC(ISPECL [`t:real`; `log(&p)`] REAL_LE_MUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE;
                 REAL_ARITH `&0 <= t ==> min (&0) t = &0`; LOG_POS_LT] THEN
    REAL_ARITH_TAC;
    MP_TAC(ISPECL [`--t:real`; `log(&p)`] REAL_LE_MUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE;
                 REAL_ARITH `t <= &0 ==> min (&0) t = t /\ &0 <= --t`;
                   LOG_POS_LT] THEN
    REAL_ARITH_TAC]);;

(* A flag with the matrix of fl has its pivot, cross, slope and penalty *)
let BEAL_CYCLIC_LOCAL_WITNESS_SAME = prove
 (`!(fl:beal_flag) (fl':beal_flag).
        beal_spectral_flag_alpha fl' = beal_spectral_flag_alpha fl /\
        beal_spectral_flag_beta fl' = beal_spectral_flag_beta fl
        ==> (!z. beal_spectral_flag_pivot fl' z =
                 beal_spectral_flag_pivot fl z) /\
            (!z. beal_spectral_flag_cross fl' z =
                 beal_spectral_flag_cross fl z) /\
            (!z. beal_spectral_flag_slope fl' z =
                 beal_spectral_flag_slope fl z) /\
            (!s. beal_cyclic_shape_penalty s fl' =
                 beal_cyclic_shape_penalty s fl)`,
  SIMP_TAC[beal_spectral_flag_pivot; beal_spectral_flag_cross;
           beal_spectral_flag_slope; beal_cyclic_shape_penalty]);;

(* vd vanishes off the prime n *)
let BEAL_CYCLIC_LOCAL_WITNESS_VD_ZERO = prove
 (`!(s:beal_cyclic_shape) (p:num).
        ~(p = beal_cyclic_shape_n s) ==> beal_cyclic_shape_vd s p = &0`,
  ASM_SMT_TAC[beal_cyclic_shape_INDUCT; beal_cyclic_shape_vd;
    beal_cyclic_shape_wild]);;

let BEAL_CYCLIC_SHAPE_WITNESS_ZERO = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (q:real) (w:complex)
    (z:complex) (g:real) (a:real) (fl:beal_flag).
        beal_pabs p f /\ &1 < q /\
        beal_cyclic_shape_corr s f w z = a * log(&p) /\
        a <= beal_cyclic_shape_vd s p /\
        ~(beal_spectral_flag_pivot fl (beal_cyclic_shape_row s w z) =
          Cx(&0)) /\
        g - &2 * a <= &0 /\
        beal_jbound p f
          (beal_spectral_flag_slope fl (beal_cyclic_shape_row s w z))
          (&0) (g - &2 * a)
        ==> beal_cyclic_shape_witness s p f q w z g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PABS_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CYCLIC_SHAPE_LOG_PRIME_POS) THEN
  SUBGOAL_THEN `(g - &2 * a) * log(&p) <= &0` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `x * l <= &0 <=> &0 <= --x * l`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`beal_spectral_flag_alpha fl`; `beal_spectral_flag_beta fl`;
                 `&0:real`; `&0:real`; `(g - &2 * a) * log(&p)`]
    BEAL_SPECTRAL_FLAG_MK) THEN
  ASM_REWRITE_TAC[BEAL_SPECTRAL_FLAG_DET; REAL_LE_REFL] THEN
  ABBREV_TAC
   `fl' = beal_spectral_flag_mk (beal_spectral_flag_alpha fl)
            (beal_spectral_flag_beta fl) (&0) (&0)
            ((g - &2 * a) * log(&p))` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_LOCAL_WITNESS_SAME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_cyclic_shape_witness] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  EXISTS_TAC `fl':beal_flag` THEN
  ASM_REWRITE_TAC[beal_spectral_flag_fits_local; REAL_LT_REFL;
                  beal_spectral_flag_null] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_FIELD
     `&0 < l ==> &0 / l = &0 /\ (x * l) / l = x`];
    MATCH_MP_TAC BEAL_CYCLIC_CREDIBLE_ZERO THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ASM_SMT_TAC[BEAL_CYCLIC_LOCAL_WITNESS_VD_ZERO; REAL_ENTIRE]]);;

let BEAL_CYCLIC_SHAPE_WITNESS_MARK = prove
 (`!(s:beal_cyclic_shape) (p:num) (f:complex->real) (q:real) (w:complex)
    (z:complex) (g:real) (a:real) (fl:beal_flag) (c:real) (d:real) (b:bool).
        beal_pabs p f /\ &1 < q /\
        beal_cyclic_shape_corr s f w z = a * log(&p) /\
        a <= beal_cyclic_shape_vd s p /\
        ~(beal_spectral_flag_pivot fl (beal_cyclic_shape_row s w z) =
          Cx(&0)) /\
        ~(beal_spectral_flag_cross fl (beal_cyclic_shape_row s w z) =
          Cx(&0)) /\
        &0 <= beal_cyclic_shape_penalty s fl /\
        &0 <= d /\ d <= c /\
        beal_jbound p f
          (beal_spectral_flag_slope fl (beal_cyclic_shape_row s w z)) c d /\
        g <= &2 * a +
             beal_cyclic_shape_score q (beal_cyclic_shape_penalty s fl) c d /\
        f(z pow (beal_cyclic_shape_n s) - beal_cyclic_shape_eps b) < &1
        ==> beal_cyclic_shape_witness s p f q w z g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PABS_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CYCLIC_SHAPE_LOG_PRIME_POS) THEN
  SUBGOAL_THEN
   `&0 <= log(&p) * d /\ log(&p) * d <= log(&p) * c /\
    &0 <= log(&p) * c /\
    &0 <= (log(&p) * d) * (&2 * (log(&p) * c) - log(&p) * d)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_LMUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_spectral_flag_alpha fl`; `beal_spectral_flag_beta fl`;
    `beal_cyclic_chosen_w q (beal_cyclic_shape_penalty s fl)
       (log(&p) * c) (log(&p) * d)`;
    `log(&p) * c`; `log(&p) * d`] BEAL_SPECTRAL_FLAG_MK) THEN
  ASM_SIMP_TAC[BEAL_SPECTRAL_FLAG_DET; BEAL_CYCLIC_CHOSEN_W_NONNEG;
               REAL_ARITH `&1 < q ==> &0 <= q`] THEN
  ABBREV_TAC
   `fl' = beal_spectral_flag_mk (beal_spectral_flag_alpha fl)
            (beal_spectral_flag_beta fl)
            (beal_cyclic_chosen_w q (beal_cyclic_shape_penalty s fl)
               (log(&p) * c) (log(&p) * d))
            (log(&p) * c) (log(&p) * d)` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_LOCAL_WITNESS_SAME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_cyclic_shape_witness] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  EXISTS_TAC `fl':beal_flag` THEN
  ASM_REWRITE_TAC[beal_spectral_flag_fits_local] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_FIELD `&0 < l ==> (l * x) / l = x`];
    MATCH_MP_TAC BEAL_CYCLIC_CREDIBLE_CHOSEN THEN
    ASM_SIMP_TAC[BEAL_CYCLIC_SHAPE_SCORE_SCALE; REAL_LT_IMP_LE;
      REAL_ARITH `g * l - &2 * a * l = l * (g - &2 * a)`] THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    ASM_SMT_TAC[beal_cyclic_shape_eps; COMPLEX_SUB_RNEG]]);;

type_invention_error := false;;
