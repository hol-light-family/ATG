(* ========================================================================= *)
(* Beal's conjecture, the bridge: the local constants of a shape are small,  *)
(* and the valuation and jets of a root w of the shape, of its velocity      *)
(* w + e and of the determinant 2 w + e.                                     *)
(*                                                                           *)
(*   beal_cyclic_shape_vel s w     the velocity w + e                        *)
(*   beal_cyclic_shape_det s w     the determinant w + vel s w               *)
(* (complex numbers; the local field is represented as in                    *)
(* Beal/beal_cyclic_jets.ml). Theorems: the constants of a shape at a prime  *)
(* (BEAL_CYCLIC_SHAPE_WILD_NONNEG, _WILD_LE, _VD_NONNEG, _VD_LE,             *)
(* _VF_LE, _DEPTH_POS, _VAL_N, _EXACT_EPS); FST and SND of the pair          *)
(* beal_cyclic_shape_row (_ROW_ZERO, _ROW_ONE); a root of the shape at a     *)
(* prime (_ROOT_PADIC_UNIT, _ROOT_VAL_DET, _ROOT_JET, _ROOT_JET_VEL,         *)
(* _ROOT_LOSS, _ROOT_JET_DET).                                               *)
(*                                                                           *)
(* Proofs. BEAL_CYCLIC_SHAPE_ROOT_PADIC_UNIT: a root has w^12 = 1 in both    *)
(* shapes, so its absolute value is 1 by PBEAL_M3_PABS_ROOT_OF_UNITY; that w *)
(* is algebraic is BEAL_CYCLIC_SHAPE_ROOT_ALGEBRAIC of                       *)
(* Beal/beal_cyclic_shape.ml. BEAL_CYCLIC_SHAPE_ROOT_JET: the proxy of w^2   *)
(* is the product rule for w * w (BEAL_JET_PROXY_MUL); the proxy of          *)
(* w^2 + e w + 1 = 0 has the linear part (2 w + e) D w = det * D w, and the  *)
(* exact valuation of det is cancelled.                                      *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_jets.ml with the files beal_cyclic_jets_*.ml,    *)
(* Beal/beal_cyclic_shape.ml, Beal/beal_cyclic_local.ml.                     *)
(* Used in Beal/beal_cyclic_degree_twelve_local.ml and                       *)
(* Beal/beal_cyclic_twocubes_height.ml (BEAL_CYCLIC_SHAPE_ROOT_JET,          *)
(* _ROOT_JET_DET, _VD_NONNEG, _VD_LE) and in the files of the local bridge.  *)
(* Priority: num (real and complex quantities are annotated).                *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 20 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_cyclic_cover.ml";;
needs "Beal/beal_cyclic_shape.ml";;
needs "Beal/beal_cyclic_jets.ml";;
needs "Beal/beal_cyclic_jets_valuation.ml";;
needs "Beal/beal_cyclic_jets_algebra.ml";;
needs "Beal/beal_cyclic_jets_cast.ml";;
needs "Beal/beal_cyclic_jets_peel.ml";;
needs "Beal/beal_cyclic_local.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_JET_PROXY_NAT = prove
 (`!p f dd n.
        beal_pabs p f /\ beal_jet f dd
        ==> beal_jet_proxy p f dd (Cx(&n)) (Cx(&0)) (&0)`,
  ASM_SMT_TAC[BEAL_JBOUND_NATCAST; beal_jbound; beal_jet_proxy;
    COMPLEX_SUB_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The constants of a shape at a prime.                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_CYCLIC_SHAPE_WILD_NONNEG = prove
 (`!s p. &0 <= beal_cyclic_shape_wild s p`,
  ASM_SMT_TAC[beal_cyclic_shape_wild]);;

let BEAL_CYCLIC_SHAPE_WILD_LE = prove
 (`!s p. beal_cyclic_shape_wild s p <= &1`,
  ASM_SMT_TAC[beal_cyclic_shape_wild]);;

let BEAL_CYCLIC_SHAPE_VD_NONNEG = prove
 (`!s p. &0 <= beal_cyclic_shape_vd s p`,
  ASM_SMT_TAC[beal_cyclic_shape_INDUCT; beal_cyclic_shape_vd;
    BEAL_CYCLIC_SHAPE_WILD_NONNEG]);;

let BEAL_CYCLIC_SHAPE_VD_LE = prove
 (`!s p. beal_cyclic_shape_vd s p <= &1`,
  ASM_SMT_TAC[beal_cyclic_shape_INDUCT; beal_cyclic_shape_vd;
    BEAL_CYCLIC_SHAPE_WILD_LE]);;

let BEAL_CYCLIC_SHAPE_VF_LE = prove
 (`!s p b. beal_cyclic_shape_vf s p b <= beal_cyclic_shape_vd s p`,
  ASM_SMT_TAC[beal_cyclic_shape_vf; BEAL_CYCLIC_SHAPE_VD_NONNEG]);;

let BEAL_CYCLIC_SHAPE_DEPTH_POS = prove
 (`!s p b m.
        beal_cyclic_shape_vd s p < m - beal_cyclic_shape_wild s p
        ==> &0 < beal_cyclic_shape_depth s p b m`,
  ASM_SMT_TAC[beal_cyclic_shape_depth; BEAL_CYCLIC_SHAPE_VF_LE]);;

let BEAL_CYCLIC_SHAPE_VAL_N = prove
 (`!s p f. beal_pabs p f
           ==> beal_vexact p f (Cx(&(beal_cyclic_shape_n s)))
                           (beal_cyclic_shape_wild s p)`,
  ASM_SMT_TAC[beal_cyclic_shape_wild; BEAL_VEXACT_PRIME;
    BEAL_CYCLIC_SHAPE_N_PRIME]);;

let BEAL_CYCLIC_SHAPE_EXACT_EPS = prove
 (`!p f b. beal_pabs p f
           ==> beal_jexact p f (beal_cyclic_shape_eps b) (&0) (&0)`,
  ASM_SMT_TAC[beal_cyclic_shape_eps; BEAL_JEXACT_ONE; BEAL_JEXACT_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Velocity of the second row coordinate; determinant of the rows at 0 and   *)
(* at infinity.                                                              *)
(* ------------------------------------------------------------------------- *)

let beal_cyclic_shape_vel = new_definition
 `beal_cyclic_shape_vel (s:beal_cyclic_shape) (w:complex) =
        w + Cx(&(beal_cyclic_shape_e s))`;;

let beal_cyclic_shape_det = new_definition
 `beal_cyclic_shape_det (s:beal_cyclic_shape) (w:complex) =
        w + beal_cyclic_shape_vel s w`;;

let BEAL_CYCLIC_SHAPE_ROW_ZERO = prove
 (`!s w z. FST(beal_cyclic_shape_row s w z) = Cx(&1) - z`,
  REWRITE_TAC[beal_cyclic_shape_row]);;

let BEAL_CYCLIC_SHAPE_ROW_ONE = prove
 (`!s w z. SND(beal_cyclic_shape_row s w z) =
           w + beal_cyclic_shape_vel s w * z`,
  REWRITE_TAC[beal_cyclic_shape_row; beal_cyclic_shape_vel] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* A root of the shape at a prime.                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_CYCLIC_SHAPE_ROOT_PADIC_UNIT = prove
 (`!s p f w.
        beal_pabs p f /\ beal_cyclic_shape_root s w
        ==> beal_vexact p f w (&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CYCLIC_SHAPE_ROOT_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[beal_vexact; REAL_NEG_0; RPOW_0] THEN
  MATCH_MP_TAC PBEAL_M3_PABS_ROOT_OF_UNITY THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `12`] THEN
  ASM_SIMP_TAC[BEAL_PABS_PBEAL; ARITH_EQ] THEN
  UNDISCH_TAC `beal_cyclic_shape_root s w` THEN
  SPEC_TAC(`s:beal_cyclic_shape`,`s:beal_cyclic_shape`) THEN
  MATCH_MP_TAC beal_cyclic_shape_INDUCT THEN
  REWRITE_TAC[beal_cyclic_shape_root; beal_cyclic_shape_e] THEN
  CONV_TAC COMPLEX_RING);;

let BEAL_CYCLIC_SHAPE_ROOT_VAL_DET = prove
 (`!s p f w.
        beal_pabs p f /\ beal_cyclic_shape_root s w
        ==> beal_vexact p f (beal_cyclic_shape_det s w)
                        (beal_cyclic_shape_vd s p)`,
  MATCH_MP_TAC beal_cyclic_shape_INDUCT THEN CONJ_TAC THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CYCLIC_SHAPE_ROOT_PADIC_UNIT o
    CONJ (ASSUME `beal_pabs p f`)) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_cyclic_shape_root]) THEN
  REWRITE_TAC[beal_cyclic_shape_det; beal_cyclic_shape_vel;
              beal_cyclic_shape_e; beal_cyclic_shape_vd;
              beal_cyclic_shape_wild; beal_cyclic_shape_n] THEN
  REPEAT DISCH_TAC THENL
   [SUBGOAL_THEN `w + w + Cx(&0) = Cx(&2) * w` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `Cx(&2)`; `w:complex`;
                  `if p = 2 then &1 else &0`; `&0`] BEAL_VEXACT_MUL) THEN
    ASM_SIMP_TAC[BEAL_VEXACT_TWO; REAL_ADD_RID];
    MATCH_MP_TAC BEAL_VEXACT_OF_POW THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    SUBGOAL_THEN `(w + w + Cx(&1)) pow 2 = --Cx(&3)` SUBST1_TAC THENL
     [UNDISCH_TAC `w pow 2 + Cx(&1) * w + Cx(&1) = Cx(&0)` THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC BEAL_VEXACT_NEG THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_VEXACT_PRIME THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[]]);;

let BEAL_CYCLIC_SHAPE_ROOT_JET = prove
 (`!s p f w.
        beal_pabs p f /\ beal_cyclic_shape_root s w
        ==> beal_jexact p f w (&0) (--(beal_cyclic_shape_vd s p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_vexact p f (w:complex) (&0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_CYCLIC_SHAPE_ROOT_PADIC_UNIT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_jexact] THEN
  X_GEN_TAC `dd:complex->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_VEXACT_CANCEL_LEFT THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cyclic_shape_det s w`; `beal_cyclic_shape_vd s p`] THEN
  ASM_SIMP_TAC[BEAL_CYCLIC_SHAPE_ROOT_VAL_DET; REAL_ADD_RINV] THEN
  SUBGOAL_THEN
   `beal_jet_proxy p f dd
      ((w * w + Cx(&(beal_cyclic_shape_e s)) * w) + Cx(&1))
      (((w * (dd:complex->complex) w + w * dd w) +
        (Cx(&(beal_cyclic_shape_e s)) * dd w + w * Cx(&0))) + Cx(&0))
      (&0)`
  MP_TAC THENL
   [MATCH_MP_TAC BEAL_JET_PROXY_ADD THEN
    ASM_SIMP_TAC[BEAL_JET_PROXY_ONE] THEN
    MATCH_MP_TAC BEAL_JET_PROXY_ADD THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `&0 = &0 + &0`] THEN
    MATCH_MP_TAC BEAL_JET_PROXY_MUL THEN
    ASM_SIMP_TAC[BEAL_JET_PROXY_NAT; BEAL_JET_PROXY; BEAL_VEXACT_BOUND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w * w + Cx(&(beal_cyclic_shape_e s)) * w) + Cx(&1) = Cx(&0)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `beal_cyclic_shape_root s w` THEN
    REWRITE_TAC[beal_cyclic_shape_root] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP BEAL_JET_PROXY_DER_IFF
     (CONJ (ASSUME `beal_pabs p f`)
       (CONJ (ASSUME `beal_jet f dd`)
         (CONJ th (SPEC `&0` REAL_LE_REFL)))))) THEN
  ASM_SIMP_TAC[BEAL_JET_D_ZERO; BEAL_VBOUND_ZERO] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_cyclic_shape_det; beal_cyclic_shape_vel] THEN
  CONV_TAC COMPLEX_RING);;

let BEAL_CYCLIC_SHAPE_ROOT_JET_VEL = prove
 (`!s p f w.
        beal_pabs p f /\ beal_cyclic_shape_root s w
        ==> beal_jbound p f (beal_cyclic_shape_vel s w) (&0)
                        (--(beal_cyclic_shape_vd s p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cyclic_shape_vel] THEN
  MATCH_MP_TAC BEAL_JBOUND_ADD THEN ASM_SMT_TAC[BEAL_JEXACT_BOUND;
    BEAL_CYCLIC_SHAPE_ROOT_JET; BEAL_JBOUND_MONO; BEAL_JBOUND_NATCAST;
    BEAL_CYCLIC_SHAPE_VD_NONNEG]);;

let BEAL_CYCLIC_SHAPE_ROOT_LOSS = prove
 (`!s p f w.
        beal_pabs p f /\ beal_cyclic_shape_root s w
        ==> beal_jexact p f w (&0) (&0 - &1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JEXACT_MONO THEN
  EXISTS_TAC `--(beal_cyclic_shape_vd s p)` THEN
  ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_ROOT_JET; BEAL_CYCLIC_SHAPE_VD_LE]);;

let BEAL_CYCLIC_SHAPE_ROOT_JET_DET = prove
 (`!s p f w.
        beal_pabs p f /\ beal_cyclic_shape_root s w
        ==> beal_jexact p f (beal_cyclic_shape_det s w)
                        (beal_cyclic_shape_vd s p)
                        (beal_cyclic_shape_vd s p - &1)`,
  MATCH_MP_TAC beal_cyclic_shape_INDUCT THEN CONJ_TAC THEN
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[beal_cyclic_shape_det; beal_cyclic_shape_vel;
                beal_cyclic_shape_e; beal_cyclic_shape_vd;
                beal_cyclic_shape_wild; beal_cyclic_shape_n] THEN
    SUBGOAL_THEN `w + w + Cx(&0) = Cx(&2) * w` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `Cx(&2)`; `w:complex`;
                  `if p = 2 then &1 else &0`; `&0`; `&1`]
      BEAL_JEXACT_MUL_LOSS) THEN
    ASM_SIMP_TAC[BEAL_JEXACT_TWO_OF; BEAL_VEXACT_TWO; REAL_ADD_RID;
      BEAL_CYCLIC_SHAPE_ROOT_LOSS; REAL_ARITH `(x:real) + &0 - &1 = x - &1`];
    MATCH_MP_TAC BEAL_JEXACT_MONO THEN
    EXISTS_TAC `--(beal_cyclic_shape_vd beal_cyclic_hex p)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_JBOUND_EXACT; BEAL_CYCLIC_SHAPE_ROOT_VAL_DET;
        beal_cyclic_shape_det; BEAL_JBOUND_ADD; BEAL_CYCLIC_SHAPE_ROOT_JET_VEL;
        BEAL_JEXACT_BOUND; BEAL_CYCLIC_SHAPE_ROOT_JET];
      ASM_SMT_TAC[beal_cyclic_shape_vd; BEAL_CYCLIC_SHAPE_WILD_LE]]]);;
