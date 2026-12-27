(* ========================================================================= *)
(* Transposing the retraction: for a triangular retraction L of the Witt     *)
(* distribution presentation (E = abc_polar_image (integer_mod_ring p) p s   *)
(* II JJ A) through D < p^s, the map abc_polar_transfer p s II JJ D L (the   *)
(* transpose of L through the perfect pairings of                            *)
(* ABC/abc_polar_dual_witt_action.ml) is the polarization: linear            *)
(* (ABC_POLAR_TRANSFER_LINEAR), sending 1 to 1 (ABC_POLAR_TRANSFER_ONE), of  *)
(* degree at most s q p^(s-1) in each channel (ABC_POLAR_TRANSFER_AXIS),     *)
(* and carrying jets at z to jets at the encoded point                       *)
(* (ABC_POLAR_JET_TRANSFER).                                                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - As in ABC/abc_polar_dual_push.ml, over integer_mod_ring p; the          *)
(*   triangular retraction is abc_polar_tri_retraction II JJ p s             *)
(*   (abc_polar_image (integer_mod_ring p) p s II JJ A) D q L of             *)
(*   ABC/abc_polar_retraction.ml, and D < p^s is &D < &p pow s.              *)
(* - abc_polar_transfer p s II JJ D L g is the response on the weights <= D  *)
(*   of the functional u |-> pair (L u) g, pair the pairing                  *)
(*   abc_polar_action_pair of abc_polar_wlower; of the retraction it takes   *)
(*   only the map L, and it does not depend on the bound for D. Its          *)
(*   linearity is ABC_POLAR_TRANSFER_LINEAR.                                 *)
(* - ABC_POLAR_WEIGHT_WT and ABC_POLAR_HOMOG_WT_IFF (crossing from real to   *)
(*   natural weights) hold for all multi-indices and functions.              *)
(* - The encoded point of z is abc_polar_encode (abc_witt_w p s              *)
(*   (integer_mod_ring p)) JJ A z (ABC/abc_polar_dual_pull.ml).              *)
(* - On the way: ABC_POLAR_TRANSFER_RESPONSE (the degree bound of the        *)
(*   transfer and its pairing equation), ABC_POLAR_TRANSFER_RET_HOMOG (L     *)
(*   keeps weighted homogeneity), ABC_POLAR_TRANSFER_SUPPORT (gradedness),   *)
(*   ABC_POLAR_TRANSFER_PULL_WLOWER and ABC_POLAR_TRANSFER_SHIFT             *)
(*   (equivariance for the lowering action and for translations).            *)
(* Internal lemmas, reusable:                                                *)
(*   ABC_POLAR_TRANSFER_SETUP (field, action, lowering, bilinear, graded     *)
(*   and perfect facts of abc_polar_wlower over integer_mod_ring p),         *)
(*   _FUNCTIONAL (the map u to b (L u) g is a functional), _IN_THROUGH,      *)
(*   _MONO_THROUGH, _NUM_SUM (a sum of casts is the cast of the nsum, for    *)
(*   every set), _CHANNEL_WEIGHT (the scaled weight of one channel as an     *)
(*   nsum), _SHIFT_IN and _CONSTANT_COEFF_SHIFT (abc_witt_shift by a tuple   *)
(*   z with Witt ring values only on JJ keeps the polynomials on             *)
(*   JJ CROSS {h | h < s}, and its constant coefficient is abc_witt_waeval   *)
(*   at z), _POLY_SUBSET, _LINEAR_SUB, _ACTION_IN,                           *)
(*   _ACTION_DEG, _LOW_0, _HOMOG_DEG, _POLYNOMIAL, _WEIGHT_1, _LINEAR_L.     *)
(*   They use ABC_POLAR_ACTION_PAIR_BILINEAR of ABC/abc_polar_dual_action.ml *)
(*   and ABC_POLAR_WITT_ACTION_VS_WP, _SHIFT_RESTRICT, _SHIFT_IN of          *)
(*   ABC/abc_polar_dual_witt_action.ml.                                      *)
(*   The tactic ABC_POLAR_TRANSFER_SETUP_TAC starts the proofs about the     *)
(*   transfer (the facts of _SETUP for II and JJ and the linearity of L).    *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 26 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_polar_dual_push.ml";;
needs "ABC/abc_polar_retraction_api.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* From real weights (Witt degree) to natural weights (retraction system).   *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_TRANSFER_NUM_SUM = prove
 (`!(f:V->num) s. sum s (\i. &(f i)) = &(nsum s f)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `FINITE {i:V | i IN s /\ ~(f i = 0)}` THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_SUM_GEN]; ALL_TAC] THEN
  ASM_SIMP_TAC[sum; nsum; iterate; support; NEUTRAL_ADD; NEUTRAL_REAL_ADD;
    REAL_OF_NUM_EQ]);;

let ABC_POLAR_WEIGHT_WT = prove
 (`!p (m:A#num->num).
        abc_witt_weight (abc_witt_wt p) m =
        &(abc_homogeneous_weight (abc_polar_gen_weight p) m)`,
  REWRITE_TAC[abc_witt_weight; abc_homogeneous_weight; abc_witt_wt;
              abc_polar_gen_weight; REAL_OF_NUM_POW; REAL_OF_NUM_MUL;
              ABC_POLAR_TRANSFER_NUM_SUM]);;

let ABC_POLAR_HOMOG_WT_IFF = prove
 (`!(k:K ring) p (g:(A#num->num)->K) n.
        abc_witt_homog k (abc_witt_wt p) (&n) g <=>
        abc_is_weighted_homogeneous k (abc_polar_gen_weight p) g n`,
  REWRITE_TAC[abc_witt_homog; abc_witt_on_supp; abc_is_weighted_homogeneous;
              ABC_POLAR_WEIGHT_WT; REAL_OF_NUM_EQ]);;

let ABC_POLAR_IMAGE_IS_WEIGHTED_HOMOGENEOUS = prove
 (`!p s (II:A->bool) (JJ:B->bool) (A:A->B->int) x.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ FINITE II /\ FINITE JJ /\
        x IN JJ CROSS {h | h < s}
        ==> abc_is_weighted_homogeneous (integer_mod_ring p)
              (abc_polar_gen_weight p)
              (abc_polar_image (integer_mod_ring p) p s II JJ A x)
              (abc_polar_gen_weight p x)`,
  ASM_SMT_TAC[ABC_POLAR_HOMOG_WT_IFF; ABC_POLAR_IMAGE_HOMOG; FIELD_INTEGER_MOD_RING;
    INTEGER_MOD_RING_CHAR; abc_witt_wt; abc_polar_gen_weight; REAL_OF_NUM_POW]);;

(* ------------------------------------------------------------------------- *)
(* The transfer (abc_polar_transfer) and its properties.                     *)
(* ------------------------------------------------------------------------- *)

let abc_polar_transfer = new_definition
 `abc_polar_transfer (p:num) (s:num) (II:A->bool) (JJ:B->bool) (D:num)
     (L:((A#num->num)->int)->((B#num->num)->int)) (g:(B#num->num)->int) =
        abc_polar_perfect_on_response
          (abc_polar_action_pair (abc_polar_wlower (integer_mod_ring p) p s II))
          (abc_polar_through (integer_mod_ring p) (II CROSS {h | h < s})
                             (abc_witt_wt p) (&D))
          (\u. abc_polar_action_pair
                 (abc_polar_wlower (integer_mod_ring p) p s JJ) (L u) g)`;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the pairings, the response and its pairing equation.     *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_TRANSFER_SETUP = prove
 (`!p s (II:A->bool) D.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ FINITE II /\ &D < &p pow s
        ==> field (integer_mod_ring p) /\ ring_char (integer_mod_ring p) = p /\
            abc_polar_action (integer_mod_ring p) (II CROSS {h | h < s})
              (II CROSS {h | h < s})
              (abc_polar_wlower (integer_mod_ring p) p s II) /\
            abc_polar_action_lowers (integer_mod_ring p) (II CROSS {h | h < s})
              (abc_polar_wlower (integer_mod_ring p) p s II) (abc_witt_wt p) /\
            abc_polar_poly_bilinear (integer_mod_ring p) (II CROSS {h | h < s})
              (abc_polar_action_pair
                 (abc_polar_wlower (integer_mod_ring p) p s II)) /\
            abc_polar_graded_pair (integer_mod_ring p) (II CROSS {h | h < s})
              (abc_polar_action_pair
                 (abc_polar_wlower (integer_mod_ring p) p s II))
              (abc_witt_wt p) /\
            abc_polar_perfect_on (integer_mod_ring p) (II CROSS {h | h < s})
              (abc_polar_action_pair
                 (abc_polar_wlower (integer_mod_ring p) p s II))
              (abc_polar_through (integer_mod_ring p) (II CROSS {h | h < s})
                 (abc_witt_wt p) (&D))`,
  SIMP_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR;
           ABC_POLAR_WLOWER_ACTION; ABC_POLAR_WLOWER_LOWERS;
           ABC_POLAR_ACTION_PAIR_BILINEAR; ABC_POLAR_ACTION_LOWERS_GRADED;
           ABC_POLAR_WLOWER_PERFECT]);;

let ABC_POLAR_TRANSFER_FUNCTIONAL = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) b L g.
        abc_polar_poly_bilinear k ws b /\ abc_polar_poly_linear k vs ws L /\
        g IN ring_carrier(poly_ring k ws)
        ==> abc_polar_poly_functional k vs (\u. b (L u) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abc_polar_poly_functional (k:K ring) (ws:W->bool)
      (\y. b y (g:(W->num)->K))`
  MP_TAC THENL [ASM_MESON_TAC[ABC_POLAR_BILINEAR_RIGHT]; ALL_TAC] THEN
  ASM_SMT_TAC[abc_polar_poly_linear; abc_polar_poly_functional]);;

let ABC_POLAR_TRANSFER_IN_THROUGH = prove
 (`!(k:K ring) (vs:V->bool) w d x.
        x IN abc_polar_through k vs w d <=>
        x IN ring_carrier(poly_ring k vs) /\ abc_witt_deg k w d x`,
  REWRITE_TAC[abc_polar_through; ABC_POLAR_IN_RESTRICT_SUPPORT; abc_witt_deg;
              abc_witt_on_supp; IN_ELIM_THM]);;

let ABC_POLAR_TRANSFER_LINEAR_L = prove
 (`!(II:A->bool) (JJ:B->bool) p s E D q L.
        abc_polar_tri_retraction II JJ p s E D q L
        ==> abc_polar_poly_linear (integer_mod_ring p)
              (II CROSS {h | h < s}) (JJ CROSS {h | h < s}) L`,
  SIMP_TAC[abc_polar_tri_retraction; abc_polar_retraction]);;

(* Starts a proof about the transfer: _SETUP for II, JJ; L is linear.        *)

let ABC_POLAR_TRANSFER_SETUP_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `II:A->bool`; `D:num`]
    ABC_POLAR_TRANSFER_SETUP) THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `JJ:B->bool`; `D:num`]
    ABC_POLAR_TRANSFER_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_POLAR_TRANSFER_LINEAR_L);;

let ABC_POLAR_TRANSFER_RESPONSE = prove
 (`!p s (II:A->bool) (JJ:B->bool) (A:A->B->int) D q L g.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ FINITE II /\ FINITE JJ /\
        abc_polar_tri_retraction II JJ p s
          (abc_polar_image (integer_mod_ring p) p s II JJ A) D q L /\
        &D < &p pow s /\
        g IN ring_carrier(poly_ring (integer_mod_ring p)
                                    (JJ CROSS {h | h < s}))
        ==> abc_polar_transfer p s II JJ D L g IN
            ring_carrier(poly_ring (integer_mod_ring p)
                                   (II CROSS {h | h < s})) /\
            abc_witt_deg (integer_mod_ring p) (abc_witt_wt p) (&D)
              (abc_polar_transfer p s II JJ D L g) /\
            (!u. u IN abc_polar_through (integer_mod_ring p)
                        (II CROSS {h | h < s}) (abc_witt_wt p) (&D)
                 ==> abc_polar_action_pair
                       (abc_polar_wlower (integer_mod_ring p) p s II) u
                       (abc_polar_transfer p s II JJ D L g) =
                     abc_polar_action_pair
                       (abc_polar_wlower (integer_mod_ring p) p s JJ) (L u) g)`,
  ABC_POLAR_TRANSFER_SETUP_TAC THEN
  REWRITE_TAC[abc_polar_transfer; CONJ_ASSOC;
              GSYM ABC_POLAR_TRANSFER_IN_THROUGH] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] ABC_POLAR_PERFECT_ON_RESPONSE)) THEN
  MATCH_MP_TAC ABC_POLAR_TRANSFER_FUNCTIONAL THEN
  EXISTS_TAC `(JJ:B->bool) CROSS {h:num | h < s}` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Linearity.                                                                *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_TRANSFER_LINEAR = prove
 (`!p s (II:A->bool) (JJ:B->bool) (A:A->B->int) D q L.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ FINITE II /\ FINITE JJ /\
        abc_polar_tri_retraction II JJ p s
          (abc_polar_image (integer_mod_ring p) p s II JJ A) D q L /\
        &D < &p pow s
        ==> abc_polar_poly_linear (integer_mod_ring p)
              (JJ CROSS {h | h < s}) (II CROSS {h | h < s})
              (abc_polar_transfer p s II JJ D L)`,
  ABC_POLAR_TRANSFER_SETUP_TAC THEN
  MP_TAC(GEN `g:(B#num->num)->int` (SPEC_ALL ABC_POLAR_TRANSFER_RESPONSE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "resp") THEN
  SUBGOAL_THEN
   `!u. u IN abc_polar_through (integer_mod_ring p) ((II:A->bool) CROSS {h:num | h < s})
               (abc_witt_wt p) (&D)
        ==> abc_polar_poly_functional (integer_mod_ring p) (II CROSS {h | h < s})
              (abc_polar_action_pair
                 (abc_polar_wlower (integer_mod_ring p) p s II) u) /\
            abc_polar_poly_functional (integer_mod_ring p) (JJ CROSS {h | h < s})
              (abc_polar_action_pair
                 (abc_polar_wlower (integer_mod_ring p) p s (JJ:B->bool))
                 ((L:((A#num->num)->int)->((B#num->num)->int)) u))`
  MP_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_TRANSFER_IN_THROUGH; ABC_POLAR_BILINEAR_LEFT;
     abc_polar_poly_linear];
    REWRITE_TAC[abc_polar_poly_functional] THEN DISCH_THEN(LABEL_TAC "fun")] THEN
  REWRITE_TAC[abc_polar_poly_linear] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ABC_POLAR_PERFECT_ON_EXT_RIGHT THEN
  MAP_EVERY EXISTS_TAC
   [`integer_mod_ring p`; `(II:A->bool) CROSS {h:num | h < s}`;
    `abc_polar_action_pair (abc_polar_wlower (integer_mod_ring p) p s
                                             (II:A->bool))`;
    `abc_polar_through (integer_mod_ring p) ((II:A->bool) CROSS {h:num | h < s})
                       (abc_witt_wt p) (&D)`] THEN
  ASM_SMT_TAC[ABC_POLAR_TRANSFER_IN_THROUGH; ABC_POLAR_POLY_CLOSED; ABC_WITT_DEG_ADD;
    ABC_WITT_DEG_C_MUL; POLY_RING_IMP_POLYNOMIAL]);;

(* ------------------------------------------------------------------------- *)
(* Gradedness (ABC_POLAR_TRANSFER_SUPPORT); the transfer of 1.               *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_TRANSFER_RET_HOMOG = prove
 (`!(II:A->bool) (JJ:B->bool) p s E D q L u d.
        abc_polar_tri_retraction II JJ p s E D q L /\
        u IN ring_carrier(poly_ring (integer_mod_ring p)
                                    (II CROSS {h | h < s})) /\
        abc_is_weighted_homogeneous (integer_mod_ring p)
          (abc_polar_gen_weight p) u d
        ==> abc_is_weighted_homogeneous (integer_mod_ring p)
              (abc_polar_gen_weight p) (L u) d`,
  ASM_SIMP_TAC[abc_polar_tri_retraction; abc_polar_retraction]);;

let ABC_POLAR_TRANSFER_SUPPORT = prove
 (`!p s (II:A->bool) (JJ:B->bool) (A:A->B->int) D q L g m.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ FINITE II /\ FINITE JJ /\
        abc_polar_tri_retraction II JJ p s
          (abc_polar_image (integer_mod_ring p) p s II JJ A) D q L /\
        &D < &p pow s /\
        g IN ring_carrier(poly_ring (integer_mod_ring p)
                                    (JJ CROSS {h | h < s})) /\
        ~(abc_polar_transfer p s II JJ D L g m = ring_0 (integer_mod_ring p))
        ==> ?n. ~(g n = ring_0 (integer_mod_ring p)) /\
                abc_witt_weight (abc_witt_wt p) n =
                abc_witt_weight (abc_witt_wt p) m`,
  ABC_POLAR_TRANSFER_SETUP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_TRANSFER_RESPONSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `(II:A->bool) CROSS {h:num | h < s}`;
    `abc_polar_action_pair (abc_polar_wlower (integer_mod_ring p) p s
                                             (II:A->bool))`;
    `abc_witt_wt p:A#num->real`;
    `{m:A#num->num | abc_witt_weight (abc_witt_wt p) m <= &D}`;
    `abc_polar_transfer p s (II:A->bool) (JJ:B->bool) D L g`;
    `m:A#num->num`]
    ABC_POLAR_GRADED_PAIR_DETECT_SUPPORT) THEN
  ASM_REWRITE_TAC[GSYM abc_polar_through; ABC_POLAR_TRANSFER_IN_THROUGH;
    IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:A#num->num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `mo = tr_mv_polynomial_monomial (integer_mod_ring p) (n0:A#num->num)
           (ring_1 (integer_mod_ring p))` THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `(JJ:B->bool) CROSS {h:num | h < s}`;
    `abc_polar_action_pair (abc_polar_wlower (integer_mod_ring p) p s
                                             (JJ:B->bool))`;
    `abc_witt_wt p:B#num->real`;
    `(L:((A#num->num)->int)->((B#num->num)->int)) mo`;
    `g:(B#num->num)->int`]
    ABC_POLAR_GRADED_PAIR_DETECT_OVERLAP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[abc_polar_poly_linear; ABC_POLAR_MONO_IN; ABC_POLAR_MONO_IN_THROUGH];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:B#num->num`
    (X_CHOOSE_THEN `n:B#num->num` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `n:B#num->num` THEN ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`mo:(A#num->num)->int`;
    `abc_homogeneous_weight (abc_polar_gen_weight p) (n0:A#num->num)`] o
   MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] ABC_POLAR_TRANSFER_RET_HOMOG)) THEN
  ASM_SMT_TAC[ABC_IS_WEIGHTED_HOMOGENEOUS_MONOMIAL; abc_is_weighted_homogeneous;
    ABC_POLAR_WEIGHT_WT; ABC_POLAR_MONO_IN]);;

let ABC_POLAR_TRANSFER_ONE = prove
 (`!p s (II:A->bool) (JJ:B->bool) (A:A->B->int) D q L.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ FINITE II /\ FINITE JJ /\
        abc_polar_tri_retraction II JJ p s
          (abc_polar_image (integer_mod_ring p) p s II JJ A) D q L /\
        &D < &p pow s
        ==> abc_polar_transfer p s II JJ D L (poly_1 (integer_mod_ring p)) =
            poly_1 (integer_mod_ring p)`,
  ABC_POLAR_TRANSFER_SETUP_TAC THEN
  MP_TAC(INST [`poly_1 (integer_mod_ring p):(B#num->num)->int`,
               `g:(B#num->num)->int`] (SPEC_ALL ABC_POLAR_TRANSFER_RESPONSE)) THEN
  ASM_REWRITE_TAC[ABC_POLAR_POLY_CLOSED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "resp"))) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:A#num->num` THEN
  ASM_CASES_TAC `m:A#num->num = monomial_1` THENL
   [ASM_SMT_TAC[abc_polar_tri_retraction; abc_polar_retraction;
     ABC_POLAR_TRANSFER_IN_THROUGH; ABC_POLAR_POLY_CLOSED; ABC_WITT_DEG_ONE;
       ABC_POLAR_ACTION_PAIR_ONE; poly_1; poly_const];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_1 (integer_mod_ring p) (m:A#num->num) = ring_0 (integer_mod_ring p)`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[poly_1; poly_const]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_SLOT_WEIGHT_GE_ONE) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ABC_POLAR_POLY_SUPPORT_MONOMIAL; monomial]; DISCH_TAC] THEN
  ASM_SMT_TAC[ABC_POLAR_TRANSFER_SUPPORT; ABC_POLAR_POLY_CLOSED; poly_1; poly_const;
    ABC_WITT_WEIGHT_MONOMIAL_1]);;

(* ------------------------------------------------------------------------- *)
(* Channel degree bound (ABC_POLAR_TRANSFER_AXIS).                           *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_TRANSFER_CHANNEL_WEIGHT = prove
 (`!p s (II:A->bool) i (n:A#num->num).
        monomial (II CROSS {h | h < s}) n
        ==> abc_witt_weight
              (abc_witt_scaled_wt p (\j. if j = i then &1 else &0)) n =
            &(nsum {h | h < s} (\h. n (i,h) * p EXP h))`,
  REWRITE_TAC[monomial] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_witt_weight; abc_witt_scaled_wt; abc_witt_wt] THEN
  SIMP_TAC[REAL_OF_NUM_SUM; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
  ABBREV_TAC
   `F0 = \x:A#num. &(n x) * (if FST x = i then &1 else &0) * &p pow SND x` THEN
  SUBGOAL_THEN
   `sum {h | h < s} (\h. &((n:A#num->num) (i,h)) * &p pow h) =
    sum (IMAGE (\h:num. (i:A,h)) {h | h < s}) F0`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_IMAGE; SUM_EQ; o_THM];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `sum (monomial_vars (n:A#num->num) UNION IMAGE (\h:num. (i:A,h)) {h | h < s}) F0` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET_UNION] THEN X_GEN_TAC `x:A#num` THEN
    REWRITE_TAC[IN_UNION] THEN STRIP_TAC THEN
    EXPAND_TAC "F0" THEN
    UNDISCH_TAC `~((x:A#num) IN monomial_vars n)` THEN
    ASM_SIMP_TAC[monomial_vars; IN_ELIM_THM; REAL_MUL_LZERO];
    ASM_SMT_TAC[SUM_SUPERSET; IN_IMAGE; IN_CROSS]]);;

let ABC_POLAR_TRANSFER_AXIS = prove
 (`!p s (II:A->bool) (JJ:B->bool) (A:A->B->int) D q L g i.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ FINITE II /\ FINITE JJ /\
        abc_polar_tri_retraction II JJ p s
          (abc_polar_image (integer_mod_ring p) p s II JJ A) D q L /\
        &D < &p pow s /\
        g IN ring_carrier(poly_ring (integer_mod_ring p)
                                    (JJ CROSS {h | h < s})) /\
        i IN II
        ==> abc_witt_deg (integer_mod_ring p)
              (\x. if FST x = i then abc_witt_wt p x else &0)
              (&s * &q * &p pow (s - 1))
              (abc_polar_transfer p s II JJ D L g)`,
  ABC_POLAR_TRANSFER_SETUP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_TRANSFER_RESPONSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:A#num. if FST x = i then abc_witt_wt p x else &0) =
    abc_witt_scaled_wt p (\j:A. if j = i then &1 else &0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[abc_witt_scaled_wt];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_polar_graded_pair (integer_mod_ring p) ((II:A->bool) CROSS {h:num | h < s})
      (abc_polar_action_pair (abc_polar_wlower (integer_mod_ring p) p s II))
      (abc_witt_scaled_wt p (\j:A. if j = i then &1 else &0))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_ACTION_LOWERS_GRADED; ABC_POLAR_WLOWER_SCALED];
    ALL_TAC] THEN
  REWRITE_TAC[abc_witt_deg; abc_witt_on_supp] THEN
  X_GEN_TAC `m:A#num->num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `(II:A->bool) CROSS {h:num | h < s}`;
    `abc_polar_action_pair (abc_polar_wlower (integer_mod_ring p) p s
                                             (II:A->bool))`;
    `abc_witt_scaled_wt p (\j:A. if j = i then &1 else &0)`;
    `{m:A#num->num | abc_witt_weight (abc_witt_wt p) m <= &D}`;
    `abc_polar_transfer p s (II:A->bool) (JJ:B->bool) D L g`;
    `m:A#num->num`]
    ABC_POLAR_GRADED_PAIR_DETECT_SUPPORT) THEN
  ASM_REWRITE_TAC[GSYM abc_polar_through; ABC_POLAR_TRANSFER_IN_THROUGH;
    IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:A#num->num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check ((=) `abc_witt_weight (abc_witt_scaled_wt p
    (\j:A. if j = i then &1 else &0)) (m:A#num->num)` o rand o concl)) THEN
  ASM_SIMP_TAC[ABC_POLAR_TRANSFER_CHANNEL_WEIGHT; REAL_OF_NUM_MUL; REAL_OF_NUM_POW;
    REAL_OF_NUM_LE; GSYM NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(L:((A#num->num)->int)->((B#num->num)->int))
      (tr_mv_polynomial_monomial (integer_mod_ring p) (n0:A#num->num)
         (ring_1 (integer_mod_ring p))) = poly_0 (integer_mod_ring p)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
      ABC_POLAR_TRI_RETRACTION_KILL_CHANNEL)) THEN
    EXISTS_TAC `i:A` THEN ASM_SIMP_TAC[ABC_POLAR_MONO_IN] THEN
    X_GEN_TAC `d:A#num->num` THEN
    REWRITE_TAC[TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check ((=) `d:A#num->num` o rand o concl)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_POLAR_FUNCTIONAL_0; ABC_POLAR_BILINEAR_RIGHT;
    ABC_POLAR_MONO_IN_THROUGH]);;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: translations by Witt vectors on a finite variable set.   *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_TRANSFER_LOW_0 = prove
 (`!(k:K ring) p (u:(A#num->num)->K). abc_witt_low k (abc_witt_wt p) (&0) u`,
  SIMP_TAC[abc_witt_low; abc_witt_on_supp; ABC_WITT_WEIGHT_NONNEG; ABC_WITT_WT_NONNEG]);;

let ABC_POLAR_TRANSFER_HOMOG_DEG = prove
 (`!(k:K ring) p (f:(A#num->num)->K) n d.
        abc_is_weighted_homogeneous k (abc_polar_gen_weight p) f n /\ &n <= d
        ==> abc_witt_deg k (abc_witt_wt p) d f`,
  ASM_SMT_TAC[ABC_POLAR_HOMOG_WT_IFF; abc_witt_homog; abc_witt_deg; abc_witt_on_supp]);;

let ABC_POLAR_TRANSFER_SHIFT_IN = prove
 (`!p s (k:K ring) (JJ:B->bool) (z:B->num->K) f.
        prime p /\ ~(p = 2) /\
        (!j. j IN JJ ==> z j IN ring_carrier(abc_witt_w p s k)) /\
        f IN ring_carrier(poly_ring k (JJ CROSS {h | h < s}))
        ==> abc_witt_shift p s k z f IN
            ring_carrier(poly_ring k (JJ CROSS {h | h < s}))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `s:num`; `k:K ring`; `JJ:B->bool`; `z:B->num->K`;
                `f:(B#num->num)->K`]
    (INST_TYPE [`:B`,`:A`] ABC_POLAR_WITT_ACTION_SHIFT_RESTRICT)) THEN
  ASM_SMT_TAC[ABC_POLAR_WITT_ACTION_SHIFT_IN; RING_0]);;

let ABC_POLAR_TRANSFER_CONSTANT_COEFF_SHIFT = prove
 (`!p s (k:K ring) (JJ:B->bool) (z:B->num->K) f.
        prime p /\ ~(p = 2) /\
        (!j. j IN JJ ==> z j IN ring_carrier(abc_witt_w p s k)) /\
        f IN ring_carrier(poly_ring k (JJ CROSS {h | h < s}))
        ==> abc_witt_shift p s k z f monomial_1 = abc_witt_waeval (k,k) I z f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `s:num`; `k:K ring`; `JJ:B->bool`; `z:B->num->K`;
                `f:(B#num->num)->K`]
    (INST_TYPE [`:B`,`:A`] ABC_POLAR_WITT_ACTION_SHIFT_RESTRICT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_WITT_CONSTANT_COEFF_SHIFT o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_WITT_ACTION_VS_WP; RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[abc_witt_waeval] THEN MATCH_MP_TAC POLY_EXTEND_EQ THEN
  EXISTS_TAC `(JJ:B->bool) CROSS {h:num | h < s}` THEN
  ASM_SMT_TAC[IN_CROSS; ABC_WITT_W_CARRIER]);;

let ABC_POLAR_TRANSFER_LINEAR_SUB = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) L x y.
        abc_polar_poly_linear k vs ws L /\
        x IN ring_carrier(poly_ring k vs) /\ y IN ring_carrier(poly_ring k vs)
        ==> L (poly_sub k x y) = poly_sub k (L x) (L y)`,
  REWRITE_TAC[abc_polar_poly_linear] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(L:((V->num)->K)->((W->num)->K)) y IN ring_carrier(poly_ring k (ws:W->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_POLAR_POLY_SUB_CMUL; ABC_POLAR_POLY_CLOSED; POLY_CONST;
               RING_NEG; RING_1]);;

let ABC_POLAR_TRANSFER_ACTION_DEG = prove
 (`!(k:K ring) (vs:A#num->bool) a p u g d.
        abc_polar_action k vs vs a /\
        abc_polar_action_lowers k vs a (abc_witt_wt p) /\
        u IN ring_carrier(poly_ring k vs) /\
        g IN ring_carrier(poly_ring k vs) /\
        abc_witt_deg k (abc_witt_wt p) d g
        ==> abc_witt_deg k (abc_witt_wt p) d (a u g)`,
  ASM_SMT_TAC[ABC_POLAR_ACTION_LOWERS_DEG; ABC_POLAR_TRANSFER_LOW_0]);;

(* ------------------------------------------------------------------------- *)
(* Equivariance: the lowering action, translations, jets.                    *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_TRANSFER_PULL_WLOWER = prove
 (`!p s (II:A->bool) (JJ:B->bool) (A:A->B->int) D q L g u mm.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ FINITE II /\ FINITE JJ /\
        abc_polar_tri_retraction II JJ p s
          (abc_polar_image (integer_mod_ring p) p s II JJ A) D q L /\
        &D < &p pow s /\
        g IN ring_carrier(poly_ring (integer_mod_ring p)
                                    (JJ CROSS {h | h < s})) /\
        abc_witt_deg (integer_mod_ring p) (abc_witt_wt p) (&D) g /\
        u IN ring_carrier(poly_ring (integer_mod_ring p)
                                    (II CROSS {h | h < s})) /\
        abc_is_weighted_homogeneous (integer_mod_ring p)
          (abc_polar_gen_weight p) u mm
        ==> abc_polar_pull (integer_mod_ring p) p s JJ A
              (abc_polar_wlower (integer_mod_ring p) p s II u
                 (abc_polar_transfer p s II JJ D L g)) =
            abc_polar_wlower (integer_mod_ring p) p s JJ (L u) g`,
  ABC_POLAR_TRANSFER_SETUP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_TRANSFER_RESPONSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(L:((A#num->num)->int)->((B#num->num)->int)) u IN
    ring_carrier(poly_ring (integer_mod_ring p) ((JJ:B->bool) CROSS {h:num | h < s}))`
  ASSUME_TAC THENL [ASM_SMT_TAC[abc_polar_poly_linear]; ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_polar_wlower (integer_mod_ring p) p s II u
      (abc_polar_transfer p s (II:A->bool) (JJ:B->bool) D L g) IN
    ring_carrier(poly_ring (integer_mod_ring p) (II CROSS {h:num | h < s})) /\
    abc_witt_deg (integer_mod_ring p) (abc_witt_wt p) (&D)
      (abc_polar_wlower (integer_mod_ring p) p s II u
         (abc_polar_transfer p s (II:A->bool) (JJ:B->bool) D L g))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_ACTION_IN; ABC_POLAR_TRANSFER_ACTION_DEG];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_POLAR_PERFECT_ON_EXT_MONOMIAL THEN
  MAP_EVERY EXISTS_TAC
   [`integer_mod_ring p`; `(JJ:B->bool) CROSS {h:num | h < s}`;
    `abc_polar_action_pair (abc_polar_wlower (integer_mod_ring p) p s
                                             (JJ:B->bool))`;
    `abc_witt_wt p:B#num->real`; `&D:real`] THEN
  ASM_SIMP_TAC[ABC_POLAR_PULL_IN; ABC_POLAR_PULL_DEG; ABC_POLAR_ACTION_IN;
               ABC_POLAR_TRANSFER_ACTION_DEG; ABC_POLAR_WITT_ACTION_VS_WP] THEN
  X_GEN_TAC `m:B#num->num` THEN STRIP_TAC THEN
  ABBREV_TAC
   `mo = tr_mv_polynomial_monomial (integer_mod_ring p) (m:B#num->num)
           (ring_1 (integer_mod_ring p))` THEN
  SUBGOAL_THEN
   `mo IN ring_carrier(poly_ring (integer_mod_ring p)
                                 ((JJ:B->bool) CROSS {h:num | h < s}))`
  ASSUME_TAC THENL [EXPAND_TAC "mo" THEN ASM_SIMP_TAC[ABC_POLAR_MONO_IN];
                    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_POLAR_PAIR_PULL] THEN
  ABBREV_TAC `nn = abc_homogeneous_weight (abc_polar_gen_weight p) (m:B#num->num)` THEN
  SUBGOAL_THEN
   `abc_is_weighted_homogeneous (integer_mod_ring p) (abc_polar_gen_weight p)
      (mo:(B#num->num)->int) nn`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["mo"; "nn"] THEN
    REWRITE_TAC[ABC_IS_WEIGHTED_HOMOGENEOUS_MONOMIAL];
    ALL_TAC] THEN
  ABBREV_TAC
   `X = poly_extend (integer_mod_ring p,
                     poly_ring (integer_mod_ring p) ((II:A->bool) CROSS {h:num | h < s}))
          (poly_const (integer_mod_ring p))
          (abc_polar_image (integer_mod_ring p) p s II (JJ:B->bool) A) mo` THEN
  SUBGOAL_THEN
   `X IN ring_carrier(poly_ring (integer_mod_ring p)
                                ((II:A->bool) CROSS {h:num | h < s})) /\
    abc_is_weighted_homogeneous (integer_mod_ring p) (abc_polar_gen_weight p)
      (X:(A#num->num)->int) nn`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_EXTEND; ABC_HOMOGENEOUS_BIND1; ABC_POLAR_IMAGE_IN;
      ABC_POLAR_IMAGE_IS_WEIGHTED_HOMOGENEOUS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_is_weighted_homogeneous (integer_mod_ring p) (abc_polar_gen_weight p)
      (poly_mul (integer_mod_ring p) X u:(A#num->num)->int) (nn + mm) /\
    abc_is_weighted_homogeneous (integer_mod_ring p) (abc_polar_gen_weight p)
      (poly_mul (integer_mod_ring p) mo
         ((L:((A#num->num)->int)->((B#num->num)->int)) u)) (nn + mm)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_IS_WEIGHTED_HOMOGENEOUS_MUL; ABC_POLAR_TRANSFER_RET_HOMOG];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM ABC_POLAR_ACTION_PAIR_MUL] THEN
  ASM_CASES_TAC `nn + mm <= (D:num)` THENL
   [ASM_SIMP_TAC[ABC_POLAR_TRANSFER_IN_THROUGH; ABC_POLAR_POLY_CLOSED;
                 ABC_POLAR_TRANSFER_HOMOG_DEG; REAL_OF_NUM_LE] THEN
    ASM_SMT_TAC[ABC_POLAR_RETRACTION_AEVAL_MUL; abc_polar_tri_retraction;
      ABC_POLAR_IMAGE_IN; ABC_POLAR_IMAGE_IS_WEIGHTED_HOMOGENEOUS];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_POLAR_GRADED_PAIR_ZERO_OF_DEG_LT;
    ABC_POLAR_POLY_CLOSED; ABC_POLAR_HOMOG_WT_IFF]);;

let ABC_POLAR_TRANSFER_SHIFT = prove
 (`!p s (II:A->bool) (JJ:B->bool) (A:A->B->int) D q L g (z:B->num->int).
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ FINITE II /\ FINITE JJ /\
        abc_polar_tri_retraction II JJ p s
          (abc_polar_image (integer_mod_ring p) p s II JJ A) D q L /\
        &D < &p pow s /\
        g IN ring_carrier(poly_ring (integer_mod_ring p)
                                    (JJ CROSS {h | h < s})) /\
        abc_witt_deg (integer_mod_ring p) (abc_witt_wt p) (&D) g /\
        (!j. j IN JJ
             ==> z j IN ring_carrier(abc_witt_w p s (integer_mod_ring p)))
        ==> abc_witt_shift p s (integer_mod_ring p)
              (abc_polar_encode (abc_witt_w p s (integer_mod_ring p)) JJ A z)
              (abc_polar_transfer p s II JJ D L g) =
            abc_polar_transfer p s II JJ D L
              (abc_witt_shift p s (integer_mod_ring p) z g)`,
  ABC_POLAR_TRANSFER_SETUP_TAC THEN
  SUBGOAL_THEN
   `abc_witt_shift p s (integer_mod_ring p) (z:B->num->int) g IN
    ring_carrier(poly_ring (integer_mod_ring p) ((JJ:B->bool) CROSS {h:num | h < s}))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ABC_POLAR_TRANSFER_SHIFT_IN]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_POLAR_TRANSFER_RESPONSE) THEN
  MP_TAC(INST [`abc_witt_shift p s (integer_mod_ring p) (z:B->num->int) g`,
               `g:(B#num->num)->int`] (SPEC_ALL ABC_POLAR_TRANSFER_RESPONSE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ABC_POLAR_PERFECT_ON_EXT_MONOMIAL THEN
  MAP_EVERY EXISTS_TAC
   [`integer_mod_ring p`; `(II:A->bool) CROSS {h:num | h < s}`;
    `abc_polar_action_pair (abc_polar_wlower (integer_mod_ring p) p s
                                             (II:A->bool))`;
    `abc_witt_wt p:A#num->real`; `&D:real`] THEN
  ASM_SIMP_TAC[ABC_POLAR_TRANSFER_SHIFT_IN; ABC_WITT_DEG_SHIFT;
               ABC_POLAR_ENCODE_IN; ABC_POLAR_WITT_ACTION_VS_WP] THEN
  X_GEN_TAC `m:A#num->num` THEN STRIP_TAC THEN
  ABBREV_TAC
   `mo = tr_mv_polynomial_monomial (integer_mod_ring p) (m:A#num->num)
           (ring_1 (integer_mod_ring p))` THEN
  SUBGOAL_THEN
   `mo IN ring_carrier(poly_ring (integer_mod_ring p)
                                 ((II:A->bool) CROSS {h:num | h < s})) /\
    mo IN abc_polar_through (integer_mod_ring p)
            ((II:A->bool) CROSS {h:num | h < s}) (abc_witt_wt p) (&D) /\
    abc_is_weighted_homogeneous (integer_mod_ring p) (abc_polar_gen_weight p)
      mo (abc_homogeneous_weight (abc_polar_gen_weight p) (m:A#num->num))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_MONO_IN; ABC_POLAR_MONO_IN_THROUGH;
     ABC_IS_WEIGHTED_HOMOGENEOUS_MONOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(L:((A#num->num)->int)->((B#num->num)->int)) mo IN
    ring_carrier(poly_ring (integer_mod_ring p) ((JJ:B->bool) CROSS {h:num | h < s}))`
  ASSUME_TAC THENL [ASM_SMT_TAC[abc_polar_poly_linear]; ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_polar_wlower (integer_mod_ring p) p s (II:A->bool) mo
      (abc_polar_transfer p s II (JJ:B->bool) D L g) IN
    ring_carrier(poly_ring (integer_mod_ring p) (II CROSS {h:num | h < s})) /\
    abc_polar_wlower (integer_mod_ring p) p s (JJ:B->bool)
      ((L:((A#num->num)->int)->((B#num->num)->int)) mo) g IN
    ring_carrier(poly_ring (integer_mod_ring p) (JJ CROSS {h:num | h < s}))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ABC_POLAR_ACTION_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC[abc_polar_action_pair; GSYM ABC_POLAR_SHIFT_WLOWER; ABC_POLAR_ENCODE_IN;
    ABC_WITT_CONSTANT_COEFF_SHIFT; ABC_POLAR_WITT_ACTION_VS_WP;
    GSYM ABC_POLAR_WAEVAL_PULL; RING_HOMOMORPHISM_I; ABC_POLAR_TRANSFER_PULL_WLOWER] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABC_POLAR_TRANSFER_CONSTANT_COEFF_SHIFT THEN
  EXISTS_TAC `JJ:B->bool` THEN ASM_REWRITE_TAC[]);;

let ABC_POLAR_JET_TRANSFER = prove
 (`!p s (II:A->bool) (JJ:B->bool) (A:A->B->int) D q L f g (z:B->num->int) b.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ FINITE II /\ FINITE JJ /\
        abc_polar_tri_retraction II JJ p s
          (abc_polar_image (integer_mod_ring p) p s II JJ A) D q L /\
        &D < &p pow s /\
        f IN ring_carrier(poly_ring (integer_mod_ring p)
                                    (JJ CROSS {h | h < s})) /\
        g IN ring_carrier(poly_ring (integer_mod_ring p)
                                    (JJ CROSS {h | h < s})) /\
        abc_witt_deg (integer_mod_ring p) (abc_witt_wt p) (&D) f /\
        abc_witt_deg (integer_mod_ring p) (abc_witt_wt p) (&D) g /\
        (!j. j IN JJ
             ==> z j IN ring_carrier(abc_witt_w p s (integer_mod_ring p))) /\
        abc_witt_jet p s (integer_mod_ring p) z b f g
        ==> abc_witt_jet p s (integer_mod_ring p)
              (abc_polar_encode (abc_witt_w p s (integer_mod_ring p)) JJ A z) b
              (abc_polar_transfer p s II JJ D L f)
              (abc_polar_transfer p s II JJ D L g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_witt_jet; abc_witt_high; abc_witt_on_supp] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_TRANSFER_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM ABC_POLAR_TRANSFER_LINEAR_SUB; ABC_POLAR_TRANSFER_SHIFT;
               ABC_POLAR_POLY_CLOSED; ABC_WITT_DEG_SUB] THEN
  X_GEN_TAC `m:A#num->num` THEN DISCH_TAC THEN
  MP_TAC(INST
   [`abc_witt_shift p s (integer_mod_ring p) (z:B->num->int)
       (poly_sub (integer_mod_ring p) f g)`,`g:(B#num->num)->int`]
   (SPEC_ALL ABC_POLAR_TRANSFER_SUPPORT)) THEN
  ASM_SIMP_TAC[ABC_POLAR_TRANSFER_SHIFT_IN; ABC_POLAR_POLY_CLOSED] THEN
  ASM_SMT_TAC[]);;
