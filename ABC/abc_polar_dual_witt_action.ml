(* ========================================================================= *)
(* A polynomial presentation of the Witt distributions in low weights: over  *)
(* a field of characteristic p, on finitely many Witt variables of length    *)
(* s >= 1, the action wlower (abc_polar_wlower k p s II) of the polynomials  *)
(* in the slot variables by the commuting invariant derivatives extracting   *)
(* the base increments of exponent p^h (h < s); it lowers the slot weights   *)
(* (ABC_POLAR_WLOWER_LOWERS), and its pairing is perfect on every truncated  *)
(* range of weights below p^s (ABC_POLAR_WLOWER_PERFECT).                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Witt notions as in ABC/abc_witt_defs.ml (abc_witt_inv_deriv,            *)
(*   abc_witt_wt, abc_witt_scaled_wt, abc_witt_shift); actions, pairings     *)
(*   and the truncated ranges as in ABC/abc_polar_dual_action.ml.            *)
(* - The variables are the set II CROSS {h | h < s} of slot variables,       *)
(*   II:A->bool (with FINITE II for the perfectness); the action is on the   *)
(*   polynomials over the field k on these variables (a subring of           *)
(*   abc_witt_wp k s).                                                       *)
(* - abc_polar_tests p x is the multi-index                                  *)
(*   \y. if y = (FST x,0) then p EXP SND x else 0; the zero multi-index is   *)
(*   monomial_1.                                                             *)
(* - abc_polar_wlower k p s II is defined by choice;                         *)
(*   ABC_POLAR_WLOWER_ACTION and ABC_POLAR_WLOWER_X are its specification.   *)
(* - The hypotheses are field k, ring_char k = p, prime p with ~(p = 2)      *)
(*   (ABC/abc_witt_vec.ml), ~(s = 0), and FINITE II. Tuples of Witt vectors  *)
(*   have values in the carrier on II.                                       *)
(* - Proof route of ABC_POLAR_WITT_ACTION_ADDITIVE_MONOMIALS (no algebraic   *)
(*   closure): by the Taylor formula ABC_WITT_WAEVAL_ADD_OF_SUBSET, g minus  *)
(*   its constant term is additive in the Witt points over every ring with   *)
(*   a ring homomorphism from k, so it kills p times every point. Over       *)
(*   L = poly_ring k (:A#num) with the coefficient map Frobenius after       *)
(*   poly_const, p times the point with slots X (i,j+1) is the Frobenius     *)
(*   image of the point with slots X (i,j) for j > 0 and 0 for j = 0;        *)
(*   Frobenius is injective on the domain L, so evaluation at every point    *)
(*   with zero base slots gives the constant term.                           *)
(*   ABC_POLAR_SINGLE_OF_EVAL_ADD_DOMAIN over the infinite domain            *)
(*   poly_ring k (:1) of characteristic p then gives the monomials.          *)
(* - Internal lemmas: carriers (ABC_POLAR_WITT_ACTION_VS_WP, _VS_FULL,       *)
(*   _EXTEND_IN, _COADD_VARS, _COEFF_L_IN, _INV_DERIV_IN), linearity of      *)
(*   invariant derivatives and translations (_INV_DERIV_ADD,                 *)
(*   _INV_DERIV_CMUL, _INV_DERIV_LINEAR, _INV_DERIV_0, _SHIFT_RESTRICT,      *)
(*   _SHIFT_IN, _SHIFT_LINEAR, _SHIFT_WLOWER_ALL), the choice specification  *)
(*   _SPEC and _WLOWER_IN, weights (_WEIGHT_SINGLE, _SCALED_TESTS), and the  *)
(*   kernel argument for ABC_POLAR_WLOWER_KERNEL                             *)
(*   (ABC_POLAR_WITT_ACTION_NSMUL, _WAEVAL_MONO_1, _TAYLOR_CONST,            *)
(*   _VAR_POINT, _FROB_POINT, _BASE_KILL, _W_SLOT0, _ADD_SUB, _BASE_ADD,     *)
(*   _INFINITE_POLY1, _EVALUATE_CONST, _TRUNC_POINT, _WAEVAL_SUB_CONST,      *)
(*   _CONST_MAP_IN, _RING_ADDSUB and _ADDITIVE_MONOMIALS).                   *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_polar_dual_action.ml";;
needs "ABC/abc_polar_dual_primitives.ml";;
needs "ABC/abc_witt_translate_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The test multi-indices (abc_polar_tests).                                 *)
(* ------------------------------------------------------------------------- *)

let abc_polar_tests = new_definition
 `abc_polar_tests (p:num) (x:A#num) =
        \y:A#num. if y = (FST x,0) then p EXP (SND x) else 0`;;

let ABC_POLAR_TESTS_NE_ZERO = prove
 (`!p (x:A#num). prime p ==> ~(abc_polar_tests p x = monomial_1)`,
  ASM_SMT_TAC[abc_polar_tests; monomial_1; EXP_EQ_0; PRIME_0]);;

(* ------------------------------------------------------------------------- *)
(* The lowering action (abc_polar_wlower).                                   *)
(* ------------------------------------------------------------------------- *)

let abc_polar_wlower = new_definition
 `abc_polar_wlower (k:K ring) (p:num) (s:num) (II:A->bool) =
        @a. abc_polar_action k (II CROSS {h | h < s})
                                    (II CROSS {h | h < s}) a /\
            !x g. x IN II CROSS {h | h < s} /\
                  g IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
                  ==> a (poly_var k x) g =
                      abc_witt_inv_deriv p s k (abc_polar_tests p x) g`;;

let ABC_POLAR_WITT_ACTION_VS_WP = prove
 (`!(k:K ring) s (II:A->bool) (f:(A#num->num)->K).
        f IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
        ==> f IN ring_carrier(abc_witt_wp k s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_wp] THEN
  MATCH_MP_TAC POLY_RING_MONO THEN
  EXISTS_TAC `(II:A->bool) CROSS {h:num | h < s}` THEN ASM_SMT_TAC[IN_CROSS]);;

let ABC_POLAR_WITT_ACTION_VS_FULL = prove
 (`!(k:K ring) s (II:A->bool) (f:(A#num->num)->K).
        f IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
        ==> f IN ring_carrier(poly_ring k (:A#num))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[POLY_RING_MONO; SUBSET_UNIV]);;

let ABC_POLAR_WITT_ACTION_EXTEND_IN = prove
 (`!(r:A ring) (r':B ring) h (x:V->B) (vs:V->bool) (t:B->bool) p.
        t subring_of r' /\ p IN ring_carrier(poly_ring r vs) /\
        (!m. h(p m) IN t) /\ (!i. i IN vs ==> x i IN t)
        ==> poly_extend (r,r') h x p IN t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_extend (r:A ring,r':B ring) h (x:V->B) p =
    poly_extend (r,r') h (\i. if i IN vs then x i else ring_0 r') p`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[POLY_EXTEND_EQ; subring_of];
    ASM_SMT_TAC[POLY_EXTEND_IN_SUBRING; IN_SUBRING_0]]);;

let ABC_POLAR_WITT_ACTION_COADD_VARS = prove
 (`!p s (k:K ring) (II:A->bool) f.
        prime p /\ ~(p = 2) /\
        f IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
        ==> abc_witt_coadd p s k f IN
            ring_carrier(poly_ring k
              {u:(A#num)+(A#num) |
                 tr_sum_elim (\v:A#num. v IN II CROSS {h | h < s})
                             (\v:A#num. v IN II CROSS {h | h < s}) u})`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_coadd; abc_witt_waeval] THEN
  MATCH_MP_TAC ABC_POLAR_WITT_ACTION_EXTEND_IN THEN
  EXISTS_TAC `(II:A->bool) CROSS {h:num | h < s}` THEN
  ASM_SIMP_TAC[POLY_RING_SUBRING_OF_POLY_RING; SUBSET_UNIV] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[POLY_CONST; POLY_MONOMIAL_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:A`; `j:num`] THEN STRIP_TAC THEN
  MATCH_MP_TAC ABC_WITT_W_ADD_SUBRING THEN
  ASM_SIMP_TAC[POLY_RING_SUBRING_OF_POLY_RING; SUBSET_UNIV;
               ABC_WITT_RENAME_WX_IN_CARRIER] THEN
  ASM_SMT_TAC[o_THM; abc_witt_wx; TR_MV_POLYNOMIAL_RENAME_VAR; POLY_VAR; tr_sum_elim;
    IN_CROSS; poly_0; TR_MV_POLYNOMIAL_RENAME_CONST; RING_0; POLY_CONST]);;

let ABC_POLAR_WITT_ACTION_COEFF_L_IN = prove
 (`!(k:K ring) (vs:V->bool) (m:V->num) (Q:((V+V)->num)->K).
        Q IN ring_carrier(poly_ring k
               {u:V+V | tr_sum_elim (\v:V. v IN vs) (\v:V. v IN vs) u})
        ==> abc_witt_coeff_l m Q IN ring_carrier(poly_ring k vs)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; poly_vars;
              UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABC_WITT_COEFF_L_POLYNOMIAL THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `n:V->num` THEN REWRITE_TAC[ABC_WITT_COEFF_COEFF_L] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `tr_sum_elim (m:V->num) (n:V->num)`) THEN
    ASM_REWRITE_TAC[TR_SUM_ELIM_MONOMIAL_VARS; SUBSET; IN_ELIM_THM;
                    IN_UNION; IN_IMAGE] THEN
    MESON_TAC[tr_sum_elim]]);;

let ABC_POLAR_WITT_ACTION_INV_DERIV_IN = prove
 (`!p s (k:K ring) (II:A->bool) m f.
        prime p /\ ~(p = 2) /\
        f IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
        ==> abc_witt_inv_deriv p s k m f IN
            ring_carrier(poly_ring k (II CROSS {h | h < s}))`,
  ASM_SMT_TAC[abc_witt_inv_deriv; ABC_POLAR_WITT_ACTION_COEFF_L_IN;
    ABC_POLAR_WITT_ACTION_COADD_VARS]);;

let ABC_POLAR_WITT_ACTION_INV_DERIV_ADD = prove
 (`!p s (k:K ring) m (f:(V#num->num)->K) g.
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp k s) /\
        g IN ring_carrier(abc_witt_wp k s)
        ==> abc_witt_inv_deriv p s k m (poly_add k f g) =
            poly_add k (abc_witt_inv_deriv p s k m f)
                       (abc_witt_inv_deriv p s k m g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_inv_deriv] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`] ABC_WITT_COADD_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:(V#num->num)->K`; `g:(V#num->num)->K`] o
             MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  ASM_SIMP_TAC[ABC_WITT_WP_IN_FULL_TB; POLY_RING_CLAUSES; FUN_EQ_THM;
    ABC_WITT_COEFF_COEFF_L; poly_add]);;

let ABC_POLAR_WITT_ACTION_INV_DERIV_CMUL = prove
 (`!p s (k:K ring) m (f:(V#num->num)->K) c.
        prime p /\ ~(p = 2) /\ c IN ring_carrier k /\
        f IN ring_carrier(abc_witt_wp k s)
        ==> abc_witt_inv_deriv p s k m (poly_mul k (poly_const k c) f) =
            poly_mul k (poly_const k c) (abc_witt_inv_deriv p s k m f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_witt_inv_deriv] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`] ABC_WITT_COADD_HOM) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`poly_const k c:(V#num->num)->K`;
                              `f:(V#num->num)->K`] o
              MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[POLY_CONST; ABC_WITT_WP_IN_FULL_TB] THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `abc_witt_coadd p s k (poly_const k c:(V#num->num)->K) = poly_const k c`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[abc_witt_coadd; abc_witt_waeval; POLY_EXTEND_CONST;
     RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN ASM_SMT_TAC[ABC_WITT_COEFF_COEFF_L;
    TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY; ABC_WITT_COEFF_L_WP; ABC_WITT_COADD_VARS;
      ABC_WITT_WP_IN_FULL_TB]);;

let ABC_POLAR_WITT_ACTION_INV_DERIV_LINEAR = prove
 (`!p s (k:K ring) (II:A->bool) m.
        prime p /\ ~(p = 2)
        ==> abc_polar_poly_linear k (II CROSS {h | h < s})
              (II CROSS {h | h < s}) (abc_witt_inv_deriv p s k m)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[abc_polar_poly_linear;
    ABC_POLAR_WITT_ACTION_INV_DERIV_IN] THEN CONJ_TAC THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC ABC_POLAR_WITT_ACTION_INV_DERIV_ADD;
    MATCH_MP_TAC ABC_POLAR_WITT_ACTION_INV_DERIV_CMUL] THEN
  ASM_SMT_TAC[ABC_POLAR_WITT_ACTION_VS_WP]);;

let ABC_POLAR_WITT_ACTION_SPEC = prove
 (`!(k:K ring) p s (II:A->bool).
        field k /\ prime p /\ ~(p = 2)
        ==> abc_polar_action k (II CROSS {h | h < s})
              (II CROSS {h | h < s}) (abc_polar_wlower k p s II) /\
            !x g. x IN II CROSS {h | h < s} /\
                  g IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
                  ==> abc_polar_wlower k p s II (poly_var k x) g =
                      abc_witt_inv_deriv p s k (abc_polar_tests p x) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[abc_polar_wlower] THEN
  CONV_TAC SELECT_CONV THEN
  MP_TAC(ISPECL [`k:K ring`; `(II:A->bool) CROSS {h:num | h < s}`;
                 `\x:A#num. abc_witt_inv_deriv p s (k:K ring)
                              (abc_polar_tests p x)`]
         ABC_POLAR_ACTION_EXISTS_OF_COMMUTE) THEN
  ASM_SMT_TAC[ABC_POLAR_WITT_ACTION_INV_DERIV_LINEAR; ABC_WITT_INV_DERIV_COMM;
    ABC_POLAR_WITT_ACTION_VS_WP]);;

let ABC_POLAR_WLOWER_ACTION = prove
 (`!(k:K ring) p s (II:A->bool).
        field k /\ prime p /\ ~(p = 2) /\ ~(s = 0)
        ==> abc_polar_action k (II CROSS {h | h < s})
              (II CROSS {h | h < s}) (abc_polar_wlower k p s II)`,
  SIMP_TAC[ABC_POLAR_WITT_ACTION_SPEC]);;

let ABC_POLAR_WLOWER_X = prove
 (`!(k:K ring) p s (II:A->bool) x g.
        field k /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        x IN II CROSS {h | h < s} /\
        g IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
        ==> abc_polar_wlower k p s II (poly_var k x) g =
            abc_witt_inv_deriv p s k (abc_polar_tests p x) g`,
  SIMP_TAC[ABC_POLAR_WITT_ACTION_SPEC]);;

let ABC_POLAR_WITT_ACTION_WLOWER_IN = prove
 (`!(k:K ring) p s (II:A->bool) u f.
        field k /\ prime p /\ ~(p = 2) /\
        u IN ring_carrier(poly_ring k (II CROSS {h | h < s})) /\
        f IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
        ==> abc_polar_wlower k p s II u f IN
            ring_carrier(poly_ring k (II CROSS {h | h < s}))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_WITT_ACTION_SPEC) THEN
  ASM_SMT_TAC[abc_polar_action; abc_polar_poly_linear]);;

let ABC_POLAR_WITT_ACTION_SHIFT_RESTRICT = prove
 (`!p s (k:K ring) (II:A->bool) z f.
        prime p /\ ~(p = 2) /\
        (!i. i IN II ==> z i IN ring_carrier(abc_witt_w p s k)) /\
        f IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
        ==> abc_witt_shift p s k z f =
            abc_witt_shift p s k
              (\i. if i IN II then z i else ring_0(abc_witt_w p s k)) f`,
  ASM_SMT_TAC[abc_witt_shift; abc_witt_waeval; POLY_EXTEND_EQ; IN_CROSS;
    ABC_WITT_WP_IN_FULL_TB; ABC_WITT_SHIFT_VEC]);;

let ABC_POLAR_WITT_ACTION_SHIFT_IN = prove
 (`!p s (k:K ring) (II:A->bool) z f.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s k)) /\
        f IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
        ==> abc_witt_shift p s k z f IN
            ring_carrier(poly_ring k (II CROSS {h | h < s}))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_shift; abc_witt_waeval] THEN
  MATCH_MP_TAC ABC_POLAR_WITT_ACTION_EXTEND_IN THEN
  ASM_SMT_TAC[POLY_CONST; POLY_MONOMIAL_IN_CARRIER; ABC_WITT_W_ADD_SUBRING;
    POLY_RING_SUBRING_OF_POLY_RING; ABC_WITT_WX_IN_CARRIER;
    ABC_WITT_W_CONST_IN_CARRIER; o_THM; ABC_WITT_W_SLOT_IN_CARRIER; abc_witt_wx;
    POLY_VAR; IN_CROSS; poly_0]);;

let ABC_POLAR_WITT_ACTION_SHIFT_LINEAR = prove
 (`!p s (k:K ring) (II:A->bool) z.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s k))
        ==> abc_polar_poly_linear k (II CROSS {h | h < s})
              (II CROSS {h | h < s}) (abc_witt_shift p s k z)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[abc_polar_poly_linear;
    ABC_POLAR_WITT_ACTION_SHIFT_IN] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`; `z:A->num->K`]
         ABC_WITT_SHIFT_HOM_FULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; POLY_RING_CLAUSES;
     ABC_POLAR_WITT_ACTION_VS_FULL];
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    REWRITE_TAC[CONJUNCT2 POLY_RING_CLAUSES] THEN
    DISCH_THEN(MP_TAC o SPECL [`poly_const k c:(A#num->num)->K`;
                               `x:(A#num->num)->K`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[POLY_CONST; ABC_POLAR_WITT_ACTION_VS_FULL];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[ABC_WITT_SHIFT_C]]);;

let ABC_POLAR_WITT_ACTION_SHIFT_WLOWER_ALL = prove
 (`!(k:K ring) p s (II:A->bool) (z:A->num->K) u f.
        field k /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        (!i. z i IN ring_carrier(abc_witt_w p s k)) /\
        u IN ring_carrier(poly_ring k (II CROSS {h | h < s})) /\
        f IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
        ==> abc_witt_shift p s k z (abc_polar_wlower k p s II u f) =
            abc_polar_wlower k p s II u (abc_witt_shift p s k z f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_POLAR_ACTION_COMMUTES_WITH THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `(II:A->bool) CROSS {h:num | h < s}`] THEN
  ASM_SIMP_TAC[ABC_POLAR_WLOWER_ACTION; ABC_POLAR_WITT_ACTION_SHIFT_LINEAR] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_WLOWER_X; ABC_POLAR_WITT_ACTION_SHIFT_IN] THEN
  ASM_SMT_TAC[ABC_WITT_SHIFT_INV_DERIV; ABC_POLAR_WITT_ACTION_VS_WP]);;

let ABC_POLAR_SHIFT_WLOWER = prove
 (`!(k:K ring) p s (II:A->bool) (z:A->num->K) u f.
        field k /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        (!i. i IN II ==> z i IN ring_carrier(abc_witt_w p s k)) /\
        u IN ring_carrier(poly_ring k (II CROSS {h | h < s})) /\
        f IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
        ==> abc_witt_shift p s k z (abc_polar_wlower k p s II u f) =
            abc_polar_wlower k p s II u (abc_witt_shift p s k z f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
        ==> abc_witt_shift p s k z g =
            abc_witt_shift p s k
              (\i:A. if i IN II then z i else ring_0(abc_witt_w p s (k:K ring)))
              g`
   (fun th -> MP_TAC(SPEC `f:(A#num->num)->K` th) THEN
              MP_TAC(SPEC `abc_polar_wlower k p s II u (f:(A#num->num)->K)` th))
  THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_POLAR_WITT_ACTION_SHIFT_RESTRICT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_POLAR_WITT_ACTION_WLOWER_IN;
    ABC_POLAR_WITT_ACTION_SHIFT_WLOWER_ALL; RING_0]);;

let ABC_POLAR_INV_DERIV_WLOWER = prove
 (`!(k:K ring) p s (II:A->bool) m u f.
        field k /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        u IN ring_carrier(poly_ring k (II CROSS {h | h < s})) /\
        f IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
        ==> abc_witt_inv_deriv p s k m (abc_polar_wlower k p s II u f) =
            abc_polar_wlower k p s II u (abc_witt_inv_deriv p s k m f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_POLAR_ACTION_COMMUTES_WITH THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `(II:A->bool) CROSS {h:num | h < s}`] THEN
  ASM_SIMP_TAC[ABC_POLAR_WLOWER_ACTION; ABC_POLAR_WITT_ACTION_INV_DERIV_LINEAR] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_WLOWER_X; ABC_POLAR_WITT_ACTION_INV_DERIV_IN] THEN
  MATCH_MP_TAC ABC_WITT_INV_DERIV_COMM THEN
  ASM_MESON_TAC[ABC_POLAR_WITT_ACTION_VS_WP]);;

let ABC_POLAR_COEFF_WLOWER = prove
 (`!(k:K ring) p s (II:A->bool) m u f.
        field k /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        u IN ring_carrier(poly_ring k (II CROSS {h | h < s})) /\
        f IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
        ==> abc_polar_wlower k p s II u f m =
            abc_polar_action_pair (abc_polar_wlower k p s II) u
              (abc_witt_inv_deriv p s k m f)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[abc_polar_action_pair;
    GSYM ABC_POLAR_INV_DERIV_WLOWER] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABC_WITT_CONSTANT_COEFF_INV_DERIV THEN
  ASM_MESON_TAC[ABC_POLAR_WITT_ACTION_VS_WP; ABC_POLAR_WITT_ACTION_WLOWER_IN]);;

let ABC_POLAR_SLOT_WEIGHT_GE_ONE = prove
 (`!p (m:A#num->num).
        prime p /\ FINITE(monomial_vars m) /\ ~(m = monomial_1)
        ==> &1 <= abc_witt_weight (abc_witt_wt p) m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?i:A#num. ~(m i = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[monomial_1; FUN_EQ_THM];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `abc_witt_weight (abc_witt_wt p) (monomial_var (i:A#num))` THEN
  ASM_SMT_TAC[ABC_WITT_WEIGHT_MONOMIAL_VAR; ABC_WITT_ONE_LE_WT;
    ABC_WITT_WEIGHT_MONOTONE; monomial_var]);;

let ABC_POLAR_WITT_ACTION_WEIGHT_SINGLE = prove
 (`!(w:V->real) a c.
        abc_witt_weight w (\y. if y = a then c else 0) = &c * w a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_witt_weight; monomial_vars] THEN
  ASM_CASES_TAC `c = 0` THEN
  ASM_REWRITE_TAC[COND_ID; EMPTY_GSPEC; SUM_CLAUSES; REAL_MUL_LZERO] THEN
  SUBGOAL_THEN `{y:V | ~((if y = a then c else 0) = 0)} = {a}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[SUM_SING]]);;

let ABC_POLAR_WT_TESTS = prove
 (`!p (x:A#num).
        abc_witt_weight (abc_witt_wt p) (abc_polar_tests p x) =
        abc_witt_wt p x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_polar_tests; ABC_POLAR_WITT_ACTION_WEIGHT_SINGLE; abc_witt_wt;
    real_pow; REAL_MUL_RID] THEN
  REWRITE_TAC[REAL_OF_NUM_POW]);;

(* ------------------------------------------------------------------------- *)
(* Perfectness in low weights.                                               *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_WITT_ACTION_SCALED_TESTS = prove
 (`!p (v:A->real) (x:A#num).
        abc_witt_weight (abc_witt_scaled_wt p v) (abc_polar_tests p x) =
        abc_witt_scaled_wt p v x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_polar_tests; ABC_POLAR_WITT_ACTION_WEIGHT_SINGLE] THEN
  ASM_SMT_TAC[abc_witt_scaled_wt; abc_witt_wt; real_pow; REAL_MUL_RID;
    REAL_OF_NUM_POW]);;

let ABC_POLAR_WLOWER_SCALED = prove
 (`!(k:K ring) p s (II:A->bool) (v:A->real).
        field k /\ prime p /\ ~(p = 2) /\ ~(s = 0)
        ==> abc_polar_action_lowers k (II CROSS {h | h < s})
              (abc_polar_wlower k p s II) (abc_witt_scaled_wt p v)`,
  ASM_SMT_TAC[abc_polar_action_lowers; ABC_POLAR_WLOWER_X;
    ABC_POLAR_WITT_ACTION_SCALED_TESTS; ABC_WITT_HOMOG_INV_DERIV_SCALED;
    ABC_POLAR_WITT_ACTION_VS_WP]);;

let ABC_POLAR_WLOWER_LOWERS = prove
 (`!(k:K ring) p s (II:A->bool).
        field k /\ prime p /\ ~(p = 2) /\ ~(s = 0)
        ==> abc_polar_action_lowers k (II CROSS {h | h < s})
              (abc_polar_wlower k p s II) (abc_witt_wt p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abc_witt_wt p:A#num->real = abc_witt_scaled_wt p (\i:A. &1)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; abc_witt_scaled_wt; REAL_MUL_LID];
    ASM_SIMP_TAC[ABC_POLAR_WLOWER_SCALED]]);;

let ABC_POLAR_WITT_ACTION_NSMUL = prove
 (`!(W:C ring) (L:B ring) (G:(A->C)->B) c x.
        c IN ring_carrier L /\ (!z. G z IN ring_carrier L) /\
        (!z1 z2. (!i. z1 i IN ring_carrier W) /\ (!i. z2 i IN ring_carrier W)
                 ==> ring_add L (G (\i. ring_add W (z1 i) (z2 i))) c =
                     ring_add L (G z1) (G z2)) /\
        G (\i. ring_0 W) = c /\ (!i. x i IN ring_carrier W)
        ==> !n. G (\i. ring_mul W (ring_of_num W n) (x i)) =
                ring_add L (ring_mul L (ring_of_num L n) (ring_sub L (G x) c))
                           c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[ring_of_num; RING_MUL_LZERO; RING_SUB; RING_ADD_LZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_of_num; RING_ADD_RDISTRIB; RING_OF_NUM; RING_1;
    RING_MUL_LID] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\i. ring_mul W (ring_of_num W n) ((x:A->C) i)`; `x:A->C`]) THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN
  W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN
  ASM_REWRITE_TAC[]);;

let ABC_POLAR_WITT_ACTION_WAEVAL_MONO_1 = prove
 (`!(k:K ring) (L:B ring) h (x:A->num->B).
        ring_homomorphism(k,L) h
        ==> abc_witt_waeval (k,L) h x
              (tr_mv_polynomial_monomial k monomial_1 (ring_1 k)) =
            ring_1 L`,
  ASM_SMT_TAC[ABC_WITT_WAEVAL_MONOMIAL; RING_1; MONOMIAL_VARS_1;
    RING_PRODUCT_CLAUSES; RING_HOMOMORPHISM_1; RING_MUL_LID]);;

let ABC_POLAR_WITT_ACTION_TAYLOR_CONST = prove
 (`!p s (k:K ring) (L:B ring) h (x:A->num->B) y g.
        prime p /\ ~(p = 2) /\ ring_homomorphism(k,L) h /\
        (!i. x i IN ring_carrier(abc_witt_w p s L)) /\
        (!i. y i IN ring_carrier(abc_witt_w p s L)) /\
        g IN ring_carrier(abc_witt_wp k s) /\
        (!m. ~(m = monomial_1) /\ FINITE(monomial_vars m)
             ==> abc_witt_inv_deriv p s k m g = poly_const k (g m))
        ==> ring_add L (abc_witt_waeval (k,L) h
                          (\i. ring_add (abc_witt_w p s L) (x i) (y i)) g)
                       (h (g monomial_1)) =
            ring_add L (abc_witt_waeval (k,L) h x g)
                       (abc_witt_waeval (k,L) h y g)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `t = abc_witt_inv_support p s k (g:(A#num->num)->K) DELETE monomial_1` THEN
  SUBGOAL_THEN `FINITE(t:(A#num->num)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_DELETE; ABC_WITT_FINITE_INV_SUPPORT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((monomial_1:A#num->num) IN t)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_DELETE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:A#num->num. m IN t ==> ~(m = monomial_1) /\ FINITE(monomial_vars m)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_MEM_INV_SUPPORT_IFF;
      ABC_WITT_COEFF_L_SUPPORT_FINITE; abc_witt_inv_deriv; POLY_RING_IMP_POLYNOMIAL;
      ABC_WITT_COADD_POLYNOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_witt_inv_support p s k (g:(A#num->num)->K) SUBSET monomial_1 INSERT t`
  ASSUME_TAC THENL [EXPAND_TAC "t" THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`; `L:B ring`; `h:K->B`;
                 `x:A->num->B`; `y:A->num->B`; `g:(A#num->num)->K`;
                 `monomial_1 INSERT (t:(A#num->num)->bool)`]
         ABC_WITT_WAEVAL_ADD_OF_SUBSET) THEN
  ASM_REWRITE_TAC[FINITE_INSERT] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`; `L:B ring`; `h:K->B`;
                 `\i:A. ring_0(abc_witt_w p s (L:B ring))`; `y:A->num->B`;
                 `g:(A#num->num)->K`;
                 `monomial_1 INSERT (t:(A#num->num)->bool)`]
         ABC_WITT_WAEVAL_ADD_OF_SUBSET) THEN
  ASM_SIMP_TAC[FINITE_INSERT; RING_0; RING_ADD_LZERO; ETA_AX] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `!m. (g:(A#num->num)->K) m IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER; abc_witt_wp]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; ABC_WITT_WAEVAL_IN_CARRIER;
    ABC_WITT_INV_DERIV_ZERO; ABC_POLAR_WITT_ACTION_WAEVAL_MONO_1; RING_MUL_RID;
    ABC_WITT_WAEVAL_C] THEN
  ASM_SIMP_TAC[ABC_WITT_WAEVAL_ZERO; ABC_WITT_WP_RING_POLYNOMIAL] THEN
  W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN
  ASM_SMT_TAC[ABC_WITT_WAEVAL_IN_CARRIER; RING_SUM; RING_HOMOMORPHISM_IN_CARRIER]);;

let ABC_POLAR_WITT_ACTION_VAR_POINT = prove
 (`!p s (k:K ring) (P:num->bool) (v:num->A#num).
        prime p /\ ~(p = 2) /\ (!j. P j ==> j < s)
        ==> (\j. if P j then poly_var k (v j) else poly_0 k) IN
            ring_carrier(abc_witt_w p s (poly_ring k (:A#num)))`,
  ASM_SMT_TAC[ABC_WITT_W_CARRIER; ABC_POLAR_POLY_CLOSED; POLY_RING_CLAUSES]);;

let ABC_POLAR_WITT_ACTION_FROB_POINT = prove
 (`!p s (k:K ring).
        prime p /\ ~(p = 2) /\ ring_char k = p
        ==> (\i:A. ring_mul (abc_witt_w p s (poly_ring k (:A#num)))
                     (ring_of_num (abc_witt_w p s (poly_ring k (:A#num))) p)
                     (\j. if j + 1 < s then poly_var k (i,j + 1)
                          else poly_0 k)) =
            (\i. (\q. ring_pow (poly_ring k (:A#num)) q p) o
                 (\j. if 0 < j /\ j < s then poly_var k (i,j)
                      else poly_0 k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_char(poly_ring (k:K ring) (:A#num)) = p` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_CHAR_POLY_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring (k:K ring) (:A#num),poly_ring k (:A#num))
       (\q. ring_pow (poly_ring k (:A#num)) q p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `poly_ring (k:K ring) (:A#num)` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `i:A` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC ABC_WITT_W_EXT THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`; `poly_ring (k:K ring) (:A#num)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_OF_NUM] THEN
    MATCH_MP_TAC ABC_POLAR_WITT_ACTION_VAR_POINT THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    MATCH_MP_TAC ABC_WITT_W_MAP_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (k:K ring) (:A#num)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ABC_POLAR_WITT_ACTION_VAR_POINT THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_WITT_W_SLOT_P_MUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ABC_POLAR_WITT_ACTION_VAR_POINT THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[o_THM; POLY_RING_CLAUSES; PRIME_0; RING_POW_ZERO]);;

let ABC_POLAR_WITT_ACTION_BASE_KILL = prove
 (`!p s (k:K ring) (g:(A#num->num)->K) (L:B ring) h (d:A->num->B).
        integral_domain k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\
        ~(s = 0) /\ g IN ring_carrier(abc_witt_wp k s) /\
        (!m. ~(m = monomial_1) /\ FINITE(monomial_vars m)
             ==> abc_witt_inv_deriv p s k m g = poly_const k (g m)) /\
        ring_homomorphism(k,L) h /\
        (!i. d i IN ring_carrier(abc_witt_w p s L)) /\
        (!i. d i 0 = ring_0 L)
        ==> abc_witt_waeval (k,L) h d g = h (g monomial_1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_char(poly_ring (k:K ring) (:A#num)) = p` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_CHAR_POLY_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring (k:K ring) (:A#num),poly_ring k (:A#num))
       (\q. ring_pow (poly_ring k (:A#num)) q p) /\
    (!a b. a IN ring_carrier(poly_ring k (:A#num)) /\
           b IN ring_carrier(poly_ring k (:A#num)) /\
           ring_pow (poly_ring k (:A#num)) a p =
           ring_pow (poly_ring k (:A#num)) b p ==> a = b)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `poly_ring (k:K ring) (:A#num)` RING_MONOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[INTEGRAL_DOMAIN_POLY_RING; ring_monomorphism] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  POP_ASSUM(fun inj ->
  SUBGOAL_THEN
   `ring_homomorphism(k,poly_ring (k:K ring) (:A#num))
      ((\q. ring_pow (poly_ring k (:A#num)) q p) o poly_const k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. (g:(A#num->num)->K) m IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER; abc_witt_wp]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial k (g:(A#num->num)->K)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_WP_RING_POLYNOMIAL]; ALL_TAC] THEN
  (* Additivity gives G(p x) = c. *)
  MP_TAC(ISPECL
   [`abc_witt_w p s (poly_ring (k:K ring) (:A#num))`;
    `poly_ring (k:K ring) (:A#num)`;
    `\z. abc_witt_waeval (k,poly_ring k (:A#num))
           ((\q. ring_pow (poly_ring k (:A#num)) q p) o poly_const k) z
           (g:(A#num->num)->K)`;
    `((\q. ring_pow (poly_ring k (:A#num)) q p) o poly_const k)
       ((g:(A#num->num)->K) monomial_1)`;
    `\i:A j. if j + 1 < s then poly_var (k:K ring) (i,j + 1) else poly_0 k`]
   ABC_POLAR_WITT_ACTION_NSMUL) THEN
  REWRITE_TAC[ABC_WITT_WAEVAL_IN_CARRIER] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_POLAR_WITT_ACTION_TAYLOR_CONST THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC ABC_WITT_WAEVAL_ZERO THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN MATCH_MP_TAC ABC_POLAR_WITT_ACTION_VAR_POINT THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `p:num`)] THEN
  ASM_SIMP_TAC[ABC_POLAR_WITT_ACTION_FROB_POINT] THEN
  SUBGOAL_THEN `ring_of_num (poly_ring (k:K ring) (:A#num)) p =
                ring_0 (poly_ring k (:A#num))` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\q. ring_pow (poly_ring k (:A#num)) q p) o poly_const k)
       ((g:(A#num->num)->K) monomial_1) IN ring_carrier(poly_ring k (:A#num))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB; ABC_WITT_WAEVAL_IN_CARRIER;
               RING_ADD_LZERO] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:K ring`; `poly_ring (k:K ring) (:A#num)`; `poly_ring (k:K ring) (:A#num)`;
    `poly_const (k:K ring):K->(A#num->num)->K`;
    `\q. ring_pow (poly_ring (k:K ring) (:A#num)) q p`;
    `\i:A j. if 0 < j /\ j < s then poly_var (k:K ring) (i,j) else poly_0 k`;
    `g:(A#num->num)->K`] ABC_WITT_ALG_HOM_WAEVAL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN REPEAT GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[POLY_VAR; IN_UNIV; ABC_POLAR_POLY_CLOSED];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[o_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `abc_witt_waeval (k,poly_ring k (:A#num)) (poly_const k)
      (\i:A j. if 0 < j /\ j < s then poly_var (k:K ring) (i,j) else poly_0 k)
      (g:(A#num->num)->K) = poly_const k (g monomial_1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC inj THEN
    ASM_SIMP_TAC[ABC_WITT_WAEVAL_IN_CARRIER; POLY_CONST];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:K ring`; `poly_ring (k:K ring) (:A#num)`; `L:B ring`;
    `poly_const (k:K ring):K->(A#num->num)->K`;
    `abc_witt_waeval (k,L) (h:K->B) (d:A->num->B)`;
    `\i:A j. if 0 < j /\ j < s then poly_var (k:K ring) (i,j) else poly_0 k`;
    `g:(A#num->num)->K`] ABC_WITT_ALG_HOM_WAEVAL)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_CONST; ABC_WITT_RING_HOMOMORPHISM_WAEVAL;
     ABC_POLAR_POLY_CLOSED; ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `(\i:A. abc_witt_waeval (k,L) (h:K->B) (d:A->num->B) o
          (\j. if 0 < j /\ j < s then poly_var (k:K ring) (i,j)
               else poly_0 k)) = d`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    ASM_SMT_TAC[ABC_WITT_WAEVAL_X; poly_0; ABC_WITT_WAEVAL_C; RING_0;
      RING_HOMOMORPHISM_0; ABC_WITT_W_SLOT_GE; ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_witt_waeval (k,L)
      (abc_witt_waeval (k,L) (h:K->B) (d:A->num->B) o poly_const k) d
      (g:(A#num->num)->K) = abc_witt_waeval (k,L) h d g`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[abc_witt_waeval; POLY_EXTEND_EQ; abc_witt_wp; o_THM;
      ABC_WITT_WAEVAL_C; ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[ABC_WITT_WAEVAL_C]));;

let ABC_POLAR_WITT_ACTION_W_SLOT0 = prove
 (`!p s (r:A ring) a b.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\
        a IN ring_carrier(abc_witt_w p s r) /\
        b IN ring_carrier(abc_witt_w p s r)
        ==> ring_add (abc_witt_w p s r) a b 0 = ring_add r (a 0) (b 0) /\
            ring_sub (abc_witt_w p s r) a b 0 = ring_sub r (a 0) (b 0)`,
  ASM_SMT_TAC[ABC_WITT_W_BASE; RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB]);;

let ABC_POLAR_WITT_ACTION_ADD_SUB = prove
 (`!(r:A ring) a b.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_add r a (ring_sub r b a) = b`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let ABC_POLAR_WITT_ACTION_BASE_ADD = prove
 (`!p s (k:K ring) (g:(A#num->num)->K) (L:B ring) h (x:A->num->B) y z.
        integral_domain k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\
        ~(s = 0) /\ g IN ring_carrier(abc_witt_wp k s) /\
        (!m. ~(m = monomial_1) /\ FINITE(monomial_vars m)
             ==> abc_witt_inv_deriv p s k m g = poly_const k (g m)) /\
        ring_homomorphism(k,L) h /\
        (!i. x i IN ring_carrier(abc_witt_w p s L)) /\
        (!i. y i IN ring_carrier(abc_witt_w p s L)) /\
        (!i. z i IN ring_carrier(abc_witt_w p s L)) /\
        (!i. z i 0 = ring_add L (x i 0) (y i 0))
        ==> ring_add L (abc_witt_waeval (k,L) h z g) (h (g monomial_1)) =
            ring_add L (abc_witt_waeval (k,L) h x g)
                       (abc_witt_waeval (k,L) h y g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`; `g:(A#num->num)->K`;
                 `L:B ring`; `h:K->B`;
                 `\i. ring_sub (abc_witt_w p s L) ((z:A->num->B) i)
                        (ring_add (abc_witt_w p s L) (x i) (y i))`]
         ABC_POLAR_WITT_ACTION_BASE_KILL) THEN
  ASM_SIMP_TAC[RING_SUB; RING_ADD] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_WITT_ACTION_W_SLOT0; RING_SUB_REFL; RING_ADD;
      ABC_WITT_W_SLOT_IN_CARRIER];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`; `L:B ring`; `h:K->B`;
                 `\i. ring_add (abc_witt_w p s L) ((x:A->num->B) i) (y i)`;
                 `\i. ring_sub (abc_witt_w p s L) ((z:A->num->B) i)
                        (ring_add (abc_witt_w p s L) (x i) (y i))`;
                 `g:(A#num->num)->K`] ABC_POLAR_WITT_ACTION_TAYLOR_CONST) THEN
  ASM_SIMP_TAC[RING_SUB; RING_ADD] THEN
  SUBGOAL_THEN
   `(\i. ring_add (abc_witt_w p s L)
           (ring_add (abc_witt_w p s L) ((x:A->num->B) i) (y i))
           (ring_sub (abc_witt_w p s L) (z i)
              (ring_add (abc_witt_w p s L) (x i) (y i)))) = z`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_WITT_ACTION_ADD_SUB; RING_ADD];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_POLAR_WITT_ACTION_TAYLOR_CONST) THEN
  ASM_SMT_TAC[]);;

let ABC_POLAR_WITT_ACTION_INFINITE_POLY1 = prove
 (`!(k:K ring). field k ==> INFINITE(ring_carrier(poly_ring k (:1)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INFINITE_SUPERSET THEN
  EXISTS_TAC
   `IMAGE (\n. tr_mv_polynomial_monomial (k:K ring) (\v:1. n) (ring_1 k))
          (:num)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC
     `\n. tr_mv_polynomial_monomial (k:K ring) (\v:1. n) (ring_1 k)`
     INFINITE_IMAGE_INJ) THEN
    ASM_SMT_TAC[tr_mv_polynomial_monomial; FIELD_NONTRIVIAL; num_INFINITE];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN ASM_SMT_TAC[ABC_POLAR_MONO_IN;
      monomial; FINITE_SUBSET; FINITE_1]]);;

let ABC_POLAR_WITT_ACTION_EVALUATE_CONST = prove
 (`!s (k:K ring) (II:A->bool) f (z:A#num->(1->num)->K).
        f IN ring_carrier(poly_ring k (II CROSS {h | h < s})) /\
        (!v. z v IN ring_carrier(poly_ring k (:1)))
        ==> poly_evaluate (poly_ring k (:1)) (\n. poly_const k (f n)) z =
            abc_witt_waeval (k,poly_ring k (:1)) (poly_const k)
              (\i j. if j < s then z (i,j) else ring_0(poly_ring k (:1))) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_evaluate; abc_witt_waeval] THEN
  TRANS_TAC EQ_TRANS
   `poly_extend (k,poly_ring k (:1)) (poly_const k)
       (z:A#num->(1->num)->K) f` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[poly_extend; I_THM; POLY_RING_CLAUSES; POLY_CONST_EQ_0];
    ASM_SMT_TAC[POLY_EXTEND_EQ; IN_CROSS]]);;

let ABC_POLAR_WITT_ACTION_TRUNC_POINT = prove
 (`!p s (L:B ring) (z:A#num->B) i.
        prime p /\ ~(p = 2) /\ (!v. z v IN ring_carrier L)
        ==> (\j. if j < s then z (i,j) else ring_0 L) IN
            ring_carrier(abc_witt_w p s L)`,
  ASM_SMT_TAC[ABC_WITT_W_CARRIER; RING_0]);;

let ABC_POLAR_WITT_ACTION_WAEVAL_SUB_CONST = prove
 (`!(k:K ring) (L:B ring) h (x:A->num->B) g c.
        ring_homomorphism(k,L) h /\ (!i j. x i j IN ring_carrier L) /\
        g IN ring_carrier(poly_ring k (:A#num)) /\ c IN ring_carrier k
        ==> abc_witt_waeval (k,L) h x (poly_sub k g (poly_const k c)) =
            ring_sub L (abc_witt_waeval (k,L) h x g) (h c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `L:B ring`; `h:K->B`; `x:A->num->B`]
         ABC_WITT_RING_HOMOMORPHISM_WAEVAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`g:(A#num->num)->K`; `poly_const k c:(A#num->num)->K`] o
             MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  ASM_SMT_TAC[POLY_CONST; POLY_RING_CLAUSES; ABC_WITT_WAEVAL_C]);;

let ABC_POLAR_WITT_ACTION_INV_DERIV_0 = prove
 (`!p s (k:K ring) (m:V#num->num).
        prime p /\ ~(p = 2)
        ==> abc_witt_inv_deriv p s k m (poly_0 k) = poly_0 k`,
  ASM_SIMP_TAC[poly_0; ABC_WITT_INV_DERIV_C; RING_0; COND_ID]);;

let ABC_POLAR_WITT_ACTION_CONST_MAP_IN = prove
 (`!(k:K ring) (vs:V->bool) f.
        f IN ring_carrier(poly_ring k vs)
        ==> (\n. poly_const k (f n):(1->num)->K) IN
            ring_carrier(poly_ring (poly_ring k (:1)) vs)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [ABC_POLAR_POLY_CARRIER] THEN
  REWRITE_TAC[POLY_CONST; CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES);
              POLY_CONST_EQ_0] THEN
  ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER; ABC_POLAR_POLY_SUPPORT]);;

let ABC_POLAR_WITT_ACTION_RING_ADDSUB = prove
 (`!(L:B ring) a b c d.
        a IN ring_carrier L /\ b IN ring_carrier L /\
        c IN ring_carrier L /\ d IN ring_carrier L /\
        ring_add L a c = ring_add L b d
        ==> ring_sub L a c = ring_add L (ring_sub L b c) (ring_sub L d c)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let ABC_POLAR_WITT_ACTION_ADDITIVE_MONOMIALS = prove
 (`!(k:K ring) p s (II:A->bool) g m.
        field k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        FINITE II /\
        g IN ring_carrier(poly_ring k (II CROSS {h | h < s})) /\
        (!m. ~(m = monomial_1) /\ FINITE(monomial_vars m)
             ==> abc_witt_inv_deriv p s k m g = poly_const k (g m)) /\
        ~(m = monomial_1) /\ ~(g m = ring_0 k)
        ==> ?i e. i IN II /\ m = (\y. if y = (i,0) then p EXP e else 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n. (g:(A#num->num)->K) n IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:(A#num->num)->K) IN ring_carrier(abc_witt_wp k s)`
  ASSUME_TAC THENL [ASM_MESON_TAC[ABC_POLAR_WITT_ACTION_VS_WP]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:(A#num->num)->K) IN ring_carrier(poly_ring k (:A#num))`
  ASSUME_TAC THENL [ASM_MESON_TAC[ABC_POLAR_WITT_ACTION_VS_FULL]; ALL_TAC] THEN
  SUBGOAL_THEN `monomial ((II:A->bool) CROSS {h:num | h < s}) (m:A#num->num)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_POLY_SUPPORT_MONOMIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_sub k (g:(A#num->num)->K) (poly_const k (g monomial_1)) IN
    ring_carrier(poly_ring k (II CROSS {h | h < s}))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_sub k (g:(A#num->num)->K) (poly_const k (g monomial_1)) m = g m`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[poly_sub; poly_const; RING_SUB_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (k:K ring) (:1)`;
                 `(II:A->bool) CROSS {h:num | h < s}`; `p:num`;
                 `{v:A#num | SND v = 0}`;
                 `\n. (poly_const (k:K ring)
                        (poly_sub k (g:(A#num->num)->K)
                           (poly_const k (g monomial_1)) n):(1->num)->K)`;
                 `m:A#num->num`] ABC_POLAR_SINGLE_OF_EVAL_ADD_DOMAIN) THEN
  MP_TAC(ISPECL [`k:K ring`; `(II:A->bool) CROSS {h:num | h < s}`;
                 `poly_sub k (g:(A#num->num)->K) (poly_const k (g monomial_1))`]
         ABC_POLAR_WITT_ACTION_CONST_MAP_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN;
      ABC_POLAR_WITT_ACTION_INFINITE_POLY1; RING_CHAR_POLY_RING; FINITE_CROSS;
      FINITE_NUMSEG_LT; CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES); POLY_CONST_EQ_0] THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i:A j. (if j < s then (x:A#num->(1->num)->K) (i,j)
               else ring_0(poly_ring k (:1))) IN ring_carrier(poly_ring k (:1)) /\
              (if j < s then (y:A#num->(1->num)->K) (i,j)
               else ring_0(poly_ring k (:1))) IN ring_carrier(poly_ring k (:1)) /\
              (if j < s then (z:A#num->(1->num)->K) (i,j)
               else ring_0(poly_ring k (:1))) IN ring_carrier(poly_ring k (:1))`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:num`; `k:K ring`; `II:A->bool`;
                   `poly_sub k (g:(A#num->num)->K) (poly_const k (g monomial_1))`]
           ABC_POLAR_WITT_ACTION_EVALUATE_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[ABC_POLAR_WITT_ACTION_WAEVAL_SUB_CONST;
                 RING_HOMOMORPHISM_POLY_CONST] THEN
    SUBGOAL_THEN `0 < s` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`p:num`; `s:num`; `k:K ring`; `g:(A#num->num)->K`;
      `poly_ring (k:K ring) (:1)`; `poly_const (k:K ring):K->(1->num)->K`;
      `\i:A j. if j < s then (x:A#num->(1->num)->K) (i,j)
               else ring_0(poly_ring k (:1))`;
      `\i:A j. if j < s then (y:A#num->(1->num)->K) (i,j)
               else ring_0(poly_ring k (:1))`;
      `\i:A j. if j < s then (z:A#num->(1->num)->K) (i,j)
               else ring_0(poly_ring k (:1))`]
     ABC_POLAR_WITT_ACTION_BASE_ADD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ABC_POLAR_WITT_ACTION_TRUNC_POINT;
                   RING_HOMOMORPHISM_POLY_CONST];
      ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC ABC_POLAR_WITT_ACTION_RING_ADDSUB THEN
    ASM_SIMP_TAC[ABC_WITT_WAEVAL_IN_CARRIER; POLY_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_PAIR_THM; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:num`
    (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `e:num`] THEN REWRITE_TAC[] THEN
  UNDISCH_TAC
   `monomial ((II:A->bool) CROSS {h:num | h < s})
             (\j. if j = (a:A,0) then p EXP e else 0)` THEN
  REWRITE_TAC[monomial; SUBSET; monomial_vars; IN_ELIM_THM] THEN
  ASM_SMT_TAC[IN_CROSS; EXP_EQ_0; PRIME_0]);;

let ABC_POLAR_WLOWER_KERNEL = prove
 (`!(k:K ring) p s (II:A->bool) d g.
        field k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        FINITE II /\ d < &p pow s /\
        g IN ring_carrier(poly_ring k (II CROSS {h | h < s})) /\
        abc_witt_deg k (abc_witt_wt p) d g /\
        (!x. x IN II CROSS {h | h < s}
             ==> abc_polar_wlower k p s II (poly_var k x) g = poly_0 k)
        ==> g = poly_const k (g monomial_1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `abc_witt_deg k (abc_witt_wt p) d (g:(A#num->num)->K)` THEN
  UNDISCH_TAC
   `(g:(A#num->num)->K) IN ring_carrier(poly_ring k (II CROSS {h | h < s}))` THEN
  UNDISCH_TAC `d < &p pow s` THEN
  UNDISCH_TAC
   `!x. x IN II CROSS {h | h < s}
        ==> abc_polar_wlower k p s II (poly_var k x) (g:(A#num->num)->K) =
            poly_0 k` THEN
  SPEC_TAC(`g:(A#num->num)->K`,`g:(A#num->num)->K`) THEN
  SPEC_TAC(`d:real`,`d:real`) THEN
  MATCH_MP_TAC ABC_POLAR_WEIGHT_INDUCTION_ALL THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_DEG_COEFF_EQ_ZERO; ABC_WITT_WEIGHT_NONNEG;
      ABC_WITT_WT_NONNEG; FUN_EQ_THM; poly_const];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN STRIP_TAC THEN X_GEN_TAC `g:(A#num->num)->K` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(g:(A#num->num)->K) IN ring_carrier(abc_witt_wp k s)`
  ASSUME_TAC THENL [ASM_SMT_TAC[ABC_POLAR_WITT_ACTION_VS_WP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ~(m = monomial_1) /\ FINITE(monomial_vars m)
        ==> abc_witt_inv_deriv p s k m g =
            poly_const k ((g:(A#num->num)->K) m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:A#num->num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= abc_witt_weight (abc_witt_wt p) (m:A#num->num)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ABC_POLAR_SLOT_WEIGHT_GE_ONE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `e - abc_witt_weight (abc_witt_wt p) (m:A#num->num)`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `&1 <= abc_witt_weight (abc_witt_wt p) (m:A#num->num)` THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `abc_witt_inv_deriv p s k m (g:(A#num->num)->K)`) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[ABC_POLAR_INV_DERIV_WLOWER; POLY_VAR;
       ABC_POLAR_WITT_ACTION_INV_DERIV_0];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC ABC_POLAR_WITT_ACTION_INV_DERIV_IN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[ABC_WITT_DEG_INV_DERIV; ABC_WITT_CONSTANT_COEFF_INV_DERIV];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:A#num->num` THEN
  REWRITE_TAC[poly_const] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(g:(A#num->num)->K) m = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL ABC_POLAR_WITT_ACTION_ADDITIVE_MONOMIALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:A` (X_CHOOSE_THEN `n:num`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  SUBGOAL_THEN `(n:num) < s` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
    UNDISCH_TAC `abc_witt_deg k (abc_witt_wt p) e (g:(A#num->num)->K)` THEN
    REWRITE_TAC[abc_witt_deg; abc_witt_on_supp] THEN
    DISCH_THEN(MP_TAC o SPEC `\y. if y = (i:A,0) then p EXP n else 0`) THEN
    ASM_REWRITE_TAC[ABC_POLAR_WITT_ACTION_WEIGHT_SINGLE; abc_witt_wt; real_pow;
      REAL_MUL_RID; REAL_NOT_LE; GSYM REAL_OF_NUM_POW] THEN
    ASM_SMT_TAC[REAL_LTE_TRANS; REAL_POW_MONO; PRIME_GE_2];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~((g:(A#num->num)->K) (\y. if y = (i:A,0) then p EXP n else 0) =
      ring_0 k)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\y. if y = (i:A,0) then p EXP n else 0) = abc_polar_tests p (i,n:num)`
  SUBST1_TAC THENL [REWRITE_TAC[abc_polar_tests]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`; `abc_polar_tests p (i:A,n)`;
                 `g:(A#num->num)->K`] ABC_WITT_CONSTANT_COEFF_INV_DERIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM ABC_POLAR_WLOWER_X; IN_CROSS; IN_ELIM_THM; poly_0; poly_const]);;

let ABC_POLAR_WLOWER_PERFECT = prove
 (`!(k:K ring) p s (II:A->bool) d.
        field k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        FINITE II /\ d < &p pow s
        ==> abc_polar_perfect_on k (II CROSS {h | h < s})
              (abc_polar_action_pair (abc_polar_wlower k p s II))
              (abc_polar_through k (II CROSS {h | h < s}) (abc_witt_wt p) d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_POLAR_ACTION_LOWERS_PERFECT THEN
  ASM_SIMP_TAC[ABC_POLAR_WLOWER_ACTION; ABC_POLAR_WLOWER_LOWERS;
               ABC_WITT_ONE_LE_WT; FINITE_CROSS; FINITE_NUMSEG_LT] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_WLOWER_KERNEL) THEN
  ASM_SIMP_TAC[poly_0]);;
