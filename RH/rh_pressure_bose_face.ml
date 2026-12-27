(* ========================================================================= *)
(* The face principle on taps. Row variables have real weights and taps      *)
(* signed charges. A series lies above a plane if the weight of each degree  *)
(* of its support is at least the charge; its face series keeps only the     *)
(* coefficients exactly at the charge. If every tap series lies above its    *)
(* plane, replacing the taps by their face series (and the weight series by  *)
(* a face of weight zero) does not increase the pressure                     *)
(* (RH_BOSE_PRESS_FACE).                                                     *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_bridge.ml, Library/ringtheory.ml).          *)
(*  - The coefficients of the series part are in a ring k:A ring (in the     *)
(*    Bose part k is the pricing field). Power series in variables of type   *)
(*    V are functions (V->num)->A; the coefficient of F at d is F d; the     *)
(*    constants, 1, the variables, sum, product and power are                *)
(*    poly_const k x, poly_1 k, poly_var k i, poly_add k, poly_mul k,        *)
(*    poly_pow k; the renaming of the variables is rh_mv_rename k. Finitely  *)
(*    supported degrees are functions d:V->num with                          *)
(*    FINITE (monomial_vars d), and the weight of d is                       *)
(*    rh_bose_face_weight w d, the sum of d b times w b over the support.    *)
(*  - rh_bose_on_face k h x y has two conjuncts: &0 <= h unless x is zero;   *)
(*    y is x if h = &0 and zero otherwise. rh_bose_is_face k w c F G asks    *)
(*    it of the coefficients F d and G d at every finitely supported degree  *)
(*    d, with h the weight of d minus c.                                     *)
(*  - The typing of elements and series is explicit where the algebra needs  *)
(*    it (values in the carrier, ring_powerseries);                          *)
(*    RH_BOSE_IS_FACE_HOMOGENEOUS, _ZERO_LOWER, _CONST and _ONE need         *)
(*    none.                                                                  *)
(*  - Bose part: the series of a signal at a label, the entries and the      *)
(*    degree set are rh_bose_series pr l, rh_bose_entry r k TT pr u l d and  *)
(*    rh_bose_degrees TT (FINITE rows); the system TT with the taps z is     *)
(*    the explicit system RhBose (rh_bose_label TT) (rh_bose_x TT)           *)
(*    (rh_bose_row TT) (rh_bose_i TT) (rh_bose_loc TT)                       *)
(*    (RESTRICTION (rh_bose_i TT) z) (the EXTENSIONAL normal form). The      *)
(*    charges are c:idx->real; the hypotheses for all l and i range over     *)
(*    the labels and taps of TT. The graded law is not a hypothesis: the     *)
(*    proof of RH_BOSE_PRESS_FACE cites the theorem RH_GRADED_LAW            *)
(*    (RH/rh_pressure_sector_proof.ml) at the field type B.                  *)
(*  - The typing in the Bose part: valid system, valid pricing, FINITE       *)
(*    rows, new taps z i in the signal ring, weights u, v in the weight      *)
(*    ring.                                                                  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 31 of the 33 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_bridge.ml";;
needs "RH/rh_pressure_sector_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Coefficients on a face.                                                   *)
(* ------------------------------------------------------------------------- *)

let rh_bose_on_face = new_definition
 `rh_bose_on_face (k:A ring) (h:real) (x:A) (y:A) <=>
    (~(x = ring_0 k) ==> &0 <= h) /\
    y = (if h = &0 then x else ring_0 k)`;;

let RH_BOSE_ON_FACE_ADD = prove
 (`!(k:A ring) h x y u v.
        x IN ring_carrier k /\ u IN ring_carrier k /\
        rh_bose_on_face k h x y /\ rh_bose_on_face k h u v
        ==> rh_bose_on_face k h (ring_add k x u) (ring_add k y v)`,
  ASM_SMT_TAC[rh_bose_on_face; RING_ADD_LZERO; RING_0]);;

let RH_BOSE_ON_FACE_SUM = prove
 (`!(k:A ring) h (s:I->bool) x y.
        FINITE s /\
        (!i. i IN s ==> x i IN ring_carrier k /\ rh_bose_on_face k h (x i) (y i))
        ==> rh_bose_on_face k h (ring_sum k s x) (ring_sum k s y)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_SUM_CLAUSES; NOT_IN_EMPTY] THEN ASM_SMT_TAC[rh_bose_on_face; RING_SUM_CLAUSES;
    RH_BOSE_ON_FACE_ADD]);;

let RH_BOSE_ON_FACE_MUL = prove
 (`!(k:A ring) h h' x y u v.
        x IN ring_carrier k /\ u IN ring_carrier k /\
        rh_bose_on_face k h x y /\ rh_bose_on_face k h' u v
        ==> rh_bose_on_face k (h + h') (ring_mul k x u) (ring_mul k y v)`,
  ASM_SMT_TAC[rh_bose_on_face; RING_MUL_LZERO; RING_0; RING_MUL_RZERO]);;

let RH_BOSE_ON_FACE_WEIGHT_ZERO = prove
 (`!(k:A ring) h x y.
        rh_bose_on_face k h x y /\ ~(y = ring_0 k) ==> h = &0`,
  ASM_SMT_TAC[rh_bose_on_face]);;

(* ------------------------------------------------------------------------- *)
(* Series on or above a plane.                                               *)
(* ------------------------------------------------------------------------- *)

let rh_bose_face_weight = new_definition
 `rh_bose_face_weight (w:V->real) (d:V->num) =
    sum (monomial_vars d) (\b. &(d b) * w b)`;;

let rh_bose_is_face = new_definition
 `rh_bose_is_face (k:A ring) (w:V->real) (c:real) (FF:(V->num)->A)
                  (GG:(V->num)->A) <=>
    !d. FINITE (monomial_vars d)
        ==> rh_bose_on_face k (rh_bose_face_weight w d - c) (FF d) (GG d)`;;

let RH_BOSE_FACE_WEIGHT_SUPERSET = prove
 (`!(w:V->real) (m:V->num) s.
        FINITE s /\ monomial_vars m SUBSET s
        ==> rh_bose_face_weight w m = sum s (\b. &(m b) * w b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_face_weight] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN ASM_SIMP_TAC[monomial_vars; IN_ELIM_THM;
    REAL_MUL_LZERO]);;

let RH_BOSE_FACE_WEIGHT_ADD = prove
 (`!(w:V->real) m1 m2.
        FINITE (monomial_vars m1) /\ FINITE (monomial_vars m2)
        ==> rh_bose_face_weight w (monomial_mul m1 m2) =
            rh_bose_face_weight w m1 + rh_bose_face_weight w m2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:V->real`; `monomial_mul m1 m2:V->num`;
                 `monomial_vars (m1:V->num) UNION monomial_vars m2`]
    RH_BOSE_FACE_WEIGHT_SUPERSET) THEN
  MP_TAC(ISPECL [`w:V->real`; `m1:V->num`;
                 `monomial_vars (m1:V->num) UNION monomial_vars m2`]
    RH_BOSE_FACE_WEIGHT_SUPERSET) THEN
  MP_TAC(ISPECL [`w:V->real`; `m2:V->num`;
                 `monomial_vars (m1:V->num) UNION monomial_vars m2`]
    RH_BOSE_FACE_WEIGHT_SUPERSET) THEN
  ASM_SMT_TAC[FINITE_UNION; MONOMIAL_VARS_MUL; SUM_ADD; SUM_EQ;
    monomial_mul]);;

let RH_BOSE_IS_FACE_HOMOGENEOUS = prove
 (`!(k:A ring) (w:V->real) c FF.
        (!d. FINITE (monomial_vars d) /\ ~(FF d = ring_0 k)
             ==> rh_bose_face_weight w d = c)
        ==> rh_bose_is_face k w c FF FF`,
  ASM_SMT_TAC[rh_bose_is_face; rh_bose_on_face]);;

let RH_BOSE_IS_FACE_ZERO_LOWER = prove
 (`!(k:A ring) (w:V->real) c r FF GG.
        rh_bose_is_face k w c FF GG /\ r < c
        ==> rh_bose_is_face k w r FF (poly_0 k)`,
  ASM_SMT_TAC[rh_bose_is_face; rh_bose_on_face; poly_0; poly_const]);;

let RH_BOSE_IS_FACE_CONST = prove
 (`!(k:A ring) (w:V->real) x.
        rh_bose_is_face k w (&0) (poly_const k x) (poly_const k x)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RH_BOSE_IS_FACE_HOMOGENEOUS THEN
  X_GEN_TAC `d:V->num` THEN REWRITE_TAC[poly_const] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[rh_bose_face_weight; monomial_1; monomial_vars; EMPTY_GSPEC; SUM_CLAUSES]);;

let RH_BOSE_IS_FACE_ONE = prove
 (`!(k:A ring) (w:V->real). rh_bose_is_face k w (&0) (poly_1 k) (poly_1 k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[poly_1; RH_BOSE_IS_FACE_CONST]);;

let RH_BOSE_IS_FACE_ADD = prove
 (`!(k:A ring) (w:V->real) c FF GG HH UU.
        ring_powerseries k FF /\ ring_powerseries k HH /\
        rh_bose_is_face k w c FF GG /\ rh_bose_is_face k w c HH UU
        ==> rh_bose_is_face k w c (poly_add k FF HH) (poly_add k GG UU)`,
  ASM_SMT_TAC[rh_bose_is_face; poly_add; RH_BOSE_ON_FACE_ADD; ring_powerseries]);;

let RH_BOSE_IS_FACE_MUL = prove
 (`!(k:A ring) (w:V->real) c r FF GG HH UU.
        ring_powerseries k FF /\ ring_powerseries k HH /\
        ring_powerseries k GG /\ ring_powerseries k UU /\
        rh_bose_is_face k w c FF GG /\ rh_bose_is_face k w r HH UU
        ==> rh_bose_is_face k w (c + r) (poly_mul k FF HH) (poly_mul k GG UU)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose_is_face] THEN STRIP_TAC THEN
  X_GEN_TAC `d:V->num` THEN DISCH_TAC THEN REWRITE_TAC[poly_mul] THEN
  MATCH_MP_TAC RH_BOSE_ON_FACE_SUM THEN
  ASM_REWRITE_TAC[MONOMIAL_FINITE_DIVISORPAIRS; FORALL_IN_GSPEC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (monomial_vars (m1:V->num)) /\ FINITE (monomial_vars (m2:V->num))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MONOMIAL_VARS_MUL; FINITE_UNION];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[ring_powerseries; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_bose_face_weight (w:V->real) d - (c + r) =
                (rh_bose_face_weight w m1 - c) + (rh_bose_face_weight w m2 - r)` SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RH_BOSE_FACE_WEIGHT_ADD] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_BOSE_ON_FACE_MUL; ring_powerseries]);;

let RH_BOSE_IS_FACE_POW = prove
 (`!(k:A ring) (w:V->real) c FF GG n.
        ring_powerseries k FF /\ ring_powerseries k GG /\
        rh_bose_is_face k w c FF GG
        ==> rh_bose_is_face k w (&n * c) (poly_pow k FF n) (poly_pow k GG n)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THEN ASM_SMT_TAC[POLY_POW; REAL_MUL_LZERO; RH_BOSE_IS_FACE_ONE; REAL_OF_NUM_SUC;
    REAL_ADD_RDISTRIB; RH_BOSE_IS_FACE_MUL; RING_POWERSERIES_POW]);;

let RH_BOSE_IS_FACE_RENAME_ZERO = prove
 (`!(k:A ring) (w:V->real) (f:U->V) (Us:U->bool) FF.
        FINITE Us /\ FF IN ring_carrier (powser_ring k Us) /\
        (!x. x IN Us ==> w (f x) = &0)
        ==> rh_bose_is_face k w (&0) (rh_mv_rename k f FF) (rh_mv_rename k f FF)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_IS_FACE_HOMOGENEOUS THEN
  X_GEN_TAC `d:V->num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?m:U->num. FINITE (monomial_vars m) /\ rh_mv_push (f:U->V) m = d /\
                           ~((FF:(U->num)->A) m = ring_0 k)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(rh_mv_rename k (f:U->V) (FF:(U->num)->A) d = ring_0 k)` THEN
    REWRITE_TAC[rh_mv_rename] THEN ASM_SMT_TAC[RING_SUM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `monomial_vars (m:U->num) SUBSET Us` ASSUME_TAC THENL
   [UNDISCH_TAC `(FF:(U->num)->A) IN ring_carrier (powser_ring k Us)` THEN
    ASM_SIMP_TAC[POWSER_RING; IN_ELIM_THM; poly_vars; UNIONS_SUBSET; FORALL_IN_GSPEC];
    ALL_TAC] THEN
  REWRITE_TAC[rh_bose_face_weight] THEN MATCH_MP_TAC SUM_EQ_0 THEN
  X_GEN_TAC `y:V` THEN REWRITE_TAC[monomial_vars; IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?x:U. f x = (y:V) /\ ~((m:U->num) x = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~((d:V->num) y = 0)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[rh_mv_push] THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `{x:U | f x = (y:V) /\ ~((m:U->num) x = 0)} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
      REWRITE_TAC[NSUM_CLAUSES]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:V->real) y = &0` (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `monomial_vars (m:U->num) SUBSET Us` THEN
  REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Application to Bose systems.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_FACE_POLY_SUM_EVAL = prove
 (`!(r:A ring) (Xs:X->bool) (s:I->bool) (p:I->(X->num)->A) m.
        FINITE s /\ (!i. i IN s ==> p i IN ring_carrier (poly_ring r Xs))
        ==> ring_sum (poly_ring r Xs) s p m = ring_sum r s (\i. p i m)`,
  SIMP_TAC[POLY_SUM]);;
let RH_BOSE_FACE_SERIES_IN = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (Ls:L->bool) (Xs:X->bool) l z.
        rh_pricing r k pr /\ l IN Ls /\ z IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> rh_bose_series pr l z IN ring_carrier (poly_ring k Xs) /\
            rh_bose_series pr l z IN ring_carrier (powser_ring k Xs) /\
            ring_powerseries k (rh_bose_series pr l z)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RH_BOSE_GATES_SERIES_IN) THEN
  SIMP_TAC[POLY_RING; POWSER_RING; IN_ELIM_THM]);;

let RH_BOSE_FACE_LIN = prove
 (`!(r:A ring) (k:B ring) pr (Ls:L->bool) (Xs:X->bool) (Ys:Y->bool) l a
    (w:X->real) f c.
        rh_pricing r k pr /\ FINITE Ys /\ l IN Ls /\
        (!y. y IN Ys ==> a y IN ring_carrier r /\ f y IN Xs) /\
        (!y. y IN Ys ==> w (f y) = c)
        ==> rh_bose_is_face k w c
              (rh_bose_series pr l
                 (rh_signal_lin r Ls Xs Ys a (\y. rh_signal_var r Ls (f y))))
              (rh_bose_series pr l
                 (rh_signal_lin r Ls Xs Ys a (\y. rh_signal_var r Ls (f y))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_IS_FACE_HOMOGENEOUS THEN
  X_GEN_TAC `d:X->num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?y:Y. y IN Ys /\ d = monomial_var ((f:Y->X) y)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`]) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[rh_bose_series; rh_signal_lin; RESTRICTION; o_THM; rh_signal_var] THEN
    SUBGOAL_THEN
     `!y:Y. y IN Ys
            ==> poly_mul r (poly_const r ((a:Y->A) y)) (poly_var r ((f:Y->X) y)) IN
                ring_carrier (poly_ring r (Xs:X->bool)) /\
                poly_mul r (poly_const r (a y)) (poly_var r (f y)) (d:X->num) = ring_0 r`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:Y` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:Y->A) y IN ring_carrier r /\ (f:Y->X) y IN Xs` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`poly_ring (r:A ring) (Xs:X->bool)`;
                        `poly_const r ((a:Y->A) y):(X->num)->A`;
                        `poly_var r ((f:Y->X) y):(X->num)->A`] RING_MUL) THEN
        ASM_REWRITE_TAC[POLY_CONST; POLY_VAR; POLY_RING];
        ASM_SIMP_TAC[POLY_MUL_CONST; RING_POLYNOMIAL_VAR; poly_var; RING_MUL_RZERO]];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_BOSE_FACE_POLY_SUM_EVAL; RING_SUM_EQ_0; RING_HOMOMORPHISM_0; rh_pricing];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_bose_face_weight; MONOMIAL_VARS_VAR; SUM_SING; monomial_var]);;

let RH_BOSE_FACE_RENAME = prove
 (`!(r:A ring) (k:B ring) pr (Ls:L->bool) (Ys:Y->bool) l (w:X->real)
    (f:Y->X) z.
        rh_pricing r k pr /\ FINITE Ys /\ l IN Ls /\
        z IN ring_carrier (rh_signal_ring r Ls Ys) /\
        (!y. y IN Ys ==> w (f y) = &0)
        ==> rh_bose_is_face k w (&0)
              (rh_bose_series pr l (rh_signal_rename r Ls f z))
              (rh_bose_series pr l (rh_signal_rename r Ls f z))`,
  ASM_SMT_TAC[RH_BOSE_SERIES_RENAME; RH_BOSE_IS_FACE_RENAME_ZERO; RH_BOSE_FACE_SERIES_IN]);;

let RH_BOSE_FACE_POLY_RING_POW = prove
 (`!(k:A ring) (Xs:V->bool) p n. ring_pow (poly_ring k Xs) p n = poly_pow k p n`,
  MATCH_ACCEPT_TAC RH_BOSE_GATES_POLY_RING_POW);;

let RH_BOSE_FACE_POLY_POWERSERIES = prove
 (`!(k:A ring) (Xs:V->bool) p.
        p IN ring_carrier (poly_ring k Xs) ==> ring_powerseries k p`,
  ASM_SIMP_TAC[POLY_RING; IN_ELIM_THM; RING_POLYNOMIAL_IMP_POWERSERIES]);;

let RH_BOSE_FACE_PRODUCT = prove
 (`!(k:A ring) (w:V->real) (Xs:V->bool) (s:I->bool) FF GG c.
        FINITE s /\
        (!i. i IN s ==> FF i IN ring_carrier (poly_ring k Xs) /\
                        GG i IN ring_carrier (poly_ring k Xs) /\
                        rh_bose_is_face k w (c i) (FF i) (GG i))
        ==> rh_bose_is_face k w (sum s c) (ring_product (poly_ring k Xs) s FF)
                                          (ring_product (poly_ring k Xs) s GG)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SMT_TAC[RING_PRODUCT_CLAUSES; SUM_CLAUSES; POLY_RING;
    RH_BOSE_IS_FACE_ONE; RH_BOSE_IS_FACE_MUL; RH_BOSE_FACE_POLY_POWERSERIES; RING_PRODUCT]);;
let RH_BOSE_FACE_SERIES_HOM = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (Ls:L->bool) (Xs:X->bool) l.
        rh_pricing r k pr /\ l IN Ls
        ==> ring_homomorphism (rh_signal_ring r Ls Xs,poly_ring k Xs)
                              (rh_bose_series pr l)`,
  MATCH_ACCEPT_TAC RH_BOSE_GATES_SERIES_HOM);;
let RH_BOSE_FACE_POWERS = prove
 (`!(r:A ring) (k:B ring) TT
    (pr:pricing)
    (w:idx->real) (c:idx->real) z l e.
        rh_pricing r k pr /\ rh_bose r TT /\ l IN rh_bose_l TT /\
        (!i. i IN rh_bose_i TT ==> z i IN ring_carrier (rh_bose_signals r TT)) /\
        (!i. i IN rh_bose_i TT
             ==> rh_bose_is_face k w (c i)
                   (rh_bose_series pr l (rh_bose_tap TT i))
                   (rh_bose_series pr l (z i)))
        ==> rh_bose_is_face k w (sum (rh_bose_i TT) (\i. &(e i) * c i))
              (rh_bose_series pr l (rh_bose_powers r TT e))
              (rh_bose_series pr l
                 (rh_bose_powers r
                    (RhBose (rh_bose_label TT) (rh_bose_x TT) (rh_bose_row TT)
                            (rh_bose_i TT) (rh_bose_loc TT)
                            (RESTRICTION (rh_bose_i TT) z)) e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`; `l:idx`]
    RH_BOSE_FACE_SERIES_HOM) THEN
  ASM_REWRITE_TAC[GSYM rh_bose_signals] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose)) /\
                (!i. i IN rh_bose_i TT
                     ==> rh_bose_tap TT i IN ring_carrier (rh_bose_signals r TT))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_powers r
      (RhBose (rh_bose_label TT) (rh_bose_x TT) (rh_bose_row TT)
              (rh_bose_i TT) (rh_bose_loc TT)
              (RESTRICTION (rh_bose_i TT) (z:idx->idx->(idx->num)->A))) e =
    ring_product (rh_bose_signals (r:A ring) TT) (rh_bose_i TT)
      (\i. ring_pow (rh_bose_signals r TT) (RESTRICTION (rh_bose_i TT) z i) (e i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_bose_powers; rh_bose_signals; rh_bose_l; rh_bose_label;
                rh_bose_x; rh_bose_i; rh_bose_tap];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_bose_powers; RING_HOMOMORPHISM_PRODUCT_POW; RESTRICTION] THEN
  MATCH_MP_TAC RH_BOSE_FACE_PRODUCT THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`; `l:idx`;
                 `rh_bose_tap (TT:(A)rh_bose) i`] RH_BOSE_FACE_SERIES_IN) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`;
                 `rh_bose_l (TT:(A)rh_bose)`; `rh_bose_x (TT:(A)rh_bose)`; `l:idx`;
                 `(z:idx->idx->(idx->num)->A) i`] RH_BOSE_FACE_SERIES_IN) THEN
  ASM_SMT_TAC[rh_bose_signals; RING_POW; RH_BOSE_FACE_POLY_RING_POW; RH_BOSE_IS_FACE_POW]);;
let RH_BOSE_FACE_UPDATE = prove
 (`!(r:A ring) TT z.
        rh_bose r TT /\
        (!i. i IN rh_bose_i TT ==> z i IN ring_carrier (rh_bose_signals r TT))
        ==> rh_bose r
              (RhBose (rh_bose_label TT) (rh_bose_x TT) (rh_bose_row TT)
                      (rh_bose_i TT) (rh_bose_loc TT)
                      (RESTRICTION (rh_bose_i TT) z)) /\
            rh_bose_signals r
              (RhBose (rh_bose_label TT) (rh_bose_x TT) (rh_bose_row TT)
                      (rh_bose_i TT) (rh_bose_loc TT)
                      (RESTRICTION (rh_bose_i TT) z)) = rh_bose_signals r TT /\
            rh_bose_l
              (RhBose (rh_bose_label TT) (rh_bose_x TT) (rh_bose_row TT)
                      (rh_bose_i TT) (rh_bose_loc TT)
                      (RESTRICTION (rh_bose_i TT) z)) = rh_bose_l TT /\
            rh_bose_degrees
              (RhBose (rh_bose_label TT) (rh_bose_x TT) (rh_bose_row TT)
                      (rh_bose_i TT) (rh_bose_loc TT)
                      (RESTRICTION (rh_bose_i TT) z)) = rh_bose_degrees TT /\
            rh_bose_score
              (RhBose (rh_bose_label TT) (rh_bose_x TT) (rh_bose_row TT)
                      (rh_bose_i TT) (rh_bose_loc TT)
                      (RESTRICTION (rh_bose_i TT) z)) = rh_bose_score TT`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_bose_signals; rh_bose_l; rh_bose_degrees; rh_bose_label; rh_bose_x; rh_bose_i;
    FUN_EQ_THM; rh_bose_score; rh_bose_row; rh_bose_loc] THEN
  UNDISCH_TAC `rh_bose (r:A ring) TT` THEN
  REWRITE_TAC[rh_bose; rh_bose_signals; rh_bose_l; rh_bose_label;
              rh_bose_x; rh_bose_i; rh_bose_row; rh_bose_loc; rh_bose_tap] THEN
  ASM_SMT_TAC[IN; RESTRICTION_IN_EXTENSIONAL; rh_bose_signals; rh_bose_l; RESTRICTION]);;

let RH_BOSE_FACE_H_ADD = prove
 (`!(w:X->real) (c:I->real) (Xs:X->bool) (Is:I->bool) d e.
        FINITE Xs /\ FINITE Is /\
        d IN rh_graded_degs Xs Is /\ e IN rh_graded_degs Xs Is
        ==> rh_bose_face_weight w (FST (rh_graded_deg_add d e)) -
            rh_bose_face_weight c (SND (rh_graded_deg_add d e)) =
            (rh_bose_face_weight w (FST d) - rh_bose_face_weight c (SND d)) +
            (rh_bose_face_weight w (FST e) - rh_bose_face_weight c (SND e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_graded_degs; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FST (rh_graded_deg_add (d:(X->num)#(I->num)) e) = monomial_mul (FST d) (FST e) /\
    SND (rh_graded_deg_add d e) = monomial_mul (SND d) (SND e)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[rh_graded_deg_add; rh_graded_prod_op; rh_graded_fun_op;
                monomial_mul];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (monomial_vars (FST (d:(X->num)#(I->num)))) /\
    FINITE (monomial_vars (FST (e:(X->num)#(I->num)))) /\
    FINITE (monomial_vars (SND d)) /\ FINITE (monomial_vars (SND e))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THENL
     [EXISTS_TAC `Xs:X->bool`; EXISTS_TAC `Xs:X->bool`;
      EXISTS_TAC `Is:I->bool`; EXISTS_TAC `Is:I->bool`] THEN
    ASM_REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_FACE_WEIGHT_ADD] THEN REAL_ARITH_TAC);;

let RH_BOSE_ENTRY_FACE = prove
 (`!(r:A ring) (k:B ring) TT pr w c z u v l d.
        rh_pricing r k pr /\ rh_bose r TT /\ FINITE (rh_bose_x TT) /\
        (!i. i IN rh_bose_i TT ==> z i IN ring_carrier (rh_bose_signals r TT)) /\
        u IN ring_carrier (rh_bose_weights k TT) /\
        v IN ring_carrier (rh_bose_weights k TT) /\
        (!l i. l IN rh_bose_l TT /\ i IN rh_bose_i TT
               ==> rh_bose_is_face k w (c i)
                     (rh_bose_series pr l (rh_bose_tap TT i))
                     (rh_bose_series pr l (z i))) /\
        (!l. l IN rh_bose_l TT ==> rh_bose_is_face k w (&0) (u l) (v l)) /\
        l IN rh_bose_l TT /\ d IN rh_bose_degrees TT
        ==> rh_bose_on_face k
              (rh_bose_face_weight w (FST d) - rh_bose_face_weight c (SND d))
              (rh_bose_entry r k TT pr u l d)
              (rh_bose_entry r k
                 (RhBose (rh_bose_label TT) (rh_bose_x TT) (rh_bose_row TT)
                         (rh_bose_i TT) (rh_bose_loc TT)
                         (RESTRICTION (rh_bose_i TT) z)) pr v l d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  UNDISCH_TAC `(d:(idx->num)#(idx->num)) IN rh_bose_degrees (TT:(A)rh_bose)` THEN
  REWRITE_TAC[rh_bose_degrees; rh_graded_degs; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `monomial_vars (FST (d:(idx->num)#(idx->num))) SUBSET rh_bose_x (TT:(A)rh_bose) /\
    monomial_vars (SND d) SUBSET rh_bose_i TT`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_face_weight (c:idx->real) (SND (d:(idx->num)#(idx->num))) =
    sum (rh_bose_i (TT:(A)rh_bose)) (\i. &(SND d i) * c i)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_BOSE_FACE_WEIGHT_SUPERSET THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[rh_bose_entry] THEN
  MP_TAC(ISPECL [`k:B ring`; `w:idx->real`; `&0`;
                 `sum (rh_bose_i (TT:(A)rh_bose))
                      (\i. &(SND (d:(idx->num)#(idx->num)) i) * (c:idx->real) i)`;
                 `(u:idx->(idx->num)->B) l`; `(v:idx->(idx->num)->B) l`;
                 `rh_bose_series
                    (pr:pricing)
                    (l:idx) (rh_bose_powers (r:A ring) TT (SND (d:(idx->num)#(idx->num))))`;
                 `rh_bose_series
                    (pr:pricing)
                    (l:idx)
                    (rh_bose_powers (r:A ring)
                      (RhBose (rh_bose_label (TT:(A)rh_bose)) (rh_bose_x TT) (rh_bose_row TT)
                              (rh_bose_i TT) (rh_bose_loc TT)
                              (RESTRICTION (rh_bose_i TT) (z:idx->idx->(idx->num)->A)))
                      (SND (d:(idx->num)#(idx->num))))`]
    RH_BOSE_IS_FACE_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_FACE_POWERS] THEN
    ASM_SMT_TAC[RH_BOSE_POWERS_IN; RH_BOSE_GATES_WEIGHT_POWSER;
      RH_BOSE_GATES_SIGNAL_SERIES; RH_BOSE_FACE_UPDATE];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_bose_is_face; FINITE_SUBSET]);;

let RH_BOSE_PRESS_FACE = prove
 (`!(r:A ring) (k:B ring) TT pr t w c z u v.
        rh_pricing r k pr /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        (!i. i IN rh_bose_i TT ==> z i IN ring_carrier (rh_bose_signals r TT)) /\
        u IN ring_carrier (rh_bose_weights k TT) /\
        v IN ring_carrier (rh_bose_weights k TT) /\
        (!l i. l IN rh_bose_l TT /\ i IN rh_bose_i TT
               ==> rh_bose_is_face k w (c i)
                     (rh_bose_series pr l (rh_bose_tap TT i))
                     (rh_bose_series pr l (z i))) /\
        (!l. l IN rh_bose_l TT ==> rh_bose_is_face k w (&0) (u l) (v l))
        ==> lib_ereal_le
              (rh_bose_press k
                 (RhBose (rh_bose_label TT) (rh_bose_x TT) (rh_bose_row TT)
                         (rh_bose_i TT) (rh_bose_loc TT)
                         (RESTRICTION (rh_bose_i TT) z)) pr t v)
              (rh_bose_press k TT pr t u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_FACE_UPDATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RH_BOSE_TABLE_PRESSURE; rh_bose_x] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`rh_bose_table (r:A ring) (k:B ring) TT pr t u`;
    `\d:(idx->num)#(idx->num). rh_bose_face_weight (w:idx->real) (FST d) -
                               rh_bose_face_weight (c:idx->real) (SND d)`] o
   MATCH_MP RH_BOSE_MONO_FACE_FIELD o
   MATCH_MP RH_GRADED_LAW o CONJUNCT1 o GEN_REWRITE_RULE I [rh_pricing]) THEN
  ASM_SIMP_TAC[RH_BOSE_BRIDGE_TABLE_FACTS] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[rh_bose_degrees; RH_BOSE_FACE_H_ADD];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPEC_ALL RH_BOSE_ENTRY_FACE) THEN
      ASM_SMT_TAC[rh_bose_on_face]];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[] `x = y ==> lib_ereal_le y z ==> lib_ereal_le x z`) THEN
  MATCH_MP_TAC RH_BOSE_BRIDGE_PRESSURE_CONGR THEN
  ASM_REWRITE_TAC[rh_bose_table; rh_graded_label; rh_graded_x; rh_graded_row; rh_graded_i;
    rh_graded_tap; rh_graded_score; rh_graded_coeff; rh_bose_label; rh_bose_x; rh_bose_row;
    rh_bose_i; rh_bose_loc; rh_graded_l; rh_graded_degrees; GSYM rh_bose_l;
    GSYM rh_bose_degrees] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_ENTRY_FACE) THEN
  ASM_SIMP_TAC[rh_bose_on_face]);;

let RH_BOSE_INCREMENT_PRESS_FACE = prove
 (`!(r:A ring) (k:B ring) TT UU pr t w c u v.
        rh_pricing r k pr /\ rh_bose r TT /\ rh_bose r UU /\
        FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        rh_bose_label UU = rh_bose_label TT /\ rh_bose_x UU = rh_bose_x TT /\
        rh_bose_row UU = rh_bose_row TT /\ rh_bose_i UU = rh_bose_i TT /\
        rh_bose_loc UU = rh_bose_loc TT /\
        u IN ring_carrier (rh_bose_weights k TT) /\
        v IN ring_carrier (rh_bose_weights k TT) /\
        (!l i. l IN rh_bose_l TT /\ i IN rh_bose_i TT
               ==> rh_bose_is_face k w (c i)
                     (rh_bose_series pr l (rh_bose_tap TT i))
                     (rh_bose_series pr l (rh_bose_tap UU i))) /\
        (!l. l IN rh_bose_l TT ==> rh_bose_is_face k w (&0) (u l) (v l))
        ==> lib_ereal_le (rh_bose_press k UU pr t v) (rh_bose_press k TT pr t u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(GEN_REWRITE_RULE I [rh_bose] (ASSUME `rh_bose (r:A ring) UU`)) THEN
  MP_TAC(ISPEC `UU:(A)rh_bose` RH_BOSE_INCREMENT_ETA) THEN
  ASM_REWRITE_TAC[rh_bose_signals; rh_bose_l] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `TT:(A)rh_bose`; `pr:pricing`; `t:real`;
    `w:idx->real`; `c:idx->real`; `rh_bose_tap (UU:(A)rh_bose)`;
    `u:idx->(idx->num)->B`; `v:idx->(idx->num)->B`] RH_BOSE_PRESS_FACE) THEN
  ASM_SIMP_TAC[rh_bose_signals; rh_bose_l;
    MESON[RESTRICTION_FIXPOINT; IN] `EXTENSIONAL s (f:C->D) ==> RESTRICTION s f = f`]);;
