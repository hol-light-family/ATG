(* ========================================================================= *)
(* Extending a linear map to a larger variable set: for an injection iota    *)
(* of the variables vI into vO and L : K[vI] -> K[vO], the extension         *)
(* abc_polar_op_extension_extend k vI vO iota L applies L to the coefficient *)
(* in the slot variables (the image of iota) and multiplies by the outside   *)
(* monomial; its interaction with products, kernels and gradings (the        *)
(* theorems ABC_POLAR_OP_EXTENSION_EXTEND_...).                              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Polynomials and homogeneity as in ABC/abc_polar_retraction.ml; the      *)
(*   variables are sets vI:A->bool, vO:C->bool and iota is a function        *)
(*   injective on vI with values in vO (explicit hypotheses). Renaming of    *)
(*   variables is tr_mv_polynomial_rename of                                 *)
(*   Tensor/tr_shared_mv_polynomial_sum.ml.                                  *)
(* - abc_polar_op_extension_extend k vI vO iota L f is the ring_sum over     *)
(*   the support of f of f m times L (X^(m o iota)) times                    *)
(*   X^(m off the image of iota); it maps the product of a renamed g and an  *)
(*   outside h to L g times h (ABC_POLAR_OP_EXTENSION_EXTEND_RENAME_MUL).    *)
(* - The polynomials in the outside variables are                            *)
(*   ring_carrier(poly_ring k (vO DIFF IMAGE iota vI)).                      *)
(* - The proofs expand polynomials in the monomial basis. Two linear maps    *)
(*   that agree on the monomials of the support of f agree at f              *)
(*   (ABC_POLAR_EXTEND_LINEAR_EQ); on a monomial X^m, the extension is       *)
(*   L (X^(m o iota)) times X^(m off the image)                              *)
(*   (ABC_POLAR_EXTEND_MONO), and X^m is the product of                      *)
(*   rename iota (X^(m o iota)) and X^(m off the image)                      *)
(*   (ABC_POLAR_EXTEND_MONO_SPLIT).                                          *)
(*   On rename iota x times X^m the extension is L (x X^(m o iota)) times    *)
(*   X^(m off the image) (ABC_POLAR_EXTEND_RENAME_MUL_MONO).                 *)
(* - Auxiliary lemmas, reusable: linear maps on polynomial rings             *)
(*   (ABC_POLAR_EXTEND_LINEAR_EQ; ABC_POLAR_EXTEND_LINEAR_EXPAND and         *)
(*   ABC_POLAR_EXTEND_BASIS_LINEAR stand in ABC/abc_polar_dual_pairing.ml;   *)
(*   _LINEAR_COMPOSE, _LINEAR_LMUL, _LINEAR_RMUL, _LINEAR_PRE_LMUL,          *)
(*   _LINEAR_PRE_RMUL, _LINEAR_POST_LMUL, _LINEAR_POST_RMUL,                 *)
(*   _LINEAR_ZERO, _LINEAR_RENAME),                                          *)
(*   renaming (_RENAME_IN, _RENAME_UNIV, _RENAME_MONO, _PUSH_EXISTS,         *)
(*   _PUSH_VARS), monomials (_MONO_MUL, _MONO_ONE, _MONO_PRODUCT,            *)
(*   _MI_MONOMIAL, _MO_MONOMIAL, _WEIGHT_SPLIT) and _POLY_POW (ring_pow      *)
(*   does not depend on the variable set).                                   *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 43 of the 45 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_homogeneous.ml";;
needs "Tensor/tr_shared_mv_polynomial_sum.ml";;
needs "ABC/abc_polar_dual_pairing.ml";;
needs "ABC/abc_split_factor.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let abc_polar_op_extension_extend = new_definition
 `abc_polar_op_extension_extend (k:K ring) (vI:A->bool) (vO:C->bool)
     (iota:A->C) (L:((A->num)->K)->((C->num)->K)) (f:(C->num)->K) =
        ring_sum (poly_ring k vO) {m | ~(f m = ring_0 k)}
          (\m. poly_mul k (poly_const k (f m))
                 (poly_mul k
                    (L (tr_mv_polynomial_monomial k
                          (\i. if i IN vI then m (iota i) else 0) (ring_1 k)))
                    (tr_mv_polynomial_monomial k
                       (\x. if x IN IMAGE iota vI then 0 else m x)
                       (ring_1 k))))`;;

let ABC_POLAR_EXTEND_MI_MONOMIAL = prove
 (`!(vI:A->bool) (iota:A->C) (m:C->num).
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        FINITE(monomial_vars m)
        ==> monomial vI (\i. if i IN vI then m (iota i) else 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[monomial] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `monomial_vars (\i. if (i:A) IN vI then (m:C->num) (iota i) else 0) =
      {i | i IN vI /\ ~(m (iota i) = 0)}` SUBST1_TAC THENL
     [REWRITE_TAC[monomial_vars; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`iota:A->C`; `{i | (i:A) IN vI /\ ~((m:C->num) (iota i) = 0)}`]
      FINITE_IMAGE_INJ_EQ) THEN
    ANTS_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `monomial_vars (m:C->num)` THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; monomial_vars];
    REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]]);;

let ABC_POLAR_EXTEND_MO_MONOMIAL = prove
 (`!(vO:C->bool) (vI:A->bool) (iota:A->C) (m:C->num).
        monomial vO m
        ==> monomial (vO DIFF IMAGE iota vI)
              (\x. if x IN IMAGE iota vI then 0 else m x) /\
            monomial vO (\x. if x IN IMAGE iota vI then 0 else m x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `monomial vO (\x. if x IN IMAGE (iota:A->C) vI then 0 else (m:C->num) x)`
  MP_TAC THENL
   [ASM_SMT_TAC[MONOMIAL_DIVISOR; monomial_divides];
    SIMP_TAC[monomial; SUBSET; monomial_vars; IN_ELIM_THM; IN_DIFF] THEN
    MESON_TAC[]]);;

let ABC_POLAR_EXTEND_MONO_MUL = prove
 (`!(k:K ring) (p:V->num) q.
        poly_mul k (tr_mv_polynomial_monomial k p (ring_1 k))
                   (tr_mv_polynomial_monomial k q (ring_1 k)) =
        tr_mv_polynomial_monomial k (monomial_mul p q) (ring_1 k)`,
  SIMP_TAC[ABC_SPLIT_FACTOR_MONOMIAL_MUL_LEMMA; RING_1; RING_MUL_LID]);;

let ABC_POLAR_EXTEND_LINEAR_EQ = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) Lf Lg f.
        abc_polar_poly_linear k vs ws Lf /\
        abc_polar_poly_linear k vs ws Lg /\
        f IN ring_carrier(poly_ring k vs) /\
        (!m. ~(f m = ring_0 k)
             ==> Lf (tr_mv_polynomial_monomial k m (ring_1 k)) =
                 Lg (tr_mv_polynomial_monomial k m (ring_1 k)))
        ==> Lf f = Lg f`,
  ASM_SMT_TAC[ABC_POLAR_EXTEND_LINEAR_EXPAND; RING_SUM_EQ]);;

let ABC_POLAR_EXTEND_LINEAR_COMPOSE = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) (us:U->bool) Lf Lg.
        abc_polar_poly_linear k vs ws Lf /\ abc_polar_poly_linear k ws us Lg
        ==> abc_polar_poly_linear k vs us (\x. Lg (Lf x))`,
  MATCH_ACCEPT_TAC ABC_POLAR_DILATE_LINEAR_COMPOSE);;

let ABC_POLAR_EXTEND_LINEAR_LMUL = prove
 (`!(k:K ring) (vs:V->bool) ws p.
        vs SUBSET ws /\ p IN ring_carrier(poly_ring k ws)
        ==> abc_polar_poly_linear k vs ws (\x. poly_mul k p x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_poly_linear] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_POLY_CLOSED; POLY_RING_MONO];
    ASM_MESON_TAC[POLY_ADD_LDISTRIB; RING_POLYNOMIAL_IMP_POWERSERIES;
                  POLY_RING_IMP_POLYNOMIAL];
    MP_TAC(CONJUNCT2(CONJUNCT2(ISPEC `poly_ring (k:K ring) (ws:V->bool)`
      RING_MUL_AC))) THEN
    ASM_SMT_TAC[ABC_POLAR_POLY_RING_MUL; POLY_RING_MONO; POLY_CONST]]);;

let ABC_POLAR_EXTEND_LINEAR_RMUL = prove
 (`!(k:K ring) (vs:V->bool) ws p.
        vs SUBSET ws /\ p IN ring_carrier(poly_ring k ws)
        ==> abc_polar_poly_linear k vs ws (\x. poly_mul k x p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_EXTEND_LINEAR_LMUL) THEN
  ASM_REWRITE_TAC[abc_polar_poly_linear] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(poly_ring k vs)
        ==> poly_mul k x p = poly_mul k p (x:(V->num)->K)`
  (fun th -> SIMP_TAC[th; ABC_POLAR_POLY_CLOSED]) THEN
  ASM_SMT_TAC[RING_MUL_SYM; ABC_POLAR_POLY_RING_MUL; POLY_RING_MONO]);;

let ABC_POLAR_EXTEND_LINEAR_ZERO = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool).
        abc_polar_poly_linear k vs ws (\x. poly_0 k)`,
  ASM_SIMP_TAC[abc_polar_poly_linear; ABC_POLAR_POLY_CLOSED; ABC_POLAR_POLY_ADD_0;
    ABC_POLAR_DIGIT_POLY_MUL_0]);;

let ABC_POLAR_EXTEND_POLY_POW = prove
 (`!(k:K ring) (s:V->bool) t p n.
        ring_pow (poly_ring k s) p n = ring_pow (poly_ring k t) p n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow; ABC_POLAR_POLY_RING_1; ABC_POLAR_POLY_RING_MUL]);;

let ABC_POLAR_EXTEND_RENAME_IN = prove
 (`!(k:K ring) (vI:A->bool) (vO:C->bool) (iota:A->C) g.
        (!i. i IN vI ==> iota i IN vO) /\ g IN ring_carrier(poly_ring k vI)
        ==> tr_mv_polynomial_rename k iota g IN ring_carrier(poly_ring k vO)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_mv_polynomial_rename] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring k vI,poly_ring (k:K ring) (vO:C->bool))
      (poly_extend (k,poly_ring k vO) (poly_const k)
                   (\i:A. poly_var k ((iota:A->C) i)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POLY_CONST; POLY_VAR];
    ALL_TAC] THEN
  ASM_SMT_TAC[POLY_EXTEND_UNIQUE; RING_HOMOMORPHISM_POLY_CONST;
    TR_MV_POLYNOMIAL_HOM_POLY_RING_UNIV; POLY_EXTEND_CONST; POLY_EXTEND_VAR; POLY_EXTEND;
      POLY_VAR]);;

let ABC_POLAR_EXTEND_MONO_PRODUCT = prove
 (`!(k:K ring) (s:V->bool) a.
        monomial s a
        ==> tr_mv_polynomial_monomial k a (ring_1 k) =
            ring_product (poly_ring k s) (monomial_vars a)
              (\i. ring_pow (poly_ring k s) (poly_var k i) (a i))`,
  REWRITE_TAC[monomial] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[POLY_RING_PRODUCT_VAR_POW; tr_mv_polynomial_monomial; monomial_vars;
    IN_ELIM_THM; MESON[] `(if ~(m = 0) then m else 0) = m`; ETA_AX]);;

let ABC_POLAR_EXTEND_PUSH_VARS = prove
 (`!(vI:A->bool) (iota:A->C) (a:A->num) b.
        monomial_vars a SUBSET vI /\
        (!i. i IN vI ==> b (iota i) = a i) /\
        (!x. ~(x IN IMAGE iota vI) ==> b x = 0)
        ==> monomial_vars b = IMAGE iota (monomial_vars a)`,
  REWRITE_TAC[EXTENSION; SUBSET; IN_IMAGE; monomial_vars; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let ABC_POLAR_EXTEND_RENAME_MONO = prove
 (`!(k:K ring) (vI:A->bool) (iota:A->C) a b.
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        monomial vI a /\
        (!i. i IN vI ==> b (iota i) = a i) /\
        (!x. ~(x IN IMAGE iota vI) ==> b x = 0)
        ==> tr_mv_polynomial_rename k iota
              (tr_mv_polynomial_monomial k a (ring_1 k)) =
            tr_mv_polynomial_monomial k b (ring_1 k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [monomial]) THEN
  SUBGOAL_THEN `monomial_vars (b:C->num) = IMAGE (iota:A->C) (monomial_vars a)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_EXTEND_PUSH_VARS];
    ALL_TAC] THEN
  SUBGOAL_THEN `monomial (:C) (b:C->num)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[monomial; FINITE_IMAGE; SUBSET_UNIV]; ALL_TAC] THEN
  ASM_SIMP_TAC[ISPECL [`k:K ring`; `vI:A->bool`] ABC_POLAR_EXTEND_MONO_PRODUCT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP (INST_TYPE [`:Z`,`:K`] RING_HOMOMORPHISM_PRODUCT)
      (ISPECL [`k:K ring`; `iota:A->C`; `vI:A->bool`]
        TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM)) o lhand o snd) THEN
  SUBGOAL_THEN `!i. i IN monomial_vars a ==> (i:A) IN vI` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; POLY_VAR]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`poly_ring (k:K ring) (:C)`; `iota:A->C`;
                 `\x. ring_pow (poly_ring (k:K ring) (:C)) (poly_var k x)
                                ((b:C->num) x)`;
                 `monomial_vars (a:A->num)`] RING_PRODUCT_IMAGE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  MP_TAC(ISPECL [`poly_ring (k:K ring) (vI:A->bool)`; `poly_ring (k:K ring) (:C)`;
                 `tr_mv_polynomial_rename (k:K ring) (iota:A->C)`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_SMT_TAC[TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM; POLY_VAR;
    TR_MV_POLYNOMIAL_RENAME_VAR]);;

let ABC_POLAR_EXTEND_MONO_SPLIT = prove
 (`!(k:K ring) (vI:A->bool) (iota:A->C) m.
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        FINITE(monomial_vars m)
        ==> poly_mul k
              (tr_mv_polynomial_rename k iota
                 (tr_mv_polynomial_monomial k
                    (\i. if i IN vI then m (iota i) else 0) (ring_1 k)))
              (tr_mv_polynomial_monomial k
                 (\x. if x IN IMAGE iota vI then 0 else m x) (ring_1 k)) =
            tr_mv_polynomial_monomial k m (ring_1 k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `monomial vI (\i. if (i:A) IN vI then (m:C->num) (iota i) else 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_POLAR_EXTEND_MI_MONOMIAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `vI:A->bool`; `iota:A->C`;
                 `\i. if (i:A) IN vI then (m:C->num) (iota i) else 0`;
                 `\x. if x IN IMAGE (iota:A->C) vI then (m:C->num) x else 0`]
    ABC_POLAR_EXTEND_RENAME_MONO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN SIMP_TAC[FUN_IN_IMAGE];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ABC_POLAR_EXTEND_MONO_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[FUN_EQ_THM; monomial_mul]);;

let ABC_POLAR_EXTEND_MUL_IN = prove
 (`!(k:K ring) (s:V->bool) x y.
        x IN ring_carrier(poly_ring k s) /\ y IN ring_carrier(poly_ring k s)
        ==> poly_mul k x y IN ring_carrier(poly_ring k s)`,
  SIMP_TAC[ABC_POLAR_POLY_CLOSED]);;

let ABC_POLAR_EXTEND_TERM_IN = prove
 (`!(k:K ring) (vI:A->bool) (vO:C->bool) iota L m.
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        abc_polar_poly_linear k vI vO L /\ monomial vO m
        ==> poly_mul k
              (L (tr_mv_polynomial_monomial k
                    (\i. if i IN vI then m (iota i) else 0) (ring_1 k)))
              (tr_mv_polynomial_monomial k
                 (\x. if x IN IMAGE iota vI then 0 else m x) (ring_1 k)) IN
            ring_carrier(poly_ring k vO)`,
  ASM_SMT_TAC[ABC_POLAR_EXTEND_MUL_IN; abc_polar_poly_linear; ABC_POLAR_MONO_IN;
    ABC_POLAR_EXTEND_MI_MONOMIAL; monomial; ABC_POLAR_EXTEND_MO_MONOMIAL]);;

let ABC_POLAR_EXTEND_EXPAND = prove
 (`!(k:K ring) (vI:A->bool) (vO:C->bool) iota L f TS.
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        abc_polar_poly_linear k vI vO L /\
        (!m. ~(f m = ring_0 k) ==> m IN TS) /\
        (!m. m IN TS ==> monomial vO m)
        ==> abc_polar_op_extension_extend k vI vO iota L f =
            ring_sum (poly_ring k vO) TS
              (\m. poly_mul k (poly_const k (f m))
                     (poly_mul k
                        (L (tr_mv_polynomial_monomial k
                              (\i. if i IN vI then m (iota i) else 0)
                              (ring_1 k)))
                        (tr_mv_polynomial_monomial k
                           (\x. if x IN IMAGE iota vI then 0 else m x)
                           (ring_1 k))))`,
  ASM_SMT_TAC[abc_polar_op_extension_extend; RING_SUM_SUPERSET; POLY_CONST_0;
    RING_MUL_LZERO; ABC_POLAR_POLY_RING_MUL; ABC_POLAR_POLY_RING_0;
    ABC_POLAR_EXTEND_TERM_IN]);;

let ABC_POLAR_EXTEND_MONO = prove
 (`!(k:K ring) (vI:A->bool) (vO:C->bool) iota L m.
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        abc_polar_poly_linear k vI vO L /\ monomial vO m
        ==> abc_polar_op_extension_extend k vI vO iota L
              (tr_mv_polynomial_monomial k m (ring_1 k)) =
            poly_mul k
              (L (tr_mv_polynomial_monomial k
                    (\i. if i IN vI then m (iota i) else 0) (ring_1 k)))
              (tr_mv_polynomial_monomial k
                 (\x. if x IN IMAGE iota vI then 0 else m x) (ring_1 k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `vI:A->bool`; `vO:C->bool`; `iota:A->C`;
                 `L:((A->num)->K)->((C->num)->K)`;
                 `tr_mv_polynomial_monomial (k:K ring) (m:C->num) (ring_1 k)`;
                 `{m:C->num}`] ABC_POLAR_EXTEND_EXPAND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_SING; tr_mv_polynomial_monomial] THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_SUM_SING; tr_mv_polynomial_monomial; POLY_CONST_1] THEN
  ASM_SMT_TAC[ABC_POLAR_EXTEND_TERM_IN; tr_mv_polynomial_monomial; RING_MUL_LID;
    ABC_POLAR_POLY_RING_MUL; ABC_POLAR_POLY_RING_1]);;

let ABC_POLAR_OP_EXTENSION_EXTEND_LINEAR = prove
 (`!(k:K ring) (vI:A->bool) (vO:C->bool) iota L.
        (!i. i IN vI ==> iota i IN vO) /\
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        abc_polar_poly_linear k vI vO L
        ==> abc_polar_poly_linear k vO vO
              (abc_polar_op_extension_extend k vI vO iota L)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[abc_polar_op_extension_extend] THEN
  MATCH_MP_TAC ABC_POLAR_EXTEND_BASIS_LINEAR THEN
  ASM_SMT_TAC[ABC_POLAR_EXTEND_TERM_IN]);;

let ABC_POLAR_EXTEND_LINEAR_RENAME = prove
 (`!(k:K ring) (vI:A->bool) (vO:C->bool) (iota:A->C).
        (!i. i IN vI ==> iota i IN vO)
        ==> abc_polar_poly_linear k vI vO (tr_mv_polynomial_rename k iota)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_poly_linear] THEN
  MP_TAC(ISPECL [`k:K ring`; `iota:A->C`; `vI:A->bool`]
    TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM) THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_EXTEND_RENAME_IN];
    ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; ABC_POLAR_POLY_RING_ADD];
    FIRST_ASSUM(MP_TAC o SPECL [`poly_const k c:(A->num)->K`; `x:(A->num)->K`] o
      MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[ABC_POLAR_POLY_RING_MUL; POLY_CONST;
                 TR_MV_POLYNOMIAL_RENAME_CONST]]);;

let ABC_POLAR_EXTEND_PUSH_EXISTS = prove
 (`!(vI:A->bool) (iota:A->C) (a:A->num).
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i')
        ==> ?b. (!i. i IN vI ==> b (iota i) = a i) /\
                (!x. ~(x IN IMAGE iota vI) ==> b x = 0)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\x. if x IN IMAGE (iota:A->C) vI
                  then (a:A->num) (@i. i IN vI /\ iota i = x) else 0` THEN
  ASM_SMT_TAC[FUN_IN_IMAGE]);;

let ABC_POLAR_EXTEND_MI_MO_MUL = prove
 (`!(vI:A->bool) (iota:A->C) (a:A->num) b c.
        (!i. i IN vI ==> b (iota i) = a i) /\
        (!x. ~(x IN IMAGE iota vI) ==> b x = 0) /\
        (!x. x IN IMAGE iota vI ==> c x = 0) /\
        (!i. ~(i IN vI) ==> a i = 0)
        ==> (\i. if i IN vI then monomial_mul b c (iota i) else 0) = a /\
            (\x. if x IN IMAGE iota vI then 0 else monomial_mul b c x) = c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; monomial_mul] THEN
  ASM_SMT_TAC[FUN_IN_IMAGE]);;

let ABC_POLAR_EXTEND_RENAME_MONO_MONO = prove
 (`!(k:K ring) (vI:A->bool) (vO:C->bool) iota L a c.
        (!i. i IN vI ==> iota i IN vO) /\
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        abc_polar_poly_linear k vI vO L /\
        monomial vI a /\ monomial (vO DIFF IMAGE iota vI) c
        ==> abc_polar_op_extension_extend k vI vO iota L
              (poly_mul k
                 (tr_mv_polynomial_rename k iota
                    (tr_mv_polynomial_monomial k a (ring_1 k)))
                 (tr_mv_polynomial_monomial k c (ring_1 k))) =
            poly_mul k (L (tr_mv_polynomial_monomial k a (ring_1 k)))
                       (tr_mv_polynomial_monomial k c (ring_1 k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_EXTEND_PUSH_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:C->num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL ABC_POLAR_EXTEND_RENAME_MONO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ABC_POLAR_EXTEND_MONO_MUL] THEN
  MP_TAC(ISPECL [`k:K ring`; `vI:A->bool`; `vO:C->bool`; `iota:A->C`;
                 `L:((A->num)->K)->((C->num)->K)`; `monomial_mul b (c:C->num)`]
    ABC_POLAR_EXTEND_MONO) THEN
  UNDISCH_TAC `monomial (vO DIFF IMAGE (iota:A->C) vI) (c:C->num)` THEN
  UNDISCH_TAC `monomial vI (a:A->num)` THEN
  REWRITE_TAC[monomial] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MONOMIAL_VARS_MUL] THEN
    MP_TAC(SPEC_ALL ABC_POLAR_EXTEND_PUSH_VARS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      UNDISCH_TAC `monomial_vars (c:C->num) SUBSET vO DIFF IMAGE (iota:A->C) vI` THEN
      SET_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPEC_ALL ABC_POLAR_EXTEND_MI_MO_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `monomial_vars (c:C->num) SUBSET vO DIFF IMAGE (iota:A->C) vI` THEN
      REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM; IN_DIFF] THEN MESON_TAC[];
      UNDISCH_TAC `monomial_vars (a:A->num) SUBSET vI` THEN
      REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN MESON_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REFL_TAC]);;

let ABC_POLAR_EXTEND_LINEAR_POST_LMUL = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) Lf p.
        abc_polar_poly_linear k vs ws Lf /\ p IN ring_carrier(poly_ring k ws)
        ==> abc_polar_poly_linear k vs ws (\x. poly_mul k p (Lf x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`; `ws:W->bool`; `ws:W->bool`;
                 `Lf:((V->num)->K)->((W->num)->K)`;
                 `\y. poly_mul (k:K ring) (p:(W->num)->K) y`]
    ABC_POLAR_EXTEND_LINEAR_COMPOSE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_EXTEND_LINEAR_LMUL; SUBSET_REFL]);;

let ABC_POLAR_EXTEND_LINEAR_POST_RMUL = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) Lf p.
        abc_polar_poly_linear k vs ws Lf /\ p IN ring_carrier(poly_ring k ws)
        ==> abc_polar_poly_linear k vs ws (\x. poly_mul k (Lf x) p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`; `ws:W->bool`; `ws:W->bool`;
                 `Lf:((V->num)->K)->((W->num)->K)`;
                 `\y. poly_mul (k:K ring) y (p:(W->num)->K)`]
    ABC_POLAR_EXTEND_LINEAR_COMPOSE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_EXTEND_LINEAR_RMUL; SUBSET_REFL]);;

let ABC_POLAR_EXTEND_LINEAR_PRE_LMUL = prove
 (`!(k:K ring) (vs:V->bool) ws (us:W->bool) Lg p.
        abc_polar_poly_linear k ws us Lg /\ vs SUBSET ws /\
        p IN ring_carrier(poly_ring k ws)
        ==> abc_polar_poly_linear k vs us (\x. Lg (poly_mul k p x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`; `ws:V->bool`; `us:W->bool`;
                 `\y. poly_mul (k:K ring) (p:(V->num)->K) y`;
                 `Lg:((V->num)->K)->((W->num)->K)`]
    ABC_POLAR_EXTEND_LINEAR_COMPOSE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_EXTEND_LINEAR_LMUL]);;

let ABC_POLAR_EXTEND_LINEAR_PRE_RMUL = prove
 (`!(k:K ring) (vs:V->bool) ws (us:W->bool) Lg p.
        abc_polar_poly_linear k ws us Lg /\ vs SUBSET ws /\
        p IN ring_carrier(poly_ring k ws)
        ==> abc_polar_poly_linear k vs us (\x. Lg (poly_mul k x p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `vs:V->bool`; `ws:V->bool`; `us:W->bool`;
                 `\y. poly_mul (k:K ring) y (p:(V->num)->K)`;
                 `Lg:((V->num)->K)->((W->num)->K)`]
    ABC_POLAR_EXTEND_LINEAR_COMPOSE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_EXTEND_LINEAR_RMUL]);;

let ABC_POLAR_EXTEND_RENAME_MONO_MUL = prove
 (`!(k:K ring) (vI:A->bool) (vO:C->bool) iota L a h.
        (!i. i IN vI ==> iota i IN vO) /\
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        abc_polar_poly_linear k vI vO L /\
        monomial vI a /\ h IN ring_carrier(poly_ring k (vO DIFF IMAGE iota vI))
        ==> abc_polar_op_extension_extend k vI vO iota L
              (poly_mul k
                 (tr_mv_polynomial_rename k iota
                    (tr_mv_polynomial_monomial k a (ring_1 k))) h) =
            poly_mul k (L (tr_mv_polynomial_monomial k a (ring_1 k))) h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tr_mv_polynomial_monomial k a (ring_1 k) IN
                ring_carrier(poly_ring (k:K ring) (vI:A->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ABC_POLAR_MONO_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(L:((A->num)->K)->((C->num)->K)) (tr_mv_polynomial_monomial k a (ring_1 k)) IN
    ring_carrier(poly_ring k vO)`
  ASSUME_TAC THENL [ASM_SMT_TAC[abc_polar_poly_linear];
    ALL_TAC] THEN
  SUBGOAL_THEN `vO DIFF IMAGE (iota:A->C) vI SUBSET vO` ASSUME_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `vO DIFF IMAGE (iota:A->C) vI`; `vO:C->bool`;
    `\h. abc_polar_op_extension_extend k vI vO (iota:A->C)
           (L:((A->num)->K)->((C->num)->K))
           (poly_mul k (tr_mv_polynomial_rename k iota
                          (tr_mv_polynomial_monomial k a (ring_1 k))) h)`;
    `\h. poly_mul (k:K ring)
           ((L:((A->num)->K)->((C->num)->K))
              (tr_mv_polynomial_monomial k a (ring_1 k))) h`;
    `h:(C->num)->K`] ABC_POLAR_EXTEND_LINEAR_EQ) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABC_POLAR_EXTEND_LINEAR_PRE_LMUL THEN
    EXISTS_TAC `vO:C->bool` THEN ASM_SMT_TAC[ABC_POLAR_OP_EXTENSION_EXTEND_LINEAR;
      ABC_POLAR_EXTEND_RENAME_IN];
    MATCH_MP_TAC ABC_POLAR_EXTEND_LINEAR_LMUL THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[ABC_POLAR_EXTEND_RENAME_MONO_MONO; ABC_POLAR_POLY_SUPPORT_MONOMIAL]]);;

let ABC_POLAR_OP_EXTENSION_EXTEND_RENAME_MUL = prove
 (`!(k:K ring) (vI:A->bool) (vO:C->bool) iota L g h.
        (!i. i IN vI ==> iota i IN vO) /\
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        abc_polar_poly_linear k vI vO L /\
        g IN ring_carrier(poly_ring k vI) /\
        h IN ring_carrier(poly_ring k (vO DIFF IMAGE iota vI))
        ==> abc_polar_op_extension_extend k vI vO iota L
              (poly_mul k (tr_mv_polynomial_rename k iota g) h) =
            poly_mul k (L g) h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:(C->num)->K) IN ring_carrier(poly_ring k vO)` ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_RING_MONO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `vI:A->bool`; `vO:C->bool`;
    `\g. abc_polar_op_extension_extend k vI vO (iota:A->C)
           (L:((A->num)->K)->((C->num)->K))
           (poly_mul k (tr_mv_polynomial_rename k iota g) (h:(C->num)->K))`;
    `\g. poly_mul (k:K ring) ((L:((A->num)->K)->((C->num)->K)) g)
                  (h:(C->num)->K)`;
    `g:(A->num)->K`] ABC_POLAR_EXTEND_LINEAR_EQ) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `vI:A->bool`; `vO:C->bool`; `vO:C->bool`;
      `tr_mv_polynomial_rename (k:K ring) (iota:A->C)`;
      `\y. abc_polar_op_extension_extend k vI vO (iota:A->C)
             (L:((A->num)->K)->((C->num)->K))
             (poly_mul k y (h:(C->num)->K))`]
      ABC_POLAR_EXTEND_LINEAR_COMPOSE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ABC_POLAR_EXTEND_LINEAR_RENAME] THEN
    MATCH_MP_TAC ABC_POLAR_EXTEND_LINEAR_PRE_RMUL THEN
    ASM_SMT_TAC[ABC_POLAR_OP_EXTENSION_EXTEND_LINEAR];
    MATCH_MP_TAC ABC_POLAR_EXTEND_LINEAR_POST_RMUL THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[ABC_POLAR_EXTEND_RENAME_MONO_MUL; ABC_POLAR_POLY_SUPPORT_MONOMIAL]]);;

let ABC_POLAR_EXTEND_MONO_ONE = prove
 (`!(k:K ring).
        tr_mv_polynomial_monomial k (monomial_1:V->num) (ring_1 k) = poly_1 k`,
  REWRITE_TAC[tr_mv_polynomial_monomial; poly_1; poly_const]);;

let ABC_POLAR_OP_EXTENSION_EXTEND_ONE = prove
 (`!(k:K ring) (vI:A->bool) (vO:C->bool) iota L.
        (!i. i IN vI ==> iota i IN vO) /\
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        L (poly_1 k) = poly_1 k
        ==> abc_polar_op_extension_extend k vI vO iota L (poly_1 k) = poly_1 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_op_extension_extend] THEN
  ASM_CASES_TAC `ring_1 k:K = ring_0 k` THENL
   [ASM_SIMP_TAC[poly_1; poly_0; poly_const; COND_ID; EMPTY_GSPEC; RING_SUM_CLAUSES;
      ABC_POLAR_POLY_RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `{m | ~(poly_1 (k:K ring) (m:C->num) = ring_0 k)} = {monomial_1}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[poly_1; poly_const];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_SING] THEN
  ASM_SMT_TAC[monomial_1; ABC_POLAR_EXTEND_MONO_ONE; poly_const;
    POLY_CONST_1; ABC_POLAR_POLY_RING_1; ABC_POLAR_POLY_RING_MUL; RING_MUL_LID; RING_1]);;

let ABC_POLAR_EXTEND_MI_MO_OUT = prove
 (`!(vI:A->bool) (iota:A->C) (b:C->num) m.
        (!x. x IN IMAGE iota vI ==> b x = 0)
        ==> (\i. if i IN vI then monomial_mul b m (iota i) else 0) =
            (\i. if i IN vI then m (iota i) else 0) /\
            (\x. if x IN IMAGE iota vI then 0 else monomial_mul b m x) =
            monomial_mul b (\x. if x IN IMAGE iota vI then 0 else m x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; monomial_mul] THEN
  ASM_SMT_TAC[FUN_IN_IMAGE]);;

let ABC_POLAR_EXTEND_OUT_MONO_MONO = prove
 (`!(k:K ring) (vI:A->bool) (vO:C->bool) iota L b m.
        (!i. i IN vI ==> iota i IN vO) /\
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        abc_polar_poly_linear k vI vO L /\
        monomial (vO DIFF IMAGE iota vI) b /\ monomial vO m
        ==> abc_polar_op_extension_extend k vI vO iota L
              (poly_mul k (tr_mv_polynomial_monomial k b (ring_1 k))
                          (tr_mv_polynomial_monomial k m (ring_1 k))) =
            poly_mul k (tr_mv_polynomial_monomial k b (ring_1 k))
              (poly_mul k
                 (L (tr_mv_polynomial_monomial k
                       (\i. if i IN vI then m (iota i) else 0) (ring_1 k)))
                 (tr_mv_polynomial_monomial k
                    (\x. if x IN IMAGE iota vI then 0 else m x) (ring_1 k)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ABC_POLAR_EXTEND_MONO_MUL] THEN
  SUBGOAL_THEN `!x. x IN IMAGE (iota:A->C) vI ==> (b:C->num) x = 0`
  ASSUME_TAC THENL
   [UNDISCH_TAC `monomial (vO DIFF IMAGE (iota:A->C) vI) (b:C->num)` THEN
    REWRITE_TAC[monomial; SUBSET; monomial_vars; IN_ELIM_THM; IN_DIFF] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `vI:A->bool`; `vO:C->bool`; `iota:A->C`;
                 `L:((A->num)->K)->((C->num)->K)`; `monomial_mul b (m:C->num)`]
    ABC_POLAR_EXTEND_MONO) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[monomial; MONOMIAL_VARS_MUL; FINITE_UNION];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPEC_ALL ABC_POLAR_EXTEND_MI_MO_OUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[GSYM ABC_POLAR_EXTEND_MONO_MUL] THEN
  MP_TAC(SPEC_ALL ABC_POLAR_EXTEND_TERM_IN) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(L:((A->num)->K)->((C->num)->K)) (tr_mv_polynomial_monomial k
       (\i. if i IN vI then (m:C->num) ((iota:A->C) i) else 0) (ring_1 k)) IN
    ring_carrier(poly_ring k vO) /\
    tr_mv_polynomial_monomial k (\x. if x IN IMAGE iota vI then 0 else m x)
      (ring_1 k) IN ring_carrier(poly_ring k vO) /\
    tr_mv_polynomial_monomial k b (ring_1 k) IN ring_carrier(poly_ring k vO)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_polar_poly_linear; ABC_POLAR_MONO_IN; ABC_POLAR_EXTEND_MI_MONOMIAL;
     monomial; ABC_POLAR_EXTEND_MO_MONOMIAL];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_MUL_AC; ABC_POLAR_POLY_RING_MUL]);;

let ABC_POLAR_EXTEND_OUT_MUL_MONO = prove
 (`!(k:K ring) (vI:A->bool) (vO:C->bool) iota L h m.
        (!i. i IN vI ==> iota i IN vO) /\
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        abc_polar_poly_linear k vI vO L /\
        h IN ring_carrier(poly_ring k (vO DIFF IMAGE iota vI)) /\
        monomial vO m
        ==> abc_polar_op_extension_extend k vI vO iota L
              (poly_mul k h (tr_mv_polynomial_monomial k m (ring_1 k))) =
            poly_mul k h
              (poly_mul k
                 (L (tr_mv_polynomial_monomial k
                       (\i. if i IN vI then m (iota i) else 0) (ring_1 k)))
                 (tr_mv_polynomial_monomial k
                    (\x. if x IN IMAGE iota vI then 0 else m x) (ring_1 k)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `vO DIFF IMAGE (iota:A->C) vI SUBSET vO` ASSUME_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_POLAR_EXTEND_TERM_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `vO DIFF IMAGE (iota:A->C) vI`; `vO:C->bool`;
    `\h. abc_polar_op_extension_extend k vI vO (iota:A->C)
           (L:((A->num)->K)->((C->num)->K))
           (poly_mul k h (tr_mv_polynomial_monomial k (m:C->num) (ring_1 k)))`;
    `\h. poly_mul (k:K ring) h
           (poly_mul k
              ((L:((A->num)->K)->((C->num)->K)) (tr_mv_polynomial_monomial k
                 (\i. if i IN vI then (m:C->num) ((iota:A->C) i) else 0)
                 (ring_1 k)))
              (tr_mv_polynomial_monomial k
                 (\x. if x IN IMAGE iota vI then 0 else m x) (ring_1 k)))`;
    `h:(C->num)->K`] ABC_POLAR_EXTEND_LINEAR_EQ) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABC_POLAR_EXTEND_LINEAR_PRE_RMUL THEN
    ASM_SMT_TAC[ABC_POLAR_MONO_IN; ABC_POLAR_OP_EXTENSION_EXTEND_LINEAR];
    MATCH_MP_TAC ABC_POLAR_EXTEND_LINEAR_RMUL THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[ABC_POLAR_EXTEND_OUT_MONO_MONO; ABC_POLAR_POLY_SUPPORT_MONOMIAL]]);;

let ABC_POLAR_OP_EXTENSION_EXTEND_MUL_OUTSIDE = prove
 (`!(k:K ring) (vI:A->bool) (vO:C->bool) iota L h f.
        (!i. i IN vI ==> iota i IN vO) /\
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        abc_polar_poly_linear k vI vO L /\
        h IN ring_carrier(poly_ring k (vO DIFF IMAGE iota vI)) /\
        f IN ring_carrier(poly_ring k vO)
        ==> abc_polar_op_extension_extend k vI vO iota L (poly_mul k h f) =
            poly_mul k h (abc_polar_op_extension_extend k vI vO iota L f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:(C->num)->K) IN ring_carrier(poly_ring k vO)` ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_RING_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN `abc_polar_poly_linear k vO vO
                  (abc_polar_op_extension_extend k vI vO (iota:A->C)
                     (L:((A->num)->K)->((C->num)->K)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_POLAR_OP_EXTENSION_EXTEND_LINEAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `vO:C->bool`; `vO:C->bool`;
    `\f. abc_polar_op_extension_extend k vI vO (iota:A->C)
           (L:((A->num)->K)->((C->num)->K)) (poly_mul k (h:(C->num)->K) f)`;
    `\f. poly_mul (k:K ring) (h:(C->num)->K)
           (abc_polar_op_extension_extend k vI vO (iota:A->C)
              (L:((A->num)->K)->((C->num)->K)) f)`;
    `f:(C->num)->K`] ABC_POLAR_EXTEND_LINEAR_EQ) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_EXTEND_LINEAR_PRE_LMUL];
    ASM_SIMP_TAC[ABC_POLAR_EXTEND_LINEAR_POST_LMUL; ETA_AX];
    ASM_SMT_TAC[ABC_POLAR_POLY_SUPPORT_MONOMIAL; ABC_POLAR_EXTEND_MONO;
      ABC_POLAR_EXTEND_OUT_MUL_MONO]]);;

let ABC_POLAR_EXTEND_RENAME_UNIV = prove
 (`!(k:K ring) (iota:A->C) g.
        tr_mv_polynomial_rename k iota g IN ring_carrier(poly_ring k (:C))`,
  REWRITE_TAC[tr_mv_polynomial_rename; POLY_EXTEND]);;

let ABC_POLAR_EXTEND_RENAME_SPLIT_MUL = prove
 (`!(k:K ring) (vI:A->bool) (iota:A->C) x m.
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        x IN ring_carrier(poly_ring k vI) /\ FINITE(monomial_vars m)
        ==> poly_mul k (tr_mv_polynomial_rename k iota x)
                       (tr_mv_polynomial_monomial k m (ring_1 k)) =
            poly_mul k
              (tr_mv_polynomial_rename k iota
                 (poly_mul k x
                    (tr_mv_polynomial_monomial k
                       (\i. if i IN vI then m (iota i) else 0) (ring_1 k))))
              (tr_mv_polynomial_monomial k
                 (\x. if x IN IMAGE iota vI then 0 else m x) (ring_1 k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_EXTEND_MONO_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
  SUBGOAL_THEN
   `tr_mv_polynomial_monomial k
      (\i. if i IN vI then (m:C->num) ((iota:A->C) i) else 0) (ring_1 k) IN
    ring_carrier(poly_ring (k:K ring) vI)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_MONO_IN; ABC_POLAR_EXTEND_MI_MONOMIAL];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`x:(A->num)->K`;
    `tr_mv_polynomial_monomial (k:K ring)
      (\i. if i IN vI then (m:C->num) ((iota:A->C) i) else 0) (ring_1 k)`]
   (MATCH_MP RING_HOMOMORPHISM_MUL
     (ISPECL [`k:K ring`; `iota:A->C`; `vI:A->bool`]
        TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM))) THEN
  ASM_REWRITE_TAC[ABC_POLAR_POLY_RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABC_POLAR_DIGIT_POLY_MUL_ASSOC THEN
  EXISTS_TAC `(:C)` THEN REWRITE_TAC[ABC_POLAR_EXTEND_RENAME_UNIV] THEN
  MATCH_MP_TAC ABC_POLAR_MONO_IN THEN REWRITE_TAC[monomial; SUBSET_UNIV] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `monomial_vars (m:C->num)` THEN
  ASM_REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let ABC_POLAR_EXTEND_RENAME_MUL_MONO = prove
 (`!(k:K ring) (vI:A->bool) (vO:C->bool) iota L x m.
        (!i. i IN vI ==> iota i IN vO) /\
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        abc_polar_poly_linear k vI vO L /\
        x IN ring_carrier(poly_ring k vI) /\ monomial vO m
        ==> abc_polar_op_extension_extend k vI vO iota L
              (poly_mul k (tr_mv_polynomial_rename k iota x)
                          (tr_mv_polynomial_monomial k m (ring_1 k))) =
            poly_mul k
              (L (poly_mul k x
                    (tr_mv_polynomial_monomial k
                       (\i. if i IN vI then m (iota i) else 0) (ring_1 k))))
              (tr_mv_polynomial_monomial k
                 (\x. if x IN IMAGE iota vI then 0 else m x) (ring_1 k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [monomial]) THEN
  MP_TAC(SPEC_ALL ABC_POLAR_EXTEND_RENAME_SPLIT_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ABC_POLAR_OP_EXTENSION_EXTEND_RENAME_MUL THEN
  ASM_SMT_TAC[ABC_POLAR_EXTEND_MUL_IN; ABC_POLAR_MONO_IN; ABC_POLAR_EXTEND_MI_MONOMIAL;
    ABC_POLAR_EXTEND_MO_MONOMIAL]);;

let ABC_POLAR_OP_EXTENSION_EXTEND_KILL = prove
 (`!(k:K ring) (vI:A->bool) (vO:C->bool) iota L x f.
        (!i. i IN vI ==> iota i IN vO) /\
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        abc_polar_poly_linear k vI vO L /\
        x IN ring_carrier(poly_ring k vI) /\
        (!g. g IN ring_carrier(poly_ring k vI)
             ==> L (poly_mul k x g) = poly_0 k) /\
        f IN ring_carrier(poly_ring k vO)
        ==> abc_polar_op_extension_extend k vI vO iota L
              (poly_mul k (tr_mv_polynomial_rename k iota x) f) = poly_0 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o EQT_INTRO) STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `vO:C->bool`; `vO:C->bool`;
    `\f. abc_polar_op_extension_extend k vI vO (iota:A->C)
           (L:((A->num)->K)->((C->num)->K))
           (poly_mul k (tr_mv_polynomial_rename k iota x) f)`;
    `\f:(C->num)->K. poly_0 (k:K ring):(C->num)->K`;
    `f:(C->num)->K`] ABC_POLAR_EXTEND_LINEAR_EQ) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ABC_POLAR_EXTEND_LINEAR_ZERO] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABC_POLAR_EXTEND_LINEAR_PRE_LMUL THEN
    ASM_SMT_TAC[ABC_POLAR_OP_EXTENSION_EXTEND_LINEAR;
      ABC_POLAR_EXTEND_RENAME_IN];
    ALL_TAC] THEN
  X_GEN_TAC `m:C->num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `monomial vO (m:C->num)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABC_POLAR_POLY_SUPPORT_MONOMIAL]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [monomial]) THEN
  ASM_SIMP_TAC[ABC_POLAR_EXTEND_RENAME_MUL_MONO; ABC_POLAR_MONO_IN;
               ABC_POLAR_EXTEND_MI_MONOMIAL] THEN
  ASM_MESON_TAC[ABC_POLAR_DIGIT_POLY_MUL_0; ABC_POLAR_MONO_IN;
                ABC_POLAR_EXTEND_MO_MONOMIAL]);;

let ABC_POLAR_EXTEND_WEIGHT_SPLIT = prove
 (`!(vI:A->bool) (iota:A->C) (w:C->num) (wi:A->num) s m.
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        (!i. i IN vI ==> w (iota i) = s * wi i) /\ FINITE(monomial_vars m)
        ==> s * abc_homogeneous_weight wi
                  (\i. if i IN vI then m (iota i) else 0) +
            abc_homogeneous_weight w
                  (\x. if x IN IMAGE iota vI then 0 else m x) =
            abc_homogeneous_weight w m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `m = monomial_mul (\x. if x IN IMAGE (iota:A->C) vI then m x else 0)
                     (\x. if x IN IMAGE iota vI then 0 else (m:C->num) x)`
  (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
   [ASM_SMT_TAC[FUN_EQ_THM; monomial_mul];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. FINITE(monomial_vars (\x. if P x then 0 else (m:C->num) x)) /\
        FINITE(monomial_vars (\x. if P x then m x else 0))`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `monomial_vars (m:C->num)` THEN
    ASM_REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_HOMOGENEOUS_WEIGHT_MONOMIAL_MUL; EQ_ADD_RCANCEL] THEN
  MP_TAC(ISPECL [`vI:A->bool`; `iota:A->C`;
                 `\i. if (i:A) IN vI then (m:C->num) (iota i) else 0`;
                 `\x. if x IN IMAGE (iota:A->C) vI then (m:C->num) x else 0`]
    ABC_POLAR_EXTEND_PUSH_VARS) THEN
  ANTS_TAC THENL
   [SIMP_TAC[monomial_vars; SUBSET; IN_ELIM_THM; FUN_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[abc_homogeneous_weight] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[monomial_vars; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM NSUM_LMUL] THEN MATCH_MP_TAC NSUM_EQ THEN
  X_GEN_TAC `i:A` THEN REWRITE_TAC[monomial_vars; IN_ELIM_THM; o_THM] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE] THEN ARITH_TAC);;

let ABC_POLAR_OP_EXTENSION_EXTEND_HOMOG = prove
 (`!(k:K ring) (vI:A->bool) (vO:C->bool) iota L (w:C->num) (wi:A->num) s f n.
        (!i. i IN vI ==> iota i IN vO) /\
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        abc_polar_poly_linear k vI vO L /\
        (!i. i IN vI ==> w (iota i) = s * wi i) /\
        (!g a. g IN ring_carrier(poly_ring k vI) /\
               abc_is_weighted_homogeneous k wi g a
               ==> abc_is_weighted_homogeneous k w (L g) (s * a)) /\
        f IN ring_carrier(poly_ring k vO) /\
        abc_is_weighted_homogeneous k w f n
        ==> abc_is_weighted_homogeneous k w
              (abc_polar_op_extension_extend k vI vO iota L f) n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_op_extension_extend] THEN
  MATCH_MP_TAC ABC_IS_WEIGHTED_HOMOGENEOUS_SUM THEN
  X_GEN_TAC `m:C->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `monomial vO (m:C->num)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_POLY_SUPPORT_MONOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:(C->num)->K) m IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_POLAR_EXTEND_TERM_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_POLAR_EXTEND_MUL_IN THEN ASM_REWRITE_TAC[POLY_CONST];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_HOMOGENEOUS_SMUL THEN EXISTS_TAC `vO:C->bool` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `n = s * abc_homogeneous_weight wi
              (\i. if (i:A) IN vI then (m:C->num) ((iota:A->C) i) else 0) +
        abc_homogeneous_weight w (\x. if x IN IMAGE iota vI then 0 else m x)`
  SUBST1_TAC THENL
   [MP_TAC(SPEC_ALL ABC_POLAR_EXTEND_WEIGHT_SPLIT) THEN
    ASM_SMT_TAC[monomial; abc_is_weighted_homogeneous];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_mv_polynomial_monomial k
      (\i. if i IN vI then (m:C->num) ((iota:A->C) i) else 0) (ring_1 k) IN
    ring_carrier(poly_ring (k:K ring) vI)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_MONO_IN; ABC_POLAR_EXTEND_MI_MONOMIAL; monomial];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_IS_WEIGHTED_HOMOGENEOUS_MUL THEN EXISTS_TAC `vO:C->bool` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[abc_polar_poly_linear];
    ASM_SMT_TAC[ABC_POLAR_MONO_IN; ABC_POLAR_EXTEND_MO_MONOMIAL];
    ASM_SIMP_TAC[ABC_IS_WEIGHTED_HOMOGENEOUS_MONOMIAL];
    REWRITE_TAC[ABC_IS_WEIGHTED_HOMOGENEOUS_MONOMIAL]]);;

let ABC_POLAR_OP_EXTENSION_EXTEND_INTERTWINES = prove
 (`!(k:K ring) (vI:A->bool) (vO:C->bool) iota L (w:C->num) (wi:A->num) s x y
    f n.
        (!i. i IN vI ==> iota i IN vO) /\
        (!i i'. i IN vI /\ i' IN vI /\ iota i = iota i' ==> i = i') /\
        abc_polar_poly_linear k vI vO L /\
        (!i. i IN vI ==> w (iota i) = s * wi i) /\
        x IN ring_carrier(poly_ring k vI) /\
        y IN ring_carrier(poly_ring k vO) /\
        f IN ring_carrier(poly_ring k vO) /\
        abc_is_weighted_homogeneous k w f n /\
        (!g a. g IN ring_carrier(poly_ring k vI) /\
               abc_is_weighted_homogeneous k wi g a /\ s * a <= n
               ==> L (poly_mul k x g) = poly_mul k y (L g))
        ==> abc_polar_op_extension_extend k vI vO iota L
              (poly_mul k (tr_mv_polynomial_rename k iota x) f) =
            poly_mul k y (abc_polar_op_extension_extend k vI vO iota L f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o EQT_INTRO) STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_polar_poly_linear]) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `vO:C->bool`; `vO:C->bool`;
    `\f. abc_polar_op_extension_extend k vI vO (iota:A->C)
           (L:((A->num)->K)->((C->num)->K))
           (poly_mul k (tr_mv_polynomial_rename k iota x) f)`;
    `\f. poly_mul (k:K ring) (y:(C->num)->K)
           (abc_polar_op_extension_extend k vI vO (iota:A->C)
              (L:((A->num)->K)->((C->num)->K)) f)`;
    `f:(C->num)->K`] ABC_POLAR_EXTEND_LINEAR_EQ) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABC_POLAR_EXTEND_LINEAR_PRE_LMUL THEN
    ASM_SMT_TAC[ABC_POLAR_OP_EXTENSION_EXTEND_LINEAR;
      ABC_POLAR_EXTEND_RENAME_IN];
    MATCH_MP_TAC ABC_POLAR_EXTEND_LINEAR_POST_LMUL THEN
    ASM_SIMP_TAC[ETA_AX; ABC_POLAR_OP_EXTENSION_EXTEND_LINEAR];
    ALL_TAC] THEN
  X_GEN_TAC `m:C->num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `monomial vO (m:C->num)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABC_POLAR_POLY_SUPPORT_MONOMIAL]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [monomial]) THEN
  SUBGOAL_THEN
   `tr_mv_polynomial_monomial k
      (\i. if i IN vI then (m:C->num) ((iota:A->C) i) else 0) (ring_1 k) IN
    ring_carrier(poly_ring (k:K ring) vI) /\
    tr_mv_polynomial_monomial k
      (\x. if x IN IMAGE (iota:A->C) vI then 0 else (m:C->num) x) (ring_1 k) IN
    ring_carrier(poly_ring (k:K ring) vO)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_MONO_IN; ABC_POLAR_EXTEND_MI_MONOMIAL;
                 ABC_POLAR_EXTEND_MO_MONOMIAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_POLAR_EXTEND_RENAME_MUL_MONO; ABC_POLAR_EXTEND_MONO] THEN
  SUBGOAL_THEN
   `(L:((A->num)->K)->((C->num)->K))
      (poly_mul k x
        (tr_mv_polynomial_monomial k
          (\i. if i IN vI then (m:C->num) ((iota:A->C) i) else 0) (ring_1 k))) =
    poly_mul k y
      (L (tr_mv_polynomial_monomial k
            (\i. if i IN vI then m (iota i) else 0) (ring_1 k)))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `abc_homogeneous_weight (wi:A->num)
                  (\i. if (i:A) IN vI then (m:C->num) ((iota:A->C) i) else 0)` THEN
    ASM_REWRITE_TAC[ABC_IS_WEIGHTED_HOMOGENEOUS_MONOMIAL] THEN
    MP_TAC(SPEC_ALL ABC_POLAR_EXTEND_WEIGHT_SPLIT) THEN
    ASM_SMT_TAC[abc_is_weighted_homogeneous];
    ASM_MESON_TAC[ABC_POLAR_DIGIT_POLY_MUL_ASSOC]]);;
