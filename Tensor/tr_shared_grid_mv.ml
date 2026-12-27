(* ========================================================================= *)
(* Multivariate Lagrange interpolation on a box grid with the same number    *)
(* of nodes on each axis: the fundamental polynomials                        *)
(* tr_grid_mv_l r s t z i (tensor products of the univariate Lagrange        *)
(* bases) and the interpolation formula (TR_GRID_MV_L_INTERP,                *)
(* TR_GRID_EVAL_MV_L_INTERP).                                                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The axes are a finite set s:V->bool of variables, the node labels a     *)
(*   finite set t:I->bool, n = CARD t; the nodes are z:V->I->A (z b          *)
(*   injective on t for b IN s) and a grid point is given by i:V->I with     *)
(*   i b IN t for b IN s. The sums over the grid points are sums over        *)
(*   cartesian_product s (\b. t).                                            *)
(* - The exponent vector of e:V->num is tr_grid_to_exp s e, equal to e on s  *)
(*   and to 0 elsewhere.                                                     *)
(* - tr_grid_mv_l r s t z i is defined by its coefficients: the product over *)
(*   the axes b of the Lagrange matrix entry at (m b, i b) for the           *)
(*   monomials m with support in s and exponents below n, and 0 for the      *)
(*   other monomials.                                                        *)
(* - That the degree of p in the variable b is below n is: every monomial m  *)
(*   in the support of p has m b < n.                                        *)
(* Priority: prioritize_num, multi-indices and degrees are natural numbers.  *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 26 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
needs "Tensor/tr_shared_grid_vandermonde.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_grid_to_exp = new_definition
 `tr_grid_to_exp (s:V->bool) (e:V->num) = \b. if b IN s then e b else 0`;;

let TR_GRID_TO_EXP_APPLY = prove
 (`!(s:V->bool) e b. b IN s ==> tr_grid_to_exp s e b = e b`,
  SIMP_TAC[tr_grid_to_exp]);;

let tr_grid_mv_l = new_definition
 `tr_grid_mv_l (r:A ring) (s:V->bool) (t:I->bool) (z:V->I->A) (i:V->I) =
        \m. if monomial_vars m SUBSET s /\ (!b. b IN s ==> m b < CARD t)
            then ring_product r s
                   (\b. tr_grid_lagrange r (CARD t) t (z b) (m b) (i b))
            else ring_0 r`;;

let TR_GRID_BOX_MONOMIALS = prove
 (`!(s:V->bool) n m.
        monomial_vars m SUBSET s /\ (!b. b IN s ==> m b < n)
        ==> m IN IMAGE (tr_grid_to_exp s)
                       (cartesian_product s (\b. {k | k < n}))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `RESTRICTION (s:V->bool) (m:V->num)` THEN
  ASM_SIMP_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION; IN_ELIM_THM;
               REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  REWRITE_TAC[tr_grid_to_exp; FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `b:V` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; monomial_vars; IN_ELIM_THM]) THEN
  ASM_MESON_TAC[]);;

let TR_GRID_TO_EXP_INJ = prove
 (`!(s:V->bool) n e e'.
        e IN cartesian_product s (\b. {k | k < n}) /\
        e' IN cartesian_product s (\b. {k | k < n}) /\
        tr_grid_to_exp s e = tr_grid_to_exp s e'
        ==> e = e'`,
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; REWRITE_RULE[IN] IN_EXTENSIONAL] THEN
  ASM_SMT_TAC[tr_grid_to_exp; FUN_EQ_THM; IN]);;

let TR_GRID_TO_EXP_MONOMIAL = prove
 (`!(s:V->bool) e.
        monomial_vars (tr_grid_to_exp s e) SUBSET s /\
        (FINITE s ==> FINITE(monomial_vars (tr_grid_to_exp s e)))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `monomial_vars (tr_grid_to_exp (s:V->bool) e) SUBSET s`
   (fun th -> REWRITE_TAC[th] THEN MESON_TAC[th; FINITE_SUBSET]) THEN
  REWRITE_TAC[SUBSET; monomial_vars; tr_grid_to_exp; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let TR_GRID_MV_L_SUPPORT_BOX = prove
 (`!(r:A ring) (s:V->bool) (t:I->bool) z i.
        {m | ~(tr_grid_mv_l r s t z i m = ring_0 r)} SUBSET
        IMAGE (tr_grid_to_exp s) (cartesian_product s (\b. {k | k < CARD t}))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; tr_grid_mv_l] THEN
  ASM_SMT_TAC[TR_GRID_BOX_MONOMIALS]);;

let TR_GRID_MV_L_IN_POLY_RING = prove
 (`!(r:A ring) (s:V->bool) (t:I->bool) z i.
        FINITE s ==> tr_grid_mv_l r s t z i IN ring_carrier(poly_ring r s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_grid_mv_l; RING_PRODUCT; RING_0];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (tr_grid_to_exp (s:V->bool))
                  (cartesian_product s (\b. {k | k < CARD(t:I->bool)}))` THEN
    ASM_SMT_TAC[TR_GRID_MV_L_SUPPORT_BOX; FINITE_IMAGE; FINITE_CARTESIAN_PRODUCT_FINITE;
      FINITE_NUMSEG_LT];
    ASM_SMT_TAC[monomial; tr_grid_mv_l; FINITE_SUBSET]]);;

let TR_GRID_EVAL_BOX = prove
 (`!(r:A ring) (s:V->bool) n p x.
        FINITE s /\ p IN ring_carrier(poly_ring r s) /\
        (!m b. ~(p m = ring_0 r) /\ b IN s ==> m b < n)
        ==> poly_evaluate r p x =
            ring_sum r (cartesian_product s (\b. {k | k < n}))
              (\e. ring_mul r (p (tr_grid_to_exp s e))
                     (ring_product r s (\b. ring_pow r (x b) (e b))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_evaluate] THEN
  MP_TAC(ISPECL [`IMAGE (tr_grid_to_exp (s:V->bool))
                        (cartesian_product s (\b. {k | k < n}))`;
                 `r:A ring`; `r:A ring`; `I:A->A`; `p:(V->num)->A`;
                 `x:V->A`] POLY_EXTEND_SUPERSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_I; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_GRID_BOX_MONOMIALS THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(poly_ring r s)` THEN
    REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM; monomial] THEN
    ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL [MESON_TAC[TR_GRID_TO_EXP_INJ]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `e:V->num` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM; I_THM] THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_product r (s:V->bool)
      (\b. ring_pow r ((x:V->A) b) (tr_grid_to_exp s e b))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_PRODUCT_SUPERSET THEN
    ASM_SIMP_TAC[TR_GRID_TO_EXP_MONOMIAL; monomial_vars; IN_ELIM_THM; ring_pow];
    MATCH_MP_TAC RING_PRODUCT_EQ THEN SIMP_TAC[TR_GRID_TO_EXP_APPLY]]);;

let TR_GRID_LAGRANGE_IN_CARRIER = prove
 (`!(r:A ring) n (t:I->bool) z j i.
        j < n /\ i IN t ==> tr_grid_lagrange r n t z j i IN ring_carrier r`,
  ASM_SMT_TAC[TR_GRID_LAGRANGE_APPLY; COEFF_IN_CARRIER; TR_GRID_POLY_RING_POWERSERIES;
    tr_grid_lagrange_basis; RING_PRODUCT]);;

let TR_GRID_LAGRANGE_VANDER_ENTRY = prove
 (`!(r:A ring) (t:I->bool) z j j'.
        field r /\ FINITE t /\ (!i. i IN t ==> z i IN ring_carrier r) /\
        (!i i'. i IN t /\ i' IN t /\ z i = z i' ==> i = i') /\
        j < CARD t /\ j' < CARD t
        ==> ring_sum r t
              (\l. ring_mul r (ring_pow r (z l) j')
                              (tr_grid_lagrange r (CARD t) t z j l)) =
            if j = j' then ring_1 r else ring_0 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `CARD(t:I->bool)`; `t:I->bool`; `z:I->A`]
    TR_GRID_LAGRANGE_MUL_VANDER_OF_LE) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(MP_TAC o C AP_THM `j':num` o C AP_THM `j:num`) THEN
  ASM_SMT_TAC[RMATRIX_MUL_COMPONENT; RMATRIX_1_COMPONENT; RING_SUM_EQ;
    TR_GRID_VANDER_APPLY; RING_MUL_SYM; RING_POW; TR_GRID_LAGRANGE_IN_CARRIER]);;

let TR_GRID_PRODUCT_DELTA = prove
 (`!(r:A ring) (s:V->bool) (m:V->num) e.
        FINITE s
        ==> ring_product r s (\b. if m b = e b then ring_1 r else ring_0 r) =
            if !b. b IN s ==> m b = e b then ring_1 r else ring_0 r`,
  ASM_SMT_TAC[RING_PRODUCT_EQ_1; RING_PRODUCT_ZERO]);;

let TR_GRID_SUM_SWAP_MUL = prove
 (`!(r:A ring) (u:K->bool) (w:L->bool) a f g.
        FINITE u /\ FINITE w /\
        (!e. e IN w ==> a e IN ring_carrier r) /\
        (!i e. i IN u /\ e IN w ==> f i e IN ring_carrier r) /\
        (!i. i IN u ==> g i IN ring_carrier r)
        ==> ring_sum r u
              (\i. ring_mul r (ring_sum r w (\e. ring_mul r (a e) (f i e)))
                              (g i)) =
            ring_sum r w
              (\e. ring_mul r (a e)
                     (ring_sum r u (\i. ring_mul r (f i e) (g i))))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (u:K->bool)
      (\i. ring_sum r (w:L->bool)
             (\e. ring_mul r (ring_mul r (a e) (f i e)) (g i:A)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_SUM_RMUL; RING_MUL];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[RING_MUL; RING_SUM_EQ; RING_MUL_ASSOC; RING_SUM_LMUL]);;

let TR_GRID_INTERP_INNER = prove
 (`!(r:A ring) (s:V->bool) (t:I->bool) z (m:V->num) e.
        field r /\ FINITE s /\ FINITE t /\
        (!b. b IN s ==> !l. l IN t ==> z b l IN ring_carrier r) /\
        (!b. b IN s ==> !l l'. l IN t /\ l' IN t /\ z b l = z b l' ==> l = l') /\
        (!b. b IN s ==> m b < CARD t /\ e b < CARD t)
        ==> ring_sum r (cartesian_product s (\b. t))
              (\i. ring_mul r
                     (ring_product r s (\b. ring_pow r (z b (i b)) (e b)))
                     (ring_product r s
                        (\b. tr_grid_lagrange r (CARD t) t (z b) (m b) (i b)))) =
            if !b. b IN s ==> m b = e b then ring_1 r else ring_0 r`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (cartesian_product (s:V->bool) (\b. (t:I->bool)))
      (\i. ring_product r s
             (\b. ring_mul r (ring_pow r ((z:V->I->A) b (i b)) ((e:V->num) b))
                    (tr_grid_lagrange r (CARD t) t (z b) ((m:V->num) b) (i b))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; IN_CARTESIAN_PRODUCT; RING_PRODUCT_MUL; RING_POW;
     TR_GRID_LAGRANGE_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `\b:V. (t:I->bool)`;
                 `\(b:V) (l:I). ring_mul r (ring_pow r ((z:V->I->A) b l) ((e:V->num) b))
                    (tr_grid_lagrange r (CARD(t:I->bool)) t (z b) ((m:V->num) b) l)`]
    RING_SUM_PRODUCT_CARTESIAN_PRODUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; TR_GRID_LAGRANGE_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_product (r:A ring) (s:V->bool)
      (\b. if (m:V->num) b = (e:V->num) b then ring_1 r else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SMT_TAC[TR_GRID_LAGRANGE_VANDER_ENTRY];
    MATCH_MP_TAC TR_GRID_PRODUCT_DELTA THEN ASM_REWRITE_TAC[]]);;

let TR_GRID_MV_L_INTERP = prove
 (`!(r:A ring) (s:V->bool) (t:I->bool) z p.
        field r /\ FINITE s /\ FINITE t /\
        (!b. b IN s ==> !l. l IN t ==> z b l IN ring_carrier r) /\
        (!b. b IN s ==> !l l'. l IN t /\ l' IN t /\ z b l = z b l' ==> l = l') /\
        p IN ring_carrier(poly_ring r s) /\
        (!m b. ~(p m = ring_0 r) /\ b IN s ==> m b < CARD t)
        ==> ring_sum (poly_ring r s) (cartesian_product s (\b. t))
              (\i. poly_mul r (poly_const r (poly_evaluate r p (\b. z b (i b))))
                              (tr_grid_mv_l r s t z i)) =
            p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(cartesian_product (s:V->bool) (\b. (t:I->bool))) /\
    FINITE(cartesian_product s (\b. {k | k < CARD t})) /\
    !m. (p:(V->num)->A) m IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; FINITE_NUMSEG_LT] THEN
    UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(poly_ring r s)` THEN
    SIMP_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. tr_grid_mv_l r s t (z:V->I->A) (i:V->I) IN
                    ring_carrier(poly_ring r s)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[TR_GRID_MV_L_IN_POLY_RING]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_SUM o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_GRID_POLY_RING_OPS; POLY_CONST; POLY_EVALUATE];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (cartesian_product (s:V->bool) (\b. (t:I->bool)))
      (\i. ring_mul r (poly_evaluate r p (\b. (z:V->I->A) b (i b)))
                      (tr_grid_mv_l r s t z i (m:V->num)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY; POLY_EVALUATE];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `monomial_vars (m:V->num) SUBSET s /\
    (!b. b IN s ==> m b < CARD(t:I->bool))`
  THENL
   [ALL_TAC;
    TRANS_TAC EQ_TRANS `ring_0 r:A` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[tr_grid_mv_l; RING_MUL_RZERO; POLY_EVALUATE; RING_SUM_0];
      CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (TAUT `~p ==> (~q ==> p) ==> q`)) THEN
      DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(poly_ring r s)` THEN
      REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM; monomial] THEN
      ASM_SMT_TAC[]]] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (cartesian_product (s:V->bool) (\b. (t:I->bool)))
      (\i. ring_mul r
             (ring_sum r (cartesian_product s (\b. {k | k < CARD t}))
                (\e. ring_mul r (p (tr_grid_to_exp s e))
                       (ring_product r s
                          (\b. ring_pow r ((z:V->I->A) b (i b)) (e b)))))
             (ring_product r s
                (\b. tr_grid_lagrange r (CARD t) t (z b) ((m:V->num) b) (i b))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[TR_GRID_EVAL_BOX; tr_grid_mv_l];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_GRID_SUM_SWAP_MUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_PRODUCT]; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (cartesian_product (s:V->bool) (\b. {k | k < CARD(t:I->bool)}))
      (\e. if e = RESTRICTION s (m:V->num)
           then p (tr_grid_to_exp s (RESTRICTION s m)) else ring_0 r:A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `e:V->num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) TR_GRID_INTERP_INNER o
      rand o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `(!b. b IN s ==> (m:V->num) b = e b) <=> e = RESTRICTION s m`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(e:V->num) IN cartesian_product s (\b. {k | k < CARD(t:I->bool)})` THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; REWRITE_RULE[IN] IN_EXTENSIONAL] THEN
      ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION; IN];
      ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_SUM_DELTA] THEN
  SUBGOAL_THEN `tr_grid_to_exp (s:V->bool) (RESTRICTION s m) = m`
  SUBST1_TAC THENL
   [REWRITE_TAC[tr_grid_to_exp; RESTRICTION; FUN_EQ_THM] THEN
    X_GEN_TAC `b:V` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `monomial_vars (m:V->num) SUBSET s` THEN
    REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION; IN;
    RESTRICTION_IN_EXTENSIONAL]);;

let TR_GRID_EVAL_CMUL = prove
 (`!(r:A ring) (s:V->bool) a q x.
        (!b. b IN s ==> x b IN ring_carrier r) /\ a IN ring_carrier r /\
        q IN ring_carrier(poly_ring r s)
        ==> poly_evaluate r (poly_mul r (poly_const r a) q) x =
            ring_mul r a (poly_evaluate r q x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_POLY_EVALUATE) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_SMT_TAC[POLY_CONST; TR_GRID_POLY_RING_OPS_EQ; POLY_EVALUATE_CONST]);;

let TR_GRID_EVAL_MV_L_INTERP = prove
 (`!(r:A ring) (s:V->bool) (t:I->bool) z p x.
        field r /\ FINITE s /\ FINITE t /\
        (!b. b IN s ==> !l. l IN t ==> z b l IN ring_carrier r) /\
        (!b. b IN s ==> !l l'. l IN t /\ l' IN t /\ z b l = z b l' ==> l = l') /\
        p IN ring_carrier(poly_ring r s) /\
        (!m b. ~(p m = ring_0 r) /\ b IN s ==> m b < CARD t) /\
        (!b. b IN s ==> x b IN ring_carrier r)
        ==> ring_sum r (cartesian_product s (\b. t))
              (\i. ring_mul r (poly_evaluate r p (\b. z b (i b)))
                              (poly_evaluate r (tr_grid_mv_l r s t z i) x)) =
            poly_evaluate r p x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_GRID_MV_L_INTERP) THEN
  ASM_SMT_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; POLY_EVALUATE_RING_SUM;
    TR_GRID_POLY_RING_OPS; POLY_CONST; POLY_EVALUATE; TR_GRID_MV_L_IN_POLY_RING;
    RING_SUM_EQ; TR_GRID_EVAL_CMUL]);;
