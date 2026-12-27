(* ========================================================================= *)
(* Hasse derivatives of multivariate polynomials over a commutative ring:    *)
(* multi-index binomial coefficients (tr_finsupp_choose), the Hasse          *)
(* derivative tr_mv_polynomial_hasse r k (the coefficient of Y^k in          *)
(* p(X + Y)), the multivariate Taylor formula                                *)
(* (TR_MV_POLYNOMIAL_EVAL_ADD_VARS), and translation of the variables by a   *)
(* constant vector (tr_mv_polynomial_translate) with its coefficients        *)
(* (TR_MV_POLYNOMIAL_COEFF_TRANSLATE).                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Polynomials as in Tensor/tr_shared_mv_polynomial_coefficient.ml; the    *)
(*   variable type is V, and statements about all polynomials use            *)
(*   ring_polynomial r p (that is, p IN ring_carrier(poly_ring r (:V))). A   *)
(*   multi-index has finite support: the statements assume                   *)
(*   FINITE(monomial_vars k) where that matters. k <= n is                   *)
(*   monomial_divides k n, n + k is monomial_mul n k, n - k is               *)
(*   monomial_div n k, the multi-index equal to m at i and 0 elsewhere is    *)
(*   written out as a function, the degree of a multi-index is               *)
(*   monomial_deg, a natural number cast into the ring is ring_of_num r,     *)
(*   and a natural multiple is the product with it.                          *)
(* - tr_finsupp_choose n k is the product of binom over the support of k.    *)
(* - tr_mv_polynomial_hasse r k p is defined by its coefficients             *)
(*   (TR_MV_POLYNOMIAL_COEFF_HASSE): at n it is tr_finsupp_choose (n + k) k  *)
(*   times p (n + k). The Taylor formula TR_MV_POLYNOMIAL_EVAL_ADD_VARS is   *)
(*   stated for the evaluation poly_evaluate, as a sum over the set of k     *)
(*   with tr_mv_polynomial_hasse r k p nonzero.                              *)
(* - tr_mv_polynomial_translate r a p is the evaluation of p at the          *)
(*   polynomials poly_const r (a i) + poly_var r i, with poly_extend; it is  *)
(*   a ring homomorphism of each poly_ring r s                               *)
(*   (TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM).                              *)
(* Priority: prioritize_num, binomial coefficients and multi-indices.        *)
(* ========================================================================= *)
(* Pruned for this repository: 49 of the 64 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/binomial.ml";;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Multi-index binomial coefficients.                                        *)
(* ------------------------------------------------------------------------- *)

let tr_finsupp_choose = new_definition
 `tr_finsupp_choose (n:V->num) (k:V->num) =
        nproduct (monomial_vars k) (\i. binom(n i,k i))`;;

let TR_FINSUPP_CHOOSE_OF_SUPPORT_SUBSET = prove
 (`!(n:V->num) k s.
        FINITE s /\ monomial_vars k SUBSET s
        ==> tr_finsupp_choose n k = nproduct s (\i. binom(n i,k i))`,
  REWRITE_TAC[tr_finsupp_choose] THEN REPEAT STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC NPRODUCT_SUPERSET THEN
  ASM_REWRITE_TAC[monomial_vars; IN_ELIM_THM] THEN SIMP_TAC[binom]);;

let TR_FINSUPP_CHOOSE_ZERO_RIGHT = prove
 (`!n:V->num. tr_finsupp_choose n monomial_1 = 1`,
  REWRITE_TAC[tr_finsupp_choose; MONOMIAL_VARS_1; NPRODUCT_CLAUSES]);;

let TR_FINSUPP_CHOOSE_NE_ZERO_IFF = prove
 (`!(n:V->num) k.
        FINITE(monomial_vars k)
        ==> (~(tr_finsupp_choose n k = 0) <=> monomial_divides k n)`,
  SIMP_TAC[tr_finsupp_choose; NPRODUCT_EQ_0; BINOM_EQ_0; monomial_divides;
           monomial_vars; IN_ELIM_THM; NOT_EXISTS_THM] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN ARITH_TAC);;

let TR_FINSUPP_CHOOSE_EQ_ZERO_IFF = prove
 (`!(n:V->num) k.
        FINITE(monomial_vars k)
        ==> (tr_finsupp_choose n k = 0 <=> ~(monomial_divides k n))`,
  SIMP_TAC[GSYM TR_FINSUPP_CHOOSE_NE_ZERO_IFF]);;

let TR_FINSUPP_CHOOSE_ADD_SINGLE = prove
 (`!(n:V->num) k i.
        FINITE(monomial_vars k)
        ==> tr_finsupp_choose (monomial_mul n (monomial_var i)) k =
            tr_finsupp_choose n k +
            (if k i = 0 then 0
             else tr_finsupp_choose n (monomial_div k (monomial_var i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?t. FINITE (t:V->bool) /\ ~((i:V) IN t) /\
        monomial_vars (k:V->num) SUBSET i INSERT t /\
        monomial_vars (monomial_div k (monomial_var i)) SUBSET i INSERT t`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `monomial_vars (k:V->num) DELETE i` THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN
    REWRITE_TAC[SUBSET; IN_INSERT; IN_DELETE; monomial_vars; IN_ELIM_THM;
                monomial_div; monomial_var] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE((i:V) INSERT t)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_FINSUPP_CHOOSE_OF_SUPPORT_SUBSET] THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES] THEN
  SUBGOAL_THEN
   `nproduct t (\j. binom(monomial_mul n (monomial_var i) j,(k:V->num) j)) =
    nproduct t (\j. binom((n:V->num) j,k j)) /\
    nproduct t (\j. binom((n:V->num) j,monomial_div k (monomial_var i) j)) =
    nproduct t (\j. binom(n j,k j))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC NPRODUCT_EQ THEN X_GEN_TAC `j:V` THEN
    DISCH_TAC THEN
    (SUBGOAL_THEN `~(j:V = i)` ASSUME_TAC THENL
      [ASM_MESON_TAC[]; ALL_TAC]) THEN
    ASM_REWRITE_TAC[monomial_mul; monomial_div; monomial_var; ADD_CLAUSES;
                    SUB_0];
    ALL_TAC] THEN
  REWRITE_TAC[monomial_mul; monomial_div; monomial_var] THEN
  ASM_SMT_TAC[binom]);;

(* ------------------------------------------------------------------------- *)
(* Hasse derivatives.                                                        *)
(* ------------------------------------------------------------------------- *)

let tr_mv_polynomial_hasse = new_definition
 `tr_mv_polynomial_hasse (r:A ring) (k:V->num) (p:(V->num)->A) =
        \n. ring_mul r
              (ring_of_num r (tr_finsupp_choose (monomial_mul n k) k))
              (p (monomial_mul n k))`;;

let TR_MV_POLYNOMIAL_COEFF_HASSE = prove
 (`!(r:A ring) (k:V->num) p n.
        tr_mv_polynomial_hasse r k p n =
        ring_mul r (ring_of_num r (tr_finsupp_choose (monomial_mul n k) k))
                   (p (monomial_mul n k))`,
  REWRITE_TAC[tr_mv_polynomial_hasse]);;

let TR_MV_POLYNOMIAL_HASSE_IN_POLY_RING = prove
 (`!(r:A ring) (s:V->bool) k p.
        p IN ring_carrier(poly_ring r s)
        ==> tr_mv_polynomial_hasse r k p IN ring_carrier(poly_ring r s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[tr_mv_polynomial_hasse] THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{n | monomial_mul n k IN {m | ~((p:(V->num)->A) m = ring_0 r)}}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE_INJ THEN ASM_REWRITE_TAC[MONOMIAL_MUL_RCANCEL];
      ASM_SMT_TAC[RING_MUL_RZERO; RING_OF_NUM]];
    ASM_SMT_TAC[monomial; MONOMIAL_VARS_MUL; FINITE_UNION; RING_MUL_RZERO; RING_OF_NUM]]);;

let TR_MV_HASSE_MUL_EQ_DIV = prove
 (`!(m:V->num) k n.
        monomial_divides k n
        ==> (monomial_mul m k = n <=> m = monomial_div n k)`,
  REWRITE_TAC[monomial_divides; FUN_EQ_THM; monomial_mul; monomial_div] THEN
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `x:V` THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:V`)) THEN ARITH_TAC);;

let TR_MV_POLYNOMIAL_HASSE_MONOMIAL = prove
 (`!(r:A ring) (k:V->num) n a.
        a IN ring_carrier r /\
        FINITE(monomial_vars n) /\ FINITE(monomial_vars k)
        ==> tr_mv_polynomial_hasse r k (tr_mv_polynomial_monomial r n a) =
            tr_mv_polynomial_monomial r (monomial_div n k)
              (ring_mul r (ring_of_num r (tr_finsupp_choose n k)) a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  REWRITE_TAC[tr_mv_polynomial_hasse; tr_mv_polynomial_monomial] THEN
  ASM_SMT_TAC[TR_MV_HASSE_MUL_EQ_DIV; RING_MUL_RZERO; RING_OF_NUM;
    TR_FINSUPP_CHOOSE_EQ_ZERO_IFF; RING_OF_NUM_0;
    RING_MUL_LZERO]);;

let TR_MV_POLYNOMIAL_HASSE_ZERO_APPLY = prove
 (`!(r:A ring) (p:(V->num)->A).
        ring_polynomial r p ==> tr_mv_polynomial_hasse r monomial_1 p = p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; tr_mv_polynomial_hasse] THEN
  REWRITE_TAC[MONOMIAL_MUL_RID; TR_FINSUPP_CHOOSE_ZERO_RIGHT; RING_OF_NUM_1] THEN
  GEN_TAC THEN MATCH_MP_TAC RING_MUL_LID THEN
  ASM_SMT_TAC[ring_polynomial; ring_powerseries]);;

let TR_MV_POLYNOMIAL_HASSE_C = prove
 (`!(r:A ring) (k:V->num) a.
        a IN ring_carrier r
        ==> tr_mv_polynomial_hasse r k (poly_const r a) =
            if k = monomial_1 then poly_const r a else poly_0 r`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[TR_MV_POLYNOMIAL_HASSE_ZERO_APPLY; RING_POLYNOMIAL_CONST];
    REWRITE_TAC[tr_mv_polynomial_hasse; poly_const; MONOMIAL_MUL_EQ_1] THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; POLY_0] THEN GEN_TAC THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN REWRITE_TAC[RING_OF_NUM]]);;

let TR_MV_HASSE_ADD = prove
 (`!(r:A ring) (k:V->num) p q.
        ring_powerseries r p /\ ring_powerseries r q
        ==> tr_mv_polynomial_hasse r k (poly_add r p q) =
            poly_add r (tr_mv_polynomial_hasse r k p)
                       (tr_mv_polynomial_hasse r k q)`,
  REWRITE_TAC[ring_powerseries] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; tr_mv_polynomial_hasse; poly_add] THEN
  GEN_TAC THEN MATCH_MP_TAC RING_ADD_LDISTRIB THEN
  ASM_REWRITE_TAC[RING_OF_NUM]);;

let TR_MV_HASSE_RING_LEMMA = prove
 (`!(r:A ring) a c x.
        a IN ring_carrier r /\ c IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_mul r a (ring_mul r c x) = ring_mul r c (ring_mul r a x)`,
  RING_TAC);;

let TR_MV_HASSE_CMUL = prove
 (`!(r:A ring) (k:V->num) c p.
        c IN ring_carrier r /\ ring_polynomial r p
        ==> tr_mv_polynomial_hasse r k (poly_mul r (poly_const r c) p) =
            poly_mul r (poly_const r c) (tr_mv_polynomial_hasse r k p)`,
  ASM_SMT_TAC[RING_POLYNOMIAL; TR_MV_POLYNOMIAL_HASSE_IN_POLY_RING; POLY_MUL_CONST;
    FUN_EQ_THM; tr_mv_polynomial_hasse; TR_MV_HASSE_RING_LEMMA; RING_OF_NUM;
    ring_polynomial; ring_powerseries]);;

let TR_MV_HASSE_MON1 = prove
 (`!(n:V->num) k i.
        ~(n i = 0)
        ==> monomial_div (monomial_mul n k) (monomial_var i) =
            monomial_mul (monomial_div n (monomial_var i)) k`,
  REWRITE_TAC[FUN_EQ_THM; monomial_mul; monomial_div; monomial_var] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let TR_MV_HASSE_MON2 = prove
 (`!(n:V->num) k i.
        ~(k i = 0)
        ==> monomial_div (monomial_mul n k) (monomial_var i) =
            monomial_mul n (monomial_div k (monomial_var i))`,
  REWRITE_TAC[FUN_EQ_THM; monomial_mul; monomial_div; monomial_var] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let TR_MV_HASSE_MON3 = prove
 (`!(m:V->num) i.
        ~(m i = 0)
        ==> monomial_mul (monomial_div m (monomial_var i)) (monomial_var i) = m`,
  REWRITE_TAC[FUN_EQ_THM; monomial_mul; monomial_div; monomial_var] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let TR_MV_HASSE_CHOOSE_STEP = prove
 (`!(n:V->num) k i.
        FINITE(monomial_vars k) /\ ~(monomial_mul n k i = 0)
        ==> tr_finsupp_choose (monomial_mul n k) k =
            tr_finsupp_choose (monomial_div (monomial_mul n k) (monomial_var i)) k +
            (if k i = 0 then 0
             else tr_finsupp_choose
                    (monomial_div (monomial_mul n k) (monomial_var i))
                    (monomial_div k (monomial_var i)))`,
  ASM_SMT_TAC[TR_MV_HASSE_MON3; TR_FINSUPP_CHOOSE_ADD_SINGLE]);;

let TR_MV_HASSE_X_MUL = prove
 (`!(r:A ring) (k:V->num) i p.
        ring_polynomial r p /\ FINITE(monomial_vars k)
        ==> tr_mv_polynomial_hasse r k (poly_mul r (poly_var r i) p) =
            poly_add r (poly_mul r (poly_var r i) (tr_mv_polynomial_hasse r k p))
                       (if k i = 0 then poly_0 r
                        else tr_mv_polynomial_hasse r
                               (monomial_div k (monomial_var i)) p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(p:(V->num)->A) IN ring_carrier(poly_ring r (:V)) /\
                tr_mv_polynomial_hasse (r:A ring) (k:V->num) p IN
                ring_carrier(poly_ring r (:V))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POLYNOMIAL; TR_MV_POLYNOMIAL_HASSE_IN_POLY_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. (p:(V->num)->A) m IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries]; ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:V->num` THEN
  REWRITE_TAC[poly_add] THEN
  GEN_REWRITE_TAC LAND_CONV [TR_MV_POLYNOMIAL_COEFF_HASSE] THEN
  ASM_SIMP_TAC[TR_MV_POLYNOMIAL_COEFF_X_MUL_APPLY] THEN
  SUBGOAL_THEN `monomial_mul (n:V->num) k i = n i + k i` SUBST1_TAC THENL
   [REWRITE_TAC[monomial_mul]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_MV_HASSE_CHOOSE_STEP) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[monomial_mul] THEN
  REWRITE_TAC[GSYM monomial_mul] THEN
  ASM_CASES_TAC `(n:V->num) i = 0` THEN ASM_CASES_TAC `(k:V->num) i = 0` THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; POLY_0; ADD_EQ_0] THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM; RING_ADD_LZERO; RING_0];
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; TR_MV_POLYNOMIAL_COEFF_HASSE; RING_MUL;
                 RING_OF_NUM; TR_MV_HASSE_MON2] THEN
    SUBGOAL_THEN
     `tr_finsupp_choose (monomial_mul n (monomial_div k (monomial_var i)))
                        (k:V->num) = 0`
     (fun th -> REWRITE_TAC[th; ADD_CLAUSES]) THEN
    ASM_SIMP_TAC[TR_FINSUPP_CHOOSE_EQ_ZERO_IFF] THEN
    REWRITE_TAC[monomial_divides; NOT_FORALL_THM; NOT_LE] THEN
    EXISTS_TAC `i:V` THEN
    ASM_REWRITE_TAC[monomial_mul; monomial_div; monomial_var] THEN
    ASM_ARITH_TAC;
    ASM_SMT_TAC[RING_ADD_RZERO; TR_MV_POLYNOMIAL_COEFF_HASSE; RING_MUL; RING_OF_NUM;
      TR_MV_HASSE_MON1];
    ASM_SMT_TAC[TR_MV_POLYNOMIAL_COEFF_HASSE; TR_MV_HASSE_MON1; TR_MV_HASSE_MON2;
      RING_OF_NUM_ADD; RING_ADD_RDISTRIB; RING_OF_NUM]]);;

let TR_MV_HASSE_POLY_RING_OPS = prove
 (`!(r:A ring) (s:V->bool).
        ring_0(poly_ring r s) = poly_0 r /\
        ring_1(poly_ring r s) = poly_1 r /\
        ring_neg(poly_ring r s) = poly_neg r /\
        ring_add(poly_ring r s) = poly_add r /\
        ring_sub(poly_ring r s) = poly_sub r /\
        ring_mul(poly_ring r s) = poly_mul r`,
  REWRITE_TAC[POLY_RING_CLAUSES]);;

let TR_MV_HASSE_POLY_INDUCT = prove
 (`!(r:A ring) P.
        (!c. c IN ring_carrier r ==> P (poly_const r c)) /\
        (!p q. p IN ring_carrier(poly_ring r (:V)) /\
               q IN ring_carrier(poly_ring r (:V)) /\ P p /\ P q
               ==> P (poly_add r p q)) /\
        (!c p. c IN ring_carrier r /\ p IN ring_carrier(poly_ring r (:V)) /\ P p
               ==> P (poly_mul r (poly_const r c) p)) /\
        (!i p. p IN ring_carrier(poly_ring r (:V)) /\ P p
               ==> P (poly_mul r (poly_var r i) p))
        ==> !p:(V->num)->A. p IN ring_carrier(poly_ring r (:V)) ==> P p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p:(V->num)->A.
        p IN ring_carrier(poly_ring r (:V))
        ==> !q. q IN ring_carrier(poly_ring r (:V)) /\ P q
                ==> P (poly_mul r p q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN
    REWRITE_TAC[TR_MV_HASSE_POLY_RING_OPS] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`p1:(V->num)->A`; `p2:(V->num)->A`] THEN
      STRIP_TAC THEN X_GEN_TAC `q:(V->num)->A` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`poly_ring (r:A ring) (:V)`; `p1:(V->num)->A`;
                     `p2:(V->num)->A`; `q:(V->num)->A`] RING_ADD_RDISTRIB) THEN
      ASM_REWRITE_TAC[TR_MV_HASSE_POLY_RING_OPS] THEN
      DISCH_THEN SUBST1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`poly_ring (r:A ring) (:V)`] RING_MUL) THEN
      ASM_SIMP_TAC[TR_MV_HASSE_POLY_RING_OPS];
      MAP_EVERY X_GEN_TAC [`p1:(V->num)->A`; `p2:(V->num)->A`] THEN
      STRIP_TAC THEN X_GEN_TAC `q:(V->num)->A` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`poly_ring (r:A ring) (:V)`; `p1:(V->num)->A`;
                     `p2:(V->num)->A`; `q:(V->num)->A`] RING_MUL_ASSOC) THEN
      ASM_SMT_TAC[RING_MUL; TR_MV_HASSE_POLY_RING_OPS]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_MUL_RID; TR_MV_HASSE_POLY_RING_OPS; poly_1; RING_1]);;

let TR_MV_HASSE_SHIFT_IN_POLY_RING = prove
 (`!(r:A ring) (s:V->bool) c i.
        c IN ring_carrier r /\ i IN s
        ==> poly_add r (poly_const r c) (poly_var r i) IN ring_carrier(poly_ring r s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (s:V->bool)`; `poly_const r (c:A):(V->num)->A`;
                 `poly_var r (i:V):(V->num)->A`] RING_ADD) THEN
  ASM_REWRITE_TAC[TR_MV_HASSE_POLY_RING_OPS; POLY_CONST; POLY_VAR]);;

let TR_MV_HASSE_TR_HOM = prove
 (`!(r:A ring) (a:V->A).
        (!i. a i IN ring_carrier r)
        ==> ring_homomorphism (poly_ring r (:V),poly_ring r (:V))
             (poly_extend (r,poly_ring r (:V)) (poly_const r)
                (\i. poly_add r (poly_const r (a i)) (poly_var r i)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; TR_MV_HASSE_SHIFT_IN_POLY_RING]);;

let TR_MV_HASSE_TR_C = prove
 (`!(r:A ring) (a:V->A) c.
        c IN ring_carrier r
        ==> poly_extend (r,poly_ring r (:V)) (poly_const r)
              (\i. poly_add r (poly_const r (a i)) (poly_var r i))
              (poly_const r c) = poly_const r c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_EXTEND_CONST THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST]);;

let TR_MV_HASSE_TR_X = prove
 (`!(r:A ring) (a:V->A) i.
        a i IN ring_carrier r
        ==> poly_extend (r,poly_ring r (:V)) (poly_const r)
              (\i. poly_add r (poly_const r (a i)) (poly_var r i))
              (poly_var r i) = poly_add r (poly_const r (a i)) (poly_var r i)`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_VAR o lhand o snd) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_MV_HASSE_SHIFT_IN_POLY_RING; IN_UNIV];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let TR_MV_HASSE_EVAL_MUL = prove
 (`!(r:A ring) (p:(V->num)->A) q x.
        (!i. x i IN ring_carrier r) /\
        p IN ring_carrier(poly_ring r (:V)) /\
        q IN ring_carrier(poly_ring r (:V))
        ==> poly_evaluate r (poly_mul r p q) x =
            ring_mul r (poly_evaluate r p x) (poly_evaluate r q x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(:V)`; `x:V->A`]
    RING_HOMOMORPHISM_POLY_EVALUATE) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; TR_MV_HASSE_POLY_RING_OPS]);;

let TR_MV_HASSE_COEFF_TR = prove
 (`!(r:A ring) (a:V->A).
        (!i. a i IN ring_carrier r)
        ==> !p. p IN ring_carrier(poly_ring r (:V))
                ==> !k. FINITE(monomial_vars k)
                        ==> poly_extend (r,poly_ring r (:V)) (poly_const r)
                              (\i. poly_add r (poly_const r (a i)) (poly_var r i))
                              p k =
                            poly_evaluate r (tr_mv_polynomial_hasse r k p) a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_MV_HASSE_TR_HOM) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:V->A`] TR_MV_HASSE_TR_X) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:V->A`] TR_MV_HASSE_TR_C) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `tt = poly_extend (r,poly_ring r (:V)) (poly_const r)
          (\i. poly_add r (poly_const r ((a:V->A) i)) (poly_var r i))` THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    MAP_EVERY (ASSUME_TAC o REWRITE_RULE[TR_MV_HASSE_POLY_RING_OPS] o C MATCH_MP th)
     [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL] THEN
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] th)))
      THEN
  MATCH_MP_TAC TR_MV_HASSE_POLY_INDUCT THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN X_GEN_TAC `k:V->num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_HASSE_C] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[POLY_EVALUATE_CONST; POLY_EVALUATE_0; poly_const];
    MAP_EVERY X_GEN_TAC [`p:(V->num)->A`; `q:(V->num)->A`] THEN STRIP_TAC THEN
    X_GEN_TAC `k:V->num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_COEFF_ADD_APPLY] THEN
    MP_TAC(SPEC_ALL TR_MV_HASSE_ADD) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_POLYNOMIAL; RING_POLYNOMIAL_IMP_POWERSERIES];
      DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC POLY_EVALUATE_ADD THEN
    ASM_SMT_TAC[RING_POLYNOMIAL; TR_MV_POLYNOMIAL_HASSE_IN_POLY_RING];
    MAP_EVERY X_GEN_TAC [`c:A`; `p:(V->num)->A`] THEN STRIP_TAC THEN
    X_GEN_TAC `k:V->num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(tt:((V->num)->A)->(V->num)->A) p IN ring_carrier(poly_ring r (:V))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_CONST; TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY; TR_MV_HASSE_CMUL;
                 RING_POLYNOMIAL; TR_MV_HASSE_EVAL_MUL;
                   TR_MV_POLYNOMIAL_HASSE_IN_POLY_RING;
                 POLY_EVALUATE_CONST];
    MAP_EVERY X_GEN_TAC [`i:V`; `p:(V->num)->A`] THEN STRIP_TAC THEN
    X_GEN_TAC `k:V->num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(tt:((V->num)->A)->(V->num)->A) p IN ring_carrier(poly_ring r (:V))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_VAR; IN_UNIV] THEN
    ABBREV_TAC `T0 = (tt:((V->num)->A)->(V->num)->A) p` THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (:V)`; `poly_const r ((a:V->A) i):(V->num)->A`;
                   `poly_var r (i:V):(V->num)->A`; `T0:(V->num)->A`] RING_ADD_RDISTRIB)
                     THEN
    ASM_REWRITE_TAC[TR_MV_HASSE_POLY_RING_OPS; POLY_CONST; POLY_VAR; IN_UNIV] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_COEFF_ADD_APPLY; TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY;
                 TR_MV_POLYNOMIAL_COEFF_X_MUL_APPLY] THEN
    MP_TAC(SPEC_ALL TR_MV_HASSE_X_MUL) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `FINITE(monomial_vars(monomial_div (k:V->num) (monomial_var i)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `monomial_vars(k:V->num)` THEN
      ASM_REWRITE_TAC[SUBSET; monomial_vars; monomial_div; IN_ELIM_THM] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!h:(V->num)->A. h IN ring_carrier(poly_ring r (:V))
          ==> poly_evaluate r (poly_mul r (poly_var r i) h) a =
              ring_mul r (a i) (poly_evaluate r h a)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_HASSE_EVAL_MUL o lhand o snd) THEN
      ASM_SIMP_TAC[POLY_VAR; IN_UNIV; POLY_EVALUATE_VAR];
      ALL_TAC] THEN
    ASM_CASES_TAC `(k:V->num) i = 0` THEN ASM_REWRITE_TAC[] THEN
    (W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVALUATE_ADD o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_0;
       RING_POLYNOMIAL; TR_MV_POLYNOMIAL_HASSE_IN_POLY_RING];
      DISCH_THEN SUBST1_TAC]) THEN
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_HASSE_IN_POLY_RING; POLY_EVALUATE_0]]);;

let TR_MV_HASSE_EVAL_TR = prove
 (`!(r:A ring) (a:V->A) b p.
        (!i. a i IN ring_carrier r) /\ (!i. b i IN ring_carrier r) /\
        p IN ring_carrier(poly_ring r (:V))
        ==> poly_evaluate r
              (poly_extend (r,poly_ring r (:V)) (poly_const r)
                 (\i. poly_add r (poly_const r (a i)) (poly_var r i)) p) b =
            poly_evaluate r p (\i. ring_add r (a i) (b i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:V)`; `r:A ring`;
                 `poly_const (r:A ring):A->(V->num)->A`; `(:V)`;
                 `\i. poly_add r (poly_const r ((a:V->A) i)) (poly_var r i)`;
                 `\q:(V->num)->A. poly_evaluate r q (b:V->A)`;
                 `p:(V->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; SUBSET; FORALL_IN_IMAGE;
                  IN_UNIV] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EVALUATE THEN ASM SET_TAC[];
      ASM_SIMP_TAC[TR_MV_HASSE_SHIFT_IN_POLY_RING; IN_UNIV]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[poly_evaluate] THEN MATCH_MP_TAC POLY_EXTEND_EQ THEN
  EXISTS_TAC `(:V)` THEN
  ASM_SIMP_TAC[o_THM; I_THM; GSYM poly_evaluate; POLY_EVALUATE_CONST;
               RING_ADD; POLY_EVALUATE_ADD; RING_POLYNOMIAL_CONST;
               RING_POLYNOMIAL_VAR; POLY_EVALUATE_VAR]);;

let TR_MV_HASSE_MAP_CONST = prove
 (`!(r:A ring) (k:V->num) f.
        (!m. f m IN ring_carrier r)
        ==> tr_mv_polynomial_hasse (poly_ring r (:V)) k (poly_const r o f) =
            poly_const r o tr_mv_polynomial_hasse r k f`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `m:V->num` THEN REWRITE_TAC[o_THM; tr_mv_polynomial_hasse] THEN
  REWRITE_TAC[RING_OF_NUM_POLY_RING; TR_MV_HASSE_POLY_RING_OPS] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC POLY_CONST_MUL THEN
  ASM_REWRITE_TAC[RING_OF_NUM]);;

let TR_MV_HASSE_EVAL_CONST_COEFFS = prove
 (`!(r:A ring) (g:(V->num)->A).
        g IN ring_carrier(poly_ring r (:V))
        ==> poly_evaluate (poly_ring r (:V)) (poly_const r o g) (poly_var r) = g`,
  ASM_SMT_TAC[poly_evaluate; POLY_EXTEND_COMPOSE_COEFFS; RING_HOMOMORPHISM_POLY_CONST;
    RING_HOMOMORPHISM_I; I_O_ID; POLY_EXTEND_ID]);;

let TR_MV_HASSE_CONST_COEFFS_IN = prove
 (`!(r:A ring) (f:(V->num)->A).
        f IN ring_carrier(poly_ring r (:V))
        ==> poly_const r o f IN ring_carrier(poly_ring (poly_ring r (:V)) (:V))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:V)`;
                 `poly_const (r:A ring):A->(V->num)->A`; `(:V)`]
    RING_HOMOMORPHISM_POLY_RINGS) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let TR_MV_HASSE_TR_GENERIC = prove
 (`!(r:A ring) f (k:V->num).
        f IN ring_carrier(poly_ring r (:V)) /\ FINITE(monomial_vars k)
        ==> poly_extend (poly_ring r (:V),poly_ring (poly_ring r (:V)) (:V))
              (poly_const (poly_ring r (:V)))
              (\i. poly_add (poly_ring r (:V))
                     (poly_const (poly_ring r (:V)) (poly_var r i))
                     (poly_var (poly_ring r (:V)) i))
              (poly_const r o f) k =
            tr_mv_polynomial_hasse r k f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (:V)`;
                 `poly_var (r:A ring):V->(V->num)->A`] TR_MV_HASSE_COEFF_TR) THEN
  REWRITE_TAC[POLY_VAR; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPEC `(poly_const (r:A ring):A->(V->num)->A) o (f:(V->num)->A)`) THEN
  ASM_SIMP_TAC[TR_MV_HASSE_CONST_COEFFS_IN] THEN
  DISCH_THEN(MP_TAC o SPEC `k:V->num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `!m. (f:(V->num)->A) m IN ring_carrier r` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[RING_CARRIER_POLY_RING; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_MV_HASSE_MAP_CONST; TR_MV_HASSE_EVAL_CONST_COEFFS;
    TR_MV_POLYNOMIAL_HASSE_IN_POLY_RING]);;

let TR_MV_HASSE_NONZERO_FINITE = prove
 (`!(r:A ring) (k:V->num) p.
        ring_polynomial r p /\ ~(tr_mv_polynomial_hasse r k p = poly_0 r)
        ==> FINITE(monomial_vars k)`,
  ASM_SMT_TAC[ring_polynomial; ring_powerseries; FUN_EQ_THM; POLY_0;
    tr_mv_polynomial_hasse; INFINITE; MONOMIAL_VARS_MUL; FINITE_UNION; RING_MUL_RZERO;
    RING_OF_NUM]);;

let TR_MV_POLYNOMIAL_EVAL_ADD_VARS = prove
 (`!(r:A ring) (p:(V->num)->A) a b.
        ring_polynomial r p /\
        (!i. a i IN ring_carrier r) /\ (!i. b i IN ring_carrier r)
        ==> poly_evaluate r p (\i. ring_add r (a i) (b i)) =
            ring_sum r {k | ~(tr_mv_polynomial_hasse r k p = poly_0 r)}
              (\k. ring_mul r (poly_evaluate r (tr_mv_polynomial_hasse r k p) a)
                     (ring_product r (monomial_vars k)
                        (\i. ring_pow r (b i) (k i))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(p:(V->num)->A) IN ring_carrier(poly_ring r (:V))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM TR_MV_HASSE_EVAL_TR] THEN
  MP_TAC(SPEC_ALL TR_MV_HASSE_COEFF_TR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p:(V->num)->A`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL TR_MV_HASSE_TR_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `p:(V->num)->A` o CONJUNCT1 o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`poly_extend (r,poly_ring r (:V)) (poly_const r)
              (\i. poly_add r (poly_const r ((a:V->A) i)) (poly_var r i))
              (p:(V->num)->A)`, `t:(V->num)->A`) THEN
  GEN_TAC THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [poly_evaluate] THEN
  GEN_REWRITE_TAC LAND_CONV [poly_extend] THEN REWRITE_TAC[I_THM] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ring_sum r {k | ~(tr_mv_polynomial_hasse r k p = poly_0 r)}
      (\m. ring_mul r ((t:(V->num)->A) m)
             (ring_product r (monomial_vars m)
                (\i. ring_pow r ((b:V->A) i) (m i))))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `m:V->num` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_CASES_TAC `FINITE(monomial_vars(m:V->num))` THENL
       [ASM_SIMP_TAC[POLY_EVALUATE_0];
        UNDISCH_TAC `(t:(V->num)->A) IN ring_carrier(poly_ring r (:V))` THEN
        REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM; monomial] THEN
        ASM_SMT_TAC[]];
      ASM_SMT_TAC[RING_MUL_LZERO; RING_PRODUCT]];
    ASM_SMT_TAC[RING_SUM_EQ; TR_MV_HASSE_NONZERO_FINITE]]);;

(* ------------------------------------------------------------------------- *)
(* Translation of the variables.                                             *)
(* ------------------------------------------------------------------------- *)

let tr_mv_polynomial_translate = new_definition
 `tr_mv_polynomial_translate (r:A ring) (a:V->A) p =
        poly_extend (r,poly_ring r (:V)) (poly_const r)
                    (\i. poly_add r (poly_const r (a i)) (poly_var r i)) p`;;

let TR_MV_POLYNOMIAL_TRANSLATE_X = prove
 (`!(r:A ring) (a:V->A) i.
        a i IN ring_carrier r
        ==> tr_mv_polynomial_translate r a (poly_var r i) =
            poly_add r (poly_const r (a i)) (poly_var r i)`,
  SIMP_TAC[tr_mv_polynomial_translate; TR_MV_HASSE_TR_X]);;

let TR_MV_POLYNOMIAL_TRANSLATE_C = prove
 (`!(r:A ring) (a:V->A) c.
        c IN ring_carrier r
        ==> tr_mv_polynomial_translate r a (poly_const r c) = poly_const r c`,
  SIMP_TAC[tr_mv_polynomial_translate; TR_MV_HASSE_TR_C]);;

let TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM = prove
 (`!(r:A ring) (s:V->bool) a.
        (!i. a i IN ring_carrier r)
        ==> ring_homomorphism (poly_ring r s,poly_ring r s)
                              (tr_mv_polynomial_translate r a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_MV_HASSE_TR_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
              tr_mv_polynomial_translate] THEN
  REWRITE_TAC[TR_MV_HASSE_POLY_RING_OPS] THEN
  SUBGOAL_THEN
   `!q:(V->num)->A. q IN ring_carrier(poly_ring r s)
                    ==> q IN ring_carrier(poly_ring r (:V))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_POLY_RING_CARRIER; SUBSET_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN
  REWRITE_TAC[TR_MV_HASSE_POLY_RING_OPS] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REWRITE_RULE[tr_mv_polynomial_translate]
                   TR_MV_POLYNOMIAL_TRANSLATE_C; POLY_CONST];
    X_GEN_TAC `j:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REWRITE_RULE[tr_mv_polynomial_translate]
                   TR_MV_POLYNOMIAL_TRANSLATE_X; TR_MV_HASSE_SHIFT_IN_POLY_RING];
    MAP_EVERY X_GEN_TAC [`x:(V->num)->A`; `y:(V->num)->A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (s:V->bool)`] RING_ADD) THEN
    ASM_SIMP_TAC[TR_MV_HASSE_POLY_RING_OPS];
    MAP_EVERY X_GEN_TAC [`x:(V->num)->A`; `y:(V->num)->A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (s:V->bool)`] RING_MUL) THEN
    ASM_SIMP_TAC[TR_MV_HASSE_POLY_RING_OPS]]);;

let TR_MV_POLYNOMIAL_TRANSLATE_ZERO = prove
 (`!(r:A ring) (p:(V->num)->A).
        ring_polynomial r p
        ==> tr_mv_polynomial_translate r (\i. ring_0 r) p = p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_mv_polynomial_translate] THEN
  REWRITE_TAC[GSYM poly_0] THEN
  SIMP_TAC[POLY_ADD_LZERO; RING_POWERSERIES_VAR; ETA_AX] THEN
  MATCH_MP_TAC POLY_EXTEND_ID THEN ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL]);;

let TR_MV_HASSE_RING_ADD_LEMMA = prove
 (`!(R:B ring) x y z.
        x IN ring_carrier R /\ y IN ring_carrier R /\ z IN ring_carrier R
        ==> ring_add R y (ring_add R x z) = ring_add R (ring_add R x y) z`,
  RING_TAC);;

let TR_MV_POLYNOMIAL_TRANSLATE_TRANSLATE = prove
 (`!(r:A ring) (a:V->A) b p.
        (!i. a i IN ring_carrier r) /\ (!i. b i IN ring_carrier r) /\
        ring_polynomial r p
        ==> tr_mv_polynomial_translate r a (tr_mv_polynomial_translate r b p) =
            tr_mv_polynomial_translate r (\i. ring_add r (a i) (b i)) p`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [tr_mv_polynomial_translate] THEN
  CONV_TAC SYM_CONV THEN BETA_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:V)`; `(:V)`;
                 `poly_const (r:A ring):A->(V->num)->A`;
                 `\i. poly_add r (poly_const r (ring_add r ((a:V->A) i) (b i)))
                                 (poly_var r i)`;
                 `tr_mv_polynomial_translate r (a:V->A) o
                  tr_mv_polynomial_translate r (b:V->A)`;
                 `p:(V->num)->A`] POLY_EXTEND_UNIQUE) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; GSYM RING_POLYNOMIAL] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r:A ring) (:V)` THEN
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM];
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_TRANSLATE_C];
    X_GEN_TAC `i:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_TRANSLATE_X] THEN
    MP_TAC(ISPECL [`r:A ring`; `(:V)`; `a:V->A`]
      TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`poly_const r ((b:V->A) i):(V->num)->A`;
                               `poly_var r (i:V):(V->num)->A`] o
      MATCH_MP RING_HOMOMORPHISM_ADD) THEN
    ASM_SMT_TAC[TR_MV_HASSE_POLY_RING_OPS; POLY_CONST; POLY_VAR;
      TR_MV_POLYNOMIAL_TRANSLATE_C; TR_MV_POLYNOMIAL_TRANSLATE_X; POLY_CONST_ADD;
      TR_MV_HASSE_RING_ADD_LEMMA]]);;

let TR_MV_POLYNOMIAL_EVAL_TRANSLATE = prove
 (`!(r:A ring) (a:V->A) b p.
        (!i. a i IN ring_carrier r) /\ (!i. b i IN ring_carrier r) /\
        ring_polynomial r p
        ==> poly_evaluate r (tr_mv_polynomial_translate r a p) b =
            poly_evaluate r p (\i. ring_add r (a i) (b i))`,
  REWRITE_TAC[RING_POLYNOMIAL; tr_mv_polynomial_translate] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_MV_HASSE_EVAL_TR THEN
  ASM_REWRITE_TAC[]);;

let TR_MV_POLYNOMIAL_COEFF_TRANSLATE = prove
 (`!(r:A ring) (a:V->A) p k.
        (!i. a i IN ring_carrier r) /\ ring_polynomial r p /\
        FINITE(monomial_vars k)
        ==> tr_mv_polynomial_translate r a p k =
            poly_evaluate r (tr_mv_polynomial_hasse r k p) a`,
  REWRITE_TAC[RING_POLYNOMIAL; tr_mv_polynomial_translate] THEN
  MESON_TAC[TR_MV_HASSE_COEFF_TR]);;

let TR_MV_POLYNOMIAL_CONSTANT_COEFF_TRANSLATE = prove
 (`!(r:A ring) (a:V->A) p.
        (!i. a i IN ring_carrier r) /\ ring_polynomial r p
        ==> tr_mv_polynomial_translate r a p monomial_1 =
            poly_evaluate r p a`,
  SIMP_TAC[TR_MV_POLYNOMIAL_COEFF_TRANSLATE; MONOMIAL_VARS_1; FINITE_EMPTY;
           TR_MV_POLYNOMIAL_HASSE_ZERO_APPLY]);;

let TR_MV_HASSE_EVAL_MONOMIAL = prove
 (`!(r:A ring) (m:V->num) d x.
        d IN ring_carrier r
        ==> poly_evaluate r (tr_mv_polynomial_monomial r m d) x =
            ring_mul r d (ring_product r (monomial_vars m)
                                         (\i. ring_pow r (x i) (m i)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[poly_evaluate; poly_extend; tr_mv_polynomial_monomial; I_THM] THEN
  ASM_CASES_TAC `d:A = ring_0 r` THENL
   [ASM_REWRITE_TAC[COND_ID; EMPTY_GSPEC; RING_SUM_CLAUSES] THEN
    ASM_SMT_TAC[RING_MUL_LZERO; RING_PRODUCT];
    SUBGOAL_THEN
     `{m' | ~((if m' = m then (d:A) else ring_0 r) = ring_0 r)} = {m:V->num}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[RING_SUM_SING] THEN ASM_SIMP_TAC[RING_MUL; RING_PRODUCT]]]);;

let TR_MV_POLYNOMIAL_COEFF_TRANSLATE_MONOMIAL = prove
 (`!(r:A ring) (a:V->A) n c k.
        (!i. a i IN ring_carrier r) /\ c IN ring_carrier r /\
        FINITE(monomial_vars n) /\ FINITE(monomial_vars k)
        ==> tr_mv_polynomial_translate r a (tr_mv_polynomial_monomial r n c) k =
            ring_mul r (ring_mul r (ring_of_num r (tr_finsupp_choose n k)) c)
              (ring_product r (monomial_vars (monomial_div n k))
                 (\i. ring_pow r (a i) (monomial_div n k i)))`,
  ASM_SMT_TAC[RING_POLYNOMIAL; TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING;
    TR_MV_POLYNOMIAL_COEFF_TRANSLATE; TR_MV_POLYNOMIAL_HASSE_MONOMIAL;
    TR_MV_HASSE_EVAL_MONOMIAL; RING_MUL; RING_OF_NUM]);;

let TR_MV_POLYNOMIAL_TOTAL_DEGREE_TRANSLATE_LE = prove
 (`!(r:A ring) (a:V->A) p.
        (!i. a i IN ring_carrier r) /\ ring_polynomial r p
        ==> poly_deg r (tr_mv_polynomial_translate r a p) <= poly_deg r p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tr_mv_polynomial_translate r (a:V->A) p IN
                ring_carrier(poly_ring r (:V))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(:V)`; `a:V->A`]
      TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[GSYM RING_POLYNOMIAL];
    ALL_TAC] THEN
  MATCH_MP_TAC POLY_DEG_LE THEN ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN
  X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(monomial_vars(m:V->num))` ASSUME_TAC THENL
   [UNDISCH_TAC `tr_mv_polynomial_translate r (a:V->A) p IN
                 ring_carrier(poly_ring r (:V))` THEN
    REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM; monomial; SUBSET_UNIV] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `~(tr_mv_polynomial_translate r (a:V->A) p (m:V->num) = ring_0 r)` THEN
  ASM_SIMP_TAC[TR_MV_POLYNOMIAL_COEFF_TRANSLATE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(tr_mv_polynomial_hasse (r:A ring) (m:V->num) p = poly_0 r)` MP_TAC THENL
   [ASM_SMT_TAC[POLY_EVALUATE_0];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [FUN_EQ_THM] THEN
  REWRITE_TAC[NOT_FORALL_THM; POLY_0; tr_mv_polynomial_hasse] THEN
  ASM_SMT_TAC[RING_MUL_RZERO; RING_OF_NUM; ring_polynomial; ring_powerseries; INFINITE;
    MONOMIAL_VARS_MUL; FINITE_UNION; MONOMIAL_DEG_MUL; monomial;
      MONOMIAL_DEG_LE_POLY_DEG]);;
