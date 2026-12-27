(* ========================================================================= *)
(* The exponential of a sum of substitutable multivariate power series is    *)
(* the product of the exponentials (RH_SUBST_EXP_ADD); substitution into a   *)
(* rescaled series is substitution of the scaled series (RH_SUBST_RESCALE).  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Power series as in RH/rh_pressure_bose_weight.ml: multivariate         *)
(*    p:(X->num)->A in powser_ring r (:X) (which contains powser_ring r Xs   *)
(*    for every variable set Xs), univariate g:(1->num)->A in                *)
(*    powser_ring r (:1); exp and rescale are those of                       *)
(*    RH/rh_pressure_tag_data.ml.                                            *)
(*  - Two notions are new constants here:                                    *)
(*      rh_powser_has_subst r f  (f can be substituted: the constant         *)
(*                                coefficient f monomial_1 is nilpotent),    *)
(*      rh_powser_subst r f g    (the substitution of f into g, the sum of   *)
(*                                coeff n g times f^n, by coefficients: a    *)
(*                                finite sum when f has a nilpotent constant *)
(*                                coefficient, unspecified otherwise).       *)
(*    A series with constant coefficient zero can be substituted:            *)
(*    RH_POWSER_HAS_SUBST_ZERO.                                              *)
(*  - That r is an algebra over the rationals is the hypothesis that every   *)
(*    positive integer is a unit of r; for a field of characteristic 0 this  *)
(*    holds by RH_PRESSURE_TAG_EXP_Q_ALGEBRA.                                *)
(*  - The scalar multiple of f by a is poly_mul r (poly_const r a) f.        *)
(*  - Proof of RH_SUBST_EXP_ADD: coefficientwise, by the binomial theorem    *)
(*    in powser_ring r (:X) and finite truncations (high powers of a series  *)
(*    with nilpotent constant coefficient vanish at each monomial); lemmas   *)
(*    RH_POWSER_... and RH_SUBST_EXP_ADD_LHS, RH_SUBST_EXP_ADD_RHS. The      *)
(*    general facts on coefficients and orders of sums, products and powers  *)
(*    (RH_POWSER_RING_SUM_COEFF to RH_POWSER_POW_VANISH) are the lemmas      *)
(*    RH_BOSE_POWSER_... of RH/rh_pressure_bose_signal.ml.                   *)
(*                                                                           *)
(* Overload priority: prioritize_num (stated in the preamble).               *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 24 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "RH/rh_pressure_tag_data.ml";;
needs "RH/rh_pressure_bose_signal.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Substitution into a univariate series.                                    *)
(* ------------------------------------------------------------------------- *)

let rh_powser_has_subst = new_definition
 `rh_powser_has_subst (r:A ring) (f:(X->num)->A) <=>
        ?n. ring_pow r (f monomial_1) n = ring_0 r`;;

let rh_powser_subst = new_definition
 `rh_powser_subst (r:A ring) (f:(X->num)->A) (g:(1->num)->A) =
        \m. ring_sum r (:num) (\n. ring_mul r (coeff n g) (poly_pow r f n m))`;;

let RH_POWSER_HAS_SUBST_ZERO = prove
 (`!(r:A ring) (f:(X->num)->A).
        f monomial_1 = ring_0 r ==> rh_powser_has_subst r f`,
  ASM_SMT_TAC[rh_powser_has_subst; RING_POW_1; RING_0]);;

let RH_LOCAL_DATA_SUBST_ZERO = prove
 (`!k:B ring. rh_powser_subst k (poly_0 k:(X->num)->B) (rh_powser_exp k) =
              poly_1 k`,
  GEN_TAC THEN
  MP_TAC(ISPEC `powser_ring (k:B ring) (:X)` RING_POW_ZERO) THEN
  REWRITE_TAC[POWSER_RING_CLAUSES] THEN DISCH_TAC THEN
  REWRITE_TAC[rh_powser_subst; FUN_EQ_THM] THEN X_GEN_TAC `m:X->num` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!j. coeff j (rh_powser_exp (k:B ring)) IN ring_carrier k`
  ASSUME_TAC THENL
   [SIMP_TAC[coeff; rh_powser_exp; RING_INV; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`;
                 `\n. ring_mul (k:B ring) (coeff n (rh_powser_exp k))
                        ((if n = 0 then poly_1 k else poly_0 k:(X->num)->B) m)`;
                 `{0}`; `(:num)`] RING_SUM_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[poly_0; poly_const; RING_MUL_RZERO];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_SUM_SING; coeff; rh_powser_exp; FACT; RING_OF_NUM_1;
    RING_INV_1] THEN
  ASM_SMT_TAC[poly_1; poly_const; RING_0; RING_1; RING_MUL_LID]);;

let RH_PRESSURE_TAG_EXP_Q_ALGEBRA = prove
 (`!k:A ring.
        field k /\ ring_char k = 0
        ==> !n. ~(n = 0) ==> ring_unit k (ring_of_num k n)`,
  ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO]);;

let RH_TAG_SEPARATE_RING_LEMMA = prove
 (`(!(r:A ring) ca cb u v.
        ca IN ring_carrier r /\ cb IN ring_carrier r /\
        u IN ring_carrier r /\ v IN ring_carrier r
        ==> ring_mul r (ring_neg r (ring_mul r ca u)) (ring_mul r cb v) =
            ring_mul r (ring_mul r ca cb) (ring_mul r (ring_neg r u) v)) /\
   (!(r:A ring) f c v.
        f IN ring_carrier r /\ c IN ring_carrier r /\ v IN ring_carrier r
        ==> ring_mul r f (ring_mul r c v) = ring_mul r c (ring_mul r f v)) /\
   (!(r:A ring) a b u v.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        u IN ring_carrier r /\ v IN ring_carrier r
        ==> ring_add r (ring_mul r a b)
              (ring_mul r (ring_neg r (ring_add r u (ring_neg r a)))
                          (ring_add r v (ring_neg r b))) =
            ring_add r (ring_add r (ring_mul r (ring_neg r u) v)
                                   (ring_mul r a v))
                       (ring_mul r b u))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN CONV_TAC RING_RULE);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: coefficients of sums and powers, vanishing of high      *)
(* powers of a series with nilpotent constant coefficient, truncation.       *)
(* ------------------------------------------------------------------------- *)

let RH_POWSER_RING_SUM_COEFF = prove
 (`!(r:A ring) (vs:V->bool) (s:K->bool) x m.
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier(powser_ring r vs))
        ==> ring_sum (powser_ring r vs) s x m = ring_sum r s (\i. x i m)`,
  MATCH_ACCEPT_TAC RH_BOSE_POWSER_RING_SUM_COEFF);;

let RH_POWSER_POW_COEFF_IN = prove
 (`!(r:A ring) (h:(V->num)->A) j m.
        ring_powerseries r h ==> poly_pow r h j m IN ring_carrier r`,
  MATCH_ACCEPT_TAC RH_BOSE_POWSER_POW_COEFF_IN);;

let RH_POWSER_ORDER_POW = prove
 (`!(r:A ring) (h:(V->num)->A) k.
        ring_powerseries r h /\ h monomial_1 = ring_0 r
        ==> !m. FINITE(monomial_vars m) /\ monomial_deg m < k
                ==> poly_pow r h k m = ring_0 r`,
  MATCH_ACCEPT_TAC RH_BOSE_POWSER_ORDER_POW);;

let RH_POLY_POW_CONST = prove
 (`!(r:A ring) c n.
        c IN ring_carrier r
        ==> poly_pow r (poly_const r c:(V->num)->A) n =
            poly_const r (ring_pow r c n)`,
  MATCH_ACCEPT_TAC RH_BOSE_POLY_POW_CONST);;

let RH_POWSER_BINOMIAL_COEFF = prove
 (`!(r:A ring) (p:(V->num)->A) q n m.
        ring_powerseries r p /\ ring_powerseries r q
        ==> poly_pow r (poly_add r p q) n m =
            ring_sum r (0..n)
              (\k. ring_mul r (ring_of_num r (binom(n,k)))
                     (poly_mul r (poly_pow r p k) (poly_pow r q (n - k)) m))`,
  MATCH_ACCEPT_TAC RH_BOSE_POWSER_BINOMIAL_COEFF);;

let RH_POWSER_POW_VANISH = prove
 (`!(r:A ring) (h:(V->num)->A) N n m.
        ring_powerseries r h /\
        ring_pow r (h monomial_1) N = ring_0 r /\
        FINITE(monomial_vars m) /\ N + monomial_deg m <= n
        ==> poly_pow r h n m = ring_0 r`,
  MATCH_ACCEPT_TAC RH_BOSE_POWSER_POW_VANISH);;

let RH_FACT_BINOM_INV = prove
 (`!(r:A ring) n k.
        (!n. ~(n = 0) ==> ring_unit r (ring_of_num r n)) /\ k <= n
        ==> ring_mul r (ring_inv r (ring_of_num r (FACT n)))
                       (ring_of_num r (binom(n,k))) =
            ring_mul r (ring_inv r (ring_of_num r (FACT k)))
                       (ring_inv r (ring_of_num r (FACT(n - k))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FACT n = FACT(n - k) * FACT k * binom(n,k)` SUBST1_TAC THENL
   [ASM_SMT_TAC[BINOM_FACT];
    ALL_TAC] THEN
  REWRITE_TAC[RING_OF_NUM_MUL] THEN
  ASM_SMT_TAC[RING_INV_MUL; RING_OF_NUM; RING_MUL; RING_MUL_ASSOC; RING_INV;
    RING_MUL_LINV; RING_MUL_RID; RING_MUL_SYM; BINOM_EQ_0]);;

let RH_POLY_MUL_IN = prove
 (`!(r:A ring) (p:(V->num)->A) q m. poly_mul r p q m IN ring_carrier r`,
  MATCH_ACCEPT_TAC RH_BOSE_PRODUCTS_POLY_MUL_IN);;

let RH_POWSER_SUBST_TRUNC = prove
 (`!(r:A ring) (h:(V->num)->A) e N D m.
        ring_powerseries r h /\ ring_pow r (h monomial_1) N = ring_0 r /\
        (!a. coeff a e IN ring_carrier r) /\
        FINITE(monomial_vars m) /\ monomial_deg m <= D
        ==> rh_powser_subst r h e m =
            ring_sum r {a | a < N + D}
                     (\a. ring_mul r (coeff a e) (poly_pow r h a m))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_powser_subst] THEN
  ASM_SMT_TAC[RING_SUM_SUPERSET; RH_POWSER_POW_VANISH; RING_MUL_RZERO]);;

let RH_POWSER_SUBST_POWERSERIES = prove
 (`!(r:A ring) (h:(V->num)->A) e.
        ring_powerseries r h /\ (!a. coeff a e IN ring_carrier r)
        ==> ring_powerseries r (rh_powser_subst r h e)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_powerseries; rh_powser_subst; RING_SUM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
  ASM_SMT_TAC[RING_POWERSERIES_POW; ring_powerseries; RING_MUL_RZERO]);;

let RH_POWSER_MUL_POW_VANISH = prove
 (`!(r:A ring) (f:(V->num)->A) g Nf Ng m a b.
        ring_powerseries r f /\ ring_powerseries r g /\
        ring_pow r (f monomial_1) Nf = ring_0 r /\
        ring_pow r (g monomial_1) Ng = ring_0 r /\
        FINITE(monomial_vars m) /\
        (Nf + monomial_deg m <= a \/ Ng + monomial_deg m <= b)
        ==> poly_mul r (poly_pow r f a) (poly_pow r g b) m = ring_0 r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[poly_mul] THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`m1:V->num`; `m2:V->num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [SUBGOAL_THEN `poly_pow r (f:(V->num)->A) a m1 = ring_0 r` SUBST1_TAC THENL
     [MATCH_MP_TAC RH_POWSER_POW_VANISH THEN ASM_SMT_TAC[MONOMIAL_DEG_MUL;
        monomial; MONOMIAL_VARS_MUL; FINITE_UNION];
      ASM_SIMP_TAC[RING_MUL_LZERO; RH_POWSER_POW_COEFF_IN]];
    SUBGOAL_THEN `poly_pow r (g:(V->num)->A) b m2 = ring_0 r` SUBST1_TAC THENL
     [MATCH_MP_TAC RH_POWSER_POW_VANISH THEN ASM_SMT_TAC[MONOMIAL_DEG_MUL;
        monomial; MONOMIAL_VARS_MUL; FINITE_UNION];
      ASM_SIMP_TAC[RING_MUL_RZERO; RH_POWSER_POW_COEFF_IN]]]);;

let RH_RING_SUM_DIAGONAL = prove
 (`!(r:A ring) (t:num->num->A) K.
        (!a b. t a b IN ring_carrier r)
        ==> ring_sum r {n | n < K} (\n. ring_sum r (0..n) (\k. t k (n - k))) =
            ring_sum r {(a,b) | a + b < K} (\(a,b). t a b)`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUM_PRODUCT o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; FINITE_NUMSEG];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `{(a,b) | a + b < K} =
    IMAGE (\(n,k). (k,n - k)) {(i,j) | i IN {n | n < K} /\ j IN 0..i}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_IMAGE;
      EXISTS_PAIR_THM; PAIR_EQ; IN_ELIM_THM; IN_NUMSEG] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; PAIR_EQ; IN_ELIM_THM;
      IN_NUMSEG] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; o_THM]);;

let RH_SUBST_EXP_ADD_LHS = prove
 (`!(r:A ring) (f:(V->num)->A) g Nf Ng m t.
        (!n. ~(n = 0) ==> ring_unit r (ring_of_num r n)) /\
        ring_powerseries r f /\ ring_powerseries r g /\
        ring_pow r (f monomial_1) Nf = ring_0 r /\
        ring_pow r (g monomial_1) Ng = ring_0 r /\
        FINITE(monomial_vars m) /\
        (!a b. t a b = ring_mul r
                 (ring_mul r (ring_inv r (ring_of_num r (FACT a)))
                             (ring_inv r (ring_of_num r (FACT b))))
                 (poly_mul r (poly_pow r f a) (poly_pow r g b) m))
        ==> rh_powser_subst r (poly_add r f g) (rh_powser_exp r) m =
            ring_sum r ({a | a < Nf + monomial_deg m} CROSS
                        {b | b < Ng + monomial_deg m})
              (\(a,b). t a b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!a b. (t:num->num->A) a b IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_INV; RING_OF_NUM; RH_POLY_MUL_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. Nf + monomial_deg(m:V->num) <= a \/ Ng + monomial_deg m <= b
          ==> (t:num->num->A) a b = ring_0 r`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL; RING_INV; RING_OF_NUM;
      RH_POWSER_MUL_POW_VANISH];
    ALL_TAC] THEN
  SIMP_TAC[rh_powser_subst; coeff; rh_powser_exp; RH_POWSER_BINOMIAL_COEFF;
    ASSUME `ring_powerseries r (f:(V->num)->A)`;
    ASSUME `ring_powerseries r (g:(V->num)->A)`] THEN
  TRANS_TAC EQ_TRANS `ring_sum r (:num) (\n. ring_sum r (0..n) (\k.
    (t:num->num->A) k (n - k)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG; RING_INV; RING_OF_NUM; RING_MUL;
      RH_POLY_MUL_IN] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[IN_NUMSEG; RING_MUL_ASSOC;
      RING_INV; RING_OF_NUM; RH_POLY_MUL_IN; RH_FACT_BINOM_INV];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_sum r {n | n < (Nf + monomial_deg(m:V->num)) + (Ng +
    monomial_deg m)} (\n. ring_sum r (0..n) (\k. (t:num->num->A) k (n - k)))`
    THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN
    ASM_SMT_TAC[RING_SUM_EQ_0];
    ALL_TAC] THEN
  SIMP_TAC[RH_RING_SUM_DIAGONAL;
           ASSUME `!a b. (t:num->num->A) a b IN ring_carrier r`] THEN
  MATCH_MP_TAC RING_SUM_SUPERSET THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_PAIR_THM;
    IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let RH_SUBST_EXP_ADD_RHS = prove
 (`!(r:A ring) (f:(V->num)->A) g Nf Ng m t.
        ring_powerseries r f /\ ring_powerseries r g /\
        ring_pow r (f monomial_1) Nf = ring_0 r /\
        ring_pow r (g monomial_1) Ng = ring_0 r /\
        FINITE(monomial_vars m) /\
        (!a b. t a b = ring_mul r
                 (ring_mul r (ring_inv r (ring_of_num r (FACT a)))
                             (ring_inv r (ring_of_num r (FACT b))))
                 (poly_mul r (poly_pow r f a) (poly_pow r g b) m))
        ==> poly_mul r (rh_powser_subst r f (rh_powser_exp r))
                       (rh_powser_subst r g (rh_powser_exp r)) m =
            ring_sum r ({a | a < Nf + monomial_deg m} CROSS
                        {b | b < Ng + monomial_deg m})
              (\(a,b). t a b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!a. coeff a (rh_powser_exp (r:A ring)) =
                    ring_inv r (ring_of_num r (FACT a))`
  ASSUME_TAC THENL
   [REWRITE_TAC[coeff; rh_powser_exp]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {(m1,m2) | monomial_mul m1 m2 = (m:V->num)}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MONOMIAL_FINITE_DIVISORPAIRS]; ALL_TAC] THEN
  REWRITE_TAC[poly_mul] THEN
  TRANS_TAC EQ_TRANS `ring_sum r {(m1,m2) | monomial_mul m1 m2 = (m:V->num)} (\z.
    ring_sum r {a | a < Nf + monomial_deg m} (\a. ring_sum r {b | b < Ng +
    monomial_deg m} (\b. ring_mul r (ring_mul r (ring_inv r (ring_of_num r (FACT
    a))) (ring_inv r (ring_of_num r (FACT b)))) (ring_mul r (poly_pow r
    (f:(V->num)->A) a (FST z)) (poly_pow r g b (SND z))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`m1:V->num`; `m2:V->num`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `FINITE(monomial_vars(m1:V->num)) /\ FINITE(monomial_vars(m2:V->num)) /\
      monomial_deg m1 <= monomial_deg(m:V->num) /\
      monomial_deg m2 <= monomial_deg m`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MONOMIAL_VARS_MUL; FINITE_UNION; MONOMIAL_DEG_MUL; monomial];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `rh_powser_subst r f (rh_powser_exp r) m1 =
      ring_sum r {a | a < Nf + monomial_deg(m:V->num)}
        (\a. ring_mul r (ring_inv r (ring_of_num r (FACT a)))
                        (poly_pow r (f:(V->num)->A) a m1)) /\
      rh_powser_subst r g (rh_powser_exp r) m2 =
      ring_sum r {b | b < Ng + monomial_deg(m:V->num)}
        (\b. ring_mul r (ring_inv r (ring_of_num r (FACT b)))
                        (poly_pow r (g:(V->num)->A) b m2))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_SIMP_TAC[RH_POWSER_SUBST_TRUNC; RING_INV; RING_OF_NUM];
      ALL_TAC] THEN
    SIMP_TAC[RING_SUM_MUL_SUMS; FINITE_NUMSEG_LT; RING_MUL; RING_INV;
             RING_OF_NUM; ASSUME `ring_powerseries r (f:(V->num)->A)`;
             ASSUME `ring_powerseries r (g:(V->num)->A)`;
             RH_POWSER_POW_COEFF_IN] THEN
    ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_AC; RING_MUL; RING_INV; RING_OF_NUM;
      RH_POWSER_POW_COEFF_IN];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_SUM]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!a. ring_sum r {(m1,m2) | monomial_mul m1 m2 = (m:V->num)}
         (\z. ring_sum r {b | b < Ng + monomial_deg m}
           (\b. ring_mul r
                  (ring_mul r (ring_inv r (ring_of_num r (FACT a)))
                              (ring_inv r (ring_of_num r (FACT b))))
                  (ring_mul r (poly_pow r (f:(V->num)->A) a (FST z))
                              (poly_pow r g b (SND z))))) =
        ring_sum r {b | b < Ng + monomial_deg m} (\b. (t:num->num->A) a b)`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `a:num` THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL; RING_INV; RING_OF_NUM;
                   RH_POWSER_POW_COEFF_IN];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `b:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_SUM_LMUL; RING_MUL;
      RING_INV; RING_OF_NUM; RH_POWSER_POW_COEFF_IN] THEN
    AP_TERM_TAC THEN REWRITE_TAC[poly_mul] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM];
    ALL_TAC] THEN
  REWRITE_TAC[CROSS] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUM_PRODUCT o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL; RING_INV; RING_OF_NUM;
    RH_POLY_MUL_IN]);;

(* ------------------------------------------------------------------------- *)
(* The exponential of a sum.                                                 *)
(* ------------------------------------------------------------------------- *)

let RH_SUBST_EXP_ADD = prove
 (`!(r:A ring) (f:(X->num)->A) g.
        (!n. ~(n = 0) ==> ring_unit r (ring_of_num r n)) /\
        f IN ring_carrier(powser_ring r (:X)) /\
        g IN ring_carrier(powser_ring r (:X)) /\
        rh_powser_has_subst r f /\ rh_powser_has_subst r g
        ==> rh_powser_subst r (poly_add r f g) (rh_powser_exp r) =
            poly_mul r (rh_powser_subst r f (rh_powser_exp r))
                       (rh_powser_subst r g (rh_powser_exp r))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_powser_has_subst; POWSER_RING_CLAUSES; IN_ELIM_THM;
              SUBSET_UNIV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_TAC `Nf:num`) (X_CHOOSE_TAC `Ng:num`))))) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:X->num` THEN
  ASM_CASES_TAC `FINITE(monomial_vars(m:X->num))` THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `f:(X->num)->A`; `g:(X->num)->A`; `Nf:num`; `Ng:num`;
      `m:X->num`;
      `\a b. ring_mul (r:A ring)
               (ring_mul r (ring_inv r (ring_of_num r (FACT a)))
                           (ring_inv r (ring_of_num r (FACT b))))
               (poly_mul r (poly_pow r (f:(X->num)->A) a)
                           (poly_pow r g b) (m:X->num))`]
      RH_SUBST_EXP_ADD_LHS) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `f:(X->num)->A`; `g:(X->num)->A`; `Nf:num`; `Ng:num`;
      `m:X->num`;
      `\a b. ring_mul (r:A ring)
               (ring_mul r (ring_inv r (ring_of_num r (FACT a)))
                           (ring_inv r (ring_of_num r (FACT b))))
               (poly_mul r (poly_pow r (f:(X->num)->A) a)
                           (poly_pow r g b) (m:X->num))`]
      RH_SUBST_EXP_ADD_RHS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. coeff a (rh_powser_exp r) IN ring_carrier (r:A ring)`
  ASSUME_TAC THENL
   [SIMP_TAC[coeff; rh_powser_exp; RING_INV; RING_OF_NUM]; ALL_TAC] THEN
  ASM_SMT_TAC[RH_POWSER_SUBST_POWERSERIES; RING_POWERSERIES_MUL;
    RING_POWERSERIES_ADD; ring_powerseries; INFINITE]);;

(* ------------------------------------------------------------------------- *)
(* Substitution into a rescaled series.                                      *)
(* ------------------------------------------------------------------------- *)

let RH_POWSER_POW_CONST_MUL = prove
 (`!(r:A ring) a (f:(X->num)->A) n.
        a IN ring_carrier r /\ f IN ring_carrier(powser_ring r (:X))
        ==> poly_pow r (poly_mul r (poly_const r a) f) n =
            poly_mul r (poly_const r (ring_pow r a n)) (poly_pow r f n)`,
  ASM_SMT_TAC[RING_MUL_POW; POWSER_CONST; POWSER_RING_CLAUSES;
    RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_POLY_CONST; POLY_POW_ALT]);;

let RH_SUBST_RESCALE = prove
 (`!(r:A ring) a (f:(X->num)->A) g.
        a IN ring_carrier r /\
        f IN ring_carrier(powser_ring r (:X)) /\ rh_powser_has_subst r f /\
        g IN ring_carrier(powser_ring r (:1))
        ==> rh_powser_subst r f (rh_powser_rescale r a g) =
            rh_powser_subst r (poly_mul r (poly_const r a) f) g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. poly_pow r (f:(X->num)->A) n IN ring_carrier(powser_ring r (:X))`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[poly_pow; RING_POW];
    ALL_TAC] THEN
  REWRITE_TAC[rh_powser_subst; coeff; rh_powser_rescale] THEN
  ASM_SIMP_TAC[RH_POWSER_POW_CONST_MUL] THEN
  SUBGOAL_THEN
   `!n. poly_mul r (poly_const r (ring_pow r a n)) (poly_pow r f n) =
        \m. ring_mul r (ring_pow r a n) (poly_pow r (f:(X->num)->A) n m)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC POWSER_MUL_CONST THEN
    ASM_SIMP_TAC[RING_POW] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[POWSER_RING_CLAUSES; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[POWSER_RING_CLAUSES; IN_ELIM_THM;
                              ring_powerseries]) THEN
  ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_AC; RING_POW]);;
