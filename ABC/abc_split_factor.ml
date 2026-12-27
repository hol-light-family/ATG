(* ========================================================================= *)
(* Factoring base powers off a slot monomial (ABC_SPLIT_FACTOR_BASE). The    *)
(* variables are pairs (i,j) of a variable i in a finite set sg and a slot j *)
(* in a finite set tau with a base slot z; the bulk of the degree in the     *)
(* base slots goes into P-th powers of the base variables (the monomial d),  *)
(* and the energy bounds the weight of the residual monomial up to the       *)
(* rounding loss P in each base slot.                                        *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_shared_mv_polynomial_coefficient.ml).  *)
(* - The variables and the slots are FINITE sets sg:V->bool and tau:W->bool, *)
(*   and the base slot is a slot z IN tau. The multi-indices of the pairs    *)
(*   are m:V#W->num with monomial_vars m SUBSET sg CROSS tau, and d is       *)
(*   d:V->num with monomial_vars d SUBSET sg. The hypotheses on the weights  *)
(*   w, e:V#W->real are stated on sg CROSS tau only.                         *)
(* - The weight of a multi-index m is abc_witt_weight w m of                 *)
(*   ABC/abc_witt_weight.ml, hence the extra needs line; the degree of d is  *)
(*   monomial_deg d; the number of the variables is CARD sg.                 *)
(* - The monomial with multi-index m and coefficient a is                    *)
(*   tr_mv_polynomial_monomial r m a over a ring r (of type A ring);         *)
(*   products and powers are poly_mul r and poly_pow r; the substitution of  *)
(*   polynomials f i for the variables is                                    *)
(*   poly_extend (r,poly_ring r (:V#W)) (poly_const r) f, as for             *)
(*   tr_mv_polynomial_translate; the P-th power of the base variable of i is *)
(*   poly_pow r (poly_var r (i,z)) P.                                        *)
(* - The residual monomial is rr (r is the ring).                            *)
(* - Proofs: the witnesses are d i = m(i,z) DIV P and rr = m with the base   *)
(*   slots reduced mod P. Internal lemmas:                                   *)
(*   ABC_SPLIT_FACTOR_MONOMIAL_MUL_LEMMA, _MONOMIAL_PRODUCT_LEMMA,           *)
(*   _EXTEND_LEMMA (the substitution of the P-th powers                      *)
(*   into a monomial) and _WEIGHT_LEMMA.                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
needs "ABC/abc_witt_weight.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Factoring base powers off a slot monomial.                                *)
(* ------------------------------------------------------------------------- *)

let ABC_SPLIT_FACTOR_MONOMIAL_MUL_LEMMA = prove
 (`!(r:A ring) (m:K->num) n a b.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> poly_mul r (tr_mv_polynomial_monomial r m a)
                       (tr_mv_polynomial_monomial r n b) =
            tr_mv_polynomial_monomial r (monomial_mul m n) (ring_mul r a b)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `k:K->num` THEN
  REWRITE_TAC[poly_mul; tr_mv_polynomial_monomial] THEN
  SUBGOAL_THEN
   `!(m1:K->num) (m2:K->num).
      ring_mul (r:A ring) (if m1 = (m:K->num) then a else ring_0 r)
                 (if m2 = n then b else ring_0 r) =
      if (m1,m2) = (m,n) then ring_mul r a b else ring_0 r`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SMT_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM LAMBDA_PAIR_THM; RING_SUM_DELTA; IN_ELIM_PAIR_THM;
    RING_MUL] THEN MESON_TAC[]);;

let ABC_SPLIT_FACTOR_MONOMIAL_PRODUCT_LEMMA = prove
 (`!(r:A ring) (m:K->num) k.
        FINITE k /\ monomial_vars m SUBSET k
        ==> ring_product (poly_ring r (:K)) k
              (\i. ring_pow (poly_ring r (:K)) (poly_var r i) (m i)) =
            tr_mv_polynomial_monomial r m (ring_1 r)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[POLY_RING_PRODUCT_VAR_POW; SUBSET_UNIV;
    tr_mv_polynomial_monomial] THEN
  SUBGOAL_THEN `(\i. if i IN k then (m:K->num) i else 0) = m`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `i:K` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; monomial_vars; IN_ELIM_THM]) THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[]]);;

let ABC_SPLIT_FACTOR_EXTEND_LEMMA = prove
 (`!(r:A ring) (sg:V->bool) (z:W) (P:num) (d:V->num).
        FINITE sg /\ monomial_vars d SUBSET sg
        ==> poly_extend (r,poly_ring r (:V#W)) (poly_const r)
              (\i. poly_pow r (poly_var r (i,z)) P)
              (tr_mv_polynomial_monomial r d (ring_1 r)) =
            tr_mv_polynomial_monomial r
              (\v. if SND v = z then P * d (FST v) else 0) (ring_1 r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [GSYM(MATCH_MP ABC_SPLIT_FACTOR_MONOMIAL_PRODUCT_LEMMA
      (CONJ (ASSUME `FINITE(sg:V->bool)`) th))]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_RING_PRODUCT o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_POW; POLY_VAR; IN_UNIV;
                 GSYM(ISPECL [`r:A ring`; `(:V#W)`]
                        RING_POW_POLY_RING)];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!a:V. poly_extend (r,poly_ring r (:V#W)) (poly_const r)
            (\i. poly_pow r (poly_var r (i,z:W)) P)
            (ring_pow (poly_ring r (:V)) (poly_var r a) (d a)) =
          ring_pow (poly_ring (r:A ring) (:V#W)) (poly_var r (a,z)) (P * d a)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    REWRITE_TAC[ISPECL [`r:A ring`;
                        `(:V)`] RING_POW_POLY_RING] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_POW o lhand o snd) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_POLYNOMIAL_VAR] THEN
    ANTS_TAC THENL
     [SIMP_TAC[GSYM(ISPECL [`r:A ring`; `(:V#W)`] RING_POW_POLY_RING);
        RING_POW; POLY_VAR; IN_UNIV];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_VAR o
      lhand o lhand o snd) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; GSYM(ISPECL [`r:A ring`;
      `(:V#W)`] RING_POW_POLY_RING)] THEN
    ASM_SMT_TAC[RING_POW; POLY_VAR; RING_POW_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `\v:V#W. if SND v = z then P * d (FST v) else 0`;
                 `IMAGE (\i:V. (i,z:W)) sg`]
                ABC_SPLIT_FACTOR_MONOMIAL_PRODUCT_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; monomial_vars; IN_ELIM_THM; IN_IMAGE;
      FORALL_PAIR_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`i:V`; `j:W`] THEN
    COND_CASES_TAC THEN REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
    STRIP_TAC THEN EXISTS_TAC `i:V` THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; monomial_vars; IN_ELIM_THM]) THEN
    ASM_MESON_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SMT_TAC[RING_PRODUCT_IMAGE; RING_PRODUCT_EQ; o_THM]);;

let ABC_SPLIT_FACTOR_WEIGHT_LEMMA = prove
 (`!(w:K->real) (m:K->num) s.
        monomial_vars m SUBSET s
        ==> abc_witt_weight w m = sum s (\v. &(m v) * w v)`,
  REWRITE_TAC[abc_witt_weight] THEN REPEAT STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN
  ASM_SIMP_TAC[monomial_vars; IN_ELIM_THM; REAL_MUL_LZERO]);;

let ABC_SPLIT_FACTOR_BASE = prove
 (`!(r:A ring) (sg:V->bool) (tau:W->bool) (z:W) (P:num) (w:V#W->real)
    (e:V#W->real) (m:V#W->num) (a:A).
        FINITE sg /\ FINITE tau /\ z IN tau /\ 0 < P /\
        (!i j. i IN sg /\ j IN tau ==> &0 <= w(i,j)) /\
        (!i. i IN sg ==> w(i,z) = &1) /\
        (!i. i IN sg ==> e(i,z) = &0) /\
        (!i j. i IN sg /\ j IN tau /\ ~(j = z) ==> w(i,j) <= e(i,j)) /\
        monomial_vars m SUBSET sg CROSS tau /\ a IN ring_carrier r
        ==> ?d rr.
              monomial_vars d SUBSET sg /\
              monomial_vars rr SUBSET sg CROSS tau /\
              abc_witt_weight w rr <=
              abc_witt_weight e m + &(CARD sg) * &P /\
              &P * &(monomial_deg d) <= abc_witt_weight w m /\
              tr_mv_polynomial_monomial r m a =
              poly_mul r (tr_mv_polynomial_monomial r rr a)
                (poly_extend (r,poly_ring r (:V#W)) (poly_const r)
                   (\i. poly_pow r (poly_var r (i,z)) P)
                   (tr_mv_polynomial_monomial r d (ring_1 r)))`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `sg:V->bool`; `t:W->bool`; `z:W`; `P:num`;
                       `w:V#W->real`; `e:V#W->real`; `m:V#W->num`; `a:A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!i j. ~((m:V#W->num)(i,j) = 0) ==> i IN sg /\ j IN t`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; monomial_vars; IN_ELIM_THM;
                                FORALL_PAIR_THM; IN_CROSS]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `d = \i:V. (m:V#W->num)(i,z) DIV P` THEN
  ABBREV_TAC
   `rr = \v:V#W. if SND v = z then (m:V#W->num) v MOD P else m v` THEN
  MAP_EVERY EXISTS_TAC [`d:V->num`; `rr:V#W->num`] THEN
  SUBGOAL_THEN `monomial_vars(d:V->num) SUBSET sg` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN
    ASM_SMT_TAC[DIV_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `monomial_vars(rr:V#W->num) SUBSET sg CROSS t` ASSUME_TAC THENL
   [EXPAND_TAC "rr" THEN
    REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM; FORALL_PAIR_THM;
                IN_CROSS] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`w:V#W->real`; `rr:V#W->num`;
                   `(sg:V->bool) CROSS (t:W->bool)`]
           ABC_SPLIT_FACTOR_WEIGHT_LEMMA) THEN
    MP_TAC(ISPECL [`e:V#W->real`; `m:V#W->num`;
                   `(sg:V->bool) CROSS (t:W->bool)`]
           ABC_SPLIT_FACTOR_WEIGHT_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    SUBGOAL_THEN
     `&(CARD(sg:V->bool)) * &P =
      sum (sg CROSS (t:W->bool))
          (\v. if v IN IMAGE (\i:V. (i,z)) sg then &P else &0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
      SUBGOAL_THEN
       `{v | v IN sg CROSS (t:W->bool) /\ v IN IMAGE (\i:V. (i,z)) sg} =
        IMAGE (\i:V. (i,z)) sg`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(SET_RULE
          `(s:V#W->bool) SUBSET u ==> {x | x IN u /\ x IN s} = s`) THEN
        ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS];
        ALL_TAC] THEN
      ASM_SMT_TAC[SUM_CONST; FINITE_IMAGE; CARD_IMAGE_INJ];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM SUM_ADD; FINITE_CROSS] THEN
    MATCH_MP_TAC SUM_LE THEN ASM_SMT_TAC[FINITE_CROSS; IN_IMAGE; LT_IMP_LE;
      REAL_ADD_RID; REAL_LE_LMUL];
    REWRITE_TAC[monomial_deg] THEN
    SUBGOAL_THEN `nsum (monomial_vars d) (d:V->num) = nsum sg d`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NSUM_SUPERSET THEN
      ASM_REWRITE_TAC[monomial_vars; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_OF_NUM_SUM; GSYM SUM_LMUL;
      ABC_SPLIT_FACTOR_WEIGHT_LEMMA] THEN
    TRANS_TAC REAL_LE_TRANS `sum (IMAGE (\i:V. (i,z:W)) sg) (\v. &((m:V#W->num)
      v) * w v)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_IMAGE; SUM_LE; o_THM; REAL_OF_NUM_MUL];
      MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_SIMP_TAC[FINITE_CROSS] THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS];
        ASM_SMT_TAC[REAL_LE_MUL]]];
    ASM_SIMP_TAC[ABC_SPLIT_FACTOR_EXTEND_LEMMA;
                 ABC_SPLIT_FACTOR_MONOMIAL_MUL_LEMMA; RING_1;
                 RING_MUL_RID] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[FUN_EQ_THM; monomial_mul]]);;
