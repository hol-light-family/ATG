(* ========================================================================= *)
(* Archimedean growth of sectors. If the coefficients f b become absolutely  *)
(* summable at every infinite place after the penalty exp(-cost b), there is *)
(* an archimedean estimate, uniform over all tuples injectively indexed by   *)
(* words of length n whose entries are products of coefficients and whose    *)
(* costs add up to d: rh_price_arch k X TT <= &n * C + d.                    *)
(*                                                                           *)
(*   RH_PRICE_ARCH_LE_OF_SUM_LE_EXP    the archimedean norm from the l1      *)
(*                                     norms at the infinite places          *)
(*   RH_ACTIVATION_ARCH_ARCH_WORDS     the uniform estimate for tuples       *)
(*                                     indexed by words                      *)
(*                                                                           *)
(* Encoding (Tensor/rh_price_product_formula.ml, Tensor/rh_price_arch.ml,    *)
(* RH/rh_activation_arch_summable.ml).                                       *)
(*  - The number field K is a ring k:K ring with number_field k; an          *)
(*    infinite place is w IN infinite_places k (a function); the             *)
(*    archimedean norm of a tuple T on X is rh_price_arch k X TT. That T is  *)
(*    not zero is ?x. x IN X /\ ~(TT x = ring_0 k). Elements of K (values    *)
(*    of f, of T) lie in ring_carrier k.                                     *)
(*  - The index set of a tuple is a FINITE set X of any type A, with the     *)
(*    sums sum X. In RH_ACTIVATION_ARCH_ARCH_WORDS the letters are an index  *)
(*    set t:B->bool of any type B (so that the letters can be taken in sets  *)
(*    of codes, e.g. pairs of labels and degrees): f, cost and the           *)
(*    summability are on t, and the words take their letters in t.           *)
(*    Summability is family_summable t of Multivariate/family_sums.ml        *)
(*    (through lift, as in RH/rh_activation_arch_summable.ml).               *)
(*  - A word of length n is a function num->B used on the i < n; the         *)
(*    injectivity of e is injectivity on X of the restrictions to the        *)
(*    i < n; the sum of the costs and the product of the coefficients are    *)
(*    the sum and the ring_product k over the set {i | i < n}.               *)
(*  - The constant C of RH_ACTIVATION_ARCH_ARCH_WORDS is chosen before the   *)
(*    type A of the formats X; the theorem is polymorphic in A (it is used   *)
(*    at A = idx in RH/rh_activation_arch_product_formula.ml, so C is        *)
(*    uniform over the formats there).                                       *)
(* RH_PRICE_ARCH_LE_OF_SUM_LE_EXP has the hypotheses FINITE X and that the   *)
(* values of T are in the carrier.                                           *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_product_formula.ml";;
needs "Tensor/rh_price_arch.ml";;
needs "RH/rh_activation_arch_summable.ml";;
needs "Tensor/tr_arith_place_product.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The archimedean norm from the l1 norms at the infinite places.            *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_ARCH_WORD_SUM_SQ_LE = prove
 (`!(s:A->bool) a.
        FINITE s /\ (!x. x IN s ==> &0 <= a x)
        ==> sum s (\x. a x pow 2) <= sum s a pow 2`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[SUM_CLAUSES; FORALL_IN_INSERT] THEN ASM_SMT_TAC[REAL_LE_MUL; SUM_POS_LE]);;

let RH_PRICE_ARCH_LE_OF_SUM_LE_EXP = prove
 (`!(k:K ring) (X:A->bool) (TT:A->K) (c:real).
        number_field k /\ FINITE X /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        (?x. x IN X /\ ~(TT x = ring_0 k)) /\
        (!w. w IN infinite_places k ==> sum X (\x. w (TT x)) <= exp c)
        ==> rh_price_arch k X TT <= c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_price_arch] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum (infinite_places (k:K ring)) (\w. tr_arith_place_weight k (INL w:(K->real)+(K->bool)) * c)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN
    X_GEN_TAC `w:K->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SMT_TAC[REAL_LE_INV_EQ; TR_ARITH_PLACE_INV_FINRANK_LE_WEIGHT; tr_arith_place; FUN_IN_IMAGE;
                LOG_EXP; LOG_MONO_LE_IMP; rh_price_arch_eu; REAL_LE_LSQRT;
                RH_PRICE_ARCH_PLACE_FACTS; SUM_POS_LE; RH_ACTIVATION_ARCH_WORD_SUM_SQ_LE;
                RH_PRICE_ARCH_EU_POS; NUMBER_FIELD_IMP_FIELD];
    ASM_SIMP_TAC[SUM_RMUL; TR_ARITH_PLACE_SUM_WEIGHT_INF] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Uniform estimate for tuples indexed by words.                             *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_ARCH_ARCH_WORDS = prove
 (`!(k:K ring) (t:B->bool) (f:B->K) (cost:B->real).
        number_field k /\
        (!b. b IN t ==> f b IN ring_carrier k) /\
        (!w. w IN infinite_places k
             ==> family_summable t (\b. lift(w (f b) * exp(--(cost b)))))
        ==> ?C. !n (X:A->bool) (e:A->num->B) d (TT:A->K).
                  FINITE X /\
                  (!x i. x IN X /\ i < n ==> e x i IN t) /\
                  (!x y. x IN X /\ y IN X /\ (!i. i < n ==> e x i = e y i)
                         ==> x = y) /\
                  (!x. x IN X ==> sum {i | i < n} (\i. cost (e x i)) = d) /\
                  (!x. x IN X
                       ==> TT x = ring_product k {i | i < n} (\i. f (e x i))) /\
                  (?x. x IN X /\ ~(TT x = ring_0 k))
                  ==> rh_price_arch k X TT <= &n * C + d`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `sum (infinite_places (k:K ring))
    (\w. drop (family_sum (t:B->bool)
                 (\b. lift (w ((f:B->K) b) * exp(--((cost:B->real) b))))))` THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_PRICE_ARCH_LE_OF_SUM_LE_EXP THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_PRODUCT]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `w:K->real` THEN DISCH_TAC THEN
  ABBREV_TAC `C = sum (infinite_places (k:K ring))
    (\w. drop (family_sum (t:B->bool)
                 (\b. lift (w ((f:B->K) b) * exp(--((cost:B->real) b))))))` THEN
  SUBGOAL_THEN
   `!w'. w' IN infinite_places (k:K ring)
         ==> &0 <= drop (family_sum (t:B->bool)
                   (\b. lift (w' ((f:B->K) b) * exp(--((cost:B->real) b)))))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FAMILY_SUMS_DROP_POS; FAMILY_SUMS_FAMILY_SUM; LIFT_DROP; REAL_LE_MUL;
                REAL_EXP_POS_LE; RH_PRICE_ARCH_PLACE_FACTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `drop (family_sum (t:B->bool)
            (\b. lift ((w:K->real) ((f:B->K) b) * exp(--((cost:B->real) b)))))
    <= exp C`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_DELETE; FINITE_INFINITE_PLACES; SUM_POS_LE; REAL_EXP_LE_X];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `exp d * product {i | i < n} (\i:num. drop (family_sum (t:B->bool) (\b.
    lift ((w:K->real) ((f:B->K) b) * exp(--((cost:B->real) b))))))` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `sum X (\x. (w:K->real) (TT x)) =
      sum X (\y. exp d * product {i | i < n}
                (\i. w ((f:B->K) ((e:A->num->B) y i)) *
                     exp(--((cost:B->real) (e y i)))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RH_PRICE_ARCH_PRODUCT_LEMMA o
        lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[PRODUCT_MUL; FINITE_NUMSEG_LT; GSYM REAL_EXP_SUM; SUM_NEG; REAL_EXP_NEG] THEN
      MP_TAC(SPEC `d:real` REAL_EXP_POS_LT) THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[SUM_LMUL] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MP_TAC(ISPECL [`{i:num | i < n}`; `t:B->bool`;
        `\i:num b. (w:K->real) ((f:B->K) b) * exp(--((cost:B->real) b))`;
        `e:A->num->B`; `X:A->bool`] RH_ACTIVATION_ARCH_SUM_PI_LE) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[REAL_LE_MUL; REAL_EXP_POS_LE; RH_PRICE_ARCH_PLACE_FACTS];
    ASM_SIMP_TAC[PRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
                 REAL_EXP_ADD; REAL_EXP_N] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_POS_LE; REAL_POW_LE2]]);;
