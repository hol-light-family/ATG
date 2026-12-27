(* ========================================================================= *)
(* Power divisibility of low Taylor coefficients (section 4 of the abc       *)
(* paper). A coefficient of degree d of g^b is divisible by (constant        *)
(* coefficient of g)^(b - d); simultaneously for a product of powers times   *)
(* any polynomial (no coprimality), and hence a Hasse derivative of order    *)
(* k with |k| <= n of (product of g i^b i) times q is divisible by the       *)
(* product of g i^(b i-n).                                                   *)
(*                                                                           *)
(*   ABC_RESIDUAL_DVD_COEFF_POW            the coefficients of g^b           *)
(*   ABC_RESIDUAL_DVD_COEFF_PROD_POW_MUL   the coefficients through degree   *)
(*                                         n of a product of powers times q  *)
(*   ABC_RESIDUAL_DVD_HASSE_PROD_POW_MUL   its Hasse derivatives through     *)
(*                                         order n                           *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_shared_mv_polynomial_coefficient.ml    *)
(* and Tensor/tr_shared_mv_polynomial_hasse.ml).                             *)
(* - The polynomials are those of the ring poly_ring r (:V) of               *)
(*   Library/ringtheory.ml over a ring r of type A ring; its elements are    *)
(*   the p:(V->num)->A with ring_polynomial r p (the hypotheses on g i and   *)
(*   q). The coefficient of p at k is the application p k; the constant      *)
(*   coefficient of g is g monomial_1; the degree of k is monomial_deg k;    *)
(*   products and powers of polynomials are poly_mul r, poly_pow r and       *)
(*   ring_product (poly_ring r (:V)) (as in                                  *)
(*   Tensor/tr_shared_mv_polynomial_hasse.ml), those of coefficients are     *)
(*   those of r; divisibility is ring_divides (of r or of poly_ring r (:V)); *)
(*   the Hasse derivative of order k is tr_mv_polynomial_hasse r k.          *)
(* - The index set is a FINITE set s:B->bool; the cofactor is q (r is the    *)
(*   coefficient ring).                                                      *)
(* - Proofs: the lemmas ABC_RESIDUAL_DVD_MUL_LEMMA (coefficients of a        *)
(*   product through degree n) and ABC_RESIDUAL_HASSE_EXPANSION_LEMMA (the   *)
(*   Taylor expansion as a ring homomorphism into polynomials over           *)
(*   polynomials, whose coefficient at k is tr_mv_polynomial_hasse r k).     *)
(* - The statements hold for every k:V->num (for an infinite support         *)
(*   monomial_deg k is 0 and the coefficient, or the Hasse derivative, is    *)
(*   0), so no finiteness hypothesis is needed.                              *)
(* Arithmetic priority: num.                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_shared_mv_polynomial_hasse.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Coefficients of powers and of products of powers.                         *)
(* ------------------------------------------------------------------------- *)

let ABC_RESIDUAL_DVD_COEFF_POW = prove
 (`!(r:A ring) (g:(V->num)->A) (b:num) (k:V->num).
        ring_polynomial r g
        ==> ring_divides r (ring_pow r (g monomial_1) (b - monomial_deg k))
                           (poly_pow r g b k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:(V->num)->A) monomial_1 IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries]; ALL_TAC] THEN
  SPEC_TAC(`k:V->num`,`k:V->num`) THEN SPEC_TAC(`b:num`,`b:num`) THEN
  INDUCT_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[POLY_POW; SUB_0; ring_pow; RING_DIVIDES_1] THEN
    ASM_SMT_TAC[poly_1; poly_const; RING_0; RING_1];
    ALL_TAC] THEN
  X_GEN_TAC `k:V->num` THEN
  ASM_CASES_TAC `FINITE(monomial_vars(k:V->num))` THENL
   [ALL_TAC;
    SUBGOAL_THEN `poly_pow r (g:(V->num)->A) (SUC b) k = ring_0 r`
    SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_POLYNOMIAL_POW; ring_polynomial; ring_powerseries;
                    INFINITE];
      ASM_SIMP_TAC[RING_DIVIDES_0; RING_POW]]] THEN
  REWRITE_TAC[POLY_POW; poly_mul] THEN MATCH_MP_TAC RING_DIVIDES_SUM THEN
  ASM_SIMP_TAC[RING_POW; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`m1:V->num`; `m2:V->num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:(V->num)->A) m1 IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries]; ALL_TAC] THEN
  ASM_CASES_TAC `m1:V->num = monomial_1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MONOMIAL_MUL_LID; MONOMIAL_DEG_1;
                                ADD_CLAUSES]) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    TRANS_TAC RING_DIVIDES_TRANS `ring_pow r ((g:(V->num)->A) monomial_1)
      (SUC(b - monomial_deg(k:V->num)))` THEN
    ASM_SMT_TAC[RING_DIVIDES_POW_LE; ring_pow; RING_DIVIDES_MUL2;
      RING_DIVIDES_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_SIMP_TAC[] THEN
  TRANS_TAC RING_DIVIDES_TRANS `ring_pow r ((g:(V->num)->A) monomial_1) (b -
    monomial_deg(m2:V->num))` THEN
  ASM_SMT_TAC[RING_DIVIDES_POW_LE; MONOMIAL_DEG_MUL; monomial;
    MONOMIAL_DEG_EQ_0; MONOMIAL_VARS_MUL; FINITE_UNION]);;

let ABC_RESIDUAL_DVD_MUL_LEMMA = prove
 (`!(r:A ring) (p:(V->num)->A) q d e n.
        ring_polynomial r p /\ ring_polynomial r q /\
        (!m. monomial_deg m <= n ==> ring_divides r d (p m)) /\
        (!m. monomial_deg m <= n ==> ring_divides r e (q m)) /\
        d IN ring_carrier r /\ e IN ring_carrier r
        ==> !k. monomial_deg k <= n
                ==> ring_divides r (ring_mul r d e) (poly_mul r p q k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:V->num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `FINITE(monomial_vars(k:V->num))` THENL
   [ALL_TAC;
    ASM_SMT_TAC[RING_POLYNOMIAL_MUL; ring_polynomial; ring_powerseries;
      INFINITE; RING_DIVIDES_0; RING_MUL]] THEN
  REWRITE_TAC[poly_mul] THEN MATCH_MP_TAC RING_DIVIDES_SUM THEN
  ASM_SIMP_TAC[RING_MUL; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  ASM_SMT_TAC[MONOMIAL_VARS_MUL; FINITE_UNION; MONOMIAL_DEG_MUL; monomial;
    RING_DIVIDES_MUL2]);;

let ABC_RESIDUAL_DVD_COEFF_PROD_POW_MUL = prove
 (`!(r:A ring) (s:B->bool) (g:B->(V->num)->A) (b:B->num) (q:(V->num)->A)
    (k:V->num) (n:num).
        FINITE s /\ (!i. i IN s ==> ring_polynomial r (g i)) /\
        ring_polynomial r q /\ monomial_deg k <= n
        ==> ring_divides r
              (ring_product r s (\i. ring_pow r (g i monomial_1) (b i - n)))
              (poly_mul r
                 (ring_product (poly_ring r (:V)) s
                    (\i. poly_pow r (g i) (b i)))
                 q k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. FINITE t
        ==> t SUBSET s
            ==> !m. monomial_deg m <= n
                    ==> ring_divides r
                          (ring_product r t
                             (\i. ring_pow r ((g:B->(V->num)->A) i monomial_1)
                                    (b i - n)))
                          (ring_product (poly_ring r (:V)) t
                             (\i. poly_pow r (g i) (b i)) m)`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[RING_PRODUCT_CLAUSES; POLY_RING_CLAUSES; RING_DIVIDES_1;
        poly_1; poly_const] THEN ASM_SMT_TAC[RING_0; RING_1];
      MAP_EVERY X_GEN_TAC [`a:B`; `t:B->bool`] THEN
      REWRITE_TAC[INSERT_SUBSET] THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
      DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `poly_pow r ((g:B->(V->num)->A) a) (b a) IN
        ring_carrier(poly_ring r (:V))`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_POLYNOMIAL; RING_POLYNOMIAL_POW]; ALL_TAC] THEN
      SUBGOAL_THEN `(g:B->(V->num)->A) a monomial_1 IN ring_carrier r`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[ring_polynomial; ring_powerseries]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; RING_POW] THEN
      REWRITE_TAC[POLY_RING_CLAUSES] THEN
      MATCH_MP_TAC ABC_RESIDUAL_DVD_MUL_LEMMA THEN
      ASM_SIMP_TAC[RING_POW; RING_PRODUCT;
        RING_POLYNOMIAL] THEN
      X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
      TRANS_TAC RING_DIVIDES_TRANS `ring_pow r ((g:B->(V->num)->A) a
        monomial_1) (b a - monomial_deg(m:V->num))` THEN
      ASM_SMT_TAC[ABC_RESIDUAL_DVD_COEFF_POW; RING_DIVIDES_POW_LE]];
    DISCH_THEN(MP_TAC o SPEC `s:B->bool`) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `ring_product (poly_ring r (:V)) s
                      (\i. poly_pow r ((g:B->(V->num)->A) i) (b i))`;
                   `q:(V->num)->A`;
                   `ring_product r s
                      (\i. ring_pow r ((g:B->(V->num)->A) i monomial_1)
                                      (b i - n))`;
                   `ring_1 r:A`; `n:num`] ABC_RESIDUAL_DVD_MUL_LEMMA) THEN
    ASM_SMT_TAC[RING_PRODUCT; RING_1; RING_MUL_RID; RING_DIVIDES_1;
      RING_POLYNOMIAL; ring_polynomial; ring_powerseries]]);;

(* ------------------------------------------------------------------------- *)
(* The factors left after a Hasse derivative through order n.                *)
(* ------------------------------------------------------------------------- *)

let ABC_RESIDUAL_HASSE_EXPANSION_LEMMA = prove
 (`!(r:A ring).
        ?hx. ring_homomorphism (poly_ring r (:V),
                               poly_ring (poly_ring r (:V)) (:V)) hx /\
            (!f k. f IN ring_carrier(poly_ring r (:V)) /\
                   FINITE(monomial_vars k)
                   ==> hx f k = tr_mv_polynomial_hasse r k f)`,
  GEN_TAC THEN
  EXISTS_TAC
   `poly_extend (poly_ring r (:V),poly_ring (poly_ring r (:V)) (:V))
      (poly_const (poly_ring r (:V)))
      (\i. poly_add (poly_ring r (:V))
             (poly_const (poly_ring r (:V)) (poly_var r i))
             (poly_var (poly_ring r (:V)) i)) o
    (\p:(V->num)->A. poly_const r o p)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (poly_ring (r:A ring) (:V)) (:V)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_RINGS; RING_HOMOMORPHISM_POLY_CONST;
      TR_MV_HASSE_TR_HOM; POLY_VAR; IN_UNIV];
    SIMP_TAC[o_THM; TR_MV_HASSE_TR_GENERIC]]);;

let ABC_RESIDUAL_DVD_HASSE_PROD_POW_MUL = prove
 (`!(r:A ring) (s:B->bool) (g:B->(V->num)->A) (b:B->num) (q:(V->num)->A)
    (k:V->num) (n:num).
        FINITE s /\ (!i. i IN s ==> ring_polynomial r (g i)) /\
        ring_polynomial r q /\ monomial_deg k <= n
        ==> ring_divides (poly_ring r (:V))
              (ring_product (poly_ring r (:V)) s
                 (\i. poly_pow r (g i) (b i - n)))
              (tr_mv_polynomial_hasse r k
                 (poly_mul r
                    (ring_product (poly_ring r (:V)) s
                       (\i. poly_pow r (g i) (b i)))
                    q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `P = ring_product (poly_ring r (:V)) s
          (\i. poly_pow r ((g:B->(V->num)->A) i) (b i))` THEN
  SUBGOAL_THEN `P IN ring_carrier(poly_ring (r:A ring) (:V))` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul r P (q:(V->num)->A) IN ring_carrier(poly_ring r (:V))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POLYNOMIAL; RING_POLYNOMIAL_MUL]; ALL_TAC] THEN
  ASM_CASES_TAC `FINITE(monomial_vars(k:V->num))` THENL
   [ALL_TAC;
    SUBGOAL_THEN
     `tr_mv_polynomial_hasse r k (poly_mul r P (q:(V->num)->A)) =
      ring_0(poly_ring r (:V))`
    SUBST1_TAC THENL
     [REWRITE_TAC[TR_MV_HASSE_POLY_RING_OPS; poly_0; poly_const;
                  tr_mv_polynomial_hasse; FUN_EQ_THM; COND_ID] THEN
      ASM_SMT_TAC[RING_POLYNOMIAL; ring_polynomial; ring_powerseries;
        MONOMIAL_VARS_MUL; INFINITE; FINITE_UNION; RING_MUL_RZERO;
        RING_OF_NUM];
      REWRITE_TAC[RING_DIVIDES_0; RING_PRODUCT]]] THEN
  X_CHOOSE_THEN `hx:((V->num)->A)->(V->num)->(V->num)->A` STRIP_ASSUME_TAC
    (SPEC_ALL ABC_RESIDUAL_HASSE_EXPANSION_LEMMA) THEN
  SUBGOAL_THEN `(q:(V->num)->A) IN ring_carrier(poly_ring r (:V))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier(poly_ring r (:V))
        ==> (hx:((V->num)->A)->(V->num)->(V->num)->A) f IN
            ring_carrier(poly_ring (poly_ring r (:V)) (:V))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (poly_ring r (:V),poly_ring (poly_ring r (:V)) (:V))
                        (hx:((V->num)->A)->(V->num)->(V->num)->A)` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_mv_polynomial_hasse r k (poly_mul r P (q:(V->num)->A)) =
    (hx:((V->num)->A)->(V->num)->(V->num)->A) (poly_mul r P q) k`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`P:(V->num)->A`; `q:(V->num)->A`] o
    MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[TR_MV_HASSE_POLY_RING_OPS] THEN DISCH_THEN SUBST1_TAC THEN
  EXPAND_TAC "P" THEN REWRITE_TAC[GSYM(ISPECL [`r:A ring`; `(:V)`]
    RING_POW_POLY_RING)] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM RING_POLYNOMIAL;
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_PRODUCT_POW) th])
      THEN
  REWRITE_TAC[RING_POW_POLY_RING] THEN
  SUBGOAL_THEN
   `ring_product (poly_ring r (:V)) s
      (\i. poly_pow r ((g:B->(V->num)->A) i) (b i - n)) =
    ring_product (poly_ring r (:V)) s
      (\i. ring_pow (poly_ring r (:V))
             ((hx:((V->num)->A)->(V->num)->(V->num)->A) (g i) monomial_1)
             (b i - n))`
  SUBST1_TAC THENL
 [ASM_SMT_TAC[RING_PRODUCT_EQ; RING_POW_POLY_RING; RING_POLYNOMIAL;
   MONOMIAL_VARS_1; FINITE_EMPTY; TR_MV_POLYNOMIAL_HASSE_ZERO_APPLY];
  MP_TAC(ISPECL
     [`poly_ring (r:A ring) (:V)`; `s:B->bool`;
      `\i. (hx:((V->num)->A)->(V->num)->(V->num)->A) ((g:B->(V->num)->A) i)`;
      `b:B->num`; `(hx:((V->num)->A)->(V->num)->(V->num)->A) q`;
      `k:V->num`; `n:num`] ABC_RESIDUAL_DVD_COEFF_PROD_POW_MUL) THEN
    REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL; GSYM RING_POLYNOMIAL]]);;
