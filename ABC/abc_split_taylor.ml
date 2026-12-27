(* ========================================================================= *)
(* Separating the ordinary variables by Taylor identities. A polynomial Q    *)
(* in the ordinary variables t evaluated at a tuple U of Witt polynomials    *)
(* equals its Taylor expansion around t with the displacement U - t          *)
(* (ABC_SPLIT_TAYLOR); total degrees of the displacement powers              *)
(* (ABC_SPLIT_TOTAL_DEGREE_DISP) and of quotients of Taylor coefficients     *)
(* (ABC_SPLIT_TOTAL_DEGREE_HASSE_QUOT); induction over displacement powers   *)
(* (ABC_SPLIT_DISP_INDUCTION).                                               *)
(*                                                                           *)
(*   abc_split_disp r s U k            the displacement power (U - t)^k      *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_split_core.ml).                          *)
(* - The tuple is U:V->(V#num->num)->A with values in                        *)
(*   ring_carrier(abc_witt_wp r s) (a hypothesis where needed).              *)
(*   abc_split_disp r s U k is the ring_product in abc_split_mixed r s over  *)
(*   monomial_vars k of the powers                                           *)
(*   poly_pow (abc_witt_wp r s) (C (U i) - X i) (k i), with C, X, sub of the *)
(*   mixed polynomials over the coefficient ring abc_witt_wp r s.            *)
(* - ABC_SPLIT_TAYLOR: the value of Q at U is                                *)
(*   poly_extend (r,abc_witt_wp r s) (poly_const r) U Q; the sum is over     *)
(*   the k with the Taylor coefficient tr_mv_polynomial_hasse r k Q          *)
(*   nonzero, as in TR_MV_POLYNOMIAL_EVAL_ADD_VARS; it is the                *)
(*   ring_sum (abc_split_mixed r s), and the product is                      *)
(*   poly_mul (abc_witt_wp r s).                                             *)
(* - The total degree is poly_deg; the degree of a multi-index k is          *)
(*   monomial_deg k; that k has finite support is the hypothesis             *)
(*   FINITE(monomial_vars k) where it matters.                               *)
(*   ABC_SPLIT_TOTAL_DEGREE_HASSE_QUOT is for an integral_domain r; the      *)
(*   typing of its polynomials h g q is ring_polynomial.                     *)
(* - ABC_SPLIT_DISP_INDUCTION: the property is                               *)
(*   P:real->...->bool and the                                               *)
(*   rate is c; the step for products is assumed for mixed polynomials f g   *)
(*   in the carrier of abc_split_mixed r s (the degree lemmas for products   *)
(*   need polynomials); the one is poly_1 (abc_witt_wp r s).                 *)
(* - Proofs: ABC_SPLIT_TAYLOR is TR_MV_POLYNOMIAL_EVAL_ADD_VARS over the     *)
(*   ring abc_split_mixed r s for the polynomial with coefficients mapped    *)
(*   by the constants, at the point t + (C U - t);                           *)
(*   ABC_SPLIT_DISP_INDUCTION is used for ABC_SPLIT_TOTAL_DEGREE_DISP.       *)
(*   Auxiliary lemmas: ABC_SPLIT_DISP_FACTOR_LEMMA, _ADD_SUB_LEMMA,          *)
(*   _HASSE_MAP_LEMMA,                                                       *)
(*   _DEG_HASSE_LEMMA.                                                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "ABC/abc_split_core.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Displacement powers.                                                      *)
(* ------------------------------------------------------------------------- *)

let abc_split_disp = new_definition
 `abc_split_disp (r:A ring) (s:num) (U:V->(V#num->num)->A) (k:V->num) =
    ring_product (abc_split_mixed r s) (monomial_vars k)
      (\i. poly_pow (abc_witt_wp r s)
             (poly_sub (abc_witt_wp r s) (poly_const (abc_witt_wp r s) (U i))
                       (poly_var (abc_witt_wp r s) i))
             (k i))`;;

(* ------------------------------------------------------------------------- *)
(* The Taylor identity.                                                      *)
(* ------------------------------------------------------------------------- *)

let ABC_SPLIT_DISP_FACTOR_LEMMA = prove
 (`!(r:A ring) (s:num) (U:V->(V#num->num)->A) i.
        U i IN ring_carrier(abc_witt_wp r s)
        ==> poly_sub (abc_witt_wp r s) (poly_const (abc_witt_wp r s) (U i))
                     (poly_var (abc_witt_wp r s) i)
            IN ring_carrier(abc_split_mixed r s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_split_mixed] THEN
  MP_TAC(ISPECL
   [`poly_ring (abc_witt_wp (r:A ring) s:((V#num->num)->A)ring) (:V)`;
                 `poly_const (abc_witt_wp (r:A ring) s)
                    ((U:V->(V#num->num)->A) i):(V->num)->(V#num->num)->A`;
                 `poly_var (abc_witt_wp (r:A ring) s:((V#num->num)->A)ring)
                    (i:V)`]
                RING_SUB) THEN
  ASM_REWRITE_TAC[POLY_CONST; POLY_VAR; IN_UNIV; TR_MV_HASSE_POLY_RING_OPS]);;

let ABC_SPLIT_ADD_SUB_LEMMA = prove
 (`!(r:A ring) a c.
        a IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_add r a (ring_sub r c a) = c`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let ABC_SPLIT_HASSE_MAP_LEMMA = prove
 (`!(r:A ring) (r':B ring) f (k:V->num) p.
        ring_homomorphism(r,r') f /\ (!m. p m IN ring_carrier r)
        ==> tr_mv_polynomial_hasse r' k (f o p) =
            f o tr_mv_polynomial_hasse r k p`,
  ASM_SMT_TAC[FUN_EQ_THM; tr_mv_polynomial_hasse; o_THM;
    RING_HOMOMORPHISM_RING_OF_NUM; RING_HOMOMORPHISM_MUL; RING_OF_NUM]);;

let ABC_SPLIT_TAYLOR = prove
 (`!(r:A ring) (s:num) (U:V->(V#num->num)->A) (Q:(V->num)->A).
        ring_polynomial r Q /\ (!i. U i IN ring_carrier(abc_witt_wp r s))
        ==> poly_const (abc_witt_wp r s)
              (poly_extend (r,abc_witt_wp r s) (poly_const r) U Q) =
            ring_sum (abc_split_mixed r s)
              {k | ~(tr_mv_polynomial_hasse r k Q = poly_0 r)}
              (\k. poly_mul (abc_witt_wp r s)
                     (abc_split_ordinary r (tr_mv_polynomial_hasse r k Q))
                     (abc_split_disp r s U k))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `cf = \c:A. poly_const (abc_witt_wp r s)
                  (poly_const r c:(V#num->num)->A):
                (V->num)->(V#num->num)->A` THEN
  SUBGOAL_THEN
   `ring_homomorphism(r:A ring,abc_split_mixed r s)
                     (cf:A->(V->num)->(V#num->num)->A)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; abc_split_mixed;
     RING_HOMOMORPHISM_POLY_CONST; abc_witt_wp; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_const (abc_witt_wp r s)
      (poly_extend (r,abc_witt_wp r s) (poly_const r) U (Q:(V->num)->A)) =
    poly_evaluate (abc_split_mixed r s)
      ((cf:A->(V->num)->(V#num->num)->A) o Q)
      (\i. poly_const (abc_witt_wp r s) ((U:V->(V#num->num)->A) i))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `abc_witt_wp (r:A ring) s:((V#num->num)->A)ring`;
      `abc_split_mixed (r:A ring) s:((V->num)->(V#num->num)->A)ring`;
      `poly_const (r:A ring):A->(V#num->num)->A`; `(:V)`;
      `U:V->(V#num->num)->A`;
      `poly_const (abc_witt_wp (r:A ring) s):
         ((V#num->num)->A)->(V->num)->(V#num->num)->A`;
      `Q:(V->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL; SUBSET; FORALL_IN_IMAGE;
        abc_split_mixed; RING_HOMOMORPHISM_POLY_CONST; abc_witt_wp];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[poly_evaluate; POLY_EXTEND_COMPOSE_COEFFS;
      RING_HOMOMORPHISM_I; I_O_ID; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\i. poly_const (abc_witt_wp r s) ((U:V->(V#num->num)->A) i)) =
    (\i. ring_add (abc_split_mixed r s) (poly_var (abc_witt_wp r s) i)
           (poly_sub (abc_witt_wp r s) (poly_const (abc_witt_wp r s) (U i))
              (poly_var (abc_witt_wp r s) i)))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `i:V` THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[abc_split_mixed;
      GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 (ISPECL
      [`abc_witt_wp (r:A ring) s:((V#num->num)->A)ring`;
      `(:V)`] TR_MV_HASSE_POLY_RING_OPS)))))); ABC_SPLIT_ADD_SUB_LEMMA;
      POLY_CONST; POLY_VAR; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_polynomial (abc_split_mixed r s)
      ((cf:A->(V->num)->(V#num->num)->A) o (Q:(V->num)->A))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o ISPEC `(:V)` o
      MATCH_MP RING_HOMOMORPHISM_POLY_RINGS) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
      GSYM RING_POLYNOMIAL];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_EVAL_ADD_VARS o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_SPLIT_DISP_FACTOR_LEMMA; abc_split_mixed; POLY_VAR;
      IN_UNIV];
    REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!k:V->num. tr_mv_polynomial_hasse (abc_split_mixed r s) k
                 ((cf:A->(V->num)->(V#num->num)->A) o (Q:(V->num)->A)) =
               cf o tr_mv_polynomial_hasse r k Q`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[ABC_SPLIT_HASSE_MAP_LEMMA; ring_polynomial; ring_powerseries];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:(V->num)->A.
      (cf:A->(V->num)->(V#num->num)->A) o h = poly_0 (abc_split_mixed r s) <=>
      h = poly_0 r`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN EXPAND_TAC "cf" THEN
    GEN_REWRITE_TAC BINOP_CONV [FUN_EQ_THM] THEN ASM_SMT_TAC[o_THM; poly_const;
      abc_split_mixed; TR_MV_HASSE_POLY_RING_OPS;
      POLY_CONST_EQ_0; abc_witt_wp];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:(V->num)->A.
      ring_polynomial r h
      ==> poly_evaluate (abc_split_mixed r s)
            ((cf:A->(V->num)->(V#num->num)->A) o h)
            (poly_var (abc_witt_wp r s)) = abc_split_ordinary r h`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:(V->num)->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(cf:A->(V->num)->(V#num->num)->A) o h =
      poly_const (abc_witt_wp r s) o abc_split_ordinary r h`
    SUBST1_TAC THENL
     [EXPAND_TAC "cf" THEN REWRITE_TAC[FUN_EQ_THM; o_THM; abc_split_ordinary];
      ALL_TAC] THEN
    REWRITE_TAC[abc_split_mixed] THEN
    MATCH_MP_TAC TR_MV_HASSE_EVAL_CONST_COEFFS THEN
    REWRITE_TAC[GSYM abc_split_mixed] THEN
    MP_TAC(SPEC_ALL ABC_SPLIT_ORDINARY_HOM_LEMMA) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:V->num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_polynomial r (tr_mv_polynomial_hasse r k (Q:(V->num)->A))`
  (fun th -> ASM_SIMP_TAC[th]) THENL
   [ASM_SMT_TAC[RING_POLYNOMIAL; TR_MV_POLYNOMIAL_HASSE_IN_POLY_RING];
    ALL_TAC] THEN
  REWRITE_TAC[abc_split_disp; abc_split_mixed; TR_MV_HASSE_POLY_RING_OPS;
              RING_POW_POLY_RING]);;

(* ------------------------------------------------------------------------- *)
(* Total degrees.                                                            *)
(* ------------------------------------------------------------------------- *)

let ABC_SPLIT_DISP_INDUCTION = prove
 (`!(r:A ring) (s:num) (U:V->(V#num->num)->A) (c:real)
    (P:real->((V->num)->(V#num->num)->A)->bool) (k:V->num).
        (!i. U i IN ring_carrier(abc_witt_wp r s)) /\
        FINITE(monomial_vars k) /\
        P (&0) (poly_1 (abc_witt_wp r s)) /\
        (!i. P c (poly_sub (abc_witt_wp r s)
                    (poly_const (abc_witt_wp r s) (U i))
                    (poly_var (abc_witt_wp r s) i))) /\
        (!x y f g. f IN ring_carrier(abc_split_mixed r s) /\
                   g IN ring_carrier(abc_split_mixed r s) /\
                   P x f /\ P y g
                   ==> P (x + y) (poly_mul (abc_witt_wp r s) f g))
        ==> P (c * &(monomial_deg k)) (abc_split_disp r s U k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_split_disp; monomial_deg] THEN
  SUBGOAL_THEN
   `!i:V n.
        poly_pow (abc_witt_wp r s)
          (poly_sub (abc_witt_wp r s) (poly_const (abc_witt_wp r s) (U i))
                    (poly_var (abc_witt_wp r s) i)) n IN
        ring_carrier(abc_split_mixed r s) /\
        (P:real->((V->num)->(V#num->num)->A)->bool) (c * &n)
          (poly_pow (abc_witt_wp r s)
             (poly_sub (abc_witt_wp r s) (poly_const (abc_witt_wp r s) (U i))
                       (poly_var (abc_witt_wp r s) i)) n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[POLY_POW; REAL_MUL_RZERO] THENL
     [ASM_SMT_TAC[RING_1; abc_split_mixed; TR_MV_HASSE_POLY_RING_OPS];
      SUBGOAL_THEN `c * &(SUC n) = c + c * &n` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[ABC_SPLIT_MIXED_CARRIER_LEMMA;
                   ABC_SPLIT_DISP_FACTOR_LEMMA]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!S. FINITE S
        ==> (P:real->((V->num)->(V#num->num)->A)->bool)
              (c * &(nsum S (k:V->num)))
              (ring_product (abc_split_mixed r s) S
                 (\i. poly_pow (abc_witt_wp r s)
                        (poly_sub (abc_witt_wp r s)
                           (poly_const (abc_witt_wp r s) (U i))
                           (poly_var (abc_witt_wp r s) i)) (k i)))`
  (fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SMT_TAC[NSUM_CLAUSES; RING_PRODUCT_CLAUSES; abc_split_mixed;
    TR_MV_HASSE_POLY_RING_OPS; REAL_OF_NUM_ADD;
    REAL_ADD_LDISTRIB; RING_PRODUCT]);;

let ABC_SPLIT_TOTAL_DEGREE_DISP = prove
 (`!(r:A ring) (s:num) (U:V->(V#num->num)->A) (k:V->num).
        (!i. U i IN ring_carrier(abc_witt_wp r s)) /\ FINITE(monomial_vars k)
        ==> poly_deg (abc_witt_wp r s) (abc_split_disp r s U k) <=
            monomial_deg k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:num`; `U:V->(V#num->num)->A`; `&1`;
    `\x:real f:(V->num)->(V#num->num)->A.
       &(poly_deg (abc_witt_wp r s) f) <= x`;
    `k:V->num`] ABC_SPLIT_DISP_INDUCTION) THEN
  ASM_SMT_TAC[POLY_DEG_1; POLY_DEG_SUB_LE; RING_POLYNOMIAL_CONST;
    RING_POLYNOMIAL_VAR; POLY_DEG_CONST; POLY_DEG_VAR; POLY_DEG_MUL_LE;
    RING_POLYNOMIAL; abc_split_mixed]);;

let ABC_SPLIT_DEG_HASSE_LEMMA = prove
 (`!(r:A ring) (k:V->num) p.
        ring_polynomial r p /\ ~(tr_mv_polynomial_hasse r k p = poly_0 r)
        ==> poly_deg r (tr_mv_polynomial_hasse r k p) + monomial_deg k <=
            poly_deg r p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n:V->num.
      ~(tr_mv_polynomial_hasse (r:A ring) (k:V->num) (p:(V->num)->A) n =
        ring_0 r)
      ==> monomial_deg n + monomial_deg k <= poly_deg r p`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries; INFINITE; MONOMIAL_VARS_MUL;
     FINITE_UNION; MONOMIAL_DEG_MUL; monomial; POLY_DEG_LE_EQ;
       tr_mv_polynomial_hasse; RING_MUL_RZERO; RING_OF_NUM];
    ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE
   `!a b c:num. a <= c - b /\ b <= c ==> a + b <= c`) THEN
  ASM_SMT_TAC[POLY_DEG_LE; RING_POLYNOMIAL;
    TR_MV_POLYNOMIAL_HASSE_IN_POLY_RING; FUN_EQ_THM; poly_0; poly_const]);;

let ABC_SPLIT_TOTAL_DEGREE_HASSE_QUOT = prove
 (`!(r:A ring) (h:(V->num)->A) (g:(V->num)->A) (q:(V->num)->A) (k:V->num).
        integral_domain r /\
        ring_polynomial r h /\ ring_polynomial r g /\ ring_polynomial r q /\
        ~(tr_mv_polynomial_hasse r k (poly_mul r h g) = poly_0 r) /\
        tr_mv_polynomial_hasse r k (poly_mul r h g) = poly_mul r h q
        ==> poly_deg r q + monomial_deg k <= poly_deg r g`,
  ASM_SMT_TAC[POLY_MUL_0; ABC_SPLIT_DEG_HASSE_LEMMA; RING_POLYNOMIAL_MUL;
    POLY_DEG_MUL]);;
