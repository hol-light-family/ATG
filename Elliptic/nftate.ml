(* ========================================================================= *)
(* Models of an elliptic curve that are isomorphic over a field k            *)
(* (nf_ec_model): the coefficients of the new model under a change of        *)
(* variables (NF_EC_COV_EQ), and its discriminant is nonzero when that of    *)
(* the old one is (NF_EC_MODEL_DISC). Valuation tools at a nonzero prime P   *)
(* of the ring of integers of a number field (nf_pmult k P n: v_P >= n):     *)
(* roots of powers (NTA_PMULT_POW_REV) and cancelling an element of          *)
(* valuation 1 (NTC_PMULT_UNIT_CANCEL).                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 228 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfreduce.ml";;
needs "Elliptic/kodaira.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nftate_iface = !the_interface;;
let ellport_nftate_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Models isomorphic over k.                                                 *)

let nf_ec_model = new_definition
 `nf_ec_model (k:A ring) (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) <=>
        ?u r s t. u IN ring_carrier k /\ r IN ring_carrier k /\
                  s IN ring_carrier k /\ t IN ring_carrier k /\
                  ~(u = ring_0 k) /\
                  ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)`;;

(* ------------------------------------------------------------------------- *)
(* Changes of variables over a field: the coefficients of the new model,     *)
(* and models isomorphic over k.                                             *)
(* ------------------------------------------------------------------------- *)

let NF_EC_COV_CARRIER = prove
 (`!k:A ring a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> b1 IN ring_carrier k /\ b2 IN ring_carrier k /\
            b3 IN ring_carrier k /\ b4 IN ring_carrier k /\
            b6 IN ring_carrier k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_cov; PAIR_EQ] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let NTP_DIV_EQ = prove
 (`!k x y d:A.
        field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        d IN ring_carrier k /\ ~(d = ring_0 k)
        ==> (ring_div k x d = y <=> ring_mul k d y = x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN SPEC_TAC(`ring_inv k d:A`,`e:A`) THEN
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  RING_TAC);;

let NF_EC_COV_EQ = prove
 (`!k:A ring a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k
        ==> (ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) <=>
             ring_mul k u b1 =
             ring_add k a1 (ring_mul k (ring_of_num k 2) s) /\
             ring_mul k (ring_pow k u 2) b2 =
             ring_sub k
              (ring_add k (ring_sub k a2 (ring_mul k s a1))
                          (ring_mul k (ring_of_num k 3) r))
              (ring_pow k s 2) /\
             ring_mul k (ring_pow k u 3) b3 =
             ring_add k (ring_add k a3 (ring_mul k r a1))
                        (ring_mul k (ring_of_num k 2) t) /\
             ring_mul k (ring_pow k u 4) b4 =
             ring_sub k
              (ring_add k
                (ring_sub k
                  (ring_add k (ring_sub k a4 (ring_mul k s a3))
                              (ring_mul k (ring_of_num k 2)
                                          (ring_mul k r a2)))
                  (ring_mul k (ring_add k t (ring_mul k r s)) a1))
                (ring_mul k (ring_of_num k 3) (ring_pow k r 2)))
              (ring_mul k (ring_of_num k 2) (ring_mul k s t)) /\
             ring_mul k (ring_pow k u 6) b6 =
             ring_sub k
              (ring_sub k
                (ring_sub k
                  (ring_add k
                    (ring_add k (ring_add k a6 (ring_mul k r a4))
                                (ring_mul k (ring_pow k r 2) a2))
                    (ring_pow k r 3))
                  (ring_mul k t a3))
                (ring_pow k t 2))
              (ring_mul k r (ring_mul k t a1)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_cov; PAIR_EQ] THEN
  REPEAT(MATCH_MP_TAC(TAUT `(a <=> b) /\ (c <=> d) ==> (a /\ c <=> b /\ d)`)
         THEN CONJ_TAC) THEN
  MATCH_MP_TAC NTP_DIV_EQ THEN ASM_SIMP_TAC[FIELD_POW_EQ_0] THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let NF_EC_MODEL_DISC = prove
 (`!k:A ring a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> b1 IN ring_carrier k /\ b2 IN ring_carrier k /\
            b3 IN ring_carrier k /\ b4 IN ring_carrier k /\
            b6 IN ring_carrier k /\
            ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_ec_model] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NF_EC_COV_CARRIER) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `ec_disc(k:A ring,a1,a2,a3,a4,a6) IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_div; INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_INV; RING_POW; FIELD_INV_EQ_0; FIELD_POW_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Valuation tools.                                                          *)
(* ------------------------------------------------------------------------- *)

let NTA_PMULT_POW_REV = prove
 (`!k:A ring P x n m j.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ x IN ring_carrier k /\
        nf_pmult k P m (ring_pow k x n) /\ n * j < m + n
        ==> nf_pmult k P j x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[NF_PMULT_ZERO] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  UNDISCH_TAC `nf_pmult k P m (ring_pow k (x:A) n)` THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION; RING_POW; FIELD_POW_EQ_0;
               NUMBER_FIELD_VALUATION_POW] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&n * (dedekind_valuation (ring_of_integers k,k) I P (x:A) + &1) <= &n * &j`
  MP_TAC THENL
   [MATCH_MP_TAC INT_LE_LMUL THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[INT_OF_NUM_MUL]);;

let NTA_RING_SUB_SUB = prove
 (`!f:A ring x z.
        x IN ring_carrier f /\ z IN ring_carrier f
        ==> ring_add f x (ring_sub f z x) = z /\
            ring_sub f z (ring_sub f z x) = x`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Valuation facts: cancelling an element of valuation 1.                    *)
(* ------------------------------------------------------------------------- *)

let NTC_PMULT_UNIT_CANCEL = prove
 (`!k:A ring P n a x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pmult k P 1 a /\ ~nf_pmult k P 2 a /\ x IN ring_carrier k /\
        nf_pmult k P (n + 1) (ring_mul k a x)
        ==> nf_pmult k P n x`,
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; NFF_PMULT_CARRIER; NF_PMULT_ZERO;
    INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; NF_PMULT_VALUATION;
    NUMBER_FIELD_VALUATION_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Basic facts: the invariants c4 and Delta lie in k.                        *)
(* ------------------------------------------------------------------------- *)

let NTS_INVARIANTS_CARRIER = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k
        ==> ec_c4(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
            ec_disc(k,a1,a2,a3,a4,a6) IN ring_carrier k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  RING_CARRIER_TAC);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nftate_iface;;
type_invention_error := ellport_nftate_tie;;
