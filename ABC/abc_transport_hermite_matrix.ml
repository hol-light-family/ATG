(* ========================================================================= *)
(* Integral Hermite transport matrix: the node-change matrix of Section 7 of *)
(* the paper with a per-node change of input basis, to keep it integral.     *)
(* Taylor sampling at the nodes x, x+1, ..., x+m-1 through order nu-1        *)
(* determines a polynomial of degree below m nu over a field when the nodes  *)
(* are distinct. For each input slot j = (a,b) the integral polynomial       *)
(* abc_transport_hermite_fundamental r m nu j = (X - a)^b times the product  *)
(* over the other nodes k of (X - k)^nu has samples vanishing at every other *)
(* input node and a triangular block at its own node;                        *)
(* abc_transport_hermite_matrix r m nu x samples these polynomials at the    *)
(* output nodes starting at x.                                               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Polynomials are those of Library/ringtheory.ml in one variable:         *)
(*   elements of poly_ring r (:1), X = poly_var r one, a                     *)
(*   constant a is poly_const r a, the coefficient of X^k in f is coeff k f, *)
(*   and f(X + a) is poly_taylor_shift r a f of Library/poly_root_count.ml.  *)
(* - The slots are the set abc_transport_hermite_slot m nu of pairs (a,b)    *)
(*   with a < m and b < nu; a natural number a in the ring is                *)
(*   ring_of_num r a.                                                        *)
(* - Sampling at the nodes starting at x is the function                     *)
(*   abc_transport_hermite_sample r x f j (the sample of f at the slot j).   *)
(*   The size parameters m nu are arguments of                               *)
(*   abc_transport_hermite_fundamental and abc_transport_hermite_matrix.     *)
(* - The polynomials of degree below n are the set                           *)
(*   abc_transport_hermite_degree_lt r n of polynomials whose coefficients   *)
(*   vanish from n on. That sampling is injective on the polynomials of      *)
(*   degree below m nu is ABC_TRANSPORT_HERMITE_KER_SAMPLE_LT (such a        *)
(*   polynomial with zero samples is zero).                                  *)
(*   ABC_TRANSPORT_HERMITE_FUNDAMENTAL_DEGREE (degree below m nu) is         *)
(*   membership in abc_transport_hermite_degree_lt.                          *)
(* - That the nodes are distinct is the injectivity of ring_of_num k on the  *)
(*   numbers below m. ABC_TRANSPORT_HERMITE_MATRIX_MAP (a ring homomorphism  *)
(*   fh takes the matrix at x to the matrix at fh x) is stated entrywise.    *)
(* - ABC_TRANSPORT_HERMITE_INDEPENDENT_TRIANGLE (a family v in a module over *)
(*   a field, separated by functionals d i of increasing weight, is linearly *)
(*   independent) is stated for a module (G,e) of Algebra/modules.ml over a  *)
(*   field k, a family v on a finite index set s and functionals d i that    *)
(*   are module homomorphisms to ring_module k; linear independence is       *)
(*   written out (a vanishing combination has zero coefficients).            *)
(* - ABC_TRANSPORT_HERMITE_DET_NE_ZERO (over a field) and                    *)
(*   ABC_TRANSPORT_HERMITE_DET_NE_ZERO_INT use ring_det over the slot set.   *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 29 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/poly_root_count.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Slots, samples, fundamental polynomials and the matrix.                   *)
(* ------------------------------------------------------------------------- *)

let abc_transport_hermite_slot = new_definition
 `abc_transport_hermite_slot (m:num) (nu:num) =
        {a:num | a < m} CROSS {b:num | b < nu}`;;

let abc_transport_hermite_sample = new_definition
 `abc_transport_hermite_sample (r:A ring) (x:A) (f:(1->num)->A) (j:num#num) =
        coeff (SND j)
          (poly_taylor_shift r (ring_add r x (ring_of_num r (FST j))) f)`;;

let abc_transport_hermite_fundamental = new_definition
 `abc_transport_hermite_fundamental (r:A ring) (m:num) (nu:num) (j:num#num) =
        ring_mul (poly_ring r (:1))
          (ring_pow (poly_ring r (:1))
             (poly_sub r (poly_var r one)
                (poly_const r (ring_of_num r (FST j))))
             (SND j))
          (ring_product (poly_ring r (:1)) ({k | k < m} DELETE FST j)
             (\k. ring_pow (poly_ring r (:1))
                    (poly_sub r (poly_var r one)
                       (poly_const r (ring_of_num r k)))
                    nu))`;;

let abc_transport_hermite_matrix = new_definition
 `abc_transport_hermite_matrix (r:A ring) (m:num) (nu:num) (x:A) =
        \i j. abc_transport_hermite_sample r x
                (abc_transport_hermite_fundamental r m nu j) i`;;

let abc_transport_hermite_degree_lt = new_definition
 `abc_transport_hermite_degree_lt (r:A ring) (n:num) =
        {f | f IN ring_carrier(poly_ring r (:1)) /\
             !k. n <= k ==> coeff k f = ring_0 r}`;;

(* ------------------------------------------------------------------------- *)
(* Injectivity of sampling below the sample count (over a field).            *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_HERMITE_POLY_OF_IN = prove
 (`!(r:A ring) p. p IN ring_carrier(poly_ring r (:1)) ==> ring_polynomial r p`,
  MATCH_ACCEPT_TAC POLY_RING_IMP_POLYNOMIAL);;

let ABC_TRANSPORT_HERMITE_KER_SAMPLE_LT = prove
 (`!(k:A ring) m nu x f.
        field k /\
        (!i j. i < m /\ j < m /\ ring_of_num k i = ring_of_num k j
               ==> i = j) /\
        x IN ring_carrier k /\
        f IN abc_transport_hermite_degree_lt k (m * nu) /\
        (!j. j IN abc_transport_hermite_slot m nu
             ==> abc_transport_hermite_sample k x f j = ring_0 k)
        ==> f = poly_0 k`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_transport_hermite_degree_lt; IN_ELIM_THM] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [GSYM FUN_EQ_COEFF] THEN REWRITE_TAC[COEFF_POLY_0] THEN
  ASM_CASES_TAC `f:(1->num)->A = poly_0 (k:A ring)` THENL
   [ASM_REWRITE_TAC[COEFF_POLY_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `{a:num | a < m}`;
                 `\a:num. ring_add k x (ring_of_num k a):A`; `\a:num. nu:num`;
                 `f:(1->num)->A`] POLY_ROOT_COUNT_SHIFT) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_OF_NUM];
      ASM_SMT_TAC[FIELD_UNIT; RING_SUB; RING_ADD; RING_OF_NUM; RING_SUB_EQ_0;
        RING_ADD_LCANCEL];
      MAP_EVERY X_GEN_TAC [`a:num`; `n:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(a:num,n:num)`) THEN
      ASM_REWRITE_TAC[abc_transport_hermite_slot; IN_CROSS; IN_ELIM_THM;
                      abc_transport_hermite_sample]];
    ALL_TAC] THEN
  ASM_SMT_TAC[NSUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
    POLY_DEG_GE_COEFF_EQ; ABC_TRANSPORT_HERMITE_POLY_OF_IN]);;

(* ------------------------------------------------------------------------- *)
(* Change of coefficients, degrees, vanishing off the own node.              *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_HERMITE_FUND_IN = prove
 (`!(r:A ring) m nu j.
        abc_transport_hermite_fundamental r m nu j IN
        ring_carrier(poly_ring r (:1))`,
  ASM_SMT_TAC[abc_transport_hermite_fundamental; RING_MUL; RING_PRODUCT;
    RING_POW; POLY_X_MINUS_A_IN_CARRIER; RING_OF_NUM]);;

let ABC_TRANSPORT_HERMITE_LK_DEGLT_PROPS = prove
 (`!(k:A ring) n p q a.
        p IN abc_transport_hermite_degree_lt k n /\
        q IN abc_transport_hermite_degree_lt k n /\ a IN ring_carrier k
        ==> ring_0(poly_ring k (:1)) IN abc_transport_hermite_degree_lt k n /\
            ring_neg (poly_ring k (:1)) p IN
            abc_transport_hermite_degree_lt k n /\
            ring_add (poly_ring k (:1)) p q IN
            abc_transport_hermite_degree_lt k n /\
            ring_mul (poly_ring k (:1)) (poly_const k a) p IN
            abc_transport_hermite_degree_lt k n`,
  REWRITE_TAC[abc_transport_hermite_degree_lt; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL; POLY_CONST] THEN
  ASM_SMT_TAC[POLY_RING_CLAUSES; COEFF_POLY_0; COEFF_POLY_NEG; COEFF_POLY_ADD;
    RING_NEG_0; RING_ADD_LZERO; RING_POLYNOMIAL_IMP_POWERSERIES;
    ABC_TRANSPORT_HERMITE_POLY_OF_IN; COEFF_POLY_LMUL; RING_MUL_RZERO]);;

let ABC_TRANSPORT_HERMITE_FUND_MAP = prove
 (`!(r:A ring) (r':B ring) (fh:A->B) m nu j.
        ring_homomorphism(r,r') fh
        ==> fh o abc_transport_hermite_fundamental r m nu j =
            abc_transport_hermite_fundamental r' m nu j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. (fh:A->B) o
        poly_sub r (poly_var r one) (poly_const r (ring_of_num r a)) =
        poly_sub r' (poly_var r' one) (poly_const r' (ring_of_num r' a))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_COMPOSE_HOMOMORPHISM_SUB; RING_POLYNOMIAL_VAR;
      POLY_COMPOSE_HOMOMORPHISM_VAR; POLY_COMPOSE_HOMOMORPHISM_CONST;
      RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL_CONST; RING_OF_NUM] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "ph" o ISPEC `(:1)` o
    MATCH_MP RING_HOMOMORPHISM_POLY_RINGS) THEN
  USE_THEN "ph" (fun th -> ASM_SIMP_TAC[abc_transport_hermite_fundamental;
    BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th);
    BETA_RULE(MATCH_MP RING_HOMOMORPHISM_POW th);
    BETA_RULE(MATCH_MP RING_HOMOMORPHISM_PRODUCT th); RING_POW; RING_PRODUCT;
    POLY_X_MINUS_A_IN_CARRIER; RING_OF_NUM; FINITE_DELETE;
    FINITE_NUMSEG_LT]) THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[RING_PRODUCT_EQ; o_THM; RING_OF_NUM;
    POLY_X_MINUS_A_IN_CARRIER; RING_HOMOMORPHISM_POW]);;

let ABC_TRANSPORT_HERMITE_MATRIX_MAP = prove
 (`!(r:A ring) (r':B ring) (fh:A->B) m nu x i j.
        ring_homomorphism(r,r') fh /\ x IN ring_carrier r
        ==> fh(abc_transport_hermite_matrix r m nu x i j) =
            abc_transport_hermite_matrix r' m nu (fh x) i j`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_transport_hermite_matrix; abc_transport_hermite_sample] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM COEFF_COMPOSE] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[POLY_TAYLOR_SHIFT_COMPOSE; RING_ADD; RING_OF_NUM;
    ABC_TRANSPORT_HERMITE_FUND_IN; ABC_TRANSPORT_HERMITE_FUND_MAP] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_OF_NUM;
    RING_HOMOMORPHISM_RING_OF_NUM]);;

let ABC_TRANSPORT_HERMITE_SLOT_BOUND = prove
 (`!m nu j.
        j IN abc_transport_hermite_slot m nu
        ==> SND j + (m - 1) * nu < m * nu`,
  ASM_SMT_TAC[abc_transport_hermite_slot; IN_CROSS]);;

let ABC_TRANSPORT_HERMITE_XA_DEG = prove
 (`!(r:A ring) a.
        a IN ring_carrier r
        ==> poly_deg r (poly_sub r (poly_var r one) (poly_const r a)) <= 1`,
  ASM_SMT_TAC[POLY_DEG_SUB_LE; RING_POLYNOMIAL_VAR;
    RING_POLYNOMIAL_CONST; POLY_DEG_VAR; POLY_DEG_CONST]);;

let ABC_TRANSPORT_HERMITE_XA_POW_DEG = prove
 (`!(r:A ring) a n.
        a IN ring_carrier r
        ==> poly_deg r (ring_pow (poly_ring r (:1))
                          (poly_sub r (poly_var r one) (poly_const r a)) n)
            <= n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
  TRANS_TAC LE_TRANS `n * poly_deg (r:A ring) (poly_sub r (poly_var r one)
    (poly_const r a))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[POLY_DEG_POW_LE; ABC_TRANSPORT_HERMITE_POLY_OF_IN;
     POLY_X_MINUS_A_IN_CARRIER];
    GEN_REWRITE_TAC RAND_CONV [ARITH_RULE `n = n * 1`] THEN
    MATCH_MP_TAC LE_MULT2 THEN
    ASM_SIMP_TAC[LE_REFL; ABC_TRANSPORT_HERMITE_XA_DEG]]);;

let ABC_TRANSPORT_HERMITE_XA_SHIFT = prove
 (`!(r:A ring) c a.
        c IN ring_carrier r /\ a IN ring_carrier r
        ==> poly_taylor_shift r c
              (poly_sub r (poly_var r one) (poly_const r a)) =
            poly_sub r (poly_var r one) (poly_const r (ring_sub r a c))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `c:A`] RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o ISPECL
   [`poly_var (r:A ring) one`; `poly_const (r:A ring) a:(1->num)->A`] o
   MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  ASM_SIMP_TAC[POLY_VAR; POLY_CONST; IN_UNIV; POLY_RING_CLAUSES;
    POLY_TAYLOR_SHIFT_VAR; POLY_TAYLOR_SHIFT_CONST] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM FUN_EQ_COEFF; COEFF_POLY_SUB; COEFF_POLY_ADD;
    COEFF_POLY_VAR; COEFF_POLY_CONST] THEN
  GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN RING_TAC);;

let ABC_TRANSPORT_HERMITE_FUNDAMENTAL_DEGREE = prove
 (`!(r:A ring) m nu j.
        j IN abc_transport_hermite_slot m nu
        ==> abc_transport_hermite_fundamental r m nu j IN
            abc_transport_hermite_degree_lt r (m * nu)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_transport_hermite_degree_lt; IN_ELIM_THM;
              ABC_TRANSPORT_HERMITE_FUND_IN] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN MATCH_MP_TAC COEFF_ABOVE_DEG THEN
  SIMP_TAC[ABC_TRANSPORT_HERMITE_POLY_OF_IN;
    ABC_TRANSPORT_HERMITE_FUND_IN] THEN
  TRANS_TAC LTE_TRANS `m * nu` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC LET_TRANS `SND(j:num#num) + (m - 1) * nu` THEN
  ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_SLOT_BOUND;
    abc_transport_hermite_fundamental] THEN
  TRANS_TAC LE_TRANS `poly_deg (r:A ring) (ring_pow (poly_ring r (:1))
    (poly_sub r (poly_var r one) (poly_const r (ring_of_num r
    (FST(j:num#num))))) (SND j)) + poly_deg r (ring_product (poly_ring r (:1))
    ({k | k < m} DELETE FST j) (\k. ring_pow (poly_ring r (:1)) (poly_sub r
    (poly_var r one) (poly_const r (ring_of_num r k))) nu))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[POLY_RING_CLAUSES; POLY_DEG_MUL_LE;
     ABC_TRANSPORT_HERMITE_POLY_OF_IN; RING_POW; RING_PRODUCT;
     POLY_X_MINUS_A_IN_CARRIER; RING_OF_NUM];
    ALL_TAC] THEN
  MATCH_MP_TAC LE_ADD2 THEN CONJ_TAC THENL
   [SIMP_TAC[ABC_TRANSPORT_HERMITE_XA_POW_DEG; RING_OF_NUM]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS `nsum ({k | k < m} DELETE FST(j:num#num)) (\k. nu)` THEN
  CONJ_TAC THENL
   [TRANS_TAC LE_TRANS `nsum ({k | k < m} DELETE FST(j:num#num)) (\k. poly_deg
      (r:A ring) (ring_pow (poly_ring r (:1)) (poly_sub r (poly_var r one)
      (poly_const r (ring_of_num r k))) nu))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[POLY_DEG_RING_PRODUCT_LE; FINITE_DELETE; FINITE_NUMSEG_LT;
        RING_POW; POLY_X_MINUS_A_IN_CARRIER; RING_OF_NUM];
      ASM_SMT_TAC[NSUM_LE; FINITE_DELETE; FINITE_NUMSEG_LT; RING_OF_NUM;
        ABC_TRANSPORT_HERMITE_XA_POW_DEG]];
    ALL_TAC] THEN
  SIMP_TAC[NSUM_CONST; FINITE_DELETE; FINITE_NUMSEG_LT; CARD_DELETE;
           CARD_NUMSEG_LT] THEN
  ASM_SMT_TAC[abc_transport_hermite_slot; IN_CROSS]);;

let ABC_TRANSPORT_HERMITE_FUNDAMENTAL_OFF = prove
 (`!(r:A ring) m nu i j.
        i IN abc_transport_hermite_slot m nu /\
        j IN abc_transport_hermite_slot m nu /\ ~(FST i = FST j)
        ==> abc_transport_hermite_sample r (ring_0 r)
              (abc_transport_hermite_fundamental r m nu j) i = ring_0 r`,
  REWRITE_TAC[FORALL_PAIR_THM; abc_transport_hermite_slot; IN_CROSS;
              IN_ELIM_THM; abc_transport_hermite_sample] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `m:num`; `nu:num`; `a:num`; `b:num`; `c:num`; `d:num`] THEN
  STRIP_TAC THEN
  SIMP_TAC[RING_ADD_LZERO; RING_OF_NUM] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_of_num r a:A`;
                 `abc_transport_hermite_fundamental (r:A ring) m nu (c,d)`;
                 `nu:num`]
         POLY_TAYLOR_SHIFT_DIVIDES) THEN
  REWRITE_TAC[RING_OF_NUM] THEN
  MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a <=> b) ==> c`) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[abc_transport_hermite_fundamental] THEN
  MATCH_MP_TAC RING_DIVIDES_LMUL THEN
  SIMP_TAC[RING_POW; POLY_X_MINUS_A_IN_CARRIER; RING_OF_NUM] THEN
  MP_TAC(ISPECL [`poly_ring r (:1):((1->num)->A)ring`;
                 `\k. ring_pow (poly_ring r (:1))
                        (poly_sub r (poly_var r one)
                           (poly_const r (ring_of_num r k:A))) nu`;
                 `{a:num}`; `{k:num | k < m} DELETE c`]
         RING_DIVIDES_PRODUCT_SUBSET) THEN
  ASM_SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG_LT; SING_SUBSET; IN_DELETE;
               IN_ELIM_THM; RING_PRODUCT_SING; RING_POW;
               POLY_X_MINUS_A_IN_CARRIER; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Linear independence via triangular dual functionals.                      *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_HERMITE_INDEPENDENT_TRIANGLE = prove
 (`!(k:A ring) (G:B group) (e:A->B->B) (s:I->bool) (v:I->B) (w:I->num)
    (d:I->B->A).
        field k /\ module k (G,e) /\ FINITE s /\
        (!i. i IN s ==> v i IN group_carrier G) /\
        (!i. i IN s ==> module_homomorphism k ((G,e),ring_module k) (d i)) /\
        (!i. i IN s ==> ~(d i (v i) = ring_0 k)) /\
        (!i j. i IN s /\ j IN s /\ ~(i = j) /\ w i <= w j
               ==> d i (v j) = ring_0 k)
        ==> !c. (!i. i IN s ==> c i IN ring_carrier k) /\
                group_sum G s (\i. e (c i) (v i)) = group_id G
                ==> !i. i IN s ==> c i = ring_0 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tri"))))))) THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n i. i IN s /\ (w:I->num) i = n ==> (c:I->A) i = ring_0 k`
    (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `i:I` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN
   `!j:I. j IN s ==> (e:A->B->B) ((c:I->A) j) ((v:I->B) j) IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[module_def];
    ALL_TAC] THEN
  USE_THEN "hom" (STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_module; module_homomorphism] o
    C MATCH_MP (ASSUME `(i:I) IN s`)) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G ==> (d:I->B->A) i x IN ring_carrier k`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(d:I->B->A) i (group_sum G s (\j. (e:A->B->B) ((c:I->A) j) ((v:I->B) j))) =
    ring_mul k (c i) (d i (v i))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`G:B group`; `ring_additive_group(k:A ring)`;
                   `(d:I->B->A) i`; `s:I->bool`;
                   `\j:I. (e:A->B->B) ((c:I->A) j) ((v:I->B) j)`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; o_DEF] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k s (\j:I. if j = i
                          then ring_mul k ((c:I->A) i)
                                 ((d:I->B->A) i ((v:I->B) i))
                          else ring_0 k)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LZERO; RING_MUL_RZERO];
      REWRITE_TAC[RING_SUM_DELTA] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_OF_ID; RING_ADDITIVE_GROUP;
    FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The determinant does not vanish.                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_HERMITE_SAMPLE_IN = prove
 (`!(r:A ring) x f j. abc_transport_hermite_sample r x f j IN ring_carrier r`,
  ASM_SMT_TAC[abc_transport_hermite_sample; COEFF_IN_CARRIER;
    RING_POLYNOMIAL_IMP_POWERSERIES; ABC_TRANSPORT_HERMITE_POLY_OF_IN;
    POLY_TAYLOR_SHIFT_IN_CARRIER]);;

let ABC_TRANSPORT_HERMITE_SAMPLE_ADD = prove
 (`!(r:A ring) x p q j.
        x IN ring_carrier r /\ p IN ring_carrier(poly_ring r (:1)) /\
        q IN ring_carrier(poly_ring r (:1))
        ==> abc_transport_hermite_sample r x
              (ring_add (poly_ring r (:1)) p q) j =
            ring_add r (abc_transport_hermite_sample r x p j)
                       (abc_transport_hermite_sample r x q j)`,
  ASM_SMT_TAC[abc_transport_hermite_sample;
    RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT; RING_ADD; RING_OF_NUM;
    RING_HOMOMORPHISM_ADD; POLY_RING_CLAUSES; COEFF_POLY_ADD]);;

let ABC_TRANSPORT_HERMITE_SAMPLE_CMUL = prove
 (`!(r:A ring) x c p j.
        x IN ring_carrier r /\ c IN ring_carrier r /\
        p IN ring_carrier(poly_ring r (:1))
        ==> abc_transport_hermite_sample r x
              (ring_mul (poly_ring r (:1)) (poly_const r c) p) j =
            ring_mul r c (abc_transport_hermite_sample r x p j)`,
  ASM_SMT_TAC[abc_transport_hermite_sample;
    RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT; RING_ADD; RING_OF_NUM;
    RING_HOMOMORPHISM_MUL; POLY_TAYLOR_SHIFT_CONST;
    POLY_RING_CLAUSES; COEFF_POLY_LMUL; RING_POLYNOMIAL_IMP_POWERSERIES;
    ABC_TRANSPORT_HERMITE_POLY_OF_IN; POLY_TAYLOR_SHIFT_IN_CARRIER]);;

let ABC_TRANSPORT_HERMITE_SAMPLE_SUM = prove
 (`!(r:A ring) x (s:K->bool) c f j.
        FINITE s /\ x IN ring_carrier r /\
        (!i. i IN s
             ==> c i IN ring_carrier r /\
                 f i IN ring_carrier(poly_ring r (:1)))
        ==> abc_transport_hermite_sample r x
              (ring_sum (poly_ring r (:1)) s
                 (\i. ring_mul (poly_ring r (:1)) (poly_const r (c i)) (f i)))
              j =
            ring_sum r s
              (\i. ring_mul r (c i) (abc_transport_hermite_sample r x (f i)
                j))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r s
      (\i. abc_transport_hermite_sample r x
             (ring_mul (poly_ring r (:1)) (poly_const r ((c:K->A) i))
                (f i)) j)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[abc_transport_hermite_sample] THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `ring_add r x (ring_of_num r (FST(j:num#num))):A`]
      RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT) THEN
    ASM_SIMP_TAC[RING_ADD; RING_OF_NUM] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th;
                                      RING_MUL; POLY_CONST]) THEN
    REWRITE_TAC[o_DEF] THEN
    ASM_SMT_TAC[COEFF_POLY_SUM; ABC_TRANSPORT_HERMITE_POLY_OF_IN;
      POLY_TAYLOR_SHIFT_IN_CARRIER];
    MATCH_MP_TAC RING_SUM_EQ THEN
    ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_SAMPLE_CMUL]]);;

let ABC_TRANSPORT_HERMITE_TAYLOR_FUND = prove
 (`!(r:A ring) m nu j.
        poly_taylor_shift r (ring_of_num r (FST j))
          (abc_transport_hermite_fundamental r m nu j) =
        ring_mul (poly_ring r (:1))
          (ring_pow (poly_ring r (:1)) (poly_var r one) (SND j))
          (poly_taylor_shift r (ring_of_num r (FST j))
             (ring_product (poly_ring r (:1)) ({k | k < m} DELETE FST j)
                (\k. ring_pow (poly_ring r (:1))
                       (poly_sub r (poly_var r one)
                          (poly_const r (ring_of_num r k)))
                       nu)))`,
  ASM_SMT_TAC[abc_transport_hermite_fundamental;
    RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT; RING_OF_NUM; RING_HOMOMORPHISM_MUL;
    RING_HOMOMORPHISM_POW; RING_POW; RING_PRODUCT; POLY_X_MINUS_A_IN_CARRIER;
    POLY_TAYLOR_SHIFT_X_MINUS_A]);;

let ABC_TRANSPORT_HERMITE_SAMPLE_OWN = prove
 (`!(r:A ring) m nu j n.
        abc_transport_hermite_sample r (ring_0 r)
          (abc_transport_hermite_fundamental r m nu j) (FST j,n) =
        if n < SND j then ring_0 r
        else coeff (n - SND j)
               (poly_taylor_shift r (ring_of_num r (FST j))
                  (ring_product (poly_ring r (:1)) ({k | k < m} DELETE FST j)
                     (\k. ring_pow (poly_ring r (:1))
                            (poly_sub r (poly_var r one)
                               (poly_const r (ring_of_num r k)))
                            nu)))`,
  ASM_SMT_TAC[abc_transport_hermite_sample; RING_ADD_LZERO; RING_OF_NUM;
    ABC_TRANSPORT_HERMITE_TAYLOR_FUND; POLY_RING_CLAUSES;
    COEFF_POLY_VARPOW_MUL; RING_POLYNOMIAL_IMP_POWERSERIES;
    ABC_TRANSPORT_HERMITE_POLY_OF_IN; POLY_TAYLOR_SHIFT_IN_CARRIER]);;

let ABC_TRANSPORT_HERMITE_COEFF0_HOM = prove
 (`!(r:A ring) a.
        a IN ring_carrier r
        ==> ring_homomorphism (poly_ring r (:1),r)
              (\p. coeff 0 (poly_taylor_shift r a p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\p. coeff 0 (poly_taylor_shift r a p)) =
    (\q. poly_eval r q (ring_0 r)) o poly_taylor_shift (r:A ring) a`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[o_THM; POLY_EVAL_AT_0;
     POLY_TAYLOR_SHIFT_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT;
      RING_HOMOMORPHISM_POLY_EVAL; RING_0]]);;

let ABC_TRANSPORT_HERMITE_DIAG = prove
 (`!(k:A ring) m nu j.
        field k /\
        (!i j. i < m /\ j < m /\ ring_of_num k i = ring_of_num k j
               ==> i = j) /\
        j IN abc_transport_hermite_slot m nu
        ==> ~(abc_transport_hermite_sample k (ring_0 k)
                (abc_transport_hermite_fundamental k m nu j) j = ring_0 k)`,
  REWRITE_TAC[FORALL_PAIR_THM; abc_transport_hermite_slot; IN_CROSS;
              IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:A ring`; `m:num`; `nu:num`; `a:num`; `b:num`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[REWRITE_RULE[] (SPECL [`k:A ring`; `m:num`; `nu:num`;
    `(a:num,b:num)`; `b:num`] ABC_TRANSPORT_HERMITE_SAMPLE_OWN); LT_REFL;
    SUB_REFL] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_num k a:A`]
    ABC_TRANSPORT_HERMITE_COEFF0_HOM) THEN
  REWRITE_TAC[RING_OF_NUM] THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_PRODUCT (ASSUME
      `ring_homomorphism (poly_ring k (:1),k)
         (\p. coeff 0 (poly_taylor_shift k (ring_of_num k a) p):A)`)))
    o lhand o rand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG_LT; RING_POW;
             POLY_X_MINUS_A_IN_CARRIER; RING_OF_NUM];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
    FINITE_DELETE; FINITE_NUMSEG_LT; o_THM; NOT_EXISTS_THM; IN_DELETE;
    IN_ELIM_THM] THEN
  X_GEN_TAC `c:num` THEN
  REWRITE_TAC[TAUT `~(p /\ q) <=> p ==> ~q`] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_POW th);
    POLY_X_MINUS_A_IN_CARRIER; RING_OF_NUM]) THEN
  SIMP_TAC[ABC_TRANSPORT_HERMITE_XA_SHIFT; RING_OF_NUM; COEFF_POLY_SUB;
    COEFF_POLY_VAR; COEFF_POLY_CONST; ARITH] THEN
  ASM_SMT_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB;
    RING_OF_NUM; RING_0; RING_RULE
     `ring_sub r (ring_0 r) (ring_sub r c a) = ring_0 r <=> a:A = c`]);;

let ABC_TRANSPORT_HERMITE_DET_NE_ZERO = prove
 (`!(k:A ring) m nu x.
        field k /\
        (!i j. i < m /\ j < m /\ ring_of_num k i = ring_of_num k j
               ==> i = j) /\
        x IN ring_carrier k
        ==> ~(ring_det k (abc_transport_hermite_slot m nu)
                (abc_transport_hermite_matrix k m nu x) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(abc_transport_hermite_slot m nu)` ASSUME_TAC THENL
   [SIMP_TAC[abc_transport_hermite_slot; FINITE_CROSS; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_DET_INDEPENDENT_COLUMNS THEN
  ASM_REWRITE_TAC[abc_transport_hermite_matrix;
                  ABC_TRANSPORT_HERMITE_SAMPLE_IN] THEN
  X_GEN_TAC `c:num#num->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sum (poly_ring k (:1)) (abc_transport_hermite_slot m nu)
      (\j. ring_mul (poly_ring k (:1)) (poly_const k ((c:num#num->A) j))
             (abc_transport_hermite_fundamental k m nu j)) = poly_0 k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_TRANSPORT_HERMITE_KER_SAMPLE_LT THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `nu:num`; `x:A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(BETA_RULE(ISPECL
       [`poly_ring (k:A ring) (:1)`;
        `\p. p IN abc_transport_hermite_degree_lt (k:A ring) (m * nu)`]
       RING_SUM_CLOSED)) THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[abc_transport_hermite_degree_lt; IN_ELIM_THM; RING_0] THEN
        REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_0];
        MESON_TAC[ABC_TRANSPORT_HERMITE_LK_DEGLT_PROPS; RING_0];
        ASM_MESON_TAC[ABC_TRANSPORT_HERMITE_LK_DEGLT_PROPS;
          ABC_TRANSPORT_HERMITE_FUNDAMENTAL_DEGREE]];
      X_GEN_TAC `i:num#num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[ABC_TRANSPORT_HERMITE_SAMPLE_SUM;
                   ABC_TRANSPORT_HERMITE_FUND_IN] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num#num`) THEN ASM_SMT_TAC[RING_SUM_EQ;
        RING_MUL_SYM; ABC_TRANSPORT_HERMITE_SAMPLE_IN]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_additive_group(poly_ring (k:A ring) (:1))`;
    `\a p. ring_mul (poly_ring k (:1)) (poly_const k a) (p:(1->num)->A)`;
    `abc_transport_hermite_slot m nu`;
    `abc_transport_hermite_fundamental (k:A ring) m nu`;
    `SND:num#num->num`;
    `\i p. abc_transport_hermite_sample (k:A ring) (ring_0 k) p i`]
   ABC_TRANSPORT_HERMITE_INDEPENDENT_TRIANGLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; ABC_TRANSPORT_HERMITE_FUND_IN] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[algebra_module; MODULE_ALGEBRA_MODULE;
       RING_HOMOMORPHISM_POLY_CONST];
      X_GEN_TAC `i:num#num` THEN DISCH_TAC THEN
      SIMP_TAC[module_homomorphism; ring_module; GROUP_HOMOMORPHISM;
        RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
        ABC_TRANSPORT_HERMITE_SAMPLE_IN; ABC_TRANSPORT_HERMITE_SAMPLE_ADD;
        RING_0; ABC_TRANSPORT_HERMITE_SAMPLE_CMUL];
      ASM_SMT_TAC[ABC_TRANSPORT_HERMITE_DIAG];
      ASM_SMT_TAC[ABC_TRANSPORT_HERMITE_FUNDAMENTAL_OFF;
        ABC_TRANSPORT_HERMITE_SAMPLE_OWN]];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
    POLY_RING_CLAUSES]);;

let ABC_TRANSPORT_HERMITE_DET_NE_ZERO_INT = prove
 (`!m nu t.
        ~(ring_det integer_ring (abc_transport_hermite_slot m nu)
            (abc_transport_hermite_matrix integer_ring m nu t) = &0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`real_ring`; `m:num`; `nu:num`; `real_of_int t`]
    ABC_TRANSPORT_HERMITE_DET_NE_ZERO) THEN
  REWRITE_TAC[FIELD_REAL_RING; REAL_RING_OF_NUM; REAL_OF_NUM_EQ;
              REAL_RING_CLAUSES; IN_UNIV] THEN
  MATCH_MP_TAC(TAUT `(~a ==> ~b) ==> b ==> a`) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\i j. real_of_int(abc_transport_hermite_matrix integer_ring m nu t i j)) =
    abc_transport_hermite_matrix real_ring m nu (real_of_int t)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_RING_OF_INT; ABC_TRANSPORT_HERMITE_MATRIX_MAP;
     RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `real_ring`; `real_of_int`;
                 `abc_transport_hermite_slot m nu`;
                 `abc_transport_hermite_matrix integer_ring m nu t`]
    RING_DET_HOMOMORPHISM) THEN
  SIMP_TAC[GSYM REAL_RING_OF_INT; RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
    INTEGER_RING; IN_UNIV; abc_transport_hermite_slot; FINITE_CROSS;
    FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[GSYM abc_transport_hermite_slot; REAL_RING_OF_INT] THEN
  ASM_REWRITE_TAC[int_of_num_th] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;
