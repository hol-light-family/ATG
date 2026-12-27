(* ========================================================================= *)
(* The archimedean l1 norm of a polynomial tensor on a torus, the            *)
(* archimedean hypothesis on a polynomial tensor (beal_gauss_poly_arch),     *)
(* its behaviour under tensor powers, and the Cauchy estimate: a bound of    *)
(* the l1 norm on the torus of radii exp r bounds every coefficient tensor.  *)
(*                                                                           *)
(*   beal_gauss_anorm ka X sg z P            the l1 norm of P at the point z *)
(*   beal_gauss_poly_arch k ka nu X i P r M  the archimedean hypothesis on P *)
(*   BEAL_GAUSS_POW_OPP, BEAL_GAUSS_MON_OPP  two different powers, monomials *)
(*                                           are opposite at a point of the  *)
(*                                           unit torus                      *)
(*   BEAL_GAUSS_CAUCHY_AUX                   the Cauchy estimate for a sum   *)
(*                                           of finitely many monomials      *)
(*   BEAL_GAUSS_ANORM_NONNEG, _ANORM_TPI, _ANORM_TPOW                        *)
(*                                           the norm is nonnegative; tensor *)
(*                                           products and tensor powers      *)
(*   BEAL_GAUSS_POLY_ARCH_POW, _ARCH_CAUCHY  tensor powers; the Cauchy       *)
(*                                           estimate                        *)
(*                                                                           *)
(* Encoding (polynomials as in Beal/beal_gauss_integral.ml and               *)
(* Beal/beal_gauss_monomial.ml).                                             *)
(* - The variables are a set nu:V->bool of any type V (no finiteness);       *)
(*   exponents are d:V->num with monomial nu d; points are z:V->complex of   *)
(*   which the values on nu matter. The field of the coefficients is         *)
(*   ka:A ring, an embedding is sg with                                      *)
(*   ring_homomorphism (ka,complex_ring) sg, and the evaluation of a         *)
(*   polynomial at z through sg is poly_extend (ka,complex_ring) sg z. The   *)
(*   monomial d at z over the complex numbers is                             *)
(*   beal_gauss_mon complex_ring d z.                                        *)
(* - A polynomial tensor is P:idx->(V->num)->A with                          *)
(*   P x IN ring_carrier (poly_ring ka nu) for x IN X; the index set is an   *)
(*   explicit set X:idx->bool, an argument of beal_gauss_anorm and           *)
(*   beal_gauss_poly_arch after the fields, as in beal_gauss_arch. The       *)
(*   tensor product and the tensor power of polynomial tensors are           *)
(*   tr_tensor_tpi (poly_ring ka nu) J P on ixpi J (\j. X) and               *)
(*   tr_tensor_tpow (poly_ring ka nu) P n on ixpow X n                       *)
(*   (Tensor/tr_tensor_layout.ml, Tensor/tr_basic.ml).                       *)
(* - beal_gauss_poly_arch: r and M are functions on K->complex evaluated at  *)
(*   the element RESTRICTION (ring_carrier k) (\x. sg (i x)) of              *)
(*   complex_embeddings k, the composition of sg with i (as in               *)
(*   beal_gauss_arch and beal_gauss_trial_arch), so the constant takes k.    *)
(*   The condition on z is on the variables of nu.                           *)
(* - Sums of complex numbers are vsum; the set s of exponents in             *)
(*   BEAL_GAUSS_CAUCHY_AUX is a finite set of multi-indices of nu.           *)
(* - BEAL_GAUSS_MON_OPP: exponents with finite support (monomial_vars d),    *)
(*   no carrier nu (take nu = the union of the supports).                    *)
(* - Typing is explicit: sg a ring homomorphism, P x polynomials over ka in  *)
(*   the variables nu, FINITE X (and FINITE J in BEAL_GAUSS_ANORM_TPI).      *)
(* - BEAL_GAUSS_ANORM_NONNEG holds for all arguments.                        *)
(* Inputs: Beal/beal_gauss_core.ml (beal_gauss_arch; through it              *)
(* Beal/beal_gauss_lift.ml: beal_gauss_coeff, and                            *)
(* Beal/beal_gauss_monomial.ml: beal_gauss_mon, beal_gauss_wt,               *)
(* BEAL_GAUSS_EXPAND, BEAL_GAUSS_MON_RADIUS, BEAL_GAUSS_MON_MUL).            *)
(* Used in Beal/beal_gauss_polynomial_formula.ml                             *)
(* (BEAL_GAUSS_POLY_ARCH_POW, _ARCH_CAUCHY), Beal/beal_gauss_batch_arch.ml   *)
(* (beal_gauss_anorm, BEAL_GAUSS_ANORM_NONNEG), Beal/beal_gauss_sign.ml      *)
(* (BEAL_GAUSS_ANORM_TPI, beal_gauss_poly_arch).                             *)
(* Lemmas: BEAL_GAUSS_ARCH_POW_OPP_LT (BEAL_GAUSS_POW_OPP for n < m),        *)
(* _ARCH_MON_DELTA (a monomial at a point with one coordinate off 1),        *)
(* _ARCH_MON_NORM, _ARCH_MON_CMUL (BEAL_GAUSS_MON_RADIUS and                 *)
(* BEAL_GAUSS_MON_MUL over the complex numbers), _ARCH_CAUCHY_LEMMA          *)
(* (BEAL_GAUSS_CAUCHY_AUX by induction on the number of exponents).          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_core.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Cauchy estimate on a torus.                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_ARCH_POW_OPP_LT = prove
 (`!m n:num. n < m
             ==> ?z:complex. norm z = &1 /\ z pow m = --(z pow n)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `cexp(ii * Cx(pi / &(m - n)))` THEN
  REWRITE_TAC[NORM_CEXP_II] THEN
  SUBGOAL_THEN `m:num = (m - n) + n`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_POW_ADD] THEN
  SUBGOAL_THEN
   `cexp(ii * Cx(pi / &(m - n))) pow (m - n) = --Cx(&1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CEXP_N; GSYM CEXP_II_PI] THEN AP_TERM_TAC THEN
    REWRITE_TAC[CX_DIV] THEN
    SUBGOAL_THEN `~(Cx(&(m - n)) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
      CONV_TAC COMPLEX_FIELD];
    CONV_TAC COMPLEX_RING]);;

let BEAL_GAUSS_POW_OPP = prove
 (`!m n:num. ~(m = n)
             ==> ?z:complex. norm z = &1 /\ z pow m = --(z pow n)`,
  ASM_SMT_TAC[BEAL_GAUSS_ARCH_POW_OPP_LT; COMPLEX_NEG_NEG]);;

let BEAL_GAUSS_ARCH_MON_DELTA = prove
 (`!(m:V->num) j z.
        FINITE (monomial_vars m)
        ==> beal_gauss_mon complex_ring m (\x. if x = j then z else Cx(&1)) =
            z pow (m j)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_gauss_mon; COMPLEX_RING_PRODUCT; COMPLEX_RING_POW] THEN
  SUBGOAL_THEN
   `(\i:V. (if i = j then z else Cx(&1)) pow (m i)) =
    (\i. if i = j then z pow (m j) else Cx(&1))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[COMPLEX_POW_ONE];
    REWRITE_TAC[CPRODUCT_DELTA; monomial_vars; IN_ELIM_THM] THEN
    ASM_SMT_TAC[complex_pow]]);;

let BEAL_GAUSS_MON_OPP = prove
 (`!(d:V->num) e.
        FINITE (monomial_vars d) /\ FINITE (monomial_vars e) /\ ~(d = e)
        ==> ?g:V->complex.
              (!j. norm (g j) = &1) /\
              beal_gauss_mon complex_ring d g =
              --(beal_gauss_mon complex_ring e g)`,
  ASM_SMT_TAC[FUN_EQ_THM; BEAL_GAUSS_POW_OPP;
    BEAL_GAUSS_ARCH_MON_DELTA; COMPLEX_NORM_CX]);;

let BEAL_GAUSS_ARCH_MON_NORM = prove
 (`!(nu:V->bool) d (z:V->complex) w.
        monomial nu d /\ (!j. j IN nu ==> norm (z j) = exp (w j))
        ==> norm (beal_gauss_mon complex_ring d z) = exp (beal_gauss_wt d w)`,
  ASM_SMT_TAC[BEAL_GAUSS_MON_RADIUS; COMPLEX_RING_CLAUSES; COMPLEX_NORM_MUL;
    COMPLEX_NORM_CX]);;

let BEAL_GAUSS_ARCH_MON_CMUL = prove
 (`!(nu:V->bool) d (g:V->complex) z.
        monomial nu d
        ==> beal_gauss_mon complex_ring d (\j. g j * z j) =
            beal_gauss_mon complex_ring d g * beal_gauss_mon complex_ring d z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `nu:V->bool`; `d:V->num`;
                 `g:V->complex`; `z:V->complex`] BEAL_GAUSS_MON_MUL) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]);;

let BEAL_GAUSS_ARCH_CAUCHY_LEMMA = prove
 (`!(nu:V->bool) (X:idx->bool) r d.
      FINITE X
      ==> !n s C (a:(V->num)->idx->complex).
        s HAS_SIZE n /\ (!e. e IN s ==> monomial nu e) /\ d IN s /\
        (!z:V->complex.
            (!j. j IN nu ==> norm (z j) = exp (r j))
            ==> sum X (\x. norm (vsum s
                         (\e. beal_gauss_mon complex_ring e z * a e x))) <= C)
        ==> exp (beal_gauss_wt d r) * sum X (\x. norm (a d x)) <= C`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE_0]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `?e:V->num. e IN s /\ ~(e = d)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `e:V->num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC_ALL BEAL_GAUSS_MON_OPP) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[monomial]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:V->complex` (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o MATCH_MP (COMPLEX_RING
       `x = --y ==> x + y = Cx(&0)`)))) THEN
    SUBGOAL_THEN `norm(beal_gauss_mon complex_ring (d:V->num) g) = &1`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`nu:V->bool`; `d:V->num`; `g:V->complex`;
                     `(\j. &0):V->real`] BEAL_GAUSS_ARCH_MON_NORM) THEN
      ASM_SIMP_TAC[REAL_EXP_0; beal_gauss_wt; REAL_MUL_RZERO; SUM_0];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s DELETE (e:V->num)`; `&2 * C`;
       `\m x. (beal_gauss_mon complex_ring (d:V->num) g +
               beal_gauss_mon complex_ring m g) *
              (a:(V->num)->idx->complex) m x`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[IN_DELETE] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[HAS_SIZE; FINITE_DELETE; CARD_DELETE];
        ALL_TAC] THEN
      X_GEN_TAC `z:V->complex` THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS `sum X (\x:idx. norm (vsum s (\e. beal_gauss_mon
        complex_ring e z * (a:(V->num)->idx->complex) e x))) + sum X (\x. norm
        (vsum s (\e. beal_gauss_mon complex_ring e (\j:V. g j * z j) * a e
        x)))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_LE THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `vsum (s DELETE e)
            (\m. beal_gauss_mon complex_ring m (z:V->complex) *
                 (beal_gauss_mon complex_ring d g +
                  beal_gauss_mon complex_ring m g) *
                 (a:(V->num)->idx->complex) m x) =
          beal_gauss_mon complex_ring d g *
          vsum s (\m. beal_gauss_mon complex_ring m z * a m x) +
          vsum s (\m. beal_gauss_mon complex_ring m (\j:V. g j * z j) *
                      a m x)`
        SUBST1_TAC THENL
         [FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
            GEN_REWRITE_RULE I [HAS_SIZE]) THEN
          ASM_SIMP_TAC[VSUM_DELETE; GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD;
            COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
          REWRITE_TAC[GSYM COMPLEX_VEC_0; VECTOR_SUB_RZERO] THEN
          MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
          REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`nu:V->bool`; `m:V->num`; `g:V->complex`;
                         `z:V->complex`] BEAL_GAUSS_ARCH_MON_CMUL) THEN
          ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
          CONV_TAC COMPLEX_RING;
          MATCH_MP_TAC(NORM_ARITH
           `norm(a:complex) = a' ==> norm(a + b) <= a' + norm b`) THEN
          ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID]];
        ASM_SMT_TAC[COMPLEX_NORM_MUL]];
      ASM_REWRITE_TAC[GSYM COMPLEX_MUL_2; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
        SUM_LMUL] THEN REAL_ARITH_TAC];
    SUBGOAL_THEN `s = {d:V->num}` SUBST_ALL_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\j:V. Cx(exp(r j))`) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_EXP; VSUM_SING;
                COMPLEX_NORM_MUL] THEN
    MP_TAC(ISPECL [`nu:V->bool`; `d:V->num`; `\j:V. Cx(exp(r j))`;
                   `r:V->real`] BEAL_GAUSS_ARCH_MON_NORM) THEN
    ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_EXP; SUM_LMUL]]);;

let BEAL_GAUSS_CAUCHY_AUX = prove
 (`!(nu:V->bool) (X:idx->bool) r d s C (a:(V->num)->idx->complex).
        FINITE X /\ FINITE s /\ (!e. e IN s ==> monomial nu e) /\ d IN s /\
        (!z:V->complex.
            (!j. j IN nu ==> norm (z j) = exp (r j))
            ==> sum X (\x. norm (vsum s
                         (\e. beal_gauss_mon complex_ring e z * a e x))) <=
                C)
        ==> exp (beal_gauss_wt d r) * sum X (\x. norm (a d x)) <= C`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_ARCH_CAUCHY_LEMMA) THEN
  ASM_SMT_TAC[HAS_SIZE]);;

(* ------------------------------------------------------------------------- *)
(* The l1 norm of a polynomial tensor at a point of the torus.               *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_anorm = new_definition
 `beal_gauss_anorm (ka:A ring) (X:idx->bool) (sg:A->complex) (z:V->complex)
                   (P:idx->(V->num)->A) =
    sum X (\x. norm (poly_extend (ka,complex_ring) sg z (P x)))`;;

let BEAL_GAUSS_ANORM_NONNEG = prove
 (`!(ka:A ring) X sg (z:V->complex) P.
        &0 <= beal_gauss_anorm ka X sg z P`,
  ASM_SMT_TAC[beal_gauss_anorm; SUM_POS_LE; NORM_POS_LE]);;

let BEAL_GAUSS_ANORM_TPI = prove
 (`!(ka:A ring) (nu:V->bool) X (J:B->bool) sg z P.
        ring_homomorphism (ka,complex_ring) sg /\ FINITE X /\ FINITE J /\
        (!j x. j IN J /\ x IN X
               ==> P j x IN ring_carrier (poly_ring ka nu))
        ==> beal_gauss_anorm ka (ixpi J (\j. X)) sg z
              (tr_tensor_tpi (poly_ring ka nu) J P) =
            product J (\j. beal_gauss_anorm ka X sg z (P j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_anorm; tr_tensor_tpi] THEN
  MP_TAC(ISPECL
   [`J:B->bool`; `(\j. X):B->idx->bool`;
    `\(j:B) (x:idx). norm (poly_extend (ka,complex_ring) (sg:A->complex)
                       (z:V->complex) ((P:B->idx->(V->num)->A) j x))`]
   RH_PRICE_ARCH_PRODUCT_SUM_IXPI_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ka:A ring`; `complex_ring`; `nu:V->bool`;
                 `sg:A->complex`; `z:V->complex`]
        RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPECL
   [`\i:B. (P:B->idx->(V->num)->A) i (ixapp J x i)`; `J:B->bool`] o
   MATCH_MP RING_HOMOMORPHISM_PRODUCT) THEN
  ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[COMPLEX_RING_PRODUCT; NORM_CPRODUCT; o_DEF]);;

let BEAL_GAUSS_ANORM_TPOW = prove
 (`!(ka:A ring) (nu:V->bool) X sg z P n.
        ring_homomorphism (ka,complex_ring) sg /\ FINITE X /\
        (!x. x IN X ==> P x IN ring_carrier (poly_ring ka nu))
        ==> beal_gauss_anorm ka (ixpow X n) sg z
              (tr_tensor_tpow (poly_ring ka nu) P n) =
            beal_gauss_anorm ka X sg z P pow n`,
  ASM_SIMP_TAC[tr_tensor_tpow; ixpow; BEAL_GAUSS_ANORM_TPI; FINITE_NUMSEG_LT;
    PRODUCT_CONST; CARD_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* The archimedean hypothesis on a polynomial tensor.                        *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_poly_arch = new_definition
 `beal_gauss_poly_arch (k:K ring) (ka:A ring) (nu:V->bool) (X:idx->bool)
                       (i:K->A) (P:idx->(V->num)->A)
                       (r:(K->complex)->V->real) (M:(K->complex)->real) <=>
    !sg z. ring_homomorphism (ka,complex_ring) sg /\
           (!j. j IN nu
                ==> norm (z j) =
                    exp (r (RESTRICTION (ring_carrier k) (\x. sg (i x))) j))
           ==> beal_gauss_anorm ka X sg z P <=
               exp (M (RESTRICTION (ring_carrier k) (\x. sg (i x))))`;;

let BEAL_GAUSS_POLY_ARCH_POW = prove
 (`!(k:K ring) (ka:A ring) (nu:V->bool) X i P r M n.
        FINITE X /\
        (!x. x IN X ==> P x IN ring_carrier (poly_ring ka nu)) /\
        beal_gauss_poly_arch k ka nu X i P r M
        ==> beal_gauss_poly_arch k ka nu (ixpow X n) i
              (tr_tensor_tpow (poly_ring ka nu) P n) r (\sg. &n * M sg)`,
  ASM_SMT_TAC[beal_gauss_poly_arch; BEAL_GAUSS_ANORM_TPOW; REAL_EXP_N;
    REAL_POW_LE2; BEAL_GAUSS_ANORM_NONNEG]);;

let BEAL_GAUSS_POLY_ARCH_CAUCHY = prove
 (`!(k:K ring) (ka:A ring) (nu:V->bool) X i P r M d.
        FINITE X /\
        (!x. x IN X ==> P x IN ring_carrier (poly_ring ka nu)) /\
        monomial nu d /\
        beal_gauss_poly_arch k ka nu X i P r M
        ==> beal_gauss_arch k ka X i (beal_gauss_coeff P d)
              (\sg. M sg - beal_gauss_wt d (r sg))`,
  REWRITE_TAC[beal_gauss_poly_arch; beal_gauss_arch; beal_gauss_coeff] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `R = RESTRICTION (ring_carrier (k:K ring))
                    (\y. (sg:A->complex) ((i:K->A) y))` THEN
  SIMP_TAC[REAL_EXP_SUB; REAL_LE_RDIV_EQ; REAL_EXP_POS_LT] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  ABBREV_TAC
   `s = (d:V->num) INSERT
        {t | ?x:idx. x IN X /\ ~((P:idx->(V->num)->A) x t = ring_0 ka)}` THEN
  SUBGOAL_THEN
   `FINITE (s:(V->num)->bool) /\ (!e. e IN s ==> monomial (nu:V->bool) e) /\
    d IN s /\
    (!x t. x IN X /\ ~((P:idx->(V->num)->A) x t = ring_0 ka) ==> t IN s)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FORALL_IN_INSERT; IN_INSERT;
      IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `{t | ?x:idx. x IN X /\ ~((P:idx->(V->num)->A) x t = ring_0 ka)} =
        UNIONS (IMAGE (\x. {t | ~(P x t = ring_0 ka)}) X)`
      SUBST1_TAC THENL
       [REWRITE_TAC[UNIONS_IMAGE; IN_ELIM_THM]; ALL_TAC] THEN
      ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[POLY_MONOMIALS_FINITE];
      ASM_SMT_TAC[POLY_MONOMIALS];
      MESON_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_GAUSS_CAUCHY_AUX THEN MAP_EVERY EXISTS_TAC [`nu:V->bool`;
    `s:(V->num)->bool`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:V->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`sg:A->complex`; `z:V->complex`]) THEN
  ASM_REWRITE_TAC[beal_gauss_anorm] THEN
  MATCH_MP_TAC(REAL_ARITH `(a:real) = b ==> b <= c ==> a <= c`) THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `complex_ring`; `nu:V->bool`; `(P:idx->(V->num)->A) x`;
    `s:(V->num)->bool`; `sg:A->complex`; `z:V->complex`]
   BEAL_GAUSS_EXPAND) THEN
  ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_SUM]);;

type_invention_error := false;;
