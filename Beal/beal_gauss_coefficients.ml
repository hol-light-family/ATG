(* ========================================================================= *)
(* The price of a polynomial tensor at a good price (the tensor evaluated at *)
(* the generic variables), and the extraction of coefficients: after a       *)
(* tensor power the price of a polynomial tensor is the price of one of its  *)
(* coefficient tensors minus the weight of the exponent, up to an error      *)
(* n * eps; hence domination on integral constant tensors implies domination *)
(* on integral polynomial tensors, and goodness is stable under scaling.     *)
(*                                                                           *)
(* The definitions and theorems.                                             *)
(*   beal_gauss_poly ka nu a p L P w                                         *)
(*                                 the price of the polynomial tensor P      *)
(*   beal_gauss_power_coeff (:B) ka nu L P eps n d                           *)
(*                                 a witness of the lower coefficient-price  *)
(*                                 estimate at every good price; its         *)
(*                                 conjuncts are BEAL_GAUSS_POWER_COEFF_POS, *)
(*                                 _NE, _LE                                  *)
(*   Tensor powers of polynomial tensors: BEAL_GAUSS_INT_COEFF_POW,          *)
(*     _EVAL_POW, _SMALL_OVERHEAD, _EXPAND_PRICE                             *)
(*   Extraction of a coefficient: BEAL_GAUSS_EXTRACT_EVAL, _GOOD_EXTRACT     *)
(*   Domination on polynomial tensors, scaling: BEAL_GAUSS_DOMINATES_EVAL,   *)
(*     _DOMINATES_POLY_LE, _GOOD_SCALE                                       *)
(*                                                                           *)
(* Encoding (arenas, prices, polynomial tensors as in                        *)
(* Beal/beal_gauss_lift.ml and Beal/beal_gauss_core.ml).                     *)
(* - A polynomial tensor is P:idx->(V->num)->A with                          *)
(*   P x IN ring_carrier (poly_ring ka nu) on the format                     *)
(*   fmt L = tr_tensor_layout_fmt L of the layout L; that P is not zero is   *)
(*   ?x. x IN fmt L /\ ~(P x = poly_0 ka), and that its image under a map f  *)
(*   into kb is not zero is ?x. x IN fmt L /\ ~(f (P x) = ring_0 kb). The    *)
(*   tensor power of P and the power of L are                                *)
(*   tr_tensor_tpow (poly_ring ka nu) P n and tr_tensor_layout_pow L n       *)
(*   (format ixpow (fmt L) n); the coefficient tensor of P at the exponent d *)
(*   is beal_gauss_coeff P d.                                                *)
(* - The variables: where a statement uses the conditions of beal_gauss_good *)
(*   (which quantify over the finite sets of idx), nu is a finite set        *)
(*   nu:idx->bool; the statements that do not (BEAL_GAUSS_INT_COEFF_POW,     *)
(*   _EVAL_POW, _SMALL_OVERHEAD, _EXPAND_PRICE) are for a set nu:V->bool of  *)
(*   any type, and so is the definition of beal_gauss_poly.                  *)
(* - beal_gauss_power_coeff is a predicate. Its third conjunct is about all  *)
(*   arenas and prices over fields of the type B; a HOL definition cannot    *)
(*   quantify over a type, so the type is the phantom argument (:B) (as in   *)
(*   abc_cost_bonus (:A) of ABC/abc_cost_bonus.ml), and the conjunct         *)
(*   quantifies over a:beal_arena and p:beal_pmb, typed: p a price model and *)
(*   a an arena into the field of p.                                         *)
(* - BEAL_GAUSS_EXTRACT_EVAL and BEAL_GAUSS_GOOD_EXTRACT produce the witness *)
(*   at the type B of the price they start from. This is how it is used      *)
(*   (BEAL_GAUSS_DOMINATES_EVAL here, and                                    *)
(*   Beal/beal_gauss_polynomial_formula.ml: BEAL_GAUSS_POWER_COEFF_LE is     *)
(*   applied to prices on the same field).                                   *)
(* - The field of a price p is beal_cone_pm_ring p. In                       *)
(*   BEAL_GAUSS_DOMINATES_EVAL and _DOMINATES_POLY_LE the two prices are on  *)
(*   the same field kb.                                                      *)
(* - A homomorphism of ka into kb is e with ring_homomorphism (ka,kb) e; the *)
(*   evaluation of polynomials along e at z is poly_extend (ka,kb) e z; z    *)
(*   has values in the carrier on nu.                                        *)
(* - BEAL_GAUSS_EVAL_POW is an equation between functions, stated at the     *)
(*   points of the format ixpow X n.                                         *)
(* - The logarithm of the number of the exponents in the finite set D: in    *)
(*   BEAL_GAUSS_SMALL_OVERHEAD D may be empty and the logarithm is lib_rlog  *)
(*   (0 at 0); in BEAL_GAUSS_EXPAND_PRICE D is not empty (a coefficient is   *)
(*   not zero) and it is log, as in BEAL_GAUSS_GOOD_LOWER.                   *)
(* Inputs: Beal/beal_gauss_core.ml (beal_gauss_dominates; through it         *)
(* Beal/beal_gauss_lift.ml: beal_gauss_good, beal_gauss_coeff, and           *)
(* Beal/beal_gauss_system.ml: arenas, beal_gauss_arena_eval),                *)
(* Beal/beal_gauss_integral.ml (beal_gauss_int_poly),                        *)
(* Beal/beal_gauss_power.ml (BEAL_GAUSS_REAL_TPOW, _REAL_SMUL,               *)
(* _TENDSTO_LOG_LINEAR); Tensor/rh_price_sum.ml (RH_PRICE_EXISTS_TERM_REAL)  *)
(* through the prelude; Beal/beal_lib_mvpoly.ml                              *)
(* (BEAL_MVPOLY_CARD_LE_OF_DEGREE_LE, for BEAL_GAUSS_SMALL_OVERHEAD).        *)
(* Lemmas of the proofs: BEAL_GAUSS_COEFFICIENTS_TPOW_CARRIER                *)
(* (tensor powers are typed), _DEG_PRODUCT (the total degree of a finite     *)
(* product is at most the number of factors times a bound of their           *)
(* degrees), _EXPAND_PRICE (BEAL_GAUSS_EXPAND_PRICE for a plane price given  *)
(* by its components), _REAL_HOM_TPOW (the price of the image of a tensor    *)
(* power under a ring homomorphism).                                         *)
(* The proof of BEAL_GAUSS_SMALL_OVERHEAD takes for D the set of all         *)
(* exponents of total degree at most n * m; its cardinal is bounded by       *)
(* BEAL_MVPOLY_CARD_LE_OF_DEGREE_LE.                                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_core.ml";;
needs "Beal/beal_gauss_integral.ml";;
needs "Beal/beal_gauss_power.ml";;
needs "Beal/beal_lib_mvpoly.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The price of a polynomial tensor.                                         *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_poly = new_definition
 `beal_gauss_poly (ka:A ring) (nu:V->bool) (a:beal_arena) (p:beal_pmb)
                  (L:(real^2)layout) (P:idx->(V->num)->A) (w:V->real) =
    rh_flex_price_real (beal_cone_pm_price p) L
      (\x. beal_gauss_arena_eval ka (beal_cone_pm_ring p) nu a w (P x))`;;

(* ------------------------------------------------------------------------- *)
(* beal_gauss_power_coeff: a witness of the lower coefficient-price          *)
(* estimate at every good price (three conjuncts).                           *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_power_coeff = new_definition
 `beal_gauss_power_coeff (bty:B->bool) (ka:A ring) (nu:idx->bool)
                         (L:(real^2)layout) (P:idx->(idx->num)->A)
                         (eps:real) (n:num) (d:idx->num) <=>
    0 < n /\
    (?x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n) /\
         ~(beal_gauss_coeff (tr_tensor_tpow (poly_ring ka nu) P n) d x =
           ring_0 ka)) /\
    (!(a:beal_arena) (p:beal_pmb) w.
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a /\
        beal_gauss_good ka a p
        ==> rh_flex_price_real (beal_cone_pm_price p)
              (tr_tensor_layout_pow L n)
              (\x. beal_gauss_arena_emb a
                     (beal_gauss_coeff
                        (tr_tensor_tpow (poly_ring ka nu) P n) d x)) -
            beal_gauss_wt d w <=
            &n * beal_gauss_poly ka nu a p L P w + &n * eps)`;;

let BEAL_GAUSS_POWER_COEFF_POS = prove
 (`!(ka:A ring) nu L P eps n d.
        beal_gauss_power_coeff (:B) ka nu L P eps n d ==> 0 < n`,
  SIMP_TAC[beal_gauss_power_coeff]);;

let BEAL_GAUSS_POWER_COEFF_NE = prove
 (`!(ka:A ring) nu L P eps n d.
        beal_gauss_power_coeff (:B) ka nu L P eps n d
        ==> ?x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n) /\
                ~(beal_gauss_coeff (tr_tensor_tpow (poly_ring ka nu) P n) d x =
                  ring_0 ka)`,
  SIMP_TAC[beal_gauss_power_coeff]);;

let BEAL_GAUSS_POWER_COEFF_LE = prove
 (`!(ka:A ring) nu L P eps n d (a:beal_arena) (p:beal_pmb) w.
        beal_gauss_power_coeff (:B) ka nu L P eps n d /\
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a /\
        beal_gauss_good ka a p
        ==> rh_flex_price_real (beal_cone_pm_price p)
              (tr_tensor_layout_pow L n)
              (\x. beal_gauss_arena_emb a
                     (beal_gauss_coeff
                        (tr_tensor_tpow (poly_ring ka nu) P n) d x)) -
            beal_gauss_wt d w <=
            &n * beal_gauss_poly ka nu a p L P w + &n * eps`,
  ASM_SMT_TAC[beal_gauss_power_coeff]);;

(* ------------------------------------------------------------------------- *)
(* Tensor powers of polynomial tensors.                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_COEFFICIENTS_TPOW_CARRIER = prove
 (`!(ka:A ring) (nu:V->bool) X P n x.
        (!x. x IN X ==> P x IN ring_carrier (poly_ring ka nu)) /\
        x IN ixpow X n
        ==> tr_tensor_tpow (poly_ring ka nu) P n x IN
            ring_carrier (poly_ring ka nu)`,
  REWRITE_TAC[tr_tensor_tpow; tr_tensor_tpi; RING_PRODUCT]);;

let BEAL_GAUSS_INT_COEFF_POW = prove
 (`!(ka:A ring) (nu:V->bool) X P n d x.
        field ka /\
        (!x. x IN X ==> P x IN beal_gauss_int_poly ka nu) /\
        x IN ixpow X n
        ==> integral_element (integer_ring,ka) (ring_of_int ka)
              (beal_gauss_coeff (tr_tensor_tpow (poly_ring ka nu) P n) d x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_gauss_coeff; tr_tensor_tpow; tr_tensor_tpi] THEN
  ASM_SMT_TAC[BEAL_GAUSS_INT_POLY_COEFF; IN_SUBRING_PRODUCT; BEAL_GAUSS_INT_POLY_SUBRING;
    TR_TENSOR_PRICE_POWER_IXPOW_APP]);;

let BEAL_GAUSS_EVAL_POW = prove
 (`!(ka:A ring) (kb:B ring) (nu:V->bool) X f P n x.
        ring_homomorphism (poly_ring ka nu,kb) f /\
        (!x. x IN X ==> P x IN ring_carrier (poly_ring ka nu)) /\
        x IN ixpow X n
        ==> f (tr_tensor_tpow (poly_ring ka nu) P n x) =
            tr_tensor_tpow kb (\x. f (P x)) n x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tpow; tr_tensor_tpi] THEN
  FIRST_ASSUM(MP_TAC o ISPECL
   [`\i:num. (P:idx->(V->num)->A) (ixapp {i | i < n} x i)`;
    `{i:num | i < n}`] o MATCH_MP RING_HOMOMORPHISM_PRODUCT) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; o_DEF; TR_TENSOR_PRICE_POWER_IXPOW_APP]);;

let BEAL_GAUSS_COEFFICIENTS_DEG_PRODUCT = prove
 (`!(r:A ring) (nu:V->bool) (f:K->(V->num)->A) m s.
        FINITE s /\
        (!i. i IN s ==> f i IN ring_carrier (poly_ring r nu) /\
                        poly_deg r (f i) <= m)
        ==> poly_deg r (ring_product (poly_ring r nu) s f) <= CARD s * m`,
  REPLICATE_TAC 4 GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; CARD_CLAUSES; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[POLY_RING; poly_1; POLY_DEG_CONST; RING_PRODUCT; IN_POLY_RING_CARRIER;
    POLY_DEG_MUL_LE]);;

(* The logarithm of the number of exponents of a tensor power is sublinear   *)
(* in the power                                                              *)
let BEAL_GAUSS_SMALL_OVERHEAD = prove
 (`!(ka:A ring) (nu:V->bool) X P c eps.
        field ka /\ FINITE nu /\ FINITE X /\
        (!x. x IN X ==> P x IN ring_carrier (poly_ring ka nu)) /\
        &0 <= c /\ &0 < eps
        ==> ?n D. 0 < n /\ FINITE D /\ (!t. t IN D ==> monomial nu t) /\
                  (!x t. x IN ixpow X n /\
                         ~(tr_tensor_tpow (poly_ring ka nu) P n x t =
                           ring_0 ka)
                         ==> t IN D) /\
                  c * lib_rlog (&(CARD D)) <= &n * eps`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:idx. poly_deg ka ((P:idx->(V->num)->A) x)`;
                 `X:idx->bool`] UPPER_BOUND_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  MP_TAC(SPEC `&m:real` BEAL_GAUSS_TENDSTO_LOG_LINEAR) THEN
  REWRITE_TAC[REAL_POS] THEN
  DISCH_THEN(MP_TAC o SPEC `c * &(CARD (nu:V->bool))` o
    MATCH_MP REALLIM_LMUL) THEN
  REWRITE_TAC[REAL_MUL_RZERO; REALLIM_SEQUENTIALLY; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `eps:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N + 1`)) THEN
  REWRITE_TAC[LE_ADD] THEN
  SUBGOAL_THEN `0 < N + 1` MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`N + 1`,`n:num`) THEN X_GEN_TAC `n:num` THEN REPEAT DISCH_TAC THEN
  EXISTS_TAC `n:num` THEN
  EXISTS_TAC `{t:V->num | monomial nu t /\ monomial_deg t <= n * m}` THEN
  MP_TAC(ISPECL
   [`nu:V->bool`; `{t:V->num | monomial nu t /\ monomial_deg t <= n * m}`;
    `n * m:num`] BEAL_MVPOLY_CARD_LE_OF_DEGREE_LE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL BEAL_GAUSS_COEFFICIENTS_TPOW_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[POLY_MONOMIALS];
      ALL_TAC] THEN
    TRANS_TAC LE_TRANS
     `poly_deg ka (tr_tensor_tpow (poly_ring ka (nu:V->bool))
                     (P:idx->(V->num)->A) n x)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[MONOMIAL_DEG_LE_POLY_DEG; IN_POLY_RING_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[tr_tensor_tpow; tr_tensor_tpi] THEN
    MP_TAC(ISPECL
     [`ka:A ring`; `nu:V->bool`;
      `\i:num. (P:idx->(V->num)->A) (ixapp {i | i < n} x i)`; `m:num`;
      `{i:num | i < n}`] BEAL_GAUSS_COEFFICIENTS_DEG_PRODUCT) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[TR_TENSOR_PRICE_POWER_IXPOW_APP];
    ABBREV_TAC
     `D = {t:V->num | monomial nu t /\ monomial_deg t <= n * m}` THEN
    ASM_CASES_TAC `CARD (D:(V->num)->bool) = 0` THENL
     [ASM_SMT_TAC[LIB_RLOG_0; REAL_LE_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LIB_RLOG_POS; REAL_OF_NUM_LT; LT_NZ] THEN
    TRANS_TAC REAL_LE_TRANS
     `c * &(CARD (nu:V->bool)) * log (&n * &m + &1)` THEN
    ASM_SMT_TAC[REAL_LE_LMUL; LOG_POW; LOG_MONO_LE_IMP; REAL_OF_NUM_MUL; REAL_OF_NUM_POW;
      REAL_LE_LDIV_EQ]]);;

let BEAL_GAUSS_COEFFICIENTS_EXPAND_PRICE = prove
 (`!(ka:A ring) (kb:B ring) (nu:V->bool) v
    (Q:plane_price_b) e z w L P s D.
        rh_price kb tr_tensor_flat_width v Q /\
        ring_homomorphism (ka,kb) e /\
        (!j. j IN nu ==> z j IN ring_carrier kb) /\
        (!j. j IN nu ==> v (z j) = exp (--(w j))) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> P x IN ring_carrier (poly_ring ka nu)) /\
        (?x. x IN tr_tensor_layout_fmt L /\
             ~(poly_extend (ka,kb) e z (P x) = ring_0 kb)) /\
        FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        FINITE D /\ (!t. t IN D ==> monomial nu t) /\
        (!x t. x IN tr_tensor_layout_fmt L /\ ~(P x t = ring_0 ka)
               ==> t IN D)
        ==> ?d. (?x. x IN tr_tensor_layout_fmt L /\ ~(P x d = ring_0 ka)) /\
                rh_flex_price_real Q L (\x. poly_extend (ka,kb) e z (P x)) <=
                rh_flex_price_real Q L (\x. e (P x d)) -
                beal_gauss_wt d w +
                tr_tensor_flat_width s * log (&(CARD D))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x0:idx` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BASIC_FLEX) THEN
  ABBREV_TAC
   `TT = \(d:V->num) (x:idx).
            ring_mul kb (beal_gauss_mon kb d (z:V->B))
                        ((e:A->B) ((P:idx->(V->num)->A) x d))` THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
        ==> poly_extend (ka,kb) (e:A->B) (z:V->B) ((P:idx->(V->num)->A) x) =
            ring_sum kb D (\d. (TT:(V->num)->idx->B) d x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "TT" THEN
    MATCH_MP_TAC BEAL_GAUSS_EXPAND THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kb:B ring`; `tr_tensor_flat_width`; `v:B->real`;
    `Q:plane_price_b`; `D:(V->num)->bool`;
    `s:real^2->bool`; `L:(real^2)layout`; `TT:(V->num)->idx->B`]
   RH_PRICE_EXISTS_TERM_REAL) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; BEAL_GAUSS_MON; RING_HOMOMORPHISM_IN_CARRIER;
      POLY_MONOMIAL_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:V->num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `x1:idx` STRIP_ASSUME_TAC) MP_TAC)) THEN
  DISCH_TAC THEN CONJ_TAC THENL [ASM_SMT_TAC[RING_MUL_RZERO; BEAL_GAUSS_MON;
    RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_flex_price_real (Q:plane_price_b) L
      (\x. poly_extend (ka,kb) (e:A->B) (z:V->B) ((P:idx->(V->num)->A) x)) =
    rh_flex_price_real Q L (\x. ring_sum kb D (\j. (TT:(V->num)->idx->B) j x))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[rh_flex_price_real; RH_FLEX_PRICE_CONGR; RING_SUM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `(x:real) <= y + c ==> y = z - t ==> x <= z - t + c`)) THEN
  EXPAND_TAC "TT" THEN
  MP_TAC(ISPECL [`kb:B ring`; `v:B->real`; `Q:plane_price_b`;
    `L:(real^2)layout`; `\x:idx. (e:A->B) ((P:idx->(V->num)->A) x d)`;
    `beal_gauss_mon kb (d:V->num) (z:V->B)`] BEAL_GAUSS_REAL_SMUL) THEN
  ASM_SIMP_TAC[BEAL_GAUSS_MON] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RING_MUL_LZERO; RING_MUL_RZERO; BEAL_GAUSS_MON;
    RING_HOMOMORPHISM_IN_CARRIER; POLY_MONOMIAL_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`kb:B ring`; `nu:V->bool`; `v:B->real`; `z:V->B`;
    `\j:V. --((w:V->real) j)`; `d:V->num`] BEAL_GAUSS_MON_RADIUS) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[BEAL_GAUSS_WT_NEG; LOG_EXP] THEN REAL_ARITH_TAC);;

(* One term of the expansion carries the price                               *)
let BEAL_GAUSS_EXPAND_PRICE = prove
 (`!(ka:A ring) (nu:V->bool) (p:beal_pmb) e z w L P s D.
        field ka /\ beal_cone_price_model p /\
        ring_homomorphism (ka,beal_cone_pm_ring p) e /\
        (!j. j IN nu ==> z j IN ring_carrier (beal_cone_pm_ring p)) /\
        (!j. j IN nu ==> beal_cone_pm_av p (z j) = exp (--(w j))) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> P x IN ring_carrier (poly_ring ka nu)) /\
        (?x. x IN tr_tensor_layout_fmt L /\
             ~(poly_extend (ka,beal_cone_pm_ring p) e z (P x) =
               ring_0 (beal_cone_pm_ring p))) /\
        FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        FINITE D /\ (!t. t IN D ==> monomial nu t) /\
        (!x t. x IN tr_tensor_layout_fmt L /\ ~(P x t = ring_0 ka)
               ==> t IN D)
        ==> ?d. (?x. x IN tr_tensor_layout_fmt L /\
                     ~(beal_gauss_coeff P d x = ring_0 ka)) /\
                rh_flex_price_real (beal_cone_pm_price p) L
                  (\x. poly_extend (ka,beal_cone_pm_ring p) e z (P x)) <=
                rh_flex_price_real (beal_cone_pm_price p) L
                  (\x. e (beal_gauss_coeff P d x)) -
                beal_gauss_wt d w +
                tr_tensor_flat_width s * log (&(CARD D))`,
  REWRITE_TAC[beal_cone_price_model; rh_plane_price; beal_gauss_coeff] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_GAUSS_COEFFICIENTS_EXPAND_PRICE THEN
  MAP_EVERY EXISTS_TAC [`nu:V->bool`; `beal_cone_pm_av (p:beal_pmb)`] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Extraction of a coefficient.                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_COEFFICIENTS_REAL_HOM_TPOW = prove
 (`!(ka:A ring) (kb:B ring) (nu:V->bool) v
    (Q:plane_price_b) f L P n.
        rh_flex_price kb v Q /\
        ring_homomorphism (poly_ring ka nu,kb) f /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> P x IN ring_carrier (poly_ring ka nu)) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(f (P x) = ring_0 kb))
        ==> rh_flex_price_real Q (tr_tensor_layout_pow L n)
              (\x. f (tr_tensor_tpow (poly_ring ka nu) P n x)) =
            &n * rh_flex_price_real Q L (\x. f (P x)) /\
            (?x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n) /\
                 ~(f (tr_tensor_tpow (poly_ring ka nu) P n x) = ring_0 kb))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BASIC_FLEX) THEN
  SUBGOAL_THEN
   `!y. y IN tr_tensor_layout_fmt (tr_tensor_layout_pow (L:(real^2)layout) n)
        ==> (f:((V->num)->A)->B)
              (tr_tensor_tpow (poly_ring ka nu) (P:idx->(V->num)->A) n y) =
            tr_tensor_tpow kb (\x. f (P x)) n y`
  ASSUME_TAC THENL
   [REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC BEAL_GAUSS_EVAL_POW THEN
    EXISTS_TAC `tr_tensor_layout_fmt (L:(real^2)layout)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`kb:B ring`; `v:B->real`; `Q:plane_price_b`;
      `L:(real^2)layout`;
      `\x:idx. (f:((V->num)->A)->B) ((P:idx->(V->num)->A) x)`; `n:num`]
     BEAL_GAUSS_REAL_TPOW) THEN
    ASM_SIMP_TAC[] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[rh_flex_price_real] THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
    MAP_EVERY EXISTS_TAC [`kb:B ring`; `v:B->real`] THEN
    ASM_SIMP_TAC[tr_tensor_tpow; tr_tensor_tpi; RING_PRODUCT];
    ASM_SMT_TAC[RH_TPOW_NE_ZERO; FIELD_IMP_INTEGRAL_DOMAIN; TR_TENSOR_LAYOUT_REL_POW;
      RING_HOMOMORPHISM_IN_CARRIER]]);;

let BEAL_GAUSS_EXTRACT_EVAL = prove
 (`!(ka:A ring) (nu:idx->bool) (p:beal_pmb) e z w L P eps.
        field ka /\ FINITE nu /\ beal_cone_price_model p /\
        ring_homomorphism (ka,beal_cone_pm_ring p) e /\
        (!j. j IN nu ==> z j IN ring_carrier (beal_cone_pm_ring p)) /\
        (!j. j IN nu ==> beal_cone_pm_av p (z j) = exp (--(w j))) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> P x IN ring_carrier (poly_ring ka nu)) /\
        (?x. x IN tr_tensor_layout_fmt L /\
             ~(poly_extend (ka,beal_cone_pm_ring p) e z (P x) =
               ring_0 (beal_cone_pm_ring p))) /\
        &0 < eps
        ==> ?n d. beal_gauss_power_coeff (:B) ka nu L P eps n d /\
                  &n * rh_flex_price_real (beal_cone_pm_price p) L
                         (\x. poly_extend (ka,beal_cone_pm_ring p) e z
                                          (P x)) <=
                  rh_flex_price_real (beal_cone_pm_price p)
                    (tr_tensor_layout_pow L n)
                    (\x. e (beal_gauss_coeff
                              (tr_tensor_tpow (poly_ring ka nu) P n) d x)) -
                  beal_gauss_wt d w + &n * eps`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x0:idx` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PLANE_PRICE_SETTING o
    MATCH_MP BEAL_CONE_PM_PLANE_PRICE) THEN
  ABBREV_TAC
   `s = (vec 0:real^2) INSERT tr_tensor_layout_supp (L:(real^2)layout)` THEN
  SUBGOAL_THEN
   `FINITE (s:real^2->bool) /\ ~(s = {}) /\
    tr_tensor_layout_supp (L:(real^2)layout) SUBSET s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; TR_TENSOR_LAYOUT_FINITE_SUPP];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= tr_tensor_flat_width (s:real^2->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_PRICE_WIDTH_NONNEG]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `nu:idx->bool`; `tr_tensor_layout_fmt (L:(real^2)layout)`;
    `P:idx->(idx->num)->A`; `tr_tensor_flat_width (s:real^2->bool)`;
    `eps:real`] BEAL_GAUSS_SMALL_OVERHEAD) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `D:(idx->num)->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~((P:idx->(idx->num)->A) x0 = poly_0 ka)` ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_EXTEND_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow (L:(real^2)layout) n)
         ==> tr_tensor_tpow (poly_ring ka (nu:idx->bool))
               (P:idx->(idx->num)->A) n x IN ring_carrier (poly_ring ka nu)) /\
    tr_tensor_layout_supp (tr_tensor_layout_pow (L:(real^2)layout) n) SUBSET
    s /\
    (!x t. x IN tr_tensor_layout_fmt
                  (tr_tensor_layout_pow (L:(real^2)layout) n) /\
           ~(tr_tensor_tpow (poly_ring ka (nu:idx->bool))
               (P:idx->(idx->num)->A) n x t = ring_0 ka)
           ==> t IN D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_POW; BEAL_GAUSS_COEFFICIENTS_TPOW_CARRIER;
      TR_TENSOR_LAYOUT_SUPP_POW];
    ALL_TAC] THEN
  ABBREV_TAC `L' = tr_tensor_layout_pow (L:(real^2)layout) n` THEN
  ABBREV_TAC
   `P' = tr_tensor_tpow (poly_ring ka (nu:idx->bool))
                        (P:idx->(idx->num)->A) n` THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `beal_cone_pm_ring (p:beal_pmb)`; `nu:idx->bool`;
    `beal_cone_pm_av (p:beal_pmb)`; `beal_cone_pm_price (p:beal_pmb)`;
    `poly_extend (ka,beal_cone_pm_ring (p:beal_pmb)) (e:A->B) (z:idx->B)`;
    `L:(real^2)layout`; `P:idx->(idx->num)->A`; `n:num`]
   BEAL_GAUSS_COEFFICIENTS_REAL_HOM_TPOW) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `nu:idx->bool`; `p:beal_pmb`; `e:A->B`; `z:idx->B`;
    `w:idx->real`; `L':(real^2)layout`; `P':idx->(idx->num)->A`;
    `s:real^2->bool`; `D:(idx->num)->bool`] BEAL_GAUSS_EXPAND_PRICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:idx->num` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `x1:idx` STRIP_ASSUME_TAC) (LABEL_TAC "le"))) THEN
  SUBGOAL_THEN
   `tr_tensor_flat_width (s:real^2->bool) *
    log (&(CARD (D:(idx->num)->bool))) <= &n * eps`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_0; LIB_RLOG_POS; BEAL_GAUSS_COEFF_APPLY];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `d:idx->num`] THEN CONJ_TAC THENL
   [ALL_TAC;
    REMOVE_THEN "le" MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC] THEN
  ASM_REWRITE_TAC[beal_gauss_power_coeff] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a':beal_arena`; `p':beal_pmb`; `w':idx->real`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `a':beal_arena`; `p':beal_pmb`; `nu:idx->bool`;
    `w':idx->real`; `L':(real^2)layout`; `s:real^2->bool`;
    `P':idx->(idx->num)->A`; `D:(idx->num)->bool`; `d:idx->num`]
   BEAL_GAUSS_GOOD_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `beal_cone_pm_ring (p':beal_pmb)`; `nu:idx->bool`;
    `beal_cone_pm_av (p':beal_pmb)`; `beal_cone_pm_price (p':beal_pmb)`;
    `beal_gauss_arena_eval (ka:A ring) (beal_cone_pm_ring (p':beal_pmb))
       (nu:idx->bool) a' w'`;
    `L:(real^2)layout`; `P:idx->(idx->num)->A`; `n:num`]
   BEAL_GAUSS_COEFFICIENTS_REAL_HOM_TPOW) THEN
  ASM_SIMP_TAC[BEAL_GAUSS_ARENA_EVAL] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[beal_cone_price_model; rh_plane_price;
                    RH_PRICE_FLEX_PRICE];
      MATCH_MP_TAC BEAL_GAUSS_EVAL_NE THEN ASM_SMT_TAC[BEAL_GAUSS_GOOD_INJ]];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_gauss_poly]);;

let BEAL_GAUSS_GOOD_EXTRACT = prove
 (`!(ka:A ring) (nu:idx->bool) a (p:beal_pmb) L P w eps.
        FINITE nu /\ beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a /\
        beal_gauss_good ka a p /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> P x IN ring_carrier (poly_ring ka nu)) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(P x = poly_0 ka)) /\
        &0 < eps
        ==> ?n d. beal_gauss_power_coeff (:B) ka nu L P eps n d /\
                  &n * beal_gauss_poly ka nu a p L P w <=
                  rh_flex_price_real (beal_cone_pm_price p)
                    (tr_tensor_layout_pow L n)
                    (\x. beal_gauss_arena_emb a
                           (beal_gauss_coeff
                              (tr_tensor_tpow (poly_ring ka nu) P n) d x)) -
                  beal_gauss_wt d w + &n * eps`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_gauss_arena]) THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `nu:idx->bool`; `p:beal_pmb`;
    `beal_gauss_arena_emb (a:beal_arena)`;
    `beal_gauss_arena_x (nu:idx->bool) (a:beal_arena) (w:idx->real)`; `w:idx->real`;
    `L:(real^2)layout`; `P:idx->(idx->num)->A`; `eps:real`]
   BEAL_GAUSS_EXTRACT_EVAL) THEN
  REWRITE_TAC[GSYM beal_gauss_arena_eval; GSYM beal_gauss_poly] THEN
  ASM_SMT_TAC[BEAL_GAUSS_ARENA_X; BEAL_GAUSS_ARENA_GENERIC_AV_X; BEAL_GAUSS_GOOD_GENERIC;
    BEAL_GAUSS_EVAL_NE; BEAL_GAUSS_GOOD_INJ]);;

(* ------------------------------------------------------------------------- *)
(* Domination on polynomial tensors; scaling.                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_DOMINATES_EVAL = prove
 (`!(ka:A ring) (kb:B ring) (nu:idx->bool) a p b q L P z w.
        FINITE nu /\
        beal_cone_price_model p /\ beal_cone_pm_ring p = kb /\
        beal_cone_price_model q /\ beal_cone_pm_ring q = kb /\
        beal_gauss_arena ka kb a /\ beal_gauss_arena ka kb b /\
        beal_gauss_dominates ka a p b q /\ beal_gauss_good ka a p /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> P x IN beal_gauss_int_poly ka nu) /\
        (!j. j IN nu ==> z j IN ring_carrier kb) /\
        (!j. j IN nu ==> beal_cone_pm_av q (z j) = exp (--(w j))) /\
        (?x. x IN tr_tensor_layout_fmt L /\
             ~(poly_extend (ka,kb) (beal_gauss_arena_emb b) z (P x) =
               ring_0 kb))
        ==> rh_flex_price_real (beal_cone_pm_price q) L
              (\x. poly_extend (ka,kb) (beal_gauss_arena_emb b) z (P x)) <=
            beal_gauss_poly ka nu a p L P w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC RH_PRICE_JOINT_EPS THEN
  X_GEN_TAC `eps:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_gauss_arena] o
    check ((=) `b:beal_arena` o rand o concl)) THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `nu:idx->bool`; `q:beal_pmb`;
    `beal_gauss_arena_emb (b:beal_arena)`; `z:idx->B`; `w:idx->real`;
    `L:(real^2)layout`; `P:idx->(idx->num)->A`; `eps / &2`]
   BEAL_GAUSS_EXTRACT_EVAL) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_MEM_INT_POLY]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `d:idx->num`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_POWER_COEFF_POS) THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `nu:idx->bool`; `L:(real^2)layout`;
    `P:idx->(idx->num)->A`; `eps / &2`; `n:num`; `d:idx->num`;
    `a:beal_arena`; `p:beal_pmb`; `w:idx->real`]
   BEAL_GAUSS_POWER_COEFF_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`tr_tensor_layout_pow (L:(real^2)layout) n`;
    `beal_gauss_coeff
       (tr_tensor_tpow (poly_ring ka (nu:idx->bool))
          (P:idx->(idx->num)->A) n) d`] o
    GEN_REWRITE_RULE I [beal_gauss_dominates]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_POW; BEAL_GAUSS_INT_COEFF_POW];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `&n:real` THEN
  ASM_REAL_ARITH_TAC);;

let BEAL_GAUSS_DOMINATES_POLY_LE = prove
 (`!(ka:A ring) (kb:B ring) (nu:idx->bool) a p b q L P w.
        FINITE nu /\
        beal_cone_price_model p /\ beal_cone_pm_ring p = kb /\
        beal_cone_price_model q /\ beal_cone_pm_ring q = kb /\
        beal_gauss_arena ka kb a /\ beal_gauss_arena ka kb b /\
        beal_gauss_dominates ka a p b q /\
        beal_gauss_good ka a p /\ beal_gauss_good ka b q /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(P x = poly_0 ka)) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> P x IN beal_gauss_int_poly ka nu)
        ==> beal_gauss_poly ka nu b q L P w <=
            beal_gauss_poly ka nu a p L P w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `kb:B ring`; `nu:idx->bool`; `a:beal_arena`; `p:beal_pmb`;
    `b:beal_arena`; `q:beal_pmb`; `L:(real^2)layout`;
    `P:idx->(idx->num)->A`; `beal_gauss_arena_x (nu:idx->bool) (b:beal_arena) (w:idx->real)`;
    `w:idx->real`] BEAL_GAUSS_DOMINATES_EVAL) THEN
  ASM_SIMP_TAC[GSYM beal_gauss_arena_eval; beal_gauss_poly] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_ARENA_X];
    ASM_SMT_TAC[BEAL_GAUSS_ARENA_GENERIC_AV_X; BEAL_GAUSS_GOOD_GENERIC];
    MATCH_MP_TAC BEAL_GAUSS_EVAL_NE THEN ASM_SMT_TAC[BEAL_GAUSS_GOOD_INJ;
      BEAL_GAUSS_MEM_INT_POLY]]);;

let BEAL_GAUSS_GOOD_SCALE = prove
 (`!(ka:A ring) a (p:beal_pmb) g.
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a /\
        beal_gauss_good ka a p /\ &0 < g
        ==> beal_gauss_good ka (beal_gauss_arena_scale a g)
                               (beal_cone_pm_scale p g)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [beal_gauss_good] THEN
  REWRITE_TAC[BEAL_CONE_PM_SCALE_RING; BEAL_GAUSS_ARENA_SCALE_EVAL;
              BEAL_GAUSS_ARENA_SCALE_EMB; BEAL_CONE_PM_SCALE_REAL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_GOOD_INJ];
    ASM_SIMP_TAC[BEAL_GAUSS_ARENA_GENERIC_SCALE; BEAL_GAUSS_GOOD_GENERIC];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `a:beal_arena`; `p:beal_pmb`; `nu:idx->bool`;
    `\j:idx. g * (w:idx->real) j`;
    `tr_tensor_layout_map (L:(real^2)layout) (\a:real^2. g % a)`;
    `IMAGE (\x:real^2. g % x) s`; `P:idx->(idx->num)->A`;
    `D:(idx->num)->bool`; `d:idx->num`] BEAL_GAUSS_GOOD_LOWER) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_LAYOUT_SUPP_MAP;
               FINITE_IMAGE; IMAGE_EQ_EMPTY; IMAGE_SUBSET;
               BEAL_GAUSS_WT_SMUL; TR_TENSOR_FLAT_WIDTH_IMAGE_SMUL;
               REAL_LT_IMP_LE] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN ASM_SMT_TAC[REAL_SUB_LDISTRIB;
    REAL_ADD_LDISTRIB; REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_MUL_LID]);;

type_invention_error := false;;
