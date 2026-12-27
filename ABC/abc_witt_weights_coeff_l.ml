(* ========================================================================= *)
(* Taking coefficients in one block: abc_witt_coeff_l m extracts the         *)
(* coefficient of the monomial m in the left block of variables of V+W. It   *)
(* lowers weighted degree bounds by the weight of m; naturality under        *)
(* evaluation.                                                               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_weight.ml (abc_witt_coeff_l; tr_sum_elim,     *)
(*   tr_mv_polynomial_rename and tr_mv_polynomial_sum_alg_equiv of           *)
(*   Tensor/tr_shared_mv_polynomial_sum.ml).                                 *)
(* - Lemmas adding weights of multi-indices assume ring_polynomial r f       *)
(*   (finite supports).                                                      *)
(* - Evaluation (ABC_WITT_AEVAL_COEFF_L_COEFF, ABC_WITT_AEVAL_COEFF_L) is    *)
(*   poly_extend along a ring homomorphism h from r to k, and along          *)
(*   poly_const k o h where the values are polynomials over k.               *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 30 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_witt_weights_basic.ml";;
needs "Tensor/tr_shared_mv_polynomial_sum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
let ABC_WITT_WEIGHT_SUM_ELIM = prove
 (`!(w:V->real) (v:W->real) m n.
        FINITE(monomial_vars m) /\ FINITE(monomial_vars n)
        ==> abc_witt_weight (tr_sum_elim w v) (tr_sum_elim m n) =
            abc_witt_weight w m + abc_witt_weight v n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_witt_weight; TR_SUM_ELIM_MONOMIAL_VARS] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN ANTS_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    MESON_TAC[distinctness "sum"];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o snd) THEN
  REWRITE_TAC[injectivity "sum"; o_DEF; tr_sum_elim] THEN
  DISCH_THEN MATCH_MP_TAC THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients in the left block.                                           *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_COEFF_L_APPLY = prove
 (`!(m:V->num) (f:((V+W)->num)->A).
        abc_witt_coeff_l m f = tr_mv_polynomial_sum_alg_equiv f m`,
  REWRITE_TAC[abc_witt_coeff_l]);;

let ABC_WITT_COEFF_COEFF_L = prove
 (`!(m:V->num) (n:W->num) (f:((V+W)->num)->A).
        abc_witt_coeff_l m f n = f (tr_sum_elim m n)`,
  REWRITE_TAC[abc_witt_coeff_l; tr_mv_polynomial_sum_alg_equiv]);;

let ABC_WITT_SUM_ALG_EQUIV_HOM = prove
 (`!r:A ring.
        ring_homomorphism(poly_ring r (:V+W),poly_ring (poly_ring r (:W)) (:V))
                         tr_mv_polynomial_sum_alg_equiv`,
  SMT_TAC[TR_MV_POLYNOMIAL_SUM_ALG_EQUIV_ISOMORPHISMS; RING_ISOMORPHISMS]);;

let ABC_WITT_SUM_ALG_EQUIV_IN = prove
 (`!(r:A ring) (f:((V+W)->num)->A).
        ring_polynomial r f
        ==> tr_mv_polynomial_sum_alg_equiv f IN
            ring_carrier(poly_ring (poly_ring r (:W)) (:V))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `poly_ring (r:A ring) (:V+W)` THEN
  ASM_REWRITE_TAC[ABC_WITT_SUM_ALG_EQUIV_HOM; POLY_RING_CLAUSES; IN_ELIM_THM;
                  SUBSET_UNIV]);;

let ABC_WITT_COEFF_L_POLYNOMIAL = prove
 (`!(r:A ring) (m:V->num) (f:((V+W)->num)->A).
        ring_polynomial r f ==> ring_polynomial r (abc_witt_coeff_l m f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (:W)`; `(:V)`;
                 `tr_mv_polynomial_sum_alg_equiv (f:((V+W)->num)->A)`;
                 `m:V->num`] POLY_MONOMIAL_IN_CARRIER) THEN
  ASM_SIMP_TAC[ABC_WITT_SUM_ALG_EQUIV_IN; POLY_RING_CLAUSES; IN_ELIM_THM;
    abc_witt_coeff_l]);;
let ABC_WITT_COEFF_L_MUL = prove
 (`!(r:A ring) (m:V->num) (f:((V+W)->num)->A) g.
        ring_polynomial r f /\ ring_polynomial r g /\ FINITE(monomial_vars m)
        ==> abc_witt_coeff_l m (poly_mul r f g) =
            ring_sum (poly_ring r (:W)) {(k1,k2) | monomial_mul k1 k2 = m}
              (\(k1,k2). poly_mul r (abc_witt_coeff_l k1 f)
                                    (abc_witt_coeff_l k2 g))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_coeff_l] THEN
  MP_TAC(ISPEC `r:A ring` (INST_TYPE [`:V`,`:S`; `:W`,`:T`]
    ABC_WITT_SUM_ALG_EQUIV_HOM)) THEN
  ASM_SIMP_TAC[ring_homomorphism; POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
    TR_MV_POLYNOMIAL_COEFF_MUL_APPLY]);;
let ABC_WITT_COEFF_L_MAP = prove
 (`!(g:A->B) (m:V->num) (f:((V+W)->num)->A).
        abc_witt_coeff_l m (g o f) = g o abc_witt_coeff_l m f`,
  REWRITE_TAC[abc_witt_coeff_l; tr_mv_polynomial_sum_alg_equiv; FUN_EQ_THM;
              o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Degree bounds.                                                            *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_DEG_COEFF_L = prove
 (`!(r:A ring) (w:V->real) (v:W->real) d f m.
        ring_polynomial r f /\ abc_witt_deg r (tr_sum_elim w v) d f
        ==> abc_witt_deg r v (d - abc_witt_weight w m) (abc_witt_coeff_l m f)`,
  ASM_SMT_TAC[abc_witt_deg; abc_witt_on_supp; ABC_WITT_COEFF_COEFF_L;
    TR_SUM_ELIM_MONOMIAL_FINITE; ring_polynomial; ring_powerseries; INFINITE;
    ABC_WITT_WEIGHT_SUM_ELIM]);;

let ABC_WITT_LOW_COEFF_L = prove
 (`!(r:A ring) (w:V->real) (v:W->real) d f m.
        ring_polynomial r f /\ abc_witt_low r (tr_sum_elim w v) d f
        ==> abc_witt_low r v (d - abc_witt_weight w m) (abc_witt_coeff_l m f)`,
  ASM_SMT_TAC[abc_witt_low; abc_witt_on_supp; ABC_WITT_COEFF_COEFF_L;
    TR_SUM_ELIM_MONOMIAL_FINITE; ring_polynomial; ring_powerseries; INFINITE;
    ABC_WITT_WEIGHT_SUM_ELIM]);;

let ABC_WITT_SUM_ALG_EQUIV_CONST = prove
 (`!(r:A ring) c.
        tr_mv_polynomial_sum_alg_equiv (poly_const r c:((V+W)->num)->A) =
        poly_const (poly_ring r (:W)) (poly_const r c)`,
  MATCH_ACCEPT_TAC TR_MV_POLYNOMIAL_SUM_ALG_EQUIV_CONST);;

let ABC_WITT_MAP_POLY_CONST = prove
 (`!(R:C ring) (k:B ring) (E:C->B) c.
        E (ring_0 R) = ring_0 k
        ==> E o (poly_const R c:(V->num)->C) = poly_const k (E c)`,
  ASM_SMT_TAC[poly_const; FUN_EQ_THM; o_THM]);;

let ABC_WITT_MAP_POLY_VAR = prove
 (`!(R:C ring) (k:B ring) (E:C->B) (a:V).
        E (ring_0 R) = ring_0 k /\ E (ring_1 R) = ring_1 k
        ==> E o (poly_var R a) = poly_var k a`,
  ASM_SMT_TAC[poly_var; FUN_EQ_THM; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Naturality.                                                               *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_AEVAL_COEFF_L_COEFF = prove
 (`!(r:A ring) (k:B ring) h (x:W->B) (m:V->num) f.
        ring_homomorphism(r,k) h /\ ring_polynomial r f /\
        (!i. x i IN ring_carrier k)
        ==> poly_extend (r,k) h x (abc_witt_coeff_l m f) =
            poly_extend (r,poly_ring k (:V)) (poly_const k o h)
              (tr_sum_elim (poly_var k) (\i. poly_const k (x i))) f m`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `E = poly_extend ((r:A ring),(k:B ring)) h (x:W->B)` THEN
  SUBGOAL_THEN `ring_homomorphism(poly_ring (r:A ring) (:W),(k:B ring)) E`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_EXTEND];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (k:B ring) (:V)`; `(:V+W)`;
                 `(poly_const (k:B ring):B->(V->num)->B) o (h:A->B)`;
                 `tr_sum_elim (poly_var (k:B ring))
                    (\i:W. poly_const k ((x:W->B) i)):(V+W)->(V->num)->B`;
                 `(\F. (E:((W->num)->A)->B) o F) o
                  (tr_mv_polynomial_sum_alg_equiv:
                     (((V+W)->num)->A)->(V->num)->(W->num)->A)`;
                 `f:((V+W)->num)->A`] POLY_EXTEND_UNIQUE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_POLY_CONST];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `poly_ring (poly_ring (r:A ring) (:W)) (:V)` THEN
      ASM_SIMP_TAC[ABC_WITT_SUM_ALG_EQUIV_HOM; RING_HOMOMORPHISM_POLY_RINGS];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM; ABC_WITT_SUM_ALG_EQUIV_CONST] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ABC_WITT_MAP_POLY_CONST o
        lhand o snd) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; POLY_EXTEND_CONST];
      MATCH_MP_TAC sum_INDUCT THEN CONJ_TAC THENL
       [ASM_SMT_TAC[o_THM; tr_sum_elim;
         TR_MV_POLYNOMIAL_SUM_ALG_EQUIV_X_INL; ABC_WITT_MAP_POLY_VAR;
         RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1];
        X_GEN_TAC `b:W` THEN REWRITE_TAC[IN_UNIV; o_THM; tr_sum_elim;
          TR_MV_POLYNOMIAL_SUM_ALG_EQUIV_X_INR] THEN
        W(MP_TAC o PART_MATCH (lhand o rand) ABC_WITT_MAP_POLY_CONST o
          lhand o snd) THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_0; POLY_EXTEND_VAR]];
      ASM_REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_THM; abc_witt_coeff_l]]);;
let ABC_WITT_AEVAL_COEFF_L = prove
 (`!(r:A ring) (k:B ring) h (x:W->(U->num)->B) (m:V->num) f.
        ring_homomorphism(r,k) h /\ ring_polynomial r f /\
        (!i. x i IN ring_carrier(poly_ring k (:U)))
        ==> poly_extend (r,poly_ring k (:U)) (poly_const k o h) x
                        (abc_witt_coeff_l m f) =
            abc_witt_coeff_l m
              (poly_extend (r,poly_ring k (:V+U)) (poly_const k o h)
                 (tr_sum_elim (\i. poly_var k (INL i:V+U))
                              (\i. tr_mv_polynomial_rename k (INR:U->V+U)
                                     (x i))) f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism((r:A ring),poly_ring (k:B ring) (:U)) (poly_const k o (h:A->B))
     /\
    ring_homomorphism((r:A ring),poly_ring (k:B ring) (:V+U)) (poly_const k o
      (h:A->B))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_WITT_AEVAL_COEFF_L_COEFF; abc_witt_coeff_l] THEN
  AP_THM_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (k:B ring) (:V+U)`;
                 `poly_ring (poly_ring (k:B ring) (:U)) (:V)`;
                 `(poly_const (k:B ring):B->((V+U)->num)->B) o (h:A->B)`; `(:V+W)`;
                 `tr_sum_elim (\i. poly_var (k:B ring) (INL i:V+U))
                    (\i. tr_mv_polynomial_rename k (INR:U->V+U) ((x:W->(U->num)->B)
                      i))`;
                 `tr_mv_polynomial_sum_alg_equiv:(((V+U)->num)->B)->(V->num)->(U->num)->B`;
                 `f:((V+W)->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ABC_WITT_SUM_ALG_EQUIV_HOM; GSYM RING_POLYNOMIAL; SUBSET;
     FORALL_IN_IMAGE;
                    IN_UNIV; FORALL_SUM_THM; tr_sum_elim] THEN
    REWRITE_TAC[RING_POLYNOMIAL; POLY_VAR_UNIV; tr_mv_polynomial_rename;
      POLY_EXTEND];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ABC_WITT_SUM_ALG_EQUIV_CONST];
    ASM_SIMP_TAC[FUN_EQ_THM; FORALL_SUM_THM; o_THM; tr_sum_elim;
      TR_MV_POLYNOMIAL_SUM_ALG_EQUIV_X_INL; TR_MV_POLYNOMIAL_SUM_ALG_EQUIV_RENAME_INR]]);;
