(* ========================================================================= *)
(* Affine Zariski closure of a set of points (the points where every         *)
(* polynomial vanishing on the set vanishes), the evaluation of a polynomial *)
(* after the substitution of a polynomial map (TR_ZCL_SUBST_EVAL), and the   *)
(* specialization of polynomial curves at 0                                  *)
(* (TR_POLYNOMIAL_CURVE_ZERO_MEM_ZCL).                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The coordinates are indexed by a set s:V->bool of variables; points are *)
(*   x:V->A, of which only the values on s matter, and a point of the affine *)
(*   space has x v IN ring_carrier k for v IN s. The field is k:A ring.      *)
(*   Polynomials are those of Library/ringtheory.ml (poly_ring k s,          *)
(*   evaluation poly_evaluate k p x).                                        *)
(* - The Zariski closure of S is tr_zcl k s S: the points at which every     *)
(*   polynomial that vanishes on S vanishes. The set is written out          *)
(*   (TR_MEM_ZCL_IFF). It always consists of points.                         *)
(* - Univariate polynomials are those of poly_ring k (:1), with poly_eval.   *)
(*   That the field is infinite is INFINITE(ring_carrier k).                 *)
(* Priority: prioritize_num, no numeric arithmetic.                          *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 19 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/complex_ring.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_zcl = new_definition
 `tr_zcl (k:A ring) (s:V->bool) S =
        {x:V->A | (!v. v IN s ==> x v IN ring_carrier k) /\
                  !p. p IN ring_carrier(poly_ring k s) /\
                      (!y. y IN S ==> poly_evaluate k p y = ring_0 k)
                      ==> poly_evaluate k p x = ring_0 k}`;;

let TR_MEM_ZCL_IFF = prove
 (`!(k:A ring) (s:V->bool) S x.
        x IN tr_zcl k s S <=>
        (!v. v IN s ==> x v IN ring_carrier k) /\
        !p. p IN ring_carrier(poly_ring k s) /\
            (!y. y IN S ==> poly_evaluate k p y = ring_0 k)
            ==> poly_evaluate k p x = ring_0 k`,
  REWRITE_TAC[tr_zcl; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Substitution of a polynomial map and evaluation.                          *)
(* ------------------------------------------------------------------------- *)

let TR_ZCL_SUBST_EVAL = prove
 (`!(k:A ring) (s:V->bool) (s':W->bool) f p x.
        (!j. j IN s' ==> f j IN ring_carrier(poly_ring k s)) /\
        p IN ring_carrier(poly_ring k s') /\
        (!v. v IN s ==> x v IN ring_carrier k)
        ==> poly_extend (k,poly_ring k s) (poly_const k) f p IN
            ring_carrier(poly_ring k s) /\
            poly_evaluate k (poly_extend (k,poly_ring k s) (poly_const k) f p) x =
            poly_evaluate k p (\j. poly_evaluate k (f j) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `poly_ring (k:A ring) (s:V->bool)`;
                   `s':W->bool`; `poly_const (k:A ring):A->(V->num)->A`;
                   `f:W->(V->num)->A`] RING_HOMOMORPHISM_POLY_EXTEND) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_ring (k:A ring) (s:V->bool)`; `k:A ring`;
                 `poly_const (k:A ring):A->(V->num)->A`; `s':W->bool`;
                 `f:W->(V->num)->A`;
                 `\q:(V->num)->A. poly_evaluate k q (x:V->A)`;
                 `p:(W->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; SUBSET; FORALL_IN_IMAGE] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EVALUATE THEN ASM SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[poly_evaluate] THEN MATCH_MP_TAC POLY_EXTEND_EQ THEN
  EXISTS_TAC `s':W->bool` THEN
  ASM_SIMP_TAC[o_THM; I_THM; GSYM poly_evaluate; POLY_EVALUATE_CONST;
               POLY_EVALUATE]);;

(* ------------------------------------------------------------------------- *)
(* A polynomial curve inside S away from 0 specializes into tr_zcl k s S.    *)
(* ------------------------------------------------------------------------- *)

let TR_POLYNOMIAL_CURVE_ZERO_MEM_ZCL = prove
 (`!(k:A ring) (s:V->bool) c S.
        field k /\ INFINITE(ring_carrier k) /\
        (!i. i IN s ==> c i IN ring_carrier(poly_ring k (:1))) /\
        (!t. t IN ring_carrier k /\ ~(t = ring_0 k)
             ==> (\i. poly_eval k (c i) t) IN S)
        ==> (\i. poly_eval k (c i) (ring_0 k)) IN tr_zcl k s S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[TR_MEM_ZCL_IFF; POLY_EVAL] THEN
  X_GEN_TAC `p:(V->num)->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier k
        ==> poly_extend (k,poly_ring k (:1)) (poly_const k)
              (c:V->(1->num)->A) p IN ring_carrier(poly_ring k (:1)) /\
            poly_eval k (poly_extend (k,poly_ring k (:1)) (poly_const k) c p) t =
            poly_evaluate k p (\i. poly_eval k (c i) t)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[poly_eval] THEN
    MATCH_MP_TAC TR_ZCL_SUBST_EVAL THEN EXISTS_TAC `s:V->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `ring_0 k:A`) THEN REWRITE_TAC[RING_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  SUBGOAL_THEN
   `poly_extend (k,poly_ring k (:1)) (poly_const k) (c:V->(1->num)->A) p =
    poly_0 k`
   (fun th -> REWRITE_TAC[th; POLY_EVAL_0]) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `poly_extend (k,poly_ring k (:1)) (poly_const k)
                    (c:V->(1->num)->A) p`] POLY_ROOT_BOUND) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; POLY_RING] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[GSYM INFINITE] THEN
  MATCH_MP_TAC INFINITE_SUPERSET THEN
  EXISTS_TAC `ring_carrier k DELETE (ring_0 k:A)` THEN
  ASM_SMT_TAC[INFINITE; FINITE_DELETE]);;
