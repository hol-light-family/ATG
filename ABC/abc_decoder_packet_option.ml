(* ========================================================================= *)
(* Polynomials in the variables V option as polynomials in the variables V   *)
(* with univariate polynomial coefficients (abc_decoder_option_equiv_right,  *)
(* the extra variable NONE being the univariate variable): coefficients,     *)
(* evaluation of the extra variable and Taylor shift in the extra variable   *)
(* (ABC_DECODER_OPTION_EQUIV_RIGHT_COEFF_COEFF, _EVAL_COEFF, _TAYLOR_COEFF). *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Multivariate polynomials are those of Library/ringtheory.ml (see        *)
(*   Tensor/tr_shared_mv_polynomial_coefficient.ml), with the convention of  *)
(*   ABC/abc_witt_defs.ml: polynomials over r:A ring in all variables of a   *)
(*   HOL type, ring_polynomial r f, computed in poly_ring r (:V). The        *)
(*   variables with the extra one are the HOL type V option. Univariate      *)
(*   polynomials are those in poly_ring r (:1) (see                          *)
(*   ABC/abc_decoder_packet_cartier.ml); the Taylor shift is                 *)
(*   poly_taylor_shift (Library/poly_root_count.ml).                         *)
(* - abc_decoder_option_elim a g o is a at NONE and g v at SOME v (o last,   *)
(*   so that abc_decoder_option_elim a g is a function on V option); for     *)
(*   n:num and m:V->num, abc_decoder_option_elim n m is the multi-index      *)
(*   with value n at NONE and m i at SOME i.                                 *)
(* - abc_decoder_option_equiv_right f is a function (V->num)->((1->num)->A)  *)
(*   defined by its coefficients (ABC_DECODER_OPTION_EQUIV_RIGHT_COEFF_COEFF *)
(*   holds by definition).                                                   *)
(* - The substitution of polynomials y i for the variables of f is           *)
(*   poly_extend (r,poly_ring r (:W)) (poly_const r) y f of the library;     *)
(*   variables and constants are poly_var r i and poly_const r a.            *)
(* - The typing is explicit: f a polynomial over r and x in the carrier of   *)
(*   r.                                                                      *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/poly_root_count.ml";;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
needs "Tensor/tr_shared_mv_polynomial_sum.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* abc_decoder_option_elim a g: a at NONE, g v at SOME v.                    *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_option_elim = new_recursive_definition option_RECURSION
 `(!(a:B) (g:V->B). abc_decoder_option_elim a g NONE = a) /\
  (!(a:B) (g:V->B) v. abc_decoder_option_elim a g (SOME v) = g v)`;;

(* ------------------------------------------------------------------------- *)
(* abc_decoder_option_equiv_right, by its coefficients.                      *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_option_equiv_right = new_definition
 `abc_decoder_option_equiv_right (f:(V option->num)->A) =
        \m:V->num. \n:1->num. f (abc_decoder_option_elim (n one) m)`;;

let ABC_DECODER_OPTION_EQUIV_RIGHT_COEFF_COEFF = prove
 (`!(f:(V option->num)->A) m n.
        abc_decoder_option_equiv_right f m (\u:1. n) =
        f (abc_decoder_option_elim n m)`,
  REWRITE_TAC[abc_decoder_option_equiv_right]);;

let ABC_DECODER_OPTION_PHI_INJ = prove
 (`!o1 o2:V option.
        abc_decoder_option_elim (INR one:V+1) INL o1 =
        abc_decoder_option_elim (INR one) INL o2 ==> o1 = o2`,
  MATCH_MP_TAC option_INDUCT THEN ASM_SMT_TAC[option_INDUCT;
    abc_decoder_option_elim]);;

let ABC_DECODER_OPTION_PHI_IMAGE = prove
 (`!w:V+1. w IN IMAGE (abc_decoder_option_elim (INR one) INL) (:V option)`,
  REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MATCH_MP_TAC sum_INDUCT THEN
  ASM_SMT_TAC[abc_decoder_option_elim; one]);;

let ABC_DECODER_OPTION_IN_POLY_UNIV = prove
 (`!(r:A ring) (f:(W->num)->A).
        f IN ring_carrier(poly_ring r (:W)) <=> ring_polynomial r f`,
  REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]);;

let ABC_DECODER_OPTION_EQUIV_RIGHT_ALT = prove
 (`!(r:A ring) (f:(V option->num)->A).
        f IN ring_carrier(poly_ring r (:V option))
        ==> abc_decoder_option_equiv_right f =
            tr_mv_polynomial_sum_alg_equiv
              (tr_mv_polynomial_rename r
                 (abc_decoder_option_elim (INR one:V+1) INL) f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; abc_decoder_option_equiv_right;
              tr_mv_polynomial_sum_alg_equiv] THEN
  MAP_EVERY X_GEN_TAC [`a:V->num`; `b:1->num`] THEN
  MP_TAC(ISPECL [`r:A ring`; `abc_decoder_option_elim (INR one:V+1) INL`;
                 `f:(V option->num)->A`; `tr_sum_elim (a:V->num) (b:1->num)`]
         TR_MV_POLYNOMIAL_RENAME_INJ_APPLY) THEN
  ASM_REWRITE_TAC[ABC_DECODER_OPTION_PHI_INJ; ABC_DECODER_OPTION_PHI_IMAGE] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[abc_decoder_option_elim; tr_sum_elim]);;

let ABC_DECODER_OPTION_EQUIV_RIGHT_HOM = prove
 (`!(r:A ring).
        ring_homomorphism
          (poly_ring r (:V option),poly_ring (poly_ring r (:1)) (:V))
          abc_decoder_option_equiv_right`,
  GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
  EXISTS_TAC
   `tr_mv_polynomial_sum_alg_equiv o
    tr_mv_polynomial_rename (r:A ring)
      (abc_decoder_option_elim (INR one:V+1) INL)` THEN
  SIMP_TAC[o_THM; ABC_DECODER_OPTION_EQUIV_RIGHT_ALT] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM;
    ring_isomorphisms; TR_MV_POLYNOMIAL_SUM_ALG_EQUIV_ISOMORPHISMS]);;

let ABC_DECODER_OPTION_ELIM_EQ_1 = prove
 (`!k (m:V->num).
        abc_decoder_option_elim k m = monomial_1 <=> k = 0 /\ m = monomial_1`,
  REWRITE_TAC[FUN_EQ_THM; monomial_1] THEN ASM_SMT_TAC[abc_decoder_option_elim;
    option_INDUCT]);;

let ABC_DECODER_OPTION_ELIM_EQ_VAR_NONE = prove
 (`!k (m:V->num).
        abc_decoder_option_elim k m = monomial_var NONE <=>
        k = 1 /\ m = monomial_1`,
  REWRITE_TAC[FUN_EQ_THM; monomial_1; monomial_var] THEN
  ASM_SMT_TAC[abc_decoder_option_elim; option_INDUCT]);;

let ABC_DECODER_OPTION_ELIM_EQ_VAR_SOME = prove
 (`!k (m:V->num) v.
        abc_decoder_option_elim k m = monomial_var (SOME v) <=>
        k = 0 /\ m = monomial_var v`,
  REWRITE_TAC[FUN_EQ_THM; monomial_var] THEN
  ASM_SMT_TAC[abc_decoder_option_elim; option_INDUCT]);;

let ABC_DECODER_OPTION_ONE_MONOMIAL_1 = prove
 (`!n:1->num. n = monomial_1 <=> n one = 0`,
  REWRITE_TAC[monomial_1; FUN_EQ_THM; FORALL_ONE_THM]);;

let ABC_DECODER_OPTION_ONE_MONOMIAL_VAR = prove
 (`!n:1->num. n = monomial_var one <=> n one = 1`,
  REWRITE_TAC[monomial_var; FUN_EQ_THM; FORALL_ONE_THM]);;

let ABC_DECODER_OPTION_EQUIV_RIGHT_CONST = prove
 (`!(r:A ring) c.
        abc_decoder_option_equiv_right (poly_const r c:(V option->num)->A) =
        poly_const (poly_ring r (:1)) (poly_const r c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:V->num`; `n:1->num`] THEN
  REWRITE_TAC[abc_decoder_option_equiv_right; poly_const;
              ABC_DECODER_OPTION_ELIM_EQ_1; POLY_RING_CLAUSES; poly_0;
              ABC_DECODER_OPTION_ONE_MONOMIAL_1] THEN
  ASM_CASES_TAC `m:V->num = monomial_1` THEN ASM_REWRITE_TAC[COND_ID]);;

let ABC_DECODER_OPTION_EQUIV_RIGHT_VAR_NONE = prove
 (`!(r:A ring).
        abc_decoder_option_equiv_right (poly_var r NONE:(V option->num)->A) =
        poly_const (poly_ring r (:1)) (poly_var r one)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:V->num`; `n:1->num`] THEN
  REWRITE_TAC[abc_decoder_option_equiv_right; poly_const; poly_var;
              ABC_DECODER_OPTION_ELIM_EQ_VAR_NONE; POLY_RING_CLAUSES; poly_0;
              ABC_DECODER_OPTION_ONE_MONOMIAL_VAR] THEN
  ASM_CASES_TAC `m:V->num = monomial_1` THEN ASM_REWRITE_TAC[COND_ID]);;

let ABC_DECODER_OPTION_EQUIV_RIGHT_VAR_SOME = prove
 (`!(r:A ring) v.
        abc_decoder_option_equiv_right
          (poly_var r (SOME v):(V option->num)->A) =
        poly_var (poly_ring r (:1)) v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:V->num`; `n:1->num`] THEN
  REWRITE_TAC[abc_decoder_option_equiv_right; poly_const; poly_var;
              ABC_DECODER_OPTION_ELIM_EQ_VAR_SOME; POLY_RING_CLAUSES; poly_0;
                  poly_1;
              ABC_DECODER_OPTION_ONE_MONOMIAL_1] THEN
  ASM_CASES_TAC `m:V->num = monomial_var v` THEN ASM_REWRITE_TAC[COND_ID]);;

let ABC_DECODER_OPTION_EQUIV_RIGHT_ADD = prove
 (`!(r:A ring) (p:(V option->num)->A) q.
        ring_polynomial r p /\ ring_polynomial r q
        ==> abc_decoder_option_equiv_right (poly_add r p q) =
            poly_add (poly_ring r (:1)) (abc_decoder_option_equiv_right p)
                     (abc_decoder_option_equiv_right q)`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; ABC_DECODER_OPTION_EQUIV_RIGHT_HOM;
    ABC_DECODER_OPTION_IN_POLY_UNIV; POLY_RING_CLAUSES]);;

let ABC_DECODER_OPTION_EQUIV_RIGHT_EVAL_COEFF = prove
 (`!(r:A ring) (f:(V option->num)->A) m x.
        ring_polynomial r f /\ x IN ring_carrier r
        ==> poly_eval r (abc_decoder_option_equiv_right f m) x =
            poly_extend (r,poly_ring r (:V)) (poly_const r)
              (abc_decoder_option_elim (poly_const r x) (poly_var r)) f m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(\q. (\p. poly_eval (r:A ring) p x) o q) o
     (abc_decoder_option_equiv_right:
        ((V option->num)->A)->(V->num)->(1->num)->A)`;
    `poly_extend (r,poly_ring r (:V)) (poly_const r)
       (abc_decoder_option_elim (poly_const r x) (poly_var r)):
       ((V option->num)->A)->(V->num)->A`;
    `r:A ring`; `(:V option)`; `poly_ring (r:A ring) (:V)`]
   RING_HOMOMORPHISMS_EQ_FROM_POLY_RING) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[ABC_DECODER_OPTION_IN_POLY_UNIV; o_THM]] THEN
  SUBGOAL_THEN
   `!w:V option.
      abc_decoder_option_elim (poly_const r x) (poly_var r) w IN
      ring_carrier(poly_ring (r:A ring) (:V))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC option_INDUCT THEN
    ASM_REWRITE_TAC[abc_decoder_option_elim; POLY_CONST; POLY_VAR_UNIV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (poly_ring (r:A ring) (:1)) (:V)` THEN
    ASM_SMT_TAC[ABC_DECODER_OPTION_EQUIV_RIGHT_HOM;
      RING_HOMOMORPHISM_POLY_RINGS; RING_HOMOMORPHISM_POLY_EVAL];
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POLY_CONST];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[o_THM; ABC_DECODER_OPTION_EQUIV_RIGHT_CONST; POLY_EXTEND_CONST;
                 RING_HOMOMORPHISM_POLY_CONST] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`; `r:A ring`;
      `\p. poly_eval (r:A ring) p x`; `poly_const r c:(1->num)->A`]
      POLY_COMPOSE_HOMOMORPHISM_CONST) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EVAL; POLY_CONST; POLY_EVAL_CONST];
    REWRITE_TAC[IN_UNIV] THEN MATCH_MP_TAC option_INDUCT THEN CONJ_TAC THENL
     [ALL_TAC; X_GEN_TAC `v:V`] THEN
    ASM_SIMP_TAC[o_THM; ABC_DECODER_OPTION_EQUIV_RIGHT_VAR_NONE;
      ABC_DECODER_OPTION_EQUIV_RIGHT_VAR_SOME; POLY_EXTEND_VAR;
      RING_HOMOMORPHISM_POLY_CONST; abc_decoder_option_elim] THENL
     [ASM_SMT_TAC[POLY_COMPOSE_HOMOMORPHISM_CONST; RING_HOMOMORPHISM_POLY_EVAL;
       POLY_VAR_UNIV; POLY_EVAL_VAR];
      MATCH_MP_TAC POLY_COMPOSE_HOMOMORPHISM_VAR THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EVAL]]]);;

let ABC_DECODER_OPTION_EQUIV_RIGHT_TAYLOR_COEFF = prove
 (`!(r:A ring) (f:(V option->num)->A) m x.
        ring_polynomial r f /\ x IN ring_carrier r
        ==> poly_taylor_shift r x (abc_decoder_option_equiv_right f m) =
            abc_decoder_option_equiv_right
              (poly_extend (r,poly_ring r (:V option))
                 (poly_const r)
                 (abc_decoder_option_elim
                    (poly_add r (poly_const r x) (poly_var r NONE))
                    (\j. poly_var r (SOME j)))
                 f) m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(\q. poly_taylor_shift (r:A ring) x o q) o
     (abc_decoder_option_equiv_right:
        ((V option->num)->A)->(V->num)->(1->num)->A)`;
    `(abc_decoder_option_equiv_right:
        ((V option->num)->A)->(V->num)->(1->num)->A) o
     poly_extend (r,poly_ring r (:V option)) (poly_const r)
       (abc_decoder_option_elim
          (poly_add r (poly_const r x) (poly_var r NONE))
          (\j. poly_var (r:A ring) (SOME j)))`;
    `r:A ring`; `(:V option)`; `poly_ring (poly_ring (r:A ring) (:1)) (:V)`]
   RING_HOMOMORPHISMS_EQ_FROM_POLY_RING) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[ABC_DECODER_OPTION_IN_POLY_UNIV; o_THM]] THEN
  SUBGOAL_THEN
   `!w:V option.
      abc_decoder_option_elim (poly_add r (poly_const r x) (poly_var r NONE))
        (\j. poly_var r (SOME j)) w IN
      ring_carrier(poly_ring (r:A ring) (:V option))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC option_INDUCT THEN
    ASM_SMT_TAC[abc_decoder_option_elim; ABC_DECODER_OPTION_IN_POLY_UNIV;
      RING_POLYNOMIAL_ADD;
      RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; ABC_DECODER_OPTION_EQUIV_RIGHT_HOM;
      RING_HOMOMORPHISM_POLY_RINGS; RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT];
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; ABC_DECODER_OPTION_EQUIV_RIGHT_HOM;
      RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POLY_CONST];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[o_THM; ABC_DECODER_OPTION_EQUIV_RIGHT_CONST; POLY_EXTEND_CONST;
                 RING_HOMOMORPHISM_POLY_CONST] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`; `poly_ring (r:A ring) (:1)`;
      `poly_taylor_shift (r:A ring) x`; `poly_const r c:(1->num)->A`]
      POLY_COMPOSE_HOMOMORPHISM_CONST) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT; POLY_CONST;
                 POLY_TAYLOR_SHIFT_CONST];
    REWRITE_TAC[IN_UNIV] THEN MATCH_MP_TAC option_INDUCT THEN CONJ_TAC THENL
     [ALL_TAC; X_GEN_TAC `v:V`] THEN
    ASM_SIMP_TAC[o_THM; POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST;
      abc_decoder_option_elim; ABC_DECODER_OPTION_EQUIV_RIGHT_VAR_NONE;
      ABC_DECODER_OPTION_EQUIV_RIGHT_VAR_SOME] THENL
     [ASM_SIMP_TAC[ABC_DECODER_OPTION_EQUIV_RIGHT_ADD; RING_POLYNOMIAL_CONST;
                   RING_POLYNOMIAL_VAR; ABC_DECODER_OPTION_EQUIV_RIGHT_CONST;
                   ABC_DECODER_OPTION_EQUIV_RIGHT_VAR_NONE] THEN
      ASM_SMT_TAC[POLY_CONST_ADD; POLY_COMPOSE_HOMOMORPHISM_CONST;
        RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT; POLY_VAR_UNIV;
        POLY_TAYLOR_SHIFT_VAR; POLY_RING_CLAUSES; POLY_ADD_SYM;
        RING_POWERSERIES_VAR; RING_POWERSERIES_CONST];
      ASM_SMT_TAC[POLY_COMPOSE_HOMOMORPHISM_VAR;
        RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT]]]);;

(* ------------------------------------------------------------------------- *)
(* Substitution into a subring: polynomials in the variables of tw, put for  *)
(* the variables of a polynomial over S, give a polynomial in the variables  *)
(* of tw.                                                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_TRANSFER_EXTEND_SUBRING = prove
 (`!(r:A ring) (S:V->bool) (tw:W->bool) x p.
        (!i. i IN S ==> x i IN ring_carrier(poly_ring r tw)) /\
        p IN ring_carrier(poly_ring r S)
        ==> poly_extend (r,poly_ring r (:W)) (poly_const r) x p IN
            ring_carrier(poly_ring r tw)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `poly_ring (r:A ring) (:W)`; `S:V->bool`;
    `poly_const (r:A ring):A->(W->num)->A`; `x:V->(W->num)->A`;
    `poly_extend (r,poly_ring r (tw:W->bool)) (poly_const r)
       (x:V->(W->num)->A)`; `p:(V->num)->A`] POLY_EXTEND_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_MV_POLYNOMIAL_HOM_POLY_RING_UNIV;
        RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POLY_CONST];
      ASM_SMT_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST];
      ASM_SMT_TAC[POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[POLY_EXTEND]]);;
