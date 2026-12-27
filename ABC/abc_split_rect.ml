(* ========================================================================= *)
(* Bounds in Witt variables and product jets for mixed polynomials. The      *)
(* degree bound in the Witt variables (abc_split_witt_deg) and the           *)
(* rectangular truncation (abc_split_rect) are closed under the ring         *)
(* operations: monotonicity, zero, sums, differences, products, constants,   *)
(* one, variables and ordinary polynomials (ABC_SPLIT_WITT_DEG_MONO, _ZERO,  *)
(* _ADD, _SUB, _MUL, _C, _ONE, _X, _ORDINARY); abc_split_rect is an          *)
(* equivalence compatible with constants, sums and products                  *)
(* (ABC_SPLIT_RECT_REFL, _SYMM, _TRANS, _C, _ADD, _MUL, _MUL_LEFT,           *)
(* _MUL_RIGHT).                                                              *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_split_core.ml and                        *)
(* ABC/abc_witt_jet_basic.ml).                                               *)
(* - Mixed polynomials: the ring abc_split_mixed r s = poly_ring             *)
(*   (abc_witt_wp r s) (:V); zero, one, variables, constants, sums,          *)
(*   differences and products of mixed polynomials are poly_0, poly_1,       *)
(*   poly_var, poly_const, poly_add, poly_sub, poly_mul over the coefficient *)
(*   ring abc_witt_wp r s. That f is a mixed polynomial, f IN                *)
(*   ring_carrier(abc_split_mixed r s), is a hypothesis where the proof      *)
(*   needs it (products, and every rule for abc_split_rect, since the jet    *)
(*   rules of ABC/abc_witt_jet_basic.ml need polynomials).                   *)
(* - The rules for abc_split_rect assume what the jet rules assume:          *)
(*   prime p /\ ~(p = 2) (the prime 2 is excluded in ABC/abc_witt_vec.ml)    *)
(*   and the base point z in the carrier of abc_witt_w p s r at every i.     *)
(* - Proofs: coefficientwise from the rules of ABC/abc_witt_weights_basic.ml *)
(*   and ABC/abc_witt_jet_basic.ml; products through ring_sum over the       *)
(*   factorizations of a monomial (finite for finite support). Auxiliary     *)
(*   lemmas ABC_SPLIT_RECT_COEFF_LEMMA and ABC_SPLIT_RECT_DIVISORPAIR_LEMMA  *)
(*   (two monomials with product m: finite supports, the degrees add).       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_split_core.ml";;
needs "ABC/abc_witt_jet_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Degree bounds in the Witt variables.                                      *)
(* ------------------------------------------------------------------------- *)

let ABC_SPLIT_WITT_DEG_MONO = prove
 (`!(r:A ring) p d e (f:(V->num)->(V#num->num)->A).
        abc_split_witt_deg r p d f /\ d <= e
        ==> abc_split_witt_deg r p e f`,
  REWRITE_TAC[abc_split_witt_deg] THEN MESON_TAC[ABC_WITT_DEG_MONO]);;

let ABC_SPLIT_WITT_DEG_ZERO = prove
 (`!(r:A ring) s p d.
        abc_split_witt_deg r p d
          (poly_0 (abc_witt_wp r s):(V->num)->(V#num->num)->A)`,
  ASM_SMT_TAC[abc_split_witt_deg; poly_0; poly_const; abc_witt_wp;
    POLY_RING_CLAUSES; ABC_WITT_DEG_ZERO]);;

let ABC_SPLIT_WITT_DEG_ADD = prove
 (`!(r:A ring) s p d (f:(V->num)->(V#num->num)->A) g.
        abc_split_witt_deg r p d f /\ abc_split_witt_deg r p d g
        ==> abc_split_witt_deg r p d (poly_add (abc_witt_wp r s) f g)`,
  ASM_SMT_TAC[abc_split_witt_deg; poly_add; abc_witt_wp; POLY_RING_CLAUSES;
    ABC_WITT_DEG_ADD]);;

let ABC_SPLIT_WITT_DEG_SUB = prove
 (`!(r:A ring) s p d (f:(V->num)->(V#num->num)->A) g.
        abc_split_witt_deg r p d f /\ abc_split_witt_deg r p d g
        ==> abc_split_witt_deg r p d (poly_sub (abc_witt_wp r s) f g)`,
  ASM_SMT_TAC[abc_split_witt_deg; poly_sub; abc_witt_wp; POLY_RING_CLAUSES;
    ABC_WITT_DEG_SUB]);;

let ABC_SPLIT_WITT_DEG_MUL = prove
 (`!(r:A ring) s p d e (f:(V->num)->(V#num->num)->A) g.
        f IN ring_carrier(abc_split_mixed r s) /\
        g IN ring_carrier(abc_split_mixed r s) /\
        abc_split_witt_deg r p d f /\ abc_split_witt_deg r p e g
        ==> abc_split_witt_deg r p (d + e) (poly_mul (abc_witt_wp r s) f g)`,
  REWRITE_TAC[abc_split_witt_deg; abc_split_mixed] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[poly_mul] THEN
  MATCH_MP_TAC(REWRITE_RULE[]
   (ISPECL [`abc_witt_wp (r:A ring) s:((V#num->num)->A)ring`;
            `\x:(V#num->num)->A. abc_witt_deg r (abc_witt_wt p) (d + e) x`]
           RING_SUM_CLOSED)) THEN
  SIMP_TAC[abc_witt_wp; POLY_RING_CLAUSES; ABC_WITT_DEG_ZERO; ABC_WITT_DEG_ADD;
    FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  ASM_SMT_TAC[ABC_WITT_DEG_MUL; ABC_WITT_WP_RING_POLYNOMIAL;
    POLY_MONOMIAL_IN_CARRIER]);;

let ABC_SPLIT_WITT_DEG_C = prove
 (`!(r:A ring) s p d (a:(V#num->num)->A).
        abc_witt_deg r (abc_witt_wt p) d a
        ==> abc_split_witt_deg r p d
              (poly_const (abc_witt_wp r s) a:(V->num)->(V#num->num)->A)`,
  ASM_SMT_TAC[abc_split_witt_deg; poly_const; abc_witt_wp; POLY_RING_CLAUSES;
    ABC_WITT_DEG_ZERO]);;

let ABC_SPLIT_WITT_DEG_ONE = prove
 (`!(r:A ring) s p.
        abc_split_witt_deg r p (&0)
          (poly_1 (abc_witt_wp r s):(V->num)->(V#num->num)->A)`,
  ASM_SMT_TAC[abc_split_witt_deg; poly_1; poly_const; abc_witt_wp;
    POLY_RING_CLAUSES; ABC_WITT_DEG_ZERO; ABC_WITT_DEG_ONE]);;

let ABC_SPLIT_WITT_DEG_X = prove
 (`!(r:A ring) s p (i:V).
        abc_split_witt_deg r p (&0) (poly_var (abc_witt_wp r s) i)`,
  ASM_SMT_TAC[abc_split_witt_deg; poly_var; abc_witt_wp; POLY_RING_CLAUSES;
    ABC_WITT_DEG_ZERO; ABC_WITT_DEG_ONE]);;

let ABC_SPLIT_WITT_DEG_ORDINARY = prove
 (`!(r:A ring) p (q:(V->num)->A).
        abc_split_witt_deg r p (&0) (abc_split_ordinary r q)`,
  SIMP_TAC[abc_split_witt_deg; abc_split_ordinary; ABC_WITT_DEG_C;
    REAL_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Rectangular truncation.                                                   *)
(* ------------------------------------------------------------------------- *)

let ABC_SPLIT_RECT_COEFF_LEMMA = prove
 (`!(r:A ring) s (f:(V->num)->(V#num->num)->A) m.
        f IN ring_carrier(abc_split_mixed r s)
        ==> f m IN ring_carrier(abc_witt_wp r s)`,
  REWRITE_TAC[abc_split_mixed] THEN MESON_TAC[POLY_MONOMIAL_IN_CARRIER]);;

let ABC_SPLIT_RECT_REFL = prove
 (`!p s (r:A ring) (z:V->num->A) d J f.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_split_mixed r s)
        ==> abc_split_rect p s r z d J f f`,
  ASM_SMT_TAC[abc_split_rect; ABC_WITT_JET_REFL; ABC_SPLIT_RECT_COEFF_LEMMA]);;

let ABC_SPLIT_RECT_SYMM = prove
 (`!p s (r:A ring) (z:V->num->A) d J f g.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_split_mixed r s) /\
        g IN ring_carrier(abc_split_mixed r s) /\
        abc_split_rect p s r z d J f g
        ==> abc_split_rect p s r z d J g f`,
  ASM_SMT_TAC[abc_split_rect; ABC_WITT_JET_SYMM; ABC_SPLIT_RECT_COEFF_LEMMA]);;

let ABC_SPLIT_RECT_TRANS = prove
 (`!p s (r:A ring) (z:V->num->A) d J f g u.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_split_mixed r s) /\
        g IN ring_carrier(abc_split_mixed r s) /\
        u IN ring_carrier(abc_split_mixed r s) /\
        abc_split_rect p s r z d J f g /\ abc_split_rect p s r z d J g u
        ==> abc_split_rect p s r z d J f u`,
  ASM_SMT_TAC[abc_split_rect; ABC_WITT_JET_TRANS;
    ABC_SPLIT_RECT_COEFF_LEMMA]);;

let ABC_SPLIT_RECT_C = prove
 (`!p s (r:A ring) (z:V->num->A) d J a b.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        a IN ring_carrier(abc_witt_wp r s) /\
        b IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_jet p s r z d a b
        ==> abc_split_rect p s r z d J (poly_const (abc_witt_wp r s) a)
                                       (poly_const (abc_witt_wp r s) b)`,
  ASM_SMT_TAC[abc_split_rect; poly_const; ABC_WITT_JET_REFL; RING_0]);;

let ABC_SPLIT_RECT_ADD = prove
 (`!p s (r:A ring) (z:V->num->A) d J f g u v.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_split_mixed r s) /\
        g IN ring_carrier(abc_split_mixed r s) /\
        u IN ring_carrier(abc_split_mixed r s) /\
        v IN ring_carrier(abc_split_mixed r s) /\
        abc_split_rect p s r z d J f g /\ abc_split_rect p s r z d J u v
        ==> abc_split_rect p s r z d J (poly_add (abc_witt_wp r s) f u)
                                       (poly_add (abc_witt_wp r s) g v)`,
  ASM_SMT_TAC[abc_split_rect; poly_add; abc_witt_wp; POLY_RING_CLAUSES;
    ABC_WITT_JET_ADD; ABC_SPLIT_RECT_COEFF_LEMMA]);;

let ABC_SPLIT_RECT_DIVISORPAIR_LEMMA = prove
 (`!(m1:V->num) m2 m.
        monomial_mul m1 m2 = m /\ FINITE(monomial_vars m)
        ==> FINITE(monomial_vars m1) /\ FINITE(monomial_vars m2) /\
            monomial_deg m = monomial_deg m1 + monomial_deg m2`,
  ASM_SMT_TAC[MONOMIAL_VARS_MUL; FINITE_UNION; MONOMIAL_DEG_MUL;
    monomial]);;

let ABC_SPLIT_RECT_MUL = prove
 (`!p s (r:A ring) (z:V->num->A) d J f g u v.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_split_mixed r s) /\
        g IN ring_carrier(abc_split_mixed r s) /\
        u IN ring_carrier(abc_split_mixed r s) /\
        v IN ring_carrier(abc_split_mixed r s) /\
        abc_split_rect p s r z d J f g /\ abc_split_rect p s r z d J u v
        ==> abc_split_rect p s r z d J (poly_mul (abc_witt_wp r s) f u)
                                       (poly_mul (abc_witt_wp r s) g v)`,
  REWRITE_TAC[abc_split_rect] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[poly_mul] THEN MATCH_MP_TAC ABC_WITT_JET_SUM THEN
  ASM_REWRITE_TAC[MONOMIAL_FINITE_DIVISORPAIRS; FORALL_PAIR_THM;
    IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`m1:V->num`; `m2:V->num`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MUL; ABC_SPLIT_RECT_COEFF_LEMMA; abc_witt_wp;
    POLY_RING_CLAUSES] THEN
  MATCH_MP_TAC ABC_WITT_JET_MUL THEN
  ASM_SMT_TAC[ABC_SPLIT_RECT_COEFF_LEMMA; ABC_SPLIT_RECT_DIVISORPAIR_LEMMA]);;

let ABC_SPLIT_RECT_MUL_LEFT = prove
 (`!p s (r:A ring) (z:V->num->A) d J f g u.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_split_mixed r s) /\
        g IN ring_carrier(abc_split_mixed r s) /\
        u IN ring_carrier(abc_split_mixed r s) /\
        abc_split_rect p s r z d J f g
        ==> abc_split_rect p s r z d J (poly_mul (abc_witt_wp r s) u f)
                                       (poly_mul (abc_witt_wp r s) u g)`,
  ASM_SMT_TAC[ABC_SPLIT_RECT_MUL; ABC_SPLIT_RECT_REFL]);;

let ABC_SPLIT_RECT_MUL_RIGHT = prove
 (`!p s (r:A ring) (z:V->num->A) d J f g u.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_split_mixed r s) /\
        g IN ring_carrier(abc_split_mixed r s) /\
        u IN ring_carrier(abc_split_mixed r s) /\
        abc_split_rect p s r z d J f g
        ==> abc_split_rect p s r z d J (poly_mul (abc_witt_wp r s) f u)
                                       (poly_mul (abc_witt_wp r s) g u)`,
  ASM_SMT_TAC[ABC_SPLIT_RECT_MUL; ABC_SPLIT_RECT_REFL]);;
