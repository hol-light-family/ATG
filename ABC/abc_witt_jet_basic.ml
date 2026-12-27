(* ========================================================================= *)
(* Elementary Witt jets: the jet congruence abc_witt_jet p s r z d f g (the  *)
(* translate of f - g by z vanishes through weight d for the slot weights)   *)
(* as a coefficient condition, and the congruence rules (equivalence, sums,  *)
(* products).                                                                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_defs.ml and ABC/abc_witt_eval.ml. A jet       *)
(*   statement assumes prime p /\ ~(p = 2), the base point z in the carrier  *)
(*   of abc_witt_w p s r slotwise (!i. z i IN ...) and the polynomials in    *)
(*   abc_witt_wp r s.                                                        *)
(* - Finite sums are ring_sum of abc_witt_wp r s over a finite index set.    *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_witt_eval.ml";;
needs "ABC/abc_witt_weights_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_WITT_WP_OPS = prove
 (`!(r:A ring) s.
        poly_add r = ring_add(abc_witt_wp r s:((V#num->num)->A)ring) /\
        poly_sub r = ring_sub(abc_witt_wp r s:((V#num->num)->A)ring) /\
        poly_neg r = ring_neg(abc_witt_wp r s:((V#num->num)->A)ring) /\
        poly_mul r = ring_mul(abc_witt_wp r s:((V#num->num)->A)ring) /\
        poly_pow r = ring_pow(abc_witt_wp r s:((V#num->num)->A)ring) /\
        poly_0 r = ring_0(abc_witt_wp r s:((V#num->num)->A)ring) /\
        poly_1 r = ring_1(abc_witt_wp r s:((V#num->num)->A)ring)`,
  REWRITE_TAC[abc_witt_wp; POLY_RING_CLAUSES]);;

let ABC_WITT_WP_CLOSED = prove
 (`!(r:A ring) s (f:(V#num->num)->A) g n.
        f IN ring_carrier(abc_witt_wp r s) /\ g IN ring_carrier(abc_witt_wp r s)
        ==> poly_add r f g IN ring_carrier(abc_witt_wp r s) /\
            poly_sub r f g IN ring_carrier(abc_witt_wp r s) /\
            poly_mul r f g IN ring_carrier(abc_witt_wp r s) /\
            poly_neg r f IN ring_carrier(abc_witt_wp r s) /\
            poly_pow r f n IN ring_carrier(abc_witt_wp r s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ABC_WITT_WP_OPS] THEN
  SIMP_TAC[RING_ADD; RING_SUB; RING_MUL; RING_NEG; RING_POW]);;

let ABC_WITT_WP_CONST = prove
 (`!(r:A ring) s c.
        c IN ring_carrier r
        ==> (poly_const r c:(V#num->num)->A) IN ring_carrier(abc_witt_wp r s)`,
  SIMP_TAC[abc_witt_wp; POLY_RING_CLAUSES; IN_ELIM_THM; RING_POLYNOMIAL_CONST;
           POLY_VARS_CONST; EMPTY_SUBSET]);;

let ABC_WITT_WP_COEFF = prove
 (`!(r:A ring) s (f:(V#num->num)->A) m.
        f IN ring_carrier(abc_witt_wp r s) ==> f m IN ring_carrier r`,
  SIMP_TAC[abc_witt_wp; POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial;
           ring_powerseries]);;

let ABC_WITT_SHIFT_COEFF = prove
 (`!p s (r:A ring) (z:V->num->A) f m.
        prime p /\ ~(p = 2) /\ (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_shift p s r z f m IN ring_carrier r`,
  ASM_SMT_TAC[ABC_WITT_WP_COEFF; ABC_WITT_SHIFT_WP]);;

let ABC_WITT_SHIFT_POLY_OPS = prove
 (`!p s (r:A ring) (z:V->num->A) f g.
        prime p /\ ~(p = 2) /\ (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\ g IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_shift p s r z (poly_add r f g) =
            poly_add r (abc_witt_shift p s r z f) (abc_witt_shift p s r z g) /\
            abc_witt_shift p s r z (poly_sub r f g) =
            poly_sub r (abc_witt_shift p s r z f) (abc_witt_shift p s r z g) /\
            abc_witt_shift p s r z (poly_mul r f g) =
            poly_mul r (abc_witt_shift p s r z f) (abc_witt_shift p s r z g) /\
            abc_witt_shift p s r z (poly_neg r f) =
            poly_neg r (abc_witt_shift p s r z f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_WITT_RING_HOMOMORPHISM_SHIFT) THEN
  ASM_REWRITE_TAC[ABC_WITT_WP_OPS] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
    MATCH_MP RING_HOMOMORPHISM_SUB th; MATCH_MP RING_HOMOMORPHISM_MUL th;
    MATCH_MP RING_HOMOMORPHISM_NEG th]));;

let ABC_WITT_JET_REFL = prove
 (`!p s (r:A ring) (z:V->num->A) d f.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_jet p s r z d f f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_jet] THEN
  SUBGOAL_THEN `poly_sub r f f = ring_0(abc_witt_wp r s:((V#num->num)->A)ring)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ABC_WITT_WP_OPS] THEN ASM_SIMP_TAC[RING_SUB_REFL]; ALL_TAC] THEN
  ASM_SMT_TAC[ABC_WITT_RING_HOMOMORPHISM_SHIFT; RING_HOMOMORPHISM_0; abc_witt_wp; POLY_RING_CLAUSES;
    ABC_WITT_HIGH_ZERO]);;

let ABC_WITT_JET_IFF_COEFF = prove
 (`!p s (r:A ring) (z:V->num->A) d f g.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        g IN ring_carrier(abc_witt_wp r s)
        ==> (abc_witt_jet p s r z d f g <=>
             !m. abc_witt_weight (abc_witt_wt p) m <= d
                 ==> abc_witt_shift p s r z f m = abc_witt_shift p s r z g m)`,
  ASM_SMT_TAC[abc_witt_jet; ABC_WITT_SHIFT_POLY_OPS; abc_witt_high; abc_witt_on_supp; poly_sub;
    RING_SUB_EQ_0; ABC_WITT_SHIFT_COEFF; REAL_NOT_LE]);;

let ABC_WITT_JET_SYMM = prove
 (`!p s (r:A ring) (z:V->num->A) d f g.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        g IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_jet p s r z d f g
        ==> abc_witt_jet p s r z d g f`,
  ASM_SMT_TAC[ABC_WITT_JET_IFF_COEFF]);;
let ABC_WITT_JET_TRANS = prove
 (`!p s (r:A ring) (z:V->num->A) d f g u.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        g IN ring_carrier(abc_witt_wp r s) /\
        u IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_jet p s r z d f g /\ abc_witt_jet p s r z d g u
        ==> abc_witt_jet p s r z d f u`,
  ASM_SMT_TAC[ABC_WITT_JET_IFF_COEFF]);;

let ABC_WITT_JET_ADD = prove
 (`!p s (r:A ring) (z:V->num->A) d f g u v.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        g IN ring_carrier(abc_witt_wp r s) /\
        u IN ring_carrier(abc_witt_wp r s) /\
        v IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_jet p s r z d f g /\ abc_witt_jet p s r z d u v
        ==> abc_witt_jet p s r z d (poly_add r f u) (poly_add r g v)`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `abc_witt_jet p s r (z:V->num->A) d f g` THEN
  UNDISCH_TAC `abc_witt_jet p s r (z:V->num->A) d u v` THEN
  ASM_SIMP_TAC[ABC_WITT_JET_IFF_COEFF; ABC_WITT_WP_CLOSED; ABC_WITT_SHIFT_POLY_OPS; poly_add]);;

let ABC_WITT_JET_SUB = prove
 (`!p s (r:A ring) (z:V->num->A) d f g u v.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        g IN ring_carrier(abc_witt_wp r s) /\
        u IN ring_carrier(abc_witt_wp r s) /\
        v IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_jet p s r z d f g /\ abc_witt_jet p s r z d u v
        ==> abc_witt_jet p s r z d (poly_sub r f u) (poly_sub r g v)`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `abc_witt_jet p s r (z:V->num->A) d f g` THEN
  UNDISCH_TAC `abc_witt_jet p s r (z:V->num->A) d u v` THEN
  ASM_SIMP_TAC[ABC_WITT_JET_IFF_COEFF; ABC_WITT_WP_CLOSED; ABC_WITT_SHIFT_POLY_OPS; poly_sub]);;

let ABC_WITT_JET_MUL_LEFT = prove
 (`!p s (r:A ring) (z:V->num->A) d f g u.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        g IN ring_carrier(abc_witt_wp r s) /\
        u IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_jet p s r z d f g
        ==> abc_witt_jet p s r z d (poly_mul r u f) (poly_mul r u g)`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `abc_witt_jet p s r (z:V->num->A) d f g` THEN
  REWRITE_TAC[abc_witt_jet] THEN
  SUBGOAL_THEN `poly_sub r (poly_mul r u f) (poly_mul r u g) = poly_mul r u (poly_sub r (f:(V#num->num)->A) g)` SUBST1_TAC THENL
   [REWRITE_TAC[ABC_WITT_WP_OPS] THEN MATCH_MP_TAC(RING_RULE `ring_sub r (ring_mul r u f) (ring_mul
     r u g) = ring_mul r u (ring_sub r f g):A`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_WITT_SHIFT_POLY_OPS; ABC_WITT_WP_CLOSED] THEN DISCH_TAC THEN
  MATCH_MP_TAC ABC_WITT_HIGH_MUL_LEFT THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_WP_RING_POLYNOMIAL; ABC_WITT_SHIFT_WP];
    MATCH_MP_TAC ABC_WITT_WP_RING_POLYNOMIAL THEN EXISTS_TAC `s:num` THEN
    ASM_SIMP_TAC[ABC_WITT_WP_CLOSED; ABC_WITT_SHIFT_WP];
    SIMP_TAC[abc_witt_wt; REAL_POW_LE; REAL_POS]]);;
let ABC_WITT_JET_MUL_RIGHT = prove
 (`!p s (r:A ring) (z:V->num->A) d f g u.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        g IN ring_carrier(abc_witt_wp r s) /\
        u IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_jet p s r z d f g
        ==> abc_witt_jet p s r z d (poly_mul r f u) (poly_mul r g u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_mul r f u = poly_mul r u (f:(V#num->num)->A) /\ poly_mul r g u = poly_mul r u g`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[ABC_WITT_WP_OPS] THEN
    ASM_MESON_TAC[RING_MUL_SYM];
    MATCH_MP_TAC ABC_WITT_JET_MUL_LEFT THEN ASM_REWRITE_TAC[]]);;
let ABC_WITT_JET_MUL = prove
 (`!p s (r:A ring) (z:V->num->A) d f g u v.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        g IN ring_carrier(abc_witt_wp r s) /\
        u IN ring_carrier(abc_witt_wp r s) /\
        v IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_jet p s r z d f g /\ abc_witt_jet p s r z d u v
        ==> abc_witt_jet p s r z d (poly_mul r f u) (poly_mul r g v)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_JET_TRANS THEN
  EXISTS_TAC `poly_mul r g (u:(V#num->num)->A)` THEN
  ASM_SIMP_TAC[ABC_WITT_WP_CLOSED; ABC_WITT_JET_MUL_RIGHT; ABC_WITT_JET_MUL_LEFT]);;

let ABC_WITT_JET_SUM = prove
 (`!p s (r:A ring) (z:V->num->A) d (t:K->bool) a b.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\ FINITE t /\
        (!i. i IN t
             ==> a i IN ring_carrier(abc_witt_wp r s) /\
                 b i IN ring_carrier(abc_witt_wp r s) /\
                 abc_witt_jet p s r z d (a i) (b i))
        ==> abc_witt_jet p s r z d (ring_sum (abc_witt_wp r s) t a)
                                   (ring_sum (abc_witt_wp r s) t b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `!i. i IN t
                   ==> (a:K->(V#num->num)->A) i IN ring_carrier(abc_witt_wp r s) /\
                       (b:K->(V#num->num)->A) i IN ring_carrier(abc_witt_wp r s) /\
                       abc_witt_jet p s r (z:V->num->A) d (a i) (b i)` THEN
  UNDISCH_TAC `FINITE (t:K->bool)` THEN SPEC_TAC(`t:K->bool`,`t:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_SUM_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN ASM_SMT_TAC[ABC_WITT_JET_REFL;
    RING_0; ABC_WITT_WP_OPS; ABC_WITT_JET_ADD; RING_SUM]);;
