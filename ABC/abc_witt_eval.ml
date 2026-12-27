(* ========================================================================= *)
(* Evaluation and composition on Witt variables: evaluation of variables,    *)
(* constants and monomials, mapping Witt vectors slotwise, composing ring    *)
(* homomorphisms with evaluation, translations (abc_witt_shift) and their    *)
(* composition, and the slot expansion abc_witt_expand_w of polynomials with *)
(* Witt vector coefficients.                                                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_defs.ml: the ring of Witt vectors is          *)
(*   abc_witt_w p s r, a tuple of Witt vectors is z:V->num->A with every z i *)
(*   in the carrier, a scalar polynomial is f IN                             *)
(*   ring_carrier(abc_witt_wp r s); a map g is applied to the slots of a     *)
(*   Witt vector x as g o x, the constant polynomials of the slots of x are  *)
(*   poly_const r o x, and g is applied to the coefficients of a polynomial  *)
(*   f as g o f. Statements using the Witt ring assume prime p /\ ~(p = 2).  *)
(* - Algebra maps are explicit ring homomorphisms h (see                     *)
(*   ABC/abc_witt_defs.ml). A homomorphism g from a to b of algebras over r  *)
(*   is a ring homomorphism with g o h = h' on the carrier, where h and h'   *)
(*   are the algebra maps of a and b; in ABC_WITT_ALG_HOM_WAEVAL the algebra *)
(*   map of b is taken to be g o h. A homomorphism of algebras over r out of *)
(*   a polynomial ring is a ring homomorphism g with                         *)
(*   g (poly_const r c) = h c.                                               *)
(* - The evaluation at z of f with Witt vector coefficients is               *)
(*   poly_extend (abc_witt_w p s r,abc_witt_w p s r) I z f.                  *)
(* - The evaluation lemmas that do not use the Witt ring assume only that    *)
(*   the relevant slot values are in the carrier (no hypothesis on p).       *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 46 of the 52 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_witt_defs.ml";;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Basic evaluation.                                                         *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_SLOT_WX = prove
 (`!(r:A ring) s (i:V) j. j < s ==> abc_witt_wx r s i j = poly_var r (i,j)`,
  SIMP_TAC[abc_witt_wx]);;
let ABC_WITT_HOM_RESTRICT_POLY = prove
 (`!(r:A ring) (a:B ring) (s:V->bool) t g.
        s SUBSET t /\ ring_homomorphism(poly_ring r t,a) g
        ==> ring_homomorphism(poly_ring r s,a) g`,
  ASM_SMT_TAC[I_O_ID; RING_HOMOMORPHISM_COMPOSE; POLY_RING_HOMOMORPHISM_I]);;

let ABC_WITT_WAEVAL_WX = prove
 (`!(r:A ring) s (f:(V#num->num)->A).
        f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_waeval (r,poly_ring r (:V#num)) (poly_const r)
                            (abc_witt_wx r s) f = f`,
  REWRITE_TAC[abc_witt_wp; abc_witt_waeval] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:V#num)`;
                 `{v:V#num | SND v < s}`;
                 `poly_const (r:A ring):A->(V#num->num)->A`;
                 `\v:V#num. abc_witt_wx (r:A ring) s (FST v) (SND v)`;
                 `I:((V#num->num)->A)->(V#num->num)->A`;
                 `f:(V#num->num)->A`] POLY_EXTEND_UNIQUE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; I_THM; POLY_RING_HOMOMORPHISM_I;
    SUBSET_UNIV; IN_ELIM_THM; abc_witt_wx]);;
let ABC_WITT_WAEVAL_X = prove
 (`!(r:A ring) (a:B ring) h (x:V->num->B) i j.
        ring_homomorphism(r,a) h /\ x i j IN ring_carrier a
        ==> abc_witt_waeval (r,a) h x (poly_var r (i,j)) = x i j`,
  ASM_SMT_TAC[abc_witt_waeval; POLY_EXTEND_VAR]);;
let ABC_WITT_WAEVAL_C = prove
 (`!(r:A ring) (a:B ring) h (x:V->num->B) c.
        ring_homomorphism(r,a) h /\ c IN ring_carrier r
        ==> abc_witt_waeval (r,a) h x (poly_const r c) = h c`,
  ASM_SMT_TAC[abc_witt_waeval; POLY_EXTEND_CONST]);;
let ABC_WITT_WAEVAL_MONOMIAL = prove
 (`!(r:A ring) (a:B ring) h (x:V->num->B) m c.
        ring_homomorphism(r,a) h /\ c IN ring_carrier r
        ==> abc_witt_waeval (r,a) h x (tr_mv_polynomial_monomial r m c) =
            ring_mul a (h c)
              (ring_product a (monomial_vars m)
                 (\v. ring_pow a (x (FST v) (SND v)) (m v)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_witt_waeval; poly_extend; TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY] THEN
  ASM_CASES_TAC `c = ring_0 (r:A ring)` THENL
   [ASM_REWRITE_TAC[COND_ID; EMPTY_GSPEC; RING_SUM_CLAUSES] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_MUL_LZERO; RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `{m':V#num->num | ~((if m = m' then c else ring_0 r) =
                                   ring_0 (r:A ring))} = {m}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_SING; RING_HOMOMORPHISM_IN_CARRIER; RING_MUL; RING_PRODUCT]);;
let ABC_WITT_WAEVAL_CONGR = prove
 (`!(r:A ring) (a:B ring) h (x:V->num->B) y f.
        (!i. x i = y i)
        ==> abc_witt_waeval (r,a) h x f = abc_witt_waeval (r,a) h y f`,
  ASM_SMT_TAC[FUN_EQ_THM]);;
let ABC_WITT_WAEVAL_IN_CARRIER = prove
 (`!(r:A ring) (a:B ring) h (x:V->num->B) f.
        abc_witt_waeval (r,a) h x f IN ring_carrier a`,
  REWRITE_TAC[abc_witt_waeval; POLY_EXTEND]);;
let ABC_WITT_RING_HOMOMORPHISM_WAEVAL = prove
 (`!(r:A ring) (a:B ring) h (x:V->num->B).
        ring_homomorphism(r,a) h /\ (!i j. x i j IN ring_carrier a)
        ==> ring_homomorphism(poly_ring r (:V#num),a)
                             (abc_witt_waeval (r,a) h x)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[abc_witt_waeval] THEN REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[]);;
let ABC_WITT_WAEVAL_ZERO = prove
 (`!p s (r:A ring) (a:B ring) h f.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) h /\
        ring_polynomial r f
        ==> abc_witt_waeval (r,a) h (\i:V. ring_0(abc_witt_w p s a)) f =
            h (f monomial_1)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[abc_witt_waeval; ABC_WITT_W] THEN
  MATCH_MP_TAC POLY_EXTEND_AT_0 THEN EXISTS_TAC `(:V#num)` THEN
  ASM_REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* Mapping Witt vectors.                                                     *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_W_MAP_TEICH = prove
 (`!(r:A ring) (r':B ring) f s a.
        ring_homomorphism(r,r') f
        ==> f o abc_witt_w_teich r s a = abc_witt_w_teich r' s (f a)`,
  ASM_SMT_TAC[abc_witt_w_teich; FUN_EQ_THM; o_THM; RING_HOMOMORPHISM_0]);;
let ABC_WITT_W_ALG_HOM_MAP_C = prove
 (`!(r:A ring) (a:B ring) h g (x:num->A).
        ring_homomorphism(poly_ring r (:V),a) g /\
        (!c. c IN ring_carrier r ==> g (poly_const r c) = h c) /\
        (!j. x j IN ring_carrier r)
        ==> g o ((poly_const r:A->(V->num)->A) o x) = h o x`,
  SIMP_TAC[FUN_EQ_THM; o_THM]);;
let ABC_WITT_MAP_WAEVAL_WX = prove
 (`!p s (r:A ring) (a:B ring) h (x:V->num->B) i.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) h /\
        x i IN ring_carrier(abc_witt_w p s a)
        ==> abc_witt_waeval (r,a) h x o abc_witt_wx r s i = x i`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `a:B ring`; `(x:V->num->B) i`]
    ABC_WITT_W_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; abc_witt_wx] THEN X_GEN_TAC `j:num` THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC ABC_WITT_WAEVAL_X THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[abc_witt_waeval] THEN ASM_SMT_TAC[POLY_EXTEND_0]]);;
let ABC_WITT_MAP_MAP_WX = prove
 (`!(r:A ring) (a:B ring) g s (i:V).
        ring_homomorphism(r,a) g
        ==> (\f. g o f) o abc_witt_wx r s i = abc_witt_wx a s i`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[o_THM; abc_witt_wx] THEN
  ASM_SMT_TAC[FUN_EQ_THM; o_THM; poly_var; poly_0; poly_const; RING_HOMOMORPHISM_0;
    RING_HOMOMORPHISM_1]);;
let ABC_WITT_MAP_MAP_MAP_C = prove
 (`!(r:A ring) (a:B ring) g (x:num->A).
        ring_homomorphism(r,a) g
        ==> (\f. g o f) o ((poly_const r:A->(V->num)->A) o x) =
            (poly_const a:B->(V->num)->B) o (g o x)`,
  ASM_SMT_TAC[FUN_EQ_THM; o_THM; poly_const; RING_HOMOMORPHISM_0]);;

(* ------------------------------------------------------------------------- *)
(* Composing with evaluation.                                                *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_ALG_HOM_WAEVAL = prove
 (`!(r:A ring) (a:B ring) (b:C ring) h g (x:V->num->B) f.
        ring_homomorphism(r,a) h /\ ring_homomorphism(a,b) g /\
        ring_polynomial r f /\ (!i j. x i j IN ring_carrier a)
        ==> g (abc_witt_waeval (r,a) h x f) =
            abc_witt_waeval (r,b) (g o h) (\i. g o x i) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_waeval] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:B ring`; `b:C ring`; `h:A->B`; `(:V#num)`;
                 `\v:V#num. (x:V->num->B) (FST v) (SND v)`; `g:B->C`;
                 `f:(V#num->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; POLY_RING_CLAUSES;
                  IN_ELIM_THM] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[FUN_EQ_THM; o_THM]);;
let ABC_WITT_RING_HOM_WAEVAL = prove
 (`!(r:A ring) (a:B ring) (r':C ring) (b:D ring) h h' g g0 (x:V->num->B) f.
        ring_homomorphism(r,a) h /\ ring_homomorphism(r',b) h' /\
        ring_homomorphism(a,b) g /\ ring_homomorphism(r,r') g0 /\
        (!c. c IN ring_carrier r ==> g (h c) = h' (g0 c)) /\
        ring_polynomial r f /\ (!i j. x i j IN ring_carrier a)
        ==> g (abc_witt_waeval (r,a) h x f) =
            abc_witt_waeval (r',b) h' (\i. g o x i) (g0 o f)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_WITT_ALG_HOM_WAEVAL; abc_witt_waeval;
    POLY_EXTEND_COMPOSE_COEFFS] THEN
  MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:V#num)` THEN
  ASM_SIMP_TAC[o_THM; IN_UNIV; POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let ABC_WITT_MAP_WAEVAL = prove
 (`!(r:A ring) (a:B ring) g (x:V->num->(W->num)->A) f.
        ring_homomorphism(r,a) g /\ ring_polynomial r f /\
        (!i j. x i j IN ring_carrier(poly_ring r (:W)))
        ==> g o abc_witt_waeval (r,poly_ring r (:W)) (poly_const r) x f =
            abc_witt_waeval (a,poly_ring a (:W)) (poly_const a)
                            (\i. (\q. g o q) o x i) (g o f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:W)`; `a:B ring`;
                 `poly_ring (a:B ring) (:W)`;
                 `poly_const (r:A ring):A->(W->num)->A`;
                 `poly_const (a:B ring):B->(W->num)->B`;
                 `\q:(W->num)->A. (g:A->B) o q`; `g:A->B`;
                 `x:V->num->(W->num)->A`; `f:(V#num->num)->A`]
    ABC_WITT_RING_HOM_WAEVAL) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_POLY_RINGS] THEN
  ASM_SMT_TAC[poly_const; FUN_EQ_THM; o_THM; RING_HOMOMORPHISM_0]);;
let ABC_WITT_ALG_HOM_EQ_WAEVAL = prove
 (`!(r:A ring) (a:B ring) h g s (f:(V#num->num)->A).
        ring_homomorphism(r,a) h /\
        ring_homomorphism(poly_ring r (:V#num),a) g /\
        (!c. c IN ring_carrier r ==> g (poly_const r c) = h c) /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> g f = abc_witt_waeval (r,a) h (\i. g o abc_witt_wx r s i) f`,
  REWRITE_TAC[abc_witt_wp; abc_witt_waeval] THEN REPEAT STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC POLY_EXTEND_UNIQUE THEN
  EXISTS_TAC `{v:V#num | SND v < s}` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_HOM_RESTRICT_POLY];
    SIMP_TAC[IN_ELIM_THM; o_THM; abc_witt_wx]]);;

let ABC_WITT_W_MAP_IN_CARRIER = prove
 (`!p s (r:A ring) (r':B ring) g x.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,r') g /\
        x IN ring_carrier(abc_witt_w p s r)
        ==> g o x IN ring_carrier(abc_witt_w p s r')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`abc_witt_w p s (r:A ring)`; `abc_witt_w p s (r':B ring)`;
                 `\y:num->A. (g:A->B) o y`; `x:num->A`]
    RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_SIMP_TAC[ABC_WITT_W_MAP]);;

let ABC_WITT_W_CONST_IN_CARRIER = prove
 (`!p s (r:A ring) (x:num->A).
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s r)
        ==> ((poly_const r o x):num->(V->num)->A) IN
            ring_carrier(abc_witt_w p s (poly_ring r (:V)))`,
  MESON_TAC[ABC_WITT_W_MAP_IN_CARRIER; RING_HOMOMORPHISM_POLY_CONST]);;

let ABC_WITT_W_ADD_SUBRING = prove
 (`!p s (R:B ring) t x y j.
        prime p /\ ~(p = 2) /\ t subring_of R /\
        x IN ring_carrier(abc_witt_w p s R) /\
        y IN ring_carrier(abc_witt_w p s R) /\
        (!k. x k IN t) /\ (!k. y k IN t)
        ==> ring_add (abc_witt_w p s R) x y j IN t`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_WITT_W] THEN
  ASM_SMT_TAC[IN_SUBRING_0; POLY_EXTEND_IN_SUBRING; IN_SUBRING_INT]);;

let ABC_WITT_SHIFT_VEC = prove
 (`!p s (r:A ring) (z:V->num->A) i.
        prime p /\ ~(p = 2) /\ z i IN ring_carrier(abc_witt_w p s r)
        ==> ring_add (abc_witt_w p s (poly_ring r (:V#num)))
              (poly_const r o z i) (abc_witt_wx r s i) IN
            ring_carrier(abc_witt_w p s (poly_ring r (:V#num))) /\
            (!j. ring_add (abc_witt_w p s (poly_ring r (:V#num)))
                   (poly_const r o z i) (abc_witt_wx r s i) j IN
                 ring_carrier(abc_witt_wp r s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_ADD; ABC_WITT_WX_IN_CARRIER; ABC_WITT_W_CONST_IN_CARRIER] THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[abc_witt_wp] THEN
  MATCH_MP_TAC ABC_WITT_W_ADD_SUBRING THEN
  ASM_SIMP_TAC[ABC_WITT_WX_IN_CARRIER; POLY_RING_SUBRING_OF_POLY_RING; SUBSET_UNIV;
    GSYM abc_witt_wp; ABC_WITT_WX_WP; ABC_WITT_W_CONST_IN_CARRIER] THEN
  ASM_SIMP_TAC[o_THM; abc_witt_wp; POLY_RING_CLAUSES; IN_ELIM_THM;
    RING_POLYNOMIAL_CONST; POLY_VARS_CONST; EMPTY_SUBSET;
    ABC_WITT_W_SLOT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Translations.                                                             *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_SHIFT_C = prove
 (`!p s (r:A ring) (z:V->num->A) c.
        c IN ring_carrier r
        ==> abc_witt_shift p s r z (poly_const r c) = poly_const r c`,
  ASM_SMT_TAC[abc_witt_shift; ABC_WITT_WAEVAL_C; RING_HOMOMORPHISM_POLY_CONST]);;
let ABC_WITT_SHIFT_X = prove
 (`!p s (r:A ring) (z:V->num->A) i j.
        prime p /\ ~(p = 2) /\ z i IN ring_carrier(abc_witt_w p s r)
        ==> abc_witt_shift p s r z (poly_var r (i,j)) =
            ring_add (abc_witt_w p s (poly_ring r (:V#num)))
                     (poly_const r o z i) (abc_witt_wx r s i) j`,
  ASM_SMT_TAC[abc_witt_shift; ABC_WITT_WAEVAL_X; RING_HOMOMORPHISM_POLY_CONST;
    ABC_WITT_SHIFT_VEC; ABC_WITT_W_SLOT_IN_CARRIER]);;
let ABC_WITT_MAP_SHIFT_WX = prove
 (`!p s (r:A ring) (z:V->num->A) i.
        prime p /\ ~(p = 2) /\ z i IN ring_carrier(abc_witt_w p s r)
        ==> abc_witt_shift p s r z o abc_witt_wx r s i =
            ring_add (abc_witt_w p s (poly_ring r (:V#num)))
                     (poly_const r o z i) (abc_witt_wx r s i)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM ETA_AX] THEN
  REWRITE_TAC[abc_witt_shift] THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SMT_TAC[ABC_WITT_MAP_WAEVAL_WX; RING_HOMOMORPHISM_POLY_CONST;
    ABC_WITT_SHIFT_VEC]);;
let ABC_RATIONAL_SPLIT_SHIFT_SUB = prove
 (`!p s (r:A ring) (vs:V->bool) (z:V->num->A) f.
        prime p /\ ~(p = 2) /\ (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(poly_ring r {v:V#num | FST v IN vs /\ SND v < s})
        ==> abc_witt_shift p s r z f IN
            ring_carrier(poly_ring r {v:V#num | FST v IN vs /\ SND v < s})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!v. v IN {v:V#num | FST v IN vs /\ SND v < s}
        ==> ring_add (abc_witt_w p s (poly_ring r (:V#num)))
              ((poly_const r:A->(V#num->num)->A) o (z:V->num->A) (FST v))
              (abc_witt_wx r s (FST v)) (SND v) IN
            ring_carrier(poly_ring r {v:V#num | FST v IN vs /\ SND v < s})`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ABC_WITT_W_ADD_SUBRING THEN
    ASM_SIMP_TAC[ABC_WITT_WX_IN_CARRIER; POLY_RING_SUBRING_OF_POLY_RING; SUBSET_UNIV;
      o_THM; POLY_CONST] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ABC_WITT_W_MAP_IN_CARRIER; RING_HOMOMORPHISM_POLY_CONST];
      CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
      ASM_SIMP_TAC[ABC_RATIONAL_SPLIT_WX_SUB]];
    ALL_TAC] THEN
  REWRITE_TAC[abc_witt_shift; abc_witt_waeval] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `poly_ring (r:A ring) {v:V#num | FST v IN vs /\ SND v < s}`;
    `poly_ring (r:A ring) (:V#num)`; `poly_const (r:A ring):A->(V#num->num)->A`;
    `{v:V#num | FST v IN vs /\ SND v < s}`;
    `\v:V#num. ring_add (abc_witt_w p s (poly_ring r (:V#num)))
                 ((poly_const r:A->(V#num->num)->A) o (z:V->num->A) (FST v))
                 (abc_witt_wx r s (FST v)) (SND v)`;
    `I:((V#num->num)->A)->((V#num->num)->A)`; `f:(V#num->num)->A`]
   POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; POLY_RING_HOMOMORPHISM_I; SUBSET_UNIV;
    SUBSET; FORALL_IN_IMAGE; I_THM; I_O_ID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[POLY_EXTEND]);;
let ABC_WITT_SHIFT_WP = prove
 (`!p s (r:A ring) (z:V->num->A) f.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_shift p s r z f IN ring_carrier(abc_witt_wp r s)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `(:V)`; `z:V->num->A`;
                 `f:(V#num->num)->A`] ABC_RATIONAL_SPLIT_SHIFT_SUB) THEN
  REWRITE_TAC[IN_UNIV; abc_witt_wp]);;
let ABC_WITT_SHIFT_HOM_FULL = prove
 (`!p s (r:A ring) (z:V->num->A).
        prime p /\ ~(p = 2) /\ (!i. z i IN ring_carrier(abc_witt_w p s r))
        ==> ring_homomorphism(poly_ring r (:V#num),poly_ring r (:V#num))
                             (abc_witt_shift p s r z)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[abc_witt_shift] THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SMT_TAC[ABC_WITT_RING_HOMOMORPHISM_WAEVAL; RING_HOMOMORPHISM_POLY_CONST;
    ABC_WITT_W_SLOT_IN_CARRIER; ABC_WITT_SHIFT_VEC]);;

let ABC_WITT_RING_HOMOMORPHISM_SHIFT = prove
 (`!p s (r:A ring) (z:V->num->A).
        prime p /\ ~(p = 2) /\ (!i. z i IN ring_carrier(abc_witt_w p s r))
        ==> ring_homomorphism(abc_witt_wp r s,abc_witt_wp r s)
                             (abc_witt_shift p s r z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_WITT_SHIFT_HOM_FULL) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; ABC_WITT_SHIFT_WP;
    abc_witt_wp; POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]);;
let ABC_WITT_WP_RING_POLYNOMIAL = prove
 (`!(r:A ring) s (f:(V#num->num)->A).
        f IN ring_carrier(abc_witt_wp r s) ==> ring_polynomial r f`,
  SIMP_TAC[abc_witt_wp; POLY_RING_CLAUSES; IN_ELIM_THM]);;

let ABC_WITT_SHIFT_ZERO = prove
 (`!p s (r:A ring) (f:(V#num->num)->A).
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_shift p s r (\i:V. ring_0(abc_witt_w p s r)) f = f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_shift] THEN
  SUBGOAL_THEN
   `!i:V. ring_add (abc_witt_w p s (poly_ring r (:V#num)))
            (poly_const r o ring_0(abc_witt_w p s (r:A ring)))
            (abc_witt_wx r s i) = abc_witt_wx r s i`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`abc_witt_w p s (r:A ring)`;
                   `abc_witt_w p s (poly_ring (r:A ring) (:V#num))`;
                   `\y:num->A. (poly_const (r:A ring):A->(V#num->num)->A) o y`]
      RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[ABC_WITT_W_MAP; RING_HOMOMORPHISM_POLY_CONST; RING_ADD_LZERO;
      ABC_WITT_WX_IN_CARRIER];
    ASM_SIMP_TAC[ETA_AX; ABC_WITT_WAEVAL_WX]]);;
let ABC_WITT_WAEVAL_SHIFT_VEC = prove
 (`!p s (r:A ring) (a:B ring) h (x:V->num->B) z i.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) h /\
        (!i j. x i j IN ring_carrier a) /\
        x i IN ring_carrier(abc_witt_w p s a) /\
        z i IN ring_carrier(abc_witt_w p s r)
        ==> abc_witt_waeval (r,a) h x o
            ring_add (abc_witt_w p s (poly_ring r (:V#num)))
                     (poly_const r o z i) (abc_witt_wx r s i) =
            ring_add (abc_witt_w p s a) (h o z i) (x i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:V#num)`;
                 `a:B ring`;
                 `abc_witt_waeval (r:A ring,a:B ring) h (x:V->num->B)`]
    ABC_WITT_W_MAP) THEN
  ASM_SMT_TAC[ABC_WITT_RING_HOMOMORPHISM_WAEVAL; RING_HOMOMORPHISM_ADD;
    ABC_WITT_W_CONST_IN_CARRIER; ABC_WITT_WX_IN_CARRIER; ABC_WITT_W_ALG_HOM_MAP_C;
    ABC_WITT_WAEVAL_C; ABC_WITT_W_SLOT_IN_CARRIER; ABC_WITT_MAP_WAEVAL_WX]);;

let ABC_WITT_WAEVAL_SHIFT = prove
 (`!p s (r:A ring) (a:B ring) h (x:V->num->B) z f.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) h /\
        (!i. x i IN ring_carrier(abc_witt_w p s a)) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_waeval (r,a) h x (abc_witt_shift p s r z f) =
            abc_witt_waeval (r,a) h
              (\i. ring_add (abc_witt_w p s a) (h o z i) (x i)) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:V#num)`; `a:B ring`;
                 `poly_const (r:A ring):A->(V#num->num)->A`;
                 `abc_witt_waeval (r:A ring,a:B ring) h (x:V->num->B)`;
                 `\i:V. ring_add (abc_witt_w p s (poly_ring (r:A ring) (:V#num)))
                          (poly_const r o (z:V->num->A) i) (abc_witt_wx r s i)`;
                 `f:(V#num->num)->A`] ABC_WITT_ALG_HOM_WAEVAL) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; ABC_WITT_RING_HOMOMORPHISM_WAEVAL;
    ABC_WITT_WAEVAL_SHIFT_VEC; ABC_WITT_W_SLOT_IN_CARRIER;
      ABC_WITT_WP_RING_POLYNOMIAL] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_W_SLOT_IN_CARRIER; ABC_WITT_SHIFT_VEC];
    ALL_TAC] THEN
  REWRITE_TAC[abc_witt_shift] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[abc_witt_waeval] THEN MATCH_MP_TAC POLY_EXTEND_EQ THEN
  EXISTS_TAC `(:V#num)` THEN
  ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV; IN_UNIV; o_THM;
    ABC_WITT_WAEVAL_C; ABC_WITT_WP_RING_POLYNOMIAL] THEN
  X_GEN_TAC `v:V#num` THEN MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
  ASM_SMT_TAC[RING_ADD; ABC_WITT_W_MAP_IN_CARRIER]);;

let ABC_WITT_SHIFT_SHIFT = prove
 (`!p s (r:A ring) (y:V->num->A) z f.
        prime p /\ ~(p = 2) /\
        (!i. y i IN ring_carrier(abc_witt_w p s r)) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_shift p s r y (abc_witt_shift p s r z f) =
            abc_witt_shift p s r
              (\i. ring_add (abc_witt_w p s r) (z i) (y i)) f`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [abc_witt_shift] THEN
  ASM_SIMP_TAC[ABC_WITT_WAEVAL_SHIFT; RING_HOMOMORPHISM_POLY_CONST; ABC_WITT_SHIFT_VEC;
    abc_witt_shift] THEN
  MATCH_MP_TAC ABC_WITT_WAEVAL_CONGR THEN X_GEN_TAC `i:V` THEN BETA_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `poly_ring (r:A ring) (:V#num)`;
                 `poly_const (r:A ring):A->(V#num->num)->A`] ABC_WITT_W_MAP) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_ADD; RING_ADD_ASSOC;
    ABC_WITT_W_CONST_IN_CARRIER; ABC_WITT_WX_IN_CARRIER]);;

let ABC_WITT_SHIFT_SHIFT_NEG = prove
 (`!p s (r:A ring) (z:V->num->A) f.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_shift p s r z
              (abc_witt_shift p s r (\i. ring_neg (abc_witt_w p s r) (z i)) f) =
            f`,
  ASM_SIMP_TAC[ABC_WITT_SHIFT_SHIFT; RING_NEG; RING_ADD_LNEG; ABC_WITT_SHIFT_ZERO]);;

let ABC_WITT_CONSTANT_COEFF_SHIFT = prove
 (`!p s (r:A ring) (z:V->num->A) f.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_shift p s r z f monomial_1 =
            abc_witt_waeval (r,r) I z f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `r:A ring`; `I:A->A`;
                 `abc_witt_shift p s r (z:V->num->A) f`] ABC_WITT_WAEVAL_ZERO) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_I; I_THM; ABC_WITT_WAEVAL_SHIFT; I_O_ID; RING_0;
    ABC_WITT_WAEVAL_CONGR; RING_ADD_RZERO; ABC_WITT_WP_RING_POLYNOMIAL;
      ABC_WITT_SHIFT_WP]);;
let ABC_WITT_MAP_SHIFT = prove
 (`!p s (r:A ring) (a:B ring) g (z:V->num->A) f.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) g /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> g o abc_witt_shift p s r z f =
            abc_witt_shift p s a (\i. g o z i) (g o f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_shift] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:B ring`; `g:A->B`;
                 `\i:V. ring_add (abc_witt_w p s (poly_ring (r:A ring) (:V#num)))
                          (poly_const r o (z:V->num->A) i) (abc_witt_wx r s i)`;
                 `f:(V#num->num)->A`] ABC_WITT_MAP_WAEVAL) THEN
  ASM_SIMP_TAC[ABC_WITT_WP_RING_POLYNOMIAL] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_W_SLOT_IN_CARRIER; ABC_WITT_SHIFT_VEC];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ABC_WITT_WAEVAL_CONGR THEN X_GEN_TAC `i:V` THEN BETA_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:V#num)`;
                 `poly_ring (a:B ring) (:V#num)`;
                 `\q:(V#num->num)->A. (g:A->B) o q`] ABC_WITT_W_MAP) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_RINGS] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD th);
    ABC_WITT_W_CONST_IN_CARRIER; ABC_WITT_WX_IN_CARRIER;
    ISPECL [`r:A ring`; `a:B ring`; `g:A->B`] ABC_WITT_MAP_MAP_MAP_C;
    ISPECL [`r:A ring`; `a:B ring`; `g:A->B`] ABC_WITT_MAP_MAP_WX]));;

(* ------------------------------------------------------------------------- *)
(* Evaluating a Witt ring polynomial.                                        *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_EXPAND_W_IN_CARRIER = prove
 (`!p s (r:A ring) (f:(V->num)->num->A).
        prime p /\ ~(p = 2)
        ==> abc_witt_expand_w p s r f IN
            ring_carrier(abc_witt_w p s (poly_ring r (:V#num)))`,
  REWRITE_TAC[abc_witt_expand_w; POLY_EXTEND]);;
let ABC_WITT_RING_HOMOMORPHISM_EXPAND_W = prove
 (`!p s (r:A ring).
        prime p /\ ~(p = 2)
        ==> ring_homomorphism(poly_ring (abc_witt_w p s r) (:V),
                              abc_witt_w p s (poly_ring r (:V#num)))
                             (abc_witt_expand_w p s r)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[abc_witt_expand_w] THEN CONV_TAC(RAND_CONV ETA_CONV) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; ABC_WITT_WX_IN_CARRIER; ABC_WITT_W_MAP;
    RING_HOMOMORPHISM_POLY_CONST]);;
let ABC_WITT_EXPAND_W_C = prove
 (`!p s (r:A ring) a.
        prime p /\ ~(p = 2) /\ a IN ring_carrier(abc_witt_w p s r)
        ==> abc_witt_expand_w p s r
              (poly_const (abc_witt_w p s r) a:(V->num)->num->A) =
            poly_const r o a`,
  ASM_SMT_TAC[abc_witt_expand_w; POLY_EXTEND_CONST; ABC_WITT_W_MAP;
    RING_HOMOMORPHISM_POLY_CONST]);;
let ABC_WITT_EXPAND_W_X = prove
 (`!p s (r:A ring) (i:V).
        prime p /\ ~(p = 2)
        ==> abc_witt_expand_w p s r (poly_var (abc_witt_w p s r) i) =
            abc_witt_wx r s i`,
  ASM_SMT_TAC[abc_witt_expand_w; POLY_EXTEND_VAR; ABC_WITT_W_MAP;
    RING_HOMOMORPHISM_POLY_CONST; ABC_WITT_WX_IN_CARRIER]);;
let ABC_WITT_MAP_WAEVAL_EXPAND_W = prove
 (`!p s (r:A ring) (a:B ring) h (x:V->num->B) f.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) h /\
        (!i. x i IN ring_carrier(abc_witt_w p s a)) /\
        f IN ring_carrier(poly_ring (abc_witt_w p s r) (:V))
        ==> abc_witt_waeval (r,a) h x o abc_witt_expand_w p s r f =
            poly_extend (abc_witt_w p s r,abc_witt_w p s a) (\b. h o b) x f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`abc_witt_w p s (r:A ring)`; `abc_witt_w p s (a:B ring)`;
                 `(:V)`; `\b:num->A. (h:A->B) o b`; `x:V->num->B`;
                 `\q. abc_witt_waeval (r:A ring,a:B ring) h (x:V->num->B) o
                      abc_witt_expand_w p s r q`;
                 `f:(V->num)->num->A`] POLY_EXTEND_UNIQUE) THEN
  ASM_SIMP_TAC[IN_UNIV] THEN ANTS_TAC THENL [ALL_TAC;
    SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_WITT_W_MAP];
    SUBGOAL_THEN
     `(\q. abc_witt_waeval (r:A ring,a:B ring) h (x:V->num->B) o
           abc_witt_expand_w p s r q) =
      (\y. abc_witt_waeval (r,a) h x o y) o abc_witt_expand_w p s r`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `abc_witt_w p s (poly_ring (r:A ring) (:V#num))` THEN
    ASM_SIMP_TAC[ABC_WITT_RING_HOMOMORPHISM_EXPAND_W; ABC_WITT_W_MAP;
                 ABC_WITT_RING_HOMOMORPHISM_WAEVAL; ABC_WITT_W_SLOT_IN_CARRIER];
    ASM_SMT_TAC[ABC_WITT_EXPAND_W_C; ABC_WITT_W_ALG_HOM_MAP_C;
      ABC_WITT_RING_HOMOMORPHISM_WAEVAL; ABC_WITT_WAEVAL_C;
      ABC_WITT_W_SLOT_IN_CARRIER];
    ASM_SMT_TAC[ABC_WITT_EXPAND_W_X; ABC_WITT_MAP_WAEVAL_WX]]);;
let ABC_WITT_MAP_WAEVAL_EXPAND_W_SELF = prove
 (`!p s (r:A ring) (x:V->num->A) f.
        prime p /\ ~(p = 2) /\
        (!i. x i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(poly_ring (abc_witt_w p s r) (:V))
        ==> abc_witt_waeval (r,r) I x o abc_witt_expand_w p s r f =
            poly_extend (abc_witt_w p s r,abc_witt_w p s r) I x f`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_WITT_MAP_WAEVAL_EXPAND_W; RING_HOMOMORPHISM_I] THEN
  ASM_SMT_TAC[FUN_EQ_THM; I_O_ID; I_THM]);;

let ABC_WITT_BASE_WX = prove
 (`!(r:A ring) s (i:V). ~(s = 0) ==> abc_witt_wx r s i 0 = poly_var r (i,0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_SLOT_WX THEN ASM_ARITH_TAC);;
let ABC_WITT_BASE_EXPAND_W = prove
 (`!p s (r:A ring) (f:(V->num)->num->A).
        prime p /\ ~(p = 2) /\ ~(s = 0) /\
        f IN ring_carrier(poly_ring (abc_witt_w p s r) (:V))
        ==> abc_witt_expand_w p s r f 0 =
            tr_mv_polynomial_rename r (\i:V. (i,0)) ((\a:num->A. a 0) o f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_witt_expand_w; tr_mv_polynomial_rename] THEN
  MP_TAC(ISPECL [`abc_witt_w p s (r:A ring)`;
                 `abc_witt_w p s (poly_ring (r:A ring) (:V#num))`;
                 `poly_ring (r:A ring) (:V#num)`;
                 `\c:num->A. (poly_const (r:A ring):A->(V#num->num)->A) o c`;
                 `(:V)`; `abc_witt_wx (r:A ring) s:V->num->(V#num->num)->A`;
                 `\y:num->(V#num->num)->A. y 0`;
                 `f:(V->num)->num->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_WITT_W_MAP; RING_HOMOMORPHISM_POLY_CONST; ABC_WITT_W_BASE;
                 SUBSET; FORALL_IN_IMAGE; ABC_WITT_WX_IN_CARRIER];
    DISCH_THEN(fun th -> REWRITE_TAC[BETA_RULE th])] THEN
  MP_TAC(ISPECL [`abc_witt_w p s (r:A ring)`; `r:A ring`;
                 `poly_ring (r:A ring) (:V#num)`; `\a:num->A. a 0`;
                 `poly_const (r:A ring):A->(V#num->num)->A`;
                 `\i:V. poly_var (r:A ring) (i,0)`;
                 `f:(V->num)->num->A`] POLY_EXTEND_COMPOSE_COEFFS) THEN
  ASM_SIMP_TAC[ABC_WITT_W_BASE; RING_HOMOMORPHISM_POLY_CONST] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SMT_TAC[POLY_EXTEND_EQ; o_THM; ABC_WITT_BASE_WX; POLY_VAR_UNIV]);;
