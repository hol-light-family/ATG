(* ========================================================================= *)
(* Real-weighted bounds under substitution: if each variable of weight w i   *)
(* is sent to a polynomial of weighted degree at most w i (and the           *)
(* coefficients to polynomials of degree at most 0), substitution preserves  *)
(* degree bounds (abc_witt_deg); likewise for homogeneity (abc_witt_homog)   *)
(* and for lower bounds (abc_witt_low; abc_witt_high uses lower bounds on    *)
(* the images). Special cases (ABC_WITT_DEG_EVAL2_HOM, ABC_WITT_DEG_AEVAL,   *)
(* ABC_WITT_DEG_RENAME, and the same for the three other predicates, the     *)
(* renaming for abc_witt_low only): the substitutions poly_extend and the    *)
(* renaming of the variables.                                                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_weights_basic.ml. A substitution is a ring    *)
(*   homomorphism g from poly_ring r (:V) to poly_ring k (:W); the           *)
(*   conditions on the support of f are conditions on the m with f m         *)
(*   nonzero.                                                                *)
(* - The special cases are poly_extend (r,poly_ring k (:W)) c x for a ring   *)
(*   homomorphism c from r to poly_ring k (:W) (_EVAL2_HOM),                 *)
(*   poly_extend (r,poly_ring k (:W)) (poly_const k o h) x for a ring        *)
(*   homomorphism h from r to k (_AEVAL), and tr_mv_polynomial_rename r j    *)
(*   (Tensor/tr_shared_mv_polynomial_sum.ml; _RENAME). The polynomial f and  *)
(*   the images of the variables are assumed to be polynomials               *)
(*   (ring_polynomial, carrier membership).                                  *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 23 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_witt_weights_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_WITT_HOM_POLY_EXPAND = prove
 (`!(r:A ring) (k:B ring) g (f:(V->num)->A).
        ring_homomorphism(poly_ring r (:V),poly_ring k (:W)) g /\
        ring_polynomial r f
        ==> g f =
            ring_sum (poly_ring k (:W)) {m | ~(f m = ring_0 r)}
              (\m. poly_mul k (g (poly_const r (f m)))
                     (ring_product (poly_ring k (:W)) (monomial_vars m)
                        (\i. poly_pow k (g (poly_var r i)) (m i))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (k:B ring) (:W)`; `(:V)`;
                 `(g:((V->num)->A)->(W->num)->B) o poly_const r`;
                 `(g:((V->num)->A)->(W->num)->B) o poly_var r`;
                 `g:((V->num)->A)->(W->num)->B`; `f:(V->num)->A`]
    POLY_EXTEND_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM; POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_POLY_CONST];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[poly_extend; o_THM; POLY_RING_CLAUSES]);;

let ABC_WITT_HOM_POLYNOMIAL = prove
 (`!(r:A ring) (k:B ring) g (p:(V->num)->A).
        ring_homomorphism(poly_ring r (:V),poly_ring k (:W)) g /\
        ring_polynomial r p
        ==> ring_polynomial k (g p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (:V)`; `poly_ring (k:B ring) (:W)`;
                 `g:((V->num)->A)->(W->num)->B`; `p:(V->num)->A`]
    RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* General substitutions.                                                    *)
(* ------------------------------------------------------------------------- *)
(* One lemma for the four predicates: D bounds the result and the images of  *)
(* the coefficients, E the images of the variables; both are closed under    *)
(* the operations named in the first four hypotheses.                        *)
let ABC_WITT_SUBST_OF_COEFF_GEN = prove
 (`!(r:A ring) (k:B ring) g (w:V->real) D E d f.
        (!e (t:(V->num)->bool) h.
             FINITE t /\
             (!m. m IN t ==> h m IN ring_carrier(poly_ring k (:W)) /\ D e (h m))
             ==> D e (ring_sum (poly_ring k (:W)) t h)) /\
        (!e e' p q. ring_polynomial k p /\ ring_polynomial k q /\ D e p /\ E e' q
                    ==> D (e + e') (poly_mul k p q)) /\
        (!(t:V->bool) h c.
             FINITE t /\
             (!i. i IN t ==> h i IN ring_carrier(poly_ring k (:W)) /\ E (c i) (h i))
             ==> E (sum t c) (ring_product (poly_ring k (:W)) t h)) /\
        (!e p n. ring_polynomial k p /\ E e p ==> E (&n * e) (poly_pow k p n)) /\
        ring_homomorphism(poly_ring r (:V),poly_ring k (:W)) g /\
        ring_polynomial r f /\
        (!m. ~(f m = ring_0 r)
             ==> D (d - abc_witt_weight w m) (g (poly_const r (f m)))) /\
        (!i. E (w i) (g (poly_var r i)))
        ==> D d (g f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sum") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "prod") (CONJUNCTS_THEN2 (LABEL_TAC "pow")
     STRIP_ASSUME_TAC)))) THEN
  ASM_SIMP_TAC[ABC_WITT_HOM_POLY_EXPAND] THEN USE_THEN "sum" MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[ring_polynomial]; ALL_TAC] THEN
  X_GEN_TAC `m:V->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(monomial_vars(m:V->num))` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries; INFINITE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_polynomial (k:B ring)
      ((g:((V->num)->A)->(W->num)->B) (poly_const r ((f:(V->num)->A) m))) /\
    (!i. ring_polynomial k (g (poly_var r i:(V->num)->A)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_HOM_POLYNOMIAL; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
      ring_polynomial; ring_powerseries];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_polynomial (k:B ring)
     (ring_product (poly_ring k (:W)) (monomial_vars(m:V->num))
       (\i. poly_pow k ((g:((V->num)->A)->(W->num)->B) (poly_var r i)) (m i)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (k:B ring) (:W)`; `monomial_vars(m:V->num)`;
       `\i. poly_pow k ((g:((V->num)->A)->(W->num)->B) (poly_var r i))
                     ((m:V->num) i)`] RING_PRODUCT) THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV; RING_POLYNOMIAL_MUL];
    ALL_TAC] THEN
  SUBST1_TAC(REAL_ARITH
   `d = (d - abc_witt_weight (w:V->real) m) + abc_witt_weight w m`) THEN
  ASM_SIMP_TAC[abc_witt_weight; POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
    RING_POLYNOMIAL_POW]);;
let ABC_WITT_DEG_SUBST_OF_COEFF = prove
 (`!(r:A ring) (k:B ring) g (w:V->real) (v:W->real) d f.
        ring_homomorphism(poly_ring r (:V),poly_ring k (:W)) g /\
        ring_polynomial r f /\
        (!m. ~(f m = ring_0 r)
             ==> abc_witt_deg k v (d - abc_witt_weight w m)
                              (g (poly_const r (f m)))) /\
        (!i. abc_witt_deg k v (w i) (g (poly_var r i)))
        ==> abc_witt_deg k v d (g f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_SUBST_OF_COEFF_GEN THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `k:B ring`; `w:V->real`; `abc_witt_deg (k:B ring) (v:W->real)`] THEN
  ASM_REWRITE_TAC[ABC_WITT_DEG_SUM; ABC_WITT_DEG_MUL; ABC_WITT_DEG_PROD; ABC_WITT_DEG_POW]);;
let ABC_WITT_DEG_SUBST = prove
 (`!(r:A ring) (k:B ring) g (w:V->real) (v:W->real) d f.
        ring_homomorphism(poly_ring r (:V),poly_ring k (:W)) g /\
        ring_polynomial r f /\ abc_witt_deg r w d f /\
        (!c. c IN ring_carrier r
             ==> abc_witt_deg k v (&0) (g (poly_const r c))) /\
        (!i. abc_witt_deg k v (w i) (g (poly_var r i)))
        ==> abc_witt_deg k v d (g f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_DEG_SUBST_OF_COEFF THEN
  ASM_SMT_TAC[ring_polynomial; ring_powerseries; abc_witt_deg;
    abc_witt_on_supp]);;

let ABC_WITT_LOW_SUBST = prove
 (`!(r:A ring) (k:B ring) g (w:V->real) (v:W->real) d f.
        ring_homomorphism(poly_ring r (:V),poly_ring k (:W)) g /\
        ring_polynomial r f /\ abc_witt_low r w d f /\
        (!c. c IN ring_carrier r
             ==> abc_witt_low k v (&0) (g (poly_const r c))) /\
        (!i. abc_witt_low k v (w i) (g (poly_var r i)))
        ==> abc_witt_low k v d (g f)`,
  REWRITE_TAC[ABC_WITT_LOW_IFF_DEG_NEG; REAL_NEG_0; ABC_WITT_DEG_SUBST]);;
let ABC_WITT_HIGH_SUBST_OF_COEFF = prove
 (`!(r:A ring) (k:B ring) g (w:V->real) (v:W->real) d f.
        ring_homomorphism(poly_ring r (:V),poly_ring k (:W)) g /\
        ring_polynomial r f /\
        (!m. ~(f m = ring_0 r)
             ==> abc_witt_high k v (d - abc_witt_weight w m)
                              (g (poly_const r (f m)))) /\
        (!i. abc_witt_low k v (w i) (g (poly_var r i)))
        ==> abc_witt_high k v d (g f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_SUBST_OF_COEFF_GEN THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `k:B ring`; `w:V->real`; `abc_witt_low (k:B ring) (v:W->real)`] THEN
  ASM_REWRITE_TAC[ABC_WITT_HIGH_SUM; ABC_WITT_HIGH_MUL_LOW; ABC_WITT_LOW_PROD;
                  ABC_WITT_LOW_POW]);;
let ABC_WITT_HIGH_SUBST = prove
 (`!(r:A ring) (k:B ring) g (w:V->real) (v:W->real) d f.
        ring_homomorphism(poly_ring r (:V),poly_ring k (:W)) g /\
        ring_polynomial r f /\ abc_witt_high r w d f /\
        (!c. c IN ring_carrier r
             ==> abc_witt_low k v (&0) (g (poly_const r c))) /\
        (!i. abc_witt_low k v (w i) (g (poly_var r i)))
        ==> abc_witt_high k v d (g f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_HIGH_SUBST_OF_COEFF THEN
  ASM_SMT_TAC[ABC_WITT_LOW_HIGH; ring_polynomial; ring_powerseries; abc_witt_high;
    abc_witt_on_supp]);;
let ABC_WITT_HOMOG_SUBST_OF_COEFF = prove
 (`!(r:A ring) (k:B ring) g (w:V->real) (v:W->real) d f.
        ring_homomorphism(poly_ring r (:V),poly_ring k (:W)) g /\
        ring_polynomial r f /\
        (!m. ~(f m = ring_0 r)
             ==> abc_witt_homog k v (d - abc_witt_weight w m)
                              (g (poly_const r (f m)))) /\
        (!i. abc_witt_homog k v (w i) (g (poly_var r i)))
        ==> abc_witt_homog k v d (g f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_SUBST_OF_COEFF_GEN THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `k:B ring`; `w:V->real`; `abc_witt_homog (k:B ring) (v:W->real)`] THEN
  ASM_REWRITE_TAC[ABC_WITT_HOMOG_SUM; ABC_WITT_HOMOG_MUL; ABC_WITT_HOMOG_PROD;
                  ABC_WITT_HOMOG_POW]);;
let ABC_WITT_HOMOG_SUBST = prove
 (`!(r:A ring) (k:B ring) g (w:V->real) (v:W->real) d f.
        ring_homomorphism(poly_ring r (:V),poly_ring k (:W)) g /\
        ring_polynomial r f /\ abc_witt_homog r w d f /\
        (!c. c IN ring_carrier r
             ==> abc_witt_homog k v (&0) (g (poly_const r c))) /\
        (!i. abc_witt_homog k v (w i) (g (poly_var r i)))
        ==> abc_witt_homog k v d (g f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_HOMOG_SUBST_OF_COEFF THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `w:V->real`] THEN ASM_SMT_TAC[abc_witt_homog;
    abc_witt_on_supp; ring_polynomial; ring_powerseries]);;

(* ------------------------------------------------------------------------- *)
(* Convenient forms: poly_extend and the renaming of the variables.          *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_DEG_EVAL2_HOM = prove
 (`!(r:A ring) (k:B ring) c (x:V->(W->num)->B) (w:V->real) (v:W->real) d f.
        ring_homomorphism(r,poly_ring k (:W)) c /\
        (!i. x i IN ring_carrier(poly_ring k (:W))) /\
        ring_polynomial r f /\ abc_witt_deg r w d f /\
        (!a. a IN ring_carrier r ==> abc_witt_deg k v (&0) (c a)) /\
        (!i. abc_witt_deg k v (w i) (x i))
        ==> abc_witt_deg k v d (poly_extend (r,poly_ring k (:W)) c x f)`,
  ASM_SMT_TAC[ABC_WITT_DEG_SUBST; RING_HOMOMORPHISM_POLY_EXTEND; POLY_EXTEND_CONST;
    POLY_EXTEND_VAR]);;
let ABC_WITT_DEG_AEVAL = prove
 (`!(r:A ring) (k:B ring) h (x:V->(W->num)->B) (w:V->real) (v:W->real) d f.
        ring_homomorphism(r,k) h /\
        (!i. x i IN ring_carrier(poly_ring k (:W))) /\
        ring_polynomial r f /\ abc_witt_deg r w d f /\
        (!i. abc_witt_deg k v (w i) (x i))
        ==> abc_witt_deg k v d
              (poly_extend (r,poly_ring k (:W)) (poly_const k o h) x f)`,
  ASM_SMT_TAC[ABC_WITT_DEG_EVAL2_HOM; o_THM; ABC_WITT_DEG_C; RING_HOMOMORPHISM_COMPOSE;
    RING_HOMOMORPHISM_POLY_CONST]);;
let ABC_WITT_DEG_RENAME = prove
 (`!(r:A ring) (j:V->W) (w:V->real) (v:W->real) d f.
        ring_polynomial r f /\ abc_witt_deg r w d f /\ (!i. v (j i) <= w i)
        ==> abc_witt_deg r v d (tr_mv_polynomial_rename r j f)`,
  ASM_SMT_TAC[tr_mv_polynomial_rename; ABC_WITT_DEG_EVAL2_HOM; RING_HOMOMORPHISM_POLY_CONST;
    ABC_WITT_DEG_C; ABC_WITT_DEG_X; POLY_VAR_UNIV]);;
let ABC_WITT_LOW_EVAL2_HOM = prove
 (`!(r:A ring) (k:B ring) c (x:V->(W->num)->B) (w:V->real) (v:W->real) d f.
        ring_homomorphism(r,poly_ring k (:W)) c /\
        (!i. x i IN ring_carrier(poly_ring k (:W))) /\
        ring_polynomial r f /\ abc_witt_low r w d f /\
        (!a. a IN ring_carrier r ==> abc_witt_low k v (&0) (c a)) /\
        (!i. abc_witt_low k v (w i) (x i))
        ==> abc_witt_low k v d (poly_extend (r,poly_ring k (:W)) c x f)`,
  REWRITE_TAC[ABC_WITT_LOW_IFF_DEG_NEG; REAL_NEG_0; ABC_WITT_DEG_EVAL2_HOM]);;

let ABC_WITT_LOW_RENAME = prove
 (`!(r:A ring) (j:V->W) (w:V->real) (v:W->real) d f.
        ring_polynomial r f /\ abc_witt_low r w d f /\ (!i. w i <= v (j i))
        ==> abc_witt_low r v d (tr_mv_polynomial_rename r j f)`,
  ASM_SMT_TAC[ABC_WITT_LOW_IFF_DEG_NEG; ABC_WITT_DEG_RENAME]);;
let ABC_WITT_HIGH_EVAL2_HOM = prove
 (`!(r:A ring) (k:B ring) c (x:V->(W->num)->B) (w:V->real) (v:W->real) d f.
        ring_homomorphism(r,poly_ring k (:W)) c /\
        (!i. x i IN ring_carrier(poly_ring k (:W))) /\
        ring_polynomial r f /\ abc_witt_high r w d f /\
        (!a. a IN ring_carrier r ==> abc_witt_low k v (&0) (c a)) /\
        (!i. abc_witt_low k v (w i) (x i))
        ==> abc_witt_high k v d (poly_extend (r,poly_ring k (:W)) c x f)`,
  ASM_SMT_TAC[ABC_WITT_HIGH_SUBST; RING_HOMOMORPHISM_POLY_EXTEND; POLY_EXTEND_CONST;
    POLY_EXTEND_VAR]);;
let ABC_WITT_HIGH_AEVAL = prove
 (`!(r:A ring) (k:B ring) h (x:V->(W->num)->B) (w:V->real) (v:W->real) d f.
        ring_homomorphism(r,k) h /\
        (!i. x i IN ring_carrier(poly_ring k (:W))) /\
        ring_polynomial r f /\ abc_witt_high r w d f /\
        (!i. abc_witt_low k v (w i) (x i))
        ==> abc_witt_high k v d
              (poly_extend (r,poly_ring k (:W)) (poly_const k o h) x f)`,
  ASM_SMT_TAC[ABC_WITT_HIGH_EVAL2_HOM; o_THM; ABC_WITT_LOW_C; RING_HOMOMORPHISM_COMPOSE;
    RING_HOMOMORPHISM_POLY_CONST]);;

let ABC_WITT_HOMOG_EVAL2_HOM = prove
 (`!(r:A ring) (k:B ring) c (x:V->(W->num)->B) (w:V->real) (v:W->real) d f.
        ring_homomorphism(r,poly_ring k (:W)) c /\
        (!i. x i IN ring_carrier(poly_ring k (:W))) /\
        ring_polynomial r f /\ abc_witt_homog r w d f /\
        (!a. a IN ring_carrier r ==> abc_witt_homog k v (&0) (c a)) /\
        (!i. abc_witt_homog k v (w i) (x i))
        ==> abc_witt_homog k v d (poly_extend (r,poly_ring k (:W)) c x f)`,
  ASM_SMT_TAC[ABC_WITT_HOMOG_SUBST; RING_HOMOMORPHISM_POLY_EXTEND; POLY_EXTEND_CONST;
    POLY_EXTEND_VAR]);;
let ABC_WITT_HOMOG_AEVAL = prove
 (`!(r:A ring) (k:B ring) h (x:V->(W->num)->B) (w:V->real) (v:W->real) d f.
        ring_homomorphism(r,k) h /\
        (!i. x i IN ring_carrier(poly_ring k (:W))) /\
        ring_polynomial r f /\ abc_witt_homog r w d f /\
        (!i. abc_witt_homog k v (w i) (x i))
        ==> abc_witt_homog k v d
              (poly_extend (r,poly_ring k (:W)) (poly_const k o h) x f)`,
  ASM_SMT_TAC[ABC_WITT_HOMOG_EVAL2_HOM; o_THM; ABC_WITT_HOMOG_C; RING_HOMOMORPHISM_COMPOSE;
    RING_HOMOMORPHISM_POLY_CONST]);;
