(* ========================================================================= *)
(* Zeros of a univariate polynomial counted with multiplicity at points      *)
(* whose pairwise differences are units.                                     *)
(*                                                                           *)
(*   ring_comaximal r u v          u and v generate the unit ideal: some     *)
(*                                 combination x u + y v is 1                *)
(*   poly_taylor_shift r a p       the polynomial p(X + a), for p in one     *)
(*                                 variable over r                           *)
(*                                                                           *)
(* Main results:                                                             *)
(*                                                                           *)
(*  - RING_COMAXIMAL_MUL, _POW, _PRODUCT, RING_COMAXIMAL_DIVIDES,            *)
(*    RING_COMAXIMAL_PRODUCT_DIVIDES: products of elements comaximal to u    *)
(*    are comaximal to u; if u divides v g and is comaximal to v then u      *)
(*    divides g; the product of pairwise comaximal divisors of p divides p.  *)
(*  - POLY_COMAXIMAL_X_MINUS_A: X - a and X - b are comaximal if a - b is a  *)
(*    unit.                                                                  *)
(*  - POLY_ROOT_COUNT: if the differences of the points a(i), i in a finite  *)
(*    set k, are units and (X - a(i))^e(i) divides p, where p is not 0, then *)
(*    the sum of the e(i) is at most the degree of p. (Over a ring that is   *)
(*    not a domain, distinct points are not enough.)                         *)
(*  - POLY_VARPOW_DIVIDES_UNIVARIATE: X^e divides p iff the coefficients of  *)
(*    p below e vanish.                                                      *)
(*  - RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT, POLY_TAYLOR_SHIFT_ADD, _0, _NEG,  *)
(*    _COMPOSE: the shift is a ring homomorphism; shifts by a and b compose  *)
(*    to the shift by a + b; shifts commute with a change of coefficients.   *)
(*  - POLY_TAYLOR_SHIFT_DIVIDES: (X - a)^e divides p iff the coefficients    *)
(*    below e of p(X + a) vanish.                                            *)
(*  - POLY_ROOT_COUNT_SHIFT: POLY_ROOT_COUNT in these terms.                 *)
(*                                                                           *)
(* The file is written under prioritize_num; the interface of the caller is  *)
(* saved and restored.                                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 28 theorems of this file are kept.  *)

needs "Library/ringtheory.ml";;

let poly_root_count_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Comaximal elements of a ring: some combination of them is 1.              *)
(* ------------------------------------------------------------------------- *)

let ring_comaximal = new_definition
 `ring_comaximal (r:A ring) (u:A) (v:A) <=>
        u IN ring_carrier r /\ v IN ring_carrier r /\
        ?x y. x IN ring_carrier r /\ y IN ring_carrier r /\
              ring_add r (ring_mul r x u) (ring_mul r y v) = ring_1 r`;;

let RING_COMAXIMAL_SYM = prove
 (`!(r:A ring) u v. ring_comaximal r u v <=> ring_comaximal r v u`,
  ASM_SMT_TAC[ring_comaximal; RING_ADD_SYM; RING_MUL]);;

let RING_COMAXIMAL_1 = prove
 (`!(r:A ring) u. u IN ring_carrier r ==> ring_comaximal r u (ring_1 r)`,
  ASM_SMT_TAC[ring_comaximal; RING_1; RING_0; RING_MUL_LZERO; RING_MUL_LID;
    RING_ADD_LZERO]);;

let RING_COMAXIMAL_MUL = prove
 (`!(r:A ring) u v w.
        ring_comaximal r u v /\ ring_comaximal r u w
        ==> ring_comaximal r u (ring_mul r v w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_comaximal] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC))))
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x':A` (X_CHOOSE_THEN `y':A` STRIP_ASSUME_TAC))))) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  EXISTS_TAC
   `ring_add r (ring_mul r x (ring_mul r x' u))
               (ring_add r (ring_mul r x (ring_mul r y' w))
                           (ring_mul r y (ring_mul r v x'))):A` THEN
  EXISTS_TAC `ring_mul r y y':A` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_ADD; RING_MUL];
    ASM_SMT_TAC[RING_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_add r (ring_mul r x u) (ring_mul r y v) = ring_1 r /\
    ring_add r (ring_mul r x' u) (ring_mul r y' w) = ring_1 r
    ==> ring_add r
          (ring_mul r
             (ring_add r (ring_mul r x (ring_mul r x' u))
                (ring_add r (ring_mul r x (ring_mul r y' w))
                            (ring_mul r y (ring_mul r v x')))) u)
          (ring_mul r (ring_mul r y y') (ring_mul r v w)):A = ring_1 r`)) THEN
  ASM_REWRITE_TAC[]);;

let RING_COMAXIMAL_POW = prove
 (`!(r:A ring) u v n.
        ring_comaximal r u v ==> ring_comaximal r u (ring_pow r v n)`,
  REPLICATE_TAC 3 GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[ring_pow;
    RING_COMAXIMAL_1; ring_comaximal; RING_COMAXIMAL_MUL]);;

let RING_COMAXIMAL_PRODUCT = prove
 (`!(r:A ring) u (k:K->bool) f.
        FINITE k /\ u IN ring_carrier r /\
        (!i. i IN k ==> ring_comaximal r u (f i))
        ==> ring_comaximal r u (ring_product r k f)`,
  REPLICATE_TAC 2 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SMT_TAC[RING_PRODUCT_CLAUSES; RING_COMAXIMAL_1;
    RING_COMAXIMAL_MUL]);;

let RING_COMAXIMAL_DIVIDES = prove
 (`!(r:A ring) u v g.
        ring_comaximal r u v /\ g IN ring_carrier r /\
        ring_divides r u (ring_mul r v g)
        ==> ring_divides r u g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_comaximal] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `g:A = ring_add r (ring_mul r u (ring_mul r x g))
                     (ring_mul r y (ring_mul r v g))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_add r (ring_mul r x u) (ring_mul r y v) = ring_1 r
      ==> g:A = ring_add r (ring_mul r u (ring_mul r x g))
                           (ring_mul r y (ring_mul r v g))`)) THEN
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[RING_DIVIDES_ADD; RING_DIVIDES_RMUL; RING_DIVIDES_REFL;
      RING_MUL; RING_DIVIDES_LMUL]]);;

(* ------------------------------------------------------------------------- *)
(* The linear polynomials X - a and X - b are comaximal if a - b is a unit.  *)
(* ------------------------------------------------------------------------- *)

let POLY_COMAXIMAL_X_MINUS_A = prove
 (`!(r:A ring) a b.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        ring_unit r (ring_sub r a b)
        ==> ring_comaximal (poly_ring r (:1))
              (poly_sub r (poly_var r one) (poly_const r a))
              (poly_sub r (poly_var r one) (poly_const r b))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_comaximal; POLY_X_MINUS_A_IN_CARRIER] THEN
  SUBGOAL_THEN
   `?u:A. u IN ring_carrier r /\
          ring_mul r u (ring_sub r a b) = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_inv r (ring_sub r a b):A` THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; RING_SUB];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_neg (poly_ring r (:1)) (poly_const (r:A ring) u)`;
    `poly_const (r:A ring) u:(1->num)->A`] THEN
  ASM_SIMP_TAC[RING_NEG; POLY_CONST; POLY_CLAUSES] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_mul p u (ring_sub p a b) = ring_1 p
    ==> ring_add p (ring_mul p (ring_neg p u) (ring_sub p x a))
                   (ring_mul p u (ring_sub p x b)):A = ring_1 p`)) THEN
  ASM_SMT_TAC[POLY_VAR; POLY_CONST; RING_HOMOMORPHISM_POLY_CONST;
    RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL; RING_SUB;
    RING_HOMOMORPHISM_1]);;

(* ------------------------------------------------------------------------- *)
(* Pairwise comaximal divisors: their product divides.                       *)
(* ------------------------------------------------------------------------- *)

let RING_COMAXIMAL_PRODUCT_DIVIDES = prove
 (`!(r:A ring) (k:K->bool) f p.
        FINITE k /\ p IN ring_carrier r /\
        (!i j. i IN k /\ j IN k /\ ~(i = j)
               ==> ring_comaximal r (f i) (f j)) /\
        (!i. i IN k ==> ring_divides r (f i) p)
        ==> ring_divides r (ring_product r k f) p`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `(p:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[RING_PRODUCT_CLAUSES; RING_DIVIDES_1]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> REPEAT DISCH_TAC THEN MP_TAC ih) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides r ((f:K->A) x) p` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_comaximal r ((f:K->A) x) (ring_product r k f)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_COMAXIMAL_PRODUCT; ring_divides];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN
  GEN_REWRITE_TAC LAND_CONV [ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(f:K->A) x`; `ring_product r k (f:K->A)`; `g:A`]
   RING_COMAXIMAL_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `h:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
  ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `h:A` THEN ASM_REWRITE_TAC[] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Powers of X - a(i) at points with pairwise unit differences.              *)
(* ------------------------------------------------------------------------- *)

let POLY_LINEAR_POWERS_DIVIDE = prove
 (`!(r:A ring) (k:K->bool) a e p.
        FINITE k /\ p IN ring_carrier(poly_ring r (:1)) /\
        (!i. i IN k ==> a i IN ring_carrier r) /\
        (!i j. i IN k /\ j IN k /\ ~(i = j)
               ==> ring_unit r (ring_sub r (a i) (a j))) /\
        (!i. i IN k
             ==> ring_divides (poly_ring r (:1))
                  (ring_pow (poly_ring r (:1))
                     (poly_sub r (poly_var r one) (poly_const r (a i)))
                     (e i)) p)
        ==> ring_divides (poly_ring r (:1))
             (ring_product (poly_ring r (:1)) k
               (\i. ring_pow (poly_ring r (:1))
                      (poly_sub r (poly_var r one) (poly_const r (a i)))
                      (e i))) p`,
  ASM_SMT_TAC[RING_COMAXIMAL_PRODUCT_DIVIDES; RING_COMAXIMAL_POW;
    RING_COMAXIMAL_SYM; POLY_COMAXIMAL_X_MINUS_A]);;

let POLY_ROOT_COUNT = prove
 (`!(r:A ring) (k:K->bool) a e p.
        FINITE k /\ p IN ring_carrier(poly_ring r (:1)) /\
        ~(p = poly_0 r) /\
        (!i. i IN k ==> a i IN ring_carrier r) /\
        (!i j. i IN k /\ j IN k /\ ~(i = j)
               ==> ring_unit r (ring_sub r (a i) (a j))) /\
        (!i. i IN k
             ==> ring_divides (poly_ring r (:1))
                  (ring_pow (poly_ring r (:1))
                     (poly_sub r (poly_var r one) (poly_const r (a i)))
                     (e i)) p)
        ==> nsum k e <= poly_deg r p`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `trivial_ring(r:A ring)` THENL
   [ASM_MESON_TAC[TRIVIAL_RING_POLY_0; RING_POLYNOMIAL]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL POLY_LINEAR_POWERS_DIVIDE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\i. poly_sub r (poly_var r one) (poly_const r ((a:K->A) i))`;
    `e:K->num`; `k:K->bool`] POLY_DEG_PRODUCT_POW_MONIC) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\i. ring_pow (poly_ring r (:1))
           (poly_sub r (poly_var r one) (poly_const r ((a:K->A) i)))
           (e i)`;
    `k:K->bool`] MONIC_POLY_PRODUCT) THEN
  ASM_SIMP_TAC[MONIC_X_MINUS_A; RING_POLYNOMIAL_X_MINUS_A;
               GSYM POLY_POW_ALT; RING_POLYNOMIAL_POW; MONIC_POLY_POW] THEN
  REWRITE_TAC[POLY_POW_ALT] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[POLY_DEG_X_MINUS_A; MULT_CLAUSES] THEN
  ASM_SMT_TAC[POLY_DEG_DIVIDES_LE_MONIC]);;

(* ------------------------------------------------------------------------- *)
(* Divisibility by a power of the variable.                                  *)
(* ------------------------------------------------------------------------- *)

let POLY_VARPOW_DIVIDES_UNIVARIATE = prove
 (`!(r:A ring) p e.
        ring_divides (poly_ring r (:1))
          (ring_pow (poly_ring r (:1)) (poly_var r one) e) p <=>
        p IN ring_carrier(poly_ring r (:1)) /\
        !j. j < e ==> coeff j p = ring_0 r`,
  REPEAT GEN_TAC THEN SIMP_TAC[ring_divides; RING_POW; POLY_VAR_UNIV;
    GSYM POLY_CLAUSES; IN_ELIM_THM] THEN
  ASM_CASES_TAC `ring_polynomial r (p:(1->num)->A)` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [ASM_SMT_TAC[COEFF_POLY_VARPOW_MUL; RING_POLYNOMIAL_IMP_POWERSERIES];
    DISCH_TAC] THEN
  ABBREV_TAC `g:(1->num)->A = \m. coeff (m one + e) p` THEN
  SUBGOAL_THEN `!d. coeff d (g:(1->num)->A) = coeff (d + e) (p:(1->num)->A)`
  ASSUME_TAC THENL [EXPAND_TAC "g" THEN REWRITE_TAC[coeff]; ALL_TAC] THEN
  EXISTS_TAC `g:(1->num)->A` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_POLYNOMIAL_COEFF; COEFF_IN_CARRIER_ALT] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\d. d - e) {d | ~(coeff d (p:(1->num)->A) = ring_0 r)}` THEN
    ASM_SMT_TAC[FINITE_IMAGE; RING_POLYNOMIAL_COEFF; IN_IMAGE];
    ASM_SMT_TAC[FUN_EQ_COEFF; COEFF_POLY_VARPOW_MUL;
      RING_POLYNOMIAL_IMP_POWERSERIES]]);;

(* ------------------------------------------------------------------------- *)
(* The Taylor shift p(X) |-> p(X + a) of univariate polynomials.             *)
(* ------------------------------------------------------------------------- *)

let poly_taylor_shift = new_definition
 `poly_taylor_shift (r:A ring) a =
        poly_extend (r,poly_ring r (:1)) (poly_const r)
                    (\v:1. poly_add r (poly_var r v) (poly_const r a))`;;

let POLY_TAYLOR_SHIFT_IN_CARRIER = prove
 (`!(r:A ring) a p.
        poly_taylor_shift r a p IN ring_carrier(poly_ring r (:1))`,
  REWRITE_TAC[poly_taylor_shift; POLY_EXTEND]);;

let RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT = prove
 (`!(r:A ring) a.
        a IN ring_carrier r
        ==> ring_homomorphism (poly_ring r (:1),poly_ring r (:1))
                              (poly_taylor_shift r a)`,
  ASM_SIMP_TAC[poly_taylor_shift; RING_HOMOMORPHISM_POLY_EXTEND;
    RING_HOMOMORPHISM_POLY_CONST; POLY_CLAUSES; RING_ADD;
    POLY_VAR_UNIV; POLY_CONST]);;

let POLY_TAYLOR_SHIFT_CONST = prove
 (`!(r:A ring) a c.
        c IN ring_carrier r
        ==> poly_taylor_shift r a (poly_const r c) = poly_const r c`,
  ASM_SIMP_TAC[poly_taylor_shift; POLY_EXTEND_CONST;
    RING_HOMOMORPHISM_POLY_CONST]);;

let POLY_TAYLOR_SHIFT_VAR = prove
 (`!(r:A ring) a.
        a IN ring_carrier r
        ==> poly_taylor_shift r a (poly_var r one) =
            poly_add r (poly_var r one) (poly_const r a)`,
  ASM_SIMP_TAC[poly_taylor_shift; POLY_EXTEND_VAR;
    RING_HOMOMORPHISM_POLY_CONST; POLY_CLAUSES; RING_ADD; POLY_VAR_UNIV;
    POLY_CONST]);;

let POLY_TAYLOR_SHIFT_X_MINUS_A = prove
 (`!(r:A ring) a.
        a IN ring_carrier r
        ==> poly_taylor_shift r a
              (poly_sub r (poly_var r one) (poly_const r a)) =
            poly_var r one`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT) THEN
  REWRITE_TAC[POLY_CLAUSES] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 POLY_VAR_UNIV; POLY_CONST]) THEN
  ASM_SIMP_TAC[POLY_TAYLOR_SHIFT_CONST; POLY_TAYLOR_SHIFT_VAR;
    POLY_CLAUSES] THEN
  MATCH_MP_TAC(RING_RULE `ring_sub p (ring_add p x c) c:A = x`) THEN
  ASM_REWRITE_TAC[POLY_VAR_UNIV; POLY_CONST]);;

let POLY_TAYLOR_SHIFT_ADD = prove
 (`!(r:A ring) a b p.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        p IN ring_carrier(poly_ring r (:1))
        ==> poly_taylor_shift r a (poly_taylor_shift r b p) =
            poly_taylor_shift r (ring_add r a b) p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`poly_taylor_shift (r:A ring) a o poly_taylor_shift r b`;
    `poly_taylor_shift (r:A ring) (ring_add r a b)`;
    `r:A ring`; `(:1)`; `poly_ring (r:A ring) (:1)`]
   RING_HOMOMORPHISMS_EQ_FROM_POLY_RING) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT; RING_ADD; IN_UNIV;
               FORALL_ONE_THM; POLY_TAYLOR_SHIFT_CONST;
               POLY_TAYLOR_SHIFT_VAR] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE;
      RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT];
    ALL_TAC] THEN
  REWRITE_TAC[POLY_CLAUSES] THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                 POLY_VAR_UNIV; POLY_CONST]) THEN
  ASM_SIMP_TAC[POLY_TAYLOR_SHIFT_CONST; POLY_TAYLOR_SHIFT_VAR;
    POLY_CLAUSES] THEN
  MP_TAC(ISPECL [`r:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
  MATCH_MP_TAC(RING_RULE
   `ring_add p (ring_add p x a) b:A = ring_add p x (ring_add p a b)`) THEN
  ASM_REWRITE_TAC[POLY_VAR_UNIV; POLY_CONST]);;

let POLY_TAYLOR_SHIFT_0 = prove
 (`!(r:A ring) p.
        p IN ring_carrier(poly_ring r (:1))
        ==> poly_taylor_shift r (ring_0 r) p = p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`poly_taylor_shift (r:A ring) (ring_0 r)`; `\p:(1->num)->A. p`;
    `r:A ring`; `(:1)`; `poly_ring (r:A ring) (:1)`]
   RING_HOMOMORPHISMS_EQ_FROM_POLY_RING) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT; RING_0;
    POLY_TAYLOR_SHIFT_CONST; POLY_TAYLOR_SHIFT_VAR; FORALL_ONE_THM;
      RING_HOMOMORPHISM_ID; POLY_CONST_0; POLY_CLAUSES; RING_ADD_RZERO;
    POLY_VAR_UNIV]);;

let POLY_TAYLOR_SHIFT_NEG = prove
 (`!(r:A ring) a p.
        a IN ring_carrier r /\ p IN ring_carrier(poly_ring r (:1))
        ==> poly_taylor_shift r (ring_neg r a) (poly_taylor_shift r a p) =
            p /\
            poly_taylor_shift r a (poly_taylor_shift r (ring_neg r a) p) =
            p`,
  SIMP_TAC[POLY_TAYLOR_SHIFT_ADD; RING_NEG; RING_ADD_LNEG; RING_ADD_RNEG;
           POLY_TAYLOR_SHIFT_0]);;

(* ------------------------------------------------------------------------- *)
(* The Taylor shift commutes with a change of coefficients.                  *)
(* ------------------------------------------------------------------------- *)

let POLY_TAYLOR_SHIFT_COMPOSE = prove
 (`!(r:A ring) (s:B ring) f a p.
        ring_homomorphism (r,s) f /\ a IN ring_carrier r /\
        p IN ring_carrier(poly_ring r (:1))
        ==> f o poly_taylor_shift r a p = poly_taylor_shift s (f a) (f o p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_taylor_shift] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `poly_ring (r:A ring) (:1)`; `poly_ring (s:B ring) (:1)`;
    `poly_const (r:A ring):A->(1->num)->A`; `(:1)`;
    `\v:1. poly_add r (poly_var r v) (poly_const (r:A ring) a)`;
    `\q:(1->num)->A. (f:A->B) o q`; `p:(1->num)->A`]
   POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_POLY_RINGS] THEN
  SUBGOAL_THEN
   `!v:1. poly_add r (poly_var r v) (poly_const (r:A ring) a) IN
          ring_carrier(poly_ring r (:1))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_CLAUSES; RING_ADD; POLY_VAR_UNIV; POLY_CONST];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[POLY_EXTEND_COMPOSE_COEFFS; RING_HOMOMORPHISM_POLY_CONST] THEN
  MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:1)` THEN
  ASM_SIMP_TAC[IN_UNIV; o_THM; POLY_COMPOSE_HOMOMORPHISM_CONST] THEN
  MATCH_MP_TAC(TAUT `(q ==> p) /\ q ==> p /\ q`) THEN CONJ_TAC THENL
   [DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    GEN_TAC THEN REWRITE_TAC[POLY_CLAUSES] THEN ASM_SMT_TAC[RING_ADD;
      POLY_VAR_UNIV; POLY_CONST; RING_HOMOMORPHISM; IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_COMPOSE_HOMOMORPHISM_ADD; RING_POWERSERIES_VAR;
    RING_POWERSERIES_CONST; POLY_COMPOSE_HOMOMORPHISM_CONST;
    POLY_COMPOSE_HOMOMORPHISM_VAR]);;

(* ------------------------------------------------------------------------- *)
(* Divisibility by a power of X - a in terms of the Taylor shift.            *)
(* ------------------------------------------------------------------------- *)

let POLY_TAYLOR_SHIFT_DIVIDES = prove
 (`!(r:A ring) a p e.
        a IN ring_carrier r
        ==> (ring_divides (poly_ring r (:1))
               (ring_pow (poly_ring r (:1))
                  (poly_sub r (poly_var r one) (poly_const r a)) e) p <=>
             p IN ring_carrier(poly_ring r (:1)) /\
             !j. j < e ==> coeff j (poly_taylor_shift r a p) = ring_0 r)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(p:(1->num)->A) IN ring_carrier(poly_ring r (:1))` THENL
   [ASM_REWRITE_TAC[]; ASM_MESON_TAC[ring_divides]] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `poly_taylor_shift (r:A ring) a p`; `e:num`]
   POLY_VARPOW_DIVIDES_UNIVARIATE) THEN
  ASM_SMT_TAC[POLY_TAYLOR_SHIFT_IN_CARRIER; RING_DIVIDES_HOMOMORPHIC_IMAGE;
    RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT; RING_HOMOMORPHISM_POW;
    RING_NEG;
    POLY_TAYLOR_SHIFT_NEG; POLY_VAR_UNIV; POLY_TAYLOR_SHIFT_VAR;
    POLY_CONST_NEG; POLY_SUB]);;

(* ------------------------------------------------------------------------- *)
(* The count of zeros in terms of Taylor shifts.                             *)
(* ------------------------------------------------------------------------- *)

let POLY_ROOT_COUNT_SHIFT = prove
 (`!(r:A ring) (k:K->bool) a e p.
        FINITE k /\ p IN ring_carrier(poly_ring r (:1)) /\
        ~(p = poly_0 r) /\
        (!i. i IN k ==> a i IN ring_carrier r) /\
        (!i j. i IN k /\ j IN k /\ ~(i = j)
               ==> ring_unit r (ring_sub r (a i) (a j))) /\
        (!i n. i IN k /\ n < e i
               ==> coeff n (poly_taylor_shift r (a i) p) = ring_0 r)
        ==> nsum k e <= poly_deg r p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_ROOT_COUNT THEN
  EXISTS_TAC `a:K->A` THEN ASM_SMT_TAC[POLY_TAYLOR_SHIFT_DIVIDES]);;

the_interface := poly_root_count_interface;;
