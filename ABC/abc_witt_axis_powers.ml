(* ========================================================================= *)
(* Dividing by powers of several variables: if every monomial of f is        *)
(* divisible by each power X (v i) ^ b i of distinct variables, the product  *)
(* of the powers divides f exactly (ABC_WITT_PROD_MUL_DIV_AXES), and the     *)
(* quotient saves the weighted degree of the product                         *)
(* (ABC_WITT_DEG_DIV_AXES).                                                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_weight.ml.                                    *)
(* - The division of f by the monomial m (the coefficient of n is the        *)
(*   coefficient of m + n in f, discarding the indivisible terms) is         *)
(*   abc_witt_div_monomial f m.                                              *)
(* - The quotient is abc_witt_div_axes t f v b over a finite index set t:    *)
(*   division by the multi-index sending k to the sum of b i over the i in t *)
(*   with v i = k. Injectivity of v is injectivity on t; the product of the  *)
(*   powers is ring_product over t in poly_ring r (:V).                      *)
(* - The proofs use the weight lemmas of ABC/abc_witt_weights_support.ml.    *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_witt_weight.ml";;
needs "ABC/abc_witt_weights_support.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_witt_div_monomial = new_definition
 `abc_witt_div_monomial (f:(V->num)->A) (m:V->num) =
        \n. f (monomial_mul m n)`;;
let ABC_WITT_DIV_MONOMIAL_POLYNOMIAL = prove
 (`!(r:A ring) (f:(V->num)->A) m.
        ring_polynomial r f ==> ring_polynomial r (abc_witt_div_monomial f m)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_polynomial; ring_powerseries; abc_witt_div_monomial] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[MONOMIAL_VARS_MUL; INFINITE; FINITE_UNION];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (\k:V->num. monomial_div k m)
                      {k | ~((f:(V->num)->A) k = ring_0 r)}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `n:V->num` THEN
    DISCH_TAC THEN EXISTS_TAC `monomial_mul m (n:V->num)` THEN
    ASM_REWRITE_TAC[monomial_div; monomial_mul; FUN_EQ_THM] THEN ARITH_TAC]);;
let ABC_WITT_DEG_DIV_MONOMIAL = prove
 (`!(r:A ring) (w:V->real) d f m.
        ring_polynomial r f /\ abc_witt_deg r w d f
        ==> abc_witt_deg r w (d - abc_witt_weight w m)
                         (abc_witt_div_monomial f m)`,
  ASM_SMT_TAC[ring_polynomial; ring_powerseries; abc_witt_deg; abc_witt_on_supp;
    abc_witt_div_monomial; INFINITE; MONOMIAL_VARS_MUL; FINITE_UNION;
    ABC_WITT_WEIGHT_MONOMIAL_MUL]);;

let abc_witt_div_axes = new_definition
 `abc_witt_div_axes (t:K->bool) (f:(V->num)->A) (v:K->V) (b:K->num) =
        abc_witt_div_monomial f (\k. nsum {i | i IN t /\ v i = k} b)`;;
let ABC_WITT_DIV_AXES_POLYNOMIAL = prove
 (`!(r:A ring) (t:K->bool) (f:(V->num)->A) v b.
        ring_polynomial r f
        ==> ring_polynomial r (abc_witt_div_axes t f v b)`,
  SIMP_TAC[abc_witt_div_axes; ABC_WITT_DIV_MONOMIAL_POLYNOMIAL]);;
let ABC_WITT_DIV_AXES_WEIGHT = prove
 (`!(w:V->real) (t:K->bool) v b.
        FINITE t
        ==> abc_witt_weight w (\k. nsum {i | i IN t /\ v i = k} b) =
            sum t (\i. &(b i) * w (v i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:V->real`;
                 `\k. nsum {i | i IN t /\ (v:K->V) i = k} (b:K->num)`;
                 `IMAGE (v:K->V) t`] ABC_WITT_WEIGHT_SUPERSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_SMT_TAC[NSUM_EQ_0];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`v:K->V`; `\i. &((b:K->num) i) * (w:V->real) (v i)`;
                 `t:K->bool`] SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN ASM_SMT_TAC[FINITE_SUBSET; REAL_OF_NUM_SUM; SUM_RMUL;
    SUM_EQ]);;

let ABC_WITT_DEG_DIV_AXES = prove
 (`!(r:A ring) (w:V->real) d (f:(V->num)->A) (t:K->bool) v b.
        FINITE t /\ ring_polynomial r f /\ abc_witt_deg r w d f
        ==> abc_witt_deg r w (d - sum t (\i. &(b i) * w (v i)))
                         (abc_witt_div_axes t f v b)`,
  SIMP_TAC[abc_witt_div_axes; GSYM ABC_WITT_DIV_AXES_WEIGHT;
           ABC_WITT_DEG_DIV_MONOMIAL]);;
let ABC_WITT_POLY_MUL_VAR_POW = prove
 (`!(r:A ring) (y:V) k g.
        ring_polynomial r g
        ==> poly_mul r (poly_pow r (poly_var r y) k) g =
            \n. if k <= n y then g (\z. if z = y then n z - k else n z)
                else ring_0 r`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[POLY_POW; POLY_MUL_LID; RING_POLYNOMIAL_IMP_POWERSERIES; LE_0;
      SUB_0; FUN_EQ_THM] THEN ASM_SMT_TAC[FUN_EQ_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul r (poly_pow r (poly_var r (y:V)) (SUC k)) (g:(V->num)->A) =
    poly_mul r (poly_pow r (poly_var r y) k) (poly_mul r g (poly_var r y))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `ring_powerseries r (poly_var r (y:V)) /\
      ring_powerseries r (poly_pow r (poly_var r y) k) /\
      ring_powerseries r (g:(V->num)->A)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL_VAR;
                   RING_POLYNOMIAL_POW];
      ALL_TAC] THEN
    REWRITE_TAC[POLY_POW] THEN
    ASM_SMT_TAC[POLY_MUL_SYM; POLY_MUL_ASSOC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `poly_mul (r:A ring) (g:(V->num)->A) (poly_var r (y:V))`) THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_VAR] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[POLY_MUL_VAR; FUN_EQ_THM] THEN
  X_GEN_TAC `n:V->num` THEN
  REWRITE_TAC[monomial_divides; monomial_var; monomial_div] THEN
  ASM_SMT_TAC[FUN_EQ_THM]);;

let ABC_WITT_POLY_MUL_PROD_VAR_POW = prove
 (`!(r:A ring) (t:K->bool) (v:K->V) b.
        FINITE t /\ (!i j. i IN t /\ j IN t /\ v i = v j ==> i = j)
        ==> !g. ring_polynomial r g
                ==> poly_mul r (ring_product (poly_ring r (:V)) t
                                 (\i. poly_pow r (poly_var r (v i)) (b i))) g =
                    \n. if !k. nsum {i | i IN t /\ v i = k} b <= n k
                        then g (\k. n k - nsum {i | i IN t /\ v i = k} b)
                        else ring_0 r`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`t:K->bool`,`t:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; POLY_RING_CLAUSES; NOT_IN_EMPTY;
                EMPTY_GSPEC; NSUM_CLAUSES; LE_0; SUB_0] THEN
    REWRITE_TAC[ETA_AX] THEN
    SIMP_TAC[POLY_MUL_LID; RING_POLYNOMIAL_IMP_POWERSERIES];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_INSERT]) THEN ASM_MESON_TAC[];
    DISCH_TAC] THEN
  UNDISCH_THEN
   `!i j. i IN x INSERT t ==> j IN x INSERT t ==> (v:K->V) i = v j ==> i = j`
   (K ALL_TAC) THEN
  ABBREV_TAC `F0 = \i:K. poly_pow r (poly_var r ((v:K->V) i)) (b i):(V->num)->A` THEN
  SUBGOAL_THEN `!i:K. ring_polynomial r ((F0:K->(V->num)->A) i)` ASSUME_TAC THENL
   [EXPAND_TAC "F0" THEN SIMP_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_polynomial r (ring_product (poly_ring r (:V)) t (F0:K->(V->num)->A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (r:A ring) (:V)`; `t:K->bool`;
                   `F0:K->(V->num)->A`] RING_PRODUCT) THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN
  SUBGOAL_THEN `(F0:K->(V->num)->A) x IN ring_carrier(poly_ring r (:V))`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]; ALL_TAC] THEN
  ASM_SIMP_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 (CONJUNCT2
    POLY_RING_CLAUSES)))))); GSYM POLY_MUL_ASSOC;
    RING_POLYNOMIAL_IMP_POWERSERIES] THEN
  EXPAND_TAC "F0" THEN
  MP_TAC(ISPECL [`r:A ring`; `(v:K->V) x`; `(b:K->num) x`;
     `poly_mul r (ring_product (poly_ring r (:V)) t (F0:K->(V->num)->A)) g`]
     ABC_WITT_POLY_MUL_VAR_POW) THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[]) THEN
  SUBGOAL_THEN
   `!k. nsum {i | i IN x INSERT t /\ (v:K->V) i = k} b =
        (if v x = k then b x else 0) + nsum {i | i IN t /\ v i = k} b`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `k:V` THEN COND_CASES_TAC THENL
     [SUBGOAL_THEN `{i | i IN x INSERT t /\ (v:K->V) i = k} =
                    x INSERT {i | i IN t /\ v i = k}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[NSUM_CLAUSES; FINITE_RESTRICT; IN_ELIM_THM];
      REWRITE_TAC[ADD_CLAUSES] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:V->num` THEN
  ABBREV_TAC `M = \k. nsum {i | i IN t /\ (v:K->V) i = k} (b:K->num)` THEN
  SUBGOAL_THEN `!k. nsum {i | i IN t /\ (v:K->V) i = k} (b:K->num) = M k`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(b:K->num) x <= (n:V->num) (v x)` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  MATCH_MP_TAC(MESON[]
   `(p <=> q) /\ (p ==> (a:A) = b)
    ==> (if q then a else (z:A)) = (if p then b else z)`) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[]]);;

let ABC_WITT_PROD_MUL_DIV_AXES = prove
 (`!(r:A ring) (f:(V->num)->A) (t:K->bool) v b.
        FINITE t /\ ring_polynomial r f /\
        (!i j. i IN t /\ j IN t /\ v i = v j ==> i = j) /\
        (!m. ~(f m = ring_0 r) ==> !i. i IN t ==> b i <= m (v i))
        ==> poly_mul r
              (ring_product (poly_ring r (:V)) t
                 (\i. poly_pow r (poly_var r (v i)) (b i)))
              (abc_witt_div_axes t f v b) = f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_WITT_POLY_MUL_PROD_VAR_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `abc_witt_div_axes (t:K->bool) (f:(V->num)->A) v b`) THEN
  ASM_SIMP_TAC[ABC_WITT_DIV_AXES_POLYNOMIAL] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; abc_witt_div_axes; abc_witt_div_monomial] THEN
  X_GEN_TAC `n:V->num` THEN COND_CASES_TAC THENL
   [AP_TERM_TAC THEN ASM_SMT_TAC[monomial_mul; FUN_EQ_THM];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_TAC THEN
  UNDISCH_TAC `~(!k. nsum {i | i IN t /\ (v:K->V) i = k} (b:K->num) <=
                    (n:V->num) k)` THEN
  REWRITE_TAC[] THEN X_GEN_TAC `k:V` THEN
  ASM_CASES_TAC `?i. i IN t /\ (v:K->V) i = k` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `i0:K` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `{i | i IN t /\ (v:K->V) i = k} = {i0}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ASM_MESON_TAC[];
      REWRITE_TAC[NSUM_SING] THEN ASM_MESON_TAC[]];
    SUBGOAL_THEN `{i | i IN t /\ (v:K->V) i = k} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
      REWRITE_TAC[NSUM_CLAUSES; LE_0]]]);;
