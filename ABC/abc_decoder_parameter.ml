(* ========================================================================= *)
(* A parameter of weight one. If a polynomial in the variables NONE (the     *)
(* parameter, of weight one) and SOME i (i in S) has weighted degree at most *)
(* d, its coefficient at a monomial in the other variables has degree in the *)
(* parameter at most d, for weights that are not negative                    *)
(* (ABC_DECODER_OPTION_DEGREE_COARSE); at or above the leading weight it     *)
(* does not depend on the parameter (ABC_DECODER_OPTION_LEADING).            *)
(* Consequence: a substitution with a one-parameter deformation to the       *)
(* identity, of bounded degree with the parameter of weight one, acts on     *)
(* coefficients like a unitriangular matrix for the weight filtration        *)
(* (ABC_DECODER_OPTION_TRI).                                                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_decoder_packet_option.ml (abc_decoder_option_elim, *)
(*   abc_decoder_option_equiv_right) and ABC/abc_witt_weight.ml              *)
(*   (abc_witt_weight, abc_witt_deg r w d f). The substitution of the        *)
(*   polynomials y i for the variables of f is                               *)
(*   poly_extend (r,poly_ring r (:X)) (poly_const r) y f, the degree of a    *)
(*   univariate polynomial is poly_deg r, the monomial with exponent vector  *)
(*   n is tr_mv_polynomial_monomial r n (ring_1 r).                          *)
(* - The variables other than the parameter are a set S:X->bool of           *)
(*   variables of a type X; the polynomials with the parameter have their    *)
(*   variables in NONE INSERT IMAGE SOME S. The hypotheses on the variables  *)
(*   are stated for i IN S, and exponent vectors are finitely supported in   *)
(*   S.                                                                      *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_packet_option.ml";;
needs "ABC/abc_witt_weights_subst.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_DECODER_WEIGHT_OPTION = prove
 (`!(w:X->real) (m:X->num) (n:num).
        FINITE(monomial_vars m)
        ==> abc_witt_weight (abc_decoder_option_elim (&1) w)
                            (abc_decoder_option_elim n m) =
            &n + abc_witt_weight w m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`abc_decoder_option_elim (&1) (w:X->real)`;
                 `abc_decoder_option_elim n (m:X->num)`;
                 `NONE INSERT IMAGE SOME (monomial_vars (m:X->num))`]
    ABC_WITT_WEIGHT_SUPERSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM; IN_INSERT; IN_IMAGE] THEN
    ASM_SMT_TAC[option_INDUCT; abc_decoder_option_elim];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[SUM_CLAUSES; FINITE_IMAGE; IN_IMAGE; option_DISTINCT;
    abc_decoder_option_elim; REAL_MUL_RID; SUM_IMAGE; option_INJ;
    abc_witt_weight; o_DEF]);;

let ABC_DECODER_PARAMETER_COEFF = prove
 (`!(f:(X option->num)->A) m k.
        coeff k (abc_decoder_option_equiv_right f m) =
        f (abc_decoder_option_elim k m)`,
  REWRITE_TAC[COEFF; ABC_DECODER_OPTION_EQUIV_RIGHT_COEFF_COEFF]);;

let ABC_DECODER_PARAMETER_POWERSERIES = prove
 (`!(r:A ring) (f:(X option->num)->A) m.
        ring_powerseries r f
        ==> ring_powerseries r (abc_decoder_option_equiv_right f m)`,
  ASM_SMT_TAC[RING_POWERSERIES_COEFF; ABC_DECODER_PARAMETER_COEFF;
    ring_powerseries]);;

let ABC_DECODER_PARAMETER_MONOMIAL_VARS = prove
 (`!(r:A ring) (S:X->bool) f k m.
        f IN ring_carrier(poly_ring r (NONE INSERT IMAGE SOME S)) /\
        ~(f (abc_decoder_option_elim k m) = ring_0 r)
        ==> FINITE(monomial_vars m) /\ monomial_vars m SUBSET S`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial;
              ring_powerseries; poly_vars] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `monomial_vars (m:X->num) =
    {v | SOME v IN monomial_vars (abc_decoder_option_elim k m)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[monomial_vars; IN_ELIM_THM; abc_decoder_option_elim];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE_INJ; INFINITE];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `v:X` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SOME v:X option` o REWRITE_RULE[SUBSET]) THEN
    ASM_SMT_TAC[IN_UNIONS; IN_IMAGE]]);;

let ABC_DECODER_OPTION_DEGREE_COARSE = prove
 (`!(r:A ring) (S:X->bool) (w:X->real) f (d:num) (m:X->num).
        (!i. i IN S ==> &0 <= w i) /\
        f IN ring_carrier(poly_ring r (NONE INSERT IMAGE SOME S)) /\
        abc_witt_deg r (abc_decoder_option_elim (&1) w) (&d) f
        ==> poly_deg r (abc_decoder_option_equiv_right f m) <= d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_DEG_LE_COEFF THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABC_DECODER_PARAMETER_POWERSERIES THEN
    RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING_CLAUSES; IN_ELIM_THM]) THEN
    ASM_MESON_TAC[ring_polynomial];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_DECODER_PARAMETER_COEFF; ABC_DECODER_PARAMETER_MONOMIAL_VARS;
    abc_witt_deg; abc_witt_on_supp; ABC_DECODER_WEIGHT_OPTION; abc_witt_weight;
    SUM_POS_LE; REAL_LE_MUL]);;

let ABC_DECODER_OPTION_LEADING = prove
 (`!(r:A ring) (w:X->real) d (f:(X option->num)->A) m x y.
        ring_polynomial r f /\
        abc_witt_deg r (abc_decoder_option_elim (&1) w) d f /\
        FINITE(monomial_vars m) /\ d <= abc_witt_weight w m /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> poly_extend (r,poly_ring r (:X)) (poly_const r)
              (abc_decoder_option_elim (poly_const r x) (poly_var r)) f m =
            poly_extend (r,poly_ring r (:X)) (poly_const r)
              (abc_decoder_option_elim (poly_const r y) (poly_var r)) f m`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM ABC_DECODER_OPTION_EQUIV_RIGHT_EVAL_COEFF] THEN
  SUBGOAL_THEN
   `abc_decoder_option_equiv_right (f:(X option->num)->A) m =
    poly_const r (f (abc_decoder_option_elim 0 m)):(1->num)->A`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_COEFF; ABC_DECODER_PARAMETER_COEFF; COEFF_POLY_CONST;
      ABC_WITT_DEG_COEFF_EQ_ZERO; ABC_DECODER_WEIGHT_OPTION];
    ASM_SMT_TAC[ring_polynomial; ring_powerseries; POLY_EVAL_CONST]]);;

let ABC_DECODER_PARAMETER_EXTEND_COMPOSE_GEN = prove
 (`!(r:A ring) (S:X->bool) (z:X->(Y->num)->A)
    (e:((Y->num)->A)->(W->num)->A) p.
        ring_homomorphism (poly_ring r (:Y),poly_ring r (:W)) e /\
        (!c. c IN ring_carrier r ==> e (poly_const r c) = poly_const r c) /\
        (!i. i IN S ==> z i IN ring_carrier(poly_ring r (:Y))) /\
        p IN ring_carrier(poly_ring r S)
        ==> e (poly_extend (r,poly_ring r (:Y)) (poly_const r) z p) =
            poly_extend (r,poly_ring r (:W)) (poly_const r) (\i. e (z i)) p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `poly_ring (r:A ring) (:W)`; `S:X->bool`;
    `poly_const (r:A ring):A->(W->num)->A`;
    `\i. (e:((Y->num)->A)->(W->num)->A) ((z:X->(Y->num)->A) i)`;
    `(e:((Y->num)->A)->(W->num)->A) o
     poly_extend (r,poly_ring r (:Y)) (poly_const r) (z:X->(Y->num)->A)`;
    `p:(X->num)->A`] POLY_EXTEND_UNIQUE) THEN
  REWRITE_TAC[o_THM] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
  CONJ_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o SYM)] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; POLY_EXTEND_CONST;
    POLY_EXTEND_VAR] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_POLY_EXTEND;
    RING_HOMOMORPHISM_POLY_CONST]);;

let ABC_DECODER_PARAMETER_EXTEND_COMPOSE = prove
 (`!(r:A ring) (S:X->bool) (z:X->(Y->num)->A) e p.
        ring_homomorphism (poly_ring r (:Y),poly_ring r (:X)) e /\
        (!c. c IN ring_carrier r ==> e (poly_const r c) = poly_const r c) /\
        (!i. i IN S ==> z i IN ring_carrier(poly_ring r (:Y))) /\
        p IN ring_carrier(poly_ring r S)
        ==> e (poly_extend (r,poly_ring r (:Y)) (poly_const r) z p) =
            poly_extend (r,poly_ring r (:X)) (poly_const r) (\i. e (z i)) p`,
  MATCH_ACCEPT_TAC ABC_DECODER_PARAMETER_EXTEND_COMPOSE_GEN);;

let ABC_DECODER_PARAMETER_EVAL_EXTEND = prove
 (`!(r:A ring) (S:X->bool) (z:X->(X option->num)->A) a p.
        a IN ring_carrier(poly_ring r (:X)) /\
        (!i. i IN S ==> z i IN ring_carrier(poly_ring r (:X option))) /\
        p IN ring_carrier(poly_ring r S)
        ==> poly_extend (r,poly_ring r (:X)) (poly_const r)
              (abc_decoder_option_elim a (poly_var r))
              (poly_extend (r,poly_ring r (:X option)) (poly_const r) z p) =
            poly_extend (r,poly_ring r (:X)) (poly_const r)
              (\i. poly_extend (r,poly_ring r (:X)) (poly_const r)
                     (abc_decoder_option_elim a (poly_var r)) (z i)) p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_DECODER_PARAMETER_EXTEND_COMPOSE THEN
  EXISTS_TAC `S:X->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; IN_UNIV] THEN
    MATCH_MP_TAC option_INDUCT THEN
    ASM_REWRITE_TAC[abc_decoder_option_elim; POLY_VAR_UNIV];
    ASM_SMT_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST]]);;

(* Substitution of polynomials z i of degree at most w i (in a second        *)
(* weight v) for the variables of S preserves a weighted degree bound.       *)

let ABC_DECODER_OPTION_SUBST_DEG = prove
 (`!(r:A ring) (S:X->bool) (z:X->(Y->num)->A) (w:X->real) (v:Y->real) d f.
        (!i. i IN S ==> z i IN ring_carrier(poly_ring r (:Y))) /\
        (!i. i IN S ==> abc_witt_deg r v (w i) (z i)) /\
        f IN ring_carrier(poly_ring r S) /\ abc_witt_deg r w d f
        ==> abc_witt_deg r v d
              (poly_extend (r,poly_ring r (:Y)) (poly_const r) z f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_extend (r,poly_ring r (:Y)) (poly_const r) z f =
    poly_extend (r,poly_ring r (:Y)) (poly_const r)
      (\i. if i IN S then (z:X->(Y->num)->A) i else poly_0 r) f`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[POLY_EXTEND_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_DECODER_OPTION_IN_POLY_UNIV; RING_POLYNOMIAL_0;
    ABC_WITT_DEG_SUBST; RING_HOMOMORPHISM_POLY_EXTEND;
    RING_HOMOMORPHISM_POLY_CONST; POLY_EXTEND_CONST; POLY_EXTEND_VAR;
    ABC_WITT_DEG_C; POLY_RING_IMP_POLYNOMIAL; ABC_WITT_DEG_ZERO]);;

let ABC_DECODER_OPTION_TRI = prove
 (`!(r:A ring) (S:X->bool) (w:X->real) (y:X->(X->num)->A)
    (z:X->(X option->num)->A) (n:X->num) (m:X->num).
        (!i. i IN S
             ==> z i IN ring_carrier(poly_ring r (NONE INSERT IMAGE SOME S))) /\
        (!i. i IN S
             ==> abc_witt_deg r (abc_decoder_option_elim (&1) w) (w i) (z i)) /\
        (!i. i IN S
             ==> poly_extend (r,poly_ring r (:X)) (poly_const r)
                   (abc_decoder_option_elim (poly_0 r) (poly_var r)) (z i) =
                 poly_var r i) /\
        (!i. i IN S
             ==> poly_extend (r,poly_ring r (:X)) (poly_const r)
                   (abc_decoder_option_elim (poly_1 r) (poly_var r)) (z i) =
                 y i) /\
        monomial_vars n SUBSET S /\ FINITE(monomial_vars n) /\
        monomial_vars m SUBSET S /\ FINITE(monomial_vars m) /\
        abc_witt_weight w n <= abc_witt_weight w m
        ==> poly_extend (r,poly_ring r (:X)) (poly_const r) y
              (tr_mv_polynomial_monomial r n (ring_1 r)) m =
            if n = m then ring_1 r else ring_0 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zc")
   (CONJUNCTS_THEN2 (LABEL_TAC "zd")
   (CONJUNCTS_THEN2 (LABEL_TAC "h0")
   (CONJUNCTS_THEN2 (LABEL_TAC "h1") STRIP_ASSUME_TAC)))) THEN
  ABBREV_TAC `mn = tr_mv_polynomial_monomial r n (ring_1 r):(X->num)->A` THEN
  SUBGOAL_THEN `mn IN ring_carrier(poly_ring (r:A ring) S) /\
                mn IN ring_carrier(poly_ring (r:A ring) (:X))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN S ==> (z:X->(X option->num)->A) i IN
                   ring_carrier(poly_ring r (:X option))`
  (LABEL_TAC "zu") THENL
   [X_GEN_TAC `i:X` THEN DISCH_TAC THEN
    REMOVE_THEN "zc" (MP_TAC o SPEC `i:X`) THEN
    ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN S ==> (y:X->(X->num)->A) i IN ring_carrier(poly_ring r (:X))`
  (LABEL_TAC "yc") THENL
   [ASM_SMT_TAC[POLY_EXTEND];
    ALL_TAC] THEN
  ABBREV_TAC
   `ff = poly_extend (r,poly_ring r (:X option)) (poly_const r) z
           (mn:(X->num)->A)` THEN
  SUBGOAL_THEN `ring_polynomial r (ff:(X option->num)->A)` ASSUME_TAC THENL
   [EXPAND_TAC "ff" THEN REWRITE_TAC[GSYM ABC_DECODER_OPTION_IN_POLY_UNIV;
       POLY_EXTEND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_witt_deg r (abc_decoder_option_elim (&1) w) (abc_witt_weight w n)
                 (ff:(X option->num)->A)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ff" THEN MATCH_MP_TAC ABC_DECODER_OPTION_SUBST_DEG THEN
    MAP_EVERY EXISTS_TAC [`S:X->bool`; `w:X->real`] THEN
    ASM_SMT_TAC[ABC_WITT_DEG_MONOMIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:X->real`; `abc_witt_weight (w:X->real) n`;
                 `ff:(X option->num)->A`; `m:X->num`; `ring_1 (r:A ring)`;
                 `ring_0 (r:A ring)`] ABC_DECODER_OPTION_LEADING) THEN
  ASM_REWRITE_TAC[RING_0; RING_1; GSYM poly_0; GSYM poly_1] THEN
  EXPAND_TAC "ff" THEN
  MP_TAC(ISPECL [`r:A ring`; `S:X->bool`; `z:X->(X option->num)->A`;
                 `poly_1 r:(X->num)->A`; `mn:(X->num)->A`]
                ABC_DECODER_PARAMETER_EVAL_EXTEND) THEN
  MP_TAC(ISPECL [`r:A ring`; `S:X->bool`; `z:X->(X option->num)->A`;
                 `poly_0 r:(X->num)->A`; `mn:(X->num)->A`]
                ABC_DECODER_PARAMETER_EVAL_EXTEND) THEN
  ASM_REWRITE_TAC[ABC_DECODER_OPTION_IN_POLY_UNIV; RING_POLYNOMIAL_0;
      RING_POLYNOMIAL_1] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `poly_extend (r,poly_ring r (:X)) (poly_const r)
      (\i. poly_extend (r,poly_ring r (:X)) (poly_const r)
             (abc_decoder_option_elim (poly_0 r) (poly_var r))
             ((z:X->(X option->num)->A) i)) mn = mn /\
    poly_extend (r,poly_ring r (:X)) (poly_const r)
      (\i. poly_extend (r,poly_ring r (:X)) (poly_const r)
             (abc_decoder_option_elim (poly_1 r) (poly_var r)) (z i)) mn =
    poly_extend (r,poly_ring r (:X)) (poly_const r) y mn`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[POLY_EXTEND_EQ; POLY_VAR_UNIV; POLY_EXTEND_ID];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_mv_polynomial_monomial]);;
