(* ========================================================================= *)
(* Lowering the degree by Frobenius (paper, section 7.2). For P > 0,         *)
(* abc_decoder_cartier_top r P keeps the coefficients of a polynomial at the *)
(* exponents h P + (P - 1); when P is a power of the characteristic this     *)
(* commutes with integer translations. abc_decoder_cartier_lower r P t       *)
(* lowers the degree by the factor P while keeping the value at the anchor   *)
(* t, with control of the Taylor coefficients, as needed to interpolate on   *)
(* an elementary line.                                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Univariate polynomials over a ring r:A ring are those of                *)
(*   Library/ringtheory.ml in the variable set (:1): f:(1->num)->A in        *)
(*   ring_carrier(poly_ring r (:1)). The coefficient of X^h is f applied to  *)
(*   the constant function with value h; the degree is poly_deg r;           *)
(*   evaluation is poly_eval r; X, the constant a, products, powers are      *)
(*   poly_var r one, poly_const r a, poly_mul r, poly_pow r. The polynomial  *)
(*   f(X + a) is poly_taylor_shift r a f of Library/poly_root_count.ml.      *)
(* - abc_decoder_cartier_top is defined by its coefficients                  *)
(*   (ABC_DECODER_CARTIER_TOP_COEFF_ALT); it is 0 for P = 0.                 *)
(* - The characteristic is given by ring_char r = p with prime p; the        *)
(*   integers in r are ring_of_int r t.                                      *)
(* - ABC_DECODER_CARTIER_TAYLOR_COEFF_LOWER_MEM: B is a submodule of the     *)
(*   free module free_module r V over a FINITE set V (its elements are the   *)
(*   vectors of rvector r V, extensional on V); the coefficient vectors are  *)
(*   the RESTRICTION to V of the coefficient functions.                      *)
(* - The typing of elements is explicit: t in the carrier and f, f v         *)
(*   polynomials over r.                                                     *)
(* Priority: num (degrees and exponents).                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 35 of the 37 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/ringtheory.ml";;
needs "Library/poly_root_count.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The segment on the exponents h P + (P - 1).                               *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_cartier_top = new_definition
 `abc_decoder_cartier_top (r:A ring) (P:num) (f:(1->num)->A) =
        \m:1->num. if P = 0 then ring_0 r
                   else f (\u:1. m u * P + (P - 1))`;;

(* ------------------------------------------------------------------------- *)
(* Degree reduction around the anchor t.                                     *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_cartier_lower = new_definition
 `abc_decoder_cartier_lower (r:A ring) (P:num) (t:A) (f:(1->num)->A) =
        abc_decoder_cartier_top r P
          (poly_mul r
             (poly_pow r (poly_sub r (poly_var r one) (poly_const r t))
                       (P - 1))
             f)`;;

let ABC_DECODER_CARTIER_DEG_XC_POW = prove
 (`!(r:A ring) t n.
        t IN ring_carrier r
        ==> poly_deg r (poly_pow r (poly_sub r (poly_var r one) (poly_const r
            t)) n)
            <= n`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS
   `n * poly_deg r (poly_sub r (poly_var r one) (poly_const (r:A ring) t))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[POLY_DEG_POW_LE; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
     RING_POLYNOMIAL_CONST];
    GEN_REWRITE_TAC RAND_CONV [ARITH_RULE `n = n * 1`] THEN
    ASM_SMT_TAC[LE_MULT_LCANCEL; POLY_DEG_SUB_LE; RING_POLYNOMIAL_VAR;
      RING_POLYNOMIAL_CONST; POLY_DEG_VAR; POLY_DEG_CONST]]);;

let ABC_DECODER_CARTIER_NAT_DEGREE_LOWER_LE = prove
 (`!(r:A ring) P t f d.
        0 < P /\ t IN ring_carrier r /\
        f IN ring_carrier(poly_ring r (:1)) /\ poly_deg r f <= d * P
        ==> poly_deg r (abc_decoder_cartier_lower r P t f) <= d`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `g = poly_mul r (poly_pow r (poly_sub r (poly_var r one)
                     (poly_const r t)) (P - 1)) (f:(1->num)->A)` THEN
  SUBGOAL_THEN `ring_polynomial (r:A ring) (g:(1->num)->A)` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN MATCH_MP_TAC RING_POLYNOMIAL_MUL THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
       RING_POLYNOMIAL_CONST];
      RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING_CLAUSES; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg (r:A ring) (g:(1->num)->A) <= (P - 1) + d * P`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_MUL_LE o lhand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_SUB;
         RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST];
        RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING_CLAUSES; IN_ELIM_THM]) THEN
        ASM_REWRITE_TAC[]];
      ASM_SMT_TAC[ABC_DECODER_CARTIER_DEG_XC_POW]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[abc_decoder_cartier_lower] THEN
  MATCH_MP_TAC POLY_DEG_LE_COEFF THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_powerseries; abc_decoder_cartier_top] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ring_polynomial; ring_powerseries];
      ASM_MESON_TAC[INFINITE; FINITE_SUBSET; FINITE_SING; SUBSET; IN_SING;
        one]];
    ALL_TAC] THEN
  X_GEN_TAC `h:num` THEN ASM_SIMP_TAC[coeff; abc_decoder_cartier_top;
    ARITH_RULE `0 < P ==> ~(P = 0)`] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_LE] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `g:(1->num)->A`;
                 `poly_deg (r:A ring) (g:(1->num)->A)`]
    POLY_DEG_LE_COEFF_EQ) THEN
  ASM_REWRITE_TAC[LE_REFL; coeff] THEN
  DISCH_THEN(MP_TAC o SPEC `h * P + (P - 1)`) THEN
  MATCH_MP_TAC(TAUT `~q ==> (~p ==> q) ==> p`) THEN REWRITE_TAC[NOT_LE] THEN
  SUBGOAL_THEN `(d + 1) * P <= h * P` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let ABC_DECODER_CARTIER_TOP_COEFF_ALT = prove
 (`!(r:A ring) P f h.
        coeff h (abc_decoder_cartier_top r P f) =
        if P = 0 then ring_0 r else coeff (h * P + (P - 1)) f`,
  REWRITE_TAC[COEFF; abc_decoder_cartier_top]);;

let ABC_DECODER_CARTIER_TOP_COEFF = prove
 (`!(r:A ring) P f h.
        0 < P
        ==> coeff h (abc_decoder_cartier_top r P f) =
            coeff (h * P + (P - 1)) f`,
  SIMP_TAC[ABC_DECODER_CARTIER_TOP_COEFF_ALT; ARITH_RULE `0 < P ==> ~(P =
      0)`]);;

let ABC_DECODER_CARTIER_TOP_POWERSERIES = prove
 (`!(r:A ring) P f.
        ring_powerseries r f
        ==> ring_powerseries r (abc_decoder_cartier_top r P f)`,
  ASM_SMT_TAC[RING_POWERSERIES_COEFF; ABC_DECODER_CARTIER_TOP_COEFF_ALT;
    RING_0]);;

let ABC_DECODER_CARTIER_TOP_POLYNOMIAL = prove
 (`!(r:A ring) P f.
        ring_polynomial r f
        ==> ring_polynomial r (abc_decoder_cartier_top r P f)`,
  REWRITE_TAC[RING_POLYNOMIAL_COEFF; ABC_DECODER_CARTIER_TOP_COEFF_ALT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `P = 0` THEN
  ASM_REWRITE_TAC[RING_0; EMPTY_GSPEC; FINITE_EMPTY] THEN
  MP_TAC(ISPECL [`\d. d * P + (P - 1)`;
                 `{d | ~(coeff d (f:(1->num)->A) = ring_0 r)}`]
         FINITE_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; EQ_ADD_RCANCEL; EQ_MULT_RCANCEL]);;

let ABC_DECODER_CARTIER_TOP_ADD = prove
 (`!(r:A ring) P f g.
        abc_decoder_cartier_top r P (poly_add r f g) =
        poly_add r (abc_decoder_cartier_top r P f)
                   (abc_decoder_cartier_top r P g)`,
  REWRITE_TAC[FUN_EQ_THM; abc_decoder_cartier_top; poly_add] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN SIMP_TAC[RING_ADD_LZERO; RING_0]);;

let ABC_DECODER_CARTIER_TOP_RMUL_CONST = prove
 (`!(r:A ring) P f c.
        0 < P /\ c IN ring_carrier r /\ ring_powerseries r f
        ==> abc_decoder_cartier_top r P (poly_mul r f (poly_const r c)) =
            poly_mul r (abc_decoder_cartier_top r P f) (poly_const r c)`,
  ASM_SMT_TAC[FUN_EQ_COEFF; ABC_DECODER_CARTIER_TOP_COEFF; COEFF_POLY_RMUL;
    ABC_DECODER_CARTIER_TOP_POWERSERIES]);;

let ABC_DECODER_CARTIER_TOP_MUL_XPOW = prove
 (`!(r:A ring) P f.
        0 < P /\ ring_powerseries r f
        ==> abc_decoder_cartier_top r P
              (poly_mul r f (poly_pow r (poly_var r one) P)) =
            poly_mul r (abc_decoder_cartier_top r P f) (poly_var r one)`,
  ASM_SMT_TAC[FUN_EQ_COEFF; COEFF_POLY_MUL_VAR;
    ABC_DECODER_CARTIER_TOP_POWERSERIES; ABC_DECODER_CARTIER_TOP_COEFF;
      COEFF_POLY_MUL_VARPOW]);;

let ABC_DECODER_CARTIER_IN_POLY1 = prove
 (`!(r:A ring) p.
        p IN ring_carrier(poly_ring r (:1)) <=> ring_polynomial r p`,
  REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]);;

let ABC_DECODER_CARTIER_TOP_0 = prove
 (`!(r:A ring) P. abc_decoder_cartier_top r P (poly_0 r) = poly_0 r`,
  REWRITE_TAC[abc_decoder_cartier_top; poly_0; poly_const;
              COND_ID]);;

let ABC_DECODER_CARTIER_COEFF_MUL_XC = prove
 (`!(r:A ring) x q d.
        x IN ring_carrier r /\ ring_powerseries r q
        ==> coeff d (poly_mul r (poly_add r (poly_var r one) (poly_const r x))
                       q) =
            ring_add r (if d = 0 then ring_0 r else coeff (d - 1) q)
                       (ring_mul r (coeff d q) x)`,
  ASM_SMT_TAC[POLY_MUL_SYM; RING_POWERSERIES_ADD; RING_POWERSERIES_VAR;
    RING_POWERSERIES_CONST; POLY_ADD_LDISTRIB; COEFF_POLY_ADD;
    COEFF_POLY_MUL_VAR; COEFF_POLY_RMUL]);;

let ABC_DECODER_CARTIER_XC_POW_COEFF = prove
 (`!(r:A ring) x n.
        x IN ring_carrier r
        ==> coeff n (poly_pow r (poly_add r (poly_var r one)
                                            (poly_const r x)) n) = ring_1 r /\
            !d. n < d
                ==> coeff d (poly_pow r (poly_add r (poly_var r one)
                                                     (poly_const r x)) n) =
                    ring_0 r`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THENL
   [SIMP_TAC[POLY_POW; COEFF_POLY_1; ARITH_RULE `0 < d ==> ~(d = 0)`];
    ALL_TAC] THEN
  ASM_SMT_TAC[POLY_POW; ABC_DECODER_CARTIER_COEFF_MUL_XC; RING_POWERSERIES_POW;
    RING_POWERSERIES_ADD; RING_POWERSERIES_VAR; RING_POWERSERIES_CONST;
      SUC_SUB1; RING_MUL_LZERO; RING_ADD_RZERO; RING_1; RING_0]);;

let ABC_DECODER_CARTIER_TAYLOR_HOM = prove
 (`!(r:A ring) a p q n.
        a IN ring_carrier r /\
        p IN ring_carrier(poly_ring r (:1)) /\
        q IN ring_carrier(poly_ring r (:1))
        ==> poly_taylor_shift r a (poly_add r p q) =
            poly_add r (poly_taylor_shift r a p) (poly_taylor_shift r a q) /\
            poly_taylor_shift r a (poly_sub r p q) =
            poly_sub r (poly_taylor_shift r a p) (poly_taylor_shift r a q) /\
            poly_taylor_shift r a (poly_mul r p q) =
            poly_mul r (poly_taylor_shift r a p) (poly_taylor_shift r a q) /\
            poly_taylor_shift r a (poly_pow r p n) =
            poly_pow r (poly_taylor_shift r a p) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    MP_TAC(SPECL [`p:(1->num)->A`; `q:(1->num)->A`]
      (MATCH_MP RING_HOMOMORPHISM_ADD th)) THEN
    MP_TAC(SPECL [`p:(1->num)->A`; `q:(1->num)->A`]
      (MATCH_MP RING_HOMOMORPHISM_SUB th)) THEN
    MP_TAC(SPECL [`p:(1->num)->A`; `q:(1->num)->A`]
      (MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
    MP_TAC(SPECL [`p:(1->num)->A`; `n:num`]
      (MATCH_MP RING_HOMOMORPHISM_POW th))) THEN
  ASM_SMT_TAC[POLY_RING_CLAUSES]);;

let ABC_DECODER_CARTIER_MONO_SPLIT = prove
 (`!(r:A ring) c d P.
        c IN ring_carrier r
        ==> poly_mul r (poly_const r c)
                       (poly_pow r (poly_var r one) (P + d)) =
            poly_mul r (poly_mul r (poly_const r c)
                                   (poly_pow r (poly_var r one) d))
                       (poly_pow r (poly_var r one) P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_pow r (poly_var r one) (P + d):(1->num)->A =
    poly_mul r (poly_pow r (poly_var r one) d)
               (poly_pow r (poly_var r one) P)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[ADD_SYM; POLY_POW_ALT; RING_POW_ADD; POLY_VAR_UNIV;
     POLY_RING_CLAUSES];
    ASM_SMT_TAC[POLY_MUL_ASSOC; RING_POWERSERIES_CONST; RING_POWERSERIES_POW;
      RING_POWERSERIES_VAR]]);;

let ABC_DECODER_CARTIER_TAYLOR_ADD = prove
 (`!(r:A ring) a p q.
        a IN ring_carrier r /\
        p IN ring_carrier(poly_ring r (:1)) /\
        q IN ring_carrier(poly_ring r (:1))
        ==> poly_taylor_shift r a (poly_add r p q) =
            poly_add r (poly_taylor_shift r a p) (poly_taylor_shift r a q)`,
  MESON_TAC[ABC_DECODER_CARTIER_TAYLOR_HOM]);;

let ABC_DECODER_CARTIER_TAYLOR_MUL = prove
 (`!(r:A ring) a p q.
        a IN ring_carrier r /\
        p IN ring_carrier(poly_ring r (:1)) /\
        q IN ring_carrier(poly_ring r (:1))
        ==> poly_taylor_shift r a (poly_mul r p q) =
            poly_mul r (poly_taylor_shift r a p) (poly_taylor_shift r a q)`,
  MESON_TAC[ABC_DECODER_CARTIER_TAYLOR_HOM]);;

let ABC_DECODER_CARTIER_TAYLOR_POW = prove
 (`!(r:A ring) a p n.
        a IN ring_carrier r /\
        p IN ring_carrier(poly_ring r (:1))
        ==> poly_taylor_shift r a (poly_pow r p n) =
            poly_pow r (poly_taylor_shift r a p) n`,
  MESON_TAC[ABC_DECODER_CARTIER_TAYLOR_HOM]);;

let ABC_DECODER_CARTIER_TAYLOR_POLY = prove
 (`!(r:A ring) a p. ring_polynomial r (poly_taylor_shift r a p)`,
  REWRITE_TAC[GSYM ABC_DECODER_CARTIER_IN_POLY1;
      POLY_TAYLOR_SHIFT_IN_CARRIER]);;

let ABC_DECODER_CARTIER_ARITH1 = prove
 (`!P h n. 0 < P /\ n < P ==> (h * P + P - 1 = n <=> h = 0 /\ n = P - 1)`,
  ASM_SMT_TAC[]);;

let ABC_DECODER_CARTIER_ARITH2 = prove
 (`!P h n. 0 < P /\ n < P ==> (n < h * P + P - 1 <=> ~(h = 0 /\ n = P - 1))`,
  ASM_SMT_TAC[]);;

let ABC_DECODER_CARTIER_XC_POW_TOPCOEFF = prove
 (`!(r:A ring) x P n h.
        x IN ring_carrier r /\ 0 < P /\ n < P
        ==> coeff (h * P + P - 1)
              (poly_pow r (poly_add r (poly_var r one) (poly_const r x)) n) =
            if h = 0 /\ n = P - 1 then ring_1 r else ring_0 r`,
  ASM_SMT_TAC[MULT_CLAUSES; ADD_CLAUSES; ABC_DECODER_CARTIER_XC_POW_COEFF;
    ABC_DECODER_CARTIER_ARITH2]);;

let ABC_DECODER_CARTIER_TOP_TAYLOR_STEP = prove
 (`!(r:A ring) P x y m.
        0 < P /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        poly_pow r (poly_add r (poly_var r one) (poly_const r x)) P =
        poly_add r (poly_pow r (poly_var r one) P) (poly_const r y) /\
        ring_polynomial r m /\
        abc_decoder_cartier_top r P (poly_taylor_shift r x m) =
        poly_taylor_shift r y (abc_decoder_cartier_top r P m)
        ==> abc_decoder_cartier_top r P
              (poly_taylor_shift r x
                 (poly_mul r m (poly_pow r (poly_var r one) P))) =
            poly_taylor_shift r y
              (abc_decoder_cartier_top r P
                 (poly_mul r m (poly_pow r (poly_var r one) P)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_CARTIER_TAYLOR_MUL; ABC_DECODER_CARTIER_TAYLOR_POW;
    ABC_DECODER_CARTIER_IN_POLY1; RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
    POLY_TAYLOR_SHIFT_VAR; POLY_ADD_LDISTRIB; RING_POWERSERIES_CONST;
    RING_POLYNOMIAL_IMP_POWERSERIES; ABC_DECODER_CARTIER_TAYLOR_POLY;
    ABC_DECODER_CARTIER_TOP_ADD; ABC_DECODER_CARTIER_TOP_MUL_XPOW;
    ABC_DECODER_CARTIER_TOP_RMUL_CONST] THEN
  ASM_SMT_TAC[ABC_DECODER_CARTIER_TAYLOR_MUL; ABC_DECODER_CARTIER_IN_POLY1;
    ABC_DECODER_CARTIER_TOP_POLYNOMIAL; RING_POLYNOMIAL_VAR;
    POLY_TAYLOR_SHIFT_VAR; POLY_ADD_LDISTRIB; RING_POWERSERIES_CONST;
      RING_POLYNOMIAL_IMP_POWERSERIES;
    ABC_DECODER_CARTIER_TAYLOR_POLY]);;

let ABC_DECODER_CARTIER_TOP_TAYLOR_MONO = prove
 (`!(r:A ring) P x y.
        0 < P /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        poly_pow r (poly_add r (poly_var r one) (poly_const r x)) P =
        poly_add r (poly_pow r (poly_var r one) P) (poly_const r y)
        ==> !n c. c IN ring_carrier r
                  ==> abc_decoder_cartier_top r P
                        (poly_taylor_shift r x
                          (poly_mul r (poly_const r c)
                                      (poly_pow r (poly_var r one) n))) =
                      poly_taylor_shift r y
                        (abc_decoder_cartier_top r P
                          (poly_mul r (poly_const r c)
                                      (poly_pow r (poly_var r one) n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_CASES_TAC `n < P` THENL
   [ALL_TAC;
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
      REWRITE_RULE[NOT_LT; LE_EXISTS]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:num`) THEN
    ASM_SMT_TAC[ABC_DECODER_CARTIER_MONO_SPLIT;
      ABC_DECODER_CARTIER_TOP_TAYLOR_STEP; RING_POLYNOMIAL_MUL;
      RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR]] THEN
  SUBGOAL_THEN
   `?e. e IN ring_carrier r /\
        !h. ring_mul r c (if h = 0 /\ n = P - 1 then ring_1 r else ring_0 r) =
            if h = 0 then e else ring_0 (r:A ring)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `if n = P - 1 then c else ring_0 (r:A ring)` THEN
    ASM_SMT_TAC[RING_0; RING_MUL_RID; RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_decoder_cartier_top r P
      (poly_mul r (poly_const r c) (poly_pow r (poly_var r one) n)) =
    poly_const r e:(1->num)->A`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_COEFF; ABC_DECODER_CARTIER_TOP_COEFF; COEFF_POLY_LMUL;
     COEFF_POLY_CONST; COEFF_POLY_VARPOW; RING_POWERSERIES_POW;
     RING_POWERSERIES_VAR; ABC_DECODER_CARTIER_ARITH1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_TAYLOR_SHIFT_CONST; ABC_DECODER_CARTIER_TAYLOR_MUL;
    ABC_DECODER_CARTIER_TAYLOR_POW; ABC_DECODER_CARTIER_IN_POLY1;
    RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
    POLY_TAYLOR_SHIFT_VAR; GSYM FUN_EQ_COEFF; ABC_DECODER_CARTIER_TOP_COEFF;
    COEFF_POLY_LMUL; COEFF_POLY_CONST; RING_POWERSERIES_POW;
    RING_POWERSERIES_VAR; RING_POWERSERIES_ADD; RING_POWERSERIES_CONST;
    ABC_DECODER_CARTIER_XC_POW_TOPCOEFF]);;

let ABC_DECODER_CARTIER_TOP_TAYLOR = prove
 (`!(r:A ring) P x y f.
        0 < P /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        poly_pow r (poly_add r (poly_var r one) (poly_const r x)) P =
        poly_add r (poly_pow r (poly_var r one) P) (poly_const r y) /\
        f IN ring_carrier(poly_ring r (:1))
        ==> abc_decoder_cartier_top r P (poly_taylor_shift r x f) =
            poly_taylor_shift r y (abc_decoder_cartier_top r P f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n g. g IN ring_carrier(poly_ring r (:1)) /\
          (!d. n <= d ==> coeff d g = ring_0 r)
          ==> abc_decoder_cartier_top r P (poly_taylor_shift r x g) =
              poly_taylor_shift (r:A ring) y
                (abc_decoder_cartier_top r P (g:(1->num)->A))`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPECL [`poly_deg r (f:(1->num)->A) + 1`;
                               `f:(1->num)->A`]) THEN
    ASM_SMT_TAC[COEFF_NONZERO_LE_DEG; ABC_DECODER_CARTIER_IN_POLY1]] THEN
  INDUCT_TAC THEN X_GEN_TAC `g:(1->num)->A` THEN STRIP_TAC THENL
   [SUBGOAL_THEN `g = poly_0 (r:A ring):(1->num)->A` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM FUN_EQ_COEFF; COEFF_POLY_0] THEN
      ASM_MESON_TAC[LE_0];
      ASM_SMT_TAC[ABC_DECODER_CARTIER_TOP_0; poly_0; POLY_TAYLOR_SHIFT_CONST;
        RING_0]];
    ALL_TAC] THEN
  ABBREV_TAC `c = coeff n (g:(1->num)->A)` THEN
  ABBREV_TAC
   `m = poly_mul r (poly_const r c)
                   (poly_pow r (poly_var r one) n):(1->num)->A` THEN
  ABBREV_TAC `g' = poly_sub r g (m:(1->num)->A)` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ABC_DECODER_CARTIER_IN_POLY1]) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[COEFF_IN_CARRIER_ALT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial r (m:(1->num)->A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_POW;
     RING_POLYNOMIAL_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial r (g':(1->num)->A)` ASSUME_TAC THENL
   [EXPAND_TAC "g'" THEN ASM_SIMP_TAC[RING_POLYNOMIAL_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `g = poly_add r g' (m:(1->num)->A)` SUBST1_TAC THENL
   [EXPAND_TAC "g'" THEN REWRITE_TAC[FUN_EQ_THM; poly_add; poly_sub] THEN
    X_GEN_TAC `u:1->num` THEN CONV_TAC SYM_CONV THEN
    W(MATCH_MP_TAC o RING_RULE o snd) THEN
    ASM_SMT_TAC[ring_polynomial; ring_powerseries];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_decoder_cartier_top r P (poly_taylor_shift r x g') =
    poly_taylor_shift r y (abc_decoder_cartier_top r P (g':(1->num)->A))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["g'"; "m"] THEN
    ASM_SIMP_TAC[COEFF_POLY_SUB; COEFF_POLY_LMUL; COEFF_POLY_VARPOW;
                 RING_POWERSERIES_POW; RING_POWERSERIES_VAR] THEN
    ASM_SMT_TAC[RING_MUL_RID; RING_SUB_REFL; RING_MUL_RZERO; RING_0];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_DECODER_CARTIER_TOP_TAYLOR_MONO;
    ABC_DECODER_CARTIER_TAYLOR_ADD; ABC_DECODER_CARTIER_IN_POLY1;
    ABC_DECODER_CARTIER_TOP_ADD; ABC_DECODER_CARTIER_TOP_POLYNOMIAL]);;

let ABC_DECODER_CARTIER_FROB_INT = prove
 (`!(r:A ring) p s z.
        prime p /\ ring_char r = p
        ==> ring_pow r (ring_of_int r z) (p EXP s) = ring_of_int r z`,
  ASM_SMT_TAC[RING_ENDOMORPHISM_FROBENIUS_ITERATE; ring_endomorphism;
    RING_HOMOMORPHISM_RING_OF_INT]);;

let ABC_DECODER_CARTIER_FROB_POLY = prove
 (`!(r:A ring) p s t.
        prime p /\ ring_char r = p /\ t IN ring_carrier r
        ==> poly_pow r (poly_add r (poly_var r one) (poly_const r t))
                       (p EXP s) =
            poly_add r (poly_pow r (poly_var r one) (p EXP s))
                       (poly_const r (ring_pow r t (p EXP s)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`; `s:num`;
                 `poly_var r one:(1->num)->A`;
                 `poly_const r t:(1->num)->A`] FROBENIUS_ADD_POWER) THEN
  ASM_REWRITE_TAC[RING_CHAR_POLY_RING; POLY_VAR_UNIV; POLY_CONST;
                  CONJUNCT2 POLY_RING_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_CONST;
    RING_HOMOMORPHISM_POW; POLY_RING_CLAUSES]);;

let ABC_DECODER_CARTIER_EVAL_COEFF0 = prove
 (`!(r:A ring) a p.
        a IN ring_carrier r /\ p IN ring_carrier(poly_ring r (:1))
        ==> poly_eval r p a = coeff 0 (poly_taylor_shift r a p)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[GSYM POLY_EVAL_AT_0; POLY_TAYLOR_SHIFT_IN_CARRIER] THEN
  MP_TAC(ISPECL
   [`\q. poly_eval (r:A ring) q a`;
    `(\q. poly_eval (r:A ring) q (ring_0 r)) o poly_taylor_shift r a`;
    `r:A ring`; `(:1)`; `r:A ring`]
   RING_HOMOMORPHISMS_EQ_FROM_POLY_RING) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EVAL];
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT;
      RING_HOMOMORPHISM_POLY_EVAL; RING_0];
    ASM_SIMP_TAC[POLY_EVAL_CONST; POLY_TAYLOR_SHIFT_CONST];
    ASM_SMT_TAC[FORALL_ONE_THM; POLY_EVAL_VAR; POLY_TAYLOR_SHIFT_VAR;
      POLY_EVAL_ADD; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
      POLY_EVAL_CONST; RING_0; RING_ADD_LZERO]]);;

let ABC_DECODER_CARTIER_LOWER_IN_CARRIER = prove
 (`!(r:A ring) P t f.
        t IN ring_carrier r /\ f IN ring_carrier(poly_ring r (:1))
        ==> abc_decoder_cartier_lower r P t f IN
            ring_carrier(poly_ring r (:1))`,
  REWRITE_TAC[abc_decoder_cartier_lower; ABC_DECODER_CARTIER_IN_POLY1] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_DECODER_CARTIER_TOP_POLYNOMIAL THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_POW; RING_POLYNOMIAL_SUB;
               RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST]);;

let ABC_DECODER_CARTIER_SUBMODULE_GROUP_SUM_SMUL = prove
 (`!(r:A ring) G (e:A->B->B) n (s:K->bool) u y.
        submodule r (G,e) n /\
        (!k. k IN s ==> u k IN ring_carrier r /\ y k IN n)
        ==> group_sum G s (\k. e (u k) (y k)) IN n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[submodule; subgroup_of] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:B. x IN n`; `G:B group`; `s:K->bool`;
    `\k:K. (e:A->B->B) (u k) (y k)`] GROUP_SUM_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let ABC_DECODER_CARTIER_TAYLOR_COEFF_LOWER_GEN = prove
 (`!(r:A ring) P (V:K->bool) t a h B f.
        0 < P /\ FINITE V /\ t IN ring_carrier r /\ a IN ring_carrier r /\
        poly_pow r (poly_add r (poly_var r one) (poly_const r a)) P =
        poly_add r (poly_pow r (poly_var r one) P) (poly_const r a) /\
        submodule r (free_module r V) B /\
        (!v. v IN V ==> f v IN ring_carrier(poly_ring r (:1))) /\
        (!d. d < (h + 1) * P
             ==> RESTRICTION V
                   (\v. coeff d (poly_taylor_shift r a (f v))) IN B)
        ==> RESTRICTION V
              (\v. coeff h (poly_taylor_shift r a
                     (abc_decoder_cartier_lower r P t (f v)))) IN B`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `l = poly_pow r (poly_sub r (poly_var r one) (poly_const r t))
                   (P - 1):(1->num)->A` THEN
  SUBGOAL_THEN `ring_polynomial r (l:(1->num)->A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
     RING_POLYNOMIAL_CONST];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ABC_DECODER_CARTIER_IN_POLY1]) THEN
  SUBGOAL_THEN
   `!v. v IN V
        ==> coeff h (poly_taylor_shift r a
                       (abc_decoder_cartier_lower r P t (f v))) =
            ring_sum r (0..h * P + P - 1)
              (\i. ring_mul r (coeff i (poly_taylor_shift r a l))
                     (coeff ((h * P + P - 1) - i)
                        (poly_taylor_shift r a ((f:K->(1->num)->A) v))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:K` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[abc_decoder_cartier_lower] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:num`; `a:A`; `a:A`;
      `poly_mul r l ((f:K->(1->num)->A) v)`] ABC_DECODER_CARTIER_TOP_TAYLOR)
          THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ABC_DECODER_CARTIER_IN_POLY1; RING_POLYNOMIAL_MUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[ABC_DECODER_CARTIER_TOP_COEFF;
        ABC_DECODER_CARTIER_TAYLOR_MUL; ABC_DECODER_CARTIER_IN_POLY1;
            COEFF_POLY_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION V
      (\v. coeff h (poly_taylor_shift r a
                     (abc_decoder_cartier_lower r P t (f v)))) =
    group_sum (FST(free_module r V)) (0..h * P + P - 1)
      (\i. SND(free_module r V) (coeff i (poly_taylor_shift r a l))
             (RESTRICTION V
                (\v. coeff ((h * P + P - 1) - i)
                       (poly_taylor_shift r a ((f:K->(1->num)->A) v)))))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`FST(free_module (r:A ring) (V:K->bool))`;
        `0..h * P + P - 1`;
        `\i. SND(free_module r V) (coeff i (poly_taylor_shift r a l))
               (RESTRICTION V
                  (\v. coeff ((h * P + P - 1) - i)
                     (poly_taylor_shift r a ((f:K->(1->num)->A) v))))`]
        GROUP_SUM) THEN
      SIMP_TAC[CONJUNCT1 FREE_MODULE; IN_ELIM_THM; IN];
      ALL_TAC] THEN
    X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) FREE_MODULE_GROUP_SUM_APPLY o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `i:num` THEN
      DISCH_TAC THEN REWRITE_TAC[CONJUNCT2 FREE_MODULE] THEN
      ASM_SMT_TAC[RESTRICTION_IN_FREE_MODULE; RESTRICTION; RING_MUL;
        COEFF_IN_CARRIER_ALT; ABC_DECODER_CARTIER_TAYLOR_POLY];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[FREE_MODULE; RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(free_module (r:A ring) (V:K->bool))`;
    `SND(free_module (r:A ring) (V:K->bool))`; `B:(K->A)->bool`;
    `0..h * P + P - 1`; `\i. coeff i (poly_taylor_shift r a (l:(1->num)->A))`;
    `\i. RESTRICTION V
           (\v. coeff ((h * P + P - 1) - i)
                  (poly_taylor_shift r a ((f:K->(1->num)->A) v)))`]
   ABC_DECODER_CARTIER_SUBMODULE_GROUP_SUM_SMUL) THEN
  ASM_SMT_TAC[COEFF_IN_CARRIER_ALT; ABC_DECODER_CARTIER_TAYLOR_POLY]);;

let ABC_DECODER_CARTIER_EVAL_LOWER = prove
 (`!(r:A ring) p s t f.
        prime p /\ ring_char r = p /\ f IN ring_carrier(poly_ring r (:1))
        ==> poly_eval r
              (abc_decoder_cartier_lower r (p EXP s) (ring_of_int r t) f)
              (ring_of_int r t) =
            poly_eval r f (ring_of_int r t)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `a = ring_of_int (r:A ring) t` THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `0 < p EXP s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_LT_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_DECODER_CARTIER_EVAL_COEFF0;
    ABC_DECODER_CARTIER_LOWER_IN_CARRIER; abc_decoder_cartier_lower] THEN
  MP_TAC(ISPECL [`r:A ring`; `p EXP s`; `a:A`; `a:A`;
    `poly_mul r (poly_pow r (poly_sub r (poly_var r one) (poly_const r a))
       (p EXP s - 1)) (f:(1->num)->A)`] ABC_DECODER_CARTIER_TOP_TAYLOR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_CARTIER_IN_POLY1; RING_POLYNOMIAL_MUL;
      RING_POLYNOMIAL_POW; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
      RING_POLYNOMIAL_CONST; ABC_DECODER_CARTIER_FROB_POLY;
      ABC_DECODER_CARTIER_FROB_INT];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[ABC_DECODER_CARTIER_TOP_COEFF; MULT_CLAUSES; ADD_CLAUSES] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ABC_DECODER_CARTIER_IN_POLY1]) THEN
  ASM_SIMP_TAC[ABC_DECODER_CARTIER_TAYLOR_MUL; ABC_DECODER_CARTIER_TAYLOR_POW;
    ABC_DECODER_CARTIER_IN_POLY1; RING_POLYNOMIAL_POW; RING_POLYNOMIAL_SUB;
    RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST; POLY_TAYLOR_SHIFT_X_MINUS_A;
    COEFF_POLY_VARPOW_MUL; RING_POLYNOMIAL_IMP_POWERSERIES;
    ABC_DECODER_CARTIER_TAYLOR_POLY; LT_REFL; SUB_REFL]);;

(* Control on the Taylor coefficients after lowering, for vector-valued      *)
(* polynomials given by their coordinate polynomials f v, v in V.            *)

let ABC_DECODER_CARTIER_TAYLOR_COEFF_LOWER_MEM = prove
 (`!(r:A ring) p (V:K->bool) s t x h B f.
        prime p /\ ring_char r = p /\ FINITE V /\ t IN ring_carrier r /\
        submodule r (free_module r V) B /\
        (!v. v IN V ==> f v IN ring_carrier(poly_ring r (:1))) /\
        (!d. d < (h + 1) * p EXP s
             ==> RESTRICTION V
                   (\v. poly_taylor_shift r (ring_of_int r x) (f v)
                          (\u:1. d)) IN B)
        ==> RESTRICTION V
              (\v. poly_taylor_shift r (ring_of_int r x)
                     (abc_decoder_cartier_lower r (p EXP s) t (f v))
                     (\u:1. h)) IN B`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COEFF] THEN
  ASM_SIMP_TAC[ABC_DECODER_CARTIER_TAYLOR_COEFF_LOWER_GEN; RING_OF_INT;
    EXP_LT_0; PRIME_IMP_NZ; ABC_DECODER_CARTIER_FROB_POLY;
    ABC_DECODER_CARTIER_FROB_INT; COEFF]);;
