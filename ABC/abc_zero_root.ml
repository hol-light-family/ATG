(* ========================================================================= *)
(* p-th powers from a frame of derivations (input for the Frobenius root     *)
(* step of the high-index projection). Over a perfect field of               *)
(* characteristic p, a polynomial killed by all partial derivatives is a     *)
(* p-th power (ABC_ZERO_ROOT_OF_PDERIV), and so is a polynomial killed by    *)
(* derivations whose values on the variables frame the tangent space at      *)
(* zero (ABC_ZERO_ROOT_OF_FRAME).                                            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The polynomials are those of poly_ring k vs over a finite variable set  *)
(*   vs:V->bool (vs may be the whole type). A perfect field of               *)
(*   characteristic p is perfect_field k (Library/fieldtheory.ml, which      *)
(*   includes field k) and ring_char k = p, with prime p.                    *)
(* - A derivation is a function d on the carrier of the ring. The predicate  *)
(*   abc_zero_derivation r d says that d maps the carrier of r into itself,  *)
(*   is additive and satisfies the Leibniz rule d(x y) = x d(y) + y d(x):    *)
(*   exactly the hypotheses of the theorems of                               *)
(*   ABC/oai_linear_algebra_determinant_jacobi.ml, so that a user unfolds    *)
(*   it to apply them. Linearity over the base field is the                  *)
(*   separate hypothesis that d kills the constants poly_const k c, stated   *)
(*   where it is used (ABC_ZERO_ROOT_OF_FRAME needs it: a derivation is      *)
(*   determined by its values on the variables only if it kills the          *)
(*   constants). This predicate is shared with ABC/abc_zero_wronskian.ml,    *)
(*   ABC/abc_zero_tangent.ml and ABC/abc_zero_eliminate.ml.                  *)
(* - The partial derivative is powser_pderiv k i f of Library/ringtheory.ml  *)
(*   (defined coefficientwise); the constant coefficient of q is             *)
(*   q monomial_1, the variable X j is poly_var k j.                         *)
(* - The p-th root is a polynomial g in poly_ring k vs with g^p = f.         *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/ringtheory.ml";;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
needs "ABC/abc_vanishing_shear.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Derivations of a ring into itself (shared predicate).                     *)
(* ------------------------------------------------------------------------- *)

let abc_zero_derivation = new_definition
 `abc_zero_derivation (r:A ring) (d:A->A) <=>
        (!x. x IN ring_carrier r ==> d x IN ring_carrier r) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> d(ring_add r x y) = ring_add r (d x) (d y)) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> d(ring_mul r x y) =
                   ring_add r (ring_mul r x (d y)) (ring_mul r y (d x)))`;;

(* ------------------------------------------------------------------------- *)
(* Monomials, their powers and the characteristic (internal lemmas).         *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_ROOT_MONOMIAL_C_IND = prove
 (`!(k:A ring) (n:V->num) a.
        FINITE(monomial_vars n) /\ a IN ring_carrier k
        ==> tr_mv_polynomial_monomial k n a =
            poly_mul k (poly_const k a)
              (\m. if m = n then ring_1 k else ring_0 k)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `m:V->num` THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (ISPECL [`k:A ring`; `(:V)`] TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY) o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POLYNOMIAL; ABC_VANISHING_SHEAR_IND_POLY];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[tr_mv_polynomial_monomial] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO]);;

let ABC_ZERO_ROOT_MONOMIAL_POW = prove
 (`!(k:A ring) s (n:V->num) a e.
        FINITE(monomial_vars n) /\ a IN ring_carrier k
        ==> ring_pow (poly_ring k s) (tr_mv_polynomial_monomial k n a) e =
            tr_mv_polynomial_monomial k (\i. e * n i) (ring_pow k a e)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_ZERO_ROOT_MONOMIAL_C_IND] THEN
  SUBGOAL_THEN `FINITE(monomial_vars(\i:V. e * n i))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `monomial_vars(n:V->num)` THEN
    ASM_REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM; MULT_EQ_0] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_ZERO_ROOT_MONOMIAL_C_IND; RING_POW; POLY_RING_CLAUSES] THEN
  SUBGOAL_THEN
   `poly_pow k (poly_mul k (poly_const k a)
                 (\m. if m = n then ring_1 k else ring_0 k)) e =
    poly_mul k (poly_pow (k:A ring) (poly_const k a) e)
               (poly_pow k (\m:V->num. if m = n then ring_1 k else ring_0
                 k) e)`
   SUBST1_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (k:A ring) (:V)`;
                   `(poly_const (k:A ring) a:(V->num)->A)`;
                   `\m:V->num. if m = n then ring_1 k else ring_0 (k:A ring)`;
                   `e:num`] RING_MUL_POW) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_CONST;
                   ABC_VANISHING_SHEAR_IND_POLY];
      REWRITE_TAC[POLY_RING_CLAUSES]];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_VANISHING_SHEAR_IND_POW; RING_HOMOMORPHISM_POW;
    RING_HOMOMORPHISM_POLY_CONST; POLY_RING_CLAUSES]);;

let ABC_ZERO_ROOT_PDERIV_DIVIDES = prove
 (`!(k:A ring) (vs:V->bool) f m i.
        integral_domain k /\ f IN ring_carrier(poly_ring k vs) /\
        (!i. i IN vs ==> powser_pderiv k i f = ring_0(poly_ring k vs)) /\
        ~(f m = ring_0 k)
        ==> ring_char k divides m i`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(m:V->num) i = 0` THEN ASM_REWRITE_TAC[DIVIDES_0] THEN
  SUBGOAL_THEN `(i:V) IN vs` ASSUME_TAC THENL
   [UNDISCH_TAC `(f:(V->num)->A) IN ring_carrier(poly_ring k vs)` THEN
    REWRITE_TAC[POLY_RING_CLAUSES; poly_vars; SUBSET;
                IN_UNIONS; IN_ELIM_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    EXISTS_TAC `monomial_vars(m:V->num)` THEN
    REWRITE_TAC[monomial_vars; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `monomial_div m (monomial_var (i:V))` o
    C MATCH_MP (ASSUME `(i:V) IN vs`)) THEN
  REWRITE_TAC[powser_pderiv; POLY_RING_CLAUSES; poly_0; poly_const;
    COND_ID] THEN
  SUBGOAL_THEN
   `(\j. if j = i then monomial_div m (monomial_var i) j + 1
         else monomial_div m (monomial_var (i:V)) j) = (m:V->num) /\
    monomial_div m (monomial_var i) i + 1 = m i`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; monomial_div; monomial_var] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:(V->num)->A) m IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(f:(V->num)->A) IN ring_carrier(poly_ring k vs)` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial;
             ring_powerseries];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM; RING_OF_NUM_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* A polynomial killed by all partial derivatives is a p-th power.           *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_ROOT_OF_PDERIV = prove
 (`!(k:A ring) (vs:V->bool) p f.
        FINITE vs /\ prime p /\ perfect_field k /\ ring_char k = p /\
        f IN ring_carrier(poly_ring k vs) /\
        (!i. i IN vs ==> powser_pderiv k i f = ring_0(poly_ring k vs))
        ==> ?g. g IN ring_carrier(poly_ring k vs) /\
                ring_pow (poly_ring k vs) g p = f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ integral_domain k` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PERFECT_FIELD_IMP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [perfect_field]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `rt:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!m. (f:(V->num)->A) m IN ring_carrier k) /\
    FINITE {m | ~(f m = ring_0 k)} /\
    (!m. ~(f m = ring_0 k) ==> FINITE(monomial_vars m) /\
                               monomial_vars m SUBSET vs)`
   STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(f:(V->num)->A) IN ring_carrier(poly_ring k vs)` THEN
    REWRITE_TAC[POLY_RING_CLAUSES; ring_polynomial;
                ring_powerseries; poly_vars; SUBSET; IN_UNIONS;
                IN_ELIM_THM] THEN
    SMT_TAC[INFINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ~((f:(V->num)->A) m = ring_0 k) ==> (\i. p * m i DIV p) = m`
   ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_ZERO_ROOT_PDERIV_DIVIDES; DIVIDES_DIV_MULT];
    ALL_TAC] THEN
  ABBREV_TAC
   `TT = IMAGE (\m:V->num. \i. m i DIV p) {m | ~((f:(V->num)->A) m = ring_0
     k)}` THEN
  SUBGOAL_THEN `FINITE(TT:(V->num)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "TT" THEN ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n IN TT
        ==> FINITE(monomial_vars n) /\ monomial_vars n SUBSET vs /\
            ~((f:(V->num)->A) (\i. p * n i) = ring_0 k)`
   ASSUME_TAC THENL
   [EXPAND_TAC "TT" THEN REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `monomial_vars(m:V->num)`;
      TRANS_TAC SUBSET_TRANS `monomial_vars(m:V->num)`] THEN
    ASM_SIMP_TAC[monomial_vars; SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[DIV_0];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_sum (poly_ring k vs) TT
      (\n. tr_mv_polynomial_monomial k n
             ((rt:A->A) ((f:(V->num)->A) (\i. p * n i))))` THEN
  REWRITE_TAC[RING_SUM] THEN
  SUBGOAL_THEN `prime(ring_char(k:A ring))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n. tr_mv_polynomial_monomial (k:A ring) n
           ((rt:A->A) ((f:(V->num)->A) (\i. p * n i)))`;
    `TT:(V->num)->bool`]
   (MATCH_MP RING_HOMOMORPHISM_SUM
      (UNDISCH(REWRITE_RULE[ring_endomorphism; RING_CHAR_POLY_RING]
        (ISPEC `poly_ring (k:A ring) (vs:V->bool)`
               RING_ENDOMORPHISM_FROBENIUS))))) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  SUBGOAL_THEN
   `ring_sum (poly_ring k vs) TT
      (\x. ring_pow (poly_ring k vs)
             (tr_mv_polynomial_monomial k x
                ((rt:A->A) ((f:(V->num)->A) (\i. p * x i)))) p) =
    ring_sum (poly_ring k vs) TT
      (\n. tr_mv_polynomial_monomial k (\i. p * n i) (f (\i. p * n i)))`
   SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[ABC_ZERO_ROOT_MONOMIAL_POW];
      ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_COEFF_SUM_APPLY o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) TT
      (\n. if n = (\i. (m:V->num) i DIV p) then (f:(V->num)->A) m
           else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[DIV_MULT];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA] THEN ASM_SMT_TAC[IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Chain rule for derivations and the adjugate (internal lemmas).            *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_ROOT_PDERIV_IN = prove
 (`!(k:A ring) (vs:V->bool) i f.
        f IN ring_carrier(poly_ring k vs)
        ==> powser_pderiv k i f IN ring_carrier(poly_ring k vs)`,
  MATCH_ACCEPT_TAC POLY_PDERIV_IN_CARRIER);;

let ABC_ZERO_ROOT_POLY_OPS = prove
 (`!(k:A ring) (s:V->bool) a b.
        ring_mul (poly_ring k s) a b = poly_mul k a b /\
        ring_add (poly_ring k s) a b = poly_add k a b`,
  REWRITE_TAC[POLY_RING_CLAUSES]);;

let ABC_ZERO_ROOT_CHAIN = prove
 (`!(k:A ring) (vs:V->bool) d.
        FINITE vs /\ abc_zero_derivation (poly_ring k vs) d /\
        (!c. c IN ring_carrier k ==> d (poly_const k c) = ring_0(poly_ring
          k vs))
        ==> !f. f IN ring_carrier(poly_ring k vs)
                ==> d f = ring_sum (poly_ring k vs) vs
                            (\l. ring_mul (poly_ring k vs)
                                   (powser_pderiv k l f) (d (poly_var k l)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_zero_derivation] THEN STRIP_TAC THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[POWSER_PDERIV_CONST; RING_SUM_EQ_0; POLY_RING_CLAUSES;
      RING_MUL_LZERO; POLY_VAR];
    X_GEN_TAC `i:V` THEN DISCH_TAC THEN REWRITE_TAC[POWSER_PDERIV_VAR] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (poly_ring k vs) vs
        (\l:V. if l = i then (d:((V->num)->A)->(V->num)->A) (poly_var k i)
               else ring_0(poly_ring (k:A ring) vs))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUM_DELTA; POLY_VAR]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_SUM_EQ; POLY_RING_CLAUSES; RING_MUL_LID;
      RING_MUL_LZERO; POLY_VAR];
    ASM_SMT_TAC[RING_SUM_ADD; RING_MUL; ABC_ZERO_ROOT_PDERIV_IN; RING_SUM_EQ;
      ABC_ZERO_ROOT_POLY_OPS; POWSER_PDERIV_ADD; RING_ADD_RDISTRIB;
      POLY_RING_IMP_POLYNOMIAL; RING_POLYNOMIAL_IMP_POWERSERIES; POLY_VAR];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (poly_ring k vs) vs
       (\l:V. ring_add (poly_ring (k:A ring) vs)
         (ring_mul (poly_ring k vs) (y:(V->num)->A)
            (ring_mul (poly_ring k vs) (powser_pderiv k l x)
               ((d:((V->num)->A)->(V->num)->A) (poly_var k l))))
         (ring_mul (poly_ring k vs) x
            (ring_mul (poly_ring k vs) (powser_pderiv k l y)
               (d (poly_var k l)))))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_ADD; RING_MUL; RING_SUM_LMUL; RING_ADD_SYM;
        ABC_ZERO_ROOT_PDERIV_IN; POLY_VAR];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:V` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `powser_pderiv k l (ring_mul (poly_ring k vs) x y) =
      ring_add (poly_ring (k:A ring) (vs:V->bool))
        (ring_mul (poly_ring k vs) (powser_pderiv k l (x:(V->num)->A)) y)
        (ring_mul (poly_ring k vs) x (powser_pderiv k l (y:(V->num)->A)))`
     SUBST1_TAC THENL
     [ASM_SIMP_TAC[ABC_ZERO_ROOT_POLY_OPS; POWSER_PDERIV_MUL;
        POLY_RING_IMP_POLYNOMIAL; RING_POLYNOMIAL_IMP_POWERSERIES];
      ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `!(P:B ring) a b c d e.
          a IN ring_carrier P /\ b IN ring_carrier P /\ c IN ring_carrier P /\
          d IN ring_carrier P /\ e IN ring_carrier P
          ==> ring_add P (ring_mul P b (ring_mul P c e))
                         (ring_mul P a (ring_mul P d e)) =
              ring_mul P (ring_add P (ring_mul P c b) (ring_mul P a d)) e`)
                THEN
    ASM_SIMP_TAC[ABC_ZERO_ROOT_PDERIV_IN; POLY_VAR]]);;

let ABC_ZERO_ROOT_ADJ_KILL = prove
 (`!(P:B ring) (s:K->bool) (M:K->K->B) (v:K->B).
        FINITE s /\
        (!i j. i IN s /\ j IN s ==> M i j IN ring_carrier P) /\
        (!j. j IN s ==> v j IN ring_carrier P) /\
        (!i. i IN s ==> ring_sum P s (\j. ring_mul P (M i j) (v j)) = ring_0 P)
        ==> !k. k IN s ==> ring_mul P (ring_det P s M) (v k) = ring_0 P`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum P s
      (\l. ring_mul P (ring_sum P s
                         (\j. ring_mul P (ring_cofactor P s M j k) (M j l)))
                      ((v:K->B) l))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_DET_ADJUGATE_COLUMNS] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (P:B ring) s
        (\l:K. if l = k then ring_mul P (ring_det P s M) (v k) else ring_0
          P)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL; RING_DET]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LZERO];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (P:B ring) s
      (\j:K. ring_mul P (ring_cofactor P s M j k)
               (ring_sum P s (\l. ring_mul P (M j l) ((v:K->B) l))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RING_SUM_EQ_0; RING_MUL_RZERO; RING_COFACTOR]] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (P:B ring) s
      (\l:K. ring_sum P s
        (\j. ring_mul P (ring_cofactor P s M j k)
               (ring_mul P (M j l) ((v:K->B) l))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_RMUL; RING_MUL; RING_COFACTOR; RING_SUM_EQ;
     RING_MUL_ASSOC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM_SIMP_TAC[RING_MUL; RING_COFACTOR; RING_SUM_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* A polynomial killed by a frame of derivations is a p-th power.            *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_ROOT_OF_FRAME = prove
 (`!(k:A ring) (vs:V->bool) p (d:V->((V->num)->A)->((V->num)->A)) f.
        FINITE vs /\ prime p /\ perfect_field k /\ ring_char k = p /\
        (!i. i IN vs ==> abc_zero_derivation (poly_ring k vs) (d i)) /\
        (!i c. i IN vs /\ c IN ring_carrier k
               ==> d i (poly_const k c) = ring_0(poly_ring k vs)) /\
        (!i j. i IN vs /\ j IN vs
               ==> d i (poly_var k j) monomial_1 =
                   if i = j then ring_1 k else ring_0 k) /\
        f IN ring_carrier(poly_ring k vs) /\
        (!i. i IN vs ==> d i f = ring_0(poly_ring k vs))
        ==> ?g. g IN ring_carrier(poly_ring k vs) /\
                ring_pow (poly_ring k vs) g p = f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_ZERO_ROOT_OF_PDERIV THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `field(k:A ring) /\ integral_domain k` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PERFECT_FIELD_IMP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i IN vs /\ j IN vs
          ==> (d:V->((V->num)->A)->((V->num)->A)) i (poly_var k j)
              IN ring_carrier(poly_ring k vs)`
   ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_zero_derivation; POLY_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN vs
        ==> ring_sum (poly_ring k vs) vs
              (\j. ring_mul (poly_ring k vs)
                     ((d:V->((V->num)->A)->((V->num)->A)) i (poly_var k j))
                     (powser_pderiv k j f)) = ring_0(poly_ring k vs)`
   ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_ZERO_ROOT_CHAIN; RING_SUM_EQ; RING_MUL_SYM;
     ABC_ZERO_ROOT_PDERIV_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (vs:V->bool)`; `vs:V->bool`;
     `\i j. (d:V->((V->num)->A)->((V->num)->A)) i (poly_var (k:A ring) j)`;
     `\j. powser_pderiv (k:A ring) j (f:(V->num)->A)`]
     ABC_ZERO_ROOT_ADJ_KILL) THEN
  ASM_SIMP_TAC[ABC_ZERO_ROOT_PDERIV_IN] THEN
  DISCH_TAC THEN X_GEN_TAC `i:V` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:V`) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POLY_RING; RING_DET;
    ABC_ZERO_ROOT_PDERIV_IN] THEN
  MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
  DISCH_THEN(MP_TAC o AP_TERM `\q:(V->num)->A. q monomial_1`) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (vs:V->bool)`; `k:A ring`;
     `\q:(V->num)->A. q monomial_1`; `vs:V->bool`;
     `\i j. (d:V->((V->num)->A)->((V->num)->A)) i (poly_var (k:A ring) j)`]
     RING_DET_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_MONOMIAL_1] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_det k vs
      (\i j. (d:V->((V->num)->A)->((V->num)->A)) i (poly_var (k:A ring) j)
               monomial_1) =
    ring_det k (vs:V->bool) (\i j. if i = j then ring_1 k else ring_0 k)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_DET_I; POLY_RING_CLAUSES; poly_0; poly_const;
    FIELD_NONTRIVIAL]);;
