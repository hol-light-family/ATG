(* ========================================================================= *)
(* Additive polynomial test: over an infinite integral domain of prime       *)
(* characteristic p, a polynomial in finitely many variables whose values    *)
(* add whenever the points add on a coordinate subset base is a combination  *)
(* of p-power monomials X_i^(p^e) with i IN base                             *)
(* (ABC_POLAR_SINGLE_OF_EVAL_ADD_DOMAIN, used by                             *)
(* ABC/abc_polar_dual_witt_action.ml).                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The domain is k:A ring with integral_domain k,                          *)
(*   INFINITE(ring_carrier k), prime p and ring_char k = p. The variables    *)
(*   are a finite set vs:V->bool, the polynomial f is in                     *)
(*   ring_carrier(poly_ring k vs). Points are functions V->A with values in  *)
(*   ring_carrier k; evaluation is poly_evaluate.                            *)
(* - The monomial X_i^(p^e) is the multi-index \j. if j = i then p EXP e     *)
(*   else 0; that m is in the support of f is ~(f m = ring_0 k).             *)
(* - Proof: the restrictions of f to the axes are additive univariate        *)
(*   polynomials (OAI_RING_THEORY_IS_ADDITIVE_POLYNOMIAL_OF_EVAL_ADD), and f *)
(*   is the sum of its axis parts, by the multivariate identity theorem over *)
(*   an infinite domain.                                                     *)
(* - Lemmas: ABC_POLAR_PRIM_EVALUATE_ALL_ZERO (a polynomial in finitely many *)
(*   variables over an infinite integral domain that vanishes at every       *)
(*   point is zero) with ABC_POLAR_PRIM_VAR_COMPONENT_ZERO and               *)
(*   ABC_POLAR_PRIM_SCALE_PRODUCT, ABC_POLAR_PRIM_KEEP_IN,                   *)
(*   ABC_POLAR_PRIM_EVALUATE_RESTRICT (evaluation at a point that vanishes   *)
(*   off a set S is evaluation of the monomials supported in S) and          *)
(*   ABC_POLAR_PRIM_AXIS (the univariate restriction to an axis).            *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "ABC/oai_ring_theory_additive_polynomial.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let ABC_POLAR_PRIM_KEEP_IN = prove
 (`!(r:A ring) (s:V->bool) p (P:(V->num)->bool).
        p IN ring_carrier(poly_ring r s)
        ==> (\n. if P n then p n else ring_0 r) IN
            ring_carrier(poly_ring r s)`,
  REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

let ABC_POLAR_PRIM_SCALE_PRODUCT = prove
 (`!(r:A ring) (x:V->A) c i n.
        c IN ring_carrier r /\ FINITE(monomial_vars n) /\
        (!k. k IN monomial_vars n ==> x k IN ring_carrier r)
        ==> ring_product r (monomial_vars n)
              (\k. ring_pow r (if k = i then ring_mul r c (x i) else x k)
                              (n k)) =
            ring_mul r (ring_pow r c (n i))
              (ring_product r (monomial_vars n)
                 (\k. ring_pow r (x k) (n k)))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_product r (monomial_vars n)
      (\k:V. ring_mul r (if k = i then ring_pow r c (n i) else ring_1 r)
                        (ring_pow r ((x:V->A) k) (n k)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_EQ; RING_MUL_POW; RING_MUL_LID; RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `\k:V. if k = i then ring_pow r (c:A) (n i) else ring_1 r`;
    `\k:V. ring_pow r ((x:V->A) k) (n k)`; `monomial_vars (n:V->num)`]
   RING_PRODUCT_MUL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_POW; RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[RING_PRODUCT_DELTA; RING_POW] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[monomial_vars; IN_ELIM_THM; RING_POW_0]);;

let ABC_POLAR_PRIM_VAR_COMPONENT_ZERO = prove
 (`!(r:A ring) (s:V->bool) p i e.
        integral_domain r /\ INFINITE(ring_carrier r) /\
        p IN ring_carrier(poly_ring r s) /\
        (!x. (!k. k IN s ==> x k IN ring_carrier r)
             ==> poly_evaluate r p x = ring_0 r)
        ==> !x. (!k. k IN s ==> x k IN ring_carrier r)
                ==> poly_evaluate r (\n. if n i = e then p n else ring_0 r)
                                  x =
                    ring_0 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `(p:(V->num)->A) IN ring_carrier(poly_ring r s)`) THEN
  REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
  ABBREV_TAC `t = {n:V->num | ~((p:(V->num)->A) n = ring_0 r)}` THEN
  ABBREV_TAC
   `mm = \n:V->num. ring_product r (monomial_vars n)
                      (\k. ring_pow r ((x:V->A) k) (n k))` THEN
  SUBGOAL_THEN `!n:V->num. (mm:(V->num)->A) n IN ring_carrier r`
  ASSUME_TAC THENL
   [EXPAND_TAC "mm" THEN REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:V->num. n IN t
               ==> FINITE(monomial_vars n) /\
                   !k. k IN monomial_vars n ==> (x:V->A) k IN ring_carrier r`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SMT_TAC[monomial];
    ALL_TAC] THEN
  ABBREV_TAC
   `qp = ring_sum (poly_ring r (:1)) t
          (\n:V->num. ring_mul (poly_ring r (:1))
               (poly_const r (ring_mul r ((p:(V->num)->A) n) (mm n)))
               (ring_pow (poly_ring r (:1)) (poly_var r one) (n i)))` THEN
  SUBGOAL_THEN
   `!n:V->num. ring_mul (poly_ring r (:1))
                 (poly_const r (ring_mul r ((p:(V->num)->A) n) (mm n)))
                 (ring_pow (poly_ring r (:1)) (poly_var r one) (n i)) IN
               ring_carrier(poly_ring r (:1))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; POLY_CONST; RING_POW; POLY_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `qp = ring_0 (poly_ring (r:A ring) (:1))` ASSUME_TAC THENL
   [MATCH_MP_TAC INFINITE_INTEGRAL_DOMAIN_POLY_EVAL_ALL_ZERO THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "qp" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `\k:V. if k = i then ring_mul r c ((x:V->A) k) else x k`) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_MUL];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXPAND_TAC "qp" THEN
    ASM_SIMP_TAC[POLY_EVAL_RING_SUM] THEN
    ASM_REWRITE_TAC[poly_evaluate; poly_extend; I_THM] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:V->num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_RING_CLAUSES; POLY_EVAL_MUL; POLY_EVAL_POW; POLY_EVAL_CONST;
      POLY_EVAL_VAR; RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_POW;
      RING_MUL; ABC_POLAR_PRIM_SCALE_PRODUCT] THEN
    EXPAND_TAC "mm" THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_mul r a b) c:A = ring_mul r a (ring_mul r c b)`) THEN
    ASM_SIMP_TAC[RING_POW; RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum r t (\n:V->num. if e = n i
                             then ring_mul r ((p:(V->num)->A) n) (mm n)
                             else ring_0 r) = ring_0 r`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `\n:V->num. ring_mul (poly_ring r (:1))
               (poly_const r (ring_mul r ((p:(V->num)->A) n) (mm n)))
               (ring_pow (poly_ring r (:1)) (poly_var r one) (n i))`;
      `e:num`; `t:(V->num)->bool`] COEFF_POLY_SUM) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL; COEFF_POLY_CONST_MUL_VAR_POW; RING_MUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[POLY_RING_CLAUSES; coeff; poly_0; poly_const; COND_ID];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  REWRITE_TAC[poly_evaluate] THEN
  MP_TAC(ISPECL
   [`t:(V->num)->bool`; `r:A ring`; `r:A ring`; `I:A->A`;
    `\n:V->num. if n i = e then (p:(V->num)->A) n else ring_0 r`;
    `x:V->A`] POLY_EXTEND_SUPERSET) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM] THEN ANTS_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LZERO]);;

let ABC_POLAR_PRIM_EVALUATE_ALL_ZERO = prove
 (`!(r:A ring) (s:V->bool) p.
        integral_domain r /\ INFINITE(ring_carrier r) /\ FINITE s /\
        p IN ring_carrier(poly_ring r s) /\
        (!x. (!k. k IN s ==> x k IN ring_carrier r)
             ==> poly_evaluate r p x = ring_0 r)
        ==> p = poly_0 r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!t:V->bool.
        FINITE t
        ==> !l x. (!k. k IN s ==> (x:V->A) k IN ring_carrier r)
                  ==> poly_evaluate r
                        (\n. if !k. k IN t ==> n k = (l:V->num) k
                             then (p:(V->num)->A) n else ring_0 r) x =
                      ring_0 r`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[NOT_IN_EMPTY; ETA_AX]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:V`; `t:V->bool`] THEN STRIP_TAC THEN
    X_GEN_TAC `l:V->num` THEN
    REWRITE_TAC[FORALL_IN_INSERT; MESON[]
     `(if a /\ b then (c:A) else d) = (if a then if b then c else d else d)`]
    THEN
    MATCH_MP_TAC ABC_POLAR_PRIM_VAR_COMPONENT_ZERO THEN
    ASM_SIMP_TAC[ABC_POLAR_PRIM_KEEP_IN];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:V->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ASSUME `(p:(V->num)->A) IN ring_carrier(poly_ring r s)`) THEN
  REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `l:V->num` THEN
  REWRITE_TAC[poly_0; poly_const; COND_ID] THEN
  ASM_CASES_TAC `monomial (s:V->bool) l` THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:V->num`; `\k:V. ring_1 r:A`]) THEN
  REWRITE_TAC[RING_1] THEN
  SUBGOAL_THEN
   `(\n:V->num. if !k. k IN s ==> n k = (l:V->num) k
                then (p:(V->num)->A) n else ring_0 r) =
    (\n. if n = l then p l else ring_0 r)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:V->num` THEN
    REWRITE_TAC[] THEN ASM_CASES_TAC `n:V->num = l` THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `(p:(V->num)->A) n = ring_0 r` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `monomial (s:V->bool) n` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `monomial (s:V->bool) l` THEN
    UNDISCH_TAC `~(n:V->num = l)` THEN
    UNDISCH_TAC `!k. k IN s ==> (n:V->num) k = l k` THEN
    REWRITE_TAC[FUN_EQ_THM; monomial; monomial_vars; SUBSET; IN_ELIM_THM] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[poly_evaluate] THEN
  MP_TAC(ISPECL
   [`{l:V->num}`; `r:A ring`; `r:A ring`; `I:A->A`;
    `\n:V->num. if n = l then (p:(V->num)->A) l else ring_0 r`;
    `\k:V. ring_1 r:A`] POLY_EXTEND_SUPERSET) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_SING; RING_POW_ONE; RING_PRODUCT_EQ_1; RING_MUL_RID]);;

let ABC_POLAR_PRIM_EVALUATE_RESTRICT = prove
 (`!(r:A ring) (s:V->bool) p (S:V->bool) (x:V->A).
        p IN ring_carrier(poly_ring r s) /\ (!i. x i IN ring_carrier r)
        ==> poly_evaluate r
              (\n. if !j. ~(j IN S) ==> n j = 0 then p n else ring_0 r) x =
            poly_evaluate r p (\j. if j IN S then x j else ring_0 r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_evaluate] THEN
  MP_TAC(ISPECL
   [`{n | ~((p:(V->num)->A) n = ring_0 r)}`; `r:A ring`; `r:A ring`; `I:A->A`;
    `\n:V->num. if !j. ~(j IN S) ==> n j = 0 then (p:(V->num)->A) n
                else ring_0 r`;
    `x:V->A`] POLY_EXTEND_SUPERSET) THEN
  MP_TAC(ISPECL
   [`{n | ~((p:(V->num)->A) n = ring_0 r)}`; `r:A ring`; `r:A ring`; `I:A->A`;
    `p:(V->num)->A`; `\j:V. if j IN S then (x:V->A) j else ring_0 r`]
   POLY_EXTEND_SUPERSET) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM; SUBSET_REFL] THEN
  DISCH_THEN SUBST1_TAC THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:V->num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(monomial_vars(n:V->num))` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(poly_ring r s)` THEN
    REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM; monomial] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [AP_TERM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
    X_GEN_TAC `j:V` THEN REWRITE_TAC[monomial_vars; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `j0:V` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  SUBGOAL_THEN
   `ring_product r (monomial_vars n)
      (\i. ring_pow r (if i IN S then (x:V->A) i else ring_0 r)
                      ((n:V->num) i)) = ring_0 r`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `j0:V` THEN
    ASM_REWRITE_TAC[monomial_vars; IN_ELIM_THM; RING_POW_ZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_PRODUCT] THEN
  UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(poly_ring r s)` THEN
  SIMP_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM; RING_MUL_RZERO]);;

let ABC_POLAR_PRIM_AXIS = prove
 (`!(k:A ring) (vs:V->bool) f i.
        f IN ring_carrier(poly_ring k vs)
        ==> (\u:1->num. f (\j. if j = i then u one else 0)) IN
            ring_carrier(poly_ring k (:1)) /\
            !t. t IN ring_carrier k
                ==> poly_eval k (\u:1->num. f (\j. if j = i then u one else 0)) t =
                    poly_evaluate k f (\j. if j = i then t else ring_0 k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC `(f:(V->num)->A) IN ring_carrier(poly_ring k vs)` THEN
    REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[monomial; SUBSET_UNIV] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[FINITE_SUBSET; FINITE_1]] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (\n:V->num. \v:1. n i)
                      {n | ~((f:(V->num)->A) n = ring_0 k)}` THEN
    ASM_SMT_TAC[FINITE_IMAGE; IN_IMAGE; one];
    ALL_TAC] THEN
  X_GEN_TAC `t:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\u:1->num. (f:(V->num)->A) (\j. if j = i then u one else 0)) =
    poly_reindex k (\n. if !j. ~(j IN {i}) ==> n j = 0 then f n else ring_0 k)
      (\v:1. i) (:1) {i}`
  SUBST1_TAC THENL
   [REWRITE_TAC[poly_reindex; FUN_EQ_THM; SUBSET_UNIV; IN_UNIV; IN_SING] THEN
    ASM_SMT_TAC[FUN_EQ_THM; one];
    ALL_TAC] THEN
  REWRITE_TAC[poly_eval] THEN
  SUBGOAL_THEN `(\v:1. (t:A)) = (\j:V. t) o (\v:1. i)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVALUATE_REINDEX o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[BIJ; INJ; SURJ; IN_UNIV; IN_SING] THEN
    CONJ_TAC THENL [MESON_TAC[one]; ALL_TAC] THEN
    REWRITE_TAC[poly_vars; SUBSET; IN_UNIONS; IN_ELIM_THM; monomial_vars;
                IN_SING] THEN
    X_GEN_TAC `x:V` THEN DISCH_THEN(X_CHOOSE_THEN `tt:V->bool`
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `m:V->num` STRIP_ASSUME_TAC) MP_TAC)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[ABC_POLAR_PRIM_EVALUATE_RESTRICT; IN_SING]);;

let ABC_POLAR_SINGLE_OF_EVAL_ADD_DOMAIN = prove
 (`!(k:A ring) (vs:V->bool) (p:num) (base:V->bool) (f:(V->num)->A) m.
        integral_domain k /\ INFINITE(ring_carrier k) /\ prime p /\
        ring_char k = p /\
        FINITE vs /\ f IN ring_carrier(poly_ring k vs) /\
        (!x y z. (!i. x i IN ring_carrier k) /\ (!i. y i IN ring_carrier k) /\
                 (!i. z i IN ring_carrier k) /\
                 (!i. i IN base ==> z i = ring_add k (x i) (y i))
                 ==> poly_evaluate k f z =
                     ring_add k (poly_evaluate k f x) (poly_evaluate k f y)) /\
        ~(f m = ring_0 k)
        ==> ?i e. i IN base /\ m = (\j. if j = i then p EXP e else 0)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "add") ASSUME_TAC) THEN
  SUBGOAL_THEN `poly_evaluate k (f:(V->num)->A) (\j. ring_0 k) = ring_0 k`
  (LABEL_TAC "zero") THENL
   [USE_THEN "add" (MP_TAC o SPECL
     [`\j:V. ring_0 k:A`; `\j:V. ring_0 k:A`; `\j:V. ring_0 k:A`]) THEN
    SIMP_TAC[RING_0; RING_ADD_LZERO] THEN
    MP_TAC(ISPECL [`k:A ring`; `f:(V->num)->A`; `\j:V. ring_0 k:A`]
      POLY_EVALUATE) THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x x':V->A. (!i. x i IN ring_carrier k) /\ (!i. x' i IN ring_carrier k) /\
                (!i. i IN base ==> x i = x' i)
                ==> poly_evaluate k f x = poly_evaluate k f x'`
  (LABEL_TAC "base") THENL
   [ASM_SMT_TAC[RING_ADD_RZERO; POLY_EVALUATE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!S. FINITE S
        ==> S SUBSET base
            ==> !x:V->A. (!i. x i IN ring_carrier k)
                ==> poly_evaluate k f (\j. if j IN S then x j else ring_0 k) =
                    ring_sum k S (\i. poly_evaluate k f
                                        (\j. if j = i then x i else ring_0 k))`
  (LABEL_TAC "sum") THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY; RING_SUM_CLAUSES] THEN
    MAP_EVERY X_GEN_TAC [`a:V`; `S:V->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `x:V->A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; POLY_EVALUATE] THEN
    USE_THEN "add" (MP_TAC o SPECL
     [`\j:V. if j = a then (x:V->A) a else ring_0 k`;
      `\j:V. if j IN S then (x:V->A) j else ring_0 k`;
      `\j:V. if j IN a INSERT S then (x:V->A) j else ring_0 k`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN X_GEN_TAC `j:V` THEN REWRITE_TAC[IN_INSERT] THEN
      ASM_SMT_TAC[RING_0; RING_ADD_LZERO; RING_ADD_RZERO];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:V->A. (!i. x i IN ring_carrier k)
             ==> poly_evaluate k f x =
                 ring_sum k (base INTER vs)
                   (\i. poly_evaluate k f (\j. if j = i then x i else ring_0 k))`
  (LABEL_TAC "four") THENL
   [X_GEN_TAC `x:V->A` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `poly_evaluate k (f:(V->num)->A) (\j. if j IN vs then x j else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC POLY_EVALUATE_EQ THEN EXISTS_TAC `vs:V->bool` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `poly_evaluate k (f:(V->num)->A)
        (\j. if j IN base INTER vs then x j else ring_0 k)` THEN
    CONJ_TAC THENL
     [USE_THEN "base" MATCH_MP_TAC THEN
      ASM_SMT_TAC[RING_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_INTER; INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (\n. if !j. ~(j IN {i}) ==> n j = 0 then (f:(V->num)->A) n else ring_0 k)
        IN ring_carrier(poly_ring k vs)`
  (LABEL_TAC "Ain") THENL
   [GEN_TAC THEN MATCH_MP_TAC ABC_POLAR_PRIM_KEEP_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(V->num)->A) =
    ring_sum (poly_ring k vs) (base INTER vs)
      (\i n. if !j. ~(j IN {i}) ==> n j = 0 then f n else ring_0 k)`
  (LABEL_TAC "rep") THENL
   [SUBGOAL_THEN
     `ring_sub (poly_ring k vs) (f:(V->num)->A)
        (ring_sum (poly_ring k vs) (base INTER vs)
          (\i n. if !j. ~(j IN {i}) ==> n j = 0 then f n else ring_0 k)) =
      ring_0 (poly_ring k vs)` MP_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[RING_SUB_EQ_0; RING_SUM]] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
    MATCH_MP_TAC ABC_POLAR_PRIM_EVALUATE_ALL_ZERO THEN
    EXISTS_TAC `vs:V->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    X_GEN_TAC `x:V->A` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `poly_evaluate k (ring_sub (poly_ring k vs) (f:(V->num)->A)
        (ring_sum (poly_ring k vs) (base INTER vs)
          (\i n. if !j. ~(j IN {i}) ==> n j = 0 then f n else ring_0 k)))
        (\j. if j IN vs then x j else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC POLY_EVALUATE_EQ THEN EXISTS_TAC `vs:V->bool` THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. (if j IN vs then (x:V->A) j else ring_0 k) IN ring_carrier k`
    ASSUME_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!q:(V->num)->A. q IN ring_carrier(poly_ring k vs) ==> ring_polynomial k q`
    ASSUME_TAC THENL [SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM]; ALL_TAC] THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVALUATE_SUB o lhand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_SUM];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[POLY_EVALUATE_RING_SUM; FINITE_INTER] THEN
    USE_THEN "four" (MP_TAC o SPEC `\j:V. if j IN vs then (x:V->A) j else ring_0 k`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(prove
     (`!(r:A ring) a (s:V->bool) f.
         a = ring_sum r s f ==> ring_sub r a (ring_sum r s f) = ring_0 r`,
      SIMP_TAC[RING_SUB_REFL; RING_SUM])) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[ABC_POLAR_PRIM_EVALUATE_RESTRICT;
      IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?i. i IN base INTER vs /\ (!j. ~(j IN {i}) ==> (m:V->num) j = 0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(AP_THM (ASSUME `(f:(V->num)->A) =
      ring_sum (poly_ring k vs) (base INTER vs)
        (\i n. if !j. ~(j IN {i}) ==> n j = 0 then f n else ring_0 k)`)
      `m:V->num`) THEN
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_COEFF_SUM_APPLY; FINITE_INTER] THEN
    DISCH_THEN(fun th ->
      UNDISCH_TAC `~((f:(V->num)->A) m = ring_0 k)` THEN SUBST1_TAC th) THEN
    ONCE_REWRITE_TAC[TAUT `~p ==> q <=> ~q ==> p`] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_POLAR_PRIM_AXIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`;
    `\u:1->num. (f:(V->num)->A) (\j. if j = i then u one else 0)`]
    OAI_RING_THEORY_IS_ADDITIVE_POLYNOMIAL_OF_EVAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    USE_THEN "add" (MP_TAC o SPECL
     [`\j:V. if j = i then (a:A) else ring_0 k`;
      `\j:V. if j = i then (b:A) else ring_0 k`;
      `\j:V. if j = i then ring_add k (a:A) b else ring_0 k`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ASM_SMT_TAC[RING_0; RING_ADD; RING_ADD_LZERO];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[oai_ring_theory_is_additive_polynomial; COEFF] THEN
  DISCH_THEN(MP_TAC o SPEC `(m:V->num) i`) THEN
  SUBGOAL_THEN `(\j:V. if j = i then (m:V->num) i else 0) = m` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:V` THEN ASM_SMT_TAC[IN_SING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
  MAP_EVERY EXISTS_TAC [`i:V`; `e:num`] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:V` THEN ASM_SMT_TAC[IN_SING]);;
