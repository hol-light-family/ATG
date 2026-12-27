(* ========================================================================= *)
(* Langlands-Tunnell at 3, the Rankin-Selberg inequality: the complex Euler  *)
(* factorization of integrals over the ideles. The unordered products are in *)
(* Multivariate/family_sums.ml.                                              *)
(*                                                                           *)
(* PART 1, GENERAL STATEMENTS (nothing of this proof):                       *)
(*   MEASURE_INTEGRABLE_COMPLEX   a complex function is integrable for a     *)
(*                                measure space iff its real and imaginary   *)
(*                                parts are                                  *)
(*   MEASURE_INTEGRAL_RE_IM       real and imaginary part of the integral    *)
(*   MEASURE_REAL_INTEGRABLE_NORM the norm of an integrable complex function *)
(*                                is integrable                              *)
(*   PRODUCT_ADD_1_GE_SUM         1 + sum s f <= product s (1 + f), f >= 0,  *)
(*   MEASURE_DOMINATED_CONVERGENCE_EVENTUALLY   dominated convergence for    *)
(*                                approximants that are eventually equal to  *)
(*                                the limit function at every point          *)
(*   CPRODUCT_SUPERSET_EQ, PRODUCT_LE_SUPERSET   products over a set and a   *)
(*                                superset with factors 1 at the new points  *)
(* and                                                                       *)
(* three lemmas CBDRSP_MEASURE_.. that are copies of lemmas of files         *)
(* outside the closure, or small combinations.                               *)
(*                                                                           *)
(* PART 2, the Euler factorization:                                          *)
(*   UNIT_IDELES_OUTSIDE_INTEGRAL_MUL_CPRODUCT_VALUATION   the complex form  *)
(*       of UNIT_IDELES_OUTSIDE_INTEGRAL_MUL_PRODUCT_VALUATION               *)
(*       (FLT/idelespart3.ml): for a complex function h on the ideles        *)
(*       that is invariant under the uniformizer ideles of a finite set t    *)
(*       of primes outside b and finitely supported complex phv q, the       *)
(*       integral over the units outside b UNION t of h x times the product  *)
(*       over t of                                                           *)
(*       phv q (v_q x) is the integral of h over the units outside b times   *)
(*       the product of the sums of the phv q. Proof: one prime at a time,   *)
(*       from the real theorem for real and imaginary parts.                 *)
(*   S_PART_MEASURE_INTEGRAL_MUL_FAMILY_PRODUCT   for f integrable for the   *)
(*       S-part measure and complex phv q (q a nonzero prime outside the     *)
(*       finite set s) with phv q 0 = 1, norms summable over the integers    *)
(*       and bounded finite products of these sums: the function             *)
(*       f(S-part of a) times the product of phv q (v_q a) over the primes   *)
(*       q outside s with v_q a <> 0 is integrable, the unordered product z  *)
(*       of the two-sided sums of the phv q exists, and the integral is the  *)
(*       S-part integral of f times z.                                       *)
(* Proof of the last: the majorant is integrable by the real theorem         *)
(* S_PART_MEASURE_INTEGRAL_MUL_FINPROD_SUP at the norms. Along an            *)
(* exhaustion un n of the primes outside s and with the factors truncated    *)
(* to abs i <= lev n, the approximants are integrable with integral the      *)
(* S-part integral times the product over un n of the truncated sums (the    *)
(* finite theorem); they are dominated by the majorant and at each idele     *)
(* eventually equal to the integrand, so the integrand is measurable         *)
(* (MEASURE_MEASURABLE_POINTWISE_LIMIT, FLT/measurel2hilbert.ml),            *)
(* integrable, and the integrals converge (MEASURE_DOMINATED_CONVERGENCE,    *)
(* FLT/measureconv.ml; the three steps together are the lemma                *)
(* MEASURE_DOMINATED_CONVERGENCE_EVENTUALLY of PART 1). The levels           *)
(* lev n >= n are chosen so that the                                         *)
(* truncated products are within 1/(n + 1) of the products of the full       *)
(* sums, which tend to z (FAMILY_PRODUCTS_SEQUENTIALLY); z exists by         *)
(* FAMILY_PRODUCTS_ABSCONV, since the sum over a finite set of the           *)
(* norm(sum - 1) is at most the product of the sums of norms minus 1.        *)
(*                                                                           *)
(* Loading: FLT/idelespart3.ml first (the big chain), then                   *)
(* FLT/measurel2hilbert.ml (with FLT/measureconv.ml; two files               *)
(* whose other needs are inside that chain), Multivariate/zeta.ml,           *)
(* Multivariate/qseries.ml and Multivariate/family_sums.ml. The numeral      *)
(* priority is pinned after the needs lines and the interface is             *)
(* restored at the end.                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 36 theorems of this file are kept.  *)

let cbd_rs_euler_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/idelespart3.ml";;
type_invention_error := false;;
needs "FLT/measurel2hilbert.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "Multivariate/qseries.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := true;;

let cbd_rs_euler_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* PART 1, GENERAL STATEMENTS. Complex-valued integrals on a measure space   *)
(* in terms of their real and imaginary parts, the norm of an integrable     *)
(* complex function, and an inequality between sums and products.            *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRABLE_COMPLEX = prove
 (`!(m:A measure_space) (f:A->complex).
        measure_integrable m f <=>
        measure_real_integrable m (\x. Re(f x)) /\
        measure_real_integrable m (\x. Im(f x))`,
  REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; RE_DEF; IM_DEF]);;

let MEASURE_INTEGRAL_RE_IM = prove
 (`!(m:A measure_space) (f:A->complex).
        measure_integrable m f
        ==> Re(measure_integral m f) =
            measure_real_integral m (\x. Re(f x)) /\
            Im(measure_integral m f) =
            measure_real_integral m (\x. Im(f x))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RE_DEF; IM_DEF;
    MEASURE_INTEGRAL_COMPONENT; DIMINDEX_2; ARITH]);;

(* The next lemma is MEASURE_INTEGRABLE_IMP_MEASURABLE of                    *)
(* FLT/cuspunfold.ml, which is outside the closure of this file.             *)

let CBDRSP_MEASURE_INTEGRABLE_IMP_MEASURABLE = prove
 (`!(m:A measure_space) (f:A->real^N).
        measure_integrable m f ==> measure_measurable m f`,
  REWRITE_TAC[measure_integrable; MEASURE_MEASURABLE_COMPONENTWISE] THEN
  ASM_SMT_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE;
    MEASURE_MEASURABLE_REAL]);;

let MEASURE_REAL_INTEGRABLE_NORM = prove
 (`!(m:A measure_space) (f:A->complex).
        measure_integrable m f
        ==> measure_real_integrable m (\x. norm(f x))`,
  MATCH_ACCEPT_TAC MEASURE_INTEGRABLE_NORM);;

(* The next lemma has the statement of MEASURE_INTEGRABLE_DOMINATED of       *)
(* FLT/measureintegral.ml.                                                   *)

let CBDRSP_MEASURE_INTEGRABLE_DOMINATED = prove
 (`!(m:A measure_space) (f:A->real^N) h.
        measure_measurable m f /\ measure_real_integrable m h /\
        (!x. x IN measure_carrier m ==> norm(f x) <= h x)
        ==> measure_integrable m f`,
  MATCH_ACCEPT_TAC MEASURE_INTEGRABLE_DOMINATED);;

(* ------------------------------------------------------------------------- *)
(* Dominated convergence for approximants that are eventually equal to the   *)
(* limit function at every point: the limit function is integrable, and its  *)
(* integral is the limit of the integrals of the approximants.               *)
(* ------------------------------------------------------------------------- *)

let MEASURE_DOMINATED_CONVERGENCE_EVENTUALLY = prove
 (`!(m:A measure_space) (f:num->A->real^N) g h c l.
        measure_real_integrable m h /\
        (!n. measure_integrable m (f n) /\ measure_integral m (f n) = c n) /\
        (c --> l) sequentially /\
        (!x. x IN measure_carrier m
             ==> (!n. norm(f n x) <= h x) /\ ?N. !n. N <= n ==> f n x = g x)
        ==> measure_integrable m g /\ measure_integral m g = l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC CBDRSP_MEASURE_INTEGRABLE_DOMINATED THEN
    EXISTS_TAC `h:A->real` THEN ASM_SMT_TAC[LIM_EVENTUALLY;
      EVENTUALLY_SEQUENTIALLY; MEASURE_MEASURABLE_POINTWISE_LIMIT;
      CBDRSP_MEASURE_INTEGRABLE_IMP_MEASURABLE];
    DISCH_TAC THEN MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
    EXISTS_TAC `\n. measure_integral m ((f:num->A->real^N) n)` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_DOMINATED_CONVERGENCE THEN
      EXISTS_TAC `h:A->real` THEN ASM_SIMP_TAC[MEASURE_AE_TRIVIAL;
        LIM_EVENTUALLY; EVENTUALLY_SEQUENTIALLY];
      ASM_SIMP_TAC[ETA_AX]]]);;

let CBDRSP_MEASURE_INTEGRAL_ADD_LMUL = prove
 (`!(m:A measure_space) (f1:A->complex) f2 c.
        measure_integrable m f1 /\ measure_integrable m f2
        ==> measure_integrable m (\x. f1 x + c * f2 x) /\
            measure_integral m (\x. f1 x + c * f2 x) =
            measure_integral m f1 + c * measure_integral m f2`,
  ASM_SMT_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL; MEASURE_INTEGRAL_ADD]);;

let PRODUCT_ADD_1_GE_SUM = prove
 (`!(f:A->real) s.
        FINITE s /\ (!x. x IN s ==> &0 <= f x)
        ==> &1 + sum s f <= product s (\x. &1 + f x)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[SUM_CLAUSES; PRODUCT_CLAUSES; FORALL_IN_INSERT; REAL_ADD_RID;
           REAL_LE_REFL] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&1 + (f:A->real) a) * (&1 + sum s f)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; SUM_POS_LE];
    ASM_SMT_TAC[REAL_LE_LMUL]]);;

(* ------------------------------------------------------------------------- *)
(* Products over a set and over a superset on whose additional points the    *)
(* factors are 1.                                                            *)
(* ------------------------------------------------------------------------- *)

let CPRODUCT_SUPERSET_EQ = prove
 (`!(f:A->complex) g u v.
        u SUBSET v /\ (!x. x IN v /\ ~(x IN u) ==> f x = Cx(&1)) /\
        (!x. x IN u ==> f x = g x)
        ==> cproduct v f = cproduct u g`,
  MESON_TAC[CPRODUCT_SUPERSET; CPRODUCT_EQ]);;

let PRODUCT_LE_SUPERSET = prove
 (`!(f:A->real) g u v.
        FINITE u /\ u SUBSET v /\ (!x. x IN v /\ ~(x IN u) ==> f x = &1) /\
        (!x. x IN u ==> &0 <= f x /\ f x <= g x)
        ==> product v f <= product u g`,
  MESON_TAC[PRODUCT_SUPERSET; PRODUCT_LE]);;

(* ------------------------------------------------------------------------- *)
(* PART 2. The complex form of                                               *)
(* UNIT_IDELES_OUTSIDE_INTEGRAL_MUL_PRODUCT_VALUATION                        *)
(* (FLT/idelespart3.ml), first for one prime: a real function ph of          *)
(* the valuation at q (from the real theorem for the real and the imaginary  *)
(* part of h), then a complex one (from the real and imaginary part of ps).  *)
(* ------------------------------------------------------------------------- *)

let CBDRSP_SINGLE_REAL = prove
 (`!(k:A ring)
    (m:adele measure_space)
    (h:adele->complex)
    (ph:int->real) (b:(A->bool)->bool) (q:A->bool).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        measure_integrable m
          (\x. if x IN unit_ideles_outside k b then h x else Cx(&0)) /\
        prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
        ~(q IN b) /\ FINITE {n | ~(ph n = &0)} /\
        (!x. ring_unit (adele_ring k) x
             ==> h(ring_mul (adele_ring k) (uniformizer_idele k q) x) = h x)
        ==> measure_integrable m
              (\x. if x IN unit_ideles_outside k (q INSERT b)
                   then h x * Cx(ph(finite_adele_valuation
                                     (ring_of_integers k) q (SND x)))
                   else Cx(&0)) /\
            measure_integral m
              (\x. if x IN unit_ideles_outside k (q INSERT b)
                   then h x * Cx(ph(finite_adele_valuation
                                     (ring_of_integers k) q (SND x)))
                   else Cx(&0)) =
            measure_integral m
              (\x. if x IN unit_ideles_outside k b then h x else Cx(&0)) *
            Cx(sum {n | ~(ph n = &0)} ph)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MEASURE_INTEGRABLE_COMPLEX]) THEN
  REWRITE_TAC[COND_RAND; RE_CX; IM_CX] THEN
  DISCH_THEN(CONJUNCTS_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(SPEC `\(p:A->bool). (ph:int->real)` (MATCH_MP
     (ONCE_REWRITE_RULE[TAUT `a /\ b /\ c ==> d <=> c ==> a /\ b ==> d`]
       UNIT_IDELES_OUTSIDE_INTEGRAL_MUL_PRODUCT_VALUATION) th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `{q:A->bool}`) THEN
    ASM_SIMP_TAC[FINITE_SING; FORALL_IN_INSERT; NOT_IN_EMPTY; PRODUCT_SING;
      SET_RULE `b UNION {q:A->bool} = q INSERT b`] THEN
    STRIP_TAC)) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[MEASURE_INTEGRABLE_COMPLEX; COND_RAND; RE_MUL_CX;
      IM_MUL_CX; RE_CX; IM_CX];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_EQ; RE_MUL_CX; IM_MUL_CX; MEASURE_INTEGRAL_RE_IM;
    COND_RAND; RE_CX; IM_CX]);;

let CBDRSP_COND_MUL_EXPAND = prove
 (`!c a z. (if c then a * z else Cx(&0)) =
           (if c then a * Cx(Re z) else Cx(&0)) +
           ii * (if c then a * Cx(Im z) else Cx(&0))`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  MP_TAC(SPEC_ALL COMPLEX_EXPAND) THEN CONV_TAC COMPLEX_RING);;

let CBDRSP_SINGLE = prove
 (`!(k:A ring)
    (m:adele measure_space)
    (h:adele->complex)
    (ps:int->complex) (b:(A->bool)->bool) (q:A->bool).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        measure_integrable m
          (\x. if x IN unit_ideles_outside k b then h x else Cx(&0)) /\
        prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
        ~(q IN b) /\ FINITE {n | ~(ps n = Cx(&0))} /\
        (!x. ring_unit (adele_ring k) x
             ==> h(ring_mul (adele_ring k) (uniformizer_idele k q) x) = h x)
        ==> measure_integrable m
              (\x. if x IN unit_ideles_outside k (q INSERT b)
                   then h x * ps(finite_adele_valuation
                                  (ring_of_integers k) q (SND x))
                   else Cx(&0)) /\
            measure_integral m
              (\x. if x IN unit_ideles_outside k (q INSERT b)
                   then h x * ps(finite_adele_valuation
                                  (ring_of_integers k) q (SND x))
                   else Cx(&0)) =
            measure_integral m
              (\x. if x IN unit_ideles_outside k b then h x else Cx(&0)) *
            vsum {n | ~(ps n = Cx(&0))} ps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {n | ~(Re((ps:int->complex) n) = &0)} /\
    FINITE {n | ~(Im((ps:int->complex) n) = &0)}`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; RE_CX; IM_CX];
    ALL_TAC] THEN
  MAP_EVERY (fun t ->
    MP_TAC(INST [t,`ph:int->real`] (SPEC_ALL CBDRSP_SINGLE_REAL)))
   [`\n. Re((ps:int->complex) n)`; `\n. Im((ps:int->complex) n)`] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "im")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "re")) THEN
  ONCE_REWRITE_TAC[CBDRSP_COND_MUL_EXPAND] THEN
  ASM_SIMP_TAC[CBDRSP_MEASURE_INTEGRAL_ADD_LMUL;
    COMPLEX_RING `a * Cx x + ii * a * Cx y = a * (Cx x + ii * Cx y)`] THEN
  AP_TERM_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [COMPLEX_EXPAND] THEN
  ASM_SIMP_TAC[RE_VSUM; IM_VSUM] THEN
  BINOP_TAC THENL [ALL_TAC; AP_TERM_TAC] THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[SUM_SUPERSET; RE_CX; IM_CX]);;

(* ------------------------------------------------------------------------- *)
(* The complex form for a finite set t of primes, by induction on t.         *)
(* ------------------------------------------------------------------------- *)

let UNIT_IDELES_OUTSIDE_INTEGRAL_MUL_CPRODUCT_VALUATION = prove
 (`!(k:A ring)
    (m:adele measure_space)
    (h:adele->complex)
    (phv:(A->bool)->int->complex) (b:(A->bool)->bool).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        measure_integrable m
          (\x. if x IN unit_ideles_outside k b then h x else Cx(&0))
        ==> !t. FINITE t /\
                (!q. q IN t
                     ==> prime_ideal (ring_of_integers k) q /\
                         ~(q = {ring_0 k}) /\ ~(q IN b) /\
                         FINITE {n | ~(phv q n = Cx(&0))} /\
                         !x. ring_unit (adele_ring k) x
                             ==> h(ring_mul (adele_ring k)
                                    (uniformizer_idele k q) x) = h x)
                ==> measure_integrable m
                      (\x. if x IN unit_ideles_outside k (b UNION t)
                           then h x *
                                cproduct t
                                 (\q. phv q (finite_adele_valuation
                                        (ring_of_integers k) q (SND x)))
                           else Cx(&0)) /\
                    measure_integral m
                      (\x. if x IN unit_ideles_outside k (b UNION t)
                           then h x *
                                cproduct t
                                 (\q. phv q (finite_adele_valuation
                                        (ring_of_integers k) q (SND x)))
                           else Cx(&0)) =
                    measure_integral m
                      (\x. if x IN unit_ideles_outside k b
                           then h x else Cx(&0)) *
                    cproduct t (\q. vsum {n | ~(phv q n = Cx(&0))} (phv q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[UNION_EMPTY; CPRODUCT_CLAUSES; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:A->bool`; `t:(A->bool)->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih ->
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "tprop")) THEN
    MP_TAC ih) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih")) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] UNIFORMIZER_IDELE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uval"))) THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; COMPLEX_RING `a * v * c:complex = (a * c) *
    v`; SET_RULE `b UNION (p INSERT t) = (p:A->bool) INSERT (b UNION t)`] THEN
  USE_THEN "ih" (SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CBDRSP_SINGLE o lhand o snd) THEN
  ASM_REWRITE_TAC[IN_UNION; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `x:adele` THEN
  DISCH_TAC THEN BINOP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[CPRODUCT_EQ; IDELE_FINITE_VALUATION_MUL_INV]);;

(* ------------------------------------------------------------------------- *)
(* The complex form of S_PART_MEASURE_REAL_INTEGRAL_PART                     *)
(* (FLT/idelespart3.ml): the integral of f for the S-part measure            *)
(* is the integral over the units outside s of f composed with the           *)
(* S-part map.                                                               *)
(* ------------------------------------------------------------------------- *)

let CBDRSP_S_PART_MEASURE_INTEGRAL_PART = prove
 (`!(k:A ring) (s:(A->bool)->bool)
    (m:adele measure_space)
    (f:adele->complex).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m
        ==> (measure_integrable (s_part_measure k s m) f <=>
             measure_integrable m
               (\x. if x IN unit_ideles_outside k s
                    then f(idele_part_at k s x) else Cx(&0))) /\
            measure_integral (s_part_measure k s m) f =
            measure_integral m
              (\x. if x IN unit_ideles_outside k s
                   then f(idele_part_at k s x) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT
   `(p <=> q) /\ (p /\ q ==> r) /\ (~p /\ ~q ==> r) ==> (p <=> q) /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[MEASURE_INTEGRABLE_COMPLEX; S_PART_MEASURE_REAL_INTEGRAL_PART;
      COND_RAND; RE_CX; IM_CX];
    STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_EQ; MEASURE_INTEGRAL_RE_IM;
      S_PART_MEASURE_REAL_INTEGRAL_PART; COND_RAND; RE_CX; IM_CX];
    SIMP_TAC[measure_integral]]);;

(* ------------------------------------------------------------------------- *)
(* Two-sided series: a function ps on the integers whose norms are summable  *)
(* over n >= 0 and over -n, n >= 1, is a summable family                     *)
(* (Multivariate/family_sums.ml); its two-sided sum is the limit of the      *)
(* sums over                                                                 *)
(* abs i <= t, and if ps 0 = 1 the distance of the sum from 1 is at most     *)
(* the sum of the norms minus 1.                                             *)
(* ------------------------------------------------------------------------- *)

let CBDRSP_TWO_SIDED = prove
 (`!(ps:int->complex).
        real_summable (from 0) (\n. norm(ps(&n))) /\
        real_summable (from 1) (\n. norm(ps(--(&n))))
        ==> family_summable (:int) ps /\
            infsum (from 0) (\n. ps(&n)) + infsum (from 1) (\n. ps(--(&n))) =
            family_sum (:int) ps /\
            real_infsum (from 0) (\n. norm(ps(&n))) +
            real_infsum (from 1) (\n. norm(ps(--(&n)))) =
            drop(family_sum (:int) (\n. lift(norm(ps n))))`,
  ASM_SMT_TAC[FAMILY_SUMMABLE_INT; REAL_SUMMABLE; o_DEF; FAMILY_SUM_INT;
    FAMILY_SUMMABLE_NORM; DROP_ADD; REAL_INFSUM]);;

let CBDRSP_TWO_SIDED_LIM = prove
 (`!(ps:int->complex).
        real_summable (from 0) (\n. norm(ps(&n))) /\
        real_summable (from 1) (\n. norm(ps(--(&n))))
        ==> ((\t. vsum {i | abs i <= &t} ps) -->
             infsum (from 0) (\n. ps(&n)) + infsum (from 1) (\n. ps(--(&n))))
            sequentially`,
  GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CBDRSP_TWO_SIDED) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
   [GSYM FAMILY_SUMS_FAMILY_SUM]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_IMP_SYMMETRIC_SUMS) THEN
  REWRITE_TAC[symmetric_sums; IN_UNIV]);;

let CBDRSP_TWO_SIDED_BOUND = prove
 (`!(ps:int->complex).
        real_summable (from 0) (\n. norm(ps(&n))) /\
        real_summable (from 1) (\n. norm(ps(--(&n)))) /\
        ps(&0) = Cx(&1)
        ==> norm((infsum (from 0) (\n. ps(&n)) +
                  infsum (from 1) (\n. ps(--(&n)))) - Cx(&1)) <=
            (real_infsum (from 0) (\n. norm(ps(&n))) +
             real_infsum (from 1) (\n. norm(ps(--(&n))))) - &1`,
  ASM_SMT_TAC[CBDRSP_TWO_SIDED; FAMILY_SUM_DELETE; FAMILY_SUMMABLE_NORM;
    FAMILY_SUM_NORM; FAMILY_SUMMABLE_DELETE; DROP_SUB; LIFT_DROP;
    COMPLEX_NORM_CX]);;

(* ------------------------------------------------------------------------- *)
(* The truncation of ps to abs n <= t has finite support, and the sum over   *)
(* its support is the sum of ps over abs i <= t.                             *)
(* ------------------------------------------------------------------------- *)

let CBDRSP_TRUNCATION_SUM = prove
 (`!(ps:int->complex) t.
        FINITE {n | ~((if abs n <= &t then ps n else Cx(&0)) = Cx(&0))} /\
        vsum {n | ~((if abs n <= &t then ps n else Cx(&0)) = Cx(&0))}
             (\n. if abs n <= &t then ps n else Cx(&0)) =
        vsum {i | abs i <= &t} ps`,
  REPEAT GEN_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_INT_ABS_LE];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `vsum {i:int | abs i <= &t} (\n. if abs n <= &t then
    (ps:int->complex) n else Cx(&0))` THEN
  ASM_SMT_TAC[VSUM_SUPERSET; COMPLEX_VEC_0; VSUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* For a unit idele x the set of the nonzero primes outside s at which x is  *)
(* not a unit is finite, and x is a unit outside s UNION u exactly when      *)
(* this set is inside u.                                                     *)
(* ------------------------------------------------------------------------- *)

let CBDRSP_UNIT_IDELES_OUTSIDE_SUPPORT = prove
 (`!(k:A ring) (s:(A->bool)->bool)
    (x:adele).
        number_field k /\ ring_unit (adele_ring k) x
        ==> FINITE {q | prime_ideal (ring_of_integers k) q /\
                        ~(q = {ring_0 k}) /\ ~(q IN s) /\
                        ~(finite_adele_valuation (ring_of_integers k) q
                            (SND x) = &0)} /\
            !u. x IN unit_ideles_outside k (s UNION u) <=>
                {q | prime_ideal (ring_of_integers k) q /\
                     ~(q = {ring_0 k}) /\ ~(q IN s) /\
                     ~(finite_adele_valuation (ring_of_integers k) q
                         (SND x) = &0)} SUBSET u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL UNIT_IDELES_OUTSIDE_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t0:(A->bool)->bool` THEN
    ASM_SMT_TAC[UNIT_IDELES_OUTSIDE];
    ASM_SMT_TAC[UNIT_IDELES_OUTSIDE]]);;

(* ------------------------------------------------------------------------- *)
(* The approximants of the integrand at a unit idele x: over a finite set u  *)
(* of primes outside s and with the factors truncated to abs n <= t. If the  *)
(* primes at which x is not a unit are in u and its valuations there are at  *)
(* most t in absolute value, the approximant is the integrand; in any case   *)
(* its norm is at most the majorant.                                         *)
(* ------------------------------------------------------------------------- *)

let CBDRSP_APPROX_EQ = prove
 (`!(k:A ring) (s:(A->bool)->bool)
    (f:adele->complex)
    (phv:(A->bool)->int->complex) (u:(A->bool)->bool) (t:num)
    (x:adele).
        number_field k /\ ring_unit (adele_ring k) x /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
             ~(q IN s)
             ==> phv q (&0) = Cx(&1)) /\
        (!q. q IN u
             ==> prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
                 ~(q IN s)) /\
        {q | prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
             ~(q IN s) /\
             ~(finite_adele_valuation (ring_of_integers k) q (SND x) = &0)}
        SUBSET u /\
        (!q. q IN {q | prime_ideal (ring_of_integers k) q /\
                       ~(q = {ring_0 k}) /\ ~(q IN s) /\
                       ~(finite_adele_valuation (ring_of_integers k) q
                           (SND x) = &0)}
             ==> abs(finite_adele_valuation (ring_of_integers k) q (SND x))
                 <= &t)
        ==> (if x IN unit_ideles_outside k (s UNION u)
             then f(idele_part_at k s x) *
                  cproduct u
                   (\q. if abs(finite_adele_valuation (ring_of_integers k) q
                                 (SND x)) <= &t
                        then phv q (finite_adele_valuation
                                     (ring_of_integers k) q (SND x))
                        else Cx(&0))
             else Cx(&0)) =
            f(idele_part_at k s x) *
            cproduct {q | prime_ideal (ring_of_integers k) q /\
                          ~(q = {ring_0 k}) /\ ~(q IN s) /\
                          ~(finite_adele_valuation (ring_of_integers k) q
                              (SND x) = &0)}
                     (\q. phv q (finite_adele_valuation
                                  (ring_of_integers k) q (SND x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CBDRSP_UNIT_IDELES_OUTSIDE_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[CONJUNCT2 th]) THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[CPRODUCT_SUPERSET_EQ]);;

let CBDRSP_APPROX_BOUND = prove
 (`!(k:A ring) (s:(A->bool)->bool)
    (f:adele->complex)
    (phv:(A->bool)->int->complex) (u:(A->bool)->bool) (t:num)
    (x:adele).
        number_field k /\ ring_unit (adele_ring k) x /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
             ~(q IN s)
             ==> phv q (&0) = Cx(&1)) /\
        FINITE u /\
        (!q. q IN u
             ==> prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
                 ~(q IN s))
        ==> norm(if x IN unit_ideles_outside k (s UNION u)
                 then f(idele_part_at k s x) *
                      cproduct u
                       (\q. if abs(finite_adele_valuation
                                     (ring_of_integers k) q (SND x)) <= &t
                            then phv q (finite_adele_valuation
                                         (ring_of_integers k) q (SND x))
                            else Cx(&0))
                 else Cx(&0)) <=
            norm(f(idele_part_at k s x)) *
            product {q | prime_ideal (ring_of_integers k) q /\
                         ~(q = {ring_0 k}) /\ ~(q IN s) /\
                         ~(finite_adele_valuation (ring_of_integers k) q
                             (SND x) = &0)}
                    (\q. norm(phv q (finite_adele_valuation
                                      (ring_of_integers k) q (SND x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CBDRSP_UNIT_IDELES_OUTSIDE_SUPPORT) THEN
  ASM_SMT_TAC[REAL_LE_MUL; NORM_POS_LE; PRODUCT_POS_LE;
    COMPLEX_NORM_MUL; REAL_LE_LMUL; NORM_CPRODUCT; PRODUCT_LE_SUPERSET;
    COMPLEX_NORM_CX]);;

(* ------------------------------------------------------------------------- *)
(* Families of two-sided series with first term 1: if the finite products    *)
(* of the sums of the norms are bounded, the sums minus 1 are a summable     *)
(* family (so their unordered product exists), and along any exhaustion      *)
(* un of the index set there are truncation levels lev n >= n such that the  *)
(* products over un n of the sums truncated to abs i <= lev n tend to the    *)
(* unordered product.                                                        *)
(* ------------------------------------------------------------------------- *)

let CBDRSP_TWO_SIDED_FAMILY_SUMMABLE = prove
 (`!(t:B->bool) (phv:B->int->complex) b.
        (!q. q IN t
             ==> phv q (&0) = Cx(&1) /\
                 real_summable (from 0) (\n. norm(phv q (&n))) /\
                 real_summable (from 1) (\n. norm(phv q (--(&n))))) /\
        (!u. FINITE u /\ u SUBSET t
             ==> product u
                  (\q. real_infsum (from 0) (\n. norm(phv q (&n))) +
                       real_infsum (from 1) (\n. norm(phv q (--(&n)))))
                 <= b)
        ==> family_summable t
             (\q. (infsum (from 0) (\n. phv q (&n)) +
                   infsum (from 1) (\n. phv q (--(&n)))) - Cx(&1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hyp") (LABEL_TAC "bnd")) THEN
  REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN EXISTS_TAC `b:real` THEN
  X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `!p. &1 + x <= p /\ p <= b ==> x <= b`) THEN
  EXISTS_TAC
   `product u
     (\q. &1 + norm((infsum (from 0) (\n. (phv:B->int->complex) q (&n)) +
                     infsum (from 1) (\n. phv q (--(&n)))) - Cx(&1)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_ADD_1_GE_SUM THEN ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  REMOVE_THEN "bnd" (MP_TAC o SPEC `u:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> y <= b ==> x <= b`) THEN
  MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:B` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `(phv:B->int->complex) q` CBDRSP_TWO_SIDED_BOUND) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; CONV_TAC NORM_ARITH]);;

let CBDRSP_TRUNCATION_LEVELS = prove
 (`!(t:B->bool) (phv:B->int->complex) (un:num->B->bool) z.
        (!q. q IN t
             ==> real_summable (from 0) (\n. norm(phv q (&n))) /\
                 real_summable (from 1) (\n. norm(phv q (--(&n))))) /\
        ((\q. infsum (from 0) (\n. phv q (&n)) +
              infsum (from 1) (\n. phv q (--(&n)))) family_products z) t /\
        (!n. FINITE(un n) /\ un n SUBSET t /\ un n SUBSET un(n + 1)) /\
        (!q. q IN t ==> ?n. q IN un n)
        ==> ?lev. (!n. n <= lev n) /\
                  ((\n. cproduct (un n)
                         (\q. vsum {i | abs i <= &(lev n)} (phv q))) --> z)
                  sequentially`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hyp")
   (CONJUNCTS_THEN2 (LABEL_TAC "z")
     (CONJUNCTS_THEN2 (LABEL_TAC "un") (LABEL_TAC "cov")))) THEN
  SUBGOAL_THEN
   `!n. ?l. n <= l /\
            dist(cproduct (un n)
                  (\q. vsum {i | abs i <= &l} ((phv:B->int->complex) q)),
                 cproduct (un n)
                  (\q. infsum (from 0) (\n. phv q (&n)) +
                       infsum (from 1) (\n. phv q (--(&n))))) <
            inv(&n + &1)`
  MP_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`sequentially`;
      `\(q:B) (l:num). vsum {i:int | abs i <= &l} ((phv:B->int->complex) q)`;
      `\q:B. infsum (from 0) (\n. (phv:B->int->complex) q (&n)) +
             infsum (from 1) (\n. phv q (--(&n)))`;
      `(un:num->B->bool) n`] LIM_CPRODUCT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[CBDRSP_TWO_SIDED_LIM];
      ALL_TAC] THEN
    REWRITE_TAC[LIM_SEQUENTIALLY] THEN
    DISCH_THEN(MP_TAC o SPEC `inv(&n + &1)`) THEN
    ASM_SMT_TAC[REAL_LT_INV_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `lev:num->num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "levd")) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LIM_TRANSFORM THEN
  EXISTS_TAC
   `\n. cproduct ((un:num->B->bool) n)
         (\q. infsum (from 0) (\n. (phv:B->int->complex) q (&n)) +
              infsum (from 1) (\n. phv q (--(&n))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LIM_NULL_COMPARISON THEN
    EXISTS_TAC `\n. inv(&n + &1)` THEN
    ASM_SMT_TAC[SEQ_HARMONIC_OFFSET; ALWAYS_EVENTUALLY; dist; DIST_SYM];
    ASM_SMT_TAC[FAMILY_PRODUCTS_SEQUENTIALLY]]);;

(* ------------------------------------------------------------------------- *)
(* PART 2, the main theorem: the complex Euler factorization of              *)
(* integrals over the ideles.                                                *)
(* ------------------------------------------------------------------------- *)

let S_PART_MEASURE_INTEGRAL_MUL_FAMILY_PRODUCT = prove
 (`!(k:A ring)
    (m:adele measure_space)
    (s:(A->bool)->bool)
    (f:adele->complex)
    (phv:(A->bool)->int->complex).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        FINITE s /\
        (!q. q IN s
             ==> prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})) /\
        measure_integrable (s_part_measure k s m) f /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
             ~(q IN s)
             ==> phv q (&0) = Cx(&1) /\
                 real_summable (from 0) (\n. norm(phv q (&n))) /\
                 real_summable (from 1) (\n. norm(phv q (--(&n))))) /\
        (?b. !u. FINITE u /\
                 (!q. q IN u
                      ==> prime_ideal (ring_of_integers k) q /\
                          ~(q = {ring_0 k}) /\ ~(q IN s))
                 ==> product u
                      (\q. (real_infsum (from 0) (\n. norm(phv q (&n))) +
                            real_infsum (from 1)
                             (\n. norm(phv q (--(&n)))))) <= b)
        ==> measure_integrable m
              (\a. f(idele_part_at k s a) *
                   cproduct
                    {q | prime_ideal (ring_of_integers k) q /\
                         ~(q = {ring_0 k}) /\ ~(q IN s) /\
                         ~(finite_adele_valuation (ring_of_integers k) q
                             (SND a) = &0)}
                    (\q. phv q (finite_adele_valuation
                                 (ring_of_integers k) q (SND a)))) /\
            ?z. ((\q. (infsum (from 0) (\n. phv q (&n)) +
                       infsum (from 1) (\n. phv q (--(&n)))))
                 family_products z)
                {q | prime_ideal (ring_of_integers k) q /\
                     ~(q = {ring_0 k}) /\ ~(q IN s)} /\
                measure_integral m
                  (\a. f(idele_part_at k s a) *
                       cproduct
                        {q | prime_ideal (ring_of_integers k) q /\
                             ~(q = {ring_0 k}) /\ ~(q IN s) /\
                             ~(finite_adele_valuation (ring_of_integers k) q
                                 (SND a) = &0)}
                        (\q. phv q (finite_adele_valuation
                                     (ring_of_integers k) q (SND a)))) =
                measure_integral (s_part_measure k s m) f * z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (n,t) -> LABEL_TAC n t)
     (zip ["nf"; "haar"; "fins"; "sprime"; "fint"; "hyp"; "bnd"]
          (CONJUNCTS th))) THEN
  REMOVE_THEN "bnd" (X_CHOOSE_THEN `b:real` (LABEL_TAC "bnd")) THEN
  SUBGOAL_THEN
   `measure_carrier m = {x | ring_unit (adele_ring (k:A ring)) x}`
  (LABEL_TAC "car") THENL
   [USE_THEN "haar" MP_TAC THEN
    SIMP_TAC[haar_measure; left_invariant_measure; UNIT_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{q | prime_ideal (ring_of_integers (k:A ring)) q /\
          ~(q = {ring_0 k}) /\ ~(q IN s)}`;
    `\q. infsum (from 0) (\n. (phv:(A->bool)->int->complex) q (&n)) +
         infsum (from 1) (\n. phv q (--(&n)))`]
   FAMILY_PRODUCTS_ABSCONV) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CBDRSP_TWO_SIDED_FAMILY_SUMMABLE THEN
    EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET];
    DISCH_THEN(X_CHOOSE_THEN `z:complex` (LABEL_TAC "z" o CONJUNCT1))] THEN
  MP_TAC(ISPEC
   `{q | prime_ideal (ring_of_integers (k:A ring)) q /\
         ~(q = {ring_0 k}) /\ ~(q IN s)}`
   COUNTABLE_AS_ASCENDING_FINITE) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [USE_THEN "nf" (MATCH_MP_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] COUNTABLE_SUBSET) o
      MATCH_MP COUNTABLE_NONZERO_PRIME_IDEALS) THEN
    SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `un:num->(A->bool)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "ufin")
     (CONJUNCTS_THEN2 (LABEL_TAC "ustep")
       (CONJUNCTS_THEN2 (LABEL_TAC "uok") (LABEL_TAC "ucov") o
        REWRITE_RULE[UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV; FORALL_AND_THM;
          LEFT_IMP_EXISTS_THM; TAUT `(p <=> q) <=> (p ==> q) /\ (q ==> p)`] o
        GEN_REWRITE_RULE I [EXTENSION])))) THEN
  SUBGOAL_THEN `!i j. i <= j ==> (un:num->(A->bool)->bool) i SUBSET un j`
  (LABEL_TAC "umono") THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
    ASM_REWRITE_TAC[SUBSET_REFL; SUBSET_TRANS];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL CBDRSP_S_PART_MEASURE_INTEGRAL_PART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bint")
   (LABEL_TAC "bval" o SYM)) THEN
  MP_TAC(ISPECL
   [`{q | prime_ideal (ring_of_integers (k:A ring)) q /\
          ~(q = {ring_0 k}) /\ ~(q IN s)}`;
    `phv:(A->bool)->int->complex`; `un:num->(A->bool)->bool`;
    `z:complex`] CBDRSP_TRUNCATION_LEVELS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; SUBSET; ARITH_RULE `n <= n + 1`];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `lev:num->num`
   (CONJUNCTS_THEN2 (LABEL_TAC "levge") (LABEL_TAC "rlim"))) THEN
  REWRITE_TAC[RIGHT_AND_EXISTS_THM] THEN EXISTS_TAC `z:complex` THEN
  USE_THEN "z" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC MEASURE_DOMINATED_CONVERGENCE_EVENTUALLY THEN
  MAP_EVERY EXISTS_TAC
   [`\(n:num) x.
        if x IN unit_ideles_outside (k:A ring) (s UNION un n)
        then f(idele_part_at k s x) *
             cproduct (un n)
              (\q. if abs(finite_adele_valuation (ring_of_integers k) q
                            (SND x)) <= &(lev n)
                   then phv q (finite_adele_valuation (ring_of_integers k) q
                                 (SND x))
                   else Cx(&0))
        else Cx(&0)`;
    `\a. norm(f(idele_part_at (k:A ring) s a):complex) *
         product
          {q | prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
               ~(q IN s) /\
               ~(finite_adele_valuation (ring_of_integers k) q (SND a) = &0)}
          (\q. norm(phv q (finite_adele_valuation (ring_of_integers k) q
                            (SND a)):complex))`;
    `\n:num. measure_integral (s_part_measure (k:A ring) s m) f *
             cproduct (un n)
              (\q. vsum {i | abs i <= &(lev n)}
                        ((phv:(A->bool)->int->complex) q))`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand)
        S_PART_MEASURE_INTEGRAL_MUL_FINPROD_SUP o snd) THEN
    ASM_SMT_TAC[NORM_POS_LE; MEASURE_REAL_INTEGRABLE_NORM; COMPLEX_NORM_CX];
    ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE_INTEGRAL_MUL_CPRODUCT_VALUATION;
      CBDRSP_TRUNCATION_SUM; ETA_AX; IDELE_PART_AT_UNIFORMIZER_MUL;
      RING_UNIT_IN_CARRIER];
    MATCH_MP_TAC LIM_COMPLEX_LMUL THEN USE_THEN "rlim" ACCEPT_TAC;
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:adele` THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC CBDRSP_APPROX_BOUND THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL CBDRSP_UNIT_IDELES_OUTSIDE_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `w = {q | prime_ideal (ring_of_integers (k:A ring)) q /\
               ~(q = {ring_0 k}) /\ ~(q IN s) /\
               ~(finite_adele_valuation (ring_of_integers k) q
                   (SND(x:adele)) = &0)}` THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`un:num->(A->bool)->bool`; `w:(A->bool)->bool`]
      FINITE_SUBSET_INCREASING_SEQUENCE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [EXPAND_TAC "w" THEN ASM_SIMP_TAC[IN_ELIM_THM];
      DISCH_THEN(X_CHOOSE_THEN `n1:num` (LABEL_TAC "n1"))] THEN
    MP_TAC(ISPEC
     `IMAGE (\q. finite_adele_valuation (ring_of_integers (k:A ring)) q
                   (SND(x:adele))) w` FINITE_INT_BOUNDED) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_TAC `n2:num`) THEN
    EXISTS_TAC `n1 + n2:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    EXPAND_TAC "w" THEN MATCH_MP_TAC CBDRSP_APPROX_EQ THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]]);;

the_interface := cbd_rs_euler_saved_interface;;
type_invention_error := cbd_rs_euler_saved_tie;;
