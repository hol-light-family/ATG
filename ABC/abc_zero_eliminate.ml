(* ========================================================================= *)
(* One step of the projection lemma of section 3: start at level k with a    *)
(* nonzero polynomial of degree at most a p^k and index at least p^k at the  *)
(* points of interest (abc_zero_good), end at level k - 1 with a replaced    *)
(* by abc_zero_rise (CARD(:V)) a, keeping the full Witt length. First a      *)
(* Wronskian kills the derivations of slot k at a controlled cost in index   *)
(* (ABC_ZERO_ELIMINATE, ABC_ZERO_ELIMINATE_SET, ABC_ZERO_ELIMINATE_ALL with  *)
(* a power for room), then further base derivatives kill the base            *)
(* derivations cheaply (ABC_ZERO_KILL_BASE), which allows a p-th root        *)
(* (ABC_ZERO_DESCEND).                                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_zero_tangent.ml, ABC/abc_zero_wronskian.ml and     *)
(*   ABC/abc_zero_statement.ml. The field is r:K ring with field r (the      *)
(*   letter k is the level and the slot index); the real bound of the index  *)
(*   in abc_zero_good is rr. A set of points is S:(V->num->K)->bool, and the *)
(*   statements assume the typing of its elements (every z i in the carrier  *)
(*   of abc_witt_w p s r). abc_zero_good p s r S d rr f is a predicate with  *)
(*   three conjuncts (f is not zero, the degree bound d, the index bound rr  *)
(*   at the points of S); the typing f IN ring_carrier(abc_witt_wp r s) is   *)
(*   a separate hypothesis and conclusion.                                   *)
(* - The levels k, l are numbers with k < s and k = l + 1; p^k is the real   *)
(*   &p pow k; the costs are abc_zero_jump and abc_zero_rise; the number of  *)
(*   the variables is CARD(:V) with FINITE(:V).                              *)
(* - The hypotheses on the field are field r (perfect_field r in             *)
(*   ABC_ZERO_DESCEND) and ring_char r = p; that the Witt length is not      *)
(*   zero is ~(s = 0).                                                       *)
(* - Inherited from the Witt ring (ABC/abc_witt_vec.ml): the statements      *)
(*   assume ~(p = 2).                                                        *)
(* - Internal lemmas: ABC_ZERO_GOOD_MONO, _GOOD_POW, _GOOD_ROOT,             *)
(*   ABC_ZERO_ELIM_DEG_D, _DEG_D_LE, _LOW_D, _PRESERVE, _LAST, _VANISH,      *)
(*   ABC_ZERO_ELIMINATE_SET, ABC_ZERO_ELIMINATE_ALL and ABC_ZERO_KILL_BASE.  *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_witt_determinant.ml";;
needs "ABC/abc_witt_translate_bounds.ml";;
needs "ABC/abc_zero_statement.ml";;
needs "ABC/abc_zero_tangent.ml";;
needs "ABC/abc_zero_wronskian.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Degree and index bounds along a set of points.                            *)
(* ------------------------------------------------------------------------- *)

let abc_zero_good = new_definition
 `abc_zero_good p s (r:K ring) (S:(V->num->K)->bool) (d:real) (rr:real)
                (f:(V#num->num)->K) <=>
        ~(f = poly_0 r) /\
        abc_witt_deg r (abc_witt_wt p) d f /\
        !z. z IN S
            ==> abc_witt_low r (abc_witt_wt p) rr (abc_witt_shift p s r z f)`;;

(* ------------------------------------------------------------------------- *)
(* Good bounds under powers, roots and tangent derivations (internal).       *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_ELIM_WP_POW = prove
 (`!(r:K ring) s (f:(V#num->num)->K) n.
        ring_pow (abc_witt_wp r s) f n = poly_pow r f n`,
  REWRITE_TAC[abc_witt_wp; POLY_RING_CLAUSES]);;

let ABC_ZERO_ELIM_WP_0 = prove
 (`!(r:K ring) s.
        ring_0 (abc_witt_wp r s:((V#num->num)->K) ring) = poly_0 r`,
  REWRITE_TAC[abc_witt_wp; POLY_RING_CLAUSES]);;

let ABC_ZERO_ELIM_WP_POLY = prove
 (`!(r:K ring) s (f:(V#num->num)->K).
        f IN ring_carrier(abc_witt_wp r s)
        ==> ring_polynomial r f /\ f IN ring_carrier(poly_ring r (:V#num))`,
  SIMP_TAC[abc_witt_wp; POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]);;

let ABC_ZERO_ELIM_WP_DOMAIN = prove
 (`!(r:K ring) s.
        integral_domain r
        ==> integral_domain(abc_witt_wp r s:((V#num->num)->K) ring)`,
  SIMP_TAC[abc_witt_wp; INTEGRAL_DOMAIN_POLY_RING]);;

let ABC_ZERO_ELIM_WP_INCLUSION = prove
 (`!(r:K ring) s.
        ring_homomorphism(abc_witt_wp r s:((V#num->num)->K) ring,
                          poly_ring r (:V#num)) (\x. x)`,
  ASM_SIMP_TAC[ring_homomorphism; abc_witt_wp; POLY_RING_CLAUSES; SUBSET;
    FORALL_IN_IMAGE; IN_ELIM_THM; SUBSET_UNIV]);;

let ABC_ZERO_ELIM_DET_WP = prove
 (`!(r:K ring) s (t:num->bool) (M:num->num->(V#num->num)->K).
        FINITE t /\
        (!i j. i IN t /\ j IN t ==> M i j IN ring_carrier(abc_witt_wp r s))
        ==> ring_det (abc_witt_wp r s) t M =
            ring_det (poly_ring r (:V#num)) t M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`abc_witt_wp (r:K ring) s:((V#num->num)->K) ring`;
                 `poly_ring (r:K ring) (:V#num)`; `\x:(V#num->num)->K. x`;
                 `t:num->bool`; `M:num->num->(V#num->num)->K`]
    RING_DET_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[ABC_ZERO_ELIM_WP_INCLUSION; ETA_AX]);;

let ABC_ZERO_ELIM_D_WP = prove
 (`!p s (r:K ring) (i:V) k f.
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s)
        ==> abc_zero_d p s r i k f IN ring_carrier(abc_witt_wp r s)`,
  ASM_SIMP_TAC[abc_zero_d; ABC_WITT_INV_DERIV_WP]);;

let ABC_ZERO_ELIM_ITER_WP = prove
 (`!p s (r:K ring) (i:V) k n f.
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s)
        ==> ITER n (abc_zero_d p s r i k) f IN ring_carrier(abc_witt_wp r s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ITER; ABC_ZERO_ELIM_D_WP]);;

let ABC_ZERO_ELIM_D_0 = prove
 (`!p s (r:K ring) (i:V) k.
        prime p /\ ~(p = 2)
        ==> abc_zero_d p s r i k (poly_0 r) = poly_0 r`,
  ASM_SMT_TAC[poly_0; ABC_ZERO_D_C; RING_0]);;

let ABC_ZERO_ELIM_D_POW = prove
 (`!p s (r:K ring) (i:V) k f n.
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s) /\
        abc_zero_d p s r i k f = poly_0 r
        ==> abc_zero_d p s r i k (poly_pow r f n) = poly_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM(ISPECL [`r:K ring`; `s:num`] ABC_ZERO_ELIM_WP_POW)] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:K ring`; `i:V`; `k:num`]
    ABC_ZERO_D_DERIVATION) THEN
  ASM_REWRITE_TAC[abc_zero_derivation] THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN ASM_SMT_TAC[ring_pow;
    abc_witt_wp; POLY_RING_CLAUSES; poly_1; ABC_ZERO_D_C; RING_1; RING_POW;
    RING_MUL_RZERO; RING_ADD_LZERO]);;

let ABC_ZERO_GOOD_MONO = prove
 (`!p s (r:K ring) (S:(V->num->K)->bool) d rr d' rr' f.
        abc_zero_good p s r S d rr f /\ d <= d' /\ rr' <= rr
        ==> abc_zero_good p s r S d' rr' f`,
  REWRITE_TAC[abc_zero_good] THEN
  MESON_TAC[ABC_WITT_DEG_MONO; ABC_WITT_LOW_MONO]);;

let ABC_ZERO_ELIM_SHIFT_POW = prove
 (`!p s (r:K ring) (z:V->num->K) f n.
        prime p /\ ~(p = 2) /\ (!j. z j IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_shift p s r z (poly_pow r f n) =
            poly_pow r (abc_witt_shift p s r z f) n`,
  ASM_SMT_TAC[ABC_ZERO_ELIM_WP_POW; ABC_WITT_RING_HOMOMORPHISM_SHIFT;
    RING_HOMOMORPHISM_POW]);;

let ABC_ZERO_GOOD_POW = prove
 (`!p s (r:K ring) (S:(V->num->K)->bool) d rr f n.
        prime p /\ ~(p = 2) /\ integral_domain r /\
        (!z. z IN S ==> !j. z j IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\ abc_zero_good p s r S d rr f
        ==> poly_pow r f n IN ring_carrier(abc_witt_wp r s) /\
            abc_zero_good p s r S (&n * d) (&n * rr) (poly_pow r f n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_zero_good] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_ZERO_ELIM_WP_POW; RING_POW];
    ASM_SMT_TAC[INTEGRAL_DOMAIN_POW_EQ_0; ABC_ZERO_ELIM_WP_DOMAIN;
      ABC_ZERO_ELIM_WP_POW; ABC_ZERO_ELIM_WP_0];
    MATCH_MP_TAC ABC_WITT_DEG_POW THEN ASM_SIMP_TAC[ABC_ZERO_ELIM_WP_POLY];
    ASM_SMT_TAC[ABC_ZERO_ELIM_SHIFT_POW; ABC_WITT_LOW_POW;
      ABC_ZERO_ELIM_WP_POLY; ABC_WITT_SHIFT_WP]]);;

let ABC_ZERO_GOOD_ROOT = prove
 (`!p s (r:K ring) (S:(V->num->K)->bool) d rr g.
        prime p /\ ~(p = 2) /\ integral_domain r /\ ring_char r = p /\
        (!z. z IN S ==> !j. z j IN ring_carrier(abc_witt_w p s r)) /\
        g IN ring_carrier(abc_witt_wp r s) /\
        abc_zero_good p s r S (&p * d) (&p * rr) (poly_pow r g p)
        ==> abc_zero_good p s r S d rr g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_zero_good] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(poly_pow r (g:(V#num->num)->K) p = poly_0
     r)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`poly_ring (r:K ring) (:V#num)`; `p:num`] RING_POW_ZERO)
      THEN
    ASM_SMT_TAC[POLY_RING_CLAUSES; PRIME_IMP_NZ];
    ASM_SIMP_TAC[ABC_WITT_DEG_OF_FROBENIUS; ABC_ZERO_ELIM_WP_POLY];
    ASM_SMT_TAC[ABC_WITT_LOW_OF_FROBENIUS; ABC_ZERO_ELIM_WP_POLY;
      ABC_WITT_SHIFT_WP; ABC_ZERO_ELIM_SHIFT_POW]]);;

let ABC_ZERO_ELIM_DEG_D = prove
 (`!p s (r:K ring) (i:V) k d f n.
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_deg r (abc_witt_wt p) d f
        ==> abc_witt_deg r (abc_witt_wt p) (d - &n * &p pow k)
              (ITER n (abc_zero_d p s r i k) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ITER] THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_SUB_RZERO]; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [ABC_ZERO_D_APPLY] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:K ring`; `d - &n * &p pow k`;
                 `ITER n (abc_zero_d p s (r:K ring) (i:V) k) f`;
                 `monomial_var(i:V,k:num)`] ABC_WITT_DEG_INV_DERIV) THEN
  ASM_SMT_TAC[ABC_ZERO_ELIM_ITER_WP; ABC_WITT_WEIGHT_MONOMIAL_VAR;
    abc_witt_wt]);;

let ABC_ZERO_ELIM_DEG_D_LE = prove
 (`!p s (r:K ring) (i:V) k d f n.
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_deg r (abc_witt_wt p) d f
        ==> abc_witt_deg r (abc_witt_wt p) d (ITER n (abc_zero_d p s r i k)
          f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_DEG_MONO THEN
  EXISTS_TAC `d - &n * &p pow k` THEN
  ASM_SMT_TAC[ABC_ZERO_ELIM_DEG_D; REAL_LE_MUL; REAL_POW_LE]);;

let ABC_ZERO_ELIM_LOW_D = prove
 (`!p s (r:K ring) (i:V) k (z:V->num->K) rr f n.
        prime p /\ ~(p = 2) /\ (!j. z j IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_low r (abc_witt_wt p) rr (abc_witt_shift p s r z f)
        ==> abc_witt_low r (abc_witt_wt p) (rr - &n * &p pow k)
              (abc_witt_shift p s r z (ITER n (abc_zero_d p s r i k) f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ITER] THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_SUB_RZERO]; ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [ABC_ZERO_D_APPLY] THEN
  ASM_SIMP_TAC[ABC_WITT_SHIFT_INV_DERIV; ABC_ZERO_ELIM_ITER_WP] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:K ring`; `rr - &n * &p pow k`;
                 `abc_witt_shift p s r (z:V->num->K)
                    (ITER n (abc_zero_d p s (r:K ring) (i:V) k) f)`;
                 `monomial_var(i:V,k:num)`] ABC_WITT_LOW_INV_DERIV) THEN
  ASM_SMT_TAC[ABC_ZERO_ELIM_ITER_WP; ABC_WITT_SHIFT_WP;
    ABC_WITT_WEIGHT_MONOMIAL_VAR; abc_witt_wt]);;

let ABC_ZERO_ELIM_PRESERVE = prove
 (`!p s (r:K ring) (i:V) k (j:V) l f n.
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s) /\
        abc_zero_d p s r j l f = poly_0 r
        ==> abc_zero_d p s r j l (ITER n (abc_zero_d p s r i k) f) = poly_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_SMT_TAC[ITER; ABC_ZERO_COMMUTE_D; ABC_ZERO_ELIM_ITER_WP;
    ABC_ZERO_ELIM_D_0]);;

let ABC_ZERO_ELIM_LAST = prove
 (`!(g:B->B) z f a.
        g z = z /\ ~(f = z) /\ ITER a g f = z
        ==> ?n. n < a /\ ~(ITER n g f = z) /\ !m. n < m ==> ITER m g f = z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `\m. ITER m (g:B->B) f = z` num_WOP) THEN
  REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(m0 = 0:num)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ITER];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((a:num) < m0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `m0 - 1:num` THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~((a:num) < m0)`; `~(m0 = 0:num)`] THEN ARITH_TAC;
    ASM_SMT_TAC[];
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `m = (m - m0) + m0:num` SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`m0 - 1 < m:num`; `~(m0 = 0:num)`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM ITER_ADD; ITER_FIXPOINT]]);;

let ABC_ZERO_ELIM_VANISH = prove
 (`!p s (r:K ring) (i:V) k a f.
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_deg r (abc_witt_wt p) (&a * &p pow k) f
        ==> ITER (a + 1) (abc_zero_d p s r i k) f = poly_0 r`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_HIGH_EQ_ZERO THEN
  EXISTS_TAC `abc_witt_wt p:V#num->real` THEN
  EXISTS_TAC `&a * &p pow k - &(a + 1) * &p pow k` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_LOW_HIGH; ABC_WITT_LOW_ANY; ABC_WITT_WT_NONNEG;
     REAL_POW_LT; PRIME_IMP_NZ];
    MATCH_MP_TAC ABC_ZERO_ELIM_DEG_D THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Elimination of one tangent component by a Wronskian.                      *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_ELIMINATE = prove
 (`!p s (r:K ring) (S:(V->num->K)->bool) f rr a k l i.
        prime p /\ ~(p = 2) /\ field r /\ ring_char r = p /\
        k < s /\ k = l + 1 /\
        (!z. z IN S ==> !j. z j IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        abc_zero_good p s r S (&a * &p pow k) rr f
        ==> ?g. g IN ring_carrier(abc_witt_wp r s) /\
                abc_zero_good p s r S (&(abc_zero_jump a) * &p pow k)
                  (rr - &a * &p pow l) g /\
                abc_zero_d p s r i k g = poly_0 r /\
                !j. abc_zero_d p s r j k f = poly_0 r
                    ==> abc_zero_d p s r j k g = poly_0 r`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `(k:num) = l + 1` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "abc_zero_good"
    with Failure _ -> false)) THEN
  REWRITE_TAC[abc_zero_good] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`abc_zero_d p s (r:K ring) (i:V) (l + 1)`;
                 `poly_0 (r:K ring):(V#num->num)->K`; `f:(V#num->num)->K`;
                 `a + 1:num`] ABC_ZERO_ELIM_LAST) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_ZERO_ELIM_D_0; ABC_ZERO_ELIM_VANISH];
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`abc_witt_wp (r:K ring) s:((V#num->num)->K) ring`;
                 `abc_zero_d p s (r:K ring) (i:V) l`;
                 `abc_zero_d p s (r:K ring) (i:V) (l + 1)`;
                 `p:num`; `f:(V#num->num)->K`; `n:num`]
    ABC_ZERO_WRONSKIAN_KILL) THEN
  REWRITE_TAC[ABC_ZERO_ELIM_WP_0] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_ZERO_ELIM_WP_DOMAIN; ABC_ZERO_D_DERIVATION;
     FIELD_IMP_INTEGRAL_DOMAIN; ABC_ZERO_ITERATE_D];
    STRIP_TAC] THEN
  EXISTS_TAC
   `ring_det (abc_witt_wp (r:K ring) s) {x:num | x < n + 1}
      (\x y. ITER x (abc_zero_d p s r (i:V) l)
               (ITER y (abc_zero_d p s r i (l + 1)) (f:(V#num->num)->K)))` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_DET];
      FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[ABC_ZERO_ELIM_DET_WP; FINITE_NUMSEG_LT;
                   ABC_ZERO_ELIM_ITER_WP] THEN
      MATCH_MP_TAC ABC_WITT_DEG_MONO THEN
      EXISTS_TAC `sum {x:num | x < n + 1} (\y. &a * &p pow (l + 1))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ABC_WITT_DEG_DET THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        ASM_SMT_TAC[ABC_WITT_WP_IN_FULL_TB; ABC_ZERO_ELIM_ITER_WP;
          ABC_ZERO_ELIM_DEG_D_LE];
        SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
        ASM_SMT_TAC[abc_zero_jump; REAL_OF_NUM_MUL; REAL_MUL_ASSOC;
          REAL_LE_RMUL; REAL_POW_LE]];
      X_GEN_TAC `z:V->num->K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`abc_witt_wp (r:K ring) s:((V#num->num)->K) ring`;
        `abc_witt_wp (r:K ring) s:((V#num->num)->K) ring`;
        `abc_witt_shift p s (r:K ring) (z:V->num->K)`; `{x:num | x < n + 1}`;
        `\x y. ITER x (abc_zero_d p s r (i:V) l)
                 (ITER y (abc_zero_d p s r i (l + 1)) (f:(V#num->num)->K))`]
       RING_DET_HOMOMORPHISM) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[ABC_WITT_RING_HOMOMORPHISM_SHIFT; FINITE_NUMSEG_LT;
                     ABC_ZERO_ELIM_ITER_WP];
        DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `!x y. abc_witt_shift p s (r:K ring) (z:V->num->K)
                (ITER x (abc_zero_d p s r (i:V) l)
                  (ITER y (abc_zero_d p s r i (l + 1)) (f:(V#num->num)->K)))
              IN ring_carrier(abc_witt_wp r s)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[ABC_WITT_SHIFT_WP; ABC_ZERO_ELIM_ITER_WP]; ALL_TAC] THEN
      ASM_SIMP_TAC[ABC_ZERO_ELIM_DET_WP; FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC ABC_WITT_LOW_DET_COL THEN EXISTS_TAC `0:num` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; ABC_WITT_WT_NONNEG] THEN
      REPEAT CONJ_TAC THENL
       [ARITH_TAC;
        REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_WP_IN_FULL_TB THEN
        EXISTS_TAC `s:num` THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `x:num` THEN DISCH_TAC THEN REWRITE_TAC[ITER] THEN
        MATCH_MP_TAC ABC_WITT_LOW_MONO THEN
        EXISTS_TAC `rr - &x * &p pow l` THEN CONJ_TAC THENL
         [MATCH_MP_TAC ABC_ZERO_ELIM_LOW_D THEN ASM_SIMP_TAC[];
          REWRITE_TAC[REAL_ARITH `rr - a <= rr - b <=> b <= a`] THEN
          ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE]]];
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `j:V` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`abc_witt_wp (r:K ring) s:((V#num->num)->K) ring`;
      `abc_zero_d p s (r:K ring) (j:V) (l + 1)`; `{x:num | x < n + 1}`;
      `\x y. ITER x (abc_zero_d p s r (i:V) l)
               (ITER y (abc_zero_d p s r i (l + 1)) (f:(V#num->num)->K))`]
     ABC_ZERO_KILLED_DET) THEN
    ASM_SIMP_TAC[ABC_ZERO_ELIM_WP_0; FINITE_NUMSEG_LT; ABC_ZERO_D_DERIVATION;
      ABC_ZERO_ELIM_ITER_WP; ABC_ZERO_ELIM_PRESERVE]]);;

let ABC_ZERO_DOUBLE_LE_JUMP = prove
 (`!a. a + a <= abc_zero_jump a`,
  ASM_SMT_TAC[abc_zero_jump; LE_SQUARE_REFL]);;

let ABC_ZERO_DOUBLE_ITERATE_LE_RISE = prove
 (`!n a. 2 * ITER n abc_zero_jump a <= abc_zero_rise n a`,
  ASM_SMT_TAC[abc_zero_rise]);;

(* ------------------------------------------------------------------------- *)
(* Elimination along a set, powers for room, killing the base (internal).    *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_ELIMINATE_SET = prove
 (`!p s (r:K ring) (S:(V->num->K)->bool) f rr a k l.
        prime p /\ ~(p = 2) /\ field r /\ ring_char r = p /\
        k < s /\ k = l + 1 /\
        (!z. z IN S ==> !j. z j IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        abc_zero_good p s r S (&a * &p pow k) rr f
        ==> !t. FINITE t
                ==> ?g. g IN ring_carrier(abc_witt_wp r s) /\
                        abc_zero_good p s r S
                          (&(ITER (CARD t) abc_zero_jump a) * &p pow k)
                          (rr - &(ITER (CARD t) abc_zero_jump a) * &p pow l)
                          g /\
                        !i:V. i IN t ==> abc_zero_d p s r i k g = poly_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `(k:num) = l + 1` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[CARD_CLAUSES; ITER; ABC_ZERO_GOOD_MONO;
      REAL_LE_MUL; REAL_POW_LE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:V`; `t:V->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `g:(V#num->num)->K` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[CARD_CLAUSES; ITER] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:K ring`; `S:(V->num->K)->bool`;
                 `g:(V#num->num)->K`;
                 `rr - &(ITER (CARD(t:V->bool)) abc_zero_jump a) * &p pow l`;
                 `ITER (CARD(t:V->bool)) abc_zero_jump a`; `l + 1:num`;
                 `l:num`; `i:V`] ABC_ZERO_ELIMINATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(V#num->num)->K` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `q:(V#num->num)->K` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABC_ZERO_GOOD_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`&(abc_zero_jump (ITER (CARD(t:V->bool)) abc_zero_jump a)) *
       &p pow (l + 1)`;
      `(rr - &(ITER (CARD(t:V->bool)) abc_zero_jump a) * &p pow l) -
       &(ITER (CARD(t:V->bool)) abc_zero_jump a) * &p pow l`] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL; REAL_ARITH `rr - y <= (rr - z) - z <=> z + z
      <= y`] THEN
    ASM_SMT_TAC[REAL_ADD_RDISTRIB; REAL_LE_RMUL;
      ABC_ZERO_DOUBLE_LE_JUMP; REAL_POW_LE];
    ASM_SMT_TAC[]]);;

let ABC_ZERO_ELIMINATE_ALL = prove
 (`!p s (r:K ring) (S:(V->num->K)->bool) f a k l.
        prime p /\ ~(p = 2) /\ field r /\ ring_char r = p /\ FINITE(:V) /\
        k < s /\ k = l + 1 /\ abc_zero_rise (CARD(:V)) a <= p /\
        (!z. z IN S ==> !j. z j IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        abc_zero_good p s r S (&a * &p pow k) (&p pow k) f
        ==> ?g. g IN ring_carrier(abc_witt_wp r s) /\
                abc_zero_good p s r S
                  (&(abc_zero_rise (CARD(:V)) a) * &p pow k)
                  ((&(CARD(:V)) + &1) * &p pow k) g /\
                !i:V. abc_zero_d p s r i k g = poly_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `(k:num) = l + 1` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:K ring`; `S:(V->num->K)->bool`;
                 `f:(V#num->num)->K`; `&p pow (l + 1)`; `a:num`;
                 `l + 1:num`; `l:num`] ABC_ZERO_ELIMINATE_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `(:V)`) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(V#num->num)->K` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:K ring`; `S:(V->num->K)->bool`;
                 `&(ITER (CARD(:V)) abc_zero_jump a) * &p pow (l + 1)`;
                 `&p pow (l + 1) -
                  &(ITER (CARD(:V)) abc_zero_jump a) * &p pow l`;
                 `q:(V#num->num)->K`; `2 * (CARD(:V) + 1)`]
    ABC_ZERO_GOOD_POW) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THEN
  EXISTS_TAC `poly_pow r (q:(V#num->num)->K) (2 * (CARD(:V) + 1))` THEN
  ASM_SIMP_TAC[ABC_ZERO_ELIM_D_POW] THEN
  MATCH_MP_TAC ABC_ZERO_GOOD_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`&(2 * (CARD(:V) + 1)) *
     &(ITER (CARD(:V)) abc_zero_jump a) * &p pow (l + 1)`;
    `&(2 * (CARD(:V) + 1)) *
     (&p pow (l + 1) - &(ITER (CARD(:V)) abc_zero_jump a) * &p pow l)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[abc_zero_rise; GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`CARD(:V)`; `a:num`] ABC_ZERO_DOUBLE_ITERATE_LE_RISE) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 <= (&(CARD(:V)) + &1) *
          (&p pow l * (&p - &2 * &(ITER (CARD(:V)) abc_zero_jump a)))`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_POW_LE];
    ASM_SMT_TAC[REAL_POW_ADD]]);;

let ABC_ZERO_KILL_BASE = prove
 (`!p s (r:K ring) (S:(V->num->K)->bool) f d rr k.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\ k < s /\
        (!z. z IN S ==> !j. z j IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        abc_zero_good p s r S d rr f /\
        (!i:V. abc_zero_d p s r i k f = poly_0 r)
        ==> !t. FINITE t
                ==> ?g. g IN ring_carrier(abc_witt_wp r s) /\
                        abc_zero_good p s r S d
                          (rr - &(CARD t) * &p pow k) g /\
                        (!i:V. abc_zero_d p s r i k g = poly_0 r) /\
                        (!i. i IN t ==> abc_zero_d p s r i 0 g = poly_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[CARD_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:V`; `t:V->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `g:(V#num->num)->K` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[CARD_CLAUSES] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "abc_zero_good" &&
        rand(concl th) = `g:(V#num->num)->K`
    with Failure _ -> false)) THEN
  REWRITE_TAC[abc_zero_good] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`abc_zero_d p s (r:K ring) (i:V) 0`;
                 `poly_0 (r:K ring):(V#num->num)->K`; `g:(V#num->num)->K`;
                 `p EXP k`] ABC_ZERO_ELIM_LAST) THEN
  ASM_SIMP_TAC[ABC_ZERO_ELIM_D_0; ABC_ZERO_ITERATE_D_BASE] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ITER n (abc_zero_d p s (r:K ring) (i:V) 0) g` THEN
  ASM_SIMP_TAC[ABC_ZERO_ELIM_ITER_WP; ABC_ZERO_ELIM_DEG_D_LE;
               ABC_ZERO_ELIM_PRESERVE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:V->num->K` THEN DISCH_TAC THEN
    MATCH_MP_TAC ABC_WITT_LOW_MONO THEN
    EXISTS_TAC `(rr - &(CARD(t:V->bool)) * &p pow k) - &n * &p pow 0` THEN
    ASM_SMT_TAC[ABC_ZERO_ELIM_LOW_D; REAL_OF_NUM_POW];
    X_GEN_TAC `j:V` THEN REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THENL
     [ASM_SMT_TAC[ITER];
      ASM_SIMP_TAC[ABC_ZERO_ELIM_PRESERVE]]]);;

(* ------------------------------------------------------------------------- *)
(* The level descent.                                                        *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_DESCEND = prove
 (`!p s (r:K ring) (S:(V->num->K)->bool) f a k l.
        prime p /\ ~(p = 2) /\ perfect_field r /\ ring_char r = p /\
        FINITE(:V) /\ ~(s = 0) /\ k < s /\ k = l + 1 /\
        abc_zero_rise (CARD(:V)) a <= p /\
        (!z. z IN S ==> !j. z j IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        abc_zero_good p s r S (&a * &p pow k) (&p pow k) f
        ==> ?g. g IN ring_carrier(abc_witt_wp r s) /\
                abc_zero_good p s r S
                  (&(abc_zero_rise (CARD(:V)) a) * &p pow l) (&p pow l) g`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `(k:num) = l + 1` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `field(r:K ring) /\ integral_domain r` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PERFECT_FIELD_IMP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:K ring`; `S:(V->num->K)->bool`;
                 `f:(V#num->num)->K`; `a:num`; `l + 1:num`; `l:num`]
    ABC_ZERO_ELIMINATE_ALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(V#num->num)->K` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:K ring`; `S:(V->num->K)->bool`;
                 `q:(V#num->num)->K`;
                 `&(abc_zero_rise (CARD(:V)) a) * &p pow (l + 1)`;
                 `(&(CARD(:V)) + &1) * &p pow (l + 1)`; `l + 1:num`]
    ABC_ZERO_KILL_BASE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `(:V)`) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN
  ASM_SMT_TAC[ABC_ZERO_ROOT_OF_D; ABC_ZERO_GOOD_ROOT; REAL_POW_ADD]);;
