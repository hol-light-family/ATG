(* ========================================================================= *)
(* Further weight bounds (paragraph 3 of the paper): weighted bounds for     *)
(* determinants of polynomial matrices, extracting p-th roots in             *)
(* characteristic p (the support of f^p is p times the support of f), and    *)
(* restriction to the base slots when the weighted degree is below p.        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_defs.ml and ABC/abc_witt_weights_subst.ml.    *)
(* - A square matrix of polynomials is a function M:K->K->(V->num)->A on a   *)
(*   finite index set t (entries for i, j in t in poly_ring r (:V)); its     *)
(*   determinant is ring_det (poly_ring r (:V)) t M (Library/ring_det.ml);   *)
(*   column weights c:K->real are summed over t.                             *)
(* - A domain of characteristic p is r with                                  *)
(*   ring_char r = p /\ integral_domain r. The multi-index p times m is      *)
(*   (\i. p * m i); f^p is poly_pow r f p.                                   *)
(* - ABC_WITT_DEG_EXISTS_BASE: the polynomial g on the base slots is a       *)
(*   polynomial over V (ring_polynomial r g) with                            *)
(*   tr_mv_polynomial_rename r (\i. (i,0)) g = f.                            *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 15 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/ring_det.ml";;
needs "ABC/abc_witt_defs.ml";;
needs "ABC/abc_witt_weights_subst.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_WITT_RING_MUL_POLY_RING = prove
 (`!(r:A ring) (s:V->bool). ring_mul (poly_ring r s) = poly_mul r`,
  REWRITE_TAC[POLY_RING_CLAUSES]);;

let ABC_WITT_SIGN_POLYNOMIAL = prove
 (`!(r:A ring) (q:K->K).
        ring_polynomial r (ring_sign (poly_ring r (:V)) q:(V->num)->A)`,
  ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL; RING_SIGN]);;

let ABC_WITT_PRODUCT_POLYNOMIAL = prove
 (`!(r:A ring) (t:K->bool) (u:K->(V->num)->A).
        ring_polynomial r (ring_product (poly_ring r (:V)) t u)`,
  ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL; RING_PRODUCT]);;

(* ------------------------------------------------------------------------- *)
(* Determinants.                                                             *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_DEG_DET = prove
 (`!(r:A ring) (w:V->real) (t:K->bool) M c.
        FINITE t /\
        (!i j. i IN t /\ j IN t
               ==> M i j IN ring_carrier(poly_ring r (:V)) /\
                   abc_witt_deg r w (c j) (M i j))
        ==> abc_witt_deg r w (sum t c) (ring_det (poly_ring r (:V)) t M)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_det] THEN
  MATCH_MP_TAC ABC_WITT_DEG_SUM THEN
  ASM_SIMP_TAC[FINITE_PERMUTATIONS; IN_ELIM_THM] THEN
  X_GEN_TAC `q:K->K` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_SIGN; RING_PRODUCT]; ALL_TAC] THEN
  REWRITE_TAC[ABC_WITT_RING_MUL_POLY_RING] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_ADD_LID] THEN
  MATCH_MP_TAC ABC_WITT_DEG_MUL THEN
  REWRITE_TAC[ABC_WITT_SIGN_POLYNOMIAL; ABC_WITT_PRODUCT_POLYNOMIAL] THEN
  ASM_SMT_TAC[ring_sign; POLY_RING_CLAUSES; ABC_WITT_DEG_NEG; ABC_WITT_DEG_ONE; SUM_PERMUTE;
    ABC_WITT_DEG_PROD; o_THM; PERMUTES_IN_IMAGE]);;

let ABC_WITT_LOW_DET_COL = prove
 (`!(r:A ring) (w:V->real) d (t:K->bool) M j.
        FINITE t /\ (!i. &0 <= w i) /\ j IN t /\
        (!i k. i IN t /\ k IN t ==> M i k IN ring_carrier(poly_ring r (:V))) /\
        (!i. i IN t ==> abc_witt_low r w d (M i j))
        ==> abc_witt_low r w d (ring_det (poly_ring r (:V)) t M)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_det] THEN
  MATCH_MP_TAC ABC_WITT_LOW_SUM THEN
  ASM_SIMP_TAC[FINITE_PERMUTATIONS; IN_ELIM_THM] THEN
  X_GEN_TAC `q:K->K` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_SIGN; RING_PRODUCT]; ALL_TAC] THEN
  REWRITE_TAC[ABC_WITT_RING_MUL_POLY_RING] THEN
  MATCH_MP_TAC ABC_WITT_LOW_MUL_LEFT THEN
  ASM_REWRITE_TAC[ABC_WITT_SIGN_POLYNOMIAL; ABC_WITT_PRODUCT_POLYNOMIAL] THEN
  SUBGOAL_THEN `d = sum t (\i. if (q:K->K) i = j then d else &0)`
  (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th]) THENL
   [MP_TAC(ISPECL [`\k:K. if k = j then d else &0`; `q:K->K`; `t:K->bool`]
      SUM_PERMUTE) THEN
    ASM_REWRITE_TAC[o_DEF; SUM_DELTA];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_WITT_LOW_PROD; PERMUTES_IN_IMAGE; ABC_WITT_LOW_ANY]);;

let ABC_WITT_POLY_COEFF_CARRIER = prove
 (`!(r:A ring) (f:(V->num)->A) m.
        ring_polynomial r f ==> f m IN ring_carrier r`,
  SIMP_TAC[ring_polynomial; ring_powerseries]);;

let ABC_WITT_FROBENIUS_COEFF = prove
 (`!p (r:A ring) (f:(V->num)->A) m.
        prime p /\ ring_char r = p /\ ring_polynomial r f
        ==> poly_pow r f p (\i. p * m i) = ring_pow r (f m) p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:(V->num)->A) IN ring_carrier(poly_ring r (:V))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,r) (\c:A. ring_pow r c p)` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(poly_ring r (:V),poly_ring r (:V))
                  (\x:(V->num)->A. poly_pow r x p)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `poly_ring (r:A ring) (:V)` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[RING_CHAR_POLY_RING; ring_endomorphism; GSYM POLY_POW_ALT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_pow r f p =
    poly_extend (r,poly_ring r (:V)) (\c. poly_const r (ring_pow r c p))
                (\i:V. poly_pow r (poly_var r i) p:(V->num)->A) f`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:V)`; `(:V)`;
                   `\c:A. (poly_const r:A->(V->num)->A) (ring_pow r c p)`;
                   `\i:V. poly_pow r (poly_var r i) p:(V->num)->A`;
                   `\x:(V->num)->A. poly_pow r x p`; `f:(V->num)->A`]
      POLY_EXTEND_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `(\c:A. (poly_const r:A->(V->num)->A) (ring_pow r c p)) =
                      poly_const r o (\c. ring_pow r c p)` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_POLY_CONST];
        ASM_SMT_TAC[RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_POLY_CONST; POLY_POW_ALT]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[poly_extend] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_SUM o rator o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_PRODUCT; POLY_CONST; RING_POW;
     ABC_WITT_POLY_COEFF_CARRIER; ring_polynomial];
    DISCH_THEN SUBST1_TAC THEN BETA_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_sum (r:A ring) {m':V->num | ~((f:(V->num)->A) m' = ring_0 r)} (\m'. if m'
    = m then ring_pow r (f m) p else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:V->num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `FINITE(monomial_vars(n:V->num))` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_polynomial; ring_powerseries; INFINITE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:(V->num)->A) n IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABC_WITT_POLY_COEFF_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABC_WITT_RING_MUL_POLY_RING; POLY_MUL_CONST; RING_POW;
      ABC_WITT_PRODUCT_POLYNOMIAL] THEN
    ASM_SIMP_TAC[POLY_POW_ALT; RING_POW_POW; POLY_VAR_UNIV; POLY_RING_PRODUCT_VAR_POW;
      SUBSET_UNIV] THEN
    SUBGOAL_THEN `(\i:V. if i IN monomial_vars n then p * n i else 0) =
                  (\i. p * n i)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; monomial_vars; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[FUN_EQ_THM; EQ_MULT_LCANCEL; RING_MUL_RID; RING_MUL_RZERO; RING_POW];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_POW; ABC_WITT_POLY_COEFF_CARRIER; RING_POW_ZERO]]);;

(* ------------------------------------------------------------------------- *)
(* p-th roots in characteristic p.                                           *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_SMUL_MEM_SUPPORT_FROBENIUS = prove
 (`!p (r:A ring) (f:(V->num)->A) m.
        prime p /\ integral_domain r /\ ring_char r = p /\ ring_polynomial r f
        ==> (~(poly_pow r f p (\i. p * m i) = ring_0 r) <=>
             ~(f m = ring_0 r))`,
  ASM_SMT_TAC[ABC_WITT_FROBENIUS_COEFF; INTEGRAL_DOMAIN_POW_EQ_0; ABC_WITT_POLY_COEFF_CARRIER;
    PRIME_IMP_NZ]);;
let ABC_WITT_WEIGHT_MONOMIAL_SMUL = prove
 (`!(w:V->real) n (m:V->num).
        ~(n = 0)
        ==> abc_witt_weight w (\i. n * m i) = &n * abc_witt_weight w m`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[abc_witt_weight; monomial_vars; MULT_EQ_0;
    GSYM REAL_OF_NUM_MUL; GSYM REAL_MUL_ASSOC; SUM_LMUL]);;

let ABC_WITT_DEG_OF_FROBENIUS = prove
 (`!p (r:A ring) (w:V->real) d f.
        prime p /\ integral_domain r /\ ring_char r = p /\
        ring_polynomial r f /\ abc_witt_deg r w (&p * d) (poly_pow r f p)
        ==> abc_witt_deg r w d f`,
  ASM_SMT_TAC[PRIME_IMP_NZ; abc_witt_deg; abc_witt_on_supp; ABC_WITT_SMUL_MEM_SUPPORT_FROBENIUS;
    ABC_WITT_WEIGHT_MONOMIAL_SMUL; REAL_LE_LMUL_EQ]);;
let ABC_WITT_LOW_OF_FROBENIUS = prove
 (`!p (r:A ring) (w:V->real) d f.
        prime p /\ integral_domain r /\ ring_char r = p /\
        ring_polynomial r f /\ abc_witt_low r w (&p * d) (poly_pow r f p)
        ==> abc_witt_low r w d f`,
  ASM_SMT_TAC[PRIME_IMP_NZ; abc_witt_low; abc_witt_on_supp; ABC_WITT_SMUL_MEM_SUPPORT_FROBENIUS;
    ABC_WITT_WEIGHT_MONOMIAL_SMUL; REAL_LE_LMUL_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Variables and base slots.                                                 *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_WEIGHT_BASE_EMBED = prove
 (`!p (n:V->num).
        abc_witt_weight (abc_witt_wt p) (\v:V#num. if SND v = 0 then n (FST v) else 0) =
        abc_witt_weight (\i. &1) n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_witt_weight] THEN
  SUBGOAL_THEN `monomial_vars (\v:V#num. if SND v = 0 then n (FST v) else 0) = IMAGE (\i:V. (i,0)) (monomial_vars n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; monomial_vars; IN_ELIM_THM;
                IN_IMAGE; PAIR_EQ] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_IMAGE; SUM_EQ; o_THM; abc_witt_wt; real_pow]);;

let ABC_WITT_DEG_EXISTS_BASE = prove
 (`!p s (r:A ring) d (f:(V#num->num)->A).
        prime p /\ ~(s = 0) /\ f IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_deg r (abc_witt_wt p) d f /\ d < &p
        ==> ?g. ring_polynomial r g /\
                tr_mv_polynomial_rename r (\i:V. (i,0)) g = f /\
                abc_witt_deg r (\i. &1) d g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_polynomial r (f:(V#num->num)->A)` ASSUME_TAC THENL
   [UNDISCH_TAC `f IN ring_carrier(abc_witt_wp (r:A ring) s:((V#num->num)->A)ring)` THEN
    SIMP_TAC[abc_witt_wp; POLY_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m:V#num->num. ~((f:(V#num->num)->A) m = ring_0 r)
                ==> !v. ~(SND v = 0) ==> m v = 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:V#num->num` THEN DISCH_TAC THEN X_GEN_TAC `v:V#num` THEN
    DISCH_TAC THEN MATCH_MP_TAC(ARITH_RULE `~(1 <= n) ==> n = 0`) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `FINITE(monomial_vars(m:V#num->num))` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_polynomial; ring_powerseries; INFINITE];
      ALL_TAC] THEN
    SUBGOAL_THEN `abc_witt_weight (abc_witt_wt p) (m:V#num->num) <= d`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[abc_witt_deg; abc_witt_on_supp];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`abc_witt_wt p:V#num->real`; `m:V#num->num`; `v:V#num`]
      ABC_WITT_NSMUL_LE_WEIGHT) THEN
    ASM_SIMP_TAC[abc_witt_wt; REAL_POW_LE; REAL_POS] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&(p:num) <= x /\ w <= d /\ d < &p ==> ~(x <= w)`) THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `g = \n:V->num. (f:(V#num->num)->A) (\v:V#num. if SND v = 0 then n (FST v) else 0)` THEN
  SUBGOAL_THEN `!n1 n2:V->num. (\v:V#num. if SND v = 0 then n1 (FST v) else 0) = (\v:V#num. if SND v = 0 then n2 (FST v) else 0) ==> n1 = n2` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN DISCH_TAC THEN
    X_GEN_TAC `i:V` THEN FIRST_X_ASSUM(MP_TAC o SPEC `(i:V,0)`) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial r (g:(V->num)->A)` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN
    UNDISCH_TAC `ring_polynomial r (f:(V#num->num)->A)` THEN
    REWRITE_TAC[ring_polynomial; ring_powerseries] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `n:V->num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `INFINITE(monomial_vars(n:V->num))` THEN
      REWRITE_TAC[INFINITE; CONTRAPOS_THM] THEN DISCH_TAC THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `IMAGE FST (monomial_vars (\v:V#num. if SND v = 0 then n (FST v) else 0)):V->bool` THEN
      ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; monomial_vars; IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `i:V` THEN DISCH_TAC THEN EXISTS_TAC `(i:V,0)` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`\n:V->num. (\v:V#num. if SND v = 0 then n (FST v) else 0)`;
                     `{m:V#num->num | ~((f:(V#num->num)->A) m = ring_0 r)}`]
        FINITE_IMAGE_INJ) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  EXISTS_TAC `g:(V->num)->A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n':V#num->num` THEN
    MP_TAC(ISPECL [`r:A ring`; `\i:V. (i,0)`; `g:(V->num)->A`; `n':V#num->num`]
      TR_MV_POLYNOMIAL_RENAME_INJ_APPLY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV; PAIR_EQ];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
    SUBGOAL_THEN `!w:V#num. (?i. w = (i,0)) <=> SND w = 0` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THENL
     [EXPAND_TAC "g" THEN AP_TERM_TAC THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[]];
    EXPAND_TAC "g" THEN REWRITE_TAC[abc_witt_deg; abc_witt_on_supp] THEN
    X_GEN_TAC `n:V->num` THEN ASM_SMT_TAC[ABC_WITT_WEIGHT_BASE_EMBED; abc_witt_deg;
      abc_witt_on_supp]]);;
