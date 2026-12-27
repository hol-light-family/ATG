(* ========================================================================= *)
(* The auxiliary polynomial (first step of the simultaneous vanishing with a *)
(* target, section 3.4 of the paper): apply the count recipe over a field    *)
(* with several coordinate systems at once; the tests are fewer linear       *)
(* equations than the allowed monomials (ABC_COUNT_SOLVE), so one nonzero    *)
(* polynomial meets the strong vanishing conditions in all systems           *)
(* (ABC_COUNT_AUX_BOUND).                                                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_count_recipe.ml and ABC/abc_count_statement.ml.    *)
(*   ABC_COUNT_AUX_BOUND is polymorphic in the type variables K and I and    *)
(*   quantifies over the fields k:K ring and the finite sets iota:I->bool    *)
(*   (no constant names its statement); the number of the coordinate         *)
(*   systems is CARD iota and the logarithm of s is log(&s) (2 <= s is a     *)
(*   hypothesis); T is the variable Tn. The hypothesis ~(p = 2) comes from   *)
(*   the Witt ring (see ABC/abc_witt_vec.ml). The theorem is cited directly  *)
(*   in ABC/abc_vanishing_target.ml.                                         *)
(* - ABC_COUNT_SOLVE (internal): the polynomials are the f with              *)
(*   ring_polynomial k f over the type V, iota is a finite set of indices,   *)
(*   the linear maps l i are functions to the carrier, additive and          *)
(*   commuting with the scalars (multiplication by poly_const k c) on the    *)
(*   polynomials; the support of f is the set of the m with f m nonzero, and *)
(*   U is a finite set of finitely supported multi-indices.                  *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_count_recipe.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Indicator polynomials and partial sums (internal lemmas).                 *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_SOLVE_IND = prove
 (`!(r:K ring) (a:V->num).
        FINITE(monomial_vars a)
        ==> ring_polynomial r (\m. if m = a then ring_1 r else ring_0 r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_polynomial; ring_powerseries] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[INFINITE];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{a:V->num}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN MESON_TAC[]]);;

let ABC_COUNT_SOLVE_PARTIAL = prove
 (`!(k:K ring) (l:((V->num)->K)->K) (c:(V->num)->K) U.
        (!f. ring_polynomial k f ==> l f IN ring_carrier k) /\
        (!f g. ring_polynomial k f /\ ring_polynomial k g
               ==> l (poly_add k f g) = ring_add k (l f) (l g)) /\
        (!a f. a IN ring_carrier k /\ ring_polynomial k f
               ==> l (poly_mul k (poly_const k a) f) = ring_mul k a (l f)) /\
        (!m. m IN U ==> FINITE(monomial_vars m) /\ c m IN ring_carrier k)
        ==> !tt. FINITE tt /\ tt SUBSET U
                ==> ring_polynomial k (\m. if m IN tt then c m else ring_0
                  k) /\
                    l (\m. if m IN tt then c m else ring_0 k) =
                    ring_sum k tt
                      (\m. ring_mul k (c m)
                             (l (\m'. if m' = m then ring_1 k else ring_0
                               k)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2
    (LABEL_TAC "add") (CONJUNCTS_THEN2 (LABEL_TAC "mul") (LABEL_TAC "U"))))
      THEN
  SUBGOAL_THEN `l (poly_0 k:(V->num)->K) = ring_0 k` ASSUME_TAC THENL
   [SUBGOAL_THEN `poly_add k (poly_0 k) (poly_0 k) = (poly_0 k:(V->num)->K)`
    ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; poly_add; POLY_0] THEN
      SIMP_TAC[RING_ADD_LZERO; RING_0];
      ALL_TAC] THEN
    USE_THEN "add" (MP_TAC o SPECL [`poly_0 k:(V->num)->K`;
                                    `poly_0 k:(V->num)->K`]) THEN
    REWRITE_TAC[RING_POLYNOMIAL_0; ASSUME
     `poly_add k (poly_0 k) (poly_0 k) = (poly_0 k:(V->num)->K)`] THEN
    SUBGOAL_THEN `l (poly_0 k:(V->num)->K) IN ring_carrier k`
      MP_TAC THENL [ASM_SIMP_TAC[RING_POLYNOMIAL_0]; ALL_TAC] THEN
    MATCH_ACCEPT_TAC(RING_RULE
     `x IN ring_carrier (k:K ring) ==> x = ring_add k x x ==> x = ring_0 k`);
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; GSYM POLY_0; RING_SUM_CLAUSES;
                RING_POLYNOMIAL_0] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:V->num`; `tt:(V->num)->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(monomial_vars(x:V->num)) /\ (c:(V->num)->K) x IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\m. if m IN x INSERT tt then (c:(V->num)->K) m else ring_0 k) =
    poly_add k (\m. if m IN tt then c m else ring_0 k)
      (poly_mul k (poly_const k (c x))
         (\m'. if m' = x then ring_1 k else ring_0 k))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[POLY_MUL_CONST; ABC_COUNT_SOLVE_IND] THEN
    ASM_SMT_TAC[poly_add; RING_MUL_RID; RING_ADD_LZERO;
      RING_MUL_RZERO; RING_ADD_RZERO; RING_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL_ADD; RING_SUM_CLAUSES; ABC_COUNT_SOLVE_IND;
               RING_MUL; RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST] THEN
  MATCH_MP_TAC RING_ADD_SYM THEN
  ASM_SIMP_TAC[RING_SUM; RING_MUL; ABC_COUNT_SOLVE_IND]);;

(* ------------------------------------------------------------------------- *)
(* Fewer linear equations than unknowns.                                     *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_SOLVE = prove
 (`!(k:K ring) (iota:I->bool) (U:(V->num)->bool) (l:I->((V->num)->K)->K).
        field k /\ FINITE iota /\ FINITE U /\
        (!m. m IN U ==> FINITE(monomial_vars m)) /\
        CARD iota < CARD U /\
        (!i f. i IN iota /\ ring_polynomial k f ==> l i f IN ring_carrier k) /\
        (!i f g. i IN iota /\ ring_polynomial k f /\ ring_polynomial k g
                 ==> l i (poly_add k f g) = ring_add k (l i f) (l i g)) /\
        (!i c f. i IN iota /\ c IN ring_carrier k /\ ring_polynomial k f
                 ==> l i (poly_mul k (poly_const k c) f) = ring_mul k c (l
                   i f))
        ==> ?f. ring_polynomial k f /\ ~(f = poly_0 k) /\
                {m | ~(f m = ring_0 k)} SUBSET U /\
                !i. i IN iota ==> l i f = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `iota:I->bool`; `U:(V->num)->bool`;
    `\i m. (l:I->((V->num)->K)->K) i
             (\m'. if m' = m then ring_1 k else ring_0 k)`]
   HOMOGENEOUS_SYSTEM_NONTRIVIAL_SOLUTION) THEN
  ASM_SIMP_TAC[ABC_COUNT_SOLVE_IND] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(V->num)->K` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `m0:V->num` STRIP_ASSUME_TAC)
                     (LABEL_TAC "sys")))) THEN
  EXISTS_TAC `\m. if m IN U then (c:(V->num)->K) m else ring_0 k` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ring_polynomial; ring_powerseries] THEN ASM_SMT_TAC[RING_0;
     INFINITE; FINITE_SUBSET];
    DISCH_THEN(MP_TAC o C AP_THM `m0:V->num`) THEN ASM_REWRITE_TAC[POLY_0];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `(l:I->((V->num)->K)->K) i`;
                   `c:(V->num)->K`; `U:(V->num)->bool`]
      ABC_COUNT_SOLVE_PARTIAL) THEN
    ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_SYM; ABC_COUNT_SOLVE_IND]]);;

(* ------------------------------------------------------------------------- *)
(* Restriction to the slots (internal lemmas).                               *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_AUX_SLOTIFY_IN = prove
 (`!(k:K ring) s (f:(num#num->num)->K).
        ring_polynomial k f
        ==> (\m. if monomial_vars m SUBSET abc_count_slot s then f m
                 else ring_0 k) IN ring_carrier(poly_ring k (abc_count_slot
                   s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_POLY_RING_CARRIER; ring_polynomial; ring_powerseries;
              poly_vars] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    ASM_SMT_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[SUBSET; IN_UNIONS; IN_ELIM_THM] THEN MESON_TAC[SUBSET]]);;

let ABC_COUNT_AUX_SLOTIFY_ADD = prove
 (`!(k:K ring) s (f:(num#num->num)->K) g.
        ring_polynomial k f /\ ring_polynomial k g
        ==> (\m. if monomial_vars m SUBSET abc_count_slot s
                 then poly_add k f g m else ring_0 k) =
            poly_add k
              (\m. if monomial_vars m SUBSET abc_count_slot s then f m
                   else ring_0 k)
              (\m. if monomial_vars m SUBSET abc_count_slot s then g m
                   else ring_0 k)`,
  ASM_SMT_TAC[poly_add; RING_ADD_LZERO; RING_0]);;

let ABC_COUNT_AUX_SLOTIFY_CMUL = prove
 (`!(k:K ring) s c (f:(num#num->num)->K).
        c IN ring_carrier k /\ ring_polynomial k f
        ==> (\m. if monomial_vars m SUBSET abc_count_slot s
                 then poly_mul k (poly_const k c) f m else ring_0 k) =
            poly_mul k (poly_const k c)
              (\m. if monomial_vars m SUBSET abc_count_slot s then f m
                   else ring_0 k)`,
  ASM_SMT_TAC[ABC_COUNT_AUX_SLOTIFY_IN; IN_POLY_RING_CARRIER; POLY_MUL_CONST;
    RING_MUL_RZERO]);;

let ABC_COUNT_AUX_SLOTIFY_ID = prove
 (`!(k:K ring) s (f:(num#num->num)->K).
        f IN ring_carrier(poly_ring k (abc_count_slot s))
        ==> (\m. if monomial_vars m SUBSET abc_count_slot s then f m
                 else ring_0 k) = f`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `m:num#num->num` THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`k:K ring`; `s:num`; `f:(num#num->num)->K`;
                 `m:num#num->num`] ABC_COUNT_RECIPE_SUPPORT) THEN
  ASM_REWRITE_TAC[abc_count_exps; IN_ELIM_THM]);;

let ABC_COUNT_AUX_HOM_LINEAR = prove
 (`!(k:K ring) s h.
        ring_homomorphism(poly_ring k (abc_count_slot s),
                          poly_ring k (abc_count_slot s)) h /\
        (!c. c IN ring_carrier k ==> h (poly_const k c) = poly_const k c)
        ==> (!a b. a IN ring_carrier(poly_ring k (abc_count_slot s)) /\
                   b IN ring_carrier(poly_ring k (abc_count_slot s))
                   ==> h (poly_add k a b) = poly_add k (h a) (h b)) /\
            (!c a. c IN ring_carrier k /\
                   a IN ring_carrier(poly_ring k (abc_count_slot s))
                   ==> h (poly_mul k (poly_const k c) a) =
                       poly_mul k (poly_const k c) (h a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  REWRITE_TAC[CONJUNCT2 POLY_RING] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[POLY_CONST]);;

(* ------------------------------------------------------------------------- *)
(* The auxiliary polynomial.                                                 *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_AUX_BOUND = prove
 (`!p s Tn (k:K ring) (iota:I->bool) eps D (c:I->num->num->num->K).
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ field k /\ ring_char k = p /\
        FINITE iota /\
        D = &Tn * &p pow (s - 1) /\
        &12 + &8 * &(CARD iota) <= eps * log(&s) /\ 2 <= s /\
        s EXP 6 <= Tn /\ &0 < eps /\ eps <= &1 / &100 /\
        (!i a b. i IN iota /\ a < 2 /\ b < 2
                 ==> c i a b IN ring_carrier(abc_witt_w p s k))
        ==> ?f. f IN ring_carrier(poly_ring k (abc_count_slot s)) /\
                ~(f = poly_0 k) /\
                abc_witt_homog k (abc_witt_wt p) D f /\
                !i. i IN iota
                    ==> abc_count_strong p s k eps D
                          (abc_count_pull p s k (c i) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> is_eq(concl th) && lhs(concl th) = `D:real`)) THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `eps:real`; `&Tn * &p pow (s - 1)`;
                 `&1 + &(CARD(iota:I->bool))`; `Tn:num`]
    (INST_TYPE [`:K`,`:A`] ABC_COUNT_RECIPE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `(&12 + &8 * &(CARD(iota:I->bool))) pow 2` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_LE_POW_2];
        ASM_SMT_TAC[REAL_POW_LE2]];
      MP_TAC(SPEC `CARD(iota:I->bool)` REAL_POS) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:(num#num->num)->bool`
   (X_CHOOSE_THEN `B:(num#(num#num->num))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "wt") (LABEL_TAC "vanish"))))))))) THEN
  MP_TAC(ISPECL
   [`k:K ring`;
    `(iota:I->bool) CROSS (B:(num#(num#num->num))->bool)`;
    `U:(num#num->num)->bool`;
    `\iq:I#(num#(num#num->num)). \f:(num#num->num)->K.
        abc_count_pow_x p s k (FST(SND iq))
          (abc_count_pull p s k (c (FST iq))
             (\m. if monomial_vars m SUBSET abc_count_slot s then f m
                  else ring_0 k))
          (SND(SND iq))`] ABC_COUNT_SOLVE) THEN
  CONV_TAC(ONCE_DEPTH_CONV(REWR_CONV FORALL_PAIR_THM)) THEN
  ASM_SIMP_TAC[IN_CROSS; FINITE_CROSS; CARD_CROSS] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[ABC_COUNT_ENC_EXPS_FINITE];
      ASM_SMT_TAC[REAL_OF_NUM_MUL];
      MAP_EVERY X_GEN_TAC [`i:I`; `q:num#(num#num->num)`;
                           `f:(num#num->num)->K`] THEN STRIP_TAC THEN
      MATCH_MP_TAC POLY_MONOMIAL_IN_CARRIER THEN
      EXISTS_TAC `abc_count_slot s` THEN
      ASM_SIMP_TAC[ABC_COUNT_POW_X_SLOT; ABC_COUNT_PULL_SLOT;
        ABC_COUNT_AUX_SLOTIFY_IN];
      MAP_EVERY X_GEN_TAC [`i:I`; `q:num#(num#num->num)`;
                           `f:(num#num->num)->K`; `g:(num#num->num)->K`] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[ABC_COUNT_AUX_SLOTIFY_ADD] THEN
      MP_TAC(ISPECL [`k:K ring`; `s:num`;
                     `abc_count_pull p s (k:K ring)
                       ((c:I->num->num->num->K) i)`]
        ABC_COUNT_AUX_HOM_LINEAR) THEN
      ASM_SIMP_TAC[ABC_COUNT_PULL_HOMOMORPHISM; ABC_COUNT_PULL_C] THEN
      MP_TAC(ISPECL [`k:K ring`; `s:num`;
                     `abc_count_pow_x p s (k:K ring)
                       (FST(q:num#(num#num->num)))`]
        ABC_COUNT_AUX_HOM_LINEAR) THEN
      ASM_SIMP_TAC[ABC_COUNT_POW_X_HOMOMORPHISM; ABC_COUNT_POW_X_C] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT1 th; ABC_COUNT_AUX_SLOTIFY_IN;
                                         ABC_COUNT_PULL_SLOT]) THEN
      REWRITE_TAC[poly_add];
      MAP_EVERY X_GEN_TAC [`i:I`; `q:num#(num#num->num)`; `a:K`;
                           `f:(num#num->num)->K`] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[ABC_COUNT_AUX_SLOTIFY_CMUL] THEN
      MP_TAC(ISPECL [`k:K ring`; `s:num`;
                     `abc_count_pull p s (k:K ring)
                       ((c:I->num->num->num->K) i)`]
        ABC_COUNT_AUX_HOM_LINEAR) THEN
      ASM_SIMP_TAC[ABC_COUNT_PULL_HOMOMORPHISM; ABC_COUNT_PULL_C] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2 th;
        ABC_COUNT_AUX_SLOTIFY_IN]) THEN
      MP_TAC(ISPECL [`k:K ring`; `s:num`;
                     `abc_count_pow_x p s (k:K ring)
                       (FST(q:num#(num#num->num)))`]
        ABC_COUNT_AUX_HOM_LINEAR) THEN
      ASM_SIMP_TAC[ABC_COUNT_POW_X_HOMOMORPHISM; ABC_COUNT_POW_X_C] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2 th; ABC_COUNT_AUX_SLOTIFY_IN;
                                         ABC_COUNT_PULL_SLOT]) THEN
      MATCH_MP_TAC TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY THEN
      EXISTS_TAC `abc_count_slot s` THEN ASM_SIMP_TAC[ABC_COUNT_POW_X_SLOT;
        ABC_COUNT_PULL_SLOT; ABC_COUNT_AUX_SLOTIFY_IN]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(num#num->num)->K` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "kill"))))) THEN
  SUBGOAL_THEN `(f:(num#num->num)->K) IN ring_carrier(poly_ring k
    (abc_count_slot s))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_POLY_RING_CARRIER; poly_vars; SUBSET; IN_UNIONS;
      IN_ELIM_THM] THEN
    UNDISCH_TAC `U SUBSET abc_count_exps s` THEN
    UNDISCH_TAC `{m | ~((f:(num#num->num)->K) m = ring_0 k)} SUBSET U` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; abc_count_exps] THEN MESON_TAC[SUBSET];
    ALL_TAC] THEN
  EXISTS_TAC `f:(num#num->num)->K` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[abc_witt_homog; abc_witt_on_supp]; ALL_TAC] THEN
  ASM_SMT_TAC[ABC_COUNT_AUX_SLOTIFY_ID]);;
