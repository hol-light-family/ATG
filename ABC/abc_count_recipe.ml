(* ========================================================================= *)
(* The number of vanishing conditions (the lemma of section 3.1 of the       *)
(* paper): ABC_COUNT_RECIPE selects a finite set U of monomials of exact     *)
(* weight D to work in and a finite test set B of coefficient positions      *)
(* (e,m), with K times the number of tests below the number of monomials,    *)
(* such that for every linear coordinate change over any coefficient ring of *)
(* characteristic p, killing the tested coefficients of the power            *)
(* substitutions of the pullback suffices for the two vanishing objectives   *)
(* (abc_count_strong). Each test is a single linear equation.                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_count_encoding.ml and ABC/abc_count_pull.ml: the   *)
(*   set U of exponents on the slots is a finite U SUBSET abc_count_exps s,  *)
(*   the set B of pairs (e,m) a finite set of pairs whose second components  *)
(*   are in abc_count_exps s; the support of f is the set of m with f m      *)
(*   nonzero; the coefficient at SND q of the power substitution with the    *)
(*   exponent FST q is abc_count_pow_x p s r (FST q) g (SND q). K is written *)
(*   KK and T is written Tn; the logarithm of s is log(&s) (2 <= s is a      *)
(*   hypothesis).                                                            *)
(* - The rings are the r:A ring on the type variable A of the theorem,       *)
(*   quantified after the existential, so U and B may depend on A (the only  *)
(*   use, in ABC/abc_count_main.ml, is at a single type). Characteristic p   *)
(*   is ring_char r = p; the matrix c has its entries for indices below 2 in *)
(*   the carrier of abc_witt_w p s r.                                        *)
(* - As everywhere with the Witt ring (ABC/abc_witt_vec.ml): ~(p = 2).       *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_count_statement.ml";;
needs "ABC/abc_count_encoding.ml";;
needs "ABC/abc_count_pull_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Effect of the power substitution (auxiliary lemmas).                      *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_RECIPE_SUPPORT = prove
 (`!(r:A ring) s h (m:num#num->num).
        h IN ring_carrier(poly_ring r (abc_count_slot s)) /\ ~(h m = ring_0 r)
        ==> m IN abc_count_exps s`,
  REWRITE_TAC[POLY_RING; poly_vars; abc_count_exps;
              SUBSET; IN_UNIONS; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let ABC_COUNT_RECIPE_HOMOG_POW = prove
 (`!p s (r:A ring) D f e.
        prime p /\ ~(p = 2) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_homog r (abc_witt_wt p) D f
        ==> abc_witt_homog r (abc_count_pow_wt p e) (&e * D)
              (abc_count_pow_x p s r e f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ABC_COUNT_POW_X_ALT] THEN
  MP_TAC(ISPECL
   [`s:num`; `r:A ring`; `r:A ring`; `I:A->A`;
    `\v:num#num. &e * abc_witt_wt p v`; `abc_count_pow_wt p e`; `&e * D`;
    `f:(num#num->num)->A`;
    `abc_count_vec2
       (ring_pow (abc_witt_w p s (poly_ring (r:A ring) (:num#num)))
                 (abc_witt_wx r s 0) e)
       (abc_witt_wx r s 1)`] ABC_WITT_HOMOG_WAEVAL) THEN
  REWRITE_TAC[I_O_ID; RING_HOMOMORPHISM_I] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ABC_COUNT_SLOT_WP; SUBSET];
    ASM_MESON_TAC[POLY_RING_MONO; SUBSET_UNIV; ABC_WITT_W_SLOT_IN_CARRIER;
                  ABC_COUNT_POW_X_VEC_W];
    MATCH_MP_TAC ABC_WITT_HOMOG_SCALED THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[abc_count_vec2] THEN COND_CASES_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `abc_count_pow_wt p e`;
                   `&1`; `abc_witt_wx (r:A ring) s 0`; `e:num`]
      ABC_WITT_W_HOMOG_POW) THEN
    ASM_SMT_TAC[ABC_COUNT_PULL_WX_W2; abc_witt_w_homog; ABC_WITT_SLOT_WX;
      ABC_WITT_HOMOG_X; abc_count_pow_wt; abc_witt_wt];
    ASM_SIMP_TAC[ABC_WITT_SLOT_WX] THEN MATCH_MP_TAC ABC_WITT_HOMOG_X THEN
    REWRITE_TAC[abc_count_pow_wt; abc_witt_wt; ARITH_EQ]]);;

let ABC_COUNT_RECIPE_LOW_POW = prove
 (`!p s (r:A ring) D f e.
        prime p /\ ~(p = 2) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_low r (abc_count_x_wt p) D f
        ==> abc_witt_low r (abc_count_x_wt p) (&e * D)
              (abc_count_pow_x p s r e f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ABC_COUNT_POW_X_ALT] THEN
  MP_TAC(ISPECL
   [`s:num`; `r:A ring`; `r:A ring`; `I:A->A`;
    `\v:num#num. &e * abc_count_x_wt p v`; `abc_count_x_wt p`; `&e * D`;
    `f:(num#num->num)->A`;
    `abc_count_vec2
       (ring_pow (abc_witt_w p s (poly_ring (r:A ring) (:num#num)))
                 (abc_witt_wx r s 0) e)
       (abc_witt_wx r s 1)`] ABC_WITT_LOW_WAEVAL) THEN
  REWRITE_TAC[I_O_ID; RING_HOMOMORPHISM_I] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ABC_COUNT_SLOT_WP; SUBSET];
    ASM_MESON_TAC[POLY_RING_MONO; SUBSET_UNIV; ABC_WITT_W_SLOT_IN_CARRIER;
                  ABC_COUNT_POW_X_VEC_W];
    MATCH_MP_TAC ABC_WITT_LOW_SCALED THEN ASM_REWRITE_TAC[REAL_POS; ETA_AX];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_count_vec2] THEN COND_CASES_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `abc_count_x_wt p`;
                   `&1`; `abc_witt_wx (r:A ring) s 0`; `e:num`]
      ABC_WITT_W_LOW_POW) THEN
    ASM_SMT_TAC[ABC_COUNT_PULL_WX_W2; abc_witt_w_low; ABC_WITT_SLOT_WX;
      ABC_WITT_LOW_X; abc_count_x_wt; abc_witt_wt];
    ASM_SMT_TAC[ABC_WITT_SLOT_WX; ABC_WITT_LOW_X; abc_count_x_wt]]);;

let ABC_COUNT_RECIPE_ENERGY_POW = prove
 (`!p s (r:A ring) D f e.
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_deg r (abc_witt_energy p) D f
        ==> abc_witt_deg r (abc_witt_energy p) D (abc_count_pow_x p s r e f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ABC_COUNT_POW_X_ALT] THEN
  MP_TAC(ISPECL
   [`p:num`; `s:num`; `r:A ring`; `r:A ring`; `I:A->A`;
    `abc_witt_energy p:num#num->real`; `D:real`; `f:(num#num->num)->A`;
    `abc_count_vec2
       (ring_pow (abc_witt_w p s (poly_ring (r:A ring) (:num#num)))
                 (abc_witt_wx r s 0) e)
       (abc_witt_wx r s 1)`] ABC_WITT_DEG_WAEVAL_ENERGY) THEN
  REWRITE_TAC[I_O_ID; RING_HOMOMORPHISM_I] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ABC_COUNT_SLOT_WP; SUBSET];
    ASM_MESON_TAC[POLY_RING_MONO; SUBSET_UNIV; ABC_WITT_W_SLOT_IN_CARRIER;
                  ABC_COUNT_POW_X_VEC_W];
    REWRITE_TAC[abc_count_vec2] THEN
    ASM_SMT_TAC[ABC_WITT_W_ENERGY_WX; ABC_WITT_W_ENERGY_POW;
      ABC_COUNT_PULL_WX_W2]]);;

let ABC_COUNT_RECIPE_XBASE = prove
 (`!s (m:num#num->num).
        ~(s = 0) /\ m IN abc_count_exps s
        ==> abc_witt_weight abc_count_x_base m = &(m(0,0))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_COUNT_ENC_WEIGHT] THEN
  TRANS_TAC EQ_TRANS
   `sum (abc_count_slot s) (\v. if v = (0,0) then &(m(0,0))
                                else &0)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; abc_count_x_base];
    ASM_SIMP_TAC[SUM_DELTA; ABC_COUNT_ENC_BASE_IN]]);;

(* ------------------------------------------------------------------------- *)
(* Vanishing at all violations suffices (internal lemma).                    *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_RECIPE_STRONG = prove
 (`!p s (r:A ring) eps D L g.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\
        &0 < eps /\ &0 <= D /\
        g IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_homog r (abc_witt_wt p) D g /\
        abc_witt_deg r (abc_witt_energy p) L g /\
        (!e m. abc_count_violation p s eps D L e m
               ==> abc_count_pow_x p s r e g m = ring_0 r)
        ==> abc_count_strong p s r eps D g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!e m. 0 < e /\ ~(abc_count_pow_x p s (r:A ring) e g m = ring_0 r)
          ==> m IN abc_count_exps s /\
              ~(if e = 1
                then abc_witt_weight (abc_count_x_wt p) m <
                     abc_count_target eps D
                else &e * abc_count_target eps D <=
                     abc_witt_weight (abc_count_x_wt p) m /\
                     &(m (0,0)) < abc_count_charge eps D e)`
  (LABEL_TAC "hok") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `m IN abc_count_exps s` ASSUME_TAC THENL
     [MATCH_MP_TAC ABC_COUNT_RECIPE_SUPPORT THEN
      ASM_SMT_TAC[ABC_COUNT_POW_X_SLOT];
      ASM_REWRITE_TAC[]] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `abc_count_violation p s eps D L e m`
    MP_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    ASM_REWRITE_TAC[abc_count_violation] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`p:num`; `s:num`; `r:A ring`; `D:real`;
                    `g:(num#num->num)->A`; `e:num`]
        ABC_COUNT_RECIPE_HOMOG_POW) THEN
      ASM_SMT_TAC[abc_witt_homog; abc_witt_on_supp];
      MP_TAC(SPECL [`p:num`; `s:num`; `r:A ring`; `L:real`;
                    `g:(num#num->num)->A`; `e:num`]
        ABC_COUNT_RECIPE_ENERGY_POW) THEN
      ASM_SMT_TAC[abc_witt_deg; abc_witt_on_supp]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_witt_low (r:A ring) (abc_count_x_wt p) ((&1 / &2 - eps / &4) * D)
                 (g:(num#num->num)->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[abc_witt_low; abc_witt_on_supp] THEN
    X_GEN_TAC `m:num#num->num` THEN ASM_SMT_TAC[ABC_COUNT_POW_X_ONE;
      abc_count_target];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[abc_count_strong] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  REWRITE_TAC[abc_witt_low; abc_witt_on_supp] THEN
  X_GEN_TAC `m:num#num->num` THEN DISCH_TAC THEN
  USE_THEN "hok" (MP_TAC o SPECL [`e:num`; `m:num#num->num`]) THEN
  REWRITE_TAC[ASSUME `0 < e`;
              ASSUME `~(abc_count_pow_x p s (r:A ring) e g m = ring_0 r)`] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_COUNT_RECIPE_XBASE] THEN
  ASM_CASES_TAC `e = 1` THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `(m:num#num->num)(0,0)` REAL_POS) THEN
    SUBGOAL_THEN `&0 <= eps * D` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `~(if e = 1
      then abc_witt_weight (abc_count_x_wt p) m < abc_count_target eps D
      else &e * abc_count_target eps D <=
           abc_witt_weight (abc_count_x_wt p) m /\
           &(m (0,0)) < abc_count_charge eps D e)` THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM; REAL_NOT_LT; REAL_NOT_LE] THEN
  MP_TAC(SPECL [`p:num`; `s:num`; `r:A ring`;
                `(&1 / &2 - eps / &4) * D`; `g:(num#num->num)->A`; `e:num`]
    ABC_COUNT_RECIPE_LOW_POW) THEN
  ASM_REWRITE_TAC[abc_witt_low; abc_witt_on_supp] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num#num->num`) THEN
  ASM_REWRITE_TAC[abc_count_target; abc_count_charge] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The count of tests per coordinate system.                                 *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_RECIPE = prove
 (`!p s eps D KK Tn.
        prime p /\ ~(p = 2) /\
        D = &Tn * &p pow (s - 1) /\ &120 * KK <= (eps * log(&s)) pow 2 /\
        2 <= s /\ s EXP 6 <= Tn /\ &0 < eps /\ eps <= &1 / &100 /\ &1 <= KK
        ==> ?U B. FINITE U /\ U SUBSET abc_count_exps s /\
                  FINITE B /\ (!e m. (e,m) IN B ==> m IN abc_count_exps s) /\
                  KK * &(CARD B) < &(CARD U) /\
                  (!m. m IN U ==> abc_witt_weight (abc_witt_wt p) m = D) /\
                  !(r:A ring) f c.
                     ring_char r = p /\
                     f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
                     {m | ~(f m = ring_0 r)} SUBSET U /\
                     (!a b. a < 2 /\ b < 2
                            ==> c a b IN ring_carrier(abc_witt_w p s r)) /\
                     (!q. q IN B
                          ==> abc_count_pow_x p s r (FST q)
                                (abc_count_pull p s r c f) (SND q) =
                              ring_0 r)
                     ==> abc_count_strong p s r eps D
                           (abc_count_pull p s r c f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `d = Tn * p EXP (s - 1)` THEN
  SUBGOAL_THEN `D = &d` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_POW];
    ALL_TAC] THEN
  UNDISCH_THEN `D = &d` SUBST_ALL_TAC THEN
  SUBGOAL_THEN `s EXP 2 * p EXP (s - 1) <= d` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL] THEN
    TRANS_TAC LE_TRANS `s EXP 6` THEN ASM_SMT_TAC[LE_EXP];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < p /\ ~(s = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `s:num`; `d:num`; `eps:real`; `KK:real`]
    ABC_COUNT_PACKING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:real` (X_CHOOSE_THEN `U:(num#num->num)->bool`
    (X_CHOOSE_THEN `B:(num#(num#num->num))->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "inp") (LABEL_TAC "viol"))))))))) THEN
  MAP_EVERY EXISTS_TAC [`U:(num#num->num)->bool`;
                        `B:(num#(num#num->num))->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[abc_count_violation];
    ASM_SMT_TAC[abc_count_input];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "vanish"))))) THEN
  MATCH_MP_TAC ABC_COUNT_RECIPE_STRONG THEN
  EXISTS_TAC `L:real` THEN
  ASM_SIMP_TAC[REAL_POS; REAL_LE_MUL; REAL_POW_LE; ABC_COUNT_PULL_SLOT] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABC_COUNT_HOMOG_PULL THEN ASM_SMT_TAC[abc_witt_homog;
     abc_witt_on_supp; abc_count_input];
    MATCH_MP_TAC ABC_COUNT_ENERGY_PULL THEN ASM_SMT_TAC[abc_witt_deg;
      abc_witt_on_supp; abc_count_input];
    ASM_SMT_TAC[]]);;
