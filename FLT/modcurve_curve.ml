(* ========================================================================= *)
(* The power series modular_jnum of FLT/modcurve_jq.ml as a q-expansion:     *)
(* for z in the upper half-plane and q = nome (&1) z, the series of the      *)
(* terms c_m q^m, with c_m the m-th coefficient of modular_jnum, has the sum *)
(* q j(z) (MODULAR_JQ_JINV_SUMS). Proof: the coefficients of q j and those   *)
(* of modular_jnum have the same Cauchy product with those of                *)
(* prod_(n>=1) (1 - q^n)^24, the coefficients of E_4^3, and the constant     *)
(* coefficient of that product is 1.                                         *)
(*                                                                           *)
(* The needs lines load files of algebra and analysis first, then            *)
(* FLT/modcurve_jq.ml and the modular-form files.                            *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 78 theorems of this file is kept.    *)

needs "Library/ring_det.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/integral_primes.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/pidmodules.ml";;
needs "Algebra/integral_extensions.ml";;
needs "Library/galois.ml";;
needs "ANT/decomposition.ml";;
needs "FLT/dvrextension.ml";;
needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/fieldtheory.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/tensor.ml";;
needs "Algebra/localization.ml";;

needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "FLT/laurentfield.ml";;
needs "ANT/integral.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/dedekind_struct.ml";;
needs "Algebra/completion.ml";;
needs "Algebra/vectorspaces.ml";;
needs "Permutation/permuted.ml";;
needs "Multivariate/metric.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/mf_modpolymin.ml";;
needs "FLT/mf_jexpansion.ml";;
needs "FLT/mf_etaunit.ml";;
needs "FLT/mf_dedpsi.ml";;

let MODULAR_JQ_JINV_SUMS = prove
 (`!z. z IN upper_halfplane
       ==> ((\m. Cx(real_of_int(coeff m modular_jnum)) * nome (&1) z pow m)
            sums (nome (&1) z * klein_j z)) (from 0)`,
  (SUBGOAL_THEN `!(f:num->int) (m:num). real_of_int(isum (0..m) f) =
                  sum (0..m) (\i. real_of_int(f i))` ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[ISUM_CLAUSES_NUMSEG; SUM_CLAUSES_NUMSEG; LE_0; int_add_th];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!(p:(1->num)->int) (q:(1->num)->int).
      (\n. real_of_int(coeff n
         (ring_mul (powser_ring integer_ring (:1)) p q))) =
      rpowser_mul (\n. real_of_int(coeff n p)) (\n. real_of_int(coeff n q))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rpowser_mul; POWSER_RING; COEFF_POLY_MUL;
                    INTEGER_RING_SUM; INTEGER_RING; int_mul_th];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(\n. real_of_int(coeff n (ring_1 (powser_ring integer_ring (:1))))) =
    (\n. if n = 0 then &1 else &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; POWSER_RING; COEFF_POLY_1; INTEGER_RING] THEN
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[int_of_num_th];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!(p:(1->num)->int) (k:num).
      (\n. real_of_int(coeff n
         (ring_pow (powser_ring integer_ring (:1)) p k))) =
      rpowser_pow (\n. real_of_int(coeff n p)) k`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow; rpowser_pow];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(\n. real_of_int(coeff n (\m:1->num.
       ring_product (powser_ring integer_ring (:1)) (1..m one)
        (\j. ring_sub (powser_ring integer_ring (:1))
              (ring_1 (powser_ring integer_ring (:1)))
              (ring_pow (powser_ring integer_ring (:1))
                 (poly_var integer_ring one) j)) m))) = dedekind_eta_unit`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!N. (\n. real_of_int(coeff n
        (ring_product (powser_ring integer_ring (:1)) (1..N)
          (\j. ring_sub (powser_ring integer_ring (:1))
                (ring_1 (powser_ring integer_ring (:1)))
                (ring_pow (powser_ring integer_ring (:1))
                   (poly_var integer_ring one) j))))) = eta_partial N`
    MP_TAC THENL
     [INDUCT_TAC THENL
       [ASM_REWRITE_TAC[RING_PRODUCT_CLAUSES_NUMSEG; ARITH_EQ; eta_partial];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RING_PRODUCT_CLAUSES_NUMSEG;
                      IN_POWSER_RING_CARRIER_COEFF;
        INTEGER_RING; IN_UNIV;
         ARITH_RULE `!n:num. 1 <= SUC n`; eta_partial] THEN
      AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; POWSER_RING_CLAUSES; COEFF_POLY_SUB;
                  COEFF_POLY_1; COEFF_POLY_VARPOW; INTEGER_RING] THEN
      REWRITE_TAC[ring_sub; INTEGER_RING] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[dedekind_eta_unit; COEFF];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(\n. real_of_int(coeff n (\m:1->num. if m one = 0 then (&1:int)
          else &240 * &(nsum {d | d divides m one} (\d. d EXP 3))))) =
    (\n. if n = 0 then &1 else &240 * &(divisor_sum 3 n))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[COEFF; divisor_sum];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!a:num->real. rpowser_pow a 3 =
                   rpowser_mul a (rpowser_mul a a)`
  ASSUME_TAC THENL
   [REWRITE_TAC[num_CONV `3`; num_CONV `2`; rpowser_pow; RPOWSER_POW_1];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rpowser_mul (\n. real_of_int(coeff n modular_jnum))
      (rpowser_pow dedekind_eta_unit 24) =
    rpowser_mul (\n. if n = 0 then &1 else &240 * &(divisor_sum 3 n))
     (rpowser_mul (\n. if n = 0 then &1 else &240 * &(divisor_sum 3 n))
                  (\n. if n = 0 then &1 else &240 * &(divisor_sum 3 n)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul (powser_ring integer_ring (:1)) modular_jnum
       (ring_pow (powser_ring integer_ring (:1))
        (\m:1->num.
          ring_product (powser_ring integer_ring (:1)) (1..m one)
           (\j. ring_sub (powser_ring integer_ring (:1))
                 (ring_1 (powser_ring integer_ring (:1)))
                 (ring_pow (powser_ring integer_ring (:1))
                    (poly_var integer_ring one) j)) m) 24) =
      ring_pow (powser_ring integer_ring (:1))
       (\m:1->num. if m one = 0 then (&1:int)
          else &240 * &(nsum {d | d divides m one} (\d. d EXP 3))) 3`
    MP_TAC THENL
     [REWRITE_TAC[modular_jnum] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      W(fun (_,w) -> SUBGOAL_THEN
        (mk_comb(`ring_unit (powser_ring integer_ring (:1))`, rand(lhand w)))
        ASSUME_TAC) THENL
       [MATCH_MP_TAC RING_UNIT_POW THEN
        ASM_SIMP_TAC[RING_UNIT_POWSER_RING; IN_POWSER_RING_CARRIER_COEFF;
          INTEGER_RING; IN_UNIV] THEN
        REWRITE_TAC[NUMSEG_CLAUSES; ARITH_EQ; RING_PRODUCT_CLAUSES;
                    POWSER_RING_CLAUSES; poly_1; poly_const; monomial_1;
                    RING_UNIT_1];
        ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_RID;
          IN_POWSER_RING_CARRIER_COEFF; INTEGER_RING; IN_UNIV]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM
      `\p:(1->num)->int. (\n. real_of_int(coeff n p))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!(x:num->real) (y:num->real) (d:num->real).
      d 0 = &1 /\ rpowser_mul x d = rpowser_mul y d ==> x = y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; rpowser_mul] THEN
    STRIP_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o
      check (is_eq o snd o dest_forall o concl)) THEN
    DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)
      (SPEC `n:num` num_CASES) THEN
    ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; SUB_REFL; REAL_MUL_RID] THEN
    MATCH_MP_TAC(REAL_ARITH `!(a:real) (b:real) (u:real) (v:real).
      a = b ==> a + u = b + v ==> u = v`) THEN
    ASM_SMT_TAC[SUM_EQ_NUMSEG];
    ALL_TAC]) THEN
  (MP_TAC QJ_INTEGRAL THEN REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN
   `rpowser_mul c (rpowser_pow dedekind_eta_unit 24) =
    rpowser_mul (\n. if n = 0 then &1 else &240 * &(divisor_sum 3 n))
     (rpowser_mul (\n. if n = 0 then &1 else &240 * &(divisor_sum 3 n))
                  (\n. if n = 0 then &1 else &240 * &(divisor_sum 3 n)))`
  ASSUME_TAC THENL
   [ABBREV_TAC `e =
    (\n. if n = 0 then (&1:real) else &240 * &(divisor_sum 3 n))`
     THEN
    SUBGOAL_THEN
     `!(f:complex->complex) (g:complex->complex) (a:num->real) (b:num->real).
        qexp1 f /\ qexp1 g /\ qcoefficient (&1) f = (\n. Cx(a n)) /\
        qcoefficient (&1) g = (\n. Cx(b n))
        ==> qexp1 (\z. f z * g z) /\
            qcoefficient (&1) (\z. f z * g z) = (\n. Cx(rpowser_mul a b n))`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPEC_ALL QEXP1_MUL) THEN
      ASM_REWRITE_TAC[rpowser_mul; GSYM CX_MUL; VSUM_CX];
      ALL_TAC] THEN
    MP_TAC(SPEC `24` QEXP1_ETA_UNIT_POW) THEN REWRITE_TAC[ARITH] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `qexp1 (eisenstein_e 4) /\
        qcoefficient (&1) (eisenstein_e 4) = (\n. Cx(e n))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "e" THEN
      SIMP_TAC[QEXP1_EISNORM; ARITH; FUN_EQ_THM; QCOEFF_E4_SIGMA];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `qexp1 (\z. nome (&1) z * klein_j z) /\
      qcoefficient (&1) (\z. nome (&1) z * klein_j z) = (\n. Cx(c n))`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[QEXP1_QJ; FUN_EQ_THM]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o ISPECL
                [`eisenstein_e 4`; `eisenstein_e 4`; `e:num->real`;
                                 `e:num->real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o ISPECL
                [`eisenstein_e 4`; `\z. eisenstein_e 4 z * eisenstein_e 4 z`;
                                 `e:num->real`; `rpowser_mul e e`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; BETA_TAC THEN STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o ISPECL [`\z. nome (&1) z * klein_j z`;
       `\z. cexp(ldelta(nome (&1) z)) pow 24`; `c:num->real`;
       `rpowser_pow dedekind_eta_unit 24`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; BETA_TAC THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (\z. (nome (&1) z * klein_j z) *
                       cexp(ldelta(nome (&1) z)) pow 24) =
      qcoefficient (&1)
          (\z. eisenstein_e 4 z * eisenstein_e 4 z * eisenstein_e 4 z)`
    MP_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[klein_j; MODULAR_DISCRIMINANT_LDELTA; CEXP_N] THEN
      MP_TAC(SPECL [`&1:real`; `z:complex`] NOME_NZ) THEN
      MP_TAC(SPEC `ldelta(nome (&1) z)` CEXP_NZ) THEN CONV_TAC COMPLEX_FIELD;
      ASM_REWRITE_TAC[FUN_EQ_THM; CX_INJ]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `c = (\n. real_of_int(coeff n modular_jnum))` ASSUME_TAC THENL
   [ASM_SMT_TAC[QCOEFF_DELTA_ETA; QCOEFF_DELTA_0_1; CX_INJ];
    ALL_TAC]) THEN
  (MP_TAC QEXP1_QJ THEN ASM_REWRITE_TAC[qexp1]));;
