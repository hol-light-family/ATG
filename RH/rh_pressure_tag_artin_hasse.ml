(* ========================================================================= *)
(* The Artin-Hasse exponential exp(sum of T^(p^j) / p^j) over a field K of   *)
(* characteristic 0 (rh_artin_hasse_series), and its integrality: every      *)
(* coefficient has absolute value at most 1 for a nonarchimedean absolute    *)
(* value with |p| < 1 (RH_ARTIN_HASSE_INTEGRAL; proved with the Dwork        *)
(* criterion rather than the Euler product).                                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - K is NOT specialized to Q (it contains Dwork pi, as in                 *)
(*    RH/rh_pressure_tag_data.ml): a ring k:B ring, with field k and         *)
(*    ring_char k = 0 as hypotheses of the theorems; n in K is               *)
(*    ring_of_num k n, and the inverse of x is ring_inv k x.                 *)
(*  - Univariate power series over k are functions (1->num)->B as in         *)
(*    Library/ringtheory.ml; the coefficient of index n is its constant      *)
(*    coeff n; the constant coefficient is the value at monomial_1, as in    *)
(*    RH/rh_pressure_tag_exp.ml.                                             *)
(*  - The exponential series is rh_powser_exp of                             *)
(*    RH/rh_pressure_tag_data.ml; substitution and the condition for it      *)
(*    are rh_powser_subst and rh_powser_has_subst of                         *)
(*    RH/rh_pressure_tag_exp.ml.                                             *)
(*  - The logarithm of the Artin-Hasse exponential is                        *)
(*    rh_artin_hasse_log_series k q, and rh_artin_hasse_series k q =         *)
(*    rh_powser_subst k (log series) (exp).                                  *)
(*  - A nonarchimedean absolute value of K is                                *)
(*    nonarchimedean_absolute_value k v (ANT/dedekind_absolute.ml); that p   *)
(*    is prime is the hypothesis prime p.                                    *)
(*  - RH_ARTIN_HASSE_CONSTANT_COEFF_SERIES: the constant coefficient of the  *)
(*    Artin-Hasse exponential is 1.                                          *)
(*  - Proof of RH_ARTIN_HASSE_INTEGRAL (helpers RH_ARTIN_HASSE_...): the     *)
(*    functional equation expand(F) * exp(pX) = F^p                          *)
(*    (RH_ARTIN_HASSE_SERIES_EQ) and the Dwork criterion                     *)
(*    (RH_ARTIN_HASSE_DWORK, with _FROBENIUS and _COEFF_ERROR). expand(f)    *)
(*    is written out as the series \m. if p divides m one then               *)
(*    coeff (m one DIV p) f else ring_0 k; the criterion is applied to the   *)
(*    subring {b / d | b integer, d not divisible by p} of k                 *)
(*    (RH_ARTIN_HASSE_ZP_SUBRING, with the Fermat little theorem             *)
(*    RH_ARTIN_HASSE_ZP_FERMAT).                                             *)
(*                                                                           *)
(* Overload priority: prioritize_num (stated in the preamble).               *)
(* ========================================================================= *)
(* Pruned for this repository: 50 of the 52 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_tag_valuation.ml";;
needs "RH/rh_pressure_tag_exp.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The logarithm of the Artin-Hasse exponential.                             *)
(* ------------------------------------------------------------------------- *)

let rh_artin_hasse_log_series = new_definition
 `rh_artin_hasse_log_series (k:B ring) (q:num) =
    \m:1->num. if ?j. m one = q EXP j
               then ring_inv k (ring_of_num k (m one))
               else ring_0 k`;;

let RH_ARTIN_HASSE_COEFF_LOG_SERIES = prove
 (`!(k:B ring) q n.
        coeff n (rh_artin_hasse_log_series k q) =
        if ?j. n = q EXP j then ring_inv k (ring_of_num k n) else ring_0 k`,
  REWRITE_TAC[coeff; rh_artin_hasse_log_series]);;

let RH_ARTIN_HASSE_CONSTANT_COEFF_LOG_SERIES = prove
 (`!(k:B ring) q. rh_artin_hasse_log_series k q monomial_1 = ring_0 k`,
  REWRITE_TAC[rh_artin_hasse_log_series; monomial_1; RING_OF_NUM_0;
              RING_INV_0; COND_ID]);;

(* ------------------------------------------------------------------------- *)
(* The Artin-Hasse exponential and its integrality.                          *)
(* ------------------------------------------------------------------------- *)

let rh_artin_hasse_series = new_definition
 `rh_artin_hasse_series (k:B ring) (q:num) =
    rh_powser_subst k (rh_artin_hasse_log_series k q) (rh_powser_exp k)`;;

let RH_ARTIN_HASSE_CONSTANT_COEFF_SERIES = prove
 (`!(k:B ring) q.
        field k /\ ring_char k = 0
        ==> rh_artin_hasse_series k q monomial_1 = ring_1 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_artin_hasse_series] THEN
  MP_TAC(ISPECL [`k:B ring`; `rh_artin_hasse_log_series (k:B ring) q`;
                 `rh_powser_exp (k:B ring)`; `1`; `0`; `monomial_1:1->num`]
        RH_POWSER_SUBST_TRUNC) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ring_powerseries; rh_artin_hasse_log_series] THEN
      ASM_SMT_TAC[RING_INV; RING_OF_NUM; RING_0; INFINITE; FINITE_SUBSET; FINITE_1];
      ASM_SIMP_TAC[RH_ARTIN_HASSE_CONSTANT_COEFF_LOG_SERIES; RING_POW_1; RING_0];
      SIMP_TAC[coeff; rh_powser_exp; RING_INV; RING_OF_NUM];
      REWRITE_TAC[MONOMIAL_VARS_1; FINITE_EMPTY];
      REWRITE_TAC[MONOMIAL_DEG_1; LE_REFL]];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[ARITH_RULE `a < 1 + 0 <=> a = 0`; SING_GSPEC; RING_SUM_SING; POLY_POW; poly_1;
    poly_const; coeff; rh_powser_exp; FACT; RING_OF_NUM_1; RING_INV_1; RING_MUL_LID;
    RING_1]);;

let RH_ARTIN_HASSE_COEFF_EXPAND = prove
 (`!(k:B ring) p (f:(1->num)->B) d.
        coeff d (\m:1->num. if p divides m one then coeff (m one DIV p) f
                            else ring_0 k) =
        if p divides d then coeff (d DIV p) f else ring_0 k`,
  REWRITE_TAC[coeff]);;

let RH_ARTIN_HASSE_EXPAND_POWERSERIES = prove
 (`!(k:B ring) p (f:(1->num)->B).
        ring_powerseries k f
        ==> ring_powerseries k
              (\m:1->num. if p divides m one then coeff (m one DIV p) f
                          else ring_0 k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_POWERSERIES_COEFF] THEN
  ASM_SMT_TAC[RH_ARTIN_HASSE_COEFF_EXPAND; COEFF_IN_CARRIER; RING_0]);;

let RH_ARTIN_HASSE_EXPAND_MUL = prove
 (`!(k:B ring) p (f:(1->num)->B) g.
        ~(p = 0) /\ ring_powerseries k f /\ ring_powerseries k g
        ==> (\m:1->num. if p divides m one
                        then coeff (m one DIV p) (poly_mul k f g)
                        else ring_0 k) =
            poly_mul k
              (\m:1->num. if p divides m one then coeff (m one DIV p) f
                          else ring_0 k)
              (\m:1->num. if p divides m one then coeff (m one DIV p) g
                          else ring_0 k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
  X_GEN_TAC `d:num` THEN
  REWRITE_TAC[RH_ARTIN_HASSE_COEFF_EXPAND; COEFF_POLY_MUL] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    TRANS_TAC EQ_TRANS `ring_sum k (IMAGE (\b. p * b) (0..e)) (\a. ring_mul k (if p
      divides a then coeff (a DIV p) f else ring_0 k) (if p divides (p * e - a) then
      coeff ((p * e - a) DIV p) (g:(1->num)->B) else ring_0 k))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_IMAGE; EQ_MULT_LCANCEL] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN
      REWRITE_TAC[IN_NUMSEG; o_THM] THEN ASM_SMT_TAC[DIVIDES_RMUL; DIVIDES_REFL;
        LEFT_SUB_DISTRIB; DIV_MULT];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG; LE_MULT_LCANCEL; LE_0];
        ALL_TAC] THEN
      X_GEN_TAC `a:num` THEN REWRITE_TAC[IN_NUMSEG; IN_IMAGE] THEN
      ASM_SMT_TAC[divides; LE_MULT_LCANCEL; RING_MUL_LZERO;
        COEFF_IN_CARRIER; RING_0]];
    ASM_SMT_TAC[RING_SUM_EQ_0; IN_NUMSEG; DIVIDES_ADD; RING_MUL_RZERO; COEFF_IN_CARRIER;
      RING_MUL_LZERO; RING_0]]);;

let RH_ARTIN_HASSE_EXPAND_ONE = prove
 (`!(k:B ring) p.
        ~(p = 0)
        ==> (\m:1->num. if p divides m one
                        then coeff (m one DIV p) (poly_1 k) else ring_0 k) =
            poly_1 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
  X_GEN_TAC `d:num` THEN
  REWRITE_TAC[RH_ARTIN_HASSE_COEFF_EXPAND; COEFF_POLY_1] THEN
  ASM_SMT_TAC[divides; DIV_MULT]);;

let RH_ARTIN_HASSE_EXPAND_POW = prove
 (`!(k:B ring) p (f:(1->num)->B) n.
        ~(p = 0) /\ ring_powerseries k f
        ==> (\m:1->num. if p divides m one
                        then coeff (m one DIV p) (poly_pow k f n)
                        else ring_0 k) =
            poly_pow k (\m:1->num. if p divides m one
                                   then coeff (m one DIV p) f
                                   else ring_0 k) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[POLY_POW; RH_ARTIN_HASSE_EXPAND_ONE;
    RH_ARTIN_HASSE_EXPAND_MUL; RING_POWERSERIES_POW]);;

let RH_ARTIN_HASSE_SUBST_EXPAND = prove
 (`!(k:B ring) p (f:(1->num)->B) e.
        ~(p = 0) /\ ring_powerseries k f /\ (!a. coeff a e IN ring_carrier k)
        ==> rh_powser_subst k
              (\m:1->num. if p divides m one then coeff (m one DIV p) f
                          else ring_0 k) e =
            (\m:1->num. if p divides m one
                        then coeff (m one DIV p) (rh_powser_subst k f e)
                        else ring_0 k)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_powser_subst;
    GSYM RH_ARTIN_HASSE_EXPAND_POW] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[coeff] THEN
  ASM_SMT_TAC[RING_SUM_EQ_0; RING_MUL_RZERO; COEFF]);;

let RH_ARTIN_HASSE_SUBST_ZERO_EXP = prove
 (`!k:B ring.
        rh_powser_subst k (poly_0 k:(1->num)->B) (rh_powser_exp k) = poly_1 k`,
  MATCH_ACCEPT_TAC RH_LOCAL_DATA_SUBST_ZERO);;

let RH_ARTIN_HASSE_SUBST_VAR = prove
 (`!(k:B ring) (e:(1->num)->B).
        (!a. coeff a e IN ring_carrier k)
        ==> rh_powser_subst k (poly_var k one) e = e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_powser_subst] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `m:1->num = (\v. m one)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM]; ALL_TAC] THEN
  REWRITE_TAC[GSYM COEFF; COEFF_POLY_VARPOW] THEN
  SUBGOAL_THEN
   `!n. ring_mul k (coeff n (e:(1->num)->B))
          (if m one = n then ring_1 k else ring_0 k) =
        if n = m one then coeff (m one) e else ring_0 k`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[RING_MUL_RID; RING_MUL_RZERO];
    ASM_REWRITE_TAC[RING_SUM_DELTA; IN_UNIV]]);;

let RH_ARTIN_HASSE_EXP_POWERSERIES = prove
 (`!k:B ring. rh_powser_exp k IN ring_carrier(powser_ring k (:1))`,
  ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV; RING_POWERSERIES_COEFF;
    coeff; rh_powser_exp; RING_INV; RING_OF_NUM]);;

let RH_ARTIN_HASSE_RESCALE_EXP = prove
 (`!(k:B ring) c.
        c IN ring_carrier k
        ==> rh_powser_rescale k c (rh_powser_exp k) =
            rh_powser_subst k (poly_mul k (poly_const k c) (poly_var k one))
                              (rh_powser_exp k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `c:B`; `poly_var k one:(1->num)->B`;
                 `rh_powser_exp (k:B ring)`] RH_SUBST_RESCALE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[POWSER_VAR; RH_ARTIN_HASSE_EXP_POWERSERIES;
     RH_POWSER_HAS_SUBST_ZERO; poly_var; monomial_1; monomial_var];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[RH_ARTIN_HASSE_SUBST_VAR; coeff; rh_powser_rescale; rh_powser_exp;
    RING_MUL; RING_POW; RING_INV; RING_OF_NUM]);;

let RH_ARTIN_HASSE_EXP_POW = prove
 (`!(k:B ring) (f:(1->num)->B) n.
        (!n. ~(n = 0) ==> ring_unit k (ring_of_num k n)) /\
        f IN ring_carrier(powser_ring k (:1)) /\ f monomial_1 = ring_0 k
        ==> poly_pow k (rh_powser_subst k f (rh_powser_exp k)) n =
            rh_powser_subst k (poly_mul k (poly_const k (ring_of_num k n)) f)
                              (rh_powser_exp k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP POWSER_RING_IMP_POWERSERIES (ASSUME
   `(f:(1->num)->B) IN ring_carrier(powser_ring k (:1))`)) THEN
  SUBGOAL_THEN
   `!n. (\m. ring_mul k (ring_of_num k n) ((f:(1->num)->B) m)) IN
        ring_carrier(powser_ring k (:1)) /\
        rh_powser_has_subst k
          (\m. ring_mul k (ring_of_num k n) ((f:(1->num)->B) m))`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV; RING_POWERSERIES_COEFF;
        coeff] THEN ASM_SMT_TAC[RING_MUL; RING_OF_NUM; ring_powerseries];
      ASM_SMT_TAC[RH_POWSER_HAS_SUBST_ZERO; RING_MUL_RZERO; RING_OF_NUM]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POWSER_MUL_CONST; RING_OF_NUM] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[POLY_POW; RING_OF_NUM_0] THEN
    SUBGOAL_THEN `(\m. ring_mul k (ring_0 k) ((f:(1->num)->B) m)) = poly_0 k`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[POLY_0; RING_MUL_LZERO; ring_powerseries];
      REWRITE_TAC[RH_ARTIN_HASSE_SUBST_ZERO_EXP]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_POW; GSYM RH_SUBST_EXP_ADD;
    RH_POWSER_HAS_SUBST_ZERO] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[poly_add; FUN_EQ_THM] THEN
  X_GEN_TAC `m:1->num` THEN
  REWRITE_TAC[ADD1; RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
  RING_TAC THEN
  ASM_SMT_TAC[RING_OF_NUM; ring_powerseries]);;

let RH_ARTIN_HASSE_LOG_POWERSERIES = prove
 (`!(k:B ring) q. ring_powerseries k (rh_artin_hasse_log_series k q)`,
  ASM_SMT_TAC[RING_POWERSERIES_COEFF; RH_ARTIN_HASSE_COEFF_LOG_SERIES; RING_INV;
    RING_OF_NUM; RING_0]);;

let RH_ARTIN_HASSE_LOG_EQ = prove
 (`!(k:B ring) p.
        field k /\ ring_char k = 0 /\ prime p
        ==> poly_add k
              (\m:1->num. if p divides m one
                          then coeff (m one DIV p) (rh_artin_hasse_log_series k p)
                          else ring_0 k)
              (poly_mul k (poly_const k (ring_of_num k p)) (poly_var k one)) =
            poly_mul k (poly_const k (ring_of_num k p))
              (rh_artin_hasse_log_series k p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ~(n = 0) ==> ring_unit k (ring_of_num (k:B ring) n)`
  ASSUME_TAC THENL [ASM_MESON_TAC[RH_PRESSURE_TAG_EXP_Q_ALGEBRA]; ALL_TAC] THEN
  REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `d:num` THEN
  ASM_SIMP_TAC[COEFF_POLY_ADD; RH_ARTIN_HASSE_COEFF_EXPAND; COEFF_POLY_LMUL;
               RING_OF_NUM; RING_POWERSERIES_VAR; COEFF_POLY_VAR;
               RH_ARTIN_HASSE_LOG_POWERSERIES; RH_ARTIN_HASSE_COEFF_LOG_SERIES] THEN
  ASM_CASES_TAC `p divides d` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    SUBGOAL_THEN `~(p * e = 1)` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[MULT_EQ_1] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(?j. p * e = p EXP j) <=> (?j. e = p EXP j)`
    SUBST1_TAC THENL
     [EQ_TAC THEN STRIP_TAC THENL
       [ASM_SMT_TAC[num_CASES; EXP; EQ_MULT_LCANCEL];
        EXISTS_TAC `SUC j` THEN ASM_REWRITE_TAC[EXP]];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_MUL_RZERO; RING_OF_NUM; RING_ADD_RZERO; RING_INV; RING_OF_NUM_MUL;
      RING_INV_MUL; RING_MUL_ASSOC; RING_MUL_RINV; RING_MUL_LID;
      RING_0];
    SUBGOAL_THEN `(?j. d = p EXP j) <=> d = 1` SUBST1_TAC THENL
     [EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
        ASM_SMT_TAC[num_CASES; EXP; DIVIDES_RMUL; DIVIDES_REFL];
        DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `0` THEN REWRITE_TAC[EXP]];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_OF_NUM_1; RING_INV_1; RING_ADD_LZERO; RING_OF_NUM; RING_0;
      RING_MUL]]);;

let RH_ARTIN_HASSE_SERIES_EQ = prove
 (`!(k:B ring) p.
        field k /\ ring_char k = 0 /\ prime p
        ==> poly_mul k
              (\m:1->num. if p divides m one
                          then coeff (m one DIV p) (rh_artin_hasse_series k p)
                          else ring_0 k)
              (rh_powser_rescale k (ring_of_num k p) (rh_powser_exp k)) =
            poly_pow k (rh_artin_hasse_series k p) p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ~(n = 0) ==> ring_unit k (ring_of_num (k:B ring) n)`
  ASSUME_TAC THENL [ASM_MESON_TAC[RH_PRESSURE_TAG_EXP_Q_ALGEBRA]; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_artin_hasse_series; RH_ARTIN_HASSE_EXP_POW;
    RH_ARTIN_HASSE_CONSTANT_COEFF_LOG_SERIES; POWSER_RING_CLAUSES; IN_ELIM_THM;
    SUBSET_UNIV; RH_ARTIN_HASSE_LOG_POWERSERIES; GSYM RH_ARTIN_HASSE_LOG_EQ] THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `\m:1->num. if p divides m one
                then coeff (m one DIV p) (rh_artin_hasse_log_series k p)
                else ring_0 (k:B ring)`;
    `poly_mul k (poly_const k (ring_of_num k p))
              (poly_var k one:(1->num)->B)`] RH_SUBST_EXP_ADD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_ARTIN_HASSE_EXPAND_POWERSERIES; RH_ARTIN_HASSE_LOG_POWERSERIES];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_POWERSERIES_MUL THEN
      REWRITE_TAC[RING_POWERSERIES_CONST; RING_POWERSERIES_VAR; RING_OF_NUM];
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC RH_POWSER_HAS_SUBST_ZERO THENL
     [ASM_SMT_TAC[monomial_1; DIV_0; RH_ARTIN_HASSE_COEFF_LOG_SERIES;
       EXP_EQ_0];
      ASM_SIMP_TAC[POWSER_MUL_CONST; RING_OF_NUM; RING_POWERSERIES_VAR; poly_var] THEN
      ASM_SMT_TAC[monomial_1; monomial_var; RING_MUL_RZERO;
        RING_OF_NUM]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RH_ARTIN_HASSE_RESCALE_EXP; RING_OF_NUM; RH_ARTIN_HASSE_SUBST_EXPAND;
    RH_ARTIN_HASSE_LOG_POWERSERIES; coeff; rh_powser_exp; RING_INV]);;

let RH_ARTIN_HASSE_PA_SUM = prove
 (`!(k:B ring) p A (f:K->B) s.
        A subring_of k /\
        (!a. a IN s ==> ?y. y IN A /\ f a = ring_mul k (ring_of_num k p) y)
        ==> ?y. y IN A /\ ring_sum k s f = ring_mul k (ring_of_num k p) y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`k:B ring`;
                 `\z:B. ?y. y IN A /\ z = ring_mul k (ring_of_num k p) y`;
                 `f:K->B`; `s:K->bool`] RING_SUM_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[IN_SUBRING_0;
    RING_MUL_RZERO; RING_OF_NUM; IN_SUBRING_ADD; RING_ADD_LDISTRIB]);;

let RH_ARTIN_HASSE_COEFF_MUL_IN = prove
 (`!(k:B ring) A (f:(1->num)->B) g d.
        A subring_of k /\ (!i. coeff i f IN A) /\ (!i. coeff i g IN A)
        ==> coeff d (poly_mul k f g) IN A`,
  ASM_SMT_TAC[COEFF_POLY_MUL; IN_SUBRING_SUM; IN_SUBRING_MUL]);;

let RH_ARTIN_HASSE_COEFF_POW_IN = prove
 (`!(k:B ring) A (f:(1->num)->B) n d.
        A subring_of k /\ (!i. coeff i f IN A)
        ==> coeff d (poly_pow k f n) IN A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`d:num`,`d:num`) THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_SMT_TAC[POLY_POW; COEFF_POLY_1; IN_SUBRING_0; IN_SUBRING_1;
    RH_ARTIN_HASSE_COEFF_MUL_IN]);;

let RH_ARTIN_HASSE_COEFF_MUL_PA = prove
 (`!(k:B ring) p A (f:(1->num)->B) h d.
        A subring_of k /\ (!i. coeff i f IN A) /\
        (!i. ?y. y IN A /\ coeff i h = ring_mul k (ring_of_num k p) y)
        ==> ?y. y IN A /\
                coeff d (poly_mul k f h) = ring_mul k (ring_of_num k p) y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  REWRITE_TAC[COEFF_POLY_MUL] THEN MATCH_MP_TAC RH_ARTIN_HASSE_PA_SUM THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC o SPEC `d - a:num`) THEN
  EXISTS_TAC `ring_mul k (coeff a (f:(1->num)->B)) y` THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
  W(MATCH_MP_TAC o RING_RULE o snd) THEN
  REWRITE_TAC[RING_OF_NUM] THEN ASM SET_TAC[]);;

let RH_ARTIN_HASSE_COEFF0_POW = prove
 (`!(k:B ring) (f:(1->num)->B) n.
        ring_powerseries k f
        ==> coeff 0 (poly_pow k f n) = ring_pow k (coeff 0 f) n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  ASM_SMT_TAC[POLY_POW; COEFF_POLY_1; ring_pow; COEFF_POLY_MUL; NUMSEG_SING;
    RING_SUM_SING; RING_POW; COEFF_IN_CARRIER]);;

let RH_ARTIN_HASSE_ORDER_MUL = prove
 (`!(k:B ring) (q:(1->num)->B) h N.
        ring_powerseries k q /\ (!i. i < N ==> coeff i h = ring_0 k)
        ==> !i. i < N ==> coeff i (poly_mul k q h) = ring_0 k`,
  ASM_SMT_TAC[COEFF_POLY_MUL; RING_SUM_EQ_0; RING_MUL_RZERO; COEFF_IN_CARRIER]);;

let RH_ARTIN_HASSE_ORDER_POW = prove
 (`!(k:B ring) (h:(1->num)->B) N.
        ring_powerseries k h /\ (!i. i < N ==> coeff i h = ring_0 k)
        ==> !m i. i < m * N ==> coeff i (poly_pow k h m) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; LT]; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[POLY_POW; COEFF_POLY_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `a:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN ASM_SMT_TAC[RING_MUL_LZERO; COEFF_IN_CARRIER;
    RING_POWERSERIES_POW; RING_MUL_RZERO]);;

let RH_ARTIN_HASSE_MONOMIAL_POW = prove
 (`!(k:B ring) c N n d.
        c IN ring_carrier k
        ==> coeff d (poly_pow k (\m:1->num. if m one = N then c else ring_0 k) n) =
            if d = n * N then ring_pow k c n else ring_0 k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`d:num`,`d:num`) THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  REWRITE_TAC[POLY_POW; COEFF_POLY_1; MULT_CLAUSES; ring_pow] THEN
  X_GEN_TAC `d:num` THEN ASM_REWRITE_TAC[COEFF_POLY_MUL; coeff] THEN
  SUBGOAL_THEN
   `!a. ring_mul (k:B ring) (if a = N then (c:B) else ring_0 k)
          (if d - a = n * N then ring_pow k c n else ring_0 k) =
        if a = N then (if d - N = n * N then ring_mul k c (ring_pow k c n)
                       else ring_0 k)
        else ring_0 k`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_POW; RING_0];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0] THEN
  ASM_SMT_TAC[RING_MUL; RING_POW]);;

let RH_ARTIN_HASSE_SUM_SPLIT = prove
 (`!(k:B ring) (f:num->B) q.
        (!j. f j IN ring_carrier k)
        ==> ring_sum k (0..SUC q) f =
            ring_add k (f 0) (ring_add k (ring_sum k (1..q) f) (f(SUC q)))`,
  ASM_SMT_TAC[RING_SUM_CLAUSES_LEFT; RING_SUM_CLAUSES_NUMSEG]);;

let RH_ARTIN_HASSE_BINOM_PA = prove
 (`!(k:B ring) p A j x.
        prime p /\ A subring_of k /\ 0 < j /\ j < p /\ x IN A
        ==> ?y. y IN A /\
                ring_mul k (ring_of_num k (binom(p,j))) x =
                ring_mul k (ring_of_num k p) y`,
  ASM_SMT_TAC[DIVIDES_PRIME_BINOM; divides; SUBRING_OF_IMP_SUBSET; IN_SUBRING_MUL;
    IN_SUBRING_NUM; RING_OF_NUM_MUL; RING_MUL_ASSOC]);;

let RH_ARTIN_HASSE_FROB_ALGEBRA = RING_RULE
 `!r (U:A) E M cp c' y1 y2 y3 P.
     U IN ring_carrier r /\ E IN ring_carrier r /\ M IN ring_carrier r /\
     cp IN ring_carrier r /\ c' IN ring_carrier r /\ y1 IN ring_carrier r /\
     y2 IN ring_carrier r /\ y3 IN ring_carrier r /\ P IN ring_carrier r /\
     ring_sub r U E = ring_mul r P y1 /\ M = ring_mul r P y3 /\
     ring_sub r cp c' = ring_mul r P y2
     ==> ring_sub r (ring_add r cp (ring_add r M U)) (ring_add r E c') =
         ring_mul r P (ring_add r y1 (ring_add r y2 y3))`;;

let RH_ARTIN_HASSE_FROBENIUS_STEP = prove
 (`!(k:B ring) p A N (t:(1->num)->B).
        prime p /\ A subring_of k /\
        (!x. x IN A
             ==> ?y. y IN A /\
                     ring_sub k (ring_pow k x p) x = ring_mul k (ring_of_num k p) y) /\
        (!t':(1->num)->B.
            (!i. coeff i t' IN A) /\ (!i. N <= i ==> coeff i t' = ring_0 k)
            ==> !d. ?y. y IN A /\
                        ring_sub k (coeff d (poly_pow k t' p))
                          (coeff d (\m:1->num. if p divides m one
                                               then coeff (m one DIV p) t'
                                               else ring_0 k)) =
                        ring_mul k (ring_of_num k p) y) /\
        (!i. coeff i t IN A) /\ (!i. SUC N <= i ==> coeff i t = ring_0 k)
        ==> !d. ?y. y IN A /\
                    ring_sub k (coeff d (poly_pow k t p))
                      (coeff d (\m:1->num. if p divides m one
                                           then coeff (m one DIV p) t
                                           else ring_0 k)) =
                    ring_mul k (ring_of_num k p) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ABBREV_TAC `c = coeff N (t:(1->num)->B)` THEN
  SUBGOAL_THEN `(c:B) IN A` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `u = \m:1->num. if m one < N then (t:(1->num)->B) m else ring_0 k` THEN
  ABBREV_TAC `w = \m:1->num. if m one = N then (c:B) else ring_0 k` THEN
  SUBGOAL_THEN
   `(!i. coeff i (u:(1->num)->B) = if i < N then coeff i t else ring_0 k) /\
    (!i. coeff i (w:(1->num)->B) = if i = N then c else ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "w"] THEN REWRITE_TAC[coeff]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. coeff i (u:(1->num)->B) IN A) /\ (!i. coeff i (w:(1->num)->B) IN A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_powerseries k (t:(1->num)->B) /\ ring_powerseries k (u:(1->num)->B) /\
    ring_powerseries k (w:(1->num)->B)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_POWERSERIES_COEFF] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `t:(1->num)->B = poly_add k u w` ASSUME_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_COEFF; COEFF_POLY_ADD; RING_ADD_RZERO; RING_ADD_LZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:(1->num)->B`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_TAC] THEN
  X_GEN_TAC `d:num` THEN
  SUBGOAL_THEN
   `coeff d (poly_pow k (t:(1->num)->B) p) =
    ring_sum k (0..p)
      (\j. ring_mul k (ring_of_num k (binom(p,j)))
             (coeff d (poly_mul k (poly_pow k u j) (poly_pow k w (p - j)))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[coeff; RH_POWSER_BINOMIAL_COEFF];
    ALL_TAC] THEN
  SUBGOAL_THEN `0..p = 0..SUC(p - 1)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) RH_ARTIN_HASSE_SUM_SPLIT
     (find_term (fun t -> can (term_match [] `ring_sum k (0..SUC q) (f:num->B)`) t)
                w))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_OF_NUM; COEFF_IN_CARRIER; RING_POWERSERIES_MUL;
     RING_POWERSERIES_POW];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `SUC(p - 1) = p` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[binom; BINOM_REFL; SUB_0; SUB_REFL; POLY_POW; RING_OF_NUM_1; POLY_MUL_LID;
    POLY_MUL_RID; RING_POWERSERIES_POW; RING_MUL_LID; COEFF_IN_CARRIER] THEN
  SUBGOAL_THEN
   `?y. y IN A /\
        ring_sum k (1..p - 1)
          (\j. ring_mul k (ring_of_num k (binom (p,j)))
                 (coeff d (poly_mul k (poly_pow k (u:(1->num)->B) j)
                                      (poly_pow k w (p - j))))) =
        ring_mul k (ring_of_num k p) y`
  (X_CHOOSE_THEN `y3:B` STRIP_ASSUME_TAC) THENL
   [ASM_SMT_TAC[RH_ARTIN_HASSE_PA_SUM; IN_NUMSEG; RH_ARTIN_HASSE_BINOM_PA;
     RH_ARTIN_HASSE_COEFF_MUL_IN; RH_ARTIN_HASSE_COEFF_POW_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coeff d (poly_pow k (w:(1->num)->B) p) =
    if d = p * N then ring_pow k c p else ring_0 k`
  SUBST1_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC RH_ARTIN_HASSE_MONOMIAL_POW THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coeff d (\m:1->num. if p divides m one
                        then coeff (m one DIV p)
                               (poly_add (k:B ring) (u:(1->num)->B) w)
                        else ring_0 k) =
    ring_add k (coeff d (\m:1->num. if p divides m one
                                    then coeff (m one DIV p) u
                                    else ring_0 k))
               (if d = p * N then c else ring_0 k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RH_ARTIN_HASSE_COEFF_EXPAND; COEFF_POLY_ADD] THEN
    ASM_SMT_TAC[divides; DIV_MULT; RING_ADD_LZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:num` o check (fun th ->
    is_forall(concl th) && is_exists(snd(dest_forall(concl th))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?y2:B. y2 IN A /\
         ring_sub (k:B ring) (if d = p * N then ring_pow k (c:B) p else ring_0 k)
                    (if d = p * N then c else ring_0 k) =
         ring_mul k (ring_of_num k p) y2`
  (X_CHOOSE_THEN `y2:B` STRIP_ASSUME_TAC) THENL
   [COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `ring_0 k:B` THEN
      ASM_SIMP_TAC[IN_SUBRING_0; RING_SUB_REFL; RING_0; RING_MUL_RZERO;
                   RING_OF_NUM]];
    ALL_TAC] THEN
  EXISTS_TAC `ring_add k (y1:B) (ring_add k y2 y3)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_ADD]; ALL_TAC] THEN
  MATCH_MP_TAC RH_ARTIN_HASSE_FROB_ALGEBRA THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[RING_OF_NUM; RING_SUM] THEN NO_TAC;
         MATCH_MP_TAC COEFF_IN_CARRIER THEN
         FIRST [MATCH_MP_TAC RING_POWERSERIES_POW THEN FIRST_ASSUM ACCEPT_TAC;
                MATCH_MP_TAC RH_ARTIN_HASSE_EXPAND_POWERSERIES THEN
                FIRST_ASSUM ACCEPT_TAC];
         COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
         TRY(MATCH_MP_TAC RING_POW) THEN ASM SET_TAC[];
         ASM SET_TAC[]]);;

let RH_ARTIN_HASSE_FROBENIUS = prove
 (`!(k:B ring) p A N (t:(1->num)->B).
        prime p /\ A subring_of k /\
        (!x. x IN A
             ==> ?y. y IN A /\
                     ring_sub k (ring_pow k x p) x = ring_mul k (ring_of_num k p) y) /\
        (!i. coeff i t IN A) /\ (!i. N <= i ==> coeff i t = ring_0 k)
        ==> !d. ?y. y IN A /\
                    ring_sub k (coeff d (poly_pow k t p))
                      (coeff d (\m:1->num. if p divides m one
                                           then coeff (m one DIV p) t
                                           else ring_0 k)) =
                    ring_mul k (ring_of_num k p) y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e ==> f <=> a /\ b /\ c ==> d /\ e ==> f`] THEN
  STRIP_TAC THEN SPEC_TAC(`t:(1->num)->B`,`t:(1->num)->B`) THEN
  SPEC_TAC(`N:num`,`N:num`) THEN INDUCT_TAC THENL
   [X_GEN_TAC `t:(1->num)->B` THEN REWRITE_TAC[LE_0] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    SUBGOAL_THEN `t:(1->num)->B = poly_0 k` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM FUN_EQ_COEFF; COEFF_POLY_0]; ALL_TAC] THEN
    SUBGOAL_THEN `poly_pow k (poly_0 k:(1->num)->B) p = poly_0 k`
    SUBST1_TAC THENL
     [REWRITE_TAC[poly_pow] THEN
      ASM_SMT_TAC[RING_POW_ZERO; POWSER_RING_CLAUSES];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_ARTIN_HASSE_COEFF_EXPAND; COEFF_POLY_0; RING_SUB_REFL; RING_0;
      RING_MUL_RZERO; RING_OF_NUM];
    ASM_SMT_TAC[RH_ARTIN_HASSE_FROBENIUS_STEP]]);;

let RH_ARTIN_HASSE_BINOMIAL_COEFF = prove
 (`!(k:B ring) (a:(1->num)->B) b n d.
        ring_powerseries k a /\ ring_powerseries k b
        ==> coeff d (poly_pow k (poly_add k a b) n) =
            ring_sum k (0..n)
              (\j. ring_mul k (ring_of_num k (binom(n,j)))
                     (coeff d (poly_mul k (poly_pow k a j) (poly_pow k b (n - j)))))`,
  ASM_SIMP_TAC[coeff; RH_POWSER_BINOMIAL_COEFF]);;

let RH_ARTIN_HASSE_COEFF_ERROR = prove
 (`!(k:B ring) p (f:(1->num)->B) g n.
        prime p /\ ring_powerseries k f /\ ring_powerseries k g /\
        coeff 0 f = ring_1 k /\ ~(n = 0) /\
        poly_mul k (\m:1->num. if p divides m one then coeff (m one DIV p) f
                               else ring_0 k) g = poly_pow k f p
        ==> ring_sub k
              (coeff n (poly_mul k
                 (\m:1->num. if p divides m one
                             then coeff (m one DIV p)
                                    (\m:1->num. if m one < n then f m else ring_0 k)
                             else ring_0 k) g))
              (coeff n (poly_pow k (\m:1->num. if m one < n then f m else ring_0 k) p)) =
            ring_mul k (ring_of_num k p) (coeff n f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `t = \m:1->num. if m one < n then (f:(1->num)->B) m else ring_0 k` THEN
  ABBREV_TAC `D = \m:1->num. if m one < n then ring_0 k else (f:(1->num)->B) m` THEN
  SUBGOAL_THEN
   `(!i. coeff i (t:(1->num)->B) = if i < n then coeff i f else ring_0 k) /\
    (!i. coeff i (D:(1->num)->B) = if i < n then ring_0 k else coeff i f)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t"; "D"] THEN REWRITE_TAC[coeff]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_powerseries k (t:(1->num)->B) /\ ring_powerseries k (D:(1->num)->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POWERSERIES_COEFF; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_add k t D = f:(1->num)->B` ASSUME_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_COEFF; COEFF_POLY_ADD; RING_ADD_RZERO; RING_ADD_LZERO;
     COEFF_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coeff n (poly_mul k (\m:1->num. if p divides m one
                                    then coeff (m one DIV p) t else ring_0 k) g) =
    coeff n (poly_mul k (\m:1->num. if p divides m one
                                    then coeff (m one DIV p) f else ring_0 k)
                        (g:(1->num)->B))`
  SUBST1_TAC THENL
   [REWRITE_TAC[COEFF_POLY_MUL] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `a:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RH_ARTIN_HASSE_COEFF_EXPAND] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `a DIV p < n` (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RDIV_LT_EQ] THEN
    SUBGOAL_THEN `2 * n <= p * n` MP_TAC THENL
     [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `coeff n (poly_pow k (f:(1->num)->B) p) =
    ring_add k (coeff n (poly_pow k t p))
               (ring_mul k (ring_of_num k p) (coeff n f))`
  SUBST1_TAC THENL
   [ALL_TAC;
    RING_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; COEFF_IN_CARRIER;
                 RING_POWERSERIES_POW]] THEN
  UNDISCH_TAC `poly_add k t D = f:(1->num)->B` THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV)
    [SYM th] THEN ASSUME_TAC th) THEN
  ASM_SIMP_TAC[RH_ARTIN_HASSE_BINOMIAL_COEFF] THEN
  SUBGOAL_THEN `0..p = 0..SUC(SUC(p - 2))` SUBST1_TAC THENL
   [AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ring_mul k (ring_of_num k (binom (p,j)))
          (coeff n (poly_mul k (poly_pow k (t:(1->num)->B) j)
                               (poly_pow k D (p - j)))) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_OF_NUM; COEFF_IN_CARRIER; RING_POWERSERIES_MUL;
     RING_POWERSERIES_POW];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; LE_0] THEN
  SUBGOAL_THEN `SUC(SUC(p - 2)) = p /\ SUC(p - 2) = p - 1`
  (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k (0..p - 2)
      (\j. ring_mul k (ring_of_num k (binom (p,j)))
             (coeff n (poly_mul k (poly_pow k (t:(1->num)->B) j)
                                  (poly_pow k D (p - j))))) = ring_0 k`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `coeff n (poly_mul k (poly_pow k (t:(1->num)->B) j)
                          (poly_pow k D (p - j))) = ring_0 k`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:B ring`; `poly_pow k (t:(1->num)->B) j`;
                     `poly_pow k (D:(1->num)->B) (p - j)`; `(p - j) * n`]
             RH_ARTIN_HASSE_ORDER_MUL) THEN
      ASM_SIMP_TAC[RING_POWERSERIES_POW] THEN ANTS_TAC THENL
       [MP_TAC(ISPECL [`k:B ring`; `D:(1->num)->B`; `n:num`]
               RH_ARTIN_HASSE_ORDER_POW) THEN
        ASM_SIMP_TAC[];
        DISCH_THEN MATCH_MP_TAC THEN
        SUBGOAL_THEN `2 * n <= (p - j) * n` MP_TAC THENL
         [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ASM_ARITH_TAC]];
      SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p - (p - 1) = 1 /\ binom(p,p - 1) = p`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[BINOM_PENULT];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_pow k (D:(1->num)->B) 1 = D` SUBST1_TAC THENL
   [ASM_SIMP_TAC[num_CONV `1`; POLY_POW; POLY_MUL_RID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BINOM_REFL; SUB_REFL; POLY_POW; RING_OF_NUM_1; POLY_MUL_RID;
    RING_POWERSERIES_POW; RING_MUL_LID; COEFF_IN_CARRIER] THEN
  SUBGOAL_THEN
   `coeff n (poly_mul k (poly_pow k (t:(1->num)->B) (p - 1)) D) = coeff n f`
  SUBST1_TAC THENL
   [REWRITE_TAC[COEFF_POLY_MUL] THEN
    SUBGOAL_THEN
     `!a. a IN 0..n
          ==> ring_mul k (coeff a (poly_pow k (t:(1->num)->B) (p - 1)))
                         (coeff (n - a) D) =
              if a = 0 then coeff n f else ring_0 k`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_ARTIN_HASSE_COEFF0_POW; RING_POW_ONE;
       RING_MUL_LID; COEFF_IN_CARRIER; RING_MUL_RZERO; RING_POWERSERIES_POW];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; COEFF_IN_CARRIER];
    ALL_TAC] THEN
  RING_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; COEFF_IN_CARRIER;
               RING_POWERSERIES_POW]);;

let RH_ARTIN_HASSE_DWORK_ALGEBRA = RING_RULE
 `!r (X:A) T P C yF yG.
     X IN ring_carrier r /\ T IN ring_carrier r /\
     P IN ring_carrier r /\ C IN ring_carrier r /\
     yF IN ring_carrier r /\ yG IN ring_carrier r /\
     ring_sub r (ring_add r X (ring_mul r P yG)) T = ring_mul r P C /\
     ring_sub r T X = ring_mul r P yF
     ==> ring_mul r P C = ring_mul r P (ring_sub r yG yF)`;;

let RH_ARTIN_HASSE_DWORK = prove
 (`!(k:B ring) p A (f:(1->num)->B) g.
        field k /\ ring_char k = 0 /\ prime p /\ A subring_of k /\
        (!x. x IN A
             ==> ?y. y IN A /\
                     ring_sub k (ring_pow k x p) x = ring_mul k (ring_of_num k p) y) /\
        ring_powerseries k f /\ coeff 0 f = ring_1 k /\
        (!j. coeff j g IN A) /\ coeff 0 g = ring_1 k /\
        (!j. ~(j = 0)
             ==> ?y. y IN A /\ coeff j g = ring_mul k (ring_of_num k p) y) /\
        poly_mul k (\m:1->num. if p divides m one then coeff (m one DIV p) f
                               else ring_0 k) g = poly_pow k f p
        ==> !n. coeff n f IN A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
              MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 0` THENL [ASM_SIMP_TAC[IN_SUBRING_1]; ALL_TAC] THEN
  ABBREV_TAC `t = \m:1->num. if m one < n then (f:(1->num)->B) m else ring_0 k` THEN
  SUBGOAL_THEN
   `(!i. coeff i (t:(1->num)->B) IN A) /\
    (!i. n <= i ==> coeff i t = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!i. coeff i (t:(1->num)->B) = if i < n then coeff i f else ring_0 k`
    (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[coeff]; ALL_TAC] THEN
    ASM_SMT_TAC[IN_SUBRING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `p:num`; `A:B->bool`; `n:num`; `t:(1->num)->B`]
         RH_ARTIN_HASSE_FROBENIUS) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `yF:B` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  ABBREV_TAC `g1 = \m:1->num. if m one = 0 then ring_0 k else (g:(1->num)->B) m` THEN
  SUBGOAL_THEN
   `!i. coeff i (g1:(1->num)->B) = if i = 0 then ring_0 k else coeff i g`
  ASSUME_TAC THENL [EXPAND_TAC "g1" THEN REWRITE_TAC[coeff]; ALL_TAC] THEN
  SUBGOAL_THEN `poly_add k (poly_1 k) (g1:(1->num)->B) = g` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM FUN_EQ_COEFF; COEFF_POLY_ADD; COEFF_POLY_1] THEN
    ASM_SMT_TAC[RING_ADD_RZERO; RING_ADD_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. coeff i (\m:1->num. if p divides m one
                            then coeff (m one DIV p) (t:(1->num)->B)
                            else ring_0 k) IN A`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_ARTIN_HASSE_COEFF_EXPAND] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `p:num`; `A:B->bool`;
                 `\m:1->num. if p divides m one then coeff (m one DIV p) t
                             else ring_0 (k:B ring)`;
                 `g1:(1->num)->B`; `n:num`] RH_ARTIN_HASSE_COEFF_MUL_PA) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_SUBRING_0; RING_MUL_RZERO; RING_OF_NUM];
    DISCH_THEN(X_CHOOSE_THEN `yG:B` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPEC_ALL RH_ARTIN_HASSE_COEFF_ERROR) THEN
  ASM_SIMP_TAC[RING_POWERSERIES_COEFF] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `coeff n (f:(1->num)->B) = ring_sub k yG yF` SUBST1_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_LCANCEL; FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM;
      RING_SUB; RING_CHAR_EQ_0; RH_ARTIN_HASSE_DWORK_ALGEBRA;
      RING_POWERSERIES_POW; POLY_ADD_LDISTRIB; POLY_MUL_RID; RING_POWERSERIES_1;
      COEFF_POLY_ADD; RING_POWERSERIES_COEFF];
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[]]);;

let RH_ARTIN_HASSE_DIV_ADD = prove
 (`!r (a1:A) a2 d1 d2.
     field r /\ a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
     d1 IN ring_carrier r /\ d2 IN ring_carrier r /\
     ~(d1 = ring_0 r) /\ ~(d2 = ring_0 r)
     ==> ring_add r (ring_div r a1 d1) (ring_div r a2 d2) =
         ring_div r (ring_add r (ring_mul r a1 d2) (ring_mul r a2 d1))
                    (ring_mul r d1 d2)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let RH_ARTIN_HASSE_DIV_MUL = prove
 (`!r (a1:A) a2 d1 d2.
     field r /\ a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
     d1 IN ring_carrier r /\ d2 IN ring_carrier r /\
     ~(d1 = ring_0 r) /\ ~(d2 = ring_0 r)
     ==> ring_mul r (ring_div r a1 d1) (ring_div r a2 d2) =
         ring_div r (ring_mul r a1 a2) (ring_mul r d1 d2)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let RH_ARTIN_HASSE_DIV_NEG = prove
 (`!r (a:A) d.
     field r /\ a IN ring_carrier r /\ d IN ring_carrier r /\ ~(d = ring_0 r)
     ==> ring_neg r (ring_div r a d) = ring_div r (ring_neg r a) d`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let RH_ARTIN_HASSE_NUM_NONZERO = prove
 (`!(k:B ring) p d.
        ring_char k = 0 /\ ~(p divides d) ==> ~(ring_of_num k d = ring_0 k)`,
  ASM_SMT_TAC[RING_CHAR_EQ_0; DIVIDES_0]);;

let RH_ARTIN_HASSE_ZP_SUBRING = prove
 (`!(k:B ring) p.
        field k /\ ring_char k = 0 /\ prime p
        ==> {x | ?b d. ~(p divides d) /\
                       x = ring_div k (ring_of_int k b) (ring_of_num k d)}
            subring_of k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_DIV; RING_OF_INT; RING_OF_NUM];
    ASM_SMT_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0; RING_OF_NUM_1; ring_div; RING_INV_1;
      RING_MUL_LZERO; RING_1; DIVIDES_ONE; PRIME_1];
    ASM_SMT_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1; ring_div; RING_INV_1; RING_MUL_LID;
      RING_1; DIVIDES_ONE; PRIME_1];
    ASM_SMT_TAC[RING_OF_INT_NEG; RH_ARTIN_HASSE_DIV_NEG; RING_OF_INT; RING_OF_NUM;
      RH_ARTIN_HASSE_NUM_NONZERO];
    ASM_SMT_TAC[PRIME_DIVPROD; RING_OF_INT_ADD; RING_OF_INT_MUL; RING_OF_INT_OF_NUM;
      RING_OF_NUM_MUL; RH_ARTIN_HASSE_DIV_ADD; RING_OF_INT; RH_ARTIN_HASSE_NUM_NONZERO];
    ASM_SMT_TAC[PRIME_DIVPROD; RING_OF_INT_MUL; RING_OF_NUM_MUL; RH_ARTIN_HASSE_DIV_MUL;
      RING_OF_INT; RING_OF_NUM; RH_ARTIN_HASSE_NUM_NONZERO]]);;

let RH_ARTIN_HASSE_NUM_FERMAT = prove
 (`!p n. prime p ==> (n EXP p == n) (mod p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ASM_CASES_TAC `p divides n` THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `p divides a /\ p divides b ==> (a == b) (mod p)`) THEN
    ASM_SMT_TAC[DIVIDES_REXP];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `p:num`] FERMAT_LITTLE_PRIME) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[COPRIME_SYM; PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `n EXP p = n * n EXP (p - 1)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    CONV_TAC NUMBER_RULE]);;

let RH_ARTIN_HASSE_INT_FERMAT = prove
 (`!p (b:int). prime p ==> (&p:int) divides (b pow p - b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n. (&p:int) divides (&n pow p - &n)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ARTIN_HASSE_NUM_FERMAT; num_congruent; int_congruent; INT_OF_NUM_POW;
     int_divides];
    ALL_TAC] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC) (SPEC `b:int` INT_IMAGE) THEN
  ASM_REWRITE_TAC[INT_POW_NEG] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP PRIME_ODD) THEN
  ASM_REWRITE_TAC[ARITH; GSYM NOT_ODD; int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:int`) THENL
   [EXISTS_TAC `d + &n:int`; EXISTS_TAC `--d:int`] THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

let RH_ARTIN_HASSE_FERMAT_FIELD = prove
 (`!r (Bp:A) X Dn Dq P C.
     field r /\ Bp IN ring_carrier r /\ X IN ring_carrier r /\
     Dn IN ring_carrier r /\ Dq IN ring_carrier r /\ P IN ring_carrier r /\
     C IN ring_carrier r /\ ~(Dn = ring_0 r) /\ ~(Dq = ring_0 r) /\
     ring_sub r Bp (ring_mul r X Dq) = ring_mul r P C
     ==> ring_sub r (ring_div r Bp (ring_mul r Dn Dq)) (ring_div r X Dn) =
         ring_mul r P (ring_div r C (ring_mul r Dn Dq))`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let RH_ARTIN_HASSE_ZP_FERMAT = prove
 (`!(k:B ring) p x.
        field k /\ ring_char k = 0 /\ prime p /\
        x IN {x | ?b d. ~(p divides d) /\
                        x = ring_div k (ring_of_int k b) (ring_of_num k d)}
        ==> ?y. y IN {x | ?b d. ~(p divides d) /\
                                x = ring_div k (ring_of_int k b) (ring_of_num k d)} /\
                ring_sub k (ring_pow k x p) x = ring_mul k (ring_of_num k p) y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `b:int` (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `?c:int. (b:int) pow p - b * &(d EXP (p - 1)) = &p * c`
  (X_CHOOSE_TAC `c:int`) THENL
   [MP_TAC(SPEC_ALL RH_ARTIN_HASSE_INT_FERMAT) THEN
    MP_TAC(SPECL [`d:num`; `p:num`] FERMAT_LITTLE_PRIME) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      ALL_TAC] THEN
    REWRITE_TAC[num_congruent; int_congruent; int_divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `e:int`) THEN DISCH_THEN(X_CHOOSE_TAC `f:int`) THEN
    EXISTS_TAC `f - b * e:int` THEN
    UNDISCH_TAC `(b:int) pow p - b = &p * f` THEN
    UNDISCH_TAC `(&(d EXP (p - 1)):int) - &1 = &p * e` THEN
    SPEC_TAC(`(b:int) pow p`,`B:int`) THEN
    SPEC_TAC(`(&(d EXP (p - 1))):int`,`D:int`) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  EXISTS_TAC `ring_div (k:B ring) (ring_of_int k c) (ring_of_num k (d EXP p))` THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`c:int`; `d EXP p`] THEN
    ASM_SIMP_TAC[PRIME_DIVEXP_EQ];
    ALL_TAC] THEN
UNDISCH_TAC `x = ring_div k (ring_of_int k b) (ring_of_num (k:B ring) d)` THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `ring_of_int (k:B ring)`) THEN
  REWRITE_TAC[RING_OF_INT_SUB; RING_OF_INT_POW; RING_OF_INT_MUL;
              RING_OF_INT_OF_NUM; RING_OF_NUM_EXP] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(ring_of_num k d = ring_0 (k:B ring)) /\
                ~(ring_pow k (ring_of_num k d) (p - 1) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM_EXP; RH_ARTIN_HASSE_NUM_NONZERO; PRIME_DIVEXP_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[ring_pow; ring_div; RING_MUL_POW; RING_OF_INT; RING_INV; RING_OF_NUM;
    RING_POW_INV; RH_ARTIN_HASSE_FERMAT_FIELD; RING_POW]);;

let RH_ARTIN_HASSE_INDEX_FACT_LT = prove
 (`!p j. prime p /\ ~(j = 0) ==> index p (FACT j) < j`,
  GEN_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `j:num` THEN
  DISCH_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MP_TAC(SPEC_ALL RH_LOCAL_DATA_INDEX_FACT_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `j DIV p = 0` THENL
   [ASM_REWRITE_TAC[FACT; INDEX_1] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j DIV p`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`j:num`; `p:num`] DIV_MUL_LE) THEN
  SUBGOAL_THEN `2 * (j DIV p) <= p * (j DIV p)` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let RH_ARTIN_HASSE_DIV_CANCEL = prove
 (`!r (a:A) e m.
     field r /\ a IN ring_carrier r /\ e IN ring_carrier r /\
     m IN ring_carrier r /\ ~(e = ring_0 r) /\ ~(m = ring_0 r)
     ==> ring_mul r (ring_mul r a e) (ring_inv r (ring_mul r e m)) =
         ring_div r a m`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let RH_ARTIN_HASSE_RESCALE_COEFF_FORM = prove
 (`!(k:B ring) p j.
        field k /\ ring_char k = 0 /\ prime p
        ==> ?e m. ~(p divides m) /\ e <= j /\ (~(j = 0) ==> e < j) /\
                  coeff j (rh_powser_rescale k (ring_of_num k p)
                                            (rh_powser_exp k)) =
                  ring_div k (ring_of_num k (p EXP (j - e))) (ring_of_num k m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MP_TAC(SPECL [`FACT j`; `p:num`] INDEX_DECOMPOSITION) THEN
  ASM_SIMP_TAC[FACT_NZ; ARITH_RULE `2 <= p ==> ~(p = 1)`] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `e = index p (FACT j)` THEN
  SUBGOAL_THEN `e <= j /\ (~(j = 0) ==> e < j)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL RH_ARTIN_HASSE_INDEX_FACT_LT) THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[] THENL
     [UNDISCH_TAC `index p (FACT j) = e` THEN
      ASM_REWRITE_TAC[FACT; INDEX_1] THEN ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`e:num`; `m:num`] THEN ASM_REWRITE_TAC[coeff; rh_powser_rescale;
    rh_powser_exp] THEN
  ASM_SMT_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP; RING_POW_ADD; RING_OF_NUM;
    RH_ARTIN_HASSE_DIV_CANCEL; RING_CHAR_EQ_0; EXP_EQ_0;
    RH_ARTIN_HASSE_NUM_NONZERO]);;

let RH_ARTIN_HASSE_ZP_VALUE = prove
 (`!(k:B ring) p v x.
        field k /\ prime p /\ nonarchimedean_absolute_value k v /\
        v (ring_of_num k p) < &1 /\
        x IN {x | ?b d. ~(p divides d) /\
                        x = ring_div k (ring_of_int k b) (ring_of_num k d)}
        ==> v x <= &1`,
  ASM_SMT_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; ABSOLUTE_VALUE_DIV;
    RING_OF_INT; RING_OF_NUM; RH_LOCAL_DATA_AV_NAT_CAST_OF_NOT_DVD;
      NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INT]);;

let RH_ARTIN_HASSE_INTEGRAL = prove
 (`!(k:B ring) p v n.
        field k /\ ring_char k = 0 /\ prime p /\
        nonarchimedean_absolute_value k v /\ v (ring_of_num k p) < &1
        ==> v (coeff n (rh_artin_hasse_series k p)) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_ARTIN_HASSE_ZP_VALUE THEN
  MAP_EVERY EXISTS_TAC [`k:B ring`; `p:num`] THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  MATCH_MP_TAC RH_ARTIN_HASSE_DWORK THEN
  MAP_EVERY EXISTS_TAC [`k:B ring`; `p:num`;
    `rh_powser_rescale k (ring_of_num k p) (rh_powser_exp (k:B ring))`] THEN
  ASM_SIMP_TAC[RH_ARTIN_HASSE_ZP_SUBRING; RH_ARTIN_HASSE_SERIES_EQ] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ARTIN_HASSE_ZP_FERMAT];
    ASM_SIMP_TAC[rh_artin_hasse_series; RH_POWSER_SUBST_POWERSERIES;
      RH_ARTIN_HASSE_LOG_POWERSERIES; coeff; rh_powser_exp; RING_INV; RING_OF_NUM];
    ASM_SIMP_TAC[COEFF_0; RH_ARTIN_HASSE_CONSTANT_COEFF_SERIES];
    ASM_SMT_TAC[RH_ARTIN_HASSE_RESCALE_COEFF_FORM; RING_OF_INT_OF_NUM];
    ASM_SIMP_TAC[coeff; rh_powser_rescale; rh_powser_exp; FACT; ring_pow; RING_OF_NUM_1;
      RING_INV_1; RING_MUL_LID; RING_1];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL RH_ARTIN_HASSE_RESCALE_COEFF_FORM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `ring_div k (ring_of_num k (p EXP (j - e - 1)))
                           (ring_of_num (k:B ring) m)` THEN
    ASM_SMT_TAC[RING_OF_INT_OF_NUM; EXP; RING_OF_NUM_MUL; ring_div;
      RING_MUL_ASSOC; RING_OF_NUM; RING_INV]]);;
