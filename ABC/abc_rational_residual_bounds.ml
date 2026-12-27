(* ========================================================================= *)
(* Weight bounds in the residual lemma: substituting the digits into the     *)
(* residual of the pulled-back auxiliary polynomial preserves the weight     *)
(* bound (mu T - the sum of quota n) p^(s-1) and the energy bound            *)
(* (s - 1) T p^(s-1) of the representatives.                                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - As in ABC/abc_rational_representatives.ml; abc_witt_deg,                *)
(*   abc_witt_low, abc_witt_wt, abc_witt_energy as in                        *)
(*   ABC/abc_witt_weight.ml and ABC/abc_witt_defs.ml, abc_count_x_wt and     *)
(*   abc_count_pull as in ABC/abc_count_statement.ml.                        *)
(* - The two bounds are ABC_RATIONAL_REPRESENTATIVES_DEG_REP and             *)
(*   _ENERGY_REP, for a valid form over vs, l < 3 and f in                   *)
(*   poly_ring (integer_mod_ring p) (abc_count_slot s).                      *)
(* - The hypotheses on p and s are prime p /\ ~(p = 2) and ~(s = 0).         *)
(* - The proofs use ABC_COUNT_PULL_SLOT of ABC/abc_count_pull.ml; the        *)
(*   inputs beyond E are replaced by zero vectors                            *)
(*   (ABC_RATIONAL_REPRESENTATIVES_REP_RESTRICT of                           *)
(*   ABC/abc_rational_representatives.ml); internal lemmas                   *)
(*   ABC_RATIONAL_RESIDUAL_BOUNDS_POLY_UNIV, _DEG_A, _DEG_DISC,              *)
(*   _W_DEG_DIGIT and _W_ENERGY_DIGIT.                                       *)
(* - Variables: the form and the parameter T are Fm and Td (F and T are HOL  *)
(*   constants).                                                             *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_rational_representatives.ml";;
needs "ABC/abc_residual_budget.ml";;
needs "ABC/abc_witt_expand.ml";;
needs "ABC/abc_count_pull.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_RATIONAL_RESIDUAL_BOUNDS_POLY_UNIV = prove
 (`!(vs:V->bool) p.
        p IN ring_carrier(poly_ring integer_ring vs)
        ==> p IN ring_carrier(poly_ring integer_ring (:V))`,
  MATCH_ACCEPT_TAC ABC_RATIONAL_PROBES_POLY_UNIV);;

let ABC_RATIONAL_RESIDUAL_BOUNDS_DEG_A = prove
 (`!(vs:V->bool) E Fm m.
        abc_rational_form vs E Fm /\ m < 3
        ==> abc_witt_deg integer_ring (\i. &1)
              (&(abc_rational_form_k E Fm m)) (abc_rational_form_a E Fm m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_rational_form] THEN STRIP_TAC THEN
  SIMP_TAC[abc_rational_form_a; abc_rational_form_k; REAL_OF_NUM_SUM; FINITE_NUMSEG_LT;
    GSYM REAL_OF_NUM_MUL] THEN
  MATCH_MP_TAC ABC_WITT_DEG_PROD THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN X_GEN_TAC `x:num` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `abc_rational_form_g (Fm:(V)abc_rational_form) m x IN
                ring_carrier(poly_ring integer_ring (:V))` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_RATIONAL_RESIDUAL_BOUNDS_POLY_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW; POLY_RING_CLAUSES] THEN
  MATCH_MP_TAC ABC_WITT_DEG_POW THEN
  RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING_CLAUSES; IN_ELIM_THM]) THEN
  ASM_SIMP_TAC[ABC_WITT_DEG_ONE_NAT_IFF]);;

let ABC_RATIONAL_RESIDUAL_BOUNDS_DEG_DISC = prove
 (`!(vs:V->bool) E Fm l.
        abc_rational_form vs E Fm /\ l < 3
        ==> abc_witt_deg integer_ring (\i. &1)
              (if l = 0 then &(abc_rational_form_k E Fm 0)
               else &(abc_rational_form_big_k Fm))
              (abc_rational_discrepancy (poly_ring integer_ring (:V))
                 (abc_rational_form_a E Fm) l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_rational_discrepancy] THEN
  ASM_CASES_TAC `l = 2` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[ARITH; POLY_RING_CLAUSES] THEN
    SUBGOAL_THEN
     `!m. m < 3 ==> abc_witt_deg integer_ring (\i. &1)
                      (&(abc_rational_form_big_k (Fm:(V)abc_rational_form)))
                      (abc_rational_form_a E Fm m)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[ABC_WITT_DEG_MONO; ABC_RATIONAL_RESIDUAL_BOUNDS_DEG_A;
        ABC_RATIONAL_FORM_K_LE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABC_WITT_DEG_SUB; ARITH; ABC_WITT_DEG_ADD];
    REWRITE_TAC[POLY_RING_CLAUSES; ABC_WITT_DEG_ZERO]]);;

let ABC_RATIONAL_RESIDUAL_BOUNDS_W_DEG_DIGIT = prove
 (`!p s (g:(V->num)->int) d.
        prime p /\ ~(p = 2) /\ g IN ring_carrier(poly_ring integer_ring (:V)) /\
        abc_witt_deg integer_ring (\i. &1) d g
        ==> abc_witt_w_deg p s (integer_mod_ring p) (abc_witt_wt p) d
              (abc_rational_representatives_digit_w p s g)`,
  ASM_SMT_TAC[abc_rational_representatives_digit_w; ABC_WITT_DEG_EXPAND_W;
    IN_RING_POLYNOMIAL_CARRIER_COMPOSE; RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
    ABC_WITT_DEG_MAP]);;

let ABC_RATIONAL_REPRESENTATIVES_DEG_REP = prove
 (`!p s (vs:V->bool) E Fm (eps:real) (rho:real) Td f l.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ abc_rational_form vs E Fm /\
        f IN ring_carrier(poly_ring (integer_mod_ring p) (abc_count_slot s)) /\
        l < 3 /\
        abc_witt_deg (integer_mod_ring p) (abc_witt_wt p) (&Td * &p pow (s - 1))
          (abc_count_pull p s (integer_mod_ring p)
             (abc_rational_from_dir (abc_witt_w p s (integer_mod_ring p)) l) f) /\
        abc_witt_low (integer_mod_ring p) (abc_count_x_wt p)
          ((&1 / &2 - eps) * (&Td * &p pow (s - 1)))
          (abc_count_pull p s (integer_mod_ring p)
             (abc_rational_from_dir (abc_witt_w p s (integer_mod_ring p)) l) f)
        ==> abc_witt_deg (integer_mod_ring p) (abc_witt_wt p)
              ((abc_rational_form_mu E Fm eps l * &Td -
                sum {i | i < E}
                  (\i. &(abc_rational_quota eps Td i) *
                       &(abc_rational_form_n Fm l i))) *
               &p pow (s - 1))
              (abc_rational_representatives_rep p s E Fm eps rho Td f l)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_RATIONAL_REPRESENTATIVES_REP_RESTRICT] THEN
  ABBREV_TAC
   `pf = abc_count_pull p s (integer_mod_ring p)
          (abc_rational_from_dir (abc_witt_w p s (integer_mod_ring p)) l) f` THEN
  SUBGOAL_THEN
   `pf IN ring_carrier(poly_ring (integer_mod_ring p) (abc_count_slot s)) /\
    ring_polynomial (integer_mod_ring p) pf`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_COUNT_PULL_SLOT; ABC_RATIONAL_FROM_DIR_IN; POLY_RING_IMP_POLYNOMIAL];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV) [GSYM I_O_ID] THEN
  MATCH_MP_TAC ABC_WITT_DEG_WAEVAL_SCALED THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `s:num`;
    `abc_residual_var_assign
       (\i. if i < E then &(abc_rational_form_n (Fm:(V)abc_rational_form) l i)
            else &0)
       (if l = 0 then &(abc_rational_form_k E Fm 0)
        else &(abc_rational_form_big_k Fm))
       (&(abc_rational_form_big_k Fm))`] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_I; ABC_RESIDUAL_RESIDUAL_IN_CARRIER; FINITE_NUMSEG_LT] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABC_RESIDUAL_VAR_INDUCT THEN REWRITE_TAC[abc_residual_var_assign] THEN
    ASM_SMT_TAC[RING_0; POLY_RING_CLAUSES; ABC_RATIONAL_REPRESENTATIVES_DIGIT_W_SLOT];
    MP_TAC(ISPECL
   [`p:num`; `s:num`; `integer_mod_ring p`; `{i:num | i < E}`;
    `abc_rational_pow_idx`; `pf:(num#num->num)->int`; `&Td * &p pow (s - 1)`;
    `\i. if i < E then &(abc_rational_form_n (Fm:(V)abc_rational_form) l i)
         else &0`;
    `if l = 0 then &(abc_rational_form_k E (Fm:(V)abc_rational_form) 0)
     else &(abc_rational_form_big_k Fm)`;
    `&(abc_rational_form_big_k (Fm:(V)abc_rational_form))`;
    `(&1 / &2 - eps) * (&Td * &p pow (s - 1))`;
    `if l = 0 then &(abc_rational_form_k E (Fm:(V)abc_rational_form) 0)
     else &(abc_rational_form_big_k Fm)`;
    `rho * (&Td * &p pow (s - 1))`;
    `abc_rational_representatives_powers p s eps Td`]
   ABC_RESIDUAL_DEG_RESIDUAL_CHEAPER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; REAL_POS; REAL_LE_REFL] THEN
  CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_OF_NUM_LE; LE_REFL; ABC_RATIONAL_FORM_K_LE;
      ARITH];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&(abc_rational_form_k E (Fm:(V)abc_rational_form) l)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[abc_rational_form_k; REAL_OF_NUM_SUM; FINITE_NUMSEG_LT; REAL_OF_NUM_MUL;
      REAL_LE_REFL];
    ASM_SMT_TAC[ABC_RATIONAL_FORM_K_LE]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] ABC_WITT_DEG_MONO)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[abc_rational_form_mu; abc_rational_representatives_powers] THEN
  SUBGOAL_THEN
   `sum {i | i < E} (\i. &(p EXP (s - 1) * abc_rational_quota eps Td i) *
                         (if i < E then &(abc_rational_form_n (Fm:(V)abc_rational_form) l i)
                          else &0)) =
    &p pow (s - 1) *
    sum {i | i < E} (\i. &(abc_rational_quota eps Td i) * &(abc_rational_form_n Fm l i))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
    SIMP_TAC[IN_ELIM_THM; GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN REAL_ARITH_TAC;
    MATCH_MP_TAC ABC_RESIDUAL_VAR_INDUCT THEN
  REWRITE_TAC[abc_residual_var_assign] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_RATIONAL_RESIDUAL_BOUNDS_W_DEG_DIGIT; abc_rational_form;
     ABC_RATIONAL_RESIDUAL_BOUNDS_POLY_UNIV; ABC_WITT_DEG_ONE_NAT_IFF; RING_POLYNOMIAL;
     abc_witt_w_deg; ABC_WITT_DEG_ZERO];
    MATCH_MP_TAC ABC_RATIONAL_RESIDUAL_BOUNDS_W_DEG_DIGIT THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[ABC_RATIONAL_RESIDUAL_BOUNDS_POLY_UNIV;
                    ABC_RATIONAL_REPRESENTATIVES_DISC_IN];
      ASM_SIMP_TAC[ABC_RATIONAL_RESIDUAL_BOUNDS_DEG_DISC]];
    MATCH_MP_TAC ABC_RATIONAL_RESIDUAL_BOUNDS_W_DEG_DIGIT THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `abc_rational_complement_coord l < 3` ASSUME_TAC THENL
     [REWRITE_TAC[abc_rational_complement_coord] THEN ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[ABC_RATIONAL_RESIDUAL_BOUNDS_POLY_UNIV;
                    ABC_RATIONAL_REPRESENTATIVES_A_IN];
      ASM_SMT_TAC[ABC_WITT_DEG_MONO; ABC_RATIONAL_RESIDUAL_BOUNDS_DEG_A;
        ABC_RATIONAL_FORM_K_LE]]]]);;

let ABC_RATIONAL_RESIDUAL_BOUNDS_W_ENERGY_DIGIT = prove
 (`!p s (g:(V->num)->int).
        prime p /\ ~(p = 2) /\ g IN ring_carrier(poly_ring integer_ring (:V))
        ==> abc_witt_w_energy p s (integer_mod_ring p) (abc_witt_energy p)
              (abc_rational_representatives_digit_w p s g)`,
  ASM_SMT_TAC[abc_rational_representatives_digit_w; ABC_WITT_W_ENERGY_EXPAND_W;
    INTEGER_MOD_RING_CHAR; IN_RING_POLYNOMIAL_CARRIER_COMPOSE;
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

let ABC_RATIONAL_REPRESENTATIVES_ENERGY_REP = prove
 (`!p s (vs:V->bool) E Fm (eps:real) (rho:real) Td f l.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ abc_rational_form vs E Fm /\
        f IN ring_carrier(poly_ring (integer_mod_ring p) (abc_count_slot s)) /\
        l < 3 /\
        abc_witt_deg (integer_mod_ring p) (abc_witt_wt p) (&Td * &p pow (s - 1))
          (abc_count_pull p s (integer_mod_ring p)
             (abc_rational_from_dir (abc_witt_w p s (integer_mod_ring p)) l) f)
        ==> abc_witt_deg (integer_mod_ring p) (abc_witt_energy p)
              ((&s - &1) * (&Td * &p pow (s - 1)))
              (abc_rational_representatives_rep p s E Fm eps rho Td f l)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_RATIONAL_REPRESENTATIVES_REP_RESTRICT] THEN
  ABBREV_TAC
   `pf = abc_count_pull p s (integer_mod_ring p)
          (abc_rational_from_dir (abc_witt_w p s (integer_mod_ring p)) l) f` THEN
  SUBGOAL_THEN
   `pf IN ring_carrier(poly_ring (integer_mod_ring p) (abc_count_slot s)) /\
    ring_polynomial (integer_mod_ring p) pf`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_COUNT_PULL_SLOT; ABC_RATIONAL_FROM_DIR_IN; POLY_RING_IMP_POLYNOMIAL];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV) [GSYM I_O_ID] THEN
  MATCH_MP_TAC ABC_WITT_DEG_WAEVAL_ENERGY THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_I; ABC_RESIDUAL_RESIDUAL_IN_CARRIER; FINITE_NUMSEG_LT] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABC_RESIDUAL_VAR_INDUCT THEN REWRITE_TAC[abc_residual_var_assign] THEN
    ASM_SMT_TAC[RING_0; POLY_RING_CLAUSES; ABC_RATIONAL_REPRESENTATIVES_DIGIT_W_SLOT];
    MATCH_MP_TAC ABC_RESIDUAL_DEG_RESIDUAL_ENERGY THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; INTEGER_MOD_RING_CHAR] THEN
    ASM_SMT_TAC[ABC_WITT_DEG_TO_ENERGY; ABC_COUNT_SLOT_WP];
    MATCH_MP_TAC ABC_RESIDUAL_VAR_INDUCT THEN
    ASM_SMT_TAC[abc_residual_var_assign; ABC_RATIONAL_RESIDUAL_BOUNDS_W_ENERGY_DIGIT;
      ABC_RATIONAL_RESIDUAL_BOUNDS_POLY_UNIV; abc_rational_form; abc_witt_w_energy;
      ABC_WITT_DEG_ZERO; ABC_RATIONAL_REPRESENTATIVES_DISC_IN;
      ABC_RATIONAL_REPRESENTATIVES_A_IN; abc_rational_complement_coord]]);;
