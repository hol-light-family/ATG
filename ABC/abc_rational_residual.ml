(* ========================================================================= *)
(* Transfer from an auxiliary polynomial as in section 3 to the residuals    *)
(* in three directions (section 4.5): the stability lemma implies the        *)
(* residual lemma (with the common polynomial and the representatives of     *)
(* ABC/abc_rational_representatives.ml, their degree and energy bounds,      *)
(* and the jet agreement, the increment being estimated from the addition    *)
(* relation at the point).                                                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The residual lemma has no constant: ABC_RATIONAL_RESIDUAL_OF_STABILITY  *)
(*   states it. The theorem is polymorphic in the type variables V and I     *)
(*   and quantifies over variable sets vs:V->bool and label sets             *)
(*   labs:I->bool (istar IN labs; the labels i range over labs); the form    *)
(*   is valid over vs (abc_rational_form vs E Fm). The integers              *)
(*   poly_evaluate integer_ring (abc_rational_form_a E Fm l) (z i) are       *)
(*   cast into the Witt ring by ring_of_int. It is cited at V = idx,         *)
(*   I = num (ABC/abc_rational_assembly.ml).                                 *)
(* - Residuals as in ABC/abc_rational_residual_condition.ml,                 *)
(*   abc_rational_from_dir as in ABC/abc_rational_directions.ml (over the    *)
(*   Witt ring abc_witt_w p s (integer_mod_ring p), directions l < 3), the   *)
(*   good targets as abc_vanishing_target_good of                            *)
(*   ABC/abc_vanishing_statement.ml (index set the l < 3), the auxiliary     *)
(*   polynomial f in poly_ring (integer_mod_ring p) (abc_count_slot s) and   *)
(*   the vector notation as abc_count_vec2 (ABC/abc_count_statement.ml).     *)
(* - The hypotheses on p and s are prime p /\ ~(p = 2) and ~(s = 0).         *)
(* - Variables: the form and the parameter T are Fm and Td (F and T are HOL  *)
(*   constants).                                                             *)
(* - The stability lemma (ABC_VANISHING_STABILITY of                         *)
(*   ABC/abc_vanishing_stability.ml) is not an antecedent: it is cited in    *)
(*   ABC/abc_residual_extract.ml for ABC_RESIDUAL_EXTRACT, which is used     *)
(*   at the ring type int (integer_mod_ring p) and the variable type         *)
(*   (num)abc_residual_var#num (the formal expansion over the x < E).        *)
(*   ABC_RATIONAL_RESIDUAL_LOW_INC (the increment estimate) is an internal   *)
(*   lemma.                                                                  *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_count_pull_bounds.ml";;
needs "ABC/abc_rational_agreement.ml";;
needs "ABC/abc_rational_residual_bounds.ml";;
needs "ABC/abc_rational_residual_lemma.ml";;
needs "ABC/abc_witt_expand.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_RATIONAL_RESIDUAL_EVAL_DISCREPANCY = prove
 (`!E (Fm:(V)abc_rational_form) l (z:V->int).
        poly_evaluate integer_ring (abc_rational_form_a E Fm 0) z +
        poly_evaluate integer_ring (abc_rational_form_a E Fm 1) z =
        poly_evaluate integer_ring (abc_rational_form_a E Fm 2) z
        ==> poly_evaluate integer_ring
              (abc_rational_discrepancy (poly_ring integer_ring (:V))
                 (abc_rational_form_a E Fm) l) z = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_rational_discrepancy] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[POLY_RING_CLAUSES; POLY_EVALUATE_0; INTEGER_RING]] THEN
  SUBGOAL_THEN
   `!l. ring_polynomial integer_ring
          (abc_rational_form_a E (Fm:(V)abc_rational_form) l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN
    MP_TAC(ISPECL [`poly_ring integer_ring (:V)`; `{x:num | x < E}`;
      `\x. ring_pow (poly_ring integer_ring (:V))
             (abc_rational_form_g (Fm:(V)abc_rational_form) k x)
             (abc_rational_pow_idx x)`] RING_PRODUCT) THEN
    ASM_SIMP_TAC[abc_rational_form_a; POLY_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[POLY_RING_CLAUSES; POLY_EVALUATE_SUB; POLY_EVALUATE_ADD;
    RING_POLYNOMIAL_ADD; INTEGER_RING; INTEGER_RING_SUB]);;

let ABC_RATIONAL_RESIDUAL_LOW_INC = prove
 (`!p s E (Fm:(V)abc_rational_form) l (z:V->int).
        prime p /\ ~(p = 2) /\
        poly_evaluate integer_ring (abc_rational_form_a E Fm 0) z +
        poly_evaluate integer_ring (abc_rational_form_a E Fm 1) z =
        poly_evaluate integer_ring (abc_rational_form_a E Fm 2) z
        ==> abc_witt_w_low p s (integer_mod_ring p) (abc_witt_wt p) (&1)
              (abc_witt_shift p s (integer_mod_ring p)
                 (\j. ring_of_int (abc_witt_w p s (integer_mod_ring p)) (z j)) o
               abc_rational_representatives_digit_w p s
                 (abc_rational_discrepancy (poly_ring integer_ring (:V))
                    (abc_rational_form_a E Fm) l))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_rational_representatives_digit_w] THEN
  SUBGOAL_THEN
   `poly_evaluate integer_ring
      (abc_rational_discrepancy (poly_ring integer_ring (:V))
         (abc_rational_form_a E (Fm:(V)abc_rational_form)) l) z = &0`
  MP_TAC THENL
   [MATCH_MP_TAC ABC_RATIONAL_RESIDUAL_EVAL_DISCREPANCY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_rational_discrepancy (poly_ring integer_ring (:V))
      (abc_rational_form_a E (Fm:(V)abc_rational_form)) l IN
    ring_carrier(poly_ring integer_ring (:V))`
  MP_TAC THENL
   [ASM_SMT_TAC[abc_rational_discrepancy; RING_0; RING_SUB; abc_rational_form_a;
     RING_PRODUCT; RING_ADD];
    ALL_TAC] THEN
  SPEC_TAC(`abc_rational_discrepancy (poly_ring integer_ring (:V))
              (abc_rational_form_a E (Fm:(V)abc_rational_form)) l`,
           `g:(V->num)->int`) THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_WITT_W_LOW_EXPAND_W_SHIFT THEN ASM_REWRITE_TAC[RING_OF_INT] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IN_RING_POLYNOMIAL_CARRIER_COMPOSE;
     RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `abc_witt_w p s (integer_mod_ring p)`; `z:V->int`;
                 `ring_of_int (abc_witt_w p s (integer_mod_ring p))`; `(:V)`;
                 `g:(V->num)->int`] POLY_EVALUATE_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING; SUBSET_UNIV;
    poly_evaluate; o_DEF; RING_OF_INT_0]);;

let ABC_RATIONAL_RESIDUAL_OF_STABILITY = prove
 (`!p s (eps:real) (rho:real).
      prime p /\ ~(p = 2) /\ ~(s = 0) /\ &s * rho <= eps / &2
      ==> !(vs:V->bool) (labs:I->bool) E Td (Fm:(V)abc_rational_form).
            abc_rational_form vs E Fm /\ E < p
            ==> !(z:I->V->int) istar.
                  istar IN labs /\
                  (!i. i IN labs
                       ==> poly_evaluate integer_ring
                             (abc_rational_form_a E Fm 0) (z i) +
                           poly_evaluate integer_ring
                             (abc_rational_form_a E Fm 1) (z i) =
                           poly_evaluate integer_ring
                             (abc_rational_form_a E Fm 2) (z i))
                  ==> !f. f IN ring_carrier(poly_ring (integer_mod_ring p)
                                                      (abc_count_slot s)) /\
                         abc_vanishing_target_good p s (integer_mod_ring p) eps
                            (&Td * &p pow (s - 1)) {l | l < 3}
                            (abc_rational_from_dir
                               (abc_witt_w p s (integer_mod_ring p))) f /\
                          ~(abc_witt_waeval
                              (integer_mod_ring p,integer_mod_ring p) I
                              (abc_count_vec2
                                 (ring_of_int
                                    (abc_witt_w p s (integer_mod_ring p))
                                    (poly_evaluate integer_ring
                                       (abc_rational_form_a E Fm 0)
                                       (z istar)))
                                 (ring_of_int
                                    (abc_witt_w p s (integer_mod_ring p))
                                    (poly_evaluate integer_ring
                                       (abc_rational_form_a E Fm 1)
                                       (z istar))))
                              f =
                            ring_0 (integer_mod_ring p))
                          ==> abc_rational_has_residual p s vs labs E Fm eps
                                rho Td z istar`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  REWRITE_TAC[abc_vanishing_target_good; abc_vanishing_dir_good; IN_ELIM_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[abc_rational_has_residual] THEN
  EXISTS_TAC `abc_rational_representatives_common p s E (Fm:(V)abc_rational_form) f` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABC_RATIONAL_REPRESENTATIVES_COMMON_IN THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[ABC_RATIONAL_REPRESENTATIVES_COMMON_EVAL];
    ALL_TAC] THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  EXISTS_TAC `abc_rational_representatives_rep p s E (Fm:(V)abc_rational_form)
                eps rho Td f l` THEN
  ASM_SIMP_TAC[ABC_COUNT_DEG_PULL; ABC_RATIONAL_FROM_DIR_IN;
    ABC_RATIONAL_REPRESENTATIVES_REP_IN; ABC_RATIONAL_REPRESENTATIVES_DEG_REP;
    ABC_RATIONAL_REPRESENTATIVES_ENERGY_REP; ABC_RATIONAL_REPRESENTATIVES_JET_REP;
    RING_OF_INT; abc_vanishing_target_good; abc_vanishing_dir_good; IN_ELIM_THM;
    ABC_RATIONAL_RESIDUAL_LOW_INC; ETA_AX]);;
