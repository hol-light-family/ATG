(* ========================================================================= *)
(* Values of the place absolute values: the step p^(1/e) of a finite place   *)
(* and the valuation, integrality, the value at the residue prime,           *)
(* uniqueness and equivalence, restriction, finiteness of supports.          *)
(*                                                                           *)
(* Conventions: see the header of Tensor/tr_arith_place_defs.ml.             *)
(*                                                                           *)
(* Valuations. The valuation is dedekind_valuation (ring_of_integers k,k)    *)
(* I P x (v_P(x) below), an integer, the exponent of P in x, unspecified at  *)
(* x = 0: a statement that gives the value of v_P(x) has x nonzero, and      *)
(* abv x <= 1 is x = 0 or v_P(x) >= 0 (TR_ARITH_FIN_PLACE_ABV_LE_ONE_IFF).   *)
(* The absolute value is tied to the valuation by                            *)
(* TR_ARITH_FIN_PLACE_ABV_EQ_STEP: abv x = step zpow --v_P(x), with          *)
(* step = tr_arith_fin_place_step k P.                                       *)
(*                                                                           *)
(* Equivalence. That two absolute values u, w are equivalent is written as   *)
(* in ANT/absolute_values.ml without a constant: for some real s > 0,        *)
(* w x = u x rpow s for all x in the carrier. Nontriviality is some nonzero  *)
(* x with value different from 1.                                            *)
(*                                                                           *)
(* All but finitely many. A statement for all but finitely many places is    *)
(* the finiteness of the set of exceptions: TR_ARITH_PLACE_FINITE_IS_INF     *)
(* (the infinite places), TR_ARITH_PLACE_EVENTUALLY_ONE (the places where a  *)
(* nonzero x has a value different from 1). The places with a given residue  *)
(* prime or base are finitely many (TR_ARITH_FIN_PLACE_FINITE_RES_PRIME,     *)
(* TR_ARITH_PLACE_FINITE_BASE).                                              *)
(*                                                                           *)
(* Statements about log need x nonzero (HOL log 0 is unspecified).           *)
(*                                                                           *)
(* Priority: prioritize_real(); every arithmetic variable is typed anyway.   *)
(* ========================================================================= *)
(* Pruned for this repository: 53 of the 65 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_arith_place_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The step of a finite place: the inverse value of a uniformizer.           *)
(* ------------------------------------------------------------------------- *)

let tr_arith_fin_place_step = new_definition
 `tr_arith_fin_place_step (k:A ring) (P:A->bool) =
        &(tr_arith_fin_place_res_prime k P) rpow inv(&(tr_arith_fin_place_e k P))`;;

let TR_ARITH_FIN_PLACE_ONE_LT_STEP = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> &1 < tr_arith_fin_place_step k P`,
  ASM_SMT_TAC[tr_arith_fin_place_step; RPOW_LT_1; REAL_LT_INV_EQ; TR_ARITH_FIN_PLACE_E_POS;
    TR_ARITH_FIN_PLACE_RES_PRIME; PRIME_GE_2]);;

let TR_ARITH_FIN_PLACE_STEP_POS = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> &0 < tr_arith_fin_place_step k P`,
  MESON_TAC[TR_ARITH_FIN_PLACE_ONE_LT_STEP; REAL_LT_TRANS; REAL_LT_01]);;

let TR_ARITH_FIN_PLACE_RES_PRIME_POS = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> &0 < &(tr_arith_fin_place_res_prime k P)`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_RES_PRIME; PRIME_GE_2]);;

let TR_ARITH_FIN_PLACE_STEP_POW_E = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> tr_arith_fin_place_step k P pow tr_arith_fin_place_e k P =
            &(tr_arith_fin_place_res_prime k P)`,
  ASM_SMT_TAC[tr_arith_fin_place_step; RPOW_POW; RPOW_RPOW; TR_ARITH_FIN_PLACE_E_POS;
    REAL_MUL_LINV]);;

let TR_ARITH_FIN_PLACE_STEP_POW_DEG = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> tr_arith_fin_place_step k P pow tr_arith_fin_place_deg k P =
            &(ideal_norm (ring_of_integers k) P)`,
  ASM_SMT_TAC[tr_arith_fin_place_deg; REAL_POW_POW; TR_ARITH_FIN_PLACE_STEP_POW_E;
    TR_ARITH_FIN_PLACE_ABS_NORM_EQ; REAL_OF_NUM_POW]);;

(* ------------------------------------------------------------------------- *)
(* The absolute value through the valuation.                                 *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_FIN_PLACE_NORM_RPOW_STEP = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> &(ideal_norm (ring_of_integers k) P) rpow
            inv(&(tr_arith_fin_place_deg k P)) =
            tr_arith_fin_place_step k P`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_STEP_POW_DEG; RPOW_POW; RPOW_RPOW;
    TR_ARITH_FIN_PLACE_STEP_POS; TR_ARITH_FIN_PLACE_DEG_POS; REAL_MUL_RINV]);;

let TR_ARITH_FIN_PLACE_ABV_EQ_STEP = prove
 (`!(k:A ring) P x.
        number_field k /\ P IN tr_arith_fin_place k /\
        x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> tr_arith_fin_place_abv k P x =
            tr_arith_fin_place_step k P zpow
            --(dedekind_valuation (ring_of_integers k,k) I P x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_arith_fin_place_abv] THEN
  MP_TAC(SPEC_ALL FINITE_PLACE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_arith_fin_place; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) REAL_ZPOW_RPOW o lhand o snd) THEN
  ANTS_TAC THENL [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_NORM_RPOW_STEP; tr_arith_fin_place; IN_ELIM_THM]);;

let TR_ARITH_FIN_PLACE_DEDEKIND = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> field k /\ dedekind_domain (ring_of_integers k) /\
            field_of_fractions (ring_of_integers k,k) I /\
            ring_monomorphism (ring_of_integers k,k) I /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})`,
  SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; NUMBER_FIELD_IMP_FIELD; tr_arith_fin_place;
    IN_ELIM_THM]);;

let TR_ARITH_FIN_PLACE_ABV_0 = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> tr_arith_fin_place_abv k P (ring_0 k) = &0`,
  MESON_TAC[TR_ARITH_FIN_PLACE_ABV; ABSOLUTE_VALUE_0]);;

let TR_ARITH_FIN_PLACE_ABV_POS = prove
 (`!(k:A ring) P x.
        number_field k /\ P IN tr_arith_fin_place k /\ x IN ring_carrier k
        ==> &0 <= tr_arith_fin_place_abv k P x`,
  MESON_TAC[TR_ARITH_FIN_PLACE_ABV; ABSOLUTE_VALUE_POS]);;

let TR_ARITH_FIN_PLACE_ABV_EQ_STEP_ZPOW_IFF = prove
 (`!(k:A ring) P x n.
        number_field k /\ P IN tr_arith_fin_place k /\ x IN ring_carrier k
        ==> (tr_arith_fin_place_abv k P x = tr_arith_fin_place_step k P zpow n <=>
             ~(x = ring_0 k) /\
             dedekind_valuation (ring_of_integers k,k) I P x = --n)`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV_0; REAL_ZPOW_LT; TR_ARITH_FIN_PLACE_ABV_EQ_STEP;
    REAL_ZPOW_INJ; TR_ARITH_FIN_PLACE_ONE_LT_STEP]);;

let TR_ARITH_FIN_PLACE_ABV_LE_STEP_ZPOW_IFF = prove
 (`!(k:A ring) P x n.
        number_field k /\ P IN tr_arith_fin_place k /\ x IN ring_carrier k
        ==> (tr_arith_fin_place_abv k P x <= tr_arith_fin_place_step k P zpow n <=>
             x = ring_0 k \/
             --n <= dedekind_valuation (ring_of_integers k,k) I P x)`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV_0; REAL_ZPOW_LT;
    TR_ARITH_FIN_PLACE_ABV_EQ_STEP; REAL_ZPOW_MONO_LE_EQ;
    TR_ARITH_FIN_PLACE_ONE_LT_STEP]);;

let TR_ARITH_FIN_PLACE_EXISTS_ABV_EQ_STEP_ZPOW = prove
 (`!(k:A ring) P n.
        number_field k /\ P IN tr_arith_fin_place k
        ==> ?x. x IN ring_carrier k /\
                tr_arith_fin_place_abv k P x = tr_arith_fin_place_step k P zpow n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`; `P:A->bool`]
    DEDEKIND_VALUATION_UNIFORMIZER) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS; I_THM; TR_ARITH_FIN_PLACE_DEDEKIND] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC) (SPEC `n:int` INT_IMAGE) THENL
   [EXISTS_TAC `ring_pow k (ring_inv k t) m:A`;
    EXISTS_TAC `ring_pow k t m:A`] THEN
  ASM_SMT_TAC[RING_POW; RING_INV; TR_ARITH_FIN_PLACE_ABV_EQ_STEP_ZPOW_IFF; FIELD_POW_EQ_0;
    FIELD_INV_EQ_0; DEDEKIND_VALUATION_POW; DEDEKIND_VALUATION_INV; RING_OF_INTEGERS;
    RING_OF_INTEGERS_SUBSET; TR_ARITH_FIN_PLACE_DEDEKIND]);;

let TR_ARITH_FIN_PLACE_ABV_LE_ONE_IFF = prove
 (`!(k:A ring) P x.
        number_field k /\ P IN tr_arith_fin_place k /\ x IN ring_carrier k
        ==> (tr_arith_fin_place_abv k P x <= &1 <=>
             x = ring_0 k \/
             &0 <= dedekind_valuation (ring_of_integers k,k) I P x)`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV_LE_STEP_ZPOW_IFF; REAL_ZPOW_NUM]);;

let TR_ARITH_FIN_PLACE_ABV_LE_ONE = prove
 (`!(k:A ring) P x.
        number_field k /\ P IN tr_arith_fin_place k /\
        x IN ring_carrier(ring_of_integers k)
        ==> tr_arith_fin_place_abv k P x <= &1`,
  ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; TR_ARITH_FIN_PLACE_ABV_LE_ONE_IFF;
    TR_ARITH_FIN_PLACE_DEDEKIND; DEDEKIND_VALUATION_IMAGE; RING_OF_INTEGERS; I_THM]);;

let TR_ARITH_FIN_PLACE_ABV_EQ_ONE_IFF = prove
 (`!(k:A ring) P x.
        number_field k /\ P IN tr_arith_fin_place k /\
        x IN ring_carrier(ring_of_integers k)
        ==> (tr_arith_fin_place_abv k P x = &1 <=> ~(x IN P))`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV_LT_ONE_IFF; TR_ARITH_FIN_PLACE_ABV_LE_ONE]);;

let TR_ARITH_FIN_PLACE_MEM_POW_IFF = prove
 (`!(k:A ring) P x n.
        number_field k /\ P IN tr_arith_fin_place k /\
        x IN ring_carrier(ring_of_integers k)
        ==> (x IN ideal_pow (ring_of_integers k) P n <=>
             tr_arith_fin_place_abv k P x <=
             tr_arith_fin_place_step k P zpow --(&n))`,
  ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; TR_ARITH_FIN_PLACE_ABV_LE_STEP_ZPOW_IFF;
    TR_ARITH_FIN_PLACE_DEDEKIND; IN_RING_IDEAL_0; RING_OF_INTEGERS;
    RING_IDEAL_IDEAL_POW; DEDEKIND_IN_IDEAL_POW_VALUATION; DEDEKIND_VALUATION_IMAGE;
    I_THM]);;

let TR_ARITH_FIN_PLACE_IS_INTEGRAL_IFF = prove
 (`!(k:A ring) x.
        number_field k /\ x IN ring_carrier k
        ==> (x IN ring_carrier(ring_of_integers k) <=>
             !P. P IN tr_arith_fin_place k ==> tr_arith_fin_place_abv k P x <= &1)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `x = ring_0(k:A ring)` THENL
   [ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_ABV_0; REAL_POS] THEN
    MESON_TAC[RING_0; RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_ABV_LE_ONE_IFF] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`; `x:A`]
    DEDEKIND_VALUATION_INTEGRAL) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; IMAGE_I; RING_OF_INTEGERS] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The residue prime.                                                        *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_FIN_PLACE_VALUATION_RES_PRIME = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> dedekind_valuation (ring_of_integers k,k) I P
              (ring_of_num k (tr_arith_fin_place_res_prime k P)) =
            &(tr_arith_fin_place_e k P)`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_DEDEKIND; TR_ARITH_FIN_PLACE_RES_PRIME;
    TR_ARITH_RING_OF_NUM_NONZERO; PRIME_0; DEDEKIND_VALUATION_IMAGE; RING_OF_INTEGERS; I_THM;
    RING_OF_NUM; tr_arith_fin_place_e; RAMIFICATION_INDEX_INTEGER_RING; PRIME_IMP_RING_IDEAL;
    tr_arith_fin_place_res_prime]);;

let TR_ARITH_FIN_PLACE_ABV_RES_PRIME = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> tr_arith_fin_place_abv k P
              (ring_of_num k (tr_arith_fin_place_res_prime k P)) =
            inv(&(tr_arith_fin_place_res_prime k P))`,
  ASM_SMT_TAC[TR_ARITH_RING_OF_NUM_NONZERO; PRIME_0; TR_ARITH_FIN_PLACE_RES_PRIME;
    TR_ARITH_FIN_PLACE_ABV_EQ_STEP; RING_OF_NUM; TR_ARITH_FIN_PLACE_VALUATION_RES_PRIME;
    REAL_ZPOW_NEG; REAL_ZPOW_NUM; TR_ARITH_FIN_PLACE_STEP_POW_E]);;

let TR_ARITH_FIN_PLACE_ABV_RES_PRIME_LT_ONE = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> tr_arith_fin_place_abv k P
              (ring_of_num k (tr_arith_fin_place_res_prime k P)) < &1`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV_RES_PRIME; REAL_INV_LT_1; TR_ARITH_FIN_PLACE_RES_PRIME;
    PRIME_GE_2]);;

let TR_ARITH_FIN_PLACE_IS_NONTRIVIAL = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> ?x. x IN ring_carrier k /\ ~(x = ring_0 k) /\
                ~(tr_arith_fin_place_abv k P x = &1)`,
  ASM_SMT_TAC[RING_OF_NUM; TR_ARITH_RING_OF_NUM_NONZERO; PRIME_0;
    TR_ARITH_FIN_PLACE_RES_PRIME; TR_ARITH_FIN_PLACE_ABV_RES_PRIME_LT_ONE]);;

let TR_ARITH_ABV_LE_ONE_OF_IS_INTEGRAL = prove
 (`!(k:A ring) w x.
        nonarchimedean_absolute_value k w /\ x IN ring_carrier k /\
        integral_element (integer_ring,k) (ring_of_int k) x
        ==> w x <= &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `!y:A. y IN ring_carrier k ==> &0 <= w y` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_POS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `k:A ring`; `ring_of_int k:int->A`; `x:A`]
    INTEGRAL_ELEMENT_RELATION) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:num->int`
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ring_1 k:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL_RID; RING_MUL_RZERO; ABSOLUTE_VALUE_0];
    ALL_TAC] THEN
  ABBREV_TAC `S = ring_sum k {i | i < n}
                   (\i. ring_mul k (ring_of_int k (c i)) (ring_pow k (x:A) i))` THEN
  SUBGOAL_THEN `(w:A->real)(ring_pow k x n) = w S` MP_TAC THENL
   [ASM_SMT_TAC[RING_ADD_EQ_0; RING_POW; ABSOLUTE_VALUE_NEG; RING_SUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_POW] THEN
  ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check
     (fun th -> is_eq(concl th) && rand(concl th) = `S:A`)) THEN
    REWRITE_TAC[LT; EMPTY_GSPEC; RING_SUM_CLAUSES] THEN
    ASM_SMT_TAC[ring_pow; RING_ADD_RZERO; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->real) S <= w x pow (n - 1)` MP_TAC THENL
   [EXPAND_TAC "S" THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LE THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_OF_INT; RING_POW;
                 REAL_POW_LE] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_OF_INT; RING_POW; ABSOLUTE_VALUE_POW] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INT;
                 RING_OF_INT; REAL_POW_LE] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_POW_MONO_LT]);;

(* ------------------------------------------------------------------------- *)
(* Equivalence and uniqueness of finite places.                              *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_RPOW_1 = prove
 (`!x. x rpow &1 = x`,
  REWRITE_TAC[RPOW_POW; REAL_POW_1]);;

let TR_ARITH_RPOW_LT_1_EQ = prove
 (`!a s. &0 <= a /\ &0 < s ==> (a rpow s < &1 <=> a < &1)`,
  ASM_SMT_TAC[RPOW_ONE; RPOW_LT2]);;

let TR_ARITH_ZPOW_RPOW_EXISTS = prove
 (`!c d. &1 < c /\ &1 < d
         ==> ?s. &0 < s /\ !n. c zpow n = (d zpow n) rpow s`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `log c / log d` THEN
  ASM_SMT_TAC[REAL_LT_DIV; LOG_POS_LT; REAL_ZPOW_RPOW; rpow; REAL_DIV_RMUL; EXP_LOG]);;

let TR_ARITH_RING_OF_INTEGERS_ABV_LE_1 = prove
 (`!(k:A ring) w x.
        nonarchimedean_absolute_value k w /\
        x IN ring_carrier(ring_of_integers k)
        ==> w x <= &1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_ARITH_ABV_LE_ONE_OF_IS_INTEGRAL THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    UNDISCH_TAC `x IN ring_carrier(ring_of_integers(k:A ring))` THEN
    REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM]]);;

let TR_ARITH_FIN_PLACE_EQ_OF_EQUIV = prove
 (`!(k:A ring) P Q.
        number_field k /\ P IN tr_arith_fin_place k /\ Q IN tr_arith_fin_place k /\
        (?s. &0 < s /\
             !x. x IN ring_carrier k
                 ==> tr_arith_fin_place_abv k Q x =
                     tr_arith_fin_place_abv k P x rpow s)
        ==> P = Q`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `s:real`
    STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_DEDEKIND) THEN
  MP_TAC(ISPECL [`k:A ring`; `Q:A->bool`] TR_ARITH_FIN_PLACE_DEDEKIND) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`;
                 `Q:A->bool`; `P:A->bool`;
                 `tr_arith_fin_place_step k (Q:A->bool)`;
                 `tr_arith_fin_place_step k (P:A->bool) rpow s`]
    DEDEKIND_VALUATION_ABSOLUTE_VALUE_UNIQUE) THEN
  ASM_SMT_TAC[RING_OF_INTEGERS; TR_ARITH_FIN_PLACE_ONE_LT_STEP; RPOW_LT_1;
    TR_ARITH_FIN_PLACE_ABV_EQ_STEP; REAL_ZPOW_RPOW]);;

let TR_ARITH_FIN_PLACE_EXISTS_EQUIV = prove
 (`!(k:A ring) w.
        number_field k /\ nonarchimedean_absolute_value k w /\
        (?x. x IN ring_carrier k /\ ~(x = ring_0 k) /\ ~(w x = &1))
        ==> ?P s. P IN tr_arith_fin_place k /\ &0 < s /\
                  !x. x IN ring_carrier k
                      ==> w x = tr_arith_fin_place_abv k P x rpow s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`; `w:A->real`]
    DEDEKIND_NONARCHIMEDEAN_ABSOLUTE_VALUE) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; I_THM;
               TR_ARITH_RING_OF_INTEGERS_ABV_LE_1] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o EXISTENCE) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `(P:A->bool) IN tr_arith_fin_place k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[TR_ARITH_ZPOW_RPOW_EXISTS; TR_ARITH_FIN_PLACE_ONE_LT_STEP;
    TR_ARITH_FIN_PLACE_ABV_0; RPOW_ZERO; ABSOLUTE_VALUE_0; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE;
    TR_ARITH_FIN_PLACE_ABV_EQ_STEP]);;

let TR_ARITH_FIN_PLACE_ABV_EQ_OF_EQUIV = prove
 (`!(k:A ring) P w.
        number_field k /\ P IN tr_arith_fin_place k /\ absolute_value k w /\
        (?s. &0 < s /\
             !x. x IN ring_carrier k
                 ==> w x = tr_arith_fin_place_abv k P x rpow s) /\
        w (ring_of_num k (tr_arith_fin_place_res_prime k P)) =
        inv(&(tr_arith_fin_place_res_prime k P))
        ==> !x. x IN ring_carrier k ==> tr_arith_fin_place_abv k P x = w x`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) MP_TAC)))) THEN
  ASM_SIMP_TAC[RING_OF_NUM; TR_ARITH_FIN_PLACE_ABV_RES_PRIME] THEN
  ABBREV_TAC `b = inv(&(tr_arith_fin_place_res_prime k (P:A->bool)))` THEN
  SUBGOAL_THEN `&0 < b /\ b < &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV; REAL_INV_LT_1; TR_ARITH_FIN_PLACE_RES_PRIME; PRIME_GE_2];
    ALL_TAC] THEN
  DISCH_TAC THEN SUBGOAL_THEN `s = &1` SUBST_ALL_TAC THENL
   [MP_TAC(AP_TERM `log` (ASSUME `b rpow s = b`)) THEN
    ASM_SIMP_TAC[LOG_RPOW] THEN
    SUBGOAL_THEN `log b < &0` MP_TAC THENL
     [MP_TAC(SPECL [`b:real`; `&1`] LOG_MONO_LT_IMP) THEN
      ASM_REWRITE_TAC[LOG_1];
      CONV_TAC REAL_FIELD];
    ASM_SIMP_TAC[TR_ARITH_RPOW_1]]);;

(* ------------------------------------------------------------------------- *)
(* Restriction along field embeddings.                                       *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_HOM_NONZERO = prove
 (`!(k:A ring) (l:B ring) h x.
        field k /\ field l /\ ring_homomorphism(k,l) h /\
        x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> ~(h x = ring_0 l)`,
  ASM_SMT_TAC[FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; RING_1; RING_HOMOMORPHISM_1;
    FIELD_NONTRIVIAL; RING_HOMOMORPHISM_0; ring_monomorphism; RING_0]);;

let TR_ARITH_FIN_PLACE_STEP_COMAP = prove
 (`!(k:A ring) (l:B ring) h Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        Q IN tr_arith_fin_place l
        ==> tr_arith_fin_place_step l Q pow
            ramification_index (ring_of_integers k,ring_of_integers l) h Q =
            tr_arith_fin_place_step k (tr_arith_fin_place_comap k h Q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_COMAP_IN) THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_RES_PRIME_COMAP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `P = tr_arith_fin_place_comap k (h:A->B) Q` THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_RAMIFICATION_INDEX_TOWER_Q) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tr_arith_fin_place; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "P" THEN
    SIMP_TAC[tr_arith_fin_place_comap; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM tr_arith_fin_place_e] THEN
  ABBREV_TAC `r = ramification_index (ring_of_integers k,ring_of_integers l)
                    (h:A->B) Q` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `Q:B->bool`] TR_ARITH_FIN_PLACE_E_POS) THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_E_POS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(r = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_arith_fin_place_step; GSYM RPOW_POW; RPOW_RPOW; REAL_LT_IMP_LE;
    TR_ARITH_FIN_PLACE_RES_PRIME_POS] THEN
  AP_TERM_TAC THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  UNDISCH_TAC `~(r = 0)` THEN
  UNDISCH_TAC `0 < tr_arith_fin_place_e k (P:A->bool)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_LT] THEN
  CONV_TAC REAL_FIELD);;

let TR_ARITH_FIN_PLACE_ABV_COMAP = prove
 (`!(k:A ring) (l:B ring) h Q x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        Q IN tr_arith_fin_place l /\ x IN ring_carrier k
        ==> tr_arith_fin_place_abv k (tr_arith_fin_place_comap k h Q) x =
            tr_arith_fin_place_abv l Q (h x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_STEP_COMAP) THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_COMAP_IN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `x = ring_0(k:A ring)` THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV_0; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B) x = ring_0 l)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_HOM_NONZERO; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_ABV_EQ_STEP; RING_HOMOMORPHISM_IN_CARRIER] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_VALUATION_RAMIFICATION_INDEX) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[tr_arith_fin_place; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_arith_fin_place_comap; REAL_ZPOW_ZPOW; REAL_ZPOW_NUM]);;

let TR_ARITH_P_PLACE_EXISTS_ABV_EQ = prove
 (`!(k:A ring) p w.
        number_field k /\ prime p /\ nonarchimedean_absolute_value k w /\
        w (ring_of_num k p) = inv(&p)
        ==> ?P. P IN tr_arith_p_place k p /\
                !x. x IN ring_carrier k ==> tr_arith_fin_place_abv k P x = w x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_EXISTS_EQUIV) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM; REAL_INV_LT_1; PRIME_GE_2; TR_ARITH_RING_OF_NUM_NONZERO];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` (X_CHOOSE_THEN `s:real`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `P:A->bool` THEN ASM_SIMP_TAC[tr_arith_p_place; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV_EQ_OF_EQUIV; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE;
    REAL_INV_LT_1; PRIME_GE_2; TR_ARITH_FIN_PLACE_PRIME_MEM_IFF;
    TR_ARITH_FIN_PLACE_ABV_LT_ONE_IFF; RING_OF_NUM; RING_OF_INTEGERS;
    TR_ARITH_RPOW_LT_1_EQ]);;

let TR_ARITH_INFINITE_PLACE_OFF_CARRIER = prove
 (`!(k:A ring) w x.
        w IN infinite_places k /\ ~(x IN ring_carrier k)
        ==> w x = norm(ARB:complex)`,
  REWRITE_TAC[infinite_places; IN_IMAGE; complex_embeddings; IN_ELIM_THM;
              IN_EXTENSIONAL] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let TR_ARITH_INFINITE_PLACES_EQ = prove
 (`!(k:A ring) w1 w2.
        w1 IN infinite_places k /\ w2 IN infinite_places k /\
        (!x. x IN ring_carrier k ==> w1 x = w2 x)
        ==> w1 = w2`,
  ASM_SMT_TAC[FUN_EQ_THM; TR_ARITH_INFINITE_PLACE_OFF_CARRIER]);;

let TR_ARITH_RPOW_LE_1 = prove
 (`!a s. &0 <= a /\ a <= &1 /\ &0 < s ==> a rpow s <= &1`,
  ASM_SMT_TAC[RPOW_ONE; TR_ARITH_RPOW_LT_1_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Places: nontriviality, equivalence.                                       *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_PLACE_IS_NONTRIVIAL = prove
 (`!(k:A ring) v.
        number_field k /\ v IN tr_arith_place k
        ==> ?x. x IN ring_carrier k /\ ~(x = ring_0 k) /\
                ~(tr_arith_place_abv k v x = &1)`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_ARITH_FORALL_IN_PLACE; tr_arith_place_abv;
    TR_ARITH_FIN_PLACE_IS_NONTRIVIAL] THEN
  X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN EXISTS_TAC `ring_of_num k 2:A` THEN
  ASM_SMT_TAC[RING_OF_NUM; INFINITE_PLACES_RING_OF_NUM; TR_ARITH_RING_OF_NUM_NONZERO]);;

let TR_ARITH_PLACE_NOT_IS_EQUIV_FIN_INF = prove
 (`!(k:A ring) P w.
        number_field k /\ P IN tr_arith_fin_place k /\ w IN infinite_places k
        ==> ~(?s. &0 < s /\
                  !x. x IN ring_carrier k
                      ==> w x = tr_arith_fin_place_abv k P x rpow s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_num k 2:A`) THEN
  ASM_SMT_TAC[RING_OF_NUM; INFINITE_PLACES_RING_OF_NUM; TR_ARITH_RPOW_LE_1;
    TR_ARITH_FIN_PLACE_ABV_POS; TR_ARITH_FIN_PLACE_ABV_LE_ONE; RING_OF_INTEGERS]);;

let TR_ARITH_INFINITE_PLACES_EQUIV = prove
 (`!(k:A ring) w1 w2 s.
        number_field k /\ w1 IN infinite_places k /\ w2 IN infinite_places k /\
        &0 < s /\ (!x. x IN ring_carrier k ==> w2 x = w1 x rpow s)
        ==> w1 = w2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s = &1` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_num k 2:A`) THEN
    ASM_SIMP_TAC[RING_OF_NUM; INFINITE_PLACES_RING_OF_NUM] THEN
    DISCH_THEN(MP_TAC o AP_TERM `log`) THEN
    SIMP_TAC[LOG_RPOW; REAL_ARITH `&0 < &2`] THEN
    MP_TAC(SPEC `&2` LOG_POS_LT) THEN REWRITE_TAC[REAL_ARITH `&1 < &2`] THEN
    CONV_TAC REAL_FIELD;
    ASM_SMT_TAC[TR_ARITH_INFINITE_PLACES_EQ; TR_ARITH_RPOW_1]]);;

let TR_ARITH_PLACE_EQUIV_IMP_EQ = prove
 (`!k:A ring.
        number_field k
        ==> !v. v IN tr_arith_place k
                ==> !w. w IN tr_arith_place k
                        ==> (?s. &0 < s /\
                                 !x. x IN ring_carrier k
                                     ==> tr_arith_place_abv k w x =
                                         tr_arith_place_abv k v x rpow s)
                        ==> v = w`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[TR_ARITH_FORALL_IN_PLACE; tr_arith_place_abv;
              distinctness "sum"; injectivity "sum"] THEN
  CONJ_TAC THENL [X_GEN_TAC `a:A->real`; X_GEN_TAC `a:A->bool`] THEN
  DISCH_TAC THEN
  (CONJ_TAC THENL [X_GEN_TAC `b:A->real`; X_GEN_TAC `b:A->bool`]) THEN
  DISCH_TAC THEN DISCH_THEN(X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC) THENL
   [ASM_SMT_TAC[TR_ARITH_INFINITE_PLACES_EQUIV];
    MP_TAC(ISPECL [`k:A ring`; `b:A->bool`; `a:A->real`]
      TR_ARITH_PLACE_NOT_IS_EQUIV_FIN_INF) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `inv s:real` THEN
    ASM_SMT_TAC[REAL_LT_INV_EQ; RPOW_RPOW; INFINITE_PLACES_POS_LE; REAL_MUL_RINV;
      TR_ARITH_RPOW_1];
    ASM_SMT_TAC[TR_ARITH_PLACE_NOT_IS_EQUIV_FIN_INF];
    ASM_SMT_TAC[TR_ARITH_FIN_PLACE_EQ_OF_EQUIV]]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness: infinite places, supports, fibers of base and restriction.    *)
(* ------------------------------------------------------------------------- *)

let TR_ARITH_PLACE_FINITE_IS_INF = prove
 (`!k:A ring.
        number_field k
        ==> FINITE {v | v IN tr_arith_place k /\ tr_arith_place_is_inf v}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE INL (infinite_places k):((A->real)+(A->bool))->bool` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_INFINITE_PLACES; SUBSET; IN_ELIM_THM; IMP_CONJ;
    TR_ARITH_FORALL_IN_PLACE; tr_arith_place_is_inf; IN_IMAGE] THEN
  MESON_TAC[]);;

let TR_ARITH_PLACE_EVENTUALLY_IFF_FIN = prove
 (`!(k:A ring) (R:(A->real)+(A->bool)->bool).
        number_field k
        ==> (FINITE {v | v IN tr_arith_place k /\ ~R v} <=>
             FINITE {P | P IN tr_arith_fin_place k /\ ~R (INR P)})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{v | v IN tr_arith_place k /\ ~R v} =
    IMAGE INL {w | w IN infinite_places k /\ ~R(INL w)} UNION
    IMAGE INR {P | P IN tr_arith_fin_place (k:A ring) /\ ~R(INR P)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM; TR_ARITH_IN_PLACE] THEN
    MESON_TAC[];
    SIMP_TAC[FINITE_UNION; FINITE_IMAGE_INJ_EQ; injectivity "sum"] THEN
    ASM_SMT_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES]]);;

let TR_ARITH_FIN_PLACE_ABV_EQ_1_EQ = prove
 (`!(k:A ring) P x.
        number_field k /\ P IN tr_arith_fin_place k /\ x IN ring_carrier k
        ==> (tr_arith_fin_place_abv k P x = &1 <=> finite_place k P x = &1)`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV_POW_DEG; REAL_POW_EQ_1; TR_ARITH_FIN_PLACE_DEG_POS;
    TR_ARITH_FIN_PLACE_ABV_POS]);;

let TR_ARITH_FIN_PLACE_EVENTUALLY_ONE = prove
 (`!(k:A ring) x.
        number_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> FINITE {P | P IN tr_arith_fin_place k /\
                        ~(tr_arith_fin_place_abv k P x = &1)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_PRODUCT_FORMULA_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `{v | v IN finite_places k /\ ~((v:A->real) x = &1)}`]
    FINITE_FINITE_PLACE_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; tr_arith_fin_place] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[FINITE_PLACE_IN_FINITE_PLACES] THEN
  UNDISCH_TAC `~(tr_arith_fin_place_abv k P (x:A) = &1)` THEN
  ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_ABV_EQ_1_EQ; tr_arith_fin_place; IN_ELIM_THM]);;

let TR_ARITH_PLACE_EVENTUALLY_ONE = prove
 (`!(k:A ring) x.
        number_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> FINITE {v | v IN tr_arith_place k /\ ~(tr_arith_place_abv k v x = &1)}`,
  ASM_SIMP_TAC[TR_ARITH_PLACE_EVENTUALLY_IFF_FIN; tr_arith_place_abv;
    TR_ARITH_FIN_PLACE_EVENTUALLY_ONE]);;

let TR_ARITH_PLACE_EVENTUALLY_LE_ONE = prove
 (`!(k:A ring) x.
        number_field k /\ x IN ring_carrier k
        ==> FINITE {v | v IN tr_arith_place k /\ ~(tr_arith_place_abv k v x <= &1)}`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `x = ring_0(k:A ring)` THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[FINITE_EMPTY] `s = {} ==> FINITE(s:((A->real)+(A->bool))->bool)`) THEN
    ASM_SMT_TAC[TR_ARITH_PLACE_ABSOLUTE_VALUE;
      ABSOLUTE_VALUE_0];
    MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[TR_ARITH_PLACE_EVENTUALLY_ONE]]);;

let TR_ARITH_PLACE_HAS_FINITE_SUPPORT_LOG = prove
 (`!(k:A ring) x.
        number_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> FINITE {v | v IN tr_arith_place k /\
                        ~(log(tr_arith_place_abv k v x) = &0)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  ASM_SMT_TAC[TR_ARITH_PLACE_EVENTUALLY_ONE; LOG_1]);;

let TR_ARITH_FIN_PLACE_ABV_LT_STEP_IFF = prove
 (`!(k:A ring) P x.
        number_field k /\ P IN tr_arith_fin_place k /\ x IN ring_carrier k
        ==> (tr_arith_fin_place_abv k P x < tr_arith_fin_place_step k P <=>
             tr_arith_fin_place_abv k P x <= &1)`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV_0; TR_ARITH_FIN_PLACE_ABV_EQ_STEP;
    TR_ARITH_FIN_PLACE_ONE_LT_STEP; REAL_ZPOW_MONO_LT_EQ;
    REAL_ZPOW_0; REAL_ZPOW_NUM; REAL_POW_1]);;

let TR_ARITH_FIN_PLACE_FINITE_RES_PRIME = prove
 (`!(k:A ring) p. number_field k ==> FINITE(tr_arith_p_place k p)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `prime p` THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{P | prime_ideal (ring_of_integers k) P /\
                     ring_of_num k p IN (P:A->bool)}` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q; SUBSET; tr_arith_p_place; IN_ELIM_THM;
      TR_ARITH_FIN_PLACE_PRIME_MEM_IFF; tr_arith_fin_place];
    MATCH_MP_TAC(MESON[FINITE_EMPTY] `s = {} ==> FINITE(s:(A->bool)->bool)`) THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; tr_arith_p_place; IN_ELIM_THM] THEN
    ASM_MESON_TAC[TR_ARITH_FIN_PLACE_RES_PRIME]]);;

let TR_ARITH_PLACE_FINITE_BASE = prove
 (`!(k:A ring) b.
        number_field k
        ==> FINITE {v | v IN tr_arith_place k /\ tr_arith_place_base k v = b}`,
  REPEAT STRIP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `b:num option` (cases "option")) THEN
  MATCH_MP_TAC FINITE_SUBSET THENL
   [EXISTS_TAC `IMAGE INL (infinite_places k):((A->real)+(A->bool))->bool` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_INFINITE_PLACES];
    EXISTS_TAC `IMAGE INR (tr_arith_p_place k a):((A->real)+(A->bool))->bool` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; TR_ARITH_FIN_PLACE_FINITE_RES_PRIME]] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IMP_CONJ; TR_ARITH_FORALL_IN_PLACE;
              tr_arith_place_base; IN_IMAGE; distinctness "option";
              injectivity "option"; tr_arith_p_place] THEN
  MESON_TAC[]);;

let TR_ARITH_PLACE_FINITE_COMAP = prove
 (`!(k:A ring) (l:B ring) h v.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> FINITE {w | w IN tr_arith_place l /\ tr_arith_place_comap k h w = v}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{w | w IN tr_arith_place (l:B ring) /\
                   tr_arith_place_base l w = tr_arith_place_base (k:A ring) v}` THEN
  ASM_SMT_TAC[TR_ARITH_PLACE_FINITE_BASE; TR_ARITH_PLACE_BASE_COMAP]);;
