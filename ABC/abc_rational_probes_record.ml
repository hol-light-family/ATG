(* ========================================================================= *)
(* Encoding an abc triple: factor the three entries (bounded exponents),     *)
(* choose the digit counts (the code) from the logarithms of the factors     *)
(* at the step H / k per digit, and a point (base and digits) at which the   *)
(* digit form recovers the factors, hence the entries.                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Parameters, triples, codes, the axis, digit forms and factors as in     *)
(*   ABC/abc_rational_base.ml, ABC/abc_rational_probe.ml,                    *)
(*   ABC/abc_rational_probes_codes.ml, ABC/abc_rational_probes_grouping.ml.  *)
(* - The step is abc_rational_probes_step P t = H / k.                       *)
(* - A record of the triple t is the data c, z, factor with the predicate    *)
(*   abc_rational_probes_record P t c z factor: the code c                   *)
(*   (c IN abc_rational_param_code P), the point z:idx->int and              *)
(*   factor:num->num->num (factor l is the factor function of entry l,       *)
(*   with abc_rational_probes_factors E (abc_rational_triple_val t l)        *)
(*   (factor l) for l < 3); the quantifiers of the conditions range over     *)
(*   l < 3, x < E and the axis.                                              *)
(* - Hypotheses: abc_rational_param P and abc_rational_triple t where        *)
(*   needed. ABC_RATIONAL_PROBES_CHOOSE_COUNT (the choice of a digit         *)
(*   count) is a lemma for ABC_RATIONAL_PROBES_EXISTS_RECORD.                *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_rational_probes_codes.ml";;
needs "ABC/abc_rational_probes_grouping.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_RATIONAL_PROBES_E_POS = prove
 (`!P. abc_rational_param P ==> 0 < abc_rational_param_e P`,
  ASM_SMT_TAC[abc_rational_param; abc_rational_param_e; ABC_NAT_CEIL_POS;
    REAL_LT_DIV]);;

let ABC_RATIONAL_PROBES_ENTRY_POS = prove
 (`!t l. abc_rational_triple t /\ l < 3 ==> 0 < abc_rational_triple_val t l`,
  ASM_SMT_TAC[abc_rational_triple; abc_rational_triple_val]);;

let ABC_RATIONAL_PROBES_ENTRY_LE = prove
 (`!t l. abc_rational_triple t /\ l < 3
         ==> log(&(abc_rational_triple_val t l)) <= abc_rational_triple_h t`,
  ASM_SMT_TAC[abc_rational_triple_h; LOG_MONO_LE_IMP; abc_rational_triple;
    abc_rational_triple_val]);;

let abc_rational_probes_step = new_definition
 `abc_rational_probes_step (P:real#num#num) (t:num#num#num) =
    abc_rational_triple_h t / &(abc_rational_param_k P)`;;

let ABC_RATIONAL_PROBES_STEP_POS = prove
 (`!P t. abc_rational_param P /\ abc_rational_triple t
         ==> &0 < abc_rational_probes_step P t`,
  ASM_SMT_TAC[abc_rational_probes_step; REAL_LT_DIV; ABC_RATIONAL_TRIPLE_H_POS;
    ABC_RATIONAL_PROBES_K_POS]);;

let ABC_RATIONAL_PROBES_K_STEP = prove
 (`!P t. abc_rational_param P
         ==> &(abc_rational_param_k P) * abc_rational_probes_step P t =
             abc_rational_triple_h t`,
  ASM_SMT_TAC[abc_rational_probes_step; REAL_DIV_LMUL; ABC_RATIONAL_PROBES_K_POS]);;

let abc_rational_probes_record = new_definition
 `abc_rational_probes_record (P:real#num#num) (t:num#num#num)
                             (c:num->num->num) (z:idx->int)
                             (factor:num->num->num) <=>
    c IN abc_rational_param_code P /\
    (!l. l < 3
         ==> abc_rational_probes_factors (abc_rational_param_e P)
               (abc_rational_triple_val t l) (factor l)) /\
    (!l x. l < 3 /\ x < abc_rational_param_e P
           ==> poly_evaluate integer_ring
                 (abc_rational_form_g (abc_rational_probes_digit_form P c) l x)
                 z = &(factor l x)) /\
    (!i. i IN abc_rational_param_axis P
         ==> abs(real_of_int(z i)) <= exp(abc_rational_probes_step P t) + &1) /\
    (!l x. l < 3 /\ x < abc_rational_param_e P
           ==> &(abc_rational_form_n (abc_rational_probes_digit_form P c) l x) *
               abc_rational_probes_step P t <=
               log(&(factor l x)) + abc_rational_probes_step P t)`;;

let ABC_RATIONAL_PROBES_CHOOSE_COUNT = prove
 (`!P t g. abc_rational_param P /\ abc_rational_triple t /\ 0 < g /\
           log(&g) <= abc_rational_triple_h t
           ==> ?i. i < abc_rational_param_k P + 1 /\
                   &(i + 1) * abc_rational_probes_step P t <=
                   log(&g) + abc_rational_probes_step P t /\
                   &g < exp(&(i + 1) * abc_rational_probes_step P t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_STEP_POS) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_K_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `st = abc_rational_probes_step P t` THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `abc_nat_floor(log(&g) / st)` THEN
  ASM_SMT_TAC[ABC_NAT_FLOOR_LT; ABC_NAT_FLOOR_LE; REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ;
    REAL_LT_LDIV_EQ; EXP_LOG;
    REAL_EXP_MONO_LT; LOG_POS]);;

let ABC_RATIONAL_PROBES_COORD_INJ = prove
 (`!l x j l' x' j'.
        abc_rational_probes_coord l x j = abc_rational_probes_coord l' x' j' <=>
        l = l' /\ x = x' /\ j = j'`,
  REWRITE_TAC[abc_rational_probes_coord; TR_BASIC_IXOPTION_INJ; TR_BASIC_IXPAIR;
              TR_BASIC_IDX_INJ]);;

let ABC_RATIONAL_PROBES_COORD_NONE = prove
 (`!l x j. ~(abc_rational_probes_coord l x j = ixnone)`,
  REWRITE_TAC[abc_rational_probes_coord; TR_BASIC_IXOPTION_INJ]);;

let ABC_RATIONAL_PROBES_COORD_DECODE = prove
 (`!l x j.
        (@l'. ?x' j'. abc_rational_probes_coord l x j =
                      abc_rational_probes_coord l' x' j') = l /\
        (@x'. ?l' j'. abc_rational_probes_coord l x j =
                      abc_rational_probes_coord l' x' j') = x /\
        (@j'. ?l' x'. abc_rational_probes_coord l x j =
                      abc_rational_probes_coord l' x' j') = j`,
  REWRITE_TAC[ABC_RATIONAL_PROBES_COORD_INJ] THEN ASM_SMT_TAC[]);;

let ABC_RATIONAL_PROBES_IN_AXIS = prove
 (`!P i. i IN abc_rational_param_axis P <=>
         i = ixnone \/
         ?l x j. l < 3 /\ x < abc_rational_param_e P /\
                 j < abc_rational_param_k P + 1 /\
                 i = abc_rational_probes_coord l x j`,
  REWRITE_TAC[abc_rational_param_axis; ixoption; IN_INSERT; IN_IMAGE;
              TR_BASIC_IN_IXPROD; TR_BASIC_IN_IXNUMS;
              abc_rational_probes_coord] THEN
  MESON_TAC[]);;

let ABC_RATIONAL_PROBES_EXISTS_RECORD = prove
 (`!P t. abc_rational_param P /\ abc_rational_triple t
         ==> ?c z factor. abc_rational_probes_record P t c z factor`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_E_POS) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `E = abc_rational_param_e P` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!l. ?g. l < 3
            ==> abc_rational_probes_factors E (abc_rational_triple_val t l) g`
  MP_TAC THENL
   [ASM_SMT_TAC[ABC_RATIONAL_PROBES_EXISTS_FACTORS; ABC_RATIONAL_PROBES_ENTRY_POS];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `G:num->num->num`)] THEN
  SUBGOAL_THEN
   `!l x. ?i. l < 3 /\ x < E
              ==> i < abc_rational_param_k P + 1 /\
                  &(i + 1) * abc_rational_probes_step P t <=
                  log(&((G:num->num->num) l x)) + abc_rational_probes_step P t /\
                  &(G l x) < exp(&(i + 1) * abc_rational_probes_step P t)`
  MP_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC ABC_RATIONAL_PROBES_CHOOSE_COUNT THEN
    ASM_SMT_TAC[abc_rational_probes_factors; ABC_RATIONAL_PROBES_ENTRY_LE;
      ABC_RATIONAL_PROBES_FACTORS_LOG_LE];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `c0:num->num->num`)] THEN
  ABBREV_TAC `c = \l x. if l < 3 /\ x < E then (c0:num->num->num) l x else 0` THEN
  SUBGOAL_THEN `!l x. l < 3 /\ x < E ==> (c:num->num->num) l x = c0 l x`
  ASSUME_TAC THENL [EXPAND_TAC "c" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:num->num->num) IN abc_rational_param_code P` ASSUME_TAC THENL
   [REWRITE_TAC[abc_rational_param_code; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l x. ?d. l < 3 /\ x < E
              ==> (!j. j < abc_rational_probes_len c l x
                       ==> d j < abc_rational_probes_digits_base
                                   (abc_rational_probes_step P t)) /\
                  (!z:idx->int.
                     z ixnone = &(abc_rational_probes_digits_base
                                    (abc_rational_probes_step P t)) /\
                     (!j. j < abc_rational_probes_len c l x
                          ==> z (abc_rational_probes_coord l x j) = &(d j))
                     ==> poly_evaluate integer_ring
                           (abc_rational_probes_digits_poly
                              (abc_rational_probes_len c l x) ixnone
                              (abc_rational_probes_coord l x)) z =
                         &((G:num->num->num) l x))`
  MP_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
   ASM_SMT_TAC[ABC_RATIONAL_PROBES_DIGITS_WRITE; abc_rational_probes_len];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `cd:num->num->num->num`)] THEN
  ABBREV_TAC `b = abc_rational_probes_digits_base (abc_rational_probes_step P t)` THEN
  ABBREV_TAC
   `F0 = \l x j. if l < 3 /\ x < E /\ j < abc_rational_probes_len c l x
                 then &((cd:num->num->num->num) l x j):int else &0` THEN
  ABBREV_TAC
   `z = \i. if i = ixnone then &b:int
            else (F0:num->num->num->int)
                   (@l. ?x j. i = abc_rational_probes_coord l x j)
                   (@x. ?l j. i = abc_rational_probes_coord l x j)
                   (@j. ?l x. i = abc_rational_probes_coord l x j)` THEN
  SUBGOAL_THEN `(z:idx->int) ixnone = &b` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!l x j. (z:idx->int) (abc_rational_probes_coord l x j) = F0 l x j`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    REWRITE_TAC[ABC_RATIONAL_PROBES_COORD_NONE; ABC_RATIONAL_PROBES_COORD_DECODE];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`c:num->num->num`; `z:idx->int`; `G:num->num->num`] THEN
  ASM_REWRITE_TAC[abc_rational_probes_record; abc_rational_probes_digit_form;
    abc_rational_form_g; abc_rational_form_n] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`l:num`; `x:num`] o
      check (can (find_term ((=) `cd:num->num->num->num`)) o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN EXPAND_TAC "F0" THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[ABC_RATIONAL_PROBES_IN_AXIS] THEN
    X_GEN_TAC `i:idx` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [EXPAND_TAC "b" THEN
      REWRITE_TAC[int_of_num_th; REAL_ABS_NUM; ABC_RATIONAL_PROBES_DIGITS_BASE_LE];
      EXPAND_TAC "F0" THEN COND_CASES_TAC THENL
       [REWRITE_TAC[int_of_num_th; REAL_ABS_NUM] THEN
        TRANS_TAC REAL_LE_TRANS `&b` THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[REAL_OF_NUM_LE; LT_IMP_LE];
          EXPAND_TAC "b" THEN REWRITE_TAC[ABC_RATIONAL_PROBES_DIGITS_BASE_LE]];
        REWRITE_TAC[int_of_num_th; REAL_ABS_NUM] THEN
        MP_TAC(SPEC `abc_rational_probes_step P t` REAL_EXP_POS_LE) THEN
        REAL_ARITH_TAC]];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[abc_rational_probes_len]]);;

let ABC_RATIONAL_PROBES_STEP_BIG = prove
 (`!P t. abc_rational_param P /\ abc_rational_triple t /\
         abc_rational_param_bad P t
         ==> &(abc_rational_param_k P) <= abc_rational_probes_step P t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_rational_probes_step] THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_K_POS) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PARAM_ONE_LE_K) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[abc_rational_param_bad] o
    check ((=) `abc_rational_param_bad P` o rator o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`&(abc_rational_param_k P):real`,`k:real`) THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  TRANS_TAC REAL_LE_TRANS `k pow 3` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(k * k) * &1 <= (k * k) * k` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL];
    REAL_ARITH_TAC]);;

let ABC_RATIONAL_PROBES_EPS_STEP = prove
 (`!P t. abc_rational_param P /\ abc_rational_triple t /\
         abc_rational_param_bad P t
         ==> &100 <= abc_rational_param_eps P * abc_rational_probes_step P t`,
  ASM_SMT_TAC[REAL_LE_TRANS; ABC_RATIONAL_PROBES_HUNDRED_LE_EPS_MUL_K; REAL_LE_LMUL;
    ABC_RATIONAL_PROBES_STEP_BIG; abc_rational_param]);;

let ABC_RATIONAL_PROBES_STEP_LE = prove
 (`!P t. abc_rational_param P /\ abc_rational_triple t
         ==> abc_rational_probes_step P t <= abc_rational_triple_h t`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[ABC_RATIONAL_PROBES_K_STEP; ABC_RATIONAL_PROBES_STEP_POS;
    ABC_RATIONAL_PARAM_ONE_LE_K; REAL_MUL_LID; REAL_LE_RMUL]);;

let ABC_RATIONAL_PROBES_RECORD_SMALL = prove
 (`!P t c z factor i.
        abc_rational_param P /\ abc_rational_triple t /\
        abc_rational_param_bad P t /\
        abc_rational_probes_record P t c z factor /\
        i IN abc_rational_param_axis P
        ==> abs(real_of_int(z i)) <=
            exp(&2 * abc_rational_triple_h t / &(abc_rational_param_k P))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&2 * abc_rational_triple_h t / &(abc_rational_param_k P) =
    abc_rational_probes_step P t + abc_rational_probes_step P t`
  SUBST1_TAC THENL
   [REWRITE_TAC[abc_rational_probes_step] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_STEP_BIG) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PARAM_ONE_LE_K) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `abc_rational_probes_record P t c z factor` THEN
  REWRITE_TAC[abc_rational_probes_record] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:idx`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `st = abc_rational_probes_step P t` THEN
  REWRITE_TAC[REAL_EXP_ADD] THEN
  MP_TAC(SPEC `st:real` REAL_EXP_LE_X) THEN
  MP_TAC(SPEC `st:real` REAL_EXP_POS_LE) THEN
  SPEC_TAC(`exp st`,`e:real`) THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 * e <= e * e` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let ABC_RATIONAL_PROBES_RECORD_EVAL_ENTRY = prove
 (`!P t c z factor l.
        abc_rational_param P /\ abc_rational_triple t /\
        abc_rational_probes_record P t c z factor /\ l < 3
        ==> poly_evaluate integer_ring
              (abc_rational_form_a (abc_rational_param_e P)
                 (abc_rational_probes_digit_form P c) l) z =
            &(abc_rational_triple_val t l)`,
  REWRITE_TAC[abc_rational_probes_record] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num` o
    check (can (find_term ((=) `abc_rational_probes_factors`))
                         o concl)) THEN
  ASM_REWRITE_TAC[abc_rational_probes_factors] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[abc_rational_form_a] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVALUATE_RING_PRODUCT o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGER_RING; IN_UNIV; FINITE_NUMSEG_LT; RING_POW;
      abc_rational_probes_digit_form; abc_rational_form_g;
      ABC_RATIONAL_PROBES_DIGITS_POLY_IN_POLY_RING];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INTEGER_RING_PRODUCT] THEN
  TRANS_TAC EQ_TRANS
   `iproduct {x | x < abc_rational_param_e P}
      (\x. &((factor:num->num->num) l x EXP abc_rational_pow_idx x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `y:num` THEN DISCH_TAC THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVALUATE_POW o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
      MP_TAC(ISPECL [`abc_rational_probes_len c l y`; `ixnone`;
                     `abc_rational_probes_coord l y`]
        ABC_RATIONAL_PROBES_DIGITS_POLY_IN_POLY_RING) THEN
      ASM_SIMP_TAC[abc_rational_probes_digit_form; abc_rational_form_g;
        POLY_RING_CLAUSES; IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[INTEGER_RING_POW; INT_OF_NUM_POW];
    SIMP_TAC[GSYM INT_OF_NUM_NPRODUCT; FINITE_NUMSEG_LT]]);;
