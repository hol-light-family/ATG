(* ========================================================================= *)
(* Archimedean estimate for the integral probes of an encoded bad triple:    *)
(* every entry of every block is at most exp(3 T H)                          *)
(* (ABC_RATIONAL_PROBES_RECORD_ARCH_ALL), and the entries of the first       *)
(* block are at most exp(T ((H + log a) / 2 + 5 eps H))                      *)
(* (ABC_RATIONAL_PROBES_RECORD_ARCH_FIRST).                                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Records as in ABC/abc_rational_probes_record.ml (a record is the data   *)
(*   c z factor with abc_rational_probes_record P t c z factor); the probes  *)
(*   abc_rational_form_s of the digit form as in ABC/abc_rational_form.ml,   *)
(*   with the rows i in abc_rational_form_row and the columns j in           *)
(*   tr_poly_action_mon.                                                     *)
(* - The lemmas ABC_RATIONAL_PROBES_ARCH_COST_ENTRY, _COST_GLOBAL,           *)
(*   _COST_ALL, _COST_FIRST and _PAY_ERRORS are internal.                    *)
(* - Variables: the degree is Td (T is a HOL constant).                      *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_rational_probes_record.ml";;
needs "ABC/abc_rational_probes_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_RATIONAL_PROBES_ARCH_COST_ENTRY = prove
 (`!P t c z factor l.
        abc_rational_param P /\ abc_rational_triple t /\
        abc_rational_probes_record P t c z factor /\ l < 3
        ==> &(abc_rational_form_k (abc_rational_param_e P)
                (abc_rational_probes_digit_form P c) l) *
            abc_rational_probes_step P t <=
            log(&(abc_rational_triple_val t l)) +
            abc_rational_param_eps P * abc_rational_triple_h t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_STEP_POS) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_K_STEP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  UNDISCH_TAC `abc_rational_probes_record P t c z factor` THEN
  REWRITE_TAC[abc_rational_probes_record] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num` o
    check (can (find_term ((=) `abc_rational_probes_factors`))
                         o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SIMP_TAC[abc_rational_form_k; REAL_OF_NUM_SUM; FINITE_NUMSEG_LT; GSYM SUM_RMUL] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {x | x < abc_rational_param_e P}
      (\x. &(abc_rational_pow_idx x) *
           (log(&((factor:num->num->num) l x)) + abc_rational_probes_step P t))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[REAL_OF_NUM_MUL; REAL_MUL_ASSOC; REAL_LE_LMUL];
    ALL_TAC] THEN
  SIMP_TAC[REAL_ADD_LDISTRIB; SUM_ADD; FINITE_NUMSEG_LT; SUM_RMUL] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP ABC_RATIONAL_PROBES_FACTORS_SUM_LOG th]) THEN
  SIMP_TAC[REAL_LE_LADD; GSYM REAL_OF_NUM_SUM; FINITE_NUMSEG_LT] THEN
  ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL; ABC_RATIONAL_PROBES_HEADROOM;
    REAL_OF_NUM_POW; ABC_RATIONAL_PROBES_SUM_POW_IDX]);;

let ABC_RATIONAL_PROBES_RECORD_CODE = prove
 (`!P t c z factor.
        abc_rational_probes_record P t c z factor
        ==> c IN abc_rational_param_code P`,
  SIMP_TAC[abc_rational_probes_record]);;

let ABC_RATIONAL_PROBES_ARCH_COST_GLOBAL = prove
 (`!P t c z factor.
        abc_rational_param P /\ abc_rational_triple t /\
        abc_rational_probes_record P t c z factor
        ==> &(abc_rational_form_big_k (abc_rational_probes_digit_form P c)) *
            abc_rational_probes_step P t <=
            abc_rational_triple_h t +
            abc_rational_param_eps P * abc_rational_triple_h t`,
  ASM_SMT_TAC[ABC_RATIONAL_PROBES_K_EQ; ABC_RATIONAL_PROBES_ARCH_COST_ENTRY;
    ABC_RATIONAL_PROBES_ENTRY_LE]);;

let ABC_RATIONAL_PROBES_ARCH_COST_ALL = prove
 (`!P t c z factor l.
        abc_rational_param P /\ abc_rational_triple t /\
        abc_rational_probes_record P t c z factor /\ l < 3
        ==> abc_rational_form_mu (abc_rational_param_e P)
              (abc_rational_probes_digit_form P c) (abc_rational_param_eps P) l *
            abc_rational_probes_step P t <=
            abc_rational_triple_h t +
            abc_rational_param_eps P * abc_rational_triple_h t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_RATIONAL_PROBES_RECORD_CODE) THEN
  TRANS_TAC REAL_LE_TRANS
   `&(abc_rational_form_big_k (abc_rational_probes_digit_form P c)) *
    abc_rational_probes_step P t` THEN
  ASM_SMT_TAC[REAL_LE_RMUL; ABC_RATIONAL_PROBES_STEP_POS;
    ABC_RATIONAL_PROBES_MU_LE; ABC_RATIONAL_PROBES_EPS_LE_HALF;
    ABC_RATIONAL_PROBES_DIGIT_FORM; ABC_RATIONAL_PROBES_ARCH_COST_GLOBAL]);;

let ABC_RATIONAL_PROBES_ARCH_COST_FIRST = prove
 (`!P t c z factor.
        abc_rational_param P /\ abc_rational_triple t /\
        abc_rational_probes_record P t c z factor
        ==> abc_rational_form_mu (abc_rational_param_e P)
              (abc_rational_probes_digit_form P c) (abc_rational_param_eps P) 0 *
            abc_rational_probes_step P t <=
            (abc_rational_triple_h t + log(&(abc_rational_triple_a t))) / &2 +
            &2 * abc_rational_param_eps P * abc_rational_triple_h t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`P:real#num#num`; `t:num#num#num`; `c:num->num->num`;
                `z:idx->int`; `factor:num->num->num`; `0`]
    ABC_RATIONAL_PROBES_ARCH_COST_ENTRY) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_ARCH_COST_GLOBAL) THEN
  ASM_REWRITE_TAC[ARITH; abc_rational_triple_val; abc_rational_form_mu] THEN
  SUBGOAL_THEN `&0 <= log(&(abc_rational_triple_a t))` MP_TAC THENL
   [ASM_SMT_TAC[LOG_POS; abc_rational_triple];
    ALL_TAC] THEN
  MP_TAC(ASSUME `abc_rational_param P`) THEN REWRITE_TAC[abc_rational_param] THEN
  SPEC_TAC(`log(&(abc_rational_triple_a t))`,`la:real`) THEN
  SPEC_TAC(`abc_rational_param_eps P`,`e:real`) THEN
  SPEC_TAC(`abc_rational_probes_step P t`,`st:real`) THEN
  SPEC_TAC(`abc_rational_triple_h t`,`H:real`) THEN
  SPEC_TAC(`&(abc_rational_form_big_k (abc_rational_probes_digit_form P c)):real`,
           `K:real`) THEN
  SPEC_TAC(`&(abc_rational_form_k (abc_rational_param_e P)
               (abc_rational_probes_digit_form P c) 0):real`,`k0:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&1 / &2 + e) * (K * st) <= (&1 / &2 + e) * (H + e * H)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&1 / &2 - e) * (k0 * st) <= (&1 / &2 - e) * (la + e * H)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= e * la` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let ABC_RATIONAL_PROBES_ARCH_PAY_ERRORS = prove
 (`!P t c z factor l.
        abc_rational_param P /\ abc_rational_triple t /\
        abc_rational_param_bad P t /\
        abc_rational_probes_record P t c z factor /\ l < 3
        ==> (abc_rational_probes_step P t + &3) *
            (abc_rational_form_mu (abc_rational_param_e P)
               (abc_rational_probes_digit_form P c) (abc_rational_param_eps P) l +
             &2) <=
            abc_rational_form_mu (abc_rational_param_e P)
              (abc_rational_probes_digit_form P c) (abc_rational_param_eps P) l *
            abc_rational_probes_step P t +
            &3 * abc_rational_param_eps P * abc_rational_triple_h t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_RATIONAL_PROBES_RECORD_CODE) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_ARCH_COST_ALL) THEN
  MP_TAC(ISPECL [`abc_rational_param_axis P`; `abc_rational_param_e P`;
                 `abc_rational_probes_digit_form P c`; `abc_rational_param_eps P`;
                 `l:num`] ABC_RATIONAL_PROBES_K_LE_MU) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_K_STEP) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_HUNDRED_LE_EPS_MUL_K) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_EPS_STEP) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_STEP_LE) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_STEP_POS) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_TRIPLE_H_POS) THEN
  MP_TAC(ASSUME `abc_rational_param P`) THEN REWRITE_TAC[abc_rational_param] THEN
  ASM_SIMP_TAC[ABC_RATIONAL_PROBES_DIGIT_FORM; REAL_LT_IMP_LE] THEN
  MP_TAC(SPEC `abc_rational_form_k (abc_rational_param_e P)
                 (abc_rational_probes_digit_form P c) l` REAL_POS) THEN
  SPEC_TAC(`&(abc_rational_form_k (abc_rational_param_e P)
               (abc_rational_probes_digit_form P c) l):real`,`kl:real`) THEN
  SPEC_TAC(`abc_rational_form_mu (abc_rational_param_e P)
              (abc_rational_probes_digit_form P c) (abc_rational_param_eps P) l`,
           `mu:real`) THEN
  SPEC_TAC(`&(abc_rational_param_k P):real`,`k:real`) THEN
  SPEC_TAC(`abc_rational_param_eps P`,`e:real`) THEN
  SPEC_TAC(`abc_rational_probes_step P t`,`st:real`) THEN
  SPEC_TAC(`abc_rational_triple_h t`,`H:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&100 * st <= (e * k) * st` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `e * st <= e * H` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(e / &2) * (mu * st) <= (e / &2) * (H + e * H)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(mu / &2) * &6 <= (mu / &2) * (e * st)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(e * H / &2) * e <= (e * H / &2) * &1` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let ABC_RATIONAL_PROBES_ARCH_ABS_S = prove
 (`!P t c z factor Td J l i j.
        abc_rational_param P /\ abc_rational_triple t /\
        abc_rational_probes_record P t c z factor /\ 0 < Td /\ l < 3 /\
        i IN abc_rational_form_row (abc_rational_param_axis P)
               (abc_rational_param_e P) (abc_rational_probes_digit_form P c)
               (abc_rational_param_eps P) Td J /\
        j IN tr_poly_action_mon (abc_rational_param_axis P) J
        ==> abs(real_of_int(abc_rational_form_s (abc_rational_param_e P)
                              (abc_rational_probes_digit_form P c)
                              (abc_rational_param_eps P) Td J z l i j)) <=
            exp(((abc_rational_probes_step P t + &3) *
                 (abc_rational_form_mu (abc_rational_param_e P)
                    (abc_rational_probes_digit_form P c)
                    (abc_rational_param_eps P) l + &2)) * &Td)`,
  ASM_SMT_TAC[ABC_RATIONAL_PROBES_ABS_S_LE;
    ABC_RATIONAL_PROBES_DIGIT_FORM; ABC_RATIONAL_PROBES_NORM_G;
    ABC_RATIONAL_PROBES_STEP_POS; abc_rational_param; abc_rational_probes_record]);;

let ABC_RATIONAL_PROBES_RECORD_ARCH_ALL = prove
 (`!P t c z factor Td J l i j.
        abc_rational_param P /\ abc_rational_triple t /\
        abc_rational_param_bad P t /\
        abc_rational_probes_record P t c z factor /\ 0 < Td /\ l < 3 /\
        i IN abc_rational_form_row (abc_rational_param_axis P)
               (abc_rational_param_e P) (abc_rational_probes_digit_form P c)
               (abc_rational_param_eps P) Td J /\
        j IN tr_poly_action_mon (abc_rational_param_axis P) J
        ==> abs(real_of_int(abc_rational_form_s (abc_rational_param_e P)
                              (abc_rational_probes_digit_form P c)
                              (abc_rational_param_eps P) Td J z l i j)) <=
            exp(&3 * (&Td * abc_rational_triple_h t))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_RATIONAL_PROBES_ARCH_ABS_S o
    lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `(b:real) <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `&3 * (x * y) = (&3 * y) * x`] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_POS] THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_ARCH_PAY_ERRORS) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_ARCH_COST_ALL) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_TRIPLE_H_POS) THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_PROBES_EPS_LE_HALF) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`abc_rational_param_eps P`,`e:real`) THEN
  SPEC_TAC(`abc_rational_triple_h t`,`H:real`) THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `H * e <= H * (&1 / &2)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let ABC_RATIONAL_PROBES_RECORD_ARCH_FIRST = prove
 (`!P t c z factor Td J i j.
        abc_rational_param P /\ abc_rational_triple t /\
        abc_rational_param_bad P t /\
        abc_rational_probes_record P t c z factor /\ 0 < Td /\
        i IN abc_rational_form_row (abc_rational_param_axis P)
               (abc_rational_param_e P) (abc_rational_probes_digit_form P c)
               (abc_rational_param_eps P) Td J /\
        j IN tr_poly_action_mon (abc_rational_param_axis P) J
        ==> abs(real_of_int(abc_rational_form_s (abc_rational_param_e P)
                              (abc_rational_probes_digit_form P c)
                              (abc_rational_param_eps P) Td J z 0 i j)) <=
            exp(&Td * ((abc_rational_triple_h t +
                        log(&(abc_rational_triple_a t))) / &2 +
                       &5 * abc_rational_param_eps P * abc_rational_triple_h t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`P:real#num#num`; `t:num#num#num`; `c:num->num->num`;
                `z:idx->int`; `factor:num->num->num`; `Td:num`; `J:num`;
                `0`; `i:num#(idx->num)`; `j:idx->num`]
    ABC_RATIONAL_PROBES_ARCH_ABS_S) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  MATCH_MP_TAC(REAL_ARITH `(b:real) <= c ==> a <= b ==> a <= c`) THEN
  ASM_SMT_TAC[REAL_EXP_MONO_LE; REAL_LE_RMUL; ABC_RATIONAL_PROBES_ARCH_PAY_ERRORS;
    ABC_RATIONAL_PROBES_ARCH_COST_FIRST]);;
