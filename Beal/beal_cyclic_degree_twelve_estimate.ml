(* ========================================================================= *)
(* Beal's conjecture, the bridge: the degree-twelve bounds in bits.          *)
(*                                                                           *)
(* Main result: BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL, the conjunction of the  *)
(* degree-twelve bound and of the bound by 2^191 when 256 n <= q:            *)
(*   |- (!t n q. beal_primitive_sum t n q /\                                 *)
(*               beal_full 3 t /\ beal_full 4 n /\ beal_full 4 q /\          *)
(*               &60 <= beal_log_ht t n q                                    *)
(*               ==> &2001 / &10000 * log(&t) <=                             *)
(*                   &439 / &100 + log(sqrt(&n) + sqrt(&q)) / &3) /\         *)
(*      (!t n q. beal_primitive_sum t n q /\                                 *)
(*               beal_full 3 t /\ beal_full 4 n /\ beal_full 4 q /\          *)
(*               256 * n <= q                                                *)
(*               ==> MAX t (MAX n q) < 2 EXP 191)                            *)
(* (no constant names the statement). It is proved here from                 *)
(* BEAL_CYCLIC_DEGREE_TWELVE_VIA_GLOBAL, BEAL_CYCLIC_DEGREE_TWELVE_BITS and  *)
(* the two numerical statements below.                                       *)
(*                                                                           *)
(* - BEAL_CYCLIC_DEGREE_TWELVE_BITS is proved by contradiction from          *)
(*   BEAL_CYCLIC_DEGREE_TWELVE_VIA_GLOBAL, with                              *)
(*   sqrt N + sqrt Q <= (s + 1) sqrt M and M <= r T for M the maximum.       *)
(* - Its two side conditions for the second conjunct are the NUMERICAL       *)
(*   statements BEAL_CYCLIC_DEGREE_TWELVE_SHARP_HK (60 <= 191 log 2, that is *)
(*   60 <= 132.39...) and _SHARP_HC (4.41099... < 4.42627..., margin         *)
(*   1.5e-2; logarithms of 2, of 256/255 and of 17/16), proved by            *)
(*   BEAL_NUM_TAC of Beal/beal_numerics.ml.                                  *)
(*                                                                           *)
(* Inputs: BEAL_CYCLIC_DEGREE_TWELVE_VIA_GLOBAL                              *)
(* (Beal/beal_cyclic_degree_twelve_bound.ml).                                *)
(* Priority: num (real quantities are annotated).                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_primitive_sum.ml";;
needs "Beal/beal_cyclic_bounds.ml";;
needs "Beal/beal_cyclic_cover.ml";;
needs "Beal/beal_cyclic_jets.ml";;
needs "Beal/beal_cyclic_local.ml";;
needs "Beal/beal_cyclic_global.ml";;
needs "Beal/beal_cyclic_degree_twelve_bound.ml";;
needs "Beal/beal_numerics.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_CYCLIC_DEGREE_TWELVE_BITS = prove
 (`!t n q k (r:real) (s:real).
          beal_primitive_sum t n q /\
          beal_full 3 t /\ beal_full 4 n /\ beal_full 4 q /\
          &0 < r /\ &0 <= s /\
          &(MAX t (MAX n q)) <= r * &t /\
          &n <= s pow 2 * &(MAX t (MAX n q)) /\
          &60 <= &k * log(&2) /\
          &439 / &100 + &2001 / &10000 * log r + log(s + &1) / &3 <
          (&2001 / &10000 - &1 / &6) * (&k * log(&2))
          ==> MAX t (MAX n q) < 2 EXP k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PRIMITIVE_SUM_POS_COPRIME) THEN
  SUBGOAL_THEN `0 < MAX t (MAX n q) /\ q <= MAX t (MAX n q)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `0 < t` THEN REWRITE_TAC[MAX] THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `mm = MAX t (MAX n q)` THEN
  SUBGOAL_THEN `&k * log(&2) <= log(&mm)` ASSUME_TAC THENL
   [SIMP_TAC[GSYM LOG_POW; REAL_ARITH `&0 < &2`] THEN
    ASM_SMT_TAC[LOG_MONO_LE_IMP; REAL_POW_LT; REAL_OF_NUM_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2001 / &10000 * log(&t) <=
    &439 / &100 + log(sqrt(&n) + sqrt(&q)) / &3`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_DEGREE_TWELVE_VIA_GLOBAL; beal_log_ht];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&n) + sqrt(&q) <= (s + &1) * sqrt(&mm)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SQRT_MUL; POW_2_SQRT; SQRT_MONO_LE];
      MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < sqrt(&n) + sqrt(&q) /\ &0 < sqrt(&mm) /\ &0 < s + &1 /\
    &0 < &mm /\ &0 < &t`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; REAL_OF_NUM_LT] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LTE_ADD THEN
    ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POS_LE; REAL_OF_NUM_LT; REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `log(sqrt(&n) + sqrt(&q)) <= log(s + &1) + log(&mm) / &2`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_MONO_LE_IMP; LOG_MUL; LOG_SQRT];
    ALL_TAC] THEN
  SUBGOAL_THEN `log(&mm) <= log r + log(&t)` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_MONO_LE_IMP; LOG_MUL];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let BEAL_CYCLIC_DEGREE_TWELVE_SHARP_HK = prove
 (`&60 <= &191 * log(&2)`,
  BEAL_NUM_TAC);;

let BEAL_CYCLIC_DEGREE_TWELVE_SHARP_HC = prove
 (`&439 / &100 + &2001 / &10000 * log(&256 / &255) +
   log(&1 / &16 + &1) / &3 <
   (&2001 / &10000 - &1 / &6) * (&191 * log(&2))`,
  BEAL_NUM_TAC);;

let BEAL_CYCLIC_DEGREE_TWELVE_OF_GLOBAL = prove
 (`(!t n q. beal_primitive_sum t n q /\
             beal_full 3 t /\ beal_full 4 n /\ beal_full 4 q /\
             &60 <= beal_log_ht t n q
             ==> &2001 / &10000 * log(&t) <=
                 &439 / &100 + log(sqrt(&n) + sqrt(&q)) / &3) /\
    (!t n q. beal_primitive_sum t n q /\
             beal_full 3 t /\ beal_full 4 n /\ beal_full 4 q /\
             256 * n <= q
             ==> MAX t (MAX n q) < 2 EXP 191)`,
  ASSUME_TAC BEAL_CYCLIC_DEGREE_TWELVE_VIA_GLOBAL THEN
  ASSUME_TAC BEAL_CYCLIC_DEGREE_TWELVE_BITS THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o SPECL
   [`t:num`; `n:num`; `q:num`; `191`; `&256 / &255`; `&1 / &16`]) THEN
  ASM_SMT_TAC[BEAL_CYCLIC_DEGREE_TWELVE_SHARP_HK;
    BEAL_CYCLIC_DEGREE_TWELVE_SHARP_HC; beal_primitive_sum]);;
