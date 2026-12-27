(* ========================================================================= *)
(* Beal's conjecture, the bridge: the three bounds for primitive sums from   *)
(* the fibre covers of degree 4, 6, 3 over the rational points.              *)
(*                                                                           *)
(* Main result: BEAL_CYCLIC_RATIONAL_BOUNDS, the conjunction of the three    *)
(* bounds in the form in which the application uses them (no constant names  *)
(* the statement), from the three bounds BEAL_CYCLIC_FIBER_C4, _C6, _C3.     *)
(* Tools: the exponent of p in a full number is zero or at least the         *)
(* fullness (BEAL_CYCLIC_RATIONAL_FULL_INDEX); the minimum over two coprime  *)
(* terms is zero (COPRIME_INDEX of the library); 2^n <= T gives              *)
(* n log 2 <= log T (BEAL_CYCLIC_RATIONAL_BITLOG).                           *)
(*                                                                           *)
(* Encoding: the absolute value u of the integer xx is given by              *)
(* num_of_int(abs xx) = u; xx as an algebraic number is Cx(real_of_int xx);  *)
(* the exponent of p in u is index p u; the real powers are &u rpow y. The   *)
(* fullness exponents are m, eu, ev (natural numbers). The global            *)
(* inequality is not a hypothesis of the statements: BEAL_CYCLIC_FIBER_BOUND *)
(* (Beal/beal_cyclic_fiber_global.ml) cites the theorem BEAL_CYCLIC_BRIDGE.  *)
(*                                                                           *)
(* Proofs. BEAL_CYCLIC_FIBER_ON_PRIM_SUM applies BEAL_CYCLIC_FIBER_BOUND     *)
(* with the index set {0} to the signed integers of                          *)
(* BEAL_CYCLIC_FIBER_SIGNED. The arithmetic of the three bounds:             *)
(*   BEAL_CYCLIC_FIBER_C4: T >= 2^74 would give                              *)
(*       .54638 L <= (log 2 + L)/2 + 2.020 for L = log T >= 74 log 2, false  *)
(*       by .0124 (.693147 < log 2 from LOG2_APPROX_32,                      *)
(*       BEAL_CYCLIC_RATIONAL_LOG2_GT; .6890 would be enough).               *)
(*   BEAL_CYCLIC_FIBER_C3: 2 T >= 2^112 would give                           *)
(*       .70260 L <= log 2 + (2/3)(log 2 + L) + 1.586 with                   *)
(*       log 2 + L >= 112 log 2, false by .0234 (.6831 < log 2 is enough).   *)
(*   BEAL_CYCLIC_FIBER_C6: for A = log(U^(1/3) + V^(1/3)) >= 9 it is         *)
(*       BEAL_CYCLIC_FIBER_ON_PRIM_SUM with tax r = 1/30; for A < 9 it       *)
(*       follows from (1/3) log T <= A.                                      *)
(* The three archimedean estimates are separate lemmas                       *)
(* (BEAL_CYCLIC_RATIONAL_CUBE_ROOTS, _SQRT_SUM, _TWO_THIRDS); the first uses *)
(* a^3 + b^3 <= (a + b)^3.                                                   *)
(*                                                                           *)
(* Inputs: BEAL_CYCLIC_FIBER_BOUND (index set of one element),               *)
(* BEAL_CYCLIC_FIBER_VALID_SIX, _FOUR, _THREE and _EXPENSE_SIX, _FOUR,       *)
(* _THREE, BEAL_JEXACT_INTCAST, BEAL_JBOUND_INTCAST, the prime sums.         *)
(* Used in the application, which cites BEAL_CYCLIC_RATIONAL_BOUNDS:         *)
(* Beal/beal_pair_height.ml, Beal/beal_pair.ml and                           *)
(* Beal/beal_mordell_signature34.ml need this file.                          *)
(* Priority: num (integer, real and complex quantities are annotated).       *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_primitive_sum.ml";;
needs "Beal/beal_cyclic_bounds.ml";;
needs "Beal/beal_cyclic_cover.ml";;
needs "Beal/beal_cyclic_jets.ml";;
needs "Beal/beal_cyclic_jets_cast.ml";;
needs "Beal/beal_cyclic_local.ml";;
needs "Beal/beal_cyclic_global.ml";;
needs "Beal/beal_cyclic_prime_sum.ml";;
needs "Beal/beal_cyclic_fiber_local.ml";;
needs "Beal/beal_cyclic_fiber_global.ml";;
needs "Beal/beal_cyclic_fiber_numbers.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Tools: log 2, the absolute value of an integer, the exponent of a prime   *)
(* in a full number, bits.                                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_CYCLIC_RATIONAL_LOG2_GT = prove
 (`&693147 / &1000000 < log(&2)`,
  ASM_SMT_TAC[LOG2_APPROX_32]);;

let BEAL_CYCLIC_RATIONAL_NATABS = prove
 (`!(x:int) u. num_of_int(abs x) = u
               ==> abs(real_of_int x) = &u /\ (0 < u ==> ~(x = &0))`,
  ASM_SMT_TAC[]);;

let BEAL_CYCLIC_RATIONAL_FULL_INDEX = prove
 (`!p k n. prime p /\ beal_full k n
           ==> index p n = 0 \/ k <= index p n`,
  ASM_SMT_TAC[beal_full; INDEX_EQ_0]);;

let BEAL_CYCLIC_RATIONAL_BITLOG = prove
 (`!n t. 2 EXP n <= t ==> &n * log(&2) <= log(&t)`,
  ASM_SMT_TAC[LOG_POW; LOG_MONO_LE_IMP; REAL_POW_LT; REAL_OF_NUM_POW]);;

(* ------------------------------------------------------------------------- *)
(* The three archimedean estimates (for BEAL_CYCLIC_FIBER_C6, _C4, _C3).     *)
(* ------------------------------------------------------------------------- *)

let BEAL_CYCLIC_RATIONAL_CUBE_ROOTS = prove
 (`!t u v. 0 < t /\ 0 < u /\ 0 < v /\ t <= u + v
           ==> log(&t) <=
               &3 * log(&u rpow (&1 / &3) + &v rpow (&1 / &3))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `a = &u rpow (&1 / &3)` THEN
  ABBREV_TAC `b = &v rpow (&1 / &3)` THEN
  SUBGOAL_THEN `&0 < a /\ &0 < b` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RPOW_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&3 * log(a + b) = log((a + b) pow 3)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC LOG_POW THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_SIMP_TAC[REAL_OF_NUM_LT] THEN
  TRANS_TAC REAL_LE_TRANS `&u + &v` THEN
  ASM_SIMP_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[REAL_ARITH
   `(a + b) pow 3 = a pow 3 + b pow 3 + &3 * (a * b) * (a + b)`] THEN
  ASM_SMT_TAC[REAL_LE_MUL; RPOW_POW; RPOW_RPOW]);;

let BEAL_CYCLIC_RATIONAL_SQRT_SUM = prove
 (`!u v. 0 < u /\ 0 < v
         ==> log(&u rpow (&1 / &2) + &v rpow (&1 / &2)) <=
             (log(&2) + log(&(u + v))) / &2`,
  REPEAT STRIP_TAC THEN SIMP_TAC[RPOW_SQRT; REAL_POS] THEN
  SUBGOAL_THEN
   `(log(&2) + log(&(u + v))) / &2 = log(sqrt(&2 * (&u + &v)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[LOG_SQRT; LOG_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&u) /\ &0 < sqrt(&v)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; REAL_OF_NUM_LT]; ALL_TAC] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RSQRT THEN
  MP_TAC(SPEC `&u` SQRT_POW_2) THEN MP_TAC(SPEC `&v` SQRT_POW_2) THEN
  REWRITE_TAC[REAL_POS] THEN
  MP_TAC(SPEC `sqrt(&u) - sqrt(&v)` REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;

let BEAL_CYCLIC_RATIONAL_TWO_THIRDS = prove
 (`!t u v. 0 < t /\ 0 < u /\ 0 < v /\ u <= 2 * t /\ v <= 2 * t
           ==> log(&u rpow (&2 / &3) + &v rpow (&2 / &3)) <=
               log(&2) + &2 / &3 * (log(&2) + log(&t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &t /\ &0 < &u /\ &0 < &v` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `log(&2) + &2 / &3 * (log(&2) + log(&t)) =
    log(&2 * (&2 * &t) rpow (&2 / &3))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[LOG_MUL; LOG_RPOW; RPOW_POS_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_ADD THEN ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= z /\ y <= z ==> x + y <= &2 * z`) THEN
  ASM_SMT_TAC[RPOW_LE2]);;

(* ------------------------------------------------------------------------- *)
(* The local data of a signed integer and the global bound.                  *)
(* ------------------------------------------------------------------------- *)

(* An integer whose absolute value is eu-full pays the tax r times its       *)
(* valuation when 1 <= r eu + eu / d.                                        *)

let BEAL_CYCLIC_FIBER_PAYS_INT = prove
 (`!ff p f (u:num) (xx:int) eu r.
        beal_pabs p f /\ 0 < u /\ num_of_int(abs xx) = u /\
        beal_full eu u /\ &0 <= r /\
        &1 <= r * &eu + &eu / beal_cyclic_fiber_d ff
        ==> beal_cyclic_fiber_pays ff p f (Cx(real_of_int xx))
              (&(index p u)) (r * &(index p u))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `xx:int`] BEAL_JEXACT_INTCAST) THEN
  ASM_SIMP_TAC[BEAL_CYCLIC_RATIONAL_NATABS] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[beal_cyclic_fiber_pays; REAL_POS] THEN
  MP_TAC(SPECL [`p:num`; `eu:num`; `u:num`]
    BEAL_CYCLIC_RATIONAL_FULL_INDEX) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[BEAL_PABS_PRIME]; ALL_TAC] THEN
  STRIP_TAC THENL
   [ASM_SMT_TAC[real_div; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID;
      REAL_SUB_RZERO; BEAL_JBOUND_EXACT; BEAL_JBOUND_INTCAST; beal_jexact];
    MATCH_MP_TAC BEAL_JEXACT_MONO THEN EXISTS_TAC `&(index p u) - &1` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `r * &eu <= r * &(index p u) /\
      &eu / beal_cyclic_fiber_d ff <= &(index p u) / beal_cyclic_fiber_d ff`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_DIV2_EQ;
       BEAL_CYCLIC_FIBER_D_POS];
      UNDISCH_TAC `&1 <= r * &eu + &eu / beal_cyclic_fiber_d ff` THEN
      REAL_ARITH_TAC]]);;

let BEAL_CYCLIC_FIBER_SIGNED = prove
 (`!t u v m.
        beal_primitive_sum t u v /\ beal_full m t /\ 2 <= m
        ==> ?(xx:int) (yy:int).
                num_of_int(abs xx) = u /\ num_of_int(abs yy) = v /\
                xx - yy = &t /\ ~(xx = --yy)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_primitive_sum] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(u:num = v)` ASSUME_TAC THENL
   [ASM_SMT_TAC[COPRIME_REFL; beal_full; PRIME_2; DIVIDES_REFL; INDEX_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < (&t:int) /\ &0 < (&u:int) /\ &0 < (&v:int) /\ ~(&u:int = &v) /\
    ((&t:int) = &u + &v \/ (&u:int) = &t + &v \/ (&v:int) = &t + &u)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_LT; INT_OF_NUM_ADD; INT_OF_NUM_EQ];
    MAP_EVERY EXISTS_TAC [`&u:int`; `-- &v:int`];
    MAP_EVERY EXISTS_TAC [`&u:int`; `&v:int`];
    MAP_EVERY EXISTS_TAC [`-- &u:int`; `-- &v:int`]] THEN
  REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
  ASM_INT_ARITH_TAC);;

let BEAL_CYCLIC_FIBER_ON_PRIM_SUM = prove
 (`!ff t u v m eu ev j r h.
          beal_primitive_sum t u v /\
          beal_full m t /\ beal_full eu u /\ beal_full ev v /\
          beal_cyclic_fiber_valid ff (&m) j /\ &0 <= r /\
          &1 <= r * &eu + &eu / beal_cyclic_fiber_d ff /\
          beal_cyclic_fiber_d ff <= &ev /\
          &9 <= h /\
          log(&u rpow (&2 / beal_cyclic_fiber_d ff) +
              &v rpow (&2 / beal_cyclic_fiber_d ff)) <= h
          ==> j * log(&t) - r * log(&u) <=
              h + beal_cyclic_fiber_expense ff 1`,
  ASSUME_TAC BEAL_CYCLIC_FIBER_BOUND THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ff:beal_cyclic_fiber`; `&m:real`; `j:real`]
    BEAL_CYCLIC_FIBER_VALID_MIN_THREE) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_FIBER_SIGNED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `xx:int` (X_CHOOSE_THEN `yy:int`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ff:beal_cyclic_fiber`; `&m:real`; `j:real`; `{0}`;
    `\i:num. Cx(real_of_int xx)`; `\i:num. Cx(real_of_int yy)`; `h:real`;
    `j * log(&t) - r * log(&u)`;
    `\p:num. j * &(index p t) - r * &(index p u)`]) THEN
  REWRITE_TAC[CARD_SING] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[FINITE_SING; NOT_INSERT_EMPTY; IN_SING; SUM_SING;
                  REAL_MUL_LID] THEN
  FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_primitive_sum]) THEN
  MP_TAC(SPECL [`xx:int`; `u:num`] BEAL_CYCLIC_RATIONAL_NATABS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(SPECL [`yy:int`; `v:num`] BEAL_CYCLIC_RATIONAL_NATABS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  REPEAT CONJ_TAC THENL
   [(* the family of one ratio *)
    ASM_REWRITE_TAC[beal_cyclic_fiber_family; IN_SING; PBEAL_M3_ALG_INT;
      GSYM CX_NEG; CX_INJ; GSYM int_of_num_th; GSYM int_neg_th;
      GSYM int_eq] THEN ASM_SMT_TAC[BEAL_QBAR_HOM_CLAUSES; BEAL_QBAR_ENDO_HOM;
      PBEAL_M3_ALG_INT];
    (* the prime sum *)
    ASM_SMT_TAC[BEAL_CYCLIC_HAS_PRIME_SUM_SUB;
      BEAL_CYCLIC_HAS_PRIME_SUM_CONST_MUL;
      BEAL_CYCLIC_HAS_PRIME_SUM_FACTORIZATION];
    (* the archimedean places *)
    ASM_SMT_TAC[BEAL_QBAR_HOM_CLAUSES; beal_cyclic_fiber_arch;
      COMPLEX_NORM_CX];
    (* the finite places *)
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PABS_PRIME) THEN
    EXISTS_TAC `\i:num. j * &(index p t) - r * &(index p u)` THEN
    REWRITE_TAC[REAL_LE_REFL] THEN
    X_GEN_TAC `i:num` THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[beal_cyclic_fiber_input] THEN
    MAP_EVERY EXISTS_TAC
     [`&(index p t)`; `&(index p u)`; `&(index p v)`; `r * &(index p u)`] THEN
    REWRITE_TAC[REAL_LE_REFL] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[BEAL_CYCLIC_FIBER_PAYS_INT];
      MATCH_MP_TAC BEAL_CYCLIC_FIBER_PAYS_MONO THEN
      EXISTS_TAC `&0 * &(index p v)` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC BEAL_CYCLIC_FIBER_PAYS_INT THEN EXISTS_TAC `ev:num` THEN
        ASM_SMT_TAC[REAL_MUL_LZERO; REAL_ADD_LID;
          REAL_LE_RDIV_EQ; BEAL_CYCLIC_FIBER_D_POS];
        ASM_SMT_TAC[REAL_LE_MUL]];
      ASM_SMT_TAC[COPRIME_INDEX];
      ASM_SMT_TAC[CX_SUB; BEAL_JEXACT_NATCAST];
      REWRITE_TAC[REAL_OF_NUM_EQ; REAL_OF_NUM_LE] THEN
      MATCH_MP_TAC BEAL_CYCLIC_RATIONAL_FULL_INDEX THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS]]]);;

(* ------------------------------------------------------------------------- *)
(* The three bounds.                                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_CYCLIC_FIBER_C6 = prove
 (`!t u v. beal_primitive_sum t u v /\
               beal_full 3 t /\ beal_full 5 u /\ beal_full 6 v
               ==> &40026 / &100000 * log(&t) <=
                   log(&u rpow (&1 / &3) + &v rpow (&1 / &3)) +
                   &3002 / &1000 + log(&u) / &30`,
  ASSUME_TAC BEAL_CYCLIC_FIBER_ON_PRIM_SUM THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_primitive_sum]) THEN
  DISJ_CASES_TAC(REAL_ARITH
   `&9 <= log(&u rpow (&1 / &3) + &v rpow (&1 / &3)) \/
    log(&u rpow (&1 / &3) + &v rpow (&1 / &3)) <= &9`)
  THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`beal_cyclic_fiber_six`; `t:num`; `u:num`; `v:num`; `3`; `5`; `6`;
      `&40026 / &100000`; `&1 / &30`;
      `log(&u rpow (&1 / &3) + &v rpow (&1 / &3))`]) THEN
    ASM_SMT_TAC[BEAL_CYCLIC_FIBER_VALID_SIX; BEAL_CYCLIC_FIBER_D_SIX;
      BEAL_CYCLIC_FIBER_EXPENSE_SIX];
    ASM_SMT_TAC[BEAL_CYCLIC_RATIONAL_CUBE_ROOTS; BEAL_PRIMITIVE_SUM_A_LE;
      LOG_POS]]);;

let BEAL_CYCLIC_FIBER_C4 = prove
 (`!t u v. beal_primitive_sum t u v /\
               beal_full 4 t /\ beal_full 4 u /\ beal_full 4 v /\
               t = u + v
               ==> t < 2 EXP 74`,
  ASSUME_TAC BEAL_CYCLIC_FIBER_ON_PRIM_SUM THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_primitive_sum]) THEN
  REWRITE_TAC[GSYM NOT_LE] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP BEAL_CYCLIC_RATIONAL_BITLOG) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`beal_cyclic_fiber_four`; `t:num`; `u:num`; `v:num`; `4`; `4`; `4`;
    `&54638 / &100000`; `&0`; `(log(&2) + log(&t)) / &2`]) THEN
  ASM_SMT_TAC[BEAL_CYCLIC_FIBER_VALID_FOUR; BEAL_CYCLIC_FIBER_D_FOUR;
    BEAL_CYCLIC_RATIONAL_LOG2_GT; BEAL_CYCLIC_FIBER_EXPENSE_FOUR;
    BEAL_CYCLIC_RATIONAL_SQRT_SUM]);;

let BEAL_CYCLIC_FIBER_C3 = prove
 (`!t u v. beal_primitive_sum t u v /\
               beal_full 7 t /\ beal_full 3 u /\ beal_full 3 v /\
               MAX u v <= 2 * t
               ==> MAX t (MAX u v) < 2 EXP 112`,
  ASSUME_TAC BEAL_CYCLIC_FIBER_ON_PRIM_SUM THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_primitive_sum]) THEN
  REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `u <= 2 * t /\ v <= 2 * t /\ 2 EXP 112 <= 2 * t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP BEAL_CYCLIC_RATIONAL_BITLOG) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `log(&2 * &t) = log(&2) + log(&t)` SUBST1_TAC THENL
   [MATCH_MP_TAC LOG_MUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT; ARITH];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`beal_cyclic_fiber_three`; `t:num`; `u:num`; `v:num`; `7`; `3`; `3`;
    `&70260 / &100000`; `&0`;
    `log(&2) + &2 / &3 * (log(&2) + log(&t))`]) THEN
  ASM_SMT_TAC[BEAL_CYCLIC_FIBER_VALID_THREE; BEAL_CYCLIC_FIBER_D_THREE;
    BEAL_CYCLIC_RATIONAL_LOG2_GT;
    BEAL_CYCLIC_FIBER_EXPENSE_THREE; BEAL_CYCLIC_RATIONAL_TWO_THIRDS]);;

(* The first bound is BEAL_CYCLIC_FIBER_C4 applied to the three ways of      *)
(* writing one term as the sum of the other two.                             *)

let BEAL_CYCLIC_RATIONAL_BOUNDS = prove
 (`(!t u v. beal_primitive_sum t u v /\
             beal_full 4 t /\ beal_full 4 u /\ beal_full 4 v
             ==> MAX t (MAX u v) < 2 EXP 74) /\
    (!t u v. beal_primitive_sum t u v /\
             beal_full 3 t /\ beal_full 5 u /\ beal_full 6 v
             ==> &40026 / &100000 * log(&t) <=
                 log(&u rpow (&1 / &3) + &v rpow (&1 / &3)) +
                 &3002 / &1000 + log(&u) / &30) /\
    (!t u v. beal_primitive_sum t u v /\
             beal_full 7 t /\ beal_full 3 u /\ beal_full 3 v /\
             MAX u v <= 2 * t
             ==> MAX t (MAX u v) < 2 EXP 112)`,
  ASM_SMT_TAC[BEAL_CYCLIC_FIBER_C4; BEAL_CYCLIC_FIBER_C6; BEAL_CYCLIC_FIBER_C3;
    beal_primitive_sum; BEAL_PRIMITIVE_SUM_CAB]);;
