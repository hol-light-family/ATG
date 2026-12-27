(* ========================================================================= *)
(* Approximation of phases modulo the logarithms of large primes, and the    *)
(* covering of the positive frequencies by the shifts, by powers of a prime, *)
(* of bands of constant logarithmic length at which a syndetic predicate     *)
(* holds.                                                                    *)
(*                                                                           *)
(* The constants (prefix beal_ns_).                                          *)
(*   beal_ns_close dl L x y        two phases agree to within dl, modulo L   *)
(*   beal_ns_covers p J D          coverage of positive frequencies by       *)
(*                                 shifts by powers of a prime (J the index  *)
(*                                 set of the family D of bands)             *)
(* Theorems: BEAL_NS_ADD_PERIOD, _MESH, _TUNE, _APPROX_CRT, _DENSE_PERIOD    *)
(* (phases), BEAL_NS_COVERS_SCALE, BEAL_NS_COVERING (coverings).             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A prime is p:num with prime p. The proof of BEAL_NS_ADD_PERIOD takes    *)
(*   its prime from BEAL_PE_RESULT_PRIME_GAP                                 *)
(*   (Beal/beal_prime_estimate_main.ml).                                     *)
(* - The integer n in beal_ns_close and beal_ns_covers is n:int, with the    *)
(*   cast real_of_int n and the power &p zpow n (real_zpow).                 *)
(* - Index types. BEAL_NS_ADD_PERIOD is stated for a finite set J:I->bool of *)
(*   an arbitrary type I. A family of N reals (BEAL_NS_APPROX_CRT,           *)
(*   _DENSE_PERIOD, _COVERING) is a function num->real used at i < N. The    *)
(*   family of bands of beal_ns_covers is D:I->beal_band on an index set     *)
(*   J:I->bool (not necessarily finite): it is used at {i | i < m}           *)
(*   (BEAL_NS_COVERING, Beal/beal_neutral_substitution_auxiliary.ml) and at  *)
(*   finite sets.                                                            *)
(* - A property of all large t is eventually (\t. ..) at_posinfinity; x in   *)
(*   the interval from 0 to T is &0 <= x /\ x <= tt; u in the band D i is    *)
(*   u IN beal_band_set (D i).                                               *)
(* - The bound T of BEAL_NS_APPROX_CRT is the variable tt (T is a HOL        *)
(*   constant).                                                              *)
(* - The proof of BEAL_NS_ADD_PERIOD uses the simultaneous Dirichlet         *)
(*   approximation BEAL_NS_SUPPORT_RECURRENCE of                             *)
(*   Beal/beal_neutral_substitution_support_periods.ml.                      *)
(* - BEAL_NS_COVERS_SCALE and the definition of beal_ns_covers do not need   *)
(*   p prime. In every other statement the prime is produced with prime p.   *)
(* - The bands of BEAL_NS_COVERING are beal_ns_log_band g (t i), with        *)
(*   &0 < g a hypothesis.                                                    *)
(* Inputs: Beal/beal_neutral_substitution_denominators.ml (beal_ns_log_band, *)
(* BEAL_NS_PRIME_LOG_POS; with it Beal/beal_band.ml),                        *)
(* Beal/beal_prime_estimate_main.ml (BEAL_PE_RESULT_PRIME_GAP),              *)
(* Beal/beal_neutral_substitution_support_periods.ml.                        *)
(* The proofs: BEAL_NS_APPROX_CRT by induction on N (the new family of       *)
(* primes is \i. if i = 0 then q else P (i - 1)), with the reduction modulo  *)
(* log q by FLOOR; BEAL_NS_DENSE_PERIOD by contradiction, with the bound of  *)
(* a finite family from UPPER_BOUND_FINITE_SET_REAL; BEAL_NS_COVERING with   *)
(* m = floor(L / d) + 1 (FLOOR, FLOOR_POS), LOG_MUL, EXP_LOG and the laws of *)
(* real_zpow (REAL_ZPOW_LT, LOG_ZPOW).                                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_neutral_substitution_denominators.ml";;
needs "Beal/beal_neutral_substitution_support_periods.ml";;
needs "Beal/beal_prime_estimate_main.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Phases modulo a period.                                                   *)
(* ------------------------------------------------------------------------- *)

(* Two phases agree to within dl, modulo L *)
let beal_ns_close = new_definition
 `beal_ns_close (dl:real) (L:real) (x:real) (y:real) <=>
    ?n:int. abs(x - y - real_of_int n * L) <= dl`;;

let BEAL_NS_ADD_PERIOD = prove
 (`!dl (J:I->bool) L d R.
          &0 < dl /\ FINITE J /\ (!i. i IN J ==> &0 < L i)
          ==> ?p. prime p /\ R <= log(&p) /\
                  !i. i IN J ==> beal_ns_close dl (L i) (log(&p)) d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `dl / &2` BEAL_PE_RESULT_PRIME_GAP) THEN
  ASM_REWRITE_TAC[REAL_HALF; EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` (LABEL_TAC "gap")) THEN
  X_CHOOSE_TAC `N:num` (SPEC `max b R - d` REAL_ARCH_SIMPLE) THEN
  MP_TAC(ISPECL [`J:I->bool`; `L:I->real`; `dl / &2`; `N:num`]
    BEAL_NS_SUPPORT_RECURRENCE) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rec"))) THEN
  SUBGOAL_THEN `&N <= &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  REMOVE_THEN "gap" (MP_TAC o SPEC `&n + d`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[beal_ns_close]);;

let BEAL_NS_MESH = prove
 (`!x d. &0 <= x /\ &0 < d
         ==> ?n:num. &n <= x / d /\ abs(&n * d - x) <= d`,
  ASM_SMT_TAC[FLOOR_POS; FLOOR;
    REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ]);;

let BEAL_NS_TUNE = prove
 (`!d dl L y t x D (n:num).
        beal_ns_close d L x (y - t) /\ beal_ns_close dl L D d /\
        &n * dl <= d /\ abs(&n * d - x) <= d
        ==> beal_ns_close (&3 * d) L (t + &n * D) y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_ns_close] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `k:int`)
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:int`) STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `k + &n * m:int` THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th] THEN
  SUBGOAL_THEN `abs(&n * (D - d - real_of_int m * L)) <= &n * dl`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_LE_LMUL];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* N large primes such that every N-tuple of phases is approximated, modulo  *)
(* their logarithms, in a bounded interval                                   *)
let BEAL_NS_APPROX_CRT = prove
 (`!R (N:num) e.
          &0 < e
          ==> ?P:num->num.
                (!i. i < N ==> prime (P i) /\ R <= log(&(P i))) /\
                ?tt. &0 <= tt /\
                     !y:num->real.
                        ?x. &0 <= x /\ x <= tt /\
                            !i. i < N
                                ==> beal_ns_close e (log(&(P i))) x (y i)`,
  X_GEN_TAC `R:real` THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &3`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `d = e / &3` THEN
  SUBGOAL_THEN `&0 < d /\ e = &3 * d` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:num->num` (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `T0:real` (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "hc"))))) THEN
  SUBGOAL_THEN `&0 < T0 / d + &1` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < x + &1`) THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`d / (T0 / d + &1)`; `{i:num | i < N}`; `\i:num. log(&(P i:num))`;
    `d:real`; `R:real`] BEAL_NS_ADD_PERIOD) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; FINITE_NUMSEG_LT; IN_ELIM_THM;
               BEAL_NS_PRIME_LOG_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hq")))) THEN
  EXISTS_TAC `\i. if i = 0 then q else (P:num->num) (i - 1)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_NS_PRIME_LOG_POS) THEN
  ABBREV_TAC `D = log(&q)` THEN
  EXISTS_TAC `D + (T0 / d) * D` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_DIV];
    ALL_TAC] THEN
  X_GEN_TAC `y:num->real` THEN
  MP_TAC(SPEC `(y:num->real) 0 / D` FLOOR) THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ] THEN STRIP_TAC THEN
  ABBREV_TAC `t = (y:num->real) 0 - floor(y 0 / D) * D` THEN
  REMOVE_THEN "hc" (MP_TAC o SPEC `\i. (y:num->real) (SUC i) - t`) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL BEAL_NS_MESH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&n <= T0 / d` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `x / d:real` THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ];
    ALL_TAC] THEN
  EXISTS_TAC `t + &n * D` THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ASM_SMT_TAC[REAL_LE_ADD2; REAL_LE_RMUL];
    ALL_TAC] THEN
  INDUCT_TAC THEN REWRITE_TAC[NOT_SUC; SUC_SUB1; LT_SUC; LT_0] THENL
   [REWRITE_TAC[beal_ns_close] THEN
    EXISTS_TAC `&n - int_of_real(floor((y:num->real) 0 / D))` THEN
    ASM_SMT_TAC[REAL_OF_INT_OF_REAL];
    DISCH_TAC THEN
    MATCH_MP_TAC BEAL_NS_TUNE THEN MAP_EVERY EXISTS_TAC [`d / (T0 / d + &1)`;
      `x:real`] THEN ASM_SIMP_TAC[real_div; REAL_MUL_ASSOC] THEN
    ASM_SMT_TAC[real_div; REAL_LE_LDIV_EQ; REAL_LE_RMUL]]);;

(* If finitely many translates cover a tail, we can find a period (log of a  *)
(* large prime) for which every phase is approximated arbitrarily far out    *)
let BEAL_NS_DENSE_PERIOD = prove
 (`!R (N:num) (f:num->real) (A:real->bool) e.
          eventually (\t. ?i. i < N /\ A (t + f i)) at_posinfinity /\ &0 < e
          ==> ?p. prime p /\ R <= log(&p) /\
                  !B y. ?t. B <= t /\ A t /\ beal_ns_close e (log(&p)) t y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_NS_APPROX_CRT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:num->num` (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `T0:real` (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "hc"))))) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ b /\ c) <=> a /\ b ==> ~c`;
    NOT_FORALL_THM]) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`Bf:num->real`; `yf:num->real`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\i:num. (Bf:num->real) (P i) - f i`; `{i:num | i < N}`]
    UPPER_BOUND_FINITE_SET_REAL) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EVENTUALLY_AT_POSINFINITY]) THEN
  REWRITE_TAC[real_ge] THEN DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  REMOVE_THEN "hc" (MP_TAC o SPEC
   `\i:num. (yf:num->real) (P i) - f i - max b M`) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `max b M + x`) THEN
  ASM_SMT_TAC[beal_ns_close]);;

(* ------------------------------------------------------------------------- *)
(* Coverings by shifts by powers of a prime.                                 *)
(* ------------------------------------------------------------------------- *)

(* Coverage of positive frequencies by shifts by powers of a prime (J the    *)
(* index set of the family D)                                                *)
let beal_ns_covers = new_definition
 `beal_ns_covers (p:num) (J:I->bool) (D:I->beal_band) <=>
    !u. &0 < u
        ==> ?i (n:int). i IN J /\ &p zpow n * u IN beal_band_set (D i)`;;

let BEAL_NS_COVERS_SCALE = prove
 (`!p (J:I->bool) D c.
        beal_ns_covers p J D /\ &0 < c
        ==> beal_ns_covers p J (\i. beal_band_scale (D i) c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_ns_covers] THEN STRIP_TAC THEN
  X_GEN_TAC `u:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u / c:real`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; BEAL_BAND_MEM_SCALE; real_div; REAL_MUL_ASSOC]);;

(* Given a band predicate satisfied syndetically at infinity, for bands of   *)
(* constant log-frequency width, select a cover by a controlled number of    *)
(* such bands. Their frequencies may be shifted above arbitrary thresholds,  *)
(* even depending on the prime.                                              *)
let BEAL_NS_COVERING = prove
 (`!(N:num) (f:num->real) g (A:real->bool).
          &0 < g /\
          eventually (\t. ?i. i < N /\ A (t + f i)) at_posinfinity
          ==> ?C. &0 < C /\
                  !R. ?p. prime p /\ R <= log(&p) /\
                          ?m:num. &m <= C * log(&p) /\
                                  !B. ?t:num->real.
                                        (!i. i < m ==> B <= t i /\ A (t i)) /\
                                        beal_ns_covers p {i:num | i < m}
                                          (\i. beal_ns_log_band g (t i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `d = g / &8` THEN
  SUBGOAL_THEN `&0 < d /\ &8 * d = g` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `&1 / d + &1` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < x ==> &0 < x + &1`) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_01];
    ALL_TAC] THEN
  X_GEN_TAC `R:real` THEN
  MP_TAC(SPECL
   [`max R (&1)`; `N:num`; `f:num->real`; `A:real->bool`; `d:real`]
    BEAL_NS_DENSE_PERIOD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hc")))) THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_NS_PRIME_POS) THEN
  ABBREV_TAC `L = log(&p)` THEN
  SUBGOAL_THEN `R <= L /\ &1 <= L /\ &0 < L` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `L / d:real` FLOOR_POS) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `m0:num`) THEN
  MP_TAC(SPEC `L / d:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `m0 + 1` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `B:real` THEN
  REMOVE_THEN "hc" (MP_TAC o GEN `i:num` o
    SPECL [`B:real`; `&(i:num) * d - g / &2`]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `t:num->real` THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[beal_ns_covers; IN_ELIM_THM] THEN X_GEN_TAC `u:real` THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `log u / L` FLOOR) THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ] THEN STRIP_TAC THEN
  ABBREV_TAC `s = log u - floor(log u / L) * L` THEN
  SUBGOAL_THEN `&0 <= s /\ s < L` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`s:real`; `d:real`] BEAL_NS_MESH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `n < m0 + 1` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_ADD] THEN
    SUBGOAL_THEN `s / d < L / d` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV2_EQ]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[beal_ns_close] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_TAC `j:int`))) THEN
  EXISTS_TAC `n:num` THEN
  EXISTS_TAC `j - int_of_real(floor(log u / L))` THEN
  ASM_SMT_TAC[BEAL_BAND_MEM_IFF; BEAL_NS_LOG_BAND; REAL_ZPOW_LT;
    LOG_ZPOW; REAL_OF_INT_OF_REAL; EXP_LOG; REAL_EXP_ADD;
    REAL_EXP_MONO_LE; REAL_EXP_MONO_LT]);;

type_invention_error := false;;
