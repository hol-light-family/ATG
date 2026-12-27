(* ========================================================================= *)
(* Sizing calculations for upgrading high digits, for a general number       *)
(* field K. For a fixed exponent C a slack parameter B (a power of log m)    *)
(* is chosen so that m^C <= exp B, the q-adic depth times the slots fits in  *)
(* the digit index, the total birth error of the jobs fits the budget, and   *)
(* a job-scale correction, summed and scaled, has log width below the        *)
(* digit-index scale by a margin of B. General version of                    *)
(* RH/rh_clock_upgrade_sizing.ml (K = Q).                                    *)
(*                                                                           *)
(*   rh_clock_upgrade_d C                   the digit exponent               *)
(*                                          (K-independent, of               *)
(*                                          RH/rh_clock_upgrade_sizing.ml)   *)
(*   erh_clock_upgrade_size kh Q s C B      the size conditions on B         *)
(*   ERH_CLOCK_UPGRADE_EVENTUALLY_SIZE      at all large scales there is     *)
(*                                          such a B, as large as wanted     *)
(*   rh_clock_upgrade_size_params q s B M   the clock parameters             *)
(*                                          (K-independent, of the same      *)
(*                                          file; q = erh_digit_prime_q Q)   *)
(*   ERH_CLOCK_UPGRADE_SIZE_PARAMS          the parameters are valid         *)
(*   ERH_CLOCK_UPGRADE_SIZE_DEPTH_LE        the depth times the slots        *)
(*   ERH_CLOCK_UPGRADE_SIZE_TOTAL_ERROR     the total error                  *)
(*   ERH_CLOCK_UPGRADE_SIZE_WIDTH_PACKET    the width of a correction        *)
(*   ERH_CLOCK_UPGRADE_SIZE_BITS_LE_EXP     B^3 <= exp B                     *)
(*                                                                           *)
(* Encoding. The number field K is kh:A ring; a digit prime is               *)
(* Q:(A)erh_digit_prime_data with erh_digit_prime kh Q                       *)
(* (RH/erh_primes_digit_defs.ml), with its prime erh_digit_prime_q Q and     *)
(* the constants erh_digit_prime_cc Q and erh_digit_prime_c kh Q. A scale    *)
(* is s:rh_scale with rh_primes_scale (erh_digit_prime_q Q) sa s             *)
(* (RH/rh_primes_scale.ml), b and m are rh_primes_scale_b s,                 *)
(* rh_primes_scale_m s; a digit is a j IN rh_digit s, with rh_digit_low s j  *)
(* and R = rh_digit_big_r s j (RH/rh_comparison_digit_index.ml). That a      *)
(* property holds at all large scales is rh_primes_scale_large.              *)
(*  - The size conditions are the predicate erh_clock_upgrade_size kh Q s    *)
(*    C B on the bare number B (the last condition, the margin, is for the   *)
(*    digits j IN rh_digit s).                                               *)
(*  - The clock parameters are rh_clock_upgrade_size_params q s B M of       *)
(*    RH/rh_clock_upgrade_sizing.ml, the record rh_clock_params_mk q m M B   *)
(*    (it does not depend on K); its validity is                             *)
(*    ERH_CLOCK_UPGRADE_SIZE_PARAMS. The width goal of a job is              *)
(*    rh_clock_job_width_goal (RH/rh_clock_job.ml).                          *)
(*  - ERH_CLOCK_UPGRADE_SIZE_DEPTH_LE, _TOTAL_ERROR and _WIDTH_PACKET hold   *)
(*    for every M (r, d, tol, B and m of the parameters do not depend on     *)
(*    M). The theorems ERH_CLOCK_UPGRADE_SIZE_... assume the size predicate  *)
(*    and, except _BITS_LE_EXP, rh_primes_scale q sa s; _TOTAL_ERROR and     *)
(*    _WIDTH_PACKET also assume erh_digit_prime kh Q.                        *)
(*  - Lemmas: ERH_CLOCK_UPGRADE_SIZING_MARGIN (the margin of a digit) and    *)
(*    _POINT (the size conditions at one large scale).                       *)
(*                                                                           *)
(* Priority: prioritize_real (estimates); naturals are typed.                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_clock_job.ml";;
needs "RH/rh_comparison_digit_index.ml";;
needs "RH/erh_primes_digit_basic.ml";;
needs "RH/rh_clock_upgrade_sizing.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The size conditions (the digit exponent is rh_clock_upgrade_d).           *)
(* ------------------------------------------------------------------------- *)

let erh_clock_upgrade_size = new_definition
 `erh_clock_upgrade_size (kh:A ring) (Q:(A)erh_digit_prime_data) (s:rh_scale)
                         (C:num) (B:num) <=>
    1000000 <= erh_digit_prime_q Q /\
    erh_digit_prime_q Q <= B /\
    B EXP 500 <= rh_primes_scale_b s /\
    &(rh_primes_scale_m s) <= exp(&B) /\
    &(rh_primes_scale_m s) pow C <= exp(&B) /\
    log(&(rh_primes_scale_m s)) pow C <= &B /\
    erh_digit_prime_cc Q <= &B /\
    &1 / &B <= erh_digit_prime_c kh Q /\
    (!j. j IN rh_digit s
         ==> erh_digit_prime_cc Q + log(rh_digit_big_r s j) pow C + log(&2) <=
             log(rh_digit_big_r s j) pow (rh_clock_upgrade_d C))`;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the margin of a digit and the size conditions at one     *)
(* large scale (the K-independent RH_CLOCK_UPGRADE_SIZING_POW_LE_EXP,        *)
(* _CUBE_LE_EXP and _CEIL of RH/rh_clock_upgrade_sizing.ml are reused).      *)
(* ------------------------------------------------------------------------- *)

let ERH_CLOCK_UPGRADE_SIZING_MARGIN = prove
 (`!u C cc. &0 <= cc /\ &2 + cc <= u
            ==> cc + u pow C + log(&2) <= u pow (rh_clock_upgrade_d C)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= u pow C /\ log(&2) <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LE_1; LOG_LE_STRONG];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 * u <= u pow C * u /\ u pow C * &1 <= u pow C * u`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `u pow C * u pow 2` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `u pow C * (&2 * u)` THEN
    ASM_SMT_TAC[REAL_POW_2; REAL_LE_RMUL];
    ASM_SMT_TAC[REAL_POW_ADD; rh_clock_upgrade_d; REAL_POW_MONO]]);;

let ERH_CLOCK_UPGRADE_SIZING_POINT = prove
 (`!(kh:A ring) Q sa s C B0.
   erh_digit_prime kh Q /\ 1000000 <= erh_digit_prime_q Q /\
   rh_primes_scale (erh_digit_prime_q Q) sa s /\
   &1 + &(erh_digit_prime_q Q) + &C + &B0 + erh_digit_prime_cc Q +
   inv(erh_digit_prime_c kh Q) + exp((&2 + erh_digit_prime_cc Q) / &20) +
   &2 pow 500 * (&(rh_primes_scale_params_j sa) * &(500 * (C + 5) + 1))
                pow (500 * (C + 5) + 1)
   <= log(&(rh_primes_scale_b s))
   ==> ?B. erh_clock_upgrade_size kh Q s C B /\ B0 <= B`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `&0 < erh_digit_prime_cc (Q:(A)erh_digit_prime_data) /\
                 &0 < erh_digit_prime_c (kh:A ring) Q`
   STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_digit_prime; ERH_DIGIT_PRIME_C_POS]; ALL_TAC]) THEN
  (ABBREV_TAC `q = erh_digit_prime_q (Q:(A)erh_digit_prime_data)`) THEN
  (ABBREV_TAC `cc = erh_digit_prime_cc (Q:(A)erh_digit_prime_data)`) THEN
  (ABBREV_TAC `c = erh_digit_prime_c (kh:A ring) Q`) THEN
  (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_primes_scale])) THEN
  (FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_primes_scale_params])) THEN
  (ABBREV_TAC `J = rh_primes_scale_params_j sa`) THEN
  (ABBREV_TAC `K = 500 * (C + 5) + 1`) THEN
  (ABBREV_TAC `lb = log(&(rh_primes_scale_b s))`) THEN
  (SUBGOAL_THEN `log(&(rh_primes_scale_m s)) = &J * lb` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_OF_NUM_POW; LOG_POW];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `&0 <= inv c /\ &0 < exp((&2 + cc) / &20) /\
                &0 <= &2 pow 500 * (&J * &K) pow K /\ &1 <= &J`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_EXP_POS_LT; REAL_LE_MUL;
                 REAL_POW_LE; REAL_POS; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC]) THEN
  (SUBGOAL_THEN `&1 <= lb /\ lb <= &J * lb` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC]) THEN
  (ABBREV_TAC `Lm = &J * lb`) THEN
  (SUBGOAL_THEN `Lm <= Lm pow (C + 5) /\ Lm pow 2 <= Lm pow (C + 5) /\
                Lm pow C <= Lm pow (C + 5) /\ &1 <= Lm pow (C + 5)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ARITH_TAC];
      MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ARITH_TAC];
      MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ARITH_TAC];
      MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC]) THEN
  (MP_TAC(SPEC `Lm pow (C + 5)` RH_CLOCK_UPGRADE_SIZING_CEIL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B:num`) THEN
  (SUBGOAL_THEN `&0 < &(rh_primes_scale_m s) /\ &0 < &(rh_primes_scale_b s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_SCALE_M_GE];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `&(rh_primes_scale_m s) = exp Lm` ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_LOG];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `&(rh_primes_scale_b s) = exp lb` ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_LOG];
    ALL_TAC]) THEN
  (ASM_REWRITE_TAC[erh_clock_upgrade_size]) THEN
  (ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW; REAL_EXP_MONO_LE;
     GSYM REAL_EXP_N]) THEN
  (SUBGOAL_THEN `&0 < Lm /\ &C <= Lm /\ inv c <= Lm /\
                exp((&2 + cc) / &20) <= Lm /\ cc <= Lm /\ &q <= Lm /\
                &2 pow 500 * (&J * &K) pow K <= lb`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  SUBGOAL_THEN `&B pow 500 <= exp lb` ASSUME_TAC THENL [(SUBGOAL_THEN `K = SUC(500 * (C + 5))` ASSUME_TAC THENL
     [EXPAND_TAC "K" THEN ARITH_TAC; ALL_TAC]) THEN
  (TRANS_TAC REAL_LE_TRANS `&2 pow 500 * &J pow (500 * (C + 5)) * lb pow (500 * (C + 5))` THEN
    CONJ_TAC) THENL [(MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&2 * Lm pow (C + 5)) pow 500` THEN CONJ_TAC) THENL [(MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC); (MATCH_MP_TAC REAL_EQ_IMP_LE THEN
        REWRITE_TAC[REAL_POW_MUL; REAL_POW_POW] THEN
        EXPAND_TAC "Lm" THEN REWRITE_TAC[REAL_POW_MUL] THEN
        REWRITE_TAC[ARITH_RULE `(C + 5) * 500 = 500 * (C + 5)`])]; (MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(lb / &K) pow K` THEN CONJ_TAC) THENL [(REWRITE_TAC[REAL_POW_DIV]) THEN
  (SUBGOAL_THEN `&0 < &K pow K` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC]) THEN
  (ASM_SIMP_TAC[REAL_LE_RDIV_EQ]) THEN
  (ABBREV_TAC `N = 500 * (C + 5)`) THEN
  (TRANS_TAC REAL_LE_TRANS `(&2 pow 500 * &J pow (SUC N) * &(SUC N) pow (SUC N)) * lb pow N` THEN
  CONJ_TAC) THENL [(REWRITE_TAC[REAL_ARITH `(a * j * l) * k:real = (a * l * k) * j`;
              REAL_ARITH `(a * j * k) * l:real = (a * l * k) * j`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_POW_LE) THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ARITH_TAC]]); (REWRITE_TAC[real_pow] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&2 pow 500 * (&J * &K) pow K` THEN ASM_SIMP_TAC[REAL_EQ_IMP_LE;
      real_pow; REAL_POW_MUL];
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC])]; (MATCH_MP_TAC RH_CLOCK_UPGRADE_SIZING_POW_LE_EXP THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_ARITH_TAC])]]; ALL_TAC] THEN
  (ASM_REWRITE_TAC[]) THEN
  (SUBGOAL_THEN `&0 < inv c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV]; ALL_TAC]) THEN
  (REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `Lm pow 2` THEN
    ASM_SMT_TAC[REAL_POW_2; REAL_LE_RMUL];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[real_div; REAL_MUL_LID; REAL_INV_INV; REAL_LE_INV2];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC ERH_CLOCK_UPGRADE_SIZING_MARGIN THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `log((&1 + Lm) pow 20)` THEN
    CONJ_TAC THENL
     [SIMP_TAC[LOG_POW; REAL_ARITH `&0 < Lm ==> &0 < &1 + Lm`;
               ASSUME `&0 < Lm`] THEN
      MATCH_MP_TAC(REAL_ARITH `(&2 + cc) / &20 <= x ==> &2 + cc <= &20 * x`) THEN
      ASM_SMT_TAC[LOG_EXP; LOG_MONO_LE_IMP];
      ASM_SMT_TAC[LOG_MONO_LE_IMP; REAL_POW_LT; RH_DIGIT_BIG_R_LOWER]];
    ASM_REAL_ARITH_TAC]));;

let ERH_CLOCK_UPGRADE_EVENTUALLY_SIZE = prove
 (`!(kh:A ring) Q sa C B0.
        erh_digit_prime kh Q /\ 1000000 <= erh_digit_prime_q Q
        ==> rh_primes_scale_large (erh_digit_prime_q Q) sa
              (\s. ?B. erh_clock_upgrade_size kh Q s C B /\ B0 <= B)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[rh_primes_scale_large] THEN
  ABBREV_TAC
   `T0 = &1 + &(erh_digit_prime_q (Q:(A)erh_digit_prime_data)) + &C + &B0 +
         erh_digit_prime_cc Q + inv(erh_digit_prime_c (kh:A ring) Q) +
         exp((&2 + erh_digit_prime_cc Q) / &20) +
         &2 pow 500 * (&(rh_primes_scale_params_j sa) * &(500 * (C + 5) + 1))
                      pow (500 * (C + 5) + 1)` THEN
  MP_TAC(SPEC `exp T0` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `s:rh_scale` THEN STRIP_TAC THEN
  MATCH_MP_TAC ERH_CLOCK_UPGRADE_SIZING_POINT THEN
  EXISTS_TAC `sa:num#real` THEN ASM_SMT_TAC[LOG_EXP; LOG_MONO_LE_IMP;
    REAL_EXP_POS_LT]);;

(* ------------------------------------------------------------------------- *)
(* Clock parameters for a seed scale M within bounds.                        *)
(* ------------------------------------------------------------------------- *)

let ERH_CLOCK_UPGRADE_SIZE_PARAMS = prove
 (`!(kh:A ring) Q sa s C B M.
        rh_primes_scale (erh_digit_prime_q Q) sa s /\
        erh_clock_upgrade_size kh Q s C B /\
        &1000 * &(erh_digit_prime_q Q) <= M /\
        M <= &(rh_primes_scale_m s) pow C
        ==> rh_clock_params
              (rh_clock_upgrade_size_params (erh_digit_prime_q Q) s B M)`,
    ASM_SMT_TAC[erh_clock_upgrade_size; rh_clock_params; rh_clock_upgrade_size_params;
      rh_clock_params_q; rh_clock_params_m; rh_clock_params_big_m; rh_clock_params_big_b;
        RH_PRIMES_SCALE_B_LE_M]);;

let ERH_CLOCK_UPGRADE_SIZE_DEPTH_LE = prove
 (`!(kh:A ring) Q sa s C B M j.
        rh_primes_scale (erh_digit_prime_q Q) sa s /\
        erh_clock_upgrade_size kh Q s C B /\
        j IN rh_digit s /\ ~rh_digit_low s j
        ==> rh_clock_params_r
              (rh_clock_upgrade_size_params (erh_digit_prime_q Q) s B M) *
            rh_clock_params_d
              (rh_clock_upgrade_size_params (erh_digit_prime_q Q) s B M) <= j`,
      REPEAT GEN_TAC THEN
  REWRITE_TAC[erh_clock_upgrade_size; rh_digit_low; rh_primes_scale_n; NOT_LT] THEN
  STRIP_TAC THEN
  REWRITE_TAC[rh_clock_params_r; rh_clock_params_d; rh_clock_upgrade_size_params;
              rh_clock_params_big_b; rh_clock_params_m] THEN
  SUBGOAL_THEN `4 * B EXP 401 <= rh_primes_scale_b s EXP 2` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `(B EXP 500) EXP 2` THEN
    ASM_SIMP_TAC[EXP_MONO_LE; EXP_EXP; ARITH_RULE `500 * 2 = 599 + 401`; EXP_ADD;
      LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
    TRANS_TAC LE_TRANS `B EXP 1` THEN ASM_SMT_TAC[LE_EXP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `2 * (B EXP 400 * 2 * rh_primes_scale_m s * B) <= 2 * j` MP_TAC THENL
   [TRANS_TAC LE_TRANS `rh_primes_scale_m s * rh_primes_scale_b s EXP 2` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC LE_TRANS `rh_primes_scale_m s * (4 * B EXP 401)` THEN
    ASM_SMT_TAC[LE_MULT_LCANCEL];
    REWRITE_TAC[LE_MULT_LCANCEL] THEN ARITH_TAC]);;

let ERH_CLOCK_UPGRADE_SIZE_TOTAL_ERROR = prove
 (`!(kh:A ring) Q sa s C B M j n nw nb.
        erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q Q) sa s /\
        erh_clock_upgrade_size kh Q s C B /\ j IN rh_digit s /\
        nw <= rh_primes_scale_m s EXP C /\
        nb <= rh_clock_params_big_b
                (rh_clock_upgrade_size_params (erh_digit_prime_q Q) s B M) EXP 3
        ==> &nw * &n * &nb *
            rh_clock_params_tol
              (rh_clock_upgrade_size_params (erh_digit_prime_q Q) s B M) <=
            &n * (&1 / rh_digit_big_r s j)`,
      REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_clock_params_tol; rh_clock_upgrade_size_params;
              rh_clock_params_big_b] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_clock_upgrade_size]) THEN
  MP_TAC(SPEC `B:num` RH_CLOCK_UPGRADE_SIZING_CUBE_LE_EXP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `&102 * &B <= &B pow 40` ASSUME_TAC THENL
   [SUBGOAL_THEN `&1000000 <= &B` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&B pow 2` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_POW_2; REAL_LE_RMUL];
      MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&nw * &nb * exp(--(&B pow 40)) <= &1 / rh_digit_big_r s j`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `exp(&B) * exp(&B) * exp(--(&B pow 40))` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL2; REAL_LE_MUL; REAL_EXP_POS_LE; REAL_OF_NUM_POW];
      REWRITE_TAC[GSYM REAL_EXP_ADD] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `exp(--(&100 * &B))` THEN ASM_SMT_TAC[REAL_EXP_MONO_LE; REAL_EXP_NEG; real_div;
        REAL_LE_INV2; REAL_LE_TRANS; REAL_OF_NUM_POW; REAL_EXP_N;
          REAL_POW_LE2; RH_DIGIT_BIG_R_POS; RH_DIGIT_BIG_R_UPPER]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `a * b * c * d = b * (a * c * d)`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POS]);;

let ERH_CLOCK_UPGRADE_SIZE_WIDTH_PACKET = prove
 (`!(kh:A ring) Q sa s C B M j.
        erh_digit_prime kh Q /\ rh_primes_scale (erh_digit_prime_q Q) sa s /\
        erh_clock_upgrade_size kh Q s C B
        ==> &j * erh_digit_prime_c kh Q -
            &(rh_clock_params_d
                (rh_clock_upgrade_size_params (erh_digit_prime_q Q) s B M)) *
              (&(rh_clock_params_r
                   (rh_clock_upgrade_size_params (erh_digit_prime_q Q) s B M)) *
               erh_digit_prime_c kh Q) +
            (&(rh_clock_params_d
                 (rh_clock_upgrade_size_params (erh_digit_prime_q Q) s B M)) +
             &1) * erh_digit_prime_cc Q +
            ((&(rh_clock_params_big_b
                  (rh_clock_upgrade_size_params (erh_digit_prime_q Q) s B M))
                pow 2 +
              rh_clock_job_width_goal
                (rh_clock_upgrade_size_params (erh_digit_prime_q Q) s B M)
                (&(rh_clock_params_r
                     (rh_clock_upgrade_size_params (erh_digit_prime_q Q) s B M)) *
                 erh_digit_prime_c kh Q)) +
             &(rh_clock_params_big_b
                 (rh_clock_upgrade_size_params (erh_digit_prime_q Q) s B M))) <=
            &j * erh_digit_prime_c kh Q - &B`,
  ((REPEAT GEN_TAC THEN REWRITE_TAC[erh_clock_upgrade_size] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `&0 < erh_digit_prime_cc (Q:(A)erh_digit_prime_data)` ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_digit_prime]; ALL_TAC]) THEN
  (REWRITE_TAC[rh_clock_job_width_goal; rh_clock_params_d; rh_clock_params_r;
              rh_clock_upgrade_size_params; rh_clock_params_big_b; rh_clock_params_m;
              GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW]) THEN
  (MP_TAC(SPECL [`erh_digit_prime_q (Q:(A)erh_digit_prime_data)`; `sa:num#real`; `s:rh_scale`]
     RH_PRIMES_SCALE_M_GE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  (SUBGOAL_THEN `&1000000 <= &B /\ &2 <= &(rh_primes_scale_m s)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC]) THEN
  (UNDISCH_TAC `&1 / &B <= erh_digit_prime_c (kh:A ring) Q`) THEN
  (UNDISCH_TAC `erh_digit_prime_cc (Q:(A)erh_digit_prime_data) <= &B`) THEN
  (UNDISCH_TAC `&0 < erh_digit_prime_cc (Q:(A)erh_digit_prime_data)`) THEN
  (SPEC_TAC(`erh_digit_prime_c (kh:A ring) Q`,`c:real`) THEN
  SPEC_TAC(`erh_digit_prime_cc (Q:(A)erh_digit_prime_data)`,`cc:real`) THEN
  SPEC_TAC(`&(rh_primes_scale_m s)`,`y:real`) THEN
  SPEC_TAC(`&B:real`,`x:real`) THEN REPEAT GEN_TAC THEN REPEAT STRIP_TAC)) THEN
  ((SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `x pow 399 <= x pow 400 * c` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `x pow 400 * &1 / x` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      REWRITE_TAC[ARITH_RULE `400 = SUC 399`; real_pow] THEN
      UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `&5 * x pow 200 <= x pow 399 /\ x pow 2 <= x pow 200 /\
                 &3 * x <= x pow 200`
   STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `399 = 199 + 200`; REAL_POW_ADD] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [TRANS_TAC REAL_LE_TRANS `x pow 1` THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ARITH_TAC]];
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ARITH_TAC];
      TRANS_TAC REAL_LE_TRANS `x pow 2` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ARITH_TAC]]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `y * x pow 399 <= y * (x pow 400 * c) /\
                 y * (&5 * x pow 200) <= y * x pow 399 /\
                 y * x pow 2 <= y * x pow 200 /\
                 &1 * x pow 200 <= y * x pow 200 /\
                 (&2 * y * x + &1) * cc <= (&2 * y * x + &1) * x`
   STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL];
    ALL_TAC]) THEN
  (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> not(is_forall(concl th)) &&
     not(can (find_term (fun t -> try fst(dest_const t) = "log" with _ -> false)) (concl th)) &&
     not(can (find_term (fun t -> try fst(dest_const t) = "exp" with _ -> false)) (concl th)) &&
     not(can (find_term (fun t -> try fst(dest_const t) = "erh_digit_prime" with _ -> false)) (concl th)) &&
     not(can (find_term (fun t -> try fst(dest_const t) = "rh_primes_scale" with _ -> false)) (concl th)) &&
     type_of(concl th) = bool_ty &&
     (try fst(dest_const(fst(strip_comb(concl th)))) = "real_le" ||
          fst(dest_const(fst(strip_comb(concl th)))) = "real_lt" with _ -> false)))) THEN
  REAL_ARITH_TAC)));;

let ERH_CLOCK_UPGRADE_SIZE_BITS_LE_EXP = prove
 (`!(kh:A ring) Q s C B.
        erh_clock_upgrade_size kh Q s C B ==> &B pow 3 <= exp(&B)`,
      REPEAT GEN_TAC THEN REWRITE_TAC[erh_clock_upgrade_size] THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_CLOCK_UPGRADE_SIZING_CUBE_LE_EXP THEN ASM_ARITH_TAC);;
