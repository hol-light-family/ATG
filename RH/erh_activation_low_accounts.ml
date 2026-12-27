(* ========================================================================= *)
(* Low sensor accounts (general number field K): envelope allowances, per    *)
(* low signal, for the cost of installing its sensors and for the loss from  *)
(* lowering all its sensors at once (which uses the angular budget); every   *)
(* net tent has a valid cut at half the band lower bound; the entropy error  *)
(* per low signal is at most 1 / B.                                          *)
(*                                                                           *)
(* General version of RH/rh_activation_low_accounts.ml, whose low signals    *)
(* are those of K = Q (integer signals, digit primes q:num).                 *)
(*                                                                           *)
(*   ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_INSTALL        installing         *)
(*   ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_LOWER          lowering           *)
(*   ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_LOW_VALID_CUT  the valid cuts     *)
(*   ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_ENTROPY        the entropy error  *)
(*                                                                           *)
(* Encoding (RH/erh_comparison_low_signal.ml, RH/erh_primes_digit_defs.ml,   *)
(* RH/rh_activation_low_net.ml, RH/rh_activation_low_allowance.ml,           *)
(* RH/rh_angular_defs.ml).                                                   *)
(*  - The number field K is kh:A ring; a digit prime of K is                 *)
(*    Q:(A)erh_digit_prime_data (its validity erh_digit_prime kh Q is not    *)
(*    needed, see below); its number q is erh_digit_prime_q Q.               *)
(*  - A low signal for Q is a:(A)erh_low with erh_low kh Q Es a (Es the      *)
(*    label set). The statements use the cardinality of its band,            *)
(*    &(rh_primes_band_card (erh_low_big_s a)), and erh_low_v a,             *)
(*    erh_low_s a, erh_low_h a, erh_low_charge Q a, erh_low_budget a; the    *)
(*    support function of its cell at P is                                   *)
(*    rh_pl_fun (rh_cell_support (erh_low_cell a)) P.                        *)
(*  - A resolution is eta_r with rh_activation_low_sensors_resolution        *)
(*    eta_r; that it is tuned is rh_activation_low_sensors_resolution_tuned  *)
(*    eta_r L B b, here with L = log(&(erh_digit_prime_q Q)); its index set  *)
(*    and its tents for a are                                                *)
(*    rh_activation_low_sensors_resolution_index eta_r (erh_low_big_s a) and *)
(*    rh_activation_low_sensors_resolution_tent eta_r (erh_low_v a) j (for   *)
(*    j IN that set); the tents are used through rh_activation_tent_w,       *)
(*    rh_activation_tent_valid_cut, rh_activation_tent_lower (all            *)
(*    independent of K).                                                     *)
(*  - Integrability of g and its radial integral are rh_radial_integrable g  *)
(*    and rh_radial_integral g; the first coordinate of P is P$1; the sum    *)
(*    of the entropy bound is the sum over the index set.                    *)
(* The hypothesis erh_digit_prime kh Q is not needed (as for K = Q):         *)
(* log(&(erh_digit_prime_q Q)) is the log length of the fundamental band of  *)
(* a, which is nonnegative. The lemmas ERH_ACTIVATION_LOW_ACCOUNTS_ALLOWANCE *)
(* and ERH_ACTIVATION_LOW_ACCOUNTS_DOUBLE are internal; the lemmas on cells  *)
(* and supports, which do not depend on K, are those of                      *)
(* RH/rh_activation_low_accounts.ml.                                         *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_low_allowance.ml";;
needs "RH/erh_comparison_low_signal.ml";;
needs "RH/rh_angular_width.ml";;
needs "RH/rh_activation_low_accounts.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Installation cost, valid cuts, lowering, entropy.                         *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_LOW_ACCOUNTS_ALLOWANCE = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) (Es:idx->bool) eta_r (a:(A)erh_low) u B.
        rh_activation_low_sensors_resolution eta_r /\ erh_low kh Q Es a /\
        &0 <= u /\ &(rh_primes_band_card (erh_low_big_s a)) <= B
        ==> ?g:real^2->real.
              (!P. &0 <= g P) /\ rh_radial_integrable g /\
              rh_radial_integral g <=
                (log(&(erh_digit_prime_q Q)) + B * &8 * eta_r) *
                rh_angular_integral
                  (\P. max (u * P$1 -
                            rh_pl_fun (rh_cell_support (erh_low_cell a)) P) (&0)) /\
              (!j P. j IN rh_activation_low_sensors_resolution_index eta_r
                            (erh_low_big_s a) /\
                     &0 <= rh_activation_tent_w
                             (rh_activation_low_sensors_resolution_tent eta_r
                                (erh_low_v a) j) (P$1)
                     ==> u * P$1 - rh_pl_fun (rh_cell_support (erh_low_cell a)) P
                         <= g P)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_low] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`eta_r:real`; `erh_low_big_s (a:(A)erh_low)`; `erh_low_v (a:(A)erh_low)`;
    `\P:real^2. max (u * P$1 - rh_pl_fun (rh_cell_support (erh_low_cell (a:(A)erh_low))) P) (&0)`]
    RH_ACTIVATION_LOW_SENSORS_RESOLUTION_WIDEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_ACTIVATION_LOW_ACCOUNTS_EXCESS_CONTINUOUS; CONTINUOUS_MAP_EQ_LIFT;
       SUBTOPOLOGY_UNIV; CONTINUOUS_MAP_EUCLIDEAN];
      ASM_SMT_TAC[VECTOR_MUL_COMPONENT; RH_CELL_HOMOG_SUPPORT; rh_pl_homog; REAL_MAX_LMUL_POS];
      REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`erh_low_cell (a:(A)erh_low)`; `x:real^2`] RH_CELL_SUPPORT_NONNEG_APPLY) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`u:real`; `--((x:real^2)$1)`] REAL_LE_MUL) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real^2->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g:real^2->real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `rh_primes_band_log_length (erh_low_big_s (a:(A)erh_low)) = log(&(erh_digit_prime_q (Q:(A)erh_digit_prime_data)))`
    SUBST1_TAC THENL [ASM_SMT_TAC[rh_primes_band_fundamental]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[RH_ACTIVATION_LOW_ACCOUNTS_MASS_NONNEG] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> l + x <= l + y`) THEN
    ASM_SMT_TAC[REAL_LE_RMUL; rh_activation_low_sensors_resolution];
    ASM_SMT_TAC[]]);;

let ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_INSTALL = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data)
    (Es:idx->bool) (eta_r:real) (a:(A)erh_low) (B:real) (b:real).
        rh_activation_low_sensors_resolution eta_r /\ erh_low kh Q Es a /\
        rh_activation_low_sensors_resolution_tuned eta_r
          (log(&(erh_digit_prime_q Q))) B b /\
        &(rh_primes_band_card (erh_low_big_s a)) <= B /\ erh_low_v a <= B
        ==> ?g:real^2->real.
              (!P. &0 <= g P) /\ rh_radial_integrable g /\
              rh_radial_integral g <= erh_low_charge Q a + &1 / B /\
              (!j P. j IN rh_activation_low_sensors_resolution_index eta_r
                            (erh_low_big_s a)
                     ==> rh_activation_tent_w
                           (rh_activation_low_sensors_resolution_tent eta_r
                              (erh_low_v a) j) (P$1) <=
                         rh_pl_fun (rh_cell_support (erh_low_cell a)) P + g P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < eta_r /\ eta_r <= &1 / &16` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_activation_low_sensors_resolution]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_low]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [rh_activation_low_sensors_resolution_tuned]) THEN
  SUBGOAL_THEN `&0 <= log(&(erh_digit_prime_q (Q:(A)erh_digit_prime_data)))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_band_fundamental; RH_ACTIVATION_LOW_ACCOUNTS_LENGTH_NONNEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `Es:idx->bool`; `eta_r:real`; `a:(A)erh_low`;
                 `(&1 + &4 * eta_r) * erh_low_v (a:(A)erh_low)`; `B:real`]
    ERH_ACTIVATION_LOW_ACCOUNTS_ALLOWANCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real^2->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g:real^2->real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_CASES_TAC `rh_activation_tent_w
       (rh_activation_low_sensors_resolution_tent eta_r (erh_low_v (a:(A)erh_low)) j)
       ((P:real^2)$1) <= &0`
    THENL
     [ASM_SMT_TAC[RH_CELL_SUPPORT_NONNEG_APPLY];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`eta_r:real`; `erh_low_v (a:(A)erh_low)`; `j:idx`; `(P:real^2)$1`]
      RH_ACTIVATION_LOW_SENSORS_RESOLUTION_CEILING) THEN
    ASM_SMT_TAC[]] THEN
  TRANS_TAC REAL_LE_TRANS `(log(&(erh_digit_prime_q (Q:(A)erh_digit_prime_data))) + B * &8 * eta_r)
    * rh_angular_integral (\P:real^2. max (((&1 + &4 * eta_r) * erh_low_v (a:(A)erh_low)) * P$1 -
    rh_pl_fun (rh_cell_support (erh_low_cell (a:(A)erh_low))) P) (&0))` THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ma = rh_angular_integral
                  (\P:real^2. max (erh_low_v (a:(A)erh_low) * P$1 -
                            rh_pl_fun (rh_cell_support (erh_low_cell (a:(A)erh_low))) P) (&0))` THEN
  SUBGOAL_THEN
   `rh_angular_integral
      (\P:real^2. max (((&1 + &4 * eta_r) * erh_low_v (a:(A)erh_low)) * P$1 -
                rh_pl_fun (rh_cell_support (erh_low_cell (a:(A)erh_low))) P) (&0)) <=
    ma + &4 * eta_r * B`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rh_cell_support (erh_low_cell (a:(A)erh_low))`; `erh_low_v (a:(A)erh_low)`;
                   `&4 * eta_r * erh_low_v (a:(A)erh_low)`] RH_ACTIVATION_LOW_ACCOUNTS_MASS_ADD) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_ARITH `(&1 + &4 * eta_r) * v = v + &4 * eta_r * v`] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= m + y ==> x <= m + z`) THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ma /\ ma <= B` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ma" THEN REWRITE_TAC[RH_ACTIVATION_LOW_ACCOUNTS_MASS_NONNEG] THEN
    TRANS_TAC REAL_LE_TRANS `erh_low_v (a:(A)erh_low)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_ACTIVATION_LOW_ACCOUNTS_MASS_LE THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; RH_CELL_SUPPORT_NONNEG_APPLY];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[erh_low_charge] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(log(&(erh_digit_prime_q (Q:(A)erh_digit_prime_data))) + B * &8 * eta_r) * (ma + &4 * eta_r * B)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(B * &8 * eta_r) * ma <= (B * &8 * eta_r) * B` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  UNDISCH_TAC `(log(&(erh_digit_prime_q (Q:(A)erh_digit_prime_data))) + B * &8 * eta_r) * &4 * eta_r * B + (B * &8 * eta_r) * B <= &1 / B` THEN
  REAL_ARITH_TAC);;

let ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_LOW_VALID_CUT = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data)
    (Es:idx->bool) (eta_r:real) (a:(A)erh_low) j.
        rh_activation_low_sensors_resolution eta_r /\ erh_low kh Q Es a /\
        j IN rh_activation_low_sensors_resolution_index eta_r (erh_low_big_s a)
        ==> rh_activation_tent_valid_cut
              (rh_activation_low_sensors_resolution_tent eta_r (erh_low_v a) j)
              (erh_low_s a / &2)`,
  ASM_SMT_TAC[erh_low; RH_ACTIVATION_LOW_SENSORS_RESOLUTION_VALID_CUT]);;

let ERH_ACTIVATION_LOW_ACCOUNTS_DOUBLE = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) (Es:idx->bool) eta_r (a:(A)erh_low) j P.
        rh_activation_low_sensors_resolution eta_r /\ erh_low kh Q Es a /\
        j IN rh_activation_low_sensors_resolution_index eta_r (erh_low_big_s a) /\
        rh_pl_fun (rh_cell_support (erh_low_cell a)) P <
        rh_activation_tent_w
          (rh_activation_low_sensors_resolution_tent eta_r (erh_low_v a) j) (P$1)
        ==> erh_low_s a * erh_low_v a <=
            &4 * (&2 * erh_low_v a * P$1 -
                  rh_pl_fun (rh_cell_support (erh_low_cell a)) P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `erh_low (kh:A ring) (Q:(A)erh_digit_prime_data) Es a`) THEN REWRITE_TAC[erh_low] THEN STRIP_TAC THEN
  SUBGOAL_THEN `erh_low_s (a:(A)erh_low) / &2 < (P:real^2)$1` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_TENT_VALID_CUT_NONPOS; RH_ACTIVATION_LOW_SENSORS_RESOLUTION_TENT;
     ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_LOW_VALID_CUT; RH_CELL_SUPPORT_NONNEG_APPLY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`eta_r:real`; `erh_low_v (a:(A)erh_low)`; `j:idx`; `(P:real^2)$1`]
    RH_ACTIVATION_LOW_SENSORS_RESOLUTION_CEILING) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `((&1 + &4 * eta_r) * erh_low_v (a:(A)erh_low)) * (P:real^2)$1 <=
                (&3 / &2 * erh_low_v (a:(A)erh_low)) * P$1` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; RH_ACTIVATION_LOW_SENSORS_RESOLUTION_FACTOR_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `erh_low_v (a:(A)erh_low) * (erh_low_s (a:(A)erh_low) / &2) <= erh_low_v (a:(A)erh_low) * (P:real^2)$1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_LOWER = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data)
    (Es:idx->bool) (eta_r:real) (a:(A)erh_low) (B:real) (b:real)
    (alpha:real).
        rh_activation_low_sensors_resolution eta_r /\ erh_low kh Q Es a /\
        rh_activation_low_sensors_resolution_tuned eta_r
          (log(&(erh_digit_prime_q Q))) B b /\
        &(rh_primes_band_card (erh_low_big_s a)) <= B /\ &0 <= alpha
        ==> ?g:real^2->real.
              (!P. &0 <= g P) /\ rh_radial_integrable g /\
              rh_radial_integral g <= alpha * b pow 2 * erh_low_budget a /\
              (!j P. j IN rh_activation_low_sensors_resolution_index eta_r
                            (erh_low_big_s a)
                     ==> rh_activation_tent_w
                           (rh_activation_low_sensors_resolution_tent eta_r
                              (erh_low_v a) j) (P$1) <=
                         max (rh_pl_fun (rh_cell_support (erh_low_cell a)) P)
                             (rh_activation_tent_w
                                (rh_activation_tent_lower
                                   (rh_activation_low_sensors_resolution_tent
                                      eta_r (erh_low_v a) j)
                                   (alpha * (erh_low_h a + &3 * b)))
                                (P$1)) +
                         g P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < eta_r /\ eta_r <= &1 / &16` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_activation_low_sensors_resolution]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_low]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [rh_activation_low_sensors_resolution_tuned]) THEN
  SUBGOAL_THEN `&0 <= log(&(erh_digit_prime_q (Q:(A)erh_digit_prime_data)))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_band_fundamental; RH_ACTIVATION_LOW_ACCOUNTS_LENGTH_NONNEG];
    ALL_TAC] THEN
  ABBREV_TAC `dl = alpha * (erh_low_h (a:(A)erh_low) + &3 * b)` THEN
  ABBREV_TAC `w = dl * &4 / (erh_low_s (a:(A)erh_low) * erh_low_v (a:(A)erh_low))` THEN
  SUBGOAL_THEN `&0 <= dl /\ &0 <= w` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kh:A ring`; `Q:(A)erh_digit_prime_data`; `Es:idx->bool`; `eta_r:real`; `a:(A)erh_low`;
                 `&2 * erh_low_v (a:(A)erh_low)`; `B:real`]
    ERH_ACTIVATION_LOW_ACCOUNTS_ALLOWANCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:real^2->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\P:real^2. w * f P` THEN
  ASM_SIMP_TAC[REAL_LE_MUL; RH_ACTIVATION_LOW_ACCOUNTS_RADIAL_CMUL] THEN
  CONJ_TAC THENL
   [ABBREV_TAC `M2 = rh_angular_integral
       (\P:real^2. max ((&2 * erh_low_v (a:(A)erh_low)) * P$1 -
                       rh_pl_fun (rh_cell_support (erh_low_cell (a:(A)erh_low))) P) (&0))` THEN
    ABBREV_TAC `L = log(&(erh_digit_prime_q (Q:(A)erh_digit_prime_data))) + B * &8 * eta_r` THEN
    SUBGOAL_THEN `&0 <= M2 /\ &0 <= L` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "M2" THEN EXPAND_TAC "L" THEN
      ASM_SMT_TAC[RH_ACTIVATION_LOW_ACCOUNTS_MASS_NONNEG; REAL_LE_MUL];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `w * (L * M2)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `erh_low_h (a:(A)erh_low) + &3 * b <= &3 * b * (&1 + erh_low_h (a:(A)erh_low))`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`erh_low_h (a:(A)erh_low)`; `&3 * b - &1`] REAL_LE_MUL) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `w <= (alpha * (&3 * b * (&1 + erh_low_h (a:(A)erh_low)))) * &4 /
                       (erh_low_s (a:(A)erh_low) * erh_low_v (a:(A)erh_low))` ASSUME_TAC THENL
     [ASM_SMT_TAC[real_div; REAL_LE_LMUL; REAL_LE_MUL; REAL_LE_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `rh_angular_integral
       (\P:real^2. max (&2 * erh_low_v (a:(A)erh_low) * P$1 -
                       rh_pl_fun (rh_cell_support (erh_low_cell (a:(A)erh_low))) P) (&0)) = M2`
    ASSUME_TAC THENL
     [EXPAND_TAC "M2" THEN REWRITE_TAC[REAL_MUL_ASSOC]; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `((alpha * (&3 * b * (&1 + erh_low_h (a:(A)erh_low)))) * &4 / (erh_low_s
      (a:(A)erh_low) * erh_low_v (a:(A)erh_low))) * (L * M2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `((alpha * (&3 * b * (&1 + erh_low_h (a:(A)erh_low)))) * &4 /
                  (erh_low_s (a:(A)erh_low) * erh_low_v (a:(A)erh_low))) * (L * M2) =
                  alpha * b * (L * &12) * erh_low_budget (a:(A)erh_low)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[erh_low_budget] THEN
      UNDISCH_TAC `&0 < erh_low_s (a:(A)erh_low)` THEN UNDISCH_TAC `&0 < erh_low_v (a:(A)erh_low)` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SMT_TAC[ERH_LOW_BUDGET_NONNEG; REAL_POW_2; REAL_MUL_ASSOC; REAL_LE_LMUL; REAL_LE_RMUL];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= w * (f:real^2->real) P` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `rh_pl_fun (rh_cell_support (erh_low_cell (a:(A)erh_low))) P <
                 rh_activation_tent_w
                   (rh_activation_low_sensors_resolution_tent eta_r (erh_low_v (a:(A)erh_low)) j)
                   ((P:real^2)$1)` THENL
   [ALL_TAC;
    MATCH_MP_TAC(REAL_ARITH `w <= s /\ &0 <= g ==> w <= max s l + g`) THEN
    ASM_REAL_ARITH_TAC] THEN
  MP_TAC(SPEC_ALL ERH_ACTIVATION_LOW_ACCOUNTS_DOUBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`erh_low_cell (a:(A)erh_low)`; `P:real^2`] RH_CELL_SUPPORT_NONNEG_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:idx`; `P:real^2`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ASM_SIMP_TAC[RH_ACTIVATION_TENT_W_LOWER; RH_ACTIVATION_LOW_SENSORS_RESOLUTION_TENT;
    REAL_ARITH `&0 <= d ==> max d (&0) = d`] THEN
  SUBGOAL_THEN `dl <= w * (f:real^2->real) P` MP_TAC THENL
   [SUBGOAL_THEN `&1 <= (&4 * (f:real^2->real) P) / (erh_low_s (a:(A)erh_low) * erh_low_v
      (a:(A)erh_low))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_MUL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `w * (f:real^2->real) P =
                  dl * ((&4 * f P) / (erh_low_s (a:(A)erh_low) * erh_low_v (a:(A)erh_low)))` SUBST1_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

let ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_ENTROPY = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data)
    (Es:idx->bool) (eta_r:real) (a:(A)erh_low) (B:real) (b:real).
        rh_activation_low_sensors_resolution eta_r /\ erh_low kh Q Es a /\
        rh_activation_low_sensors_resolution_tuned eta_r
          (log(&(erh_digit_prime_q Q))) B b /\
        &(rh_primes_band_card (erh_low_big_s a)) <= B /\ inv(erh_low_s a) <= B
        ==> &4 * sum (rh_activation_low_sensors_resolution_index eta_r
                        (erh_low_big_s a))
                     (\j. exp(--(&3 * b)) / (erh_low_s a / &2)) <= &1 / B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_low] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [rh_activation_low_sensors_resolution_tuned]) THEN
  MP_TAC(ISPECL [`eta_r:real`; `erh_low_big_s (a:(A)erh_low)`]
    RH_ACTIVATION_LOW_SENSORS_RESOLUTION_INDEX_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `rh_primes_band_log_length (erh_low_big_s (a:(A)erh_low)) = log(&(erh_digit_prime_q (Q:(A)erh_digit_prime_data)))`
  SUBST1_TAC THENL [ASM_MESON_TAC[rh_primes_band_fundamental]; ALL_TAC] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[SUM_CONST; RH_ACTIVATION_LOW_SENSORS_RESOLUTION_FINITE_INDEX] THEN
  ABBREV_TAC `N = &(CARD (rh_activation_low_sensors_resolution_index eta_r
                            (erh_low_big_s (a:(A)erh_low))))` THEN
  ABBREV_TAC `e = exp (--(&3 * b))` THEN
  SUBGOAL_THEN `e / (erh_low_s (a:(A)erh_low) / &2) = &2 * e * inv(erh_low_s (a:(A)erh_low))`
    SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < erh_low_s (a:(A)erh_low)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `N * (&2 * e * inv(erh_low_s (a:(A)erh_low))) <=
                (log(&(erh_digit_prime_q (Q:(A)erh_digit_prime_data))) / eta_r pow 2 + B) * (&2 * e * B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL2; REAL_LE_MUL; REAL_LE_INV_EQ; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;
