(* ========================================================================= *)
(* The low signals shared by the jobs. Bit decomposition of the localized    *)
(* entries (RH/rh_clock_bits_expansion.ml), the pad tensor extension (one    *)
(* residue label per entry, lane, bit and chunk, read off at the             *)
(* destination), and the preparation of the low signals beta^r bit + pad     *)
(* with their angular budget (the overlap bound: at most two entries have    *)
(* small support in any direction), cover property                           *)
(* (RH/rh_clock_bits_chunks.ml), price and widths.                           *)
(*                                                                           *)
(* Encoding (K = Q): RH_CLOCK_BITS_THM (bit preparations exist) is stated    *)
(* under the binders (hty:H->bool) (lty:L->bool): for all phantom cold       *)
(* price types H and L (the universe sets hty, lty of the predicate          *)
(* rh_clock_bits of RH/rh_clock_bits_statement.ml); no constant names its    *)
(* statement. The lemmas RH_CLOCK_BITS_RESULT_... are auxiliary; the pad     *)
(* view is built on idx codes of the residues.                               *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_bits_statement.ml";;
needs "RH/rh_clock_bits_chunks.ml";;
needs "RH/rh_clock_bits_expansion.ml";;
needs "RH/rh_comparison_low_budget.ml";;
needs "RH/rh_comparison_charge.ml";;
needs "RH/rh_label_centered_price.ml";;
needs "RH/rh_price_geometry_width.ml";;
needs "RH/rh_primes_band_ops.ml";;
needs "RH/rh_primes_digit_residue.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: parameter bounds, decoding of residue labels, sums over *)
(* pair codes, the pad tensor views and their prices, and the budget         *)
(* estimate.                                                                 *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_BITS_RESULT_BASIC = prove
 (`!q p. rh_digit_prime q /\ rh_clock_params p /\ q = rh_clock_params_q p /\
         rh_digit_prime_c q <= &(rh_clock_params_big_b p)
         ==> &0 < rh_clock_params_v p /\
             &2 * rh_clock_params_v p <= rh_clock_params_z p /\
             1 <= rh_clock_params_r p /\
             &(rh_clock_params_r p) * rh_digit_prime_c q <=
             &(rh_clock_params_big_b p) pow 402 /\
             &0 <= &(rh_clock_params_big_b p) pow 2 +
                   &(rh_clock_params_r p) * rh_digit_prime_c q /\
             &(rh_clock_params_big_b p) pow 2 +
             &(rh_clock_params_r p) * rh_digit_prime_c q <=
             &(rh_clock_params_big_b p) pow 403`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_BITS_PARAMS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_DIGIT_PRIME_C_POS) THEN
  ABBREV_TAC `b = &(rh_clock_params_big_b p):real` THEN
  ABBREV_TAC `mm = &(rh_clock_params_m p) * rh_clock_params_big_m p` THEN
  SUBGOAL_THEN `&1000 <= mm` ASSUME_TAC THENL
   [EXPAND_TAC "mm" THEN
    MATCH_MP_TAC(REAL_ARITH `&1 * &1000 <= x ==> &1000 <= x`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_clock_params_v; rh_clock_params_z; rh_clock_params_r;
    GSYM REAL_OF_NUM_POW] THEN
  SUBGOAL_THEN `&1 <= b pow 400` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `b pow 400 * rh_digit_prime_c q <= b pow 401` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(NUM_REDUCE_CONV `400 + 1`); REAL_POW_ADD; REAL_POW_1] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `b pow 401 <= b pow 402 /\ b pow 2 <= b pow 402 /\
                &2 * b pow 402 <= b pow 403` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_POW_MONO THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ARITH_TAC]) THEN
    REWRITE_TAC[GSYM(NUM_REDUCE_CONV `1 + 402`); REAL_POW_ADD; REAL_POW_1] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < mm pow 40 /\ &2 * mm pow 40 <= mm pow 60`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM(NUM_REDUCE_CONV `20 + 40`); REAL_POW_ADD] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `mm pow 1` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ARITH_TAC];
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SMT_TAC[EXP_EQ_0; REAL_POW_LE; REAL_LE_MUL]);;

let RH_CLOCK_BITS_RESULT_DEC = prove
 (`!q y. y IN ixnums q ==> (@r. y = Ixn r) < q /\ Ixn (@r. y = Ixn r) = y`,
  ASM_SMT_TAC[TR_BASIC_IN_IXNUMS]);;

let RH_CLOCK_BITS_RESULT_REM = prove
 (`!q r b d. 1 <= r /\ d < q ==> (&q pow r * b + &d) rem &q = &d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `r = SUC(r - 1)` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_POW; GSYM INT_MUL_ASSOC; INT_REM_MUL_ADD] THEN
  MATCH_MP_TAC INT_REM_LT THEN ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT]);;

let RH_CLOCK_BITS_RESULT_SUM_IXPROD = prove
 (`!X Y (f:idx->real).
        FINITE X /\ FINITE Y
        ==> sum (ixprod X Y) f = sum X (\x. sum Y (\y. f (ixpair x y)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXPROD_IMAGE; SUM_IMAGE; FORALL_PAIR_THM;
    TR_BASIC_IXPAIR; CROSS; SUM_SUM_PRODUCT] THEN
  MATCH_MP_TAC SUM_EQ THEN ASM_SMT_TAC[FORALL_PAIR_THM; o_THM]);;

let RH_CLOCK_BITS_RESULT_PI_COPIES = prove
 (`!(J:idx->bool) D (S:idx->real^2->bool).
        FINITE J /\ (!k. k IN J ==> FINITE (S k))
        ==> rh_view_carrier (rh_view_pi J (\k. rh_view_copies D (S k) (\y. y))) =
            ixpi J (\k. D) /\
            !s x y. rh_view_rel (rh_view_pi J (\k. rh_view_copies D (S k) (\y. y)))
                      s x y <=>
                    x IN ixpi J (\k. D) /\ y IN ixpi J (\k. D) /\
                    !k. k IN J /\ s IN S k ==> ixapp J x k = ixapp J y k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_REL_PI] THEN
  SUBGOAL_THEN `ixpi J (\k. rh_view_carrier (rh_view_copies D ((S:idx->real^2->bool) k) (\y:idx. y))) =
                ixpi J (\k:idx. D)` SUBST1_TAC THENL
   [MATCH_MP_TAC TR_BASIC_IXPI_EQ THEN ASM_SIMP_TAC[RH_VIEW_REL_COPIES];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_VIEW_REL_COPIES; TR_BASIC_IXAPP_IN_IXPI]);;

let RH_CLOCK_BITS_RESULT_PRICE_PI = prove
 (`!(k:A ring) P (J:idx->bool) D (S:idx->real^2->bool).
        rh_cold_price k P /\ FINITE J /\ FINITE D /\ ~(D = {}) /\
        (!i. i IN J ==> FINITE (S i))
        ==> rh_price_center k P
              (rh_view_pi J (\i. rh_view_copies D (S i) (\y. y))) =
            sum J (\i. tr_tensor_flat_width (vec 0 INSERT S i) *
                       lib_rlog (&(CARD D)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_cold_price]) THEN
  SUBGOAL_THEN `rh_flex_price (k:A ring) (rh_triv_av k) (P:plane_price)` ASSUME_TAC THENL
   [UNDISCH_TAC `rh_price (k:A ring) tr_tensor_flat_width (rh_triv_av k) (P:plane_price)` THEN
    SIMP_TAC[rh_price];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRICE_CENTER_PI; RH_VIEW_REL_COPIES; RH_PRICE_CENTER_COPIES]);;

let RH_CLOCK_BITS_RESULT_IX_IN = prove
 (`!Xs n Bs p a j b i.
        a IN Xs /\ j < n /\ b IN Bs /\ i < rh_clock_params_big_b p
        ==> rh_clock_bits_ix a j b i IN rh_clock_bits_idx Xs n Bs p`,
  ASM_SMT_TAC[rh_clock_bits_idx; rh_clock_bits_ix; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IN_IXNUMS]);;

let RH_CLOCK_BITS_RESULT_IN_IX = prove
 (`!Xs n Bs p k.
        k IN rh_clock_bits_idx Xs n Bs p
        ==> ?a j b i. a IN Xs /\ j < n /\ b IN Bs /\
                      i < rh_clock_params_big_b p /\
                      k = rh_clock_bits_ix a j b i`,
  ASM_SMT_TAC[rh_clock_bits_idx; rh_clock_bits_ix; TR_BASIC_IN_IXPROD; TR_BASIC_IN_IXNUMS]);;

let RH_CLOCK_BITS_RESULT_LE_EXP_SQ = prove
 (`!b. &1 <= b ==> b <= exp(b pow 2)`,
  ASM_SMT_TAC[REAL_EXP_LE_X; REAL_POW_MONO]);;

let RH_CLOCK_BITS_RESULT_EXP_SUM = prove
 (`!b t h1 h2. &2 <= b /\ &0 <= t /\ h1 <= b /\ h2 <= b
               ==> exp(t + h1) + exp(h2) <= exp(b pow 2 + t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 * exp b <= exp(b pow 2)` ASSUME_TAC THENL
   [SUBGOAL_THEN `b pow 2 = (b pow 2 - b) + b` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_ADD] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 + (b pow 2 - b)` THEN REWRITE_TAC[REAL_EXP_LE_X] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&2 * b <= b pow 2 /\ &2 <= b ==> &2 <= &1 + (b pow 2 - b)`) THEN
    ASM_SMT_TAC[REAL_POW_2; REAL_LE_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= exp t` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_LE_X]; ALL_TAC] THEN
  SUBGOAL_THEN `exp h1 <= exp b /\ exp h2 <= exp b /\ &0 < exp b`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_EXP_MONO_LE; REAL_EXP_POS_LT]; ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_ADD] THEN
  TRANS_TAC REAL_LE_TRANS `exp t * &2 * exp b` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= t * e /\ y <= t * e ==> x + y <= t * &2 * e`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `exp b` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `&1 * e <= t * e ==> e <= t * e`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ASM_SMT_TAC[REAL_LE_LMUL]]);;

let RH_CLOCK_BITS_RESULT_EXP_LE = prove
 (`!x m n. 1 <= x /\ m <= n ==> x EXP m <= x EXP n`,
  ASM_SMT_TAC[LE_EXP]);;

let RH_CLOCK_BITS_RESULT_NUM_BOUNDS = prove
 (`!B u m C nx n nb.
        2 <= B /\ B EXP 500 <= u /\ u <= m /\ nx <= m EXP C /\ nb <= B EXP 3
        ==> (1 + B EXP 403) * B EXP 3 <= u /\
            nb * B * 4 * u EXP 2 <= u EXP 10 /\
            nx * (n * (nb * B)) <= n * m EXP (100 * (C + 1)) /\
            m * B EXP 3 * u <= m EXP (100 * (C + 1)) /\
            1 <= m EXP (100 * (C + 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `B <= B EXP 500` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
    MATCH_MP_TAC RH_CLOCK_BITS_RESULT_EXP_LE THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(1 + B EXP 403) * B EXP 3 <= B EXP 500` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `(B EXP 403 + B EXP 403) * B EXP 3` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[LE_MULT2; EXP_EQ_0];
      ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `x + x = 2 * x`; GSYM MULT_ASSOC; GSYM EXP_ADD] THEN
    TRANS_TAC LE_TRANS `B * B EXP (403 + 3)` THEN ASM_SMT_TAC[LE_MULT2; EXP;
      RH_CLOCK_BITS_RESULT_EXP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `nb * B * 4 <= u EXP 8` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `B EXP 3 * B * B EXP 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LE_MULT2 THEN ASM_SIMP_TAC[LE_REFL; ARITH_RULE `4 = 2 EXP 2`; EXP_MONO_LE_IMP];
      ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `B EXP 3 * B * B EXP 2 = B EXP 6`] THEN
    TRANS_TAC LE_TRANS `B EXP 500` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RH_CLOCK_BITS_RESULT_EXP_LE THEN ASM_ARITH_TAC;
      TRANS_TAC LE_TRANS `u EXP 1` THEN
      ASM_SMT_TAC[RH_CLOCK_BITS_RESULT_EXP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= m EXP (100 * (C + 1)) /\
                m EXP 5 <= m EXP (100 * (C + 1)) /\
                m EXP (C + 4) <= m EXP (100 * (C + 1))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_EQ_0; RH_CLOCK_BITS_RESULT_EXP_LE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    TRANS_TAC LE_TRANS `u EXP 8 * u EXP 2` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `nb * B * 4 * u EXP 2 = (nb * B * 4) * u EXP 2` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[LE_REFL];
      REWRITE_TAC[GSYM EXP_ADD; ARITH; LE_REFL]];
    TRANS_TAC LE_TRANS `n * m EXP (C + 4)` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(nx:num) * n * nb * B = n * (nx * nb * B)` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL; EXP_ADD; ARITH_RULE `4 = 3 + 1`; EXP_1] THEN
      ASM_SMT_TAC[LE_MULT2; LE_TRANS; EXP_MONO_LE_IMP];
      MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[LE_REFL]];
    TRANS_TAC LE_TRANS `m EXP 5` THEN ASM_REWRITE_TAC[ARITH_RULE `5 = 1 + 3 + 1`; EXP_ADD;
      EXP_1] THEN
    ASM_SMT_TAC[LE_MULT2; EXP_MONO_LE_IMP]]);;

let RH_CLOCK_BITS_RESULT_BUDGET = prove
 (`!q Es Xs Y (L:idx->rh_low) (U:idx->real^2->bool) vv cZ C0.
        FINITE Xs /\ FINITE Y /\
        (!a y. a IN Xs /\ y IN Y ==> rh_low q Es (L (ixpair a y))) /\
        (!a y. a IN Xs /\ y IN Y
               ==> rh_low_v (L (ixpair a y)) = vv /\
                   rh_low_cell (L (ixpair a y)) = U a) /\
        &0 <= vv /\ &2 * vv <= cZ /\
        (!P:real^2. ?t. t SUBSET Xs /\ CARD t <= 2 /\
                 !a. a IN Xs /\ ~(a IN t)
                     ==> cZ * norm P <= rh_pl_fun (rh_cell_support (U a)) P) /\
        &0 <= C0 /\
        (!a y. a IN Xs /\ y IN Y
               ==> (&1 + rh_low_h (L (ixpair a y))) / rh_low_s (L (ixpair a y))
                   <= C0)
        ==> sum (ixprod Xs Y) (\k. rh_low_budget (L k)) <=
            &(CARD Y) * (&2 * (C0 * &2))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_BITS_RESULT_SUM_IXPROD] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_BOUND THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_LOW_SUM_BUDGET_LE THEN MAP_EVERY EXISTS_TAC [`q:num`; `Es:idx->bool`] THEN
  ASM_SIMP_TAC[] THEN
  X_GEN_TAC `P:real^2` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t:idx->bool` STRIP_ASSUME_TAC o SPEC `P:real^2`) THEN
  EXISTS_TAC `t:idx->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:idx` THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `cZ * norm(P:real^2)` THEN
  ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL; NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The index set of the lows is the set of the tuple codes; the residue of a *)
(* low signal beta^r bit + pad determines the pad label; a combination       *)
(* c * x + y of two signals that hold on a cell holds on it.                 *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_BITS_RESULT_FORALL_IX = prove
 (`!Xs n Bs p P.
        (!k. k IN rh_clock_bits_idx Xs n Bs p ==> P k) <=>
        (!a j b i. a IN Xs /\ j < n /\ b IN Bs /\ i < rh_clock_params_big_b p
                   ==> P (rh_clock_bits_ix a j b i))`,
  MESON_TAC[RH_CLOCK_BITS_RESULT_IX_IN; RH_CLOCK_BITS_RESULT_IN_IX]);;

let RH_CLOCK_BITS_RESULT_RES_EQ = prove
 (`!q r b1 b2 y1 y2.
        1 <= r /\ y1 IN ixnums q /\ y2 IN ixnums q
        ==> (rh_digit_prime_res q
               (rh_digit_prime_beta q r * b1 + &(@d. y1 = Ixn d)) =
             rh_digit_prime_res q
               (rh_digit_prime_beta q r * b2 + &(@d. y2 = Ixn d)) <=>
             y1 = y2)`,
  ASM_SMT_TAC[rh_digit_prime_res; rh_digit_prime_beta; RH_CLOCK_BITS_RESULT_REM;
    RH_CLOCK_BITS_RESULT_DEC]);;

let RH_CLOCK_BITS_RESULT_HOLDS_LOW = prove
 (`!(V:(real^2)view) S c x y.
        rh_view_holds_on V S x /\ rh_view_holds_on V S y
        ==> rh_view_holds_on V S (\e. c * x e + y e:int)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:(real^2)view`; `S:real^2->bool`; `x:idx->int`; `y:idx->int`;
                 `\z1 z2:int. c * z1 + z2`] RH_VIEW_HOLDS_ON_MAP2) THEN
  ASM_REWRITE_TAC[]);;

let RH_CLOCK_BITS_THM = prove
 (`!(hty:H->bool) (lty:L->bool).
    !q. rh_digit_prime q
        ==> ?B0. !p C u V n Xs x U.
              rh_clock_params p /\ B0 <= rh_clock_params_big_b p /\
              q = rh_clock_params_q p /\
              rh_clock_params_big_b p EXP 500 <= u /\
              u <= rh_clock_params_m p /\
              rh_clock_params_big_m p <= &(rh_clock_params_m p) pow C /\
              FINITE (rh_view_carrier V) /\
              FINITE Xs /\ CARD Xs <= rh_clock_params_m p EXP C /\
              (!a. a IN Xs ==> rh_cell (U a)) /\
              (!a j e. a IN Xs /\ j < n /\ e IN rh_view_carrier V
                       ==> rh_width_le (x a j e)
                             (&(rh_clock_params_big_b p))) /\
              (!a j. a IN Xs /\ j < n
                     ==> rh_view_holds_on (rh_view_center V) (U a) (x a j)) /\
              (!P. ?t. t SUBSET Xs /\ CARD t <= 2 /\
                       !a. a IN Xs /\ ~(a IN t)
                           ==> rh_clock_params_z p * norm P <=
                               rh_pl_fun (rh_cell_support (U a)) P)
              ==> ?bs. rh_clock_bits q p C u V n Xs x U bs hty lty`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_CHOOSE_THEN `B1:num` (LABEL_TAC "B1") RH_CLOCK_BITS_EXPANSION THEN
  X_CHOOSE_TAC `N1:num` (SPEC `rh_digit_prime_cc q` REAL_ARCH_SIMPLE) THEN
  X_CHOOSE_TAC `N2:num` (SPEC `rh_digit_prime_c q` REAL_ARCH_SIMPLE) THEN
  EXISTS_TAC `B1 + N1 + N2:num` THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  UNDISCH_THEN `q = rh_clock_params_q p` (ASSUME_TAC o SYM) THEN
  REMOVE_THEN "B1" (MP_TAC o SPEC `rh_clock_params_big_b p`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[rh_clock_bits_expansion]] THEN
  DISCH_THEN(X_CHOOSE_THEN `Jb:idx->bool` (X_CHOOSE_THEN `bitf:idx->int->int`
    (X_CHOOSE_THEN `cf:idx->int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `rh_digit_prime_cc q <= &(rh_clock_params_big_b p) /\
                rh_digit_prime_c q <= &(rh_clock_params_big_b p)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `p:rh_clock_params`] RH_CLOCK_BITS_RESULT_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_PARAMS_LOWER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_DIGIT_PRIME_C_POS) THEN
  SUBGOAL_THEN `2 <= q /\ 0 < u /\ ~(ixnums q = {})` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      SUBGOAL_THEN `~(rh_clock_params_big_b p EXP 500 = 0)` MP_TAC THENL
       [REWRITE_TAC[EXP_EQ_0] THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
      DISCH_THEN(MP_TAC o AP_TERM `CARD:(idx->bool)->num`) THEN
      REWRITE_TAC[TR_BASIC_CARD_IXNUMS; CARD_CLAUSES] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. &0 < rh_clock_bits_freq p (&u) i /\
        rh_clock_bits_freq p (&u) i < &q * rh_clock_bits_freq p (&u) i /\
        inv(rh_clock_bits_freq p (&u) i) <=
        &(rh_clock_params_m p) * &(rh_clock_params_big_b p) pow 3 * &u`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_CLOCK_BITS_FREQ_POS; RH_CLOCK_BITS_INV_FREQ_LE; REAL_OF_NUM_LT] THEN
    GEN_TAC THEN MATCH_MP_TAC(REAL_ARITH `&1 * f < q * f ==> f < q * f`) THEN
    MATCH_MP_TAC REAL_LT_RMUL THEN
    ASM_SIMP_TAC[RH_CLOCK_BITS_FREQ_POS; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (rh_clock_bits_idx Xs n Jb p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_clock_bits_idx; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS];
    ALL_TAC] THEN
  EXISTS_TAC
   `rh_clock_bits_mk
      (rh_view_pi (rh_clock_bits_idx Xs n Jb p)
         (\k. rh_view_copies (ixnums q) (rh_cell_vertices (U (ixfst k)))
                (\y:idx. y)))
      (rh_view_pi (rh_clock_bits_idx Xs n Jb p)
         (\k. rh_view_copies (ixnums q)
                ((rh_clock_params_v p % rh_axis) INSERT
                 rh_cell_vertices (U (ixfst k))) (\y:idx. y)))
      Jb
      (\a j b e. (bitf:idx->int->int) b (x a j (ixfst e)))
      cf
      (\a j b i e. &(@r. ixapp (rh_clock_bits_idx Xs n Jb p) (ixsnd e)
                           (rh_clock_bits_ix a j b i) = Ixn r))
      (\k. rh_low_mk
         (\e. rh_digit_prime_beta q (rh_clock_params_r p) *
              bitf (ixfst (ixsnd (ixsnd k)))
                   (x (ixfst k) (@j. ixfst (ixsnd k) = Ixn j) (ixfst e)) +
              &(@r. ixapp (rh_clock_bits_idx Xs n Jb p) (ixsnd e) k = Ixn r))
         (&(rh_clock_params_big_b p) pow 2 +
          &(rh_clock_params_r p) * rh_digit_prime_c q)
         (U (ixfst k))
         (rh_primes_band_single
            (rh_clock_bits_freq p (&u) (@i. ixsnd (ixsnd (ixsnd k)) = Ixn i))
            (&q * rh_clock_bits_freq p (&u)
                    (@i. ixsnd (ixsnd (ixsnd k)) = Ixn i)))
         (rh_clock_bits_freq p (&u) (@i. ixsnd (ixsnd (ixsnd k)) = Ixn i))
         (rh_clock_params_v p))` THEN
  REWRITE_TAC[rh_clock_bits] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[rh_clock_bits_fresh; rh_clock_bits_fresh_plus; rh_clock_bits_big_bit;
              rh_clock_bits_bit; rh_clock_bits_c; rh_clock_bits_pad;
              rh_clock_bits_low] THEN
  SUBGOAL_THEN `!k. k IN rh_clock_bits_idx Xs n Jb p
                    ==> ixfst k IN Xs /\ FINITE (rh_cell_vertices (U (ixfst k))) /\
                        rh_cell (U (ixfst k))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_clock_bits_idx; TR_BASIC_IXPROD_FST_SND; RH_CELL_FINITE_VERTICES];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(BETA_RULE(ISPECL
     [`rh_clock_bits_idx Xs n Jb p`; `ixnums q`; t] RH_CLOCK_BITS_RESULT_PI_COPIES)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_INSERT]; STRIP_TAC])
   [`\k. rh_cell_vertices ((U:idx->real^2->bool) (ixfst k))`;
    `\k. (rh_clock_params_v p % rh_axis) INSERT
         rh_cell_vertices ((U:idx->real^2->bool) (ixfst k))`] THEN
  ASM_REWRITE_TAC[rh_low_x; rh_low_h; rh_low_cell; rh_low_big_s; rh_low_s;
                  rh_low_v; rh_clock_bits_ix; TR_BASIC_IXPAIR;
                  RH_CLOCK_BITS_IXN_SELECT] THEN
  REPLICATE_TAC 2 (CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPI; TR_BASIC_FINITE_IXNUMS; TR_BASIC_IXPI_EQ_EMPTY];
    ALL_TAC]) THEN
  SUBGOAL_THEN
   `!e. e IN ixprod (rh_view_carrier (V:(real^2)view))
               (ixpi (rh_clock_bits_idx Xs n Jb p) (\k. ixnums q))
        ==> ixfst e IN rh_view_carrier V /\
            !k. k IN rh_clock_bits_idx Xs n Jb p
                ==> ixapp (rh_clock_bits_idx Xs n Jb p) (ixsnd e) k IN ixnums q`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXPROD_FST_SND; TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  REPLICATE_TAC 2 (CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_HOLDS_ON_MAP THEN
    MATCH_MP_TAC RH_VIEW_HOLDS_ON_PULL_CENTER THEN EXISTS_TAC `V:(real^2)view` THEN
    ASM_SIMP_TAC[rh_view_le; RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER; RH_VIEW_REL_PROD];
    DISCH_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_WIDTH_LE_NAT_CAST THEN
    TRANS_TAC REAL_LE_TRANS `&(rh_clock_params_big_b p)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC LT_IMP_LE THEN
      TRANS_TAC LTE_TRANS `q:num` THEN
      ASM_SIMP_TAC[RH_CLOCK_BITS_RESULT_DEC;
                   REWRITE_RULE[rh_clock_bits_ix] RH_CLOCK_BITS_RESULT_IX_IN] THEN
      ASM_ARITH_TAC;
      MATCH_MP_TAC RH_CLOCK_BITS_RESULT_LE_EXP_SQ THEN
      REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(U:idx->real^2->bool) a = convex hull (rh_cell_vertices (U a))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RH_CELL_CONVEX_HULL_VERTICES]; ALL_TAC] THEN
    MATCH_MP_TAC RH_VIEW_HOLDS_ON_CONVEX_HULL THEN
    REWRITE_TAC[rh_view_holds_on] THEN X_GEN_TAC `s:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_VIEW_HAS_HOLDS THEN
    ASM_REWRITE_TAC[rh_view_has; RH_VIEW_REL_CENTER; RH_VIEW_REL_PROD] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REWRITE_RULE[rh_clock_bits_ix] RH_CLOCK_BITS_RESULT_IX_IN;
                 TR_BASIC_IXPAIR];
    DISCH_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[rh_view_has; RH_VIEW_REL_CENTER; RH_VIEW_REL_PROD] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REWRITE_RULE[rh_clock_bits_ix] RH_CLOCK_BITS_RESULT_IX_IN;
                 TR_BASIC_IXPAIR; IN_INSERT];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `c /\ (c ==> a /\ b /\ d) ==> a /\ b /\ c /\ d`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; RH_CLOCK_BITS_RESULT_FORALL_IX; rh_clock_bits_ix;
      TR_BASIC_IXPAIR; RH_CLOCK_BITS_IXN_SELECT] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_WIDTH_LE_ADD_OF_LE THEN
    MAP_EVERY EXISTS_TAC
     [`&(rh_clock_params_r p) * rh_digit_prime_c q + rh_digit_prime_cc q`;
      `rh_digit_prime_c q`] THEN
    REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `x = x + &0`] THEN
      MATCH_MP_TAC RH_WIDTH_LE_MUL THEN ASM_SIMP_TAC[RH_DIGIT_PRIME_WIDTH_BETA] THEN
      MATCH_MP_TAC(MESON[RH_WIDTH_LE_ZERO; RH_WIDTH_LE_ONE]
       `!z. z = &0 \/ z = &1 ==> rh_width_le z (&0)`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC RH_WIDTH_LE_NAT_CAST THEN
      ASM_SIMP_TAC[rh_digit_prime_c; rh_digit_cost; EXP_LOG; REAL_OF_NUM_LT;
                   REAL_OF_NUM_LE; ARITH_RULE `2 <= q ==> 0 < q`] THEN
      MATCH_MP_TAC LT_IMP_LE THEN
      ASM_SIMP_TAC[RH_CLOCK_BITS_RESULT_DEC;
                   REWRITE_RULE[rh_clock_bits_ix] RH_CLOCK_BITS_RESULT_IX_IN];
      MATCH_MP_TAC RH_CLOCK_BITS_RESULT_EXP_SUM THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE]]];
    DISCH_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `k:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[rh_low; rh_low_x; rh_low_h; rh_low_cell; rh_low_big_s; rh_low_s; rh_low_v;
      RH_PRIMES_BAND_CARRIER_SINGLE; IN_REAL_INTERVAL; RH_PRIMES_BAND_SINGLE;
      RH_PRIMES_BAND_FUNDAMENTAL_SINGLE; REAL_OF_NUM_LT; ARITH_RULE `2 <= q ==> 1 < q`];
    DISCH_TAC] THEN
  MP_TAC(SPECL [`rh_clock_params_big_b p`; `u:num`; `rh_clock_params_m p`; `C:num`;
    `CARD(Xs:idx->bool)`; `n:num`; `CARD(Jb:idx->bool)`]
    RH_CLOCK_BITS_RESULT_NUM_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[rh_low_ok; rh_low_cell; rh_low_x; rh_low_v; rh_low_s; rh_low_big_s;
      RH_PRIMES_BAND_CARD_SINGLE] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_CLOCK_BITS_RESULT_FORALL_IX; rh_clock_bits_ix; TR_BASIC_IXPAIR;
        RH_CLOCK_BITS_IXN_SELECT; RH_CLOCK_BITS_RESULT_HOLDS_LOW];
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [rh_clock_bits_idx] THEN
      TRANS_TAC REAL_LE_TRANS `&(CARD (ixprod (ixnums n) (ixprod Jb (ixnums (rh_clock_params_big_b
        p))))) * (&2 * ((&(rh_clock_params_m p) * &u pow 2) * &2))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RH_CLOCK_BITS_RESULT_BUDGET THEN
        MAP_EVERY EXISTS_TAC
         [`q:num`;
          `ixprod (rh_view_carrier (V:(real^2)view))
              (ixpi (rh_clock_bits_idx Xs n Jb p) (\k. ixnums q))`;
          `U:idx->real^2->bool`; `rh_clock_params_v p`; `rh_clock_params_z p`] THEN
        ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS; REAL_LT_IMP_LE; rh_low_v;
          rh_low_cell; rh_low_h; rh_low_s; TR_BASIC_IXPAIR; rh_clock_bits_idx;
          TR_BASIC_IXPAIR_IN_IXPROD] THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_POW_LE];
          ALL_TAC] THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN
        TRANS_TAC REAL_LE_TRANS `(&1 + &(rh_clock_params_big_b p) pow 403) * (&(rh_clock_params_m p)
          * &(rh_clock_params_big_b p) pow 3 * &u)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL2 THEN
          ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
          ALL_TAC] THEN
        TRANS_TAC REAL_LE_TRANS `&(rh_clock_params_m p) * &u * &((1 + rh_clock_params_big_b p EXP
          403) * rh_clock_params_big_b p EXP 3)` THEN
        CONJ_TAC THENL
         [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_POW;
            REAL_LE_REFL; REAL_MUL_AC] THEN
          MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC REAL_RING;
          ASM_SIMP_TAC[REAL_POW_2; REAL_LE_LMUL; REAL_OF_NUM_LE; REAL_POS]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[TR_BASIC_CARD_IXPROD; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS;
                   TR_BASIC_CARD_IXNUMS] THEN
      TRANS_TAC REAL_LE_TRANS `&n * &(rh_clock_params_m p) * &(CARD (Jb:idx->bool) *
        rh_clock_params_big_b p * 4 * u EXP 2)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN CONV_TAC REAL_RING;
        ASM_SIMP_TAC[REAL_LE_LMUL; REAL_POS; REAL_OF_NUM_POW; REAL_OF_NUM_LE]];
      ASM_SIMP_TAC[rh_clock_bits_idx; TR_BASIC_CARD_IXPROD; TR_BASIC_FINITE_IXPROD;
                   TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS; REAL_OF_NUM_POW;
                   REAL_OF_NUM_MUL; REAL_OF_NUM_LE];
      X_GEN_TAC `k:idx` THEN DISCH_TAC THEN REWRITE_TAC[rh_clock_params_v] THEN
      TRANS_TAC REAL_LE_TRANS `(&(rh_clock_params_m p) pow (C + 1)) pow 40` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC;
          REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
          GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN ASM_SIMP_TAC[REAL_LE_LMUL; REAL_POS]];
        REWRITE_TAC[REAL_POW_POW] THEN MATCH_MP_TAC REAL_POW_MONO THEN
        REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC];
      ASM_SMT_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_LE];
      ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `l:real` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`p:rh_clock_params`; `&u:real`; `l:real`]
      RH_CLOCK_BITS_EXISTS_GOOD_FREQ) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT; RH_PRIMES_BAND_CARRIER_SINGLE;
                    INTERIOR_OF_REAL_INTERVAL; IN_REAL_INTERVAL] THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RH_VIEW_EXT] THEN
    MAP_EVERY X_GEN_TAC [`s:real^2`; `x1:idx`; `y1:idx`] THEN
    ASM_SIMP_TAC[RH_VIEW_REL_WITH_LOWS; RH_VIEW_REL_PROD; rh_low_dest; rh_low_res; rh_low_v;
      rh_low_x] THEN
    MATCH_MP_TAC(TAUT
     `(a /\ b ==> (c /\ d <=> e)) ==> ((a /\ b /\ c) /\ d <=> a /\ b /\ e)`) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RH_CLOCK_BITS_RESULT_RES_EQ; IN_INSERT] THEN SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`kH:H ring`; `PH:(real^2)layout->(idx->H)->real option`;
                       `lL:L ring`; `PJ:(real^2)layout->(idx->L)->real option`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `lib_rlog (&(CARD (ixnums q))) = log(&q)` ASSUME_TAC THENL
   [REWRITE_TAC[TR_BASIC_CARD_IXNUMS; lib_rlog; REAL_OF_NUM_EQ; REAL_ABS_NUM] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_CLOCK_BITS_RESULT_PRICE_PI; FINITE_INSERT; TR_BASIC_FINITE_IXNUMS;
               rh_charge; GSYM SUM_ADD] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `k:idx` THEN DISCH_TAC THEN BETA_TAC THEN
  FIRST_ASSUM(fun th -> SUBST1_TAC(MATCH_MP RH_LOW_CHARGE_EQ
    (MATCH_MP th (ASSUME `(k:idx) IN rh_clock_bits_idx Xs n Jb p`)))) THEN
  ASM_SIMP_TAC[rh_low_cell; rh_low_dest; rh_low_v; GSYM RH_CELL_WIDTH_HULL; FINITE_INSERT;
    RH_CELL_HULL_INSERT; RH_CELL_HULL_VERTICES] THEN
  REWRITE_TAC[rh_cell_sup; rh_cell_seg] THEN
  REWRITE_TAC[UNION_ACI] THEN CONV_TAC REAL_RING);;
