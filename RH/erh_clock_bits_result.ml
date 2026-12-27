(* ========================================================================= *)
(* The low signals shared by the jobs, for a general number field K (the     *)
(* general version of RH/rh_clock_bits_result.ml, which is the case          *)
(* K = Q). Bit decomposition of the localized entries                        *)
(* (RH/erh_clock_bits_expansion.ml, in an integral basis of O_K), the pad    *)
(* tensor extension (one residue label per entry, lane, bit and chunk, read  *)
(* off at the destination), and the preparation of the low signals           *)
(* beta^r bit + pad with their angular budget (the overlap bound: at most    *)
(* two entries have small support in any direction), cover property          *)
(* (RH/rh_clock_bits_chunks.ml), price and widths.                           *)
(*                                                                           *)
(*   ERH_CLOCK_BITS_THM                   bit preparations exist             *)
(*                                                                           *)
(* Encoding: ERH_CLOCK_BITS_THM is stated under the binders (aty:A->bool)    *)
(* (hty:H->bool) (lty:L->bool): for all types A of number fields (the body   *)
(* does not name aty) and all phantom cold price types H and L (the          *)
(* universe sets hty, lty of the predicate erh_clock_bits of                 *)
(* RH/erh_clock_bits_statement.ml); no constant names its statement.         *)
(* The pad view is built on idx codes of the residues, as in the case        *)
(* K = Q. The residue map and the representatives are                        *)
(* erh_digit_prime_res Q and erh_digit_prime_rep_one Q                       *)
(* (RH/erh_primes_digit_defs.ml and RH/erh_primes_digit_residue.ml).         *)
(* Internal lemmas: ERH_CLOCK_BITS_RESULT_BASIC (bounds on the parameters,   *)
(* at an abstract positive cost c), _RES (the residue of a low signal is     *)
(* its pad label), _BUDGET (the sum of the budgets of the low signals) and   *)
(* _OK (integrality in O_K). The proof also uses RH_CLOCK_BITS_RESULT_DEC,   *)
(* _SUM_IXPROD, _PI_COPIES, _PRICE_PI, _IX_IN, _IN_IX, _EXP_SUM and          *)
(* _NUM_BOUNDS of RH/rh_clock_bits_result.ml, which do not depend on K.      *)
(* The pads are the representatives erh_digit_prime_rep_one Q of the         *)
(* residue labels.                                                           *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_clock_bits_statement.ml";;
needs "RH/rh_clock_bits_chunks.ml";;
needs "RH/erh_clock_bits_expansion.ml";;
needs "RH/erh_comparison_low_budget.ml";;
needs "RH/erh_comparison_charge.ml";;
needs "RH/rh_label_centered_price.ml";;
needs "RH/rh_price_geometry_width.ml";;
needs "RH/rh_primes_band_ops.ml";;
needs "RH/erh_primes_digit_residue.ml";;
needs "RH/rh_clock_bits_result.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: parameter bounds, residues of low signals, budgets.      *)
(* ------------------------------------------------------------------------- *)

let ERH_CLOCK_BITS_RESULT_BASIC = prove
 (`!p c. rh_clock_params p /\ &0 < c /\ c <= &(rh_clock_params_big_b p)
         ==> &0 < rh_clock_params_v p /\
             &2 * rh_clock_params_v p <= rh_clock_params_z p /\
             1 <= rh_clock_params_r p /\
             &(rh_clock_params_r p) * c <= &(rh_clock_params_big_b p) pow 402 /\
             &0 <= &(rh_clock_params_big_b p) pow 2 + &(rh_clock_params_r p) * c /\
             &(rh_clock_params_big_b p) pow 2 + &(rh_clock_params_r p) * c <=
             &(rh_clock_params_big_b p) pow 403`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_BITS_PARAMS) THEN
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
  SUBGOAL_THEN `b pow 400 * c <= b pow 401` ASSUME_TAC THENL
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

let ERH_CLOCK_BITS_RESULT_RES = prove
 (`!(kh:A ring) Q r bt t.
        erh_digit_prime kh Q /\ 1 <= r /\
        bt IN ring_carrier(ring_of_integers kh) /\ t < erh_digit_prime_q Q
        ==> erh_digit_prime_res Q
              (ring_add kh (ring_mul kh (erh_digit_prime_beta Q r) bt)
                 (erh_digit_prime_rep_one Q (&t))) = &t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ERH_DIGIT_PRIME_RES_HOM) THEN
  SUBGOAL_THEN `erh_digit_prime_res (Q:(A)erh_digit_prime_data)
                  (erh_digit_prime_beta Q r) = &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_PRIME_RES_EQ_ZERO; ERH_DIGIT_PRIME_ALPHA_DVD_BETA;
      ERH_DIGIT_PRIME_BETA_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (kh:A ring)`;
                 `integer_mod_ring (erh_digit_prime_q (Q:(A)erh_digit_prime_data))`;
                 `erh_digit_prime_res (Q:(A)erh_digit_prime_data)`]
    RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`ring_of_integers (kh:A ring)`;
                 `integer_mod_ring (erh_digit_prime_q (Q:(A)erh_digit_prime_data))`;
                 `erh_digit_prime_res (Q:(A)erh_digit_prime_data)`]
    RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `ring_mul (kh:A ring) (erh_digit_prime_beta (Q:(A)erh_digit_prime_data) r) bt
                IN ring_carrier(ring_of_integers kh)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_OF_INTEGERS; ERH_DIGIT_PRIME_BETA_IN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ERH_DIGIT_PRIME_RES_REP_ONE; INTEGER_MOD_RING_CLAUSES; INT_MUL_LZERO;
    INT_REM_ZERO; INT_ADD_LID; INT_REM_LT; INT_POS; INT_OF_NUM_LT; ERH_DIGIT_PRIME_BETA_IN;
      ERH_DIGIT_PRIME_REP_ONE_IN; IN_INTEGER_MOD_RING_CARRIER]);;

let ERH_CLOCK_BITS_RESULT_BUDGET = prove
 (`!(kh:A ring) Q Es Xs Y (L:idx->(A)erh_low) (U:idx->real^2->bool) vv cZ C0.
        FINITE Xs /\ FINITE Y /\
        (!a y. a IN Xs /\ y IN Y ==> erh_low kh Q Es (L (ixpair a y))) /\
        (!a y. a IN Xs /\ y IN Y
               ==> erh_low_v (L (ixpair a y)) = vv /\
                   erh_low_cell (L (ixpair a y)) = U a) /\
        &0 <= vv /\ &2 * vv <= cZ /\
        (!P:real^2. ?t. t SUBSET Xs /\ CARD t <= 2 /\
                 !a. a IN Xs /\ ~(a IN t)
                     ==> cZ * norm P <= rh_pl_fun (rh_cell_support (U a)) P) /\
        &0 <= C0 /\
        (!a y. a IN Xs /\ y IN Y
               ==> (&1 + erh_low_h (L (ixpair a y))) / erh_low_s (L (ixpair a y))
                   <= C0)
        ==> sum (ixprod Xs Y) (\k. erh_low_budget (L k)) <=
            &(CARD Y) * (&2 * (C0 * &2))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_BITS_RESULT_SUM_IXPROD] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_BOUND THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC ERH_LOW_SUM_BUDGET_LE THEN MAP_EVERY EXISTS_TAC [`kh:A ring`;
    `Q:(A)erh_digit_prime_data`; `Es:idx->bool`] THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `P:real^2` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t:idx->bool` STRIP_ASSUME_TAC o SPEC `P:real^2`) THEN
  EXISTS_TAC `t:idx->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:idx` THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `cZ * norm(P:real^2)` THEN
  ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL; NORM_POS_LE]);;

let ERH_CLOCK_BITS_RESULT_OK = prove
 (`!(kh:A ring).
     (!x y. x IN ring_carrier(ring_of_integers kh) /\
            y IN ring_carrier(ring_of_integers kh)
            ==> ring_add kh x y IN ring_carrier(ring_of_integers kh)) /\
     (!x y. x IN ring_carrier(ring_of_integers kh) /\
            y IN ring_carrier(ring_of_integers kh)
            ==> ring_mul kh x y IN ring_carrier(ring_of_integers kh)) /\
     ring_0 kh IN ring_carrier(ring_of_integers kh) /\
     ring_1 kh IN ring_carrier(ring_of_integers kh)`,
  ASM_SMT_TAC[RING_ADD; RING_MUL; RING_0; RING_1; RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* The index set of the lows is the set of the tuple codes; the residue of a *)
(* low signal beta^r bit + pad determines the pad label; a combination       *)
(* c * x + y of two signals that hold on a cell holds on it.                 *)
(* ------------------------------------------------------------------------- *)

let ERH_CLOCK_BITS_RESULT_FORALL_IX = prove
 (`!Xs n Bs p P.
        (!k. k IN rh_clock_bits_idx Xs n Bs p ==> P k) <=>
        (!a j b i. a IN Xs /\ j < n /\ b IN Bs /\ i < rh_clock_params_big_b p
                   ==> P (rh_clock_bits_ix a j b i))`,
  MESON_TAC[RH_CLOCK_BITS_RESULT_IX_IN; RH_CLOCK_BITS_RESULT_IN_IX]);;

let ERH_CLOCK_BITS_RESULT_RES_EQ = prove
 (`!(kh:A ring) Q r b1 b2 y1 y2.
        erh_digit_prime kh Q /\ 1 <= r /\
        b1 IN ring_carrier(ring_of_integers kh) /\
        b2 IN ring_carrier(ring_of_integers kh) /\
        y1 IN ixnums (erh_digit_prime_q Q) /\
        y2 IN ixnums (erh_digit_prime_q Q)
        ==> (erh_digit_prime_res Q
               (ring_add kh (ring_mul kh (erh_digit_prime_beta Q r) b1)
                  (erh_digit_prime_rep_one Q (&(@d. y1 = Ixn d)))) =
             erh_digit_prime_res Q
               (ring_add kh (ring_mul kh (erh_digit_prime_beta Q r) b2)
                  (erh_digit_prime_rep_one Q (&(@d. y2 = Ixn d)))) <=>
             y1 = y2)`,
  ASM_SMT_TAC[ERH_CLOCK_BITS_RESULT_RES; RH_CLOCK_BITS_RESULT_DEC]);;

let ERH_CLOCK_BITS_RESULT_HOLDS_LOW = prove
 (`!(kh:A ring) (V:(real^2)view) S c x y.
        rh_view_holds_on V S x /\ rh_view_holds_on V S y
        ==> rh_view_holds_on V S (\e. ring_add kh (ring_mul kh c (x e)) (y e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:(real^2)view`; `S:real^2->bool`; `x:idx->A`; `y:idx->A`;
                 `\z1 z2. ring_add (kh:A ring) (ring_mul kh c z1) z2`]
    RH_VIEW_HOLDS_ON_MAP2) THEN
  ASM_REWRITE_TAC[]);;

let ERH_CLOCK_BITS_THM = prove
 (`!(aty:A->bool) (hty:H->bool) (lty:L->bool).
    !(kh:A ring) Q.
        erh_digit_prime kh Q
        ==> ?B0. !p C u V n Xs x U.
              rh_clock_params p /\ B0 <= rh_clock_params_big_b p /\
              erh_digit_prime_q Q = rh_clock_params_q p /\
              rh_clock_params_big_b p EXP 500 <= u /\
              u <= rh_clock_params_m p /\
              rh_clock_params_big_m p <= &(rh_clock_params_m p) pow C /\
              FINITE (rh_view_carrier V) /\
              FINITE Xs /\ CARD Xs <= rh_clock_params_m p EXP C /\
              (!a. a IN Xs ==> rh_cell (U a)) /\
              (!a j e. a IN Xs /\ j < n /\ e IN rh_view_carrier V
                       ==> erh_width_le (ring_of_integers kh) (x a j e)
                             (&(rh_clock_params_big_b p))) /\
              (!a j. a IN Xs /\ j < n
                     ==> rh_view_holds_on (rh_view_center V) (U a) (x a j)) /\
              (!P. ?t. t SUBSET Xs /\ CARD t <= 2 /\
                       !a. a IN Xs /\ ~(a IN t)
                           ==> rh_clock_params_z p * norm P <=
                               rh_pl_fun (rh_cell_support (U a)) P)
              ==> ?bs. erh_clock_bits kh Q p C u V n Xs x U bs hty lty`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL ERH_CLOCK_BITS_EXPANSION) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ERH_DIGIT_PRIME_NUMBER_FIELD]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:num` (LABEL_TAC "B1")) THEN
  X_CHOOSE_TAC `N1:num` (SPEC `erh_digit_prime_cc (Q:(A)erh_digit_prime_data)`
    REAL_ARCH_SIMPLE) THEN
  X_CHOOSE_TAC `N2:num` (SPEC `erh_digit_prime_c (kh:A ring) Q` REAL_ARCH_SIMPLE) THEN
  EXISTS_TAC `B1 + N1 + N2:num` THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  UNDISCH_THEN
   `erh_digit_prime_q (Q:(A)erh_digit_prime_data) = rh_clock_params_q p`
   (ASSUME_TAC o SYM) THEN
  REMOVE_THEN "B1" (MP_TAC o SPEC `rh_clock_params_big_b p`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[erh_clock_bits_expansion]] THEN
  DISCH_THEN(X_CHOOSE_THEN `Jb:idx->bool` (X_CHOOSE_THEN `bitf:idx->A->A`
    (X_CHOOSE_THEN `cf:idx->A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!a j e. a IN Xs /\ j < n /\ e IN rh_view_carrier (V:(real^2)view)
            ==> (x:idx->num->idx->A) a j e IN
                ring_carrier(ring_of_integers (kh:A ring))`
  ASSUME_TAC THENL [ASM_MESON_TAC[erh_width_le]; ALL_TAC] THEN
  SUBGOAL_THEN
   `erh_digit_prime_cc (Q:(A)erh_digit_prime_data) <=
    &(rh_clock_params_big_b p) /\
    erh_digit_prime_c (kh:A ring) Q <= &(rh_clock_params_big_b p) /\
    erh_digit_prime_cc Q + erh_digit_prime_c kh Q <= &(rh_clock_params_big_b p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ERH_DIGIT_PRIME_C_POS) THEN
  MP_TAC(SPECL [`p:rh_clock_params`; `erh_digit_prime_c (kh:A ring) Q`]
    ERH_CLOCK_BITS_RESULT_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_PARAMS_LOWER) THEN
  SUBGOAL_THEN `2 <= erh_digit_prime_q (Q:(A)erh_digit_prime_data)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ERH_DIGIT_PRIME_PRIME_Q; PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `0 < u /\ ~(ixnums (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP_EQ_0; TR_BASIC_CARD_IXNUMS; CARD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. &0 < rh_clock_bits_freq p (&u) i /\
        rh_clock_bits_freq p (&u) i <
        &(erh_digit_prime_q (Q:(A)erh_digit_prime_data)) *
        rh_clock_bits_freq p (&u) i /\
        inv(rh_clock_bits_freq p (&u) i) <=
        &(rh_clock_params_m p) * &(rh_clock_params_big_b p) pow 3 * &u`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_CLOCK_BITS_FREQ_POS; RH_CLOCK_BITS_INV_FREQ_LE;
                 REAL_OF_NUM_LT] THEN
    GEN_TAC THEN MATCH_MP_TAC(REAL_ARITH `&1 * f < q * f ==> f < q * f`) THEN
    ASM_SMT_TAC[REAL_LT_RMUL; RH_CLOCK_BITS_FREQ_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (rh_clock_bits_idx Xs n Jb p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_clock_bits_idx; TR_BASIC_FINITE_IXPROD;
                 TR_BASIC_FINITE_IXNUMS];
    ALL_TAC] THEN
  EXISTS_TAC
   `erh_clock_bits_mk
      (rh_view_pi (rh_clock_bits_idx Xs n Jb p)
         (\k. rh_view_copies (ixnums (erh_digit_prime_q (Q:(A)erh_digit_prime_data)))
                (rh_cell_vertices (U (ixfst k))) (\y:idx. y)))
      (rh_view_pi (rh_clock_bits_idx Xs n Jb p)
         (\k. rh_view_copies (ixnums (erh_digit_prime_q Q))
                ((rh_clock_params_v p % rh_axis) INSERT
                 rh_cell_vertices (U (ixfst k))) (\y:idx. y)))
      Jb
      (\a j b e. (bitf:idx->A->A) b ((x:idx->num->idx->A) a j (ixfst e)))
      cf
      (\a j b i e. erh_digit_prime_rep_one Q
                     (&(@r. ixapp (rh_clock_bits_idx Xs n Jb p) (ixsnd e)
                              (rh_clock_bits_ix a j b i) = Ixn r)))
      (\k. erh_low_mk
         (\e. ring_add (kh:A ring)
                (ring_mul kh (erh_digit_prime_beta Q (rh_clock_params_r p))
                   (bitf (ixfst (ixsnd (ixsnd k)))
                      (x (ixfst k) (@j. ixfst (ixsnd k) = Ixn j) (ixfst e))))
                (erh_digit_prime_rep_one Q
                   (&(@r. ixapp (rh_clock_bits_idx Xs n Jb p) (ixsnd e) k = Ixn r))))
         (&(rh_clock_params_big_b p) pow 2 +
          &(rh_clock_params_r p) * erh_digit_prime_c kh Q)
         (U (ixfst k))
         (rh_primes_band_single
            (rh_clock_bits_freq p (&u) (@i. ixsnd (ixsnd (ixsnd k)) = Ixn i))
            (&(erh_digit_prime_q Q) * rh_clock_bits_freq p (&u)
                    (@i. ixsnd (ixsnd (ixsnd k)) = Ixn i)))
         (rh_clock_bits_freq p (&u) (@i. ixsnd (ixsnd (ixsnd k)) = Ixn i))
         (rh_clock_params_v p))` THEN
  REWRITE_TAC[erh_clock_bits] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[erh_clock_bits_fresh; erh_clock_bits_fresh_plus; erh_clock_bits_big_bit;
              erh_clock_bits_bit; erh_clock_bits_c; erh_clock_bits_pad;
              erh_clock_bits_low] THEN
  SUBGOAL_THEN `!k. k IN rh_clock_bits_idx Xs n Jb p
                    ==> ixfst k IN Xs /\ FINITE (rh_cell_vertices (U (ixfst k))) /\
                        rh_cell (U (ixfst k))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_clock_bits_idx; TR_BASIC_IXPROD_FST_SND; RH_CELL_FINITE_VERTICES];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(BETA_RULE(ISPECL
     [`rh_clock_bits_idx Xs n Jb p`;
      `ixnums (erh_digit_prime_q (Q:(A)erh_digit_prime_data))`; t]
     RH_CLOCK_BITS_RESULT_PI_COPIES)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_INSERT]; STRIP_TAC])
   [`\k. rh_cell_vertices ((U:idx->real^2->bool) (ixfst k))`;
    `\k. (rh_clock_params_v p % rh_axis) INSERT
         rh_cell_vertices ((U:idx->real^2->bool) (ixfst k))`] THEN
  ASM_REWRITE_TAC[erh_low_x; erh_low_cell; erh_low_big_s; erh_low_v; rh_clock_bits_ix;
    TR_BASIC_IXPAIR;
                  RH_CLOCK_BITS_IXN_SELECT] THEN
  REPLICATE_TAC 2 (CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPI; TR_BASIC_FINITE_IXNUMS;
                 TR_BASIC_IXPI_EQ_EMPTY];
    ALL_TAC]) THEN
  SUBGOAL_THEN
   `!e. e IN ixprod (rh_view_carrier (V:(real^2)view))
               (ixpi (rh_clock_bits_idx Xs n Jb p)
                  (\k. ixnums (erh_digit_prime_q (Q:(A)erh_digit_prime_data))))
        ==> ixfst e IN rh_view_carrier V /\
            !k. k IN rh_clock_bits_idx Xs n Jb p
                ==> ixapp (rh_clock_bits_idx Xs n Jb p) (ixsnd e) k IN
                    ixnums (erh_digit_prime_q Q)`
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
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ERH_WIDTH_LE_MONO THEN
    EXISTS_TAC `erh_digit_prime_c (kh:A ring) Q + erh_digit_prime_cc Q` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ERH_DIGIT_PRIME_WIDTH_REP_ONE THEN
      ASM_SIMP_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_POS; INT_OF_NUM_LT;
                   RH_CLOCK_BITS_RESULT_DEC;
                   REWRITE_RULE[rh_clock_bits_ix] RH_CLOCK_BITS_RESULT_IX_IN];
      TRANS_TAC REAL_LE_TRANS `&(rh_clock_params_big_b p)` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
      ASM_SMT_TAC[REAL_POW_MONO]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(U:idx->real^2->bool) a = convex hull (rh_cell_vertices (U a))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RH_CELL_CONVEX_HULL_VERTICES]; ALL_TAC] THEN
    MATCH_MP_TAC RH_VIEW_HOLDS_ON_CONVEX_HULL THEN
    REWRITE_TAC[rh_view_holds_on] THEN X_GEN_TAC `s:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_VIEW_HAS_HOLDS THEN
    ASM_REWRITE_TAC[rh_view_has; RH_VIEW_REL_CENTER; RH_VIEW_REL_PROD] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REWRITE_RULE[rh_clock_bits_ix] RH_CLOCK_BITS_RESULT_IX_IN;
                 TR_BASIC_IXPAIR];
    DISCH_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[rh_view_has; RH_VIEW_REL_CENTER; RH_VIEW_REL_PROD] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REWRITE_RULE[rh_clock_bits_ix] RH_CLOCK_BITS_RESULT_IX_IN;
                 IN_INSERT];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `c /\ (c ==> a /\ b /\ d) ==> a /\ b /\ c /\ d`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; ERH_CLOCK_BITS_RESULT_FORALL_IX;
      rh_clock_bits_ix; TR_BASIC_IXPAIR; RH_CLOCK_BITS_IXN_SELECT] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[RING_OF_INTEGERS]
      (ISPEC `ring_of_integers (kh:A ring)` ERH_WIDTH_LE_ADD_OF_LE)) THEN
    MAP_EVERY EXISTS_TAC
     [`&(rh_clock_params_r p) * erh_digit_prime_c (kh:A ring) Q + erh_digit_prime_cc Q`;
      `erh_digit_prime_c (kh:A ring) Q + erh_digit_prime_cc Q`] THEN
    REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `x = x + &0`] THEN
      ASM_SMT_TAC[RING_OF_INTEGERS; ERH_WIDTH_LE_MUL; ERH_DIGIT_PRIME_WIDTH_BETA;
        ERH_WIDTH_LE_ZERO; ERH_WIDTH_LE_ONE];
      ASM_SMT_TAC[ERH_DIGIT_PRIME_WIDTH_REP_ONE; IN_INTEGER_MOD_RING_CARRIER;
        RH_CLOCK_BITS_RESULT_DEC; rh_clock_bits_ix;
        RH_CLOCK_BITS_RESULT_IX_IN];
      ASM_SMT_TAC[RH_CLOCK_BITS_RESULT_EXP_SUM; REAL_LE_MUL]];
    DISCH_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `k:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[erh_low; erh_low_x; erh_low_h; erh_low_cell; erh_low_big_s; erh_low_s;
      erh_low_v; RH_PRIMES_BAND_CARRIER_SINGLE; IN_REAL_INTERVAL; RH_PRIMES_BAND_SINGLE;
      RH_PRIMES_BAND_FUNDAMENTAL_SINGLE; REAL_OF_NUM_LT; ARITH_RULE `2 <= q ==> 1 < q`];
    DISCH_TAC] THEN
  MP_TAC(SPECL [`rh_clock_params_big_b p`; `u:num`; `rh_clock_params_m p`; `C:num`;
    `CARD(Xs:idx->bool)`; `n:num`; `CARD(Jb:idx->bool)`]
    RH_CLOCK_BITS_RESULT_NUM_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[erh_low_ok; erh_low_cell; erh_low_x; erh_low_v; erh_low_s;
      erh_low_big_s; RH_PRIMES_BAND_CARD_SINGLE] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[ERH_CLOCK_BITS_RESULT_FORALL_IX; rh_clock_bits_ix; TR_BASIC_IXPAIR;
        RH_CLOCK_BITS_IXN_SELECT; ERH_CLOCK_BITS_RESULT_HOLDS_LOW];
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [rh_clock_bits_idx] THEN
      TRANS_TAC REAL_LE_TRANS `&(CARD (ixprod (ixnums n) (ixprod Jb (ixnums
        (rh_clock_params_big_b p))))) * (&2 * ((&(rh_clock_params_m p) * &u pow 2) * &2))`
        THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ERH_CLOCK_BITS_RESULT_BUDGET THEN
        MAP_EVERY EXISTS_TAC
         [`kh:A ring`; `Q:(A)erh_digit_prime_data`;
          `ixprod (rh_view_carrier (V:(real^2)view))
              (ixpi (rh_clock_bits_idx Xs n Jb p)
                 (\k. ixnums (erh_digit_prime_q (Q:(A)erh_digit_prime_data))))`;
          `U:idx->real^2->bool`; `rh_clock_params_v p`; `rh_clock_params_z p`] THEN
        ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS; REAL_LT_IMP_LE;
          erh_low_v; erh_low_cell; erh_low_h; erh_low_s; TR_BASIC_IXPAIR; rh_clock_bits_idx;
          TR_BASIC_IXPAIR_IN_IXPROD] THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_POW_LE];
          ALL_TAC] THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN
        TRANS_TAC REAL_LE_TRANS `(&1 + &(rh_clock_params_big_b p) pow 403) *
          (&(rh_clock_params_m p) * &(rh_clock_params_big_b p) pow 3 * &u)` THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[REAL_LE_MUL2; REAL_LE_INV_EQ];
          ALL_TAC] THEN
        TRANS_TAC REAL_LE_TRANS `&(rh_clock_params_m p) * &u * &((1 + rh_clock_params_big_b
          p EXP 403) * rh_clock_params_big_b p EXP 3)` THEN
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
      TRANS_TAC REAL_LE_TRANS `(&(rh_clock_params_m p) pow (C + 1)) pow 40` THEN
      ASM_SMT_TAC[REAL_POW_LE2; REAL_LE_MUL; REAL_POW_ADD; REAL_POW_1;
        REAL_LE_LMUL; REAL_POW_POW; REAL_POW_MONO];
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
  SUBGOAL_THEN
   `!k e. k IN rh_clock_bits_idx Xs n Jb p /\
          e IN ixprod (rh_view_carrier (V:(real^2)view))
                 (ixpi (rh_clock_bits_idx Xs n Jb p)
                    (\k. ixnums (erh_digit_prime_q (Q:(A)erh_digit_prime_data))))
          ==> (bitf:idx->A->A) (ixfst (ixsnd (ixsnd k)))
                ((x:idx->num->idx->A) (ixfst k) (@j. ixfst (ixsnd k) = Ixn j)
                   (ixfst e)) IN
              ring_carrier(ring_of_integers (kh:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; ERH_CLOCK_BITS_RESULT_FORALL_IX;
      rh_clock_bits_ix; TR_BASIC_IXPAIR; RH_CLOCK_BITS_IXN_SELECT] THEN
    ASM_SMT_TAC[ERH_CLOCK_BITS_RESULT_OK];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RH_VIEW_EXT] THEN
    MAP_EVERY X_GEN_TAC [`s:real^2`; `x1:idx`; `y1:idx`] THEN
    ASM_SIMP_TAC[ERH_VIEW_REL_WITH_LOWS; RH_VIEW_REL_PROD; erh_low_dest; erh_low_res;
      erh_low_v; erh_low_x] THEN
    MATCH_MP_TAC(TAUT
     `(a /\ b ==> (c /\ d <=> e)) ==> ((a /\ b /\ c) /\ d <=> a /\ b /\ e)`) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[ERH_CLOCK_BITS_RESULT_RES_EQ; IN_INSERT] THEN SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`kH:H ring`; `PH:(real^2)layout->(idx->H)->real option`;
                       `lL:L ring`; `PJ:(real^2)layout->(idx->L)->real option`] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_BITS_RESULT_PRICE_PI; FINITE_INSERT; TR_BASIC_FINITE_IXNUMS;
               erh_charge; GSYM SUM_ADD; TR_BASIC_CARD_IXNUMS; lib_rlog] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `k:idx` THEN DISCH_TAC THEN BETA_TAC THEN
  FIRST_ASSUM(fun th -> SUBST1_TAC(MATCH_MP ERH_LOW_CHARGE_EQ
    (MATCH_MP th (ASSUME `(k:idx) IN rh_clock_bits_idx Xs n Jb p`)))) THEN
  ASM_SMT_TAC[erh_low_cell; erh_low_dest; erh_low_v; RH_CELL_WIDTH_HULL; FINITE_INSERT;
    RH_CELL_HULL_INSERT; RH_CELL_HULL_VERTICES; rh_cell_sup; UNION_ACI]);;
