(* ========================================================================= *)
(* The cancellation theorem for a speed window, in the explicit form used    *)
(* to build the correction formula. With E = F S the two-factor              *)
(* factorization of the polarized exponential at a threshold u, the          *)
(* insertion of a slot at a letter with matrix L gives F^-1 F' = X (the      *)
(* fast projection of S L S^-1) and S' S^-1 = Y (the slow projection of      *)
(* F^-1 L F) (RH_CLOCK_WINDOW_INSERTION); differentiating F_a W = F_b for    *)
(* the window W on [a,b) gives W' = W X_b - X_a W (and W' = Y_a W - W Y_b)   *)
(* (RH_CLOCK_WINDOW_D_WINDOW_FAST, RH_CLOCK_WINDOW_D_WINDOW_SLOW).           *)
(*                                                                           *)
(* Encoding (RH/rh_clock_window_slope.ml,                                    *)
(* RH/rh_clock_window_definitions.ml, RH/rh_clock_window_series.ml,          *)
(* RH/rh_clock_formula_expr.ml, RH/rh_clock_window_api.ml): an sring         *)
(* r:R sring, a finite cell set c:C->bool, letters TT:A->C->C->R (TT since   *)
(* T is a HOL constant). The matrices form the sring                         *)
(* rh_clock_matrix_sring r c and the series over them the sring              *)
(*   rh_clock_window_series (rh_clock_matrix_sring r c);                     *)
(* products, differences and sums of series are sring_mul, sring_sub,        *)
(* sring_add of the series sring, and of matrices rh_clock_matrix_mul, _add  *)
(* (or the sring operations of the matrix sring). The window, the two        *)
(* inverse factors, the actual factors, the cut, the mask, the constants,    *)
(* the derivative D x, the coefficients and the slot insertion are           *)
(* rh_clock_window_window, _fast, _slow, _fast_factor, _slow_factor, _cut,   *)
(* rh_clock_mask r c, rh_clock_window_series_const, _series_d x,             *)
(* _series_coeff, rh_clock_window_insert_window. The two sides are           *)
(* rh_clock_window_side_fast and _slow; the multiset s with one more x is    *)
(* rh_clock_window_mset_cons x s.                                            *)
(*  - X and Y are the functions rh_clock_window_x r c t u TT and             *)
(*    rh_clock_window_y r c t u TT on matrices (RH_CLOCK_WINDOW_X_APPLY and  *)
(*    RH_CLOCK_WINDOW_Y_APPLY are their definitions); their additivity is    *)
(*    RH_CLOCK_WINDOW_X_ADDITIVE and RH_CLOCK_WINDOW_Y_ADDITIVE.             *)
(*  - That the letters commute is the commutation of                         *)
(*    sring_mul (rh_clock_matrix_sring r c) on the letters.                  *)
(*  - The additive map h of RH_CLOCK_WINDOW_WINDOW_MULTILINEAR is a function *)
(*    on matrices mapping matrices to matrices and additive on them.         *)
(*  - The theorems assume FINITE c and letters TT x that are matrices over   *)
(*    c; masked and inserted matrices L are matrices over c; s in            *)
(*    RH_CLOCK_WINDOW_WINDOW_MULTILINEAR is a multiset                       *)
(*    (rh_clock_window_multiset).                                            *)
(*                                                                           *)
(* Priority: prioritize_real (times and thresholds); naturals are typed.     *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_window_slope.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The window in terms of the factors.                                       *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_CANCELLATION_MUL_IN_LEMMA = prove
 (`!(r:R sring) (f:(A->num)->R) g.
        sring_mul (rh_clock_window_series r) f g IN
        sring_carrier (rh_clock_window_series r)`,
  REWRITE_TAC[RH_CLOCK_WINDOW_SERIES; RH_CLOCK_WINDOW_SERIES_OPS_IN]);;

let RH_CLOCK_WINDOW_CANCELLATION_CARRIER_LEMMA = prove
 (`!(r:R sring) (c:C->bool) t u a b (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> rh_clock_window_fast r c t u TT IN
            sring_carrier (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
            rh_clock_window_slow r c t u TT IN
            sring_carrier (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
            rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT IN
            sring_carrier (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
            rh_clock_window_fast_factor r c t u TT IN
            sring_carrier (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
            rh_clock_window_slow_factor r c t u TT IN
            sring_carrier (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
            rh_clock_window_window r c t a b TT IN
            sring_carrier (rh_clock_window_series (rh_clock_matrix_sring r c))`,
  SIMP_TAC[RH_CLOCK_WINDOW_SLOPE_FACTOR_CARRIER_LEMMA;
           rh_clock_window_fast_factor; rh_clock_window_slow_factor;
           rh_clock_window_window; RH_CLOCK_WINDOW_CANCELLATION_MUL_IN_LEMMA]);;

let RH_CLOCK_WINDOW_WINDOW_EQ_FAST = prove
 (`!(r:R sring) (c:C->bool) t a b (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> rh_clock_window_window r c t a b TT =
            sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
              (rh_clock_window_fast r c t a TT)
              (rh_clock_window_fast_factor r c t b TT)`,
  ASM_SMT_TAC[rh_clock_window_window; rh_clock_window_fast_factor; SRING_MUL_ASSOC;
    RH_CLOCK_WINDOW_CANCELLATION_CARRIER_LEMMA]);;

let RH_CLOCK_WINDOW_WINDOW_EQ_SLOW = prove
 (`!(r:R sring) (c:C->bool) t a b (TT:A->C->C->R).
        rh_clock_window_window r c t a b TT =
        sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
          (rh_clock_window_slow_factor r c t a TT)
          (rh_clock_window_slow r c t b TT)`,
  REWRITE_TAC[rh_clock_window_window; rh_clock_window_slow_factor]);;

let RH_CLOCK_WINDOW_FAST_FACTOR_MUL_WINDOW = prove
 (`!(r:R sring) (c:C->bool) t a b (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
              (rh_clock_window_fast_factor r c t a TT)
              (rh_clock_window_window r c t a b TT) =
            rh_clock_window_fast_factor r c t b TT`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_WINDOW_EQ_FAST; SRING_MUL_ASSOC;
    RH_CLOCK_WINDOW_CANCELLATION_CARRIER_LEMMA; RH_CLOCK_WINDOW_FAST_FACTOR_MUL_FAST;
    SRING_MUL_LID]);;

let RH_CLOCK_WINDOW_WINDOW_MUL_FAST = prove
 (`!(r:R sring) (c:C->bool) t a b (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
              (rh_clock_window_window r c t a b TT)
              (rh_clock_window_fast r c t b TT) =
            rh_clock_window_fast r c t a TT`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_CLOCK_WINDOW_WINDOW_EQ_FAST; GSYM SRING_MUL_ASSOC;
    RH_CLOCK_WINDOW_CANCELLATION_CARRIER_LEMMA; RH_CLOCK_WINDOW_FAST_FACTOR_MUL_FAST;
    SRING_MUL_RID]);;

let RH_CLOCK_WINDOW_WINDOW_MUL_SLOW_FACTOR = prove
 (`!(r:R sring) (c:C->bool) t a b (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
              (rh_clock_window_window r c t a b TT)
              (rh_clock_window_slow_factor r c t b TT) =
            rh_clock_window_slow_factor r c t a TT`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_WINDOW_EQ_SLOW; SRING_MUL_ASSOC;
    RH_CLOCK_WINDOW_CANCELLATION_CARRIER_LEMMA; RH_CLOCK_WINDOW_SLOW_MUL_SLOW_FACTOR;
    SRING_MUL_RID]);;

let RH_CLOCK_WINDOW_SLOW_MUL_WINDOW = prove
 (`!(r:R sring) (c:C->bool) t a b (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
              (rh_clock_window_slow r c t a TT)
              (rh_clock_window_window r c t a b TT) =
            rh_clock_window_slow r c t b TT`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_WINDOW_EQ_SLOW; SRING_MUL_ASSOC;
    RH_CLOCK_WINDOW_CANCELLATION_CARRIER_LEMMA; RH_CLOCK_WINDOW_SLOW_MUL_SLOW_FACTOR;
    SRING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The projection terms for slot insertion: rh_clock_window_x (equal to      *)
(* rh_clock_window_mark) and rh_clock_window_y.                              *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_x = new_definition
 `rh_clock_window_x (r:R sring) (c:C->bool) (t:C->real) (u:real)
                    (TT:A->C->C->R) (L:C->C->R) =
        rh_clock_window_cut r c rh_clock_window_side_fast t u 1
          (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
             (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                (rh_clock_window_slow_factor r c t u TT)
                (rh_clock_window_series_const (rh_clock_matrix_sring r c) L))
             (rh_clock_window_slow r c t u TT))`;;

let rh_clock_window_y = new_definition
 `rh_clock_window_y (r:R sring) (c:C->bool) (t:C->real) (u:real)
                    (TT:A->C->C->R) (L:C->C->R) =
        rh_clock_window_cut r c rh_clock_window_side_slow t u 1
          (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
             (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                (rh_clock_window_fast r c t u TT)
                (rh_clock_window_series_const (rh_clock_matrix_sring r c) L))
             (rh_clock_window_fast_factor r c t u TT))`;;

let RH_CLOCK_WINDOW_X_APPLY = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R) L.
        rh_clock_window_x r c t u TT L =
        rh_clock_window_cut r c rh_clock_window_side_fast t u 1
          (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
             (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                (rh_clock_window_slow_factor r c t u TT)
                (rh_clock_window_series_const (rh_clock_matrix_sring r c) L))
             (rh_clock_window_slow r c t u TT))`,
  REWRITE_TAC[rh_clock_window_x]);;

let RH_CLOCK_WINDOW_Y_APPLY = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R) L.
        rh_clock_window_y r c t u TT L =
        rh_clock_window_cut r c rh_clock_window_side_slow t u 1
          (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
             (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                (rh_clock_window_fast r c t u TT)
                (rh_clock_window_series_const (rh_clock_matrix_sring r c) L))
             (rh_clock_window_fast_factor r c t u TT))`,
  REWRITE_TAC[rh_clock_window_y]);;

let RH_CLOCK_WINDOW_CANCELLATION_CONST_LEMMA = prove
 (`!r:R sring.
        (rh_clock_window_series_const r (sring_0 r):(A->num)->R) =
        sring_0 (rh_clock_window_series r) /\
        (!a b. a IN sring_carrier r /\ b IN sring_carrier r
               ==> (rh_clock_window_series_const r (sring_add r a b)
                    :(A->num)->R) =
                   sring_add (rh_clock_window_series r)
                     (rh_clock_window_series_const r a)
                     (rh_clock_window_series_const r b)) /\
        (!a. a IN sring_carrier r
             ==> (rh_clock_window_series_const r a:(A->num)->R) IN
                 sring_carrier (rh_clock_window_series r))`,
  GEN_TAC THEN REWRITE_TAC[RH_CLOCK_WINDOW_SERIES] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_CLOSED; rh_clock_window_series_const;
    rh_clock_window_series_zero; rh_clock_window_series_add; FUN_EQ_THM; SRING_ADD_LZERO;
    SRING_0]);;

let RH_CLOCK_WINDOW_CANCELLATION_SANDWICH_LEMMA = prove
 (`!(r:R sring) (c:C->bool) side t u (P:(A->num)->C->C->R) Q.
        FINITE c /\
        P IN sring_carrier
               (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
        Q IN sring_carrier
               (rh_clock_window_series (rh_clock_matrix_sring r c))
        ==> (!L. L IN rh_clock_matrix r c
                 ==> rh_clock_window_cut r c side t u 1
                       (sring_mul
                          (rh_clock_window_series (rh_clock_matrix_sring r c))
                          (sring_mul
                             (rh_clock_window_series
                                (rh_clock_matrix_sring r c)) P
                             (rh_clock_window_series_const
                                (rh_clock_matrix_sring r c) L)) Q) IN
                     sring_carrier
                       (rh_clock_window_series (rh_clock_matrix_sring r c))) /\
            rh_clock_window_cut r c side t u 1
              (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                 (sring_mul
                    (rh_clock_window_series (rh_clock_matrix_sring r c)) P
                    (rh_clock_window_series_const (rh_clock_matrix_sring r c)
                       (rh_clock_matrix_zero r c))) Q) =
            sring_0 (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
            (!L M. L IN rh_clock_matrix r c /\ M IN rh_clock_matrix r c
                   ==> rh_clock_window_cut r c side t u 1
                         (sring_mul
                            (rh_clock_window_series
                               (rh_clock_matrix_sring r c))
                            (sring_mul
                               (rh_clock_window_series
                                  (rh_clock_matrix_sring r c)) P
                               (rh_clock_window_series_const
                                  (rh_clock_matrix_sring r c)
                                  (rh_clock_matrix_add r c L M))) Q) =
                       sring_add
                         (rh_clock_window_series (rh_clock_matrix_sring r c))
                         (rh_clock_window_cut r c side t u 1
                            (sring_mul
                               (rh_clock_window_series
                                  (rh_clock_matrix_sring r c))
                               (sring_mul
                                  (rh_clock_window_series
                                     (rh_clock_matrix_sring r c)) P
                                  (rh_clock_window_series_const
                                     (rh_clock_matrix_sring r c) L)) Q))
                         (rh_clock_window_cut r c side t u 1
                            (sring_mul
                               (rh_clock_window_series
                                  (rh_clock_matrix_sring r c))
                               (sring_mul
                                  (rh_clock_window_series
                                     (rh_clock_matrix_sring r c)) P
                                  (rh_clock_window_series_const
                                     (rh_clock_matrix_sring r c) M)) Q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `side:rh_clock_window_side`;
                 `t:C->real`; `u:real`; `1`] RH_CLOCK_WINDOW_CUT_ADDITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP RH_CLOCK_MATRIX_SRING th)]) THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_CANCELLATION_CONST_LEMMA; RH_CLOCK_WINDOW_CANCELLATION_MUL_IN_LEMMA;
    SRING_MUL_RZERO; SRING_MUL_LZERO; SRING_ADD_LDISTRIB; SRING_ADD_RDISTRIB]);;

let RH_CLOCK_WINDOW_X_ADDITIVE = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> (!L. L IN rh_clock_matrix r c
                 ==> rh_clock_window_x r c t u TT L IN
                     sring_carrier
                       (rh_clock_window_series (rh_clock_matrix_sring r c))) /\
            rh_clock_window_x r c t u TT (rh_clock_matrix_zero r c) =
            sring_0 (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
            (!L M. L IN rh_clock_matrix r c /\ M IN rh_clock_matrix r c
                   ==> rh_clock_window_x r c t u TT
                         (rh_clock_matrix_add r c L M) =
                       sring_add
                         (rh_clock_window_series (rh_clock_matrix_sring r c))
                         (rh_clock_window_x r c t u TT L)
                         (rh_clock_window_x r c t u TT M))`,
  ASM_SMT_TAC[rh_clock_window_x; RH_CLOCK_WINDOW_CANCELLATION_SANDWICH_LEMMA;
    RH_CLOCK_WINDOW_CANCELLATION_CARRIER_LEMMA]);;

let RH_CLOCK_WINDOW_Y_ADDITIVE = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> (!L. L IN rh_clock_matrix r c
                 ==> rh_clock_window_y r c t u TT L IN
                     sring_carrier
                       (rh_clock_window_series (rh_clock_matrix_sring r c))) /\
            rh_clock_window_y r c t u TT (rh_clock_matrix_zero r c) =
            sring_0 (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
            (!L M. L IN rh_clock_matrix r c /\ M IN rh_clock_matrix r c
                   ==> rh_clock_window_y r c t u TT
                         (rh_clock_matrix_add r c L M) =
                       sring_add
                         (rh_clock_window_series (rh_clock_matrix_sring r c))
                         (rh_clock_window_y r c t u TT L)
                         (rh_clock_window_y r c t u TT M))`,
  ASM_SMT_TAC[rh_clock_window_y; RH_CLOCK_WINDOW_CANCELLATION_SANDWICH_LEMMA;
    RH_CLOCK_WINDOW_CANCELLATION_CARRIER_LEMMA]);;

(* ------------------------------------------------------------------------- *)
(* Masking the inserted matrix.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_CANCELLATION_MUL_LEFT_LEMMA = prove
 (`!(r:R sring) (c:C->bool) side t u n (f:(A->num)->C->C->R) g.
        FINITE c /\
        f IN sring_carrier
               (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
        g IN sring_carrier
               (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
        rh_clock_window_on_side r c side t u 0 f /\
        rh_clock_window_on_side r c side t u n g
        ==> rh_clock_window_on_side r c side t u n
              (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                 f g)`,
  ASM_SMT_TAC[rh_clock_window_on_side; RH_CLOCK_WINDOW_SERIES_GRADED_MUL_LEFT;
    RH_CLOCK_WINDOW_SLOPE_GRADING; RH_CLOCK_WINDOW_SLOPE_GRADED_MONOID]);;

let RH_CLOCK_WINDOW_CANCELLATION_MUL_RIGHT_LEMMA = prove
 (`!(r:R sring) (c:C->bool) side t u n (f:(A->num)->C->C->R) g.
        FINITE c /\
        f IN sring_carrier
               (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
        g IN sring_carrier
               (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
        rh_clock_window_on_side r c side t u n f /\
        rh_clock_window_on_side r c side t u 0 g
        ==> rh_clock_window_on_side r c side t u n
              (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                 f g)`,
  ASM_SMT_TAC[rh_clock_window_on_side; RH_CLOCK_WINDOW_SERIES_GRADED_MUL_RIGHT;
    RH_CLOCK_WINDOW_SLOPE_GRADING; RH_CLOCK_WINDOW_SLOPE_GRADED_MONOID]);;

let RH_CLOCK_WINDOW_CANCELLATION_ON_CONST_LEMMA = prove
 (`!(r:R sring) (c:C->bool) side t u n M.
        FINITE c /\ M IN rh_clock_window_slope r c side t u n
        ==> rh_clock_window_on_side r c side t u n
              (rh_clock_window_series_const (rh_clock_matrix_sring r c) M
               :(A->num)->C->C->R)`,
  ASM_SMT_TAC[rh_clock_window_on_side; RH_CLOCK_WINDOW_SERIES_GRADED_CONST;
    RH_CLOCK_WINDOW_SLOPE_GRADING]);;

let RH_CLOCK_WINDOW_CANCELLATION_CONST_IN_LEMMA = prove
 (`!(r:R sring) (c:C->bool) M.
        FINITE c /\ M IN rh_clock_matrix r c
        ==> (rh_clock_window_series_const (rh_clock_matrix_sring r c) M
             :(A->num)->C->C->R) IN
            sring_carrier (rh_clock_window_series (rh_clock_matrix_sring r c))`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_CANCELLATION_CONST_LEMMA; RH_CLOCK_MATRIX_SRING]);;

let RH_CLOCK_WINDOW_CANCELLATION_MASK_LEMMA = prove
 (`!(r:R sring) (c:C->bool) p L.
        L IN rh_clock_matrix r c
        ==> rh_clock_mask r c p L =
            rh_clock_matrix_add r c L
              (rh_clock_mask r c (\i j. ~p i j) (rh_clock_matrix_neg r c L)) /\
            rh_clock_mask r c (\i j. ~p i j) (rh_clock_matrix_neg r c L) IN
            rh_clock_matrix r c /\
            (!i j. i IN c /\ j IN c /\
                   ~(rh_clock_mask r c (\i j. ~p i j) (rh_clock_matrix_neg r c L)
                       i j = sring_0 r)
                   ==> ~p i j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_MASK; RH_CLOCK_MATRIX_OPS_IN] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:R sring`; `c:C->bool`] RH_CLOCK_MATRIX_EQ_ENTRIES) THEN
    ASM_SMT_TAC[RH_CLOCK_MASK; RH_CLOCK_MATRIX_OPS_IN; RH_CLOCK_MASK_APPLY; RH_CLOCK_MATRIX_APPLY;
      RH_CLOCK_MATRIX_IN; SRING_ADD_RZERO; SRING_ADD_RNEG];
    ASM_SMT_TAC[RH_CLOCK_MASK_APPLY]]);;

let RH_CLOCK_WINDOW_CANCELLATION_X_ZERO_LEMMA = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R) D.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        D IN rh_clock_window_slope r c rh_clock_window_side_slow t u 1
        ==> rh_clock_window_x r c t u TT D =
            sring_0 (rh_clock_window_series (rh_clock_matrix_sring r c))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_clock_window_x] THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_ON_SIDE_CUT_FAST THEN
  ASM_REWRITE_TAC[RH_CLOCK_WINDOW_CANCELLATION_MUL_IN_LEMMA] THEN
  SUBGOAL_THEN `D IN rh_clock_matrix (r:R sring) (c:C->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `D IN rh_clock_window_slope (r:R sring) (c:C->bool)
                        rh_clock_window_side_slow t u 1` THEN
    SIMP_TAC[rh_clock_window_slope; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_CANCELLATION_MUL_RIGHT_LEMMA;
    RH_CLOCK_WINDOW_CANCELLATION_MUL_IN_LEMMA; RH_CLOCK_WINDOW_CANCELLATION_CARRIER_LEMMA;
    RH_CLOCK_WINDOW_ON_SIDE_SLOW; RH_CLOCK_WINDOW_CANCELLATION_MUL_LEFT_LEMMA;
    RH_CLOCK_WINDOW_ON_SIDE_SLOW_FACTOR; RH_CLOCK_WINDOW_CANCELLATION_CONST_IN_LEMMA;
    RH_CLOCK_WINDOW_CANCELLATION_ON_CONST_LEMMA]);;

let RH_CLOCK_WINDOW_CANCELLATION_Y_ZERO_LEMMA = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R) D.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        D IN rh_clock_window_slope r c rh_clock_window_side_fast t u 1
        ==> rh_clock_window_y r c t u TT D =
            sring_0 (rh_clock_window_series (rh_clock_matrix_sring r c))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_clock_window_y] THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_ON_SIDE_CUT_SLOW THEN
  ASM_REWRITE_TAC[RH_CLOCK_WINDOW_CANCELLATION_MUL_IN_LEMMA] THEN
  SUBGOAL_THEN `D IN rh_clock_matrix (r:R sring) (c:C->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `D IN rh_clock_window_slope (r:R sring) (c:C->bool)
                        rh_clock_window_side_fast t u 1` THEN
    SIMP_TAC[rh_clock_window_slope; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_CANCELLATION_MUL_RIGHT_LEMMA;
    RH_CLOCK_WINDOW_CANCELLATION_MUL_IN_LEMMA; RH_CLOCK_WINDOW_CANCELLATION_CARRIER_LEMMA;
    RH_CLOCK_WINDOW_ON_SIDE_FAST_FACTOR; RH_CLOCK_WINDOW_CANCELLATION_MUL_LEFT_LEMMA;
    RH_CLOCK_WINDOW_ON_SIDE_FAST; RH_CLOCK_WINDOW_CANCELLATION_CONST_IN_LEMMA;
    RH_CLOCK_WINDOW_CANCELLATION_ON_CONST_LEMMA]);;

let RH_CLOCK_WINDOW_X_MASK = prove
 (`!(r:R sring) (c:C->bool) t u a (TT:A->C->C->R) L.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        L IN rh_clock_matrix r c /\ a <= u
        ==> rh_clock_window_x r c t u TT
              (rh_clock_mask r c (\i j. a <= t i - t j) L) =
            rh_clock_window_x r c t u TT L`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`;
                 `\i j. (a:real) <= (t:C->real) i - t j`;
                 `L:C->C->R`] RH_CLOCK_WINDOW_CANCELLATION_MASK_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_X_ADDITIVE] THEN
  W(fun (_,w) -> SUBGOAL_THEN (mk_eq(rand(lhand w),
     `sring_0 (rh_clock_window_series (rh_clock_matrix_sring (r:R sring)
                                                             (c:C->bool)))
      :(A->num)->C->C->R`)) SUBST1_TAC) THENL
   [ALL_TAC; MATCH_MP_TAC SRING_ADD_RZERO THEN ASM_SIMP_TAC[RH_CLOCK_WINDOW_X_ADDITIVE]] THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_CANCELLATION_X_ZERO_LEMMA THEN
  ASM_SIMP_TAC[rh_clock_window_slope; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_clock_window_side_possible; rh_clock_window_side_allows] THEN
  ASM_SMT_TAC[]);;

let RH_CLOCK_WINDOW_Y_MASK = prove
 (`!(r:R sring) (c:C->bool) t u b (TT:A->C->C->R) L.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        L IN rh_clock_matrix r c /\ u <= b
        ==> rh_clock_window_y r c t u TT
              (rh_clock_mask r c (\i j. t i - t j < b) L) =
            rh_clock_window_y r c t u TT L`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`;
                 `\i j. (t:C->real) i - t j < b`;
                 `L:C->C->R`] RH_CLOCK_WINDOW_CANCELLATION_MASK_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_Y_ADDITIVE] THEN
  W(fun (_,w) -> SUBGOAL_THEN (mk_eq(rand(lhand w),
     `sring_0 (rh_clock_window_series (rh_clock_matrix_sring (r:R sring)
                                                             (c:C->bool)))
      :(A->num)->C->C->R`)) SUBST1_TAC) THENL
   [ALL_TAC; MATCH_MP_TAC SRING_ADD_RZERO THEN ASM_SIMP_TAC[RH_CLOCK_WINDOW_Y_ADDITIVE]] THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_CANCELLATION_Y_ZERO_LEMMA THEN
  ASM_SIMP_TAC[rh_clock_window_slope; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_clock_window_side_possible; rh_clock_window_side_allows] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Insertion of a slot: X = F^-1 F' and Y = S' S^-1 at the marked letter.    *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_CANCELLATION_CORE_LEMMA = prove
 (`!(S:B sring) f sl ff sf de dff dsf.
        f IN sring_carrier S /\ sl IN sring_carrier S /\
        ff IN sring_carrier S /\ sf IN sring_carrier S /\
        dff IN sring_carrier S /\ dsf IN sring_carrier S /\
        sring_mul S f ff = sring_1 S /\ sring_mul S sf sl = sring_1 S /\
        de = sring_add S (sring_mul S dff sf) (sring_mul S ff dsf)
        ==> sring_mul S (sring_mul S f de) sl =
            sring_add S (sring_mul S f dff) (sring_mul S dsf sl)`,
  ASM_SMT_TAC[SRING_ADD_LDISTRIB; SRING_ADD_RDISTRIB; SRING_MUL; SRING_MUL_ASSOC; SRING_MUL_RID;
    SRING_MUL_LID]);;

let RH_CLOCK_WINDOW_CANCELLATION_ALG_X_LEMMA = prove
 (`!(S:B sring) f e sl ff sf ct de dff dsf.
        f IN sring_carrier S /\ e IN sring_carrier S /\
        sl IN sring_carrier S /\ ff IN sring_carrier S /\
        ct IN sring_carrier S /\ dff IN sring_carrier S /\
        dsf IN sring_carrier S /\
        sf = sring_mul S f e /\ sring_mul S f ff = sring_1 S /\
        sring_mul S sf sl = sring_1 S /\ sring_mul S e ct = de /\
        de = sring_add S (sring_mul S dff sf) (sring_mul S ff dsf)
        ==> sring_mul S (sring_mul S sf ct) sl =
            sring_add S (sring_mul S f dff) (sring_mul S dsf sl)`,
  ASM_SMT_TAC[SRING_MUL_ASSOC; RH_CLOCK_WINDOW_CANCELLATION_CORE_LEMMA; SRING_MUL]);;

let RH_CLOCK_WINDOW_CANCELLATION_ALG_Y_LEMMA = prove
 (`!(S:B sring) f e sl ff sf ct de dff dsf.
        f IN sring_carrier S /\ e IN sring_carrier S /\
        sl IN sring_carrier S /\ sf IN sring_carrier S /\
        ct IN sring_carrier S /\ dff IN sring_carrier S /\
        dsf IN sring_carrier S /\
        ff = sring_mul S e sl /\ sring_mul S f ff = sring_1 S /\
        sring_mul S sf sl = sring_1 S /\ sring_mul S ct e = de /\
        de = sring_add S (sring_mul S dff sf) (sring_mul S ff dsf)
        ==> sring_mul S (sring_mul S f ct) ff =
            sring_add S (sring_mul S f dff) (sring_mul S dsf sl)`,
  ASM_SMT_TAC[SRING_MUL_ASSOC; SRING_MUL; RH_CLOCK_WINDOW_CANCELLATION_CORE_LEMMA]);;

let RH_CLOCK_WINDOW_CANCELLATION_D_LEMMA = prove
 (`!(r:R sring) (x:A) (f:(A->num)->R) g.
        f IN sring_carrier (rh_clock_window_series r) /\
        g IN sring_carrier (rh_clock_window_series r)
        ==> rh_clock_window_series_d x f IN
            sring_carrier (rh_clock_window_series r) /\
            rh_clock_window_series_d x
              (sring_mul (rh_clock_window_series r) f g) =
            sring_add (rh_clock_window_series r)
              (sring_mul (rh_clock_window_series r)
                 (rh_clock_window_series_d x f) g)
              (sring_mul (rh_clock_window_series r) f
                 (rh_clock_window_series_d x g))`,
  SIMP_TAC[RH_CLOCK_WINDOW_SERIES; RH_CLOCK_WINDOW_SERIES_D_MUL;
           RH_CLOCK_WINDOW_SERIES_CLOSED]);;

let RH_CLOCK_WINDOW_CANCELLATION_D_IN_LEMMA = prove
 (`!(r:R sring) (x:A) (f:(A->num)->R).
        f IN sring_carrier (rh_clock_window_series r)
        ==> rh_clock_window_series_d x f IN
            sring_carrier (rh_clock_window_series r)`,
  SIMP_TAC[RH_CLOCK_WINDOW_SERIES; RH_CLOCK_WINDOW_SERIES_CLOSED]);;

let RH_CLOCK_WINDOW_CANCELLATION_EXPO_LEMMA = prove
 (`!(r:R sring) (c:C->bool) (TT:A->C->C->R) x.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        (!x y. sring_mul (rh_clock_matrix_sring r c) (TT x) (TT y) =
               sring_mul (rh_clock_matrix_sring r c) (TT y) (TT x))
        ==> sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
              (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT)
              (rh_clock_window_series_const (rh_clock_matrix_sring r c)
                 (TT x)) =
            rh_clock_window_series_d x
              (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT) /\
            sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
              (rh_clock_window_series_const (rh_clock_matrix_sring r c)
                 (TT x))
              (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT) =
            rh_clock_window_series_d x
              (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES; RH_CLOCK_WINDOW_SERIES_D_EXPO;
    RH_CLOCK_WINDOW_SERIES_D_EXPO_PRIME; RH_CLOCK_MATRIX_SRING]);;

let RH_CLOCK_WINDOW_INSERTION = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R) x.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        (!x y. sring_mul (rh_clock_matrix_sring r c) (TT x) (TT y) =
               sring_mul (rh_clock_matrix_sring r c) (TT y) (TT x))
        ==> rh_clock_window_x r c t u TT (TT x) =
            sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
              (rh_clock_window_fast r c t u TT)
              (rh_clock_window_series_d x
                 (rh_clock_window_fast_factor r c t u TT)) /\
            rh_clock_window_y r c t u TT (TT x) =
            sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
              (rh_clock_window_series_d x
                 (rh_clock_window_slow_factor r c t u TT))
              (rh_clock_window_slow r c t u TT)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_CANCELLATION_EXPO_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_clock_window_series_d (x:A) (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT) = sring_add (rh_clock_window_series (rh_clock_matrix_sring (r:R sring) (c:C->bool))) (sring_mul (rh_clock_window_series (rh_clock_matrix_sring (r:R sring) (c:C->bool))) (rh_clock_window_series_d (x:A) (rh_clock_window_fast_factor r c t u TT)) (rh_clock_window_slow_factor r c t u TT)) (sring_mul (rh_clock_window_series (rh_clock_matrix_sring (r:R sring) (c:C->bool))) (rh_clock_window_fast_factor r c t u TT) (rh_clock_window_series_d (x:A) (rh_clock_window_slow_factor r c t u TT)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_WINDOW_FACTORIZATION; RH_CLOCK_WINDOW_CANCELLATION_D_LEMMA;
     RH_CLOCK_WINDOW_CANCELLATION_CARRIER_LEMMA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_clock_window_on_side r c rh_clock_window_side_fast t u 1
      (sring_mul (rh_clock_window_series (rh_clock_matrix_sring (r:R sring) (c:C->bool))) (rh_clock_window_fast r c (t:C->real) (u:real) (TT:A->C->C->R)) (rh_clock_window_series_d (x:A) (rh_clock_window_fast_factor r c t u TT))) /\
    rh_clock_window_on_side r c rh_clock_window_side_slow t u 1
      (sring_mul (rh_clock_window_series (rh_clock_matrix_sring (r:R sring) (c:C->bool))) (rh_clock_window_series_d (x:A) (rh_clock_window_slow_factor r c t u TT)) (rh_clock_window_slow r c t u TT))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_CLOCK_WINDOW_CANCELLATION_MUL_LEFT_LEMMA;
      RH_CLOCK_WINDOW_CANCELLATION_CARRIER_LEMMA; RH_CLOCK_WINDOW_CANCELLATION_D_IN_LEMMA;
      RH_CLOCK_WINDOW_ON_SIDE_FAST; RH_CLOCK_WINDOW_ON_SIDE_DERIVATIVE;
      RH_CLOCK_WINDOW_ON_SIDE_FAST_FACTOR; RH_CLOCK_WINDOW_CANCELLATION_MUL_RIGHT_LEMMA;
      RH_CLOCK_WINDOW_ON_SIDE_SLOW; RH_CLOCK_WINDOW_ON_SIDE_SLOW_FACTOR];
    ALL_TAC] THEN
  MAP_EVERY (fun sd -> ASSUME_TAC(el 2 (CONJUNCTS(MATCH_MP
     (ISPECL [`r:R sring`; `c:C->bool`; sd; `t:C->real`; `u:real`; `1`]
        (INST_TYPE [`:A`,`:A`] RH_CLOCK_WINDOW_CUT_ADDITIVE))
     (ASSUME `FINITE (c:C->bool)`)))))
   [`rh_clock_window_side_fast`; `rh_clock_window_side_slow`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_clock_window_x] THEN
    SUBGOAL_THEN
     `sring_mul (rh_clock_window_series (rh_clock_matrix_sring (r:R sring) (c:C->bool))) (sring_mul (rh_clock_window_series (rh_clock_matrix_sring (r:R sring) (c:C->bool))) (rh_clock_window_slow_factor r c t u TT) (rh_clock_window_series_const (rh_clock_matrix_sring r c) (TT x))) (rh_clock_window_slow r c t u TT) = sring_add (rh_clock_window_series (rh_clock_matrix_sring (r:R sring) (c:C->bool))) (sring_mul (rh_clock_window_series (rh_clock_matrix_sring (r:R sring) (c:C->bool))) (rh_clock_window_fast r c (t:C->real) (u:real) (TT:A->C->C->R)) (rh_clock_window_series_d (x:A) (rh_clock_window_fast_factor r c t u TT))) (sring_mul (rh_clock_window_series (rh_clock_matrix_sring (r:R sring) (c:C->bool))) (rh_clock_window_series_d (x:A) (rh_clock_window_slow_factor r c t u TT)) (rh_clock_window_slow r c t u TT))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RH_CLOCK_WINDOW_CANCELLATION_ALG_X_LEMMA THEN
      MAP_EVERY EXISTS_TAC
       [`rh_clock_window_series_expo (rh_clock_matrix_sring (r:R sring) (c:C->bool)) (TT:A->C->C->R)`; `rh_clock_window_fast_factor (r:R sring) (c:C->bool) (t:C->real) (u:real) (TT:A->C->C->R)`; `rh_clock_window_series_d (x:A) (rh_clock_window_series_expo (rh_clock_matrix_sring (r:R sring) (c:C->bool)) (TT:A->C->C->R))`] THEN
      ASM_SIMP_TAC[RH_CLOCK_WINDOW_CANCELLATION_CARRIER_LEMMA;
        RH_CLOCK_WINDOW_CANCELLATION_D_IN_LEMMA; RH_CLOCK_WINDOW_CANCELLATION_CONST_IN_LEMMA;
        RH_CLOCK_WINDOW_FAST_MUL_FAST_FACTOR; RH_CLOCK_WINDOW_SLOW_FACTOR_MUL_SLOW;
        rh_clock_window_slow_factor];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_CLOCK_WINDOW_CANCELLATION_MUL_IN_LEMMA; RH_CLOCK_WINDOW_ON_SIDE_CUT_EQ;
      RH_CLOCK_WINDOW_ON_SIDE_CUT_FAST; SRING_ADD_RZERO];
    REWRITE_TAC[rh_clock_window_y] THEN
    SUBGOAL_THEN
     `sring_mul (rh_clock_window_series (rh_clock_matrix_sring (r:R sring) (c:C->bool))) (sring_mul (rh_clock_window_series (rh_clock_matrix_sring (r:R sring) (c:C->bool))) (rh_clock_window_fast r c (t:C->real) (u:real) (TT:A->C->C->R)) (rh_clock_window_series_const (rh_clock_matrix_sring r c) (TT x))) (rh_clock_window_fast_factor r c t u TT) = sring_add (rh_clock_window_series (rh_clock_matrix_sring (r:R sring) (c:C->bool))) (sring_mul (rh_clock_window_series (rh_clock_matrix_sring (r:R sring) (c:C->bool))) (rh_clock_window_fast r c (t:C->real) (u:real) (TT:A->C->C->R)) (rh_clock_window_series_d (x:A) (rh_clock_window_fast_factor r c t u TT))) (sring_mul (rh_clock_window_series (rh_clock_matrix_sring (r:R sring) (c:C->bool))) (rh_clock_window_series_d (x:A) (rh_clock_window_slow_factor r c t u TT)) (rh_clock_window_slow r c t u TT))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RH_CLOCK_WINDOW_CANCELLATION_ALG_Y_LEMMA THEN
      MAP_EVERY EXISTS_TAC
       [`rh_clock_window_series_expo (rh_clock_matrix_sring (r:R sring) (c:C->bool)) (TT:A->C->C->R)`; `rh_clock_window_slow_factor (r:R sring) (c:C->bool) (t:C->real) (u:real) (TT:A->C->C->R)`; `rh_clock_window_series_d (x:A) (rh_clock_window_series_expo (rh_clock_matrix_sring (r:R sring) (c:C->bool)) (TT:A->C->C->R))`] THEN
      ASM_SIMP_TAC[RH_CLOCK_WINDOW_CANCELLATION_CARRIER_LEMMA;
        RH_CLOCK_WINDOW_CANCELLATION_D_IN_LEMMA; RH_CLOCK_WINDOW_CANCELLATION_CONST_IN_LEMMA;
        RH_CLOCK_WINDOW_FAST_MUL_FAST_FACTOR; RH_CLOCK_WINDOW_SLOW_FACTOR_MUL_SLOW;
        rh_clock_window_fast_factor];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_CLOCK_WINDOW_CANCELLATION_MUL_IN_LEMMA; RH_CLOCK_WINDOW_ON_SIDE_CUT_EQ;
      RH_CLOCK_WINDOW_ON_SIDE_CUT_SLOW; SRING_ADD_LZERO]]);;

let RH_CLOCK_WINDOW_CANCELLATION_ALG_FAST_LEMMA = prove
 (`!(S:B sring) w fb dffb fa dffa ffa dw.
        w IN sring_carrier S /\ fb IN sring_carrier S /\
        dffb IN sring_carrier S /\ fa IN sring_carrier S /\
        dffa IN sring_carrier S /\ ffa IN sring_carrier S /\
        dw IN sring_carrier S /\
        sring_mul S w fb = fa /\
        dffb = sring_add S (sring_mul S dffa w) (sring_mul S ffa dw) /\
        sring_mul S fa ffa = sring_1 S
        ==> dw = sring_sub S (sring_mul S w (sring_mul S fb dffb))
                             (sring_mul S (sring_mul S fa dffa) w)`,
  ASM_SMT_TAC[SRING_MUL_ASSOC; SRING_ADD_LDISTRIB; SRING_MUL; SRING_MUL_LID;
    SRING_EQ_SUB_LADD; SRING_ADD_SYM]);;

let RH_CLOCK_WINDOW_CANCELLATION_ALG_SLOW_LEMMA = prove
 (`!(S:B sring) w dsfa sla dsfb slb sfb dw.
        w IN sring_carrier S /\ dsfa IN sring_carrier S /\
        sla IN sring_carrier S /\ dsfb IN sring_carrier S /\
        slb IN sring_carrier S /\ sfb IN sring_carrier S /\
        dw IN sring_carrier S /\
        sring_mul S sla w = slb /\
        dsfa = sring_add S (sring_mul S dw sfb) (sring_mul S w dsfb) /\
        sring_mul S sfb slb = sring_1 S
        ==> dw = sring_sub S (sring_mul S (sring_mul S dsfa sla) w)
                             (sring_mul S w (sring_mul S dsfb slb))`,
  ASM_SMT_TAC[SRING_MUL_ASSOC; SRING_ADD_RDISTRIB; SRING_MUL; SRING_MUL_RID;
    SRING_EQ_SUB_LADD]);;

let RH_CLOCK_WINDOW_D_WINDOW_FAST = prove
 (`!(r:R sring) (c:C->bool) t a b (TT:A->C->C->R) x.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        (!x y. sring_mul (rh_clock_matrix_sring r c) (TT x) (TT y) =
               sring_mul (rh_clock_matrix_sring r c) (TT y) (TT x))
        ==> rh_clock_window_series_d x (rh_clock_window_window r c t a b TT) =
            sring_sub (rh_clock_window_series (rh_clock_matrix_sring r c))
              (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                 (rh_clock_window_window r c t a b TT)
                 (rh_clock_window_x r c t b TT (TT x)))
              (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                 (rh_clock_window_x r c t a TT (TT x))
                 (rh_clock_window_window r c t a b TT))`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_INSERTION; RH_CLOCK_WINDOW_CANCELLATION_ALG_FAST_LEMMA;
    RH_CLOCK_WINDOW_CANCELLATION_CARRIER_LEMMA; RH_CLOCK_WINDOW_CANCELLATION_D_IN_LEMMA;
    RH_CLOCK_WINDOW_WINDOW_MUL_FAST; RH_CLOCK_WINDOW_FAST_MUL_FAST_FACTOR;
    RH_CLOCK_WINDOW_FAST_FACTOR_MUL_WINDOW; RH_CLOCK_WINDOW_CANCELLATION_D_LEMMA]);;

let RH_CLOCK_WINDOW_D_WINDOW_SLOW = prove
 (`!(r:R sring) (c:C->bool) t a b (TT:A->C->C->R) x.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        (!x y. sring_mul (rh_clock_matrix_sring r c) (TT x) (TT y) =
               sring_mul (rh_clock_matrix_sring r c) (TT y) (TT x))
        ==> rh_clock_window_series_d x (rh_clock_window_window r c t a b TT) =
            sring_sub (rh_clock_window_series (rh_clock_matrix_sring r c))
              (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                 (rh_clock_window_y r c t a TT (TT x))
                 (rh_clock_window_window r c t a b TT))
              (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                 (rh_clock_window_window r c t a b TT)
                 (rh_clock_window_y r c t b TT (TT x)))`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_INSERTION; RH_CLOCK_WINDOW_CANCELLATION_ALG_SLOW_LEMMA;
    RH_CLOCK_WINDOW_CANCELLATION_CARRIER_LEMMA; RH_CLOCK_WINDOW_SLOW_MUL_WINDOW;
      RH_CLOCK_WINDOW_SLOW_FACTOR_MUL_SLOW;
    RH_CLOCK_WINDOW_WINDOW_MUL_SLOW_FACTOR; RH_CLOCK_WINDOW_CANCELLATION_D_LEMMA]);;

(* ------------------------------------------------------------------------- *)
(* Multilinearity in the inserted letter and the template formula.           *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_CANCELLATION_SWAP_LEMMA = prove
 (`!(S:B sring) a b c d.
        a IN sring_carrier S /\ b IN sring_carrier S /\
        c IN sring_carrier S /\ d IN sring_carrier S
        ==> sring_add S (sring_add S a b) (sring_add S c d) =
            sring_add S (sring_add S a c) (sring_add S b d)`,
  ASM_SMT_TAC[SRING_ADD_ASSOC; SRING_ADD; SRING_ADD_SYM]);;

let RH_CLOCK_WINDOW_CANCELLATION_ALG_ADD_LEMMA = prove
 (`!(S:B sring) w p q p' q'.
        w IN sring_carrier S /\ p IN sring_carrier S /\ q IN sring_carrier S /\
        p' IN sring_carrier S /\ q' IN sring_carrier S
        ==> sring_sub S (sring_mul S w (sring_add S p q))
                        (sring_mul S (sring_add S p' q') w) =
            sring_add S (sring_sub S (sring_mul S w p) (sring_mul S p' w))
                        (sring_sub S (sring_mul S w q) (sring_mul S q' w))`,
  ASM_SMT_TAC[SRING_ADD_LDISTRIB; SRING_ADD_RDISTRIB; sring_sub; SRING_NEG_ADD; SRING_MUL;
    RH_CLOCK_WINDOW_CANCELLATION_SWAP_LEMMA; SRING_NEG]);;

let RH_CLOCK_WINDOW_WINDOW_MULTILINEAR = prove
 (`!(r:R sring) (c:C->bool) t a b (TT:A->C->C->R) s.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        (!x y. sring_mul (rh_clock_matrix_sring r c) (TT x) (TT y) =
               sring_mul (rh_clock_matrix_sring r c) (TT y) (TT x)) /\
        rh_clock_window_multiset s
        ==> ?h:(C->C->R)->(C->C->R).
                (!L. L IN rh_clock_matrix r c
                     ==> h L IN rh_clock_matrix r c) /\
                (!L M. L IN rh_clock_matrix r c /\ M IN rh_clock_matrix r c
                       ==> h (rh_clock_matrix_add r c L M) =
                           rh_clock_matrix_add r c (h L) (h M)) /\
                (!x. rh_clock_window_series_coeff
                       (rh_clock_window_mset_cons x s)
                       (rh_clock_window_window r c t a b TT) =
                     h (TT x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `\L. rh_clock_window_series_coeff (s:A->num)
          (sring_sub (rh_clock_window_series (rh_clock_matrix_sring r c))
             (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                (rh_clock_window_window r c t a b TT)
                (rh_clock_window_x r c t b TT L))
             (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                (rh_clock_window_x r c t a TT L)
                (rh_clock_window_window (r:R sring) (c:C->bool) (t:C->real)
                   (a:real) (b:real) (TT:A->C->C->R))))` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `t:C->real`; `b:real`;
                 `TT:A->C->C->R`] RH_CLOCK_WINDOW_X_ADDITIVE) THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `t:C->real`; `a:real`;
                 `TT:A->C->C->R`] RH_CLOCK_WINDOW_X_ADDITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    ASSUME_TAC)) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_WINDOW_SLOPE_COEFF_MATRIX_LEMMA; SRING_SUB;
     RH_CLOCK_WINDOW_CANCELLATION_MUL_IN_LEMMA];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[RH_CLOCK_WINDOW_CANCELLATION_ALG_ADD_LEMMA;
      RH_CLOCK_WINDOW_CANCELLATION_CARRIER_LEMMA; RH_CLOCK_WINDOW_SERIES;
      RH_CLOCK_WINDOW_SERIES_COEFF_ADD; RH_CLOCK_MATRIX_SRING];
    ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_D; RH_CLOCK_WINDOW_D_WINDOW_FAST]]);;

let RH_CLOCK_WINDOW_CANCELLATION_MARK_LEMMA = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R) L.
        rh_clock_window_mark r c t u TT L = rh_clock_window_x r c t u TT L`,
  REWRITE_TAC[rh_clock_window_mark; rh_clock_window_x;
              rh_clock_window_slow_factor]);;

let RH_CLOCK_WINDOW_INSERT_WINDOW_EQ = prove
 (`!(r:R sring) (c:C->bool) t a b (TT:A->C->C->R) x.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        (!x y. sring_mul (rh_clock_matrix_sring r c) (TT x) (TT y) =
               sring_mul (rh_clock_matrix_sring r c) (TT y) (TT x)) /\
        a <= b
        ==> rh_clock_window_insert_window r c t a b TT x =
            rh_clock_window_series_d x (rh_clock_window_window r c t a b TT)`,
  ASM_SIMP_TAC[rh_clock_window_insert_window; LET_DEF; LET_END_DEF;
    RH_CLOCK_WINDOW_CANCELLATION_MARK_LEMMA; RH_CLOCK_WINDOW_X_MASK; REAL_LE_REFL;
    RH_CLOCK_WINDOW_D_WINDOW_FAST]);;
