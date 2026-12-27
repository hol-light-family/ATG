(* ========================================================================= *)
(* A bend with independently variable affine pieces: a small convex PL       *)
(* addend on an interval whose pieces have centers, attain the maximum only  *)
(* close to their centers, and keep these properties under small             *)
(* independent perturbations of the intercepts.                              *)
(*                                                                           *)
(* Encoding. A bend is a record of the polymorphic type                      *)
(* (A)rh_activation_gain_bend, built by rh_activation_gain_bend_mk from the  *)
(* index set (a set of type A), center, slope, intercept (functions on A,    *)
(* relevant on the index set) and main; the accessors are                    *)
(* rh_activation_gain_bend_i, _center, _slope, _intercept and _main. The     *)
(* predicate rh_activation_gain_bend b says that the record b is a bend:     *)
(* its index set is finite and contains main. The index type is chosen       *)
(* where a bend is used; the tents of RH/rh_activation_sensor_tent.ml are    *)
(* indexed by the type idx, so A = idx is the natural choice there.          *)
(* Perturbations theta are functions A -> real (relevant on the index set).  *)
(* That a property holds for all small perturbations is written: for some    *)
(* e > 0, for every theta with abs(theta i) < e on the index set. The        *)
(* finite supremum over the index set is sup of the image.                   *)
(*                                                                           *)
(* RH_ACTIVATION_GAIN_BEND_EXISTS_VALID is stated for every infinite index   *)
(* type A; it also gives rh_activation_gain_bend b. The lemmas need          *)
(* rh_activation_gain_bend b (finite nonempty index set) and i in the index  *)
(* set. RH_ACTIVATION_GAIN_BEND_VALID_VALUE_MEM is stated as two             *)
(* inequalities.                                                             *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/transcendentals.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The record and its validity.                                              *)
(* ------------------------------------------------------------------------- *)

let rh_activation_gain_bend_INDUCT,rh_activation_gain_bend_RECURSION =
  define_type
   "rh_activation_gain_bend =
      rh_activation_gain_bend_mk (A->bool) (A->real) (A->real) (A->real) A";;

let rh_activation_gain_bend_i = define
 `rh_activation_gain_bend_i
    (rh_activation_gain_bend_mk (ix:A->bool) center slope intercept main) =
  ix`;;

let rh_activation_gain_bend_center = define
 `rh_activation_gain_bend_center
    (rh_activation_gain_bend_mk (ix:A->bool) center slope intercept main) =
  center`;;

let rh_activation_gain_bend_slope = define
 `rh_activation_gain_bend_slope
    (rh_activation_gain_bend_mk (ix:A->bool) center slope intercept main) =
  slope`;;

let rh_activation_gain_bend_intercept = define
 `rh_activation_gain_bend_intercept
    (rh_activation_gain_bend_mk (ix:A->bool) center slope intercept main) =
  intercept`;;

let rh_activation_gain_bend_main = define
 `rh_activation_gain_bend_main
    (rh_activation_gain_bend_mk (ix:A->bool) center slope intercept main) =
  main`;;

let rh_activation_gain_bend = new_definition
 `rh_activation_gain_bend (b:(A)rh_activation_gain_bend) <=>
        FINITE (rh_activation_gain_bend_i b) /\
        rh_activation_gain_bend_main b IN rh_activation_gain_bend_i b`;;

(* ------------------------------------------------------------------------- *)
(* Pieces, validity under perturbation, the bend value.                      *)
(* ------------------------------------------------------------------------- *)

let rh_activation_gain_bend_piece = new_definition
 `rh_activation_gain_bend_piece (b:(A)rh_activation_gain_bend)
                                (theta:A->real) (i:A) (s:real) =
        rh_activation_gain_bend_slope b i * s +
        (rh_activation_gain_bend_intercept b i + theta i)`;;

let rh_activation_gain_bend_valid = new_definition
 `rh_activation_gain_bend_valid (b:(A)rh_activation_gain_bend)
                                (d:real) (u:real) (rho:real) (eta_r:real)
                                (theta:A->real) <=>
        (!i. i IN rh_activation_gain_bend_i b
             ==> d <= rh_activation_gain_bend_center b i /\
                 rh_activation_gain_bend_center b i <= u) /\
        (!i. i IN rh_activation_gain_bend_i b
             ==> &0 < rh_activation_gain_bend_slope b i /\
                 rh_activation_gain_bend_slope b i < eta_r) /\
        (!i. i IN rh_activation_gain_bend_i b
             ==> &0 < rh_activation_gain_bend_intercept b i + theta i /\
                 rh_activation_gain_bend_intercept b i + theta i < eta_r) /\
        (!i. i IN rh_activation_gain_bend_i b /\
             ~(i = rh_activation_gain_bend_main b)
             ==> rh_activation_gain_bend_intercept b i + theta i <
                 rh_activation_gain_bend_intercept b
                    (rh_activation_gain_bend_main b) +
                 theta (rh_activation_gain_bend_main b)) /\
        (!i s. i IN rh_activation_gain_bend_i b /\ d <= s /\ s <= u /\
               (!j. j IN rh_activation_gain_bend_i b
                    ==> rh_activation_gain_bend_piece b theta j s <=
                        rh_activation_gain_bend_piece b theta i s)
               ==> abs(log s - log(rh_activation_gain_bend_center b i))
                   <= rho)`;;

let rh_activation_gain_bend_value = new_definition
 `rh_activation_gain_bend_value (b:(A)rh_activation_gain_bend)
                                (theta:A->real) (s:real) =
        sup (IMAGE (\i. rh_activation_gain_bend_piece b theta i s)
                   (rh_activation_gain_bend_i b))`;;

(* ------------------------------------------------------------------------- *)
(* Existence of a bend that is valid under all small perturbations.          *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_GAIN_BEND_LOG_LIPSCHITZ = prove
 (`!d x y. &0 < d /\ d <= x /\ d <= y
           ==> abs(log x - log y) <= abs(x - y) / d`,
  SUBGOAL_THEN
   `!d x y. &0 < d /\ d <= x /\ d <= y /\ y <= x
            ==> abs(log x - log y) <= abs(x - y) / d`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < x /\ &0 < y` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `log x - log y = log(&1 + (x - y) / y)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM LOG_DIV] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `&0 < y` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SMT_TAC[LOG_POS; REAL_LE_DIV; LOG_LE; REAL_LE_RDIV_EQ];
    REPEAT STRIP_TAC THEN DISJ_CASES_TAC(REAL_ARITH `y <= x \/ x <= (y:real)`) THENL
     [ASM_MESON_TAC[];
      ONCE_REWRITE_TAC[REAL_ARITH `abs(a - b) = abs(b - a)`] THEN
      ASM_MESON_TAC[]]]);;

let RH_ACTIVATION_GAIN_BEND_CLOSE = prove
 (`!kap h d rho v s ci cj ti tj.
        &0 < kap /\ &0 < d /\ &0 < rho /\ h = d * rho / &2 /\
        d <= ci /\ d <= s /\ cj <= s /\ s < cj + h /\
        abs(ti - tj) < kap * h pow 2 / &2 /\
        (kap * (&2 * cj)) * s + (kap * (v - cj pow 2) + tj) <=
        (kap * (&2 * ci)) * s + (kap * (v - ci pow 2) + ti)
        ==> abs(log s - log ci) <= rho`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `kap * (s - cj) pow 2 <= kap * h pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE; REAL_POW_LT2];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s - ci) pow 2 < (d * rho) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_LCANCEL_IMP THEN EXISTS_TAC `kap:real` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < kap * (d * rho) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT; REAL_LT_MUL];
      ALL_TAC] THEN
    UNDISCH_TAC `h = d * rho / &2` THEN DISCH_THEN SUBST_ALL_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs(s - ci) / d` THEN
  ASM_SMT_TAC[RH_ACTIVATION_GAIN_BEND_LOG_LIPSCHITZ; REAL_LE_LDIV_EQ;
    REAL_LT_SQUARE_ABS]);;

let RH_ACTIVATION_GAIN_BEND_EXISTS_VALID = prove
 (`!d u rho eta_r.
        INFINITE(:A) /\ &0 < d /\ d <= u /\ &0 < rho /\ &0 < eta_r
        ==> ?b:(A)rh_activation_gain_bend e.
                rh_activation_gain_bend b /\ &0 < e /\
                !theta. (!i. i IN rh_activation_gain_bend_i b
                             ==> abs(theta i) < e)
                        ==> rh_activation_gain_bend_valid b d u rho eta_r theta`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o REWRITE_RULE[INFINITE_CARD_LE; le_c; IN_UNIV]) STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_TAC `en:num->A`) THEN
  ABBREV_TAC `h = d * rho / &2` THEN
  SUBGOAL_THEN `&0 < h` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `(u - d) / h` FLOOR_POS) THEN
  ANTS_TAC THENL [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  SUBGOAL_THEN `!n. n <= N ==> d <= d + &n * h /\ d + &n * h <= u`
  (LABEL_TAC "F1") THENL
   [REPEAT STRIP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL];
      MATCH_MP_TAC(REAL_ARITH `!x y. x <= y /\ y <= u - d ==> d + x <= u`) THEN
      EXISTS_TAC `&N * h` THEN ASM_SMT_TAC[REAL_LE_RMUL; FLOOR; REAL_LE_RDIV_EQ]];
    ALL_TAC] THEN
  ABBREV_TAC `v = u pow 2 + &1` THEN
  ABBREV_TAC `kap = eta_r / (&2 * v)` THEN
  SUBGOAL_THEN `&1 <= v /\ &2 * u <= v` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN MP_TAC(SPEC `u - &1` REAL_LE_POW_2) THEN
    ASM_SMT_TAC[REAL_LE_SQUARE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < kap /\ kap * v = eta_r / &2 /\ kap <= eta_r / &2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < kap` ASSUME_TAC THENL
     [EXPAND_TAC "kap" THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `kap * v = eta_r / &2` ASSUME_TAC THENL
     [EXPAND_TAC "kap" THEN UNDISCH_TAC `&1 <= v` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`kap:real`; `&1`; `v:real`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `cen = \a:A. d + &(@n. (en:num->A) n = a) * h` THEN
  SUBGOAL_THEN `!n. (cen:A->real) ((en:num->A) n) = d + &n * h` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `rh_activation_gain_bend_mk (IMAGE (en:num->A) {n | n <= N})
     (cen:A->real) (\a. kap * (&2 * cen a)) (\a. kap * (v - cen a pow 2))
     (en 0)` THEN
  EXISTS_TAC `min (kap * h pow 2 / &4) (kap / &2)` THEN
  SIMP_TAC[rh_activation_gain_bend; rh_activation_gain_bend_valid;
    rh_activation_gain_bend_piece; rh_activation_gain_bend_i;
    rh_activation_gain_bend_center; rh_activation_gain_bend_slope;
    rh_activation_gain_bend_intercept; rh_activation_gain_bend_main; FINITE_IMAGE;
    FINITE_NUMSEG_LE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[LE_0]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_MUL; REAL_POW_LT; REAL_LT_DIV; REAL_OF_NUM_LT;
      ARITH];
    ALL_TAC] THEN
  X_GEN_TAC `theta:A->real` THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM; REAL_LT_MIN] THEN
  DISCH_THEN(LABEL_TAC "th") THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  USE_THEN "F1" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `n:num <= N`))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    TRANS_TAC REAL_LET_TRANS `kap * v` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  USE_THEN "F1" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `n:num <= N`))) THEN
  USE_THEN "th" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `n:num <= N`))) THEN
  SUBGOAL_THEN `(d + &n * h) pow 2 <= u pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `d + &n * h` REAL_LE_POW_2) THEN DISCH_TAC THEN
  SUBGOAL_THEN `kap * &1 <= kap * (v - (d + &n * h) pow 2) /\
                kap * (v - (d + &n * h) pow 2) <= kap * v`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC;
    REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `n:num` THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `h <= &n * h` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(d + h) pow 2 <= (d + &n * h) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `kap * h pow 2 <= kap * ((d + &n * h) pow 2 - d pow 2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`d:real`; `h:real`] REAL_LT_MUL) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "max")))) THEN
  UNDISCH_TAC `(i:A) = en(n:num)` THEN DISCH_THEN SUBST_ALL_TAC THEN
  ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `(s - d) / h` FLOOR_POS) THEN
  ANTS_TAC THENL [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
    MP_TAC(SPEC `(s - d) / h` FLOOR) THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ;
      REAL_LT_LDIV_EQ] THEN STRIP_TAC THEN
    SUBGOAL_THEN `m:num <= N` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
    ASM_SMT_TAC[FLOOR_MONO; REAL_LE_DIV2_EQ];
    ALL_TAC] THEN
    ASM_SMT_TAC[RH_ACTIVATION_GAIN_BEND_CLOSE]]);;

(* ------------------------------------------------------------------------- *)
(* The bend value: every piece is at most the value, some piece attains      *)
(* it, the loss under a change of the perturbation, the bounds for a valid   *)
(* bend.                                                                     *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_GAIN_BEND_SUP = prove
 (`!(b:(A)rh_activation_gain_bend) theta s.
        rh_activation_gain_bend b
        ==> (?i. i IN rh_activation_gain_bend_i b /\
                 rh_activation_gain_bend_value b theta s =
                 rh_activation_gain_bend_piece b theta i s) /\
            (!i. i IN rh_activation_gain_bend_i b
                 ==> rh_activation_gain_bend_piece b theta i s <=
                     rh_activation_gain_bend_value b theta s)`,
  ASM_SMT_TAC[rh_activation_gain_bend; rh_activation_gain_bend_value; SUP_FINITE;
    FINITE_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE]);;

let RH_ACTIVATION_GAIN_BEND_PIECE_LE_VALUE = prove
 (`!(b:(A)rh_activation_gain_bend) theta i s.
        rh_activation_gain_bend b /\ i IN rh_activation_gain_bend_i b
        ==> rh_activation_gain_bend_piece b theta i s <=
            rh_activation_gain_bend_value b theta s`,
  MESON_TAC[RH_ACTIVATION_GAIN_BEND_SUP]);;

let RH_ACTIVATION_GAIN_BEND_EXISTS_ACTIVE = prove
 (`!(b:(A)rh_activation_gain_bend) theta s.
        rh_activation_gain_bend b
        ==> ?i. i IN rh_activation_gain_bend_i b /\
                rh_activation_gain_bend_value b theta s =
                rh_activation_gain_bend_piece b theta i s`,
  MESON_TAC[RH_ACTIVATION_GAIN_BEND_SUP]);;

let RH_ACTIVATION_GAIN_BEND_VALUE_LOSS = prove
 (`!(b:(A)rh_activation_gain_bend) theta phi s i.
        rh_activation_gain_bend b /\ i IN rh_activation_gain_bend_i b /\
        rh_activation_gain_bend_value b theta s =
        rh_activation_gain_bend_piece b theta i s
        ==> rh_activation_gain_bend_value b theta s -
            rh_activation_gain_bend_value b phi s <= theta i - phi i`,
  ASM_SMT_TAC[RH_ACTIVATION_GAIN_BEND_PIECE_LE_VALUE;
    rh_activation_gain_bend_piece]);;

let RH_ACTIVATION_GAIN_BEND_VALID_VALUE_MEM = prove
 (`!(b:(A)rh_activation_gain_bend) d u rho eta_r theta s.
        rh_activation_gain_bend b /\
        rh_activation_gain_bend_valid b d u rho eta_r theta /\ &0 <= s
        ==> &0 < rh_activation_gain_bend_value b theta s /\
            rh_activation_gain_bend_value b theta s < eta_r * (s + &1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "v") ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_GAIN_BEND_EXISTS_ACTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:A` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[rh_activation_gain_bend_piece] THEN
  REMOVE_THEN "v" (MP_TAC o REWRITE_RULE[rh_activation_gain_bend_valid]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (MP_TAC o SPEC `i:A`) (CONJUNCTS_THEN2 (MP_TAC o SPEC `i:A`) (K ALL_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 < b ==> &0 < a + b`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE];
    MATCH_MP_TAC(REAL_ARITH `a <= e * s /\ b < e ==> a + b < e * (s + &1)`) THEN
    ASM_SIMP_TAC[REAL_LE_RMUL; REAL_LT_IMP_LE]]);;
