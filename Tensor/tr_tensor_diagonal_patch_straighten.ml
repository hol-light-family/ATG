(* ------------------------------------------------------------------------- *)
(* Straightening polygons: a precision calculus for dyadic approximation     *)
(* (tr_tensor_diagonal_patch_below k x: abs x <= 2 zpow k;                   *)
(* tr_tensor_diagonal_patch_above k x: x is an integer multiple of 2 zpow k; *)
(* tr_tensor_diagonal_patch_almost m x y: x - y is a multiple of 2 pow m up  *)
(* to an error of at most 2 zpow -m), approximations of polygon values by    *)
(* few small pieces (tr_tensor_diagonal_patch_polygon_approx), and the       *)
(* induction on energy: a thin polygon expands directly, otherwise a spot is *)
(* uncrossed by the crossing rule at a prescribed precision and the children *)
(* (lower energy) are approximated at a higher precision                     *)
(* (TR_TENSOR_DIAGONAL_PATCH_POLYGON_STRAIGHTEN).                            *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_patch_polygon.ml,      *)
(* Tensor/tr_tensor_diagonal_patch_uncross.ml,                               *)
(* Tensor/tr_tensor_diagonal_patch_decoder.ml and                            *)
(* Tensor/tr_tensor_diagonal_patch_crossing.ml):                             *)
(* - tr_tensor_diagonal_patch_below and tr_tensor_diagonal_patch_above take  *)
(*   an integer precision k and a real x; the power of 2 is &2 zpow k.       *)
(*   TR_TENSOR_DIAGONAL_PATCH_BELOW_INT takes the bound on an integer z      *)
(*   (abs z <= &2 pow n). tr_tensor_diagonal_patch_almost m x y has a        *)
(*   natural precision m.                                                    *)
(* - Sums are over finite index sets Ix of any type, with CARD Ix for the    *)
(*   number of indices; a family of r members is a function on the numbers   *)
(*   below r.                                                                *)
(* - tr_tensor_diagonal_patch_polygon_approx N w s P n d: there are a finite *)
(*   index set of numbers and pieces with states in num (as produced by      *)
(*   TR_TENSOR_DIAGONAL_PATCH_THIN_EXPAND), valid, small (1000 w), at most   *)
(*   2 EXP d of them, whose terms approximate the polygon value at every     *)
(*   boundary input x IN tr_tensor_diagonal_patch_bdy w s.                   *)
(* - Polygons are polymorphic in their state type. The induction of          *)
(*   TR_TENSOR_DIAGONAL_PATCH_POLYGON_DEPTH_LEMMA runs over polygons with    *)
(*   states in num, since the children of                                    *)
(*   TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_CHILD have states in num;         *)
(*   TR_TENSOR_DIAGONAL_PATCH_POLYGON_STRAIGHTEN (and                        *)
(*   tr_tensor_diagonal_patch_polygon_approx,                                *)
(*   TR_TENSOR_DIAGONAL_PATCH_POLYGON_APPROX_OF_THIN,                        *)
(*   _POLYGON_APPROX_COMBINE, _POLYGON_SPOT_APPROX) hold for polygons of any *)
(*   state type, through TR_TENSOR_DIAGONAL_PATCH_POLYGON_TO_NUM. The        *)
(*   threshold of TR_TENSOR_DIAGONAL_PATCH_POLYGON_STRAIGHTEN is stated      *)
(*   after the type instantiation (a HOL theorem is schematic in its type    *)
(*   variables); the proof gives one threshold for all types.                *)
(* - In TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_APPROX the terms are a family  *)
(*   t on the numbers below r, with tr_tensor_diagonal_crossing_term k (t i) *)
(*   as a hypothesis; the induction hypothesis (ih in the proof) quantifies  *)
(*   over polygons with states in num; the hypothesis on the spot test       *)
(*   (htest) quantifies over the joint carrier.                              *)
(* - Validity is explicit: tr_tensor_diagonal_patch_polygon N w s P for the  *)
(*   polygon, tr_tensor_diagonal_patch_polygon_spot N w s P k S for the      *)
(*   spot; the conditions for all sufficiently large w are explicit          *)
(*   thresholds on w; tr_tensor_diagonal_crossing_rule is a hypothesis.      *)
(* - TR_TENSOR_DIAGONAL_PATCH_TENDSTO_DIV_CONST is stated as unboundedness.  *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 39 of the 42 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_patch_uncross.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Precision calculus.                                                       *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_below = new_definition
 `tr_tensor_diagonal_patch_below (k:int) (x:real) <=> abs x <= &2 zpow k`;;

let tr_tensor_diagonal_patch_above = new_definition
 `tr_tensor_diagonal_patch_above (k:int) (x:real) <=> ?z:int. x = &2 zpow k * real_of_int z`;;

let TR_TENSOR_DIAGONAL_PATCH_BELOW_MONO = prove
 (`!k l x. tr_tensor_diagonal_patch_below k x /\ k <= l ==> tr_tensor_diagonal_patch_below l x`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_below; REAL_ZPOW_MONO]);;

let TR_TENSOR_DIAGONAL_PATCH_BELOW_ZERO = prove
 (`!k. tr_tensor_diagonal_patch_below k (&0)`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_below; REAL_ZPOW_LE]);;

let TR_TENSOR_DIAGONAL_PATCH_BELOW_POW = prove
 (`!k. tr_tensor_diagonal_patch_below k (&2 zpow k)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_below; REAL_ABS_ZPOW; REAL_ABS_NUM; REAL_LE_REFL]);;

let TR_TENSOR_DIAGONAL_PATCH_BELOW_INT = prove
 (`!n (z:int). abs z <= &2 pow n ==> tr_tensor_diagonal_patch_below (&n) (real_of_int z)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_below; REAL_ZPOW_NUM; int_le; int_abs_th; int_pow_th; int_of_num_th]);;

let TR_TENSOR_DIAGONAL_PATCH_STRAIGHTEN_ZPOW_SUCC = prove
 (`!k. &2 zpow (k + &1) = &2 * &2 zpow k`,
  GEN_TAC THEN SIMP_TAC[REAL_ZPOW_ADD; REAL_OF_NUM_EQ; ARITH_EQ; REAL_ZPOW_1] THEN REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_PATCH_BELOW_ADD = prove
 (`!k x y. tr_tensor_diagonal_patch_below k x /\ tr_tensor_diagonal_patch_below k y
           ==> tr_tensor_diagonal_patch_below (k + &1) (x + y)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_below; TR_TENSOR_DIAGONAL_PATCH_STRAIGHTEN_ZPOW_SUCC] THEN REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_PATCH_BELOW_SUB = prove
 (`!k x y. tr_tensor_diagonal_patch_below k x /\ tr_tensor_diagonal_patch_below k y
           ==> tr_tensor_diagonal_patch_below (k + &1) (x - y)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_below; TR_TENSOR_DIAGONAL_PATCH_STRAIGHTEN_ZPOW_SUCC] THEN REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_PATCH_BELOW_MUL = prove
 (`!k l x y. tr_tensor_diagonal_patch_below k x /\ tr_tensor_diagonal_patch_below l y
             ==> tr_tensor_diagonal_patch_below (k + l) (x * y)`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_below; REAL_ZPOW_ADD; REAL_ABS_MUL;
    REAL_LE_MUL2]);;

let TR_TENSOR_DIAGONAL_PATCH_BELOW_SUM = prove
 (`!k (Ix:I->bool) f n.
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_patch_below k (f i)) /\ CARD Ix <= 2 EXP n
     ==> tr_tensor_diagonal_patch_below (&n + k) (sum Ix f)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_below] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD (Ix:I->bool)) * &2 zpow k` THEN ASM_SMT_TAC[SUM_ABS_BOUND;
    REAL_ZPOW_ADD; REAL_ZPOW_NUM; REAL_LE_RMUL; REAL_ZPOW_LE; REAL_OF_NUM_POW]);;

let TR_TENSOR_DIAGONAL_PATCH_ABOVE_ZERO = prove
 (`!k. tr_tensor_diagonal_patch_above k (&0)`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_above; int_of_num_th]);;

let TR_TENSOR_DIAGONAL_PATCH_ABOVE_POW = prove
 (`!k. tr_tensor_diagonal_patch_above k (&2 zpow k)`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_above; int_of_num_th; REAL_MUL_RID]);;

let TR_TENSOR_DIAGONAL_PATCH_ABOVE_INT = prove
 (`!z:int. tr_tensor_diagonal_patch_above (&0) (real_of_int z)`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_above; REAL_ZPOW_0]);;

let TR_TENSOR_DIAGONAL_PATCH_ABOVE_MONO = prove
 (`!k l x. tr_tensor_diagonal_patch_above k x /\ l <= k ==> tr_tensor_diagonal_patch_above l x`,
  REWRITE_TAC[tr_tensor_diagonal_patch_above] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  SUBGOAL_THEN `?n. (k:int) = l + &n` (X_CHOOSE_THEN `n:num` SUBST1_TAC) THENL
   [ASM_SMT_TAC[INT_OF_NUM_OF_INT; INT_SUB_LE];
    ALL_TAC] THEN
  EXISTS_TAC `&2 pow n * z:int` THEN
  SIMP_TAC[REAL_ZPOW_ADD; REAL_OF_NUM_EQ; ARITH_EQ; REAL_ZPOW_NUM; int_mul_th; int_pow_th; int_of_num_th] THEN
  REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_PATCH_ABOVE_ADD = prove
 (`!k x y. tr_tensor_diagonal_patch_above k x /\ tr_tensor_diagonal_patch_above k y
           ==> tr_tensor_diagonal_patch_above k (x + y)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_above] THEN ASM_SMT_TAC[int_add_th]);;

let TR_TENSOR_DIAGONAL_PATCH_ABOVE_SUB = prove
 (`!k x y. tr_tensor_diagonal_patch_above k x /\ tr_tensor_diagonal_patch_above k y
           ==> tr_tensor_diagonal_patch_above k (x - y)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_above] THEN ASM_SMT_TAC[int_sub_th]);;

let TR_TENSOR_DIAGONAL_PATCH_ABOVE_MUL = prove
 (`!k l x y. tr_tensor_diagonal_patch_above k x /\ tr_tensor_diagonal_patch_above l y
             ==> tr_tensor_diagonal_patch_above (k + l) (x * y)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_above] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `z * z':int` THEN
  ASM_SIMP_TAC[int_mul_th; REAL_ZPOW_ADD; REAL_OF_NUM_EQ; ARITH_EQ] THEN REAL_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_PATCH_ABOVE_SUM = prove
 (`!k (Ix:I->bool) f.
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_patch_above k (f i))
     ==> tr_tensor_diagonal_patch_above k (sum Ix f)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_above] THEN ASM_SMT_TAC[int_isum; SUM_LMUL; SUM_EQ]);;

let TR_TENSOR_DIAGONAL_PATCH_STRIP = prove
 (`!k x n. tr_tensor_diagonal_patch_above k x /\ tr_tensor_diagonal_patch_below (k + &n) x
           ==> ?z:int. abs z <= &2 pow n /\ x = &2 zpow k * real_of_int z`,
  REWRITE_TAC[tr_tensor_diagonal_patch_above; tr_tensor_diagonal_patch_below] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `z:int` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(SIMP_RULE[REAL_ZPOW_ADD; REAL_OF_NUM_EQ; ARITH_EQ; REAL_ZPOW_NUM; REAL_ABS_MUL;
                           REAL_ABS_ZPOW; REAL_ABS_NUM]) THEN
  ASM_SMT_TAC[REAL_LE_LCANCEL_IMP; REAL_ZPOW_LT]);;

(* ------------------------------------------------------------------------- *)
(* Approximation modulo dyadic integers.                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_almost = new_definition
 `tr_tensor_diagonal_patch_almost m (x:real) (y:real) <=>
    ?z. tr_tensor_diagonal_patch_above (&m) z /\ tr_tensor_diagonal_patch_below (--(&m)) (x - y - z)`;;

let TR_TENSOR_DIAGONAL_PATCH_ALMOST_REFL = prove
 (`!m x. tr_tensor_diagonal_patch_almost m x x`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_almost; TR_TENSOR_DIAGONAL_PATCH_ABOVE_ZERO;
    TR_TENSOR_DIAGONAL_PATCH_BELOW_ZERO]);;

let TR_TENSOR_DIAGONAL_PATCH_ALMOST_TRANS = prove
 (`!m x y z. tr_tensor_diagonal_patch_almost (m + 1) x y /\ tr_tensor_diagonal_patch_almost (m + 1) y z
             ==> tr_tensor_diagonal_patch_almost m x z`,
  REWRITE_TAC[tr_tensor_diagonal_patch_almost] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `z' + z'':real` THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_ABOVE_MONO;
    TR_TENSOR_DIAGONAL_PATCH_ABOVE_ADD; TR_TENSOR_DIAGONAL_PATCH_BELOW_ADD]);;

let TR_TENSOR_DIAGONAL_PATCH_ALMOST_SCALE = prove
 (`!m n x y z k.
     tr_tensor_diagonal_patch_almost m x y /\
     tr_tensor_diagonal_patch_above (--(&k)) z /\ tr_tensor_diagonal_patch_below (&k) z /\ k + n <= m
     ==> tr_tensor_diagonal_patch_almost n (z * x) (z * y)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_almost] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `z * z':real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_ABOVE_MONO THEN EXISTS_TAC `--(&k) + &m:int` THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_ABOVE_MUL];
    SUBGOAL_THEN `z * x - z * y - z * z' = z * (x - y - z':real)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_BELOW_MONO THEN EXISTS_TAC `&k + --(&m):int` THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_BELOW_MUL]]);;

let TR_TENSOR_DIAGONAL_PATCH_ALMOST_SUM = prove
 (`!m n (Ix:I->bool) f g k.
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_patch_almost m (f i) (g i)) /\
     CARD Ix <= 2 EXP k /\ k + n <= m
     ==> tr_tensor_diagonal_patch_almost n (sum Ix f) (sum Ix g)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_almost] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o check (is_forall o concl)) THEN
  DISCH_THEN(X_CHOOSE_TAC `z:I->real`) THEN
  EXISTS_TAC `sum (Ix:I->bool) z` THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_ABOVE_MONO THEN EXISTS_TAC `&m:int` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_ABOVE_SUM THEN ASM_SIMP_TAC[];
      REWRITE_TAC[INT_OF_NUM_LE] THEN ASM_ARITH_TAC];
    ASM_SIMP_TAC[GSYM SUM_SUB] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_BELOW_MONO THEN EXISTS_TAC `&k + --(&m):int` THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_BELOW_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* Growth for all sufficiently large w.                                      *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_PATCH_TENDSTO_DIV_CONST = prove
 (`!D. 0 < D ==> !n. ?W. !w. W <= w ==> n <= w DIV D`,
  ASM_SMT_TAC[LE_RDIV_EQ]);;

let TR_TENSOR_DIAGONAL_PATCH_STRAIGHTEN_SQ_LE_EXP = prove
 (`!n. 4 <= n ==> n * n <= 2 EXP n`,
  INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 3` THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `3 * n <= n * n` ASSUME_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP; ADD1] THEN ASM_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_PATCH_EVENTUALLY_EXP = prove
 (`!a b D. 0 < D ==> ?W. !w. W <= w ==> a * w + b <= 2 EXP (w DIV D)`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `c = a * D + b + 1` THEN
  EXISTS_TAC `D * (4 + 2 * c)` THEN X_GEN_TAC `w:num` THEN DISCH_TAC THEN
  ABBREV_TAC `q = w DIV D` THEN
  SUBGOAL_THEN `4 + 2 * c <= q` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[LE_RDIV_EQ; ARITH_RULE `0 < D ==> ~(D = 0)`]; ALL_TAC] THEN
  SUBGOAL_THEN `w < (q + 1) * D` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS `q * q` THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_STRAIGHTEN_SQ_LE_EXP THEN ASM_ARITH_TAC] THEN
  TRANS_TAC LE_TRANS `c * (q + 1)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `a * w <= a * ((q + 1) * D)` MP_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[];
    TRANS_TAC LE_TRANS `c * (2 * q)` THEN ASM_SMT_TAC[MULT_ASSOC; LE_MULT_RCANCEL]]);;

let TR_TENSOR_DIAGONAL_PATCH_DIV_LOWER = prove
 (`!w D. 0 < D /\ D <= w ==> w <= (2 * D) * (w DIV D)`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `q = w DIV D` THEN
  SUBGOAL_THEN `1 <= q` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[LE_RDIV_EQ; ARITH_RULE `0 < D ==> ~(D = 0)`; MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `w < (q + 1) * D` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 * D <= q * D` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `w < (q + 1) * D` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Approximation of polygons by pieces.                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_polygon_approx = new_definition
 `tr_tensor_diagonal_patch_polygon_approx N w s (P:(A)tr_tensor_diagonal_patch_polygon) n d <=>
    ?(Ix:num->bool) (t:num->(num)tr_tensor_diagonal_patch_piece).
      FINITE Ix /\ CARD Ix <= 2 EXP d /\
      (!i. i IN Ix ==> tr_tensor_diagonal_patch_piece s (t i) /\
                       tr_tensor_diagonal_patch_piece_small (t i) (1000 * w)) /\
      !x. x IN tr_tensor_diagonal_patch_bdy w s
          ==> tr_tensor_diagonal_patch_almost n
                (real_of_int (tr_tensor_diagonal_patch_polygon_eval N P x))
                (sum Ix (\i. tr_tensor_diagonal_patch_piece_term s (t i) x))`;;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_APPROX_OF_THIN = prove
 (`!N w s (P:(A)tr_tensor_diagonal_patch_polygon) C n d.
     tr_tensor_diagonal_patch_polygon N w s P /\
     tr_tensor_diagonal_patch_thin w s (tr_tensor_diagonal_patch_polygon_eval N P) (100 * w)
       (list_of_seq (\i. i) s) /\
     tr_tensor_diagonal_patch_polygon_small N w s P C /\ 2 * C * w + 1 <= 2 EXP d
     ==> tr_tensor_diagonal_patch_polygon_approx N w s P n d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:num`; `s:num`; `tr_tensor_diagonal_patch_polygon_eval N (P:(A)tr_tensor_diagonal_patch_polygon)`;
                 `100 * w`; `&0:int`; `(2 * C) * w`] TR_TENSOR_DIAGONAL_PATCH_THIN_EXPAND) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_POLYGON_SMALL_EVAL_BOUND];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num->(num)tr_tensor_diagonal_patch_piece` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_polygon_approx] THEN
  MAP_EVERY EXISTS_TAC [`{k:num | k < (2 * C) * w + 1}`; `t:num->(num)tr_tensor_diagonal_patch_piece`] THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_PIECE_SMALL_MONO; REAL_ZPOW_0; REAL_MUL_LID;
    TR_TENSOR_DIAGONAL_PATCH_ALMOST_REFL]);;

(* Combining weighted approximations.                                        *)

let TR_TENSOR_DIAGONAL_PATCH_STRAIGHTEN_SHIFT = prove
 (`!s (t:(S)tr_tensor_diagonal_patch_piece) e0 b x.
     (tr_tensor_diagonal_patch_piece s t
      ==> tr_tensor_diagonal_patch_piece s
            (tr_tensor_diagonal_patch_mk_piece (tr_tensor_diagonal_patch_piece_n t) (tr_tensor_diagonal_patch_piece_G t)
               (tr_tensor_diagonal_patch_piece_rule t) (tr_tensor_diagonal_patch_piece_leg t)
               (e0 + tr_tensor_diagonal_patch_piece_e t))) /\
     (tr_tensor_diagonal_patch_piece_small t b
      ==> tr_tensor_diagonal_patch_piece_small
            (tr_tensor_diagonal_patch_mk_piece (tr_tensor_diagonal_patch_piece_n t) (tr_tensor_diagonal_patch_piece_G t)
               (tr_tensor_diagonal_patch_piece_rule t) (tr_tensor_diagonal_patch_piece_leg t)
               (e0 + tr_tensor_diagonal_patch_piece_e t)) b) /\
     tr_tensor_diagonal_patch_piece_term s
       (tr_tensor_diagonal_patch_mk_piece (tr_tensor_diagonal_patch_piece_n t) (tr_tensor_diagonal_patch_piece_G t)
          (tr_tensor_diagonal_patch_piece_rule t) (tr_tensor_diagonal_patch_piece_leg t)
          (e0 + tr_tensor_diagonal_patch_piece_e t)) x =
     &2 zpow e0 * tr_tensor_diagonal_patch_piece_term s t x`,
  REWRITE_TAC[tr_tensor_diagonal_patch_piece; tr_tensor_diagonal_patch_piece_small;
              tr_tensor_diagonal_patch_piece_term; tr_tensor_diagonal_patch_piece_eval;
              tr_tensor_diagonal_patch_piece_n; tr_tensor_diagonal_patch_piece_G;
              tr_tensor_diagonal_patch_piece_rule; tr_tensor_diagonal_patch_piece_leg;
              tr_tensor_diagonal_patch_piece_e] THEN
  SIMP_TAC[REAL_ZPOW_ADD; REAL_OF_NUM_EQ; ARITH_EQ; REAL_MUL_ASSOC]);;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_APPROX_COMBINE = prove
 (`!N w s (P:(A)tr_tensor_diagonal_patch_polygon) n m d d1 d2 r cap (e:num->int)
    (Q:num->(B)tr_tensor_diagonal_patch_polygon).
     (!i. i < r ==> abs (e i) <= &cap) /\
     (!i. i < r ==> tr_tensor_diagonal_patch_polygon_approx N w s (Q i) m d2) /\
     (!x. x IN tr_tensor_diagonal_patch_bdy w s
          ==> tr_tensor_diagonal_patch_almost (n + 1)
                (real_of_int (tr_tensor_diagonal_patch_polygon_eval N P x))
                (sum {i | i < r}
                   (\i. &2 zpow e i * real_of_int (tr_tensor_diagonal_patch_polygon_eval N (Q i) x)))) /\
     r <= 2 EXP d1 /\ d1 + d2 <= d /\ cap + (d1 + (n + 1)) <= m
     ==> tr_tensor_diagonal_patch_polygon_approx N w s P n d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "he") (CONJUNCTS_THEN2 MP_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "hp") STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[tr_tensor_diagonal_patch_polygon_approx; RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `IX:num->num->bool` (X_CHOOSE_THEN `tt:num->num->(num)tr_tensor_diagonal_patch_piece`
    (MP_TAC o REWRITE_RULE[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM]))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ha1") (CONJUNCTS_THEN2 (LABEL_TAC "ha2")
    (CONJUNCTS_THEN2 (LABEL_TAC "ha3") (LABEL_TAC "ha4")))) THEN
  SUBGOAL_THEN `FINITE {NUMPAIR i j | i IN {i:num | i < r} /\ j IN (IX:num->num->bool) i}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT; FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD {NUMPAIR i j | i IN {i:num | i < r} /\ j IN (IX:num->num->bool) i} <= 2 EXP d`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `{NUMPAIR i j | i IN {i:num | i < r} /\ j IN (IX:num->num->bool) i} =
                  UNIONS {IMAGE (NUMPAIR i) (IX i) | i IN {i:num | i < r}}` SUBST1_TAC THENL
     [REWRITE_TAC[UNIONS_GSPEC; EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC[]; ALL_TAC] THEN
    TRANS_TAC LE_TRANS `r * 2 EXP d2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_UNIONS_LE THEN REWRITE_TAC[HAS_SIZE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[FINITE_IMAGE; CARD_IMAGE_LE];
      TRANS_TAC LE_TRANS `2 EXP d1 * 2 EXP d2` THEN ASM_SMT_TAC[LE_MULT_RCANCEL; EXP_ADD; LE_EXP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. sum {NUMPAIR i j | i IN {i:num | i < r} /\ j IN (IX:num->num->bool) i}
          (\k. tr_tensor_diagonal_patch_piece_term s
                 (tr_tensor_diagonal_patch_mk_piece
                    (tr_tensor_diagonal_patch_piece_n ((tt:num->num->(num)tr_tensor_diagonal_patch_piece) (NUMFST k) (NUMSND k)))
                    (tr_tensor_diagonal_patch_piece_G (tt (NUMFST k) (NUMSND k)))
                    (tr_tensor_diagonal_patch_piece_rule (tt (NUMFST k) (NUMSND k)))
                    (tr_tensor_diagonal_patch_piece_leg (tt (NUMFST k) (NUMSND k)))
                    ((e:num->int) (NUMFST k) + tr_tensor_diagonal_patch_piece_e (tt (NUMFST k) (NUMSND k)))) x) =
        sum {i:num | i < r} (\i. &2 zpow e i * sum (IX i) (\j. tr_tensor_diagonal_patch_piece_term s (tt i j) x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num->num#num` THEN
    SUBGOAL_THEN `{NUMPAIR i j | i IN {i:num | i < r} /\ j IN (IX:num->num->bool) i} =
                  IMAGE (\(i,j). NUMPAIR i j) {i,j | i IN {i:num | i < r} /\ j IN IX i}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM; PAIR_EQ] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o snd) THEN ANTS_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; NUMPAIR_INJ; PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN SIMP_TAC[GSYM SUM_LMUL] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_SUM_PRODUCT o rand o snd) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; o_THM; NUMPAIR_DEST;
      TR_TENSOR_DIAGONAL_PATCH_STRAIGHTEN_SHIFT];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_polygon_approx] THEN
  EXISTS_TAC `{NUMPAIR i j | i IN {i:num | i < r} /\ j IN (IX:num->num->bool) i}` THEN
  EXISTS_TAC `\k. tr_tensor_diagonal_patch_mk_piece
                    (tr_tensor_diagonal_patch_piece_n ((tt:num->num->(num)tr_tensor_diagonal_patch_piece) (NUMFST k) (NUMSND k)))
                    (tr_tensor_diagonal_patch_piece_G (tt (NUMFST k) (NUMSND k)))
                    (tr_tensor_diagonal_patch_piece_rule (tt (NUMFST k) (NUMSND k)))
                    (tr_tensor_diagonal_patch_piece_leg (tt (NUMFST k) (NUMSND k)))
                    ((e:num->int) (NUMFST k) + tr_tensor_diagonal_patch_piece_e (tt (NUMFST k) (NUMSND k)))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[NUMPAIR_DEST; TR_TENSOR_DIAGONAL_PATCH_STRAIGHTEN_SHIFT];
    ALL_TAC] THEN
  X_GEN_TAC `x:num->num#num` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_ALMOST_TRANS THEN
  EXISTS_TAC `sum {i:num | i < r}
                (\i. &2 zpow e i * real_of_int (tr_tensor_diagonal_patch_polygon_eval N ((Q:num->(B)tr_tensor_diagonal_patch_polygon) i) x))` THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_ALMOST_SUM THEN
  MAP_EVERY EXISTS_TAC [`d1 + n + 1`; `d1:num`] THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM; LE_REFL; ADD_ASSOC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_ALMOST_SCALE THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `cap:num`] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_ABOVE_MONO;
    TR_TENSOR_DIAGONAL_PATCH_ABOVE_POW; TR_TENSOR_DIAGONAL_PATCH_BELOW_MONO;
    TR_TENSOR_DIAGONAL_PATCH_BELOW_POW]);;

(* One uncrossing step at a spot.                                            *)

let TR_TENSOR_DIAGONAL_PATCH_STRAIGHTEN_JOINT_EL = prove
 (`!w s (X:(A)tr_tensor_diagonal_patch_space).
     tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_joint w s X) =
     tr_tensor_diagonal_patch_bdy w s CROSS tr_tensor_diagonal_patch_space_el X`,
  REWRITE_TAC[tr_tensor_diagonal_patch_joint; tr_tensor_diagonal_patch_space_prod;
              tr_tensor_diagonal_patch_space_el; TR_TENSOR_DIAGONAL_PATCH_TERMINAL]);;

let TR_TENSOR_DIAGONAL_PATCH_STRAIGHTEN_FINITE_OMEGA = prove
 (`!N w s (P:(A)tr_tensor_diagonal_patch_polygon).
     tr_tensor_diagonal_patch_polygon N w s P
     ==> FINITE (tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_polygon_omega P))`,
  SIMP_TAC[tr_tensor_diagonal_patch_polygon; tr_tensor_diagonal_patch_space]);;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_APPROX = prove
 (`!N w s (P:(A)tr_tensor_diagonal_patch_polygon) k S C B r prec n m d d1 d2
    (t:num->tr_tensor_diagonal_crossing_term).
     tr_tensor_diagonal_patch_polygon N w s P /\ tr_tensor_diagonal_patch_polygon_spot N w s P k S /\
     tr_tensor_diagonal_patch_polygon_small N w s P C /\ k <= w /\
     (!i. i < r ==> tr_tensor_diagonal_crossing_term k (t i) /\ tr_tensor_diagonal_crossing_term_small k (t i) B) /\
     (!z. z IN tr_tensor_diagonal_patch_space_el
                 (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_omega P))
          ==> tr_tensor_diagonal_patch_almost prec
                (real_of_int (tr_tensor_diagonal_patch_polygon_spot_test S z))
                (sum {i | i < r}
                   (\i. &2 zpow tr_tensor_diagonal_crossing_term_e (t i) *
                        real_of_int (tr_tensor_diagonal_patch_polygon_spot_resolved S (t i) z)))) /\
     (!Q:(num)tr_tensor_diagonal_patch_polygon.
        tr_tensor_diagonal_patch_polygon N w s Q /\ tr_tensor_diagonal_patch_polygon_small N w s Q (C + 4 * B + 4) /\
        tr_tensor_diagonal_patch_polygon_energy N Q + k <= tr_tensor_diagonal_patch_polygon_energy N P
        ==> tr_tensor_diagonal_patch_polygon_approx N w s Q m d2) /\
     r <= 2 EXP d1 /\ d1 + d2 <= d /\ C * w + (C * w + (n + 1)) <= prec /\
     B * k + (d1 + (n + 1)) <= m
     ==> tr_tensor_diagonal_patch_polygon_approx N w s P n d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ht") (CONJUNCTS_THEN2 (LABEL_TAC "htest")
    (CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(GEN `i:num` (INST [`(t:num->tr_tensor_diagonal_crossing_term) i`,
    `t:tr_tensor_diagonal_crossing_term`] (SPEC_ALL TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_CHILD)))
      THEN
  ASM_REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `QQ:num->(num)tr_tensor_diagonal_patch_polygon` (LABEL_TAC "qq")) THEN
  MATCH_MP_TAC (INST_TYPE [`:num`,`:B`] TR_TENSOR_DIAGONAL_PATCH_POLYGON_APPROX_COMBINE) THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `d1:num`; `d2:num`; `r:num`; `B * k:num`;
    `\i. tr_tensor_diagonal_crossing_term_e ((t:num->tr_tensor_diagonal_crossing_term) i)`;
    `QQ:num->(num)tr_tensor_diagonal_patch_polygon`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_crossing_term_small];
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:num->num#num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_polygon_omega (P:(A)tr_tensor_diagonal_patch_polygon)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_STRAIGHTEN_FINITE_OMEGA];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_EVAL_TEST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `sum {i | i < r}
      (\i. &2 zpow tr_tensor_diagonal_crossing_term_e ((t:num->tr_tensor_diagonal_crossing_term) i) *
           real_of_int (tr_tensor_diagonal_patch_polygon_eval N ((QQ:num->(num)tr_tensor_diagonal_patch_polygon) i) x)) =
    sum (tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_polygon_omega (P:(A)tr_tensor_diagonal_patch_polygon)))
      (\y. real_of_int (tr_tensor_diagonal_patch_polygon_spot_kernel N P S (x,y)) *
           sum {i | i < r}
             (\i. &2 zpow tr_tensor_diagonal_crossing_term_e (t i) *
                  real_of_int (tr_tensor_diagonal_patch_polygon_spot_resolved S (t i) (x,y))))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `sum {i | i < r}
        (\i. sum (tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_polygon_omega (P:(A)tr_tensor_diagonal_patch_polygon)))
               (\y. &2 zpow tr_tensor_diagonal_crossing_term_e ((t:num->tr_tensor_diagonal_crossing_term) i) *
                    real_of_int (tr_tensor_diagonal_patch_polygon_spot_kernel N P S (x,y)) *
                    real_of_int (tr_tensor_diagonal_patch_polygon_spot_resolved S (t i) (x,y))))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_EQ; int_isum; SUM_LMUL];
      W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_NUMSEG_LT]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SMT_TAC[SUM_EQ; SUM_LMUL]];
    ALL_TAC] THEN
  REWRITE_TAC[int_isum; int_mul_th] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_ALMOST_SUM THEN
  MAP_EVERY EXISTS_TAC [`C * w + n + 1`; `C * w`] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_patch_polygon_small;
    TR_TENSOR_DIAGONAL_PATCH_ALMOST_SCALE; TR_TENSOR_DIAGONAL_PATCH_STRAIGHTEN_JOINT_EL; IN_CROSS;
    TR_TENSOR_DIAGONAL_PATCH_ABOVE_MONO; TR_TENSOR_DIAGONAL_PATCH_ABOVE_INT;
    TR_TENSOR_DIAGONAL_PATCH_BELOW_INT; tr_tensor_diagonal_patch_polygon_spot_kernel]);;

(* The induction on energy, over polygons with states in num.                *)

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_DEPTH_LEMMA = prove
 (`!N J depth.
     tr_tensor_diagonal_crossing_rule /\ 0 < J /\ N * N <= J
     ==> !C A D. 0 < D
                 ==> ?W. !w. W <= w
                     ==> !s. 0 < s /\ s <= N
                         ==> !P:(num)tr_tensor_diagonal_patch_polygon.
                               tr_tensor_diagonal_patch_polygon N w s P /\
                               tr_tensor_diagonal_patch_polygon_small N w s P C /\
                               tr_tensor_diagonal_patch_polygon_energy N P < depth * (w DIV J)
                               ==> tr_tensor_diagonal_patch_polygon_approx N w s P (A * w) (w DIV D)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [STRIP_TAC THEN REPEAT STRIP_TAC THEN EXISTS_TAC `0` THEN REWRITE_TAC[MULT_CLAUSES; LT];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN FIRST_X_ASSUM(MP_TAC o C MP th)) THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`(C + C + A + 1) * (2 * J)`; `D * 2`] o REWRITE_RULE[tr_tensor_diagonal_crossing_rule] o
    check ((=) `tr_tensor_diagonal_crossing_rule` o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:num` (X_CHOOSE_THEN `W1:num` (LABEL_TAC "cross"))) THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL [`C + 4 * B + 4`; `B + A + 2`; `D * 2`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN `W2:num` (LABEL_TAC "child"))] THEN
  MP_TAC(SPEC `J:num` TR_TENSOR_DIAGONAL_PATCH_TENDSTO_DIV_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `W3:num` o SPEC `W1:num`) THEN
  MP_TAC(SPECL [`2 * C + 100`; `2`; `D:num`] TR_TENSOR_DIAGONAL_PATCH_EVENTUALLY_EXP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `W4:num`) THEN
  EXISTS_TAC `W2 + W3 + W4 + J` THEN X_GEN_TAC `w:num` THEN DISCH_TAC THEN
  X_GEN_TAC `s:num` THEN STRIP_TAC THEN X_GEN_TAC `P:(num)tr_tensor_diagonal_patch_polygon` THEN STRIP_TAC THEN
  SUBGOAL_THEN `W1 <= w DIV J /\ (2 * C + 100) * w + 2 <= 2 EXP (w DIV D) /\ J <= w /\ 0 < w /\ w DIV J <= w /\
                W2 <= w` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_X_ASSUM MATCH_MP_TAC) THEN REWRITE_TAC[DIV_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `tr_tensor_diagonal_patch_noncrossing
                   (tr_tensor_diagonal_patch_web_fat N (tr_tensor_diagonal_patch_polygon_web (P:(num)tr_tensor_diagonal_patch_polygon)) (w DIV J))` THENL
   [MATCH_MP_TAC (INST_TYPE [`:num`,`:A`] TR_TENSOR_DIAGONAL_PATCH_POLYGON_APPROX_OF_THIN) THEN
    EXISTS_TAC `C:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_POLYGON_SMALL_THIN THEN
      MAP_EVERY EXISTS_TAC [`C:num`; `w DIV J`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [TRANS_TAC LE_TRANS `J * w DIV J` THEN ASM_REWRITE_TAC[LE_MULT_RCANCEL; DIV_MUL_LE];
        TRANS_TAC LE_TRANS `2 EXP (w DIV D)` THEN ASM_SMT_TAC[LE_EXP; DIV_LE]];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `w:num`; `s:num`; `P:(num)tr_tensor_diagonal_patch_polygon`; `w DIV J`]
    TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `S:(num)tr_tensor_diagonal_patch_polygon_spot`) THEN
  REMOVE_THEN "cross" (MP_TAC o SPEC `w DIV J`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `t:num->tr_tensor_diagonal_crossing_term`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "test"))))) THEN
  MATCH_MP_TAC (INST_TYPE [`:num`,`:A`] TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_APPROX) THEN
  MAP_EVERY EXISTS_TAC [`w DIV J`; `S:(num)tr_tensor_diagonal_patch_polygon_spot`; `C:num`; `B:num`; `r:num`;
    `((C + C + A + 1) * (2 * J)) * w DIV J`; `(B + A + 2) * w`; `w DIV J DIV (D * 2)`; `w DIV (D * 2)`;
    `t:num->tr_tensor_diagonal_crossing_term`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:(num->num#num)#num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `z:(num->num#num)#num` o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[tr_tensor_diagonal_patch_polygon_spot]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "test" (MP_TAC o SPECL
      [`tr_tensor_diagonal_patch_polygon_spot_a (S:(num)tr_tensor_diagonal_patch_polygon_spot) z`;
       `tr_tensor_diagonal_patch_polygon_spot_b (S:(num)tr_tensor_diagonal_patch_polygon_spot) z`;
       `tr_tensor_diagonal_patch_polygon_spot_c (S:(num)tr_tensor_diagonal_patch_polygon_spot) z`;
       `tr_tensor_diagonal_patch_polygon_spot_d (S:(num)tr_tensor_diagonal_patch_polygon_spot) z`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `v:int`) THEN
    REWRITE_TAC[tr_tensor_diagonal_patch_almost; tr_tensor_diagonal_patch_above; tr_tensor_diagonal_patch_below;
                tr_tensor_diagonal_patch_polygon_spot_test; tr_tensor_diagonal_patch_polygon_spot_resolved] THEN
    ASM_SMT_TAC[REAL_ZPOW_NUM; REAL_ZPOW_NEG];
    REMOVE_THEN "child" (MP_TAC o SPEC `w:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `s:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `Q:(num)tr_tensor_diagonal_patch_polygon` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
    SUBGOAL_THEN `w DIV J DIV (D * 2) <= w DIV (D * 2)` MP_TAC THENL
     [MATCH_MP_TAC DIV_MONO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM DIV_DIV] THEN MP_TAC(SPECL [`w DIV D`; `2`] DIV_MUL_LE) THEN ARITH_TAC;
    MP_TAC(SPECL [`w:num`; `J:num`] TR_TENSOR_DIAGONAL_PATCH_DIV_LOWER) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    TRANS_TAC LE_TRANS `(C + C + A + 1) * w` THEN ASM_SMT_TAC[LE_MULT_LCANCEL; MULT_ASSOC];
    SUBGOAL_THEN `B * w DIV J <= B * w` ASSUME_TAC THENL [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ALL_TAC] THEN
    ASM_SMT_TAC[DIV_LE]]);;

let TR_TENSOR_DIAGONAL_PATCH_STRAIGHTEN_APPROX_CONG = prove
 (`!N w s (P:(A)tr_tensor_diagonal_patch_polygon) (Q:(B)tr_tensor_diagonal_patch_polygon) n d.
     (!x. x IN tr_tensor_diagonal_patch_bdy w s
          ==> tr_tensor_diagonal_patch_polygon_eval N Q x = tr_tensor_diagonal_patch_polygon_eval N P x)
     ==> (tr_tensor_diagonal_patch_polygon_approx N w s Q n d <=>
          tr_tensor_diagonal_patch_polygon_approx N w s P n d)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_diagonal_patch_polygon_approx]);;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_STRAIGHTEN = prove
 (`!N C A.
     tr_tensor_diagonal_crossing_rule
     ==> ?W. !w. W <= w
         ==> !s. 0 < s /\ s <= N
             ==> !P:(Y)tr_tensor_diagonal_patch_polygon.
                   tr_tensor_diagonal_patch_polygon N w s P /\ tr_tensor_diagonal_patch_polygon_small N w s P C
                   ==> tr_tensor_diagonal_patch_polygon_approx N w s P (A * w) w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `N * N + 1`; `((N * N) * (32 * (N * N))) * (2 * (N * N + 1)) + 1`]
    TR_TENSOR_DIAGONAL_PATCH_POLYGON_DEPTH_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`C:num`; `A:num`; `1`]) THEN REWRITE_TAC[ARITH; DIV_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `W1:num` (LABEL_TAC "dl")) THEN
  EXISTS_TAC `W1 + N * N + 1` THEN X_GEN_TAC `w:num` THEN DISCH_TAC THEN
  X_GEN_TAC `s:num` THEN STRIP_TAC THEN X_GEN_TAC `P:(Y)tr_tensor_diagonal_patch_polygon` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `w:num`; `s:num`; `P:(Y)tr_tensor_diagonal_patch_polygon`]
    TR_TENSOR_DIAGONAL_PATCH_POLYGON_TO_NUM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(num)tr_tensor_diagonal_patch_polygon` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`N:num`; `w:num`; `s:num`; `P:(Y)tr_tensor_diagonal_patch_polygon`;
                 `Q:(num)tr_tensor_diagonal_patch_polygon`; `A * w`; `w:num`]
    TR_TENSOR_DIAGONAL_PATCH_STRAIGHTEN_APPROX_CONG) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "dl" (MP_TAC o SPEC `w:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `0 < w DIV (N * N + 1) /\ w <= (2 * (N * N + 1)) * w DIV (N * N + 1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SIMP_TAC[ARITH_RULE `0 < n <=> 1 <= n`; LE_RDIV_EQ; ARITH_RULE `~(N * N + 1 = 0)`] THEN
      ASM_ARITH_TAC;
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_DIV_LOWER THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `tr_tensor_diagonal_patch_polygon_web (P:(Y)tr_tensor_diagonal_patch_polygon)`; `32 * w`]
    TR_TENSOR_DIAGONAL_PATCH_ENERGY_LE) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_patch_polygon_small N w s (P:(Y)tr_tensor_diagonal_patch_polygon) C` THEN
    SIMP_TAC[tr_tensor_diagonal_patch_polygon_small];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM tr_tensor_diagonal_patch_polygon_energy] THEN
  ABBREV_TAC `q = w DIV (N * N + 1)` THEN ABBREV_TAC `c = (N * N) * 32 * (N * N)` THEN
  SUBGOAL_THEN `(N * N) * (32 * w) * (N * N) = c * w` SUBST1_TAC THENL
   [EXPAND_TAC "c" THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  TRANS_TAC LET_TRANS `c * w` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC LET_TRANS `(c * (2 * (N * N + 1))) * q` THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM MULT_ASSOC; LE_MULT_LCANCEL] THEN DISJ2_TAC THEN ASM_REWRITE_TAC[MULT_ASSOC];
    REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC]);;
