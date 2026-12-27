(* ========================================================================= *)
(* The contradiction in numbers. With Delta = n S^120, the activation        *)
(* inequality at m = mstar (ideal gain at least 10 Delta from the partial    *)
(* bonus over the wire cost AT log mstar; loss at most 3 Delta on the        *)
(* stack; the actual test costs at most Delta more; the saving n S^180 of    *)
(* the errors pays even for the full width; marking fee, binary sums and     *)
(* recovery toll are small) is false (ABC_COST_FINAL_MISMATCH); and a        *)
(* price range of at most 3 n S^120 over the list forces a label with a      *)
(* small increment (ABC_COST_SMALL_STEP: the pigeonhole estimate             *)
(* ABC_COST_MARKED_TENSOR_PIGEONHOLE applied to twice the price).            *)
(*                                                                           *)
(*   ABC_COST_FINAL_MISMATCH              the activation inequality is false *)
(*   ABC_COST_SMALL_STEP                  a label with a small increment     *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_scale.ml and of ABC/abc_cost_scene.ml).  *)
(* - The scale is s:real#num with the hypothesis abc_scale s; S, n, N,       *)
(*   mstar are abc_scale_s s, abc_scale_n s, abc_scale_big_n s,              *)
(*   abc_scale_mstar s, and log mstar is log(&(abc_scale_mstar s))           *)
(*   (mstar >= 1); the scene is abc_scale_scene s (ABC/abc_cost_stack.ml),   *)
(*   with the sites abc_cost_scene_a, _m, _t and abc_cost_scene_sites; AT    *)
(*   is the distance dist of the sites a and t, and the width is             *)
(*   tr_tensor_flat_width.                                                   *)
(* - In ABC_COST_SMALL_STEP the labels are the i < abc_scale_big_n s with    *)
(*   1 <= i, and the prices are a function f:num->real.                      *)
(* - Lemmas: ABC_COST_FINAL_SCENE_LEMMA (g, height and AT of the scene at    *)
(*   the master scale) and ABC_COST_FINAL_MISMATCH_LEMMA (the arithmetic of  *)
(*   ABC_COST_FINAL_MISMATCH, with the scene quantities as variables).       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_marked_spec.ml";;
needs "ABC/abc_cost_geometry.ml";;
needs "ABC/abc_cost_marked_tools.ml";;
needs "ABC/abc_scale_logs.ml";;
needs "ABC/abc_scale_power.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The scene at the master scale and the arithmetic core of the mismatch.    *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_FINAL_SCENE_LEMMA = prove
 (`!s:real#num.
        abc_scale s
        ==> abc_cost_scene_g (abc_scale_scene s) = abc_scale_s s pow 20 /\
            abc_cost_scene_height (abc_scale_scene s) =
            &1 / abc_scale_s s pow 40 /\
            dist(abc_cost_scene_a (abc_scale_scene s),
                 abc_cost_scene_t (abc_scale_scene s)) =
            &2 + abc_scale_s s pow 20`,
  ASM_SMT_TAC[ABC_COST_SCENE_OF_SCALE; ABC_SCALE_ONE_LE_S; abc_scale_scene;
    ABC_COST_SCENE_DIST_AT]);;

let ABC_COST_FINAL_MISMATCH_LEMMA = prove
 (`!(s:real#num) AT w w3 t lm u P v b.
        abc_scale s /\
        AT = &2 + abc_scale_s s pow 20 /\
        t = &1 / abc_scale_s s pow 40 /\
        w <= AT + t pow 2 /\ AT + t pow 2 / &10 <= w3 /\
        &100 * &(abc_scale_n s) * abc_scale_b s <= lm /\
        lm <= &101 * &(abc_scale_n s) * abc_scale_b s /\
        u <= P /\ v <= &(abc_scale_n s) * abc_scale_s s pow 5 + b
        ==> (&1 + (w + &1) * &300 / abc_scale_zeta s) +
            max (u + AT * lm + AT * v)
                (P + AT * b - &(abc_scale_n s) * abc_scale_s s pow 180 +
                 w * (lm + log(&2))) +
            &2 * w * log(&2) + &1 <
            P - &3 * &(abc_scale_n s) * abc_scale_s s pow 120 + w3 * lm +
            AT * b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_scale_b; abc_scale_zeta] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&10 pow 10 <= abc_scale_s s /\ 1 <= abc_scale_n s`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[abc_scale]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&5 * abc_scale_s s pow 20 <= abc_scale_s s pow 21 /\
    &300 * abc_scale_s s pow 22 <= abc_scale_s s pow 120 /\
    &101 * abc_scale_s s pow 120 <= abc_scale_s s pow 180 /\
    &1 * abc_scale_s s pow 26 <= abc_scale_s s pow 120 /\
    &1 * abc_scale_s s pow 21 <= abc_scale_s s pow 120`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_SCALE_MUL_POWER_LE; ARITH; REAL_OF_NUM_POW;
                 REAL_OF_NUM_LE];
    ALL_TAC] THEN
  ABBREV_TAC `S = abc_scale_s s` THEN
  ABBREV_TAC `N = &(abc_scale_n s):real` THEN
  SUBGOAL_THEN `&1 <= S /\ &0 < S` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&1 <= S pow 20 /\ &1 <= S pow 120 /\ &0 <= S pow 5 /\ &0 <= S pow 200`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LE_1; REAL_POW_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `(w + &1) * &300 / (&1 / S) = (w + &1) * (&300 * S)`
  SUBST1_TAC THENL
   [AP_TERM_TAC THEN UNDISCH_TAC `&0 < S` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `t pow 2 * S pow 200 = S pow 120` (LABEL_TAC "t2") THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < S` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= t pow 2 /\ t pow 2 <= &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
    ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_LDIV_EQ; REAL_POW_LE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log(&2) /\ log(&2) <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_POS; LOG_LE]; ALL_TAC] THEN
  (let NN_TAC wit =
     MATCH_MP_TAC(REAL_ARITH `!p. &0 <= p /\ b - a = p ==> a <= b`) THEN
     EXISTS_TAC wit THEN CONJ_TAC THENL
      [ASM_SMT_TAC[REAL_LE_MUL];
       USE_THEN "t2" MP_TAC THEN CONV_TAC REAL_RING] in
   SUBGOAL_THEN `&1 <= N * S pow 120 /\ &0 <= N * S pow 200`
   STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
      [NN_TAC `(N - &1) * S pow 120 + (S pow 120 - &1)`;
       NN_TAC `N * S pow 200`];
     ALL_TAC] THEN
   SUBGOAL_THEN `(w + &1) * (&300 * S) <= N * S pow 120` ASSUME_TAC THENL
    [NN_TAC `(AT + &1 - w) * (&300 * S) + (S pow 21 - AT - &2) * (&300 * S) +
             (S pow 120 - &300 * S pow 22) + (N - &1) * S pow 120`;
     ALL_TAC] THEN
   SUBGOAL_THEN `w * log(&2) <= N * S pow 120` ASSUME_TAC THENL
    [NN_TAC `(AT + &1 - w) * log(&2) + (AT + &1) * (&1 - log(&2)) +
             (S pow 120 - AT - &1) + (N - &1) * S pow 120`;
     ALL_TAC] THEN
   SUBGOAL_THEN `AT * (N * S pow 5) <= N * S pow 120` ASSUME_TAC THENL
    [NN_TAC `(S pow 21 - AT) * (N * S pow 5) + N * (S pow 120 - S pow 26)`;
     ALL_TAC] THEN
   SUBGOAL_THEN `AT * lm + &10 * (N * S pow 120) <= w3 * lm` ASSUME_TAC THENL
    [NN_TAC `(w3 - AT - t pow 2 / &10) * lm +
             (t pow 2 / &10) * (lm - &100 * N * S pow 200)`;
     ALL_TAC] THEN
   SUBGOAL_THEN `w * lm <= AT * lm + N * S pow 180` ASSUME_TAC THENL
    [NN_TAC `(AT + t pow 2 - w) * lm +
             t pow 2 * (&101 * N * S pow 200 - lm) +
             N * (S pow 180 - &101 * S pow 120)`;
     ALL_TAC] THEN
   SUBGOAL_THEN `AT * v <= AT * (N * S pow 5) + AT * b` ASSUME_TAC THENL
    [NN_TAC `AT * (N * S pow 5 + b - v)`; ALL_TAC] THEN
   ASM_REAL_ARITH_TAC));;

(* ------------------------------------------------------------------------- *)
(* The activation inequality is violated at m = mstar.                       *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_FINAL_MISMATCH = prove
 (`!(s:real#num) (u:real) (P:real) (v:real) (b:real).
        abc_scale s /\ u <= P /\
        v <= &(abc_scale_n s) * abc_scale_s s pow 5 + b
        ==> abc_cost_marking_cost s +
            max (u + dist(abc_cost_scene_a (abc_scale_scene s),
                          abc_cost_scene_t (abc_scale_scene s)) *
                     log(&(abc_scale_mstar s)) +
                 dist(abc_cost_scene_a (abc_scale_scene s),
                      abc_cost_scene_t (abc_scale_scene s)) * v)
                (P + dist(abc_cost_scene_a (abc_scale_scene s),
                          abc_cost_scene_t (abc_scale_scene s)) * b -
                 &(abc_scale_n s) * abc_scale_s s pow 180 +
                 tr_tensor_flat_width
                   (abc_cost_scene_sites (abc_scale_scene s)) *
                 (log(&(abc_scale_mstar s)) + log(&2))) +
            &2 * tr_tensor_flat_width
                   (abc_cost_scene_sites (abc_scale_scene s)) * log(&2) +
            &1 <
            P - &3 * &(abc_scale_n s) * abc_scale_s s pow 120 +
            tr_tensor_flat_width {abc_cost_scene_a (abc_scale_scene s),
                                  abc_cost_scene_m (abc_scale_scene s),
                                  abc_cost_scene_t (abc_scale_scene s)} *
            log(&(abc_scale_mstar s)) +
            dist(abc_cost_scene_a (abc_scale_scene s),
                 abc_cost_scene_t (abc_scale_scene s)) * b`,
  ASM_SMT_TAC[abc_cost_marking_cost; ABC_COST_FINAL_MISMATCH_LEMMA;
    ABC_COST_FINAL_SCENE_LEMMA; ABC_SCALE_LE_LOG_MSTAR; ABC_SCALE_LOG_MSTAR_LE;
    ABC_COST_SCENE_WIDTH_UPPER; ABC_COST_SCENE_WIDTH_LOWER]);;


(* ------------------------------------------------------------------------- *)
(* A small increment along the list.                                         *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_SMALL_STEP = prove
 (`!(s:real#num) (f:num->real).
        abc_scale s /\
        f (abc_scale_big_n s) - f 1 <=
        &3 * &(abc_scale_n s) * abc_scale_s s pow 120
        ==> ?i. i < abc_scale_big_n s /\ 1 <= i /\
                f (i + 1) <= f i + &1 / (&2 * &(abc_scale_mstar s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`&(abc_scale_n s) * abc_scale_b s`; `abc_scale_big_n s`;
                 `\j:num. &2 * f j`]
         ABC_COST_MARKED_TENSOR_PIGEONHOLE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_SCALE_ONE_LE_N_B] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`s:real#num`; `abc_scale_big_n s`]
        ABC_SCALE_BIG_N_LE_IFF) THEN REWRITE_TAC[LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&6 * (&(abc_scale_n s) * abc_scale_s s pow 120) <=
      &100 * (&(abc_scale_n s) * abc_scale_b s)`
    MP_TAC THENL
     [REWRITE_TAC[abc_scale_b; REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS];
        ASM_SMT_TAC[];
        ASM_SIMP_TAC[REAL_POW_LE; ABC_SCALE_S_POS; REAL_LT_IMP_LE];
        MATCH_MP_TAC REAL_POW_MONO THEN ASM_SIMP_TAC[ABC_SCALE_ONE_LE_S] THEN
        ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:num` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&(abc_scale_mstar s)`) THEN
  ASM_SIMP_TAC[REAL_POS; ABC_SCALE_MSTAR_LE] THEN
  SUBGOAL_THEN `&0 < &(abc_scale_mstar s)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; ABC_SCALE_MSTAR_POS]; ALL_TAC] THEN
  SPEC_TAC(`&(abc_scale_mstar s):real`,`m:real`) THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `y <= x + c <=> y - x <= c`; REAL_LE_RDIV_EQ;
               REAL_ARITH `&0 < m ==> &0 < &2 * m`] THEN
  UNDISCH_TAC `m * &2 * f (i + 1) <= m * &2 * f i + &1` THEN
  REAL_ARITH_TAC);;
