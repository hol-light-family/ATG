(* ========================================================================= *)
(* A fine mesh on the logarithmic circle of length B with N cells, the lifts *)
(* of its cells by integer periods, and the deterministic choice of the step *)
(* so that boundary losses are dispersed for every translate of a separated  *)
(* sample.                                                                   *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - The mesh is the fixed-width one: rh_primes_round_mesh B N d is the     *)
(*    validity predicate (B/N/2 <= d <= B/N, B - B/N <= N d) and             *)
(*    rh_primes_round_cut B N d i = i d for i < N, B for i >= N.             *)
(*  - The cells are the numbers i < N; integer lifts k are real numbers      *)
(*    with integer k (as in Library/floor.ml).                               *)
(*  - The dispersal condition is rh_primes_round_disperses;                  *)
(*    RH_PRIMES_ROUND_EXISTS_DISPERSING_MESH gives the step d.               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/floor.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The fixed-width mesh of [0,B] with N cells: cuts i d for i < N and B at   *)
(* N; lifts k are integers (real numbers k with integer k).                  *)
(* ------------------------------------------------------------------------- *)

let rh_primes_round_mesh = new_definition
 `rh_primes_round_mesh (B:real) (N:num) (d:real) <=>
        &0 < B /\ 0 < N /\ B / &N / &2 <= d /\ d <= B / &N /\
        B - B / &N <= &N * d`;;

let rh_primes_round_cut = new_definition
 `rh_primes_round_cut (B:real) (N:num) (d:real) (i:num) =
        if i < N then &i * d else B`;;

let rh_primes_round_left = new_definition
 `rh_primes_round_left (B:real) (N:num) (d:real) (i:num) (k:real) =
        rh_primes_round_cut B N d i + k * B`;;

let rh_primes_round_right = new_definition
 `rh_primes_round_right (B:real) (N:num) (d:real) (i:num) (k:real) =
        rh_primes_round_cut B N d (i + 1) + k * B`;;

let RH_PRIMES_ROUND_MESH_BASIC = prove
 (`!B N d. rh_primes_round_mesh B N d
           ==> &0 < d /\ &N * d <= B /\ &1 <= &N /\ &0 < &N`,
  ASM_SMT_TAC[rh_primes_round_mesh; REAL_LT_DIV; REAL_LE_RDIV_EQ]);;

let RH_PRIMES_ROUND_CUT_0 = prove
 (`!B N d. rh_primes_round_mesh B N d ==> rh_primes_round_cut B N d 0 = &0`,
  SIMP_TAC[rh_primes_round_mesh; rh_primes_round_cut; REAL_MUL_LZERO]);;

let RH_PRIMES_ROUND_CUT_N = prove
 (`!B N d. rh_primes_round_cut B N d N = B`,
  REWRITE_TAC[rh_primes_round_cut; LT_REFL]);;

let RH_PRIMES_ROUND_CUT_MONO = prove
 (`!B N d i j. rh_primes_round_mesh B N d /\ i <= j
               ==> rh_primes_round_cut B N d i <= rh_primes_round_cut B N d j`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRIMES_ROUND_MESH_BASIC) THEN
  REWRITE_TAC[rh_primes_round_cut] THEN
  REPEAT COND_CASES_TAC THEN TRY(ASM_ARITH_TAC) THEN REWRITE_TAC[] THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_OF_NUM_LE; REAL_LT_IMP_LE];
    TRANS_TAC REAL_LE_TRANS `&N * d` THEN
    ASM_SMT_TAC[REAL_LE_RMUL]]);;

let RH_PRIMES_ROUND_CUT_BOUNDS = prove
 (`!B N d i. rh_primes_round_mesh B N d /\ i <= N
             ==> &0 <= rh_primes_round_cut B N d i /\
                 rh_primes_round_cut B N d i <= B`,
  ASM_SMT_TAC[RH_PRIMES_ROUND_CUT_MONO; RH_PRIMES_ROUND_CUT_0; LE_0; RH_PRIMES_ROUND_CUT_N]);;

let RH_PRIMES_ROUND_MESH_BOUNDS = prove
 (`!B N d i k. rh_primes_round_mesh B N d /\ i < N
               ==> k * B <= rh_primes_round_left B N d i k /\
                   rh_primes_round_right B N d i k <= k * B + B`,
  ASM_SMT_TAC[rh_primes_round_left; rh_primes_round_right; RH_PRIMES_ROUND_CUT_BOUNDS]);;

let RH_PRIMES_ROUND_MESH_LENGTH = prove
 (`!B N d i k. rh_primes_round_mesh B N d /\ i < N
               ==> B / &N / &2 <= rh_primes_round_right B N d i k -
                                  rh_primes_round_left B N d i k /\
                   rh_primes_round_right B N d i k -
                   rh_primes_round_left B N d i k <= &2 * (B / &N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRIMES_ROUND_MESH_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_primes_round_mesh]) THEN
  ASM_REWRITE_TAC[rh_primes_round_left; rh_primes_round_right; rh_primes_round_cut;
    REAL_ARITH `(a + k) - (b + k) = a - b:real`] THEN COND_CASES_TAC THENL
   [ASM_SMT_TAC[];
    SUBGOAL_THEN `i + 1 = N` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[]]);;

let RH_PRIMES_ROUND_MESH_ORDERED = prove
 (`!B N d i j k l.
        rh_primes_round_mesh B N d /\ i < N /\ j < N /\
        integer k /\ integer l /\ k < l
        ==> rh_primes_round_right B N d i k <= rh_primes_round_left B N d j l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PRIMES_ROUND_MESH_BOUNDS) THEN
  MP_TAC(SPECL [`B:real`; `N:num`; `d:real`; `j:num`; `l:real`]
    RH_PRIMES_ROUND_MESH_BOUNDS) THEN
  MP_TAC(SPECL [`k + &1`; `l:real`; `B:real`] REAL_LE_RMUL) THEN
  ASM_SMT_TAC[rh_primes_round_mesh; REAL_LT_INTEGERS]);;

let RH_PRIMES_ROUND_MESH_SEPARATED = prove
 (`!B N d i j k l.
        rh_primes_round_mesh B N d /\ i < N /\ j < N /\ ~(i = j) /\
        integer k /\ integer l
        ==> rh_primes_round_right B N d i k <= rh_primes_round_left B N d j l \/
            rh_primes_round_right B N d j l <= rh_primes_round_left B N d i k`,
  ASM_SMT_TAC[RH_PRIMES_ROUND_MESH_ORDERED; rh_primes_round_left; rh_primes_round_right;
    REAL_LE_RADD; RH_PRIMES_ROUND_CUT_MONO]);;

let RH_PRIMES_ROUND_MESH_RIGHT_EQ_LEFT = prove
 (`!B N d i k.
        rh_primes_round_mesh B N d /\ i < N /\ integer k
        ==> ?j l. j < N /\ integer l /\ (l = k \/ l = k + &1) /\
                  rh_primes_round_right B N d i k = rh_primes_round_left B N d j l`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `i + 1 < N` THENL
   [MAP_EVERY EXISTS_TAC [`i + 1`; `k:real`] THEN
    ASM_REWRITE_TAC[rh_primes_round_left; rh_primes_round_right];
    MAP_EVERY EXISTS_TAC [`0`; `k + &1`] THEN
    ASM_SMT_TAC[INTEGER_CLOSED; rh_primes_round_left; rh_primes_round_right;
      RH_PRIMES_ROUND_CUT_0; RH_PRIMES_ROUND_CUT_N]]);;

let RH_PRIMES_ROUND_MESH_COVER = prove
 (`!B N d x.
        rh_primes_round_mesh B N d
        ==> ?i k. i < N /\ integer k /\
                  rh_primes_round_left B N d i k <= x /\
                  x <= rh_primes_round_right B N d i k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRIMES_ROUND_MESH_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_primes_round_mesh]) THEN
  ABBREV_TAC `k = floor(x / B)` THEN
  SUBGOAL_THEN `integer k /\ &0 <= x - k * B /\ x - k * B < B` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FLOOR; REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `y = x - k * B` THEN
  MP_TAC(SPEC `y / d` FLOOR_POS) THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MP_TAC(SPEC `y / d` FLOOR) THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ] THEN
  STRIP_TAC THEN
  EXISTS_TAC `MIN n (N - 1)` THEN EXISTS_TAC `k:real` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `0 < (N:num)` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[rh_primes_round_left; rh_primes_round_right; rh_primes_round_cut] THEN
  ASM_CASES_TAC `n < (N:num)` THENL
   [SUBGOAL_THEN `MIN n (N - 1) = n` SUBST1_TAC THENL
     [UNDISCH_TAC `n < (N:num)` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[];
    SUBGOAL_THEN `MIN n (N - 1) = N - 1 /\ N - 1 < N /\ ~(N - 1 + 1 < N)`
      STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~(n < (N:num))` THEN UNDISCH_TAC `0 < (N:num)` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&(N - 1) = &N - &1` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; ARITH_RULE `0 < N ==> 1 <= N`]; ALL_TAC] THEN
    SUBGOAL_THEN `&N <= &n` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN UNDISCH_TAC `~(n < (N:num))` THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`&N:real`; `&n:real`; `d:real`] REAL_LE_RMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Dispersal of boundary hits and the choice of the step.                    *)
(* ------------------------------------------------------------------------- *)

let rh_primes_round_disperses = new_definition
 `rh_primes_round_disperses (B:real) (N:num) (d:real) (P:A->bool)
                            (x:A->real) (delta:real) <=>
   !t k p q i j. integer k /\ p IN P /\ q IN P /\ i < N /\ j < N /\
                 abs(x p + t - rh_primes_round_left B N d i k) <= &3 * delta /\
                 abs(x q + t - rh_primes_round_left B N d j k) <= &3 * delta
                 ==> p = q`;;

let RH_PRIMES_ROUND_AVOID = prove
 (`!(Is:A->bool) f a r.
        FINITE Is /\ &0 < r
        ==> ?x. a <= x /\ x <= a + &(CARD Is) * (&3 * r) /\
                !i. i IN Is ==> r < abs(x - f i)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. n <= CARD(Is:A->bool)
        ==> ?i. i IN Is /\ abs((a + &n * (&3 * r)) - f i) <= r`
  MP_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a + &n * (&3 * r)` o
       REWRITE_RULE[NOT_EXISTS_THM]) THEN
    REWRITE_TAC[DE_MORGAN_THM; NOT_FORALL_THM; NOT_IMP; REAL_NOT_LT] THEN
    ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_LADD; REAL_LE_RMUL];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:num->A`) THEN
  SUBGOAL_THEN
   `?n m. n <= CARD(Is:A->bool) /\ m <= CARD Is /\ n < m /\ (g:num->A) n = g m`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `CARD(IMAGE (g:num->A) {n:num | n <= CARD(Is:A->bool)}) = CARD Is + 1`
    MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_LE] THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN REWRITE_TAC[FINITE_NUMSEG_LE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`IMAGE (g:num->A) {n:num | n <= CARD(Is:A->bool)}`;
                   `Is:A->bool`] CARD_SUBSET) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
      ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&n + &1`; `&m:real`; `&3 * r`] REAL_LE_RMUL) THEN
  ASM_SMT_TAC[]);;

let RH_PRIMES_ROUND_DISPERSE_LEMMA = prove
 (`!d n y delta.
        1 <= n /\ abs(&n * d - y) <= &6 * delta /\ &6 * delta < abs(d - y / &n)
        ==> F`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `d - y / &n = (&n * d - y) / &n` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `&1 <= &n` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  UNDISCH_TAC `&6 * delta < abs((&n * d - y) / &n)` THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_NUM; REAL_LT_RDIV_EQ;
    REAL_ARITH `&1 <= x ==> &0 < x`] THEN
  MP_TAC(SPECL [`&6 * delta`; `&1`; `&n:real`] REAL_LE_LMUL) THEN
  ASM_SMT_TAC[]);;

let RH_PRIMES_ROUND_EXISTS_DISPERSING_MESH = prove
 (`!B N (P:A->bool) x delta.
        &0 < B /\ 0 < N /\ FINITE P /\ &0 < delta /\
        (!p q. p IN P /\ q IN P /\ ~(p = q) ==> &6 * delta < abs(x p - x q)) /\
        (&N * (&(CARD P) * &(CARD P))) * (&18 * delta) <= (B / &N / &2) / &N
        ==> ?d. rh_primes_round_mesh B N d /\
                rh_primes_round_disperses B N d P x delta`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &N /\ &0 < &N` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`{i:num | i < N} CROSS ((P:A->bool) CROSS P)`;
                 `\z:num#A#A. ((x:A->real)(FST(SND z)) - x(SND(SND z))) / &(FST z)`;
                 `B / &N - B / &N / &2 / &N`; `&6 * delta`] RH_PRIMES_ROUND_AVOID) THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; CARD_CROSS; CARD_NUMSEG_LT;
               GSYM REAL_OF_NUM_MUL] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_CROSS; IN_ELIM_THM; FORALL_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:real` THEN
  SUBGOAL_THEN `&0 < B / &N / &2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `B / &N / &2 / &N <= B / &N / &2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MP_TAC(SPECL [`B / &N / &2`; `&1`; `&N:real`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&N * (B / &N) = B` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < &N` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&N * (B / &N / &2 / &N) = B / &N / &2` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < &N` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[rh_primes_round_mesh] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`&N:real`; `B / &N - B / &N / &2 / &N`; `d:real`]
        REAL_LE_LMUL) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_SUB_LDISTRIB] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[rh_primes_round_disperses] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `i:num = j` THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  SUBGOAL_THEN
   `!i j p q. i < N /\ j < N /\ j < i /\ p IN P /\ q IN P /\
              abs((x:A->real) p + t - rh_primes_round_left B N d i k) <= &3 * delta /\
              abs(x q + t - rh_primes_round_left B N d j k) <= &3 * delta
              ==> F`
  (fun th -> FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP
               (ARITH_RULE `~(i:num = j) ==> j < i \/ i < j`)) THEN
             ASM_MESON_TAC[th]) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_PRIMES_ROUND_DISPERSE_LEMMA THEN
  MAP_EVERY EXISTS_TAC [`d:real`; `(i':num) - j'`; `(x:A->real) p' - x q'`; `delta:real`] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `j' < (i':num)` THEN ARITH_TAC;
    UNDISCH_TAC `abs ((x:A->real) p' + t - rh_primes_round_left B N d i' k) <=
                 &3 * delta` THEN
    UNDISCH_TAC `abs ((x:A->real) q' + t - rh_primes_round_left B N d j' k) <=
                 &3 * delta` THEN
    ASM_SIMP_TAC[rh_primes_round_left; rh_primes_round_cut; GSYM REAL_OF_NUM_SUB;
                 LT_IMP_LE] THEN
    REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL [`(i':num) - j'`; `p':A`; `q':A`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [UNDISCH_TAC `i' < (N:num)` THEN ARITH_TAC; REWRITE_TAC[]]]);;
