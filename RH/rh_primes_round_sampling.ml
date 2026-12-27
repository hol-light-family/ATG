(* ========================================================================= *)
(* Finite sampling on a mesh (RH_PRIMES_ROUND_MESH_SAMPLE): choose one       *)
(* integer lift per mesh cell so that the lifted cells, trimmed by delta,    *)
(* capture the smoothed mass of a separated weighted sample simultaneously   *)
(* at every shift t in [-R,R], up to the Hoeffding error eps, the boundary   *)
(* loss and the Lipschitz loss.                                              *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - Integer lifts are real numbers k with integer k; the periods           *)
(*    available in [-R,R] are the set rh_primes_round_periods B R of such k  *)
(*    with --R <= k B and k B + B <= R (finite for B > 0).                   *)
(*  - rh_primes_round_mesh_score, rh_primes_round_mesh_inclusion and         *)
(*    rh_primes_round_mesh_boundary_charge take the mesh data B N d          *)
(*    explicitly; the sums over the cells are sums over i < N.               *)
(*  - The bound on the sums of W over periods is taken in the form used by   *)
(*    rh_primes_smoothed, sums over 0..n of W(z + j B); the form for the     *)
(*    set rh_primes_round_periods B R is RH_PRIMES_ROUND_PERIODS_SUM.        *)
(*  - In RH_PRIMES_ROUND_MESH_SAMPLE the chosen lifts are a function a from  *)
(*    num to real with integer(a i) for i < N.                               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/floor.ml";;
needs "Multivariate/transcendentals.ml";;
needs "RH/rh_primes_round_choice.ml";;
needs "RH/rh_primes_round_mesh.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The periods available in the outer window [-R,R].                         *)
(* ------------------------------------------------------------------------- *)

let rh_primes_round_periods = new_definition
 `rh_primes_round_periods (B:real) (R:real) =
        {k | integer k /\ --R <= k * B /\ k * B + B <= R}`;;

let RH_PRIMES_ROUND_PERIODS_EQ = prove
 (`!B R. &0 < B
         ==> rh_primes_round_periods B R =
             {k | integer k /\ --floor(R / B) <= k /\ k <= floor((R - B) / B)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_primes_round_periods; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `k:real` THEN ASM_CASES_TAC `integer k` THEN ASM_REWRITE_TAC[] THEN
  BINOP_TAC THENL
   [REWRITE_TAC[REAL_ARITH `--f <= k <=> --k <= f`] THEN
    ASM_SMT_TAC[REAL_LE_FLOOR; INTEGER_CLOSED; REAL_LE_RDIV_EQ];
    ASM_SIMP_TAC[REAL_LE_FLOOR; REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC]);;

let RH_PRIMES_ROUND_PERIODS_FINITE = prove
 (`!B R. &0 < B ==> FINITE(rh_primes_round_periods B R)`,
  SIMP_TAC[RH_PRIMES_ROUND_PERIODS_EQ; FINITE_INTSEG]);;

let RH_PRIMES_ROUND_PERIODS_INTEGER = prove
 (`!B R k. k IN rh_primes_round_periods B R ==> integer k`,
  SIMP_TAC[rh_primes_round_periods; IN_ELIM_THM]);;

let RH_PRIMES_ROUND_ZERO_MEM_PERIODS = prove
 (`!B R. &0 < B /\ B <= R ==> &0 IN rh_primes_round_periods B R`,
  REWRITE_TAC[rh_primes_round_periods; IN_ELIM_THM; INTEGER_CLOSED] THEN
  REAL_ARITH_TAC);;

let RH_PRIMES_ROUND_CARD_PERIODS = prove
 (`!B R. &0 < B /\ &4 * B <= R
         ==> &(CARD(rh_primes_round_periods B R)) <= &2 * R / B`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_PRIMES_ROUND_PERIODS_EQ] THEN
  MP_TAC(SPEC `R / B` FLOOR) THEN MP_TAC(SPEC `(R - B) / B` FLOOR) THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_CARD_INTSEG_INT; INTEGER_CLOSED] THEN
  SUBGOAL_THEN `&0 <= &2 * R / B` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `(R - B) / B + R / B + &1 = &2 * R / B` MP_TAC THENL
   [UNDISCH_TAC `&0 < B` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RH_PRIMES_ROUND_PERIODS_SUM = prove
 (`!B R W c.
        &0 < B /\ (!z. &0 <= W z) /\ (!z n. sum(0..n) (\j. W(z + &j * B)) <= &1)
        ==> sum (rh_primes_round_periods B R) (\k. W(c + k * B)) <= &1`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_PRIMES_ROUND_PERIODS_EQ] THEN
  ABBREV_TAC `a = --floor(R / B)` THEN ABBREV_TAC `b = floor((R - B) / B)` THEN
  SUBGOAL_THEN `integer a /\ integer b` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN SIMP_TAC[INTEGER_CLOSED; FLOOR]; ALL_TAC] THEN
  ASM_CASES_TAC `b < a` THENL
   [SUBGOAL_THEN `{k | integer k /\ a <= k /\ k <= b} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[SUM_CLAUSES; REAL_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n. b - a = &n` (X_CHOOSE_TAC `n:num`) THENL
   [ASM_SMT_TAC[INTEGER_POS; INTEGER_CLOSED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{k | integer k /\ a <= k /\ k <= b} = IMAGE (\j. a + &j) (0..n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `k:real` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `?j. k - a = &j` (X_CHOOSE_TAC `j:num`) THENL
       [ASM_SMT_TAC[INTEGER_POS; INTEGER_CLOSED]; ALL_TAC] THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[INTEGER_CLOSED]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_IMAGE; REAL_EQ_ADD_LCANCEL; REAL_OF_NUM_EQ; o_DEF] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c + a * B`; `n:num`]) THEN
  ASM_SMT_TAC[SUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Scores, inclusion and boundary charges.                                   *)
(* ------------------------------------------------------------------------- *)

let rh_primes_round_mesh_score = new_definition
 `rh_primes_round_mesh_score (B:real) (N:num) (d:real) (P:A->bool) (x:A->real)
                        (w:A->real) (r:real) (i:num) (k:real) (t:real) =
        sum P (\p. if rh_primes_round_left B N d i k + r <= x p + t /\
                      x p + t <= rh_primes_round_right B N d i k - r
                   then w p else &0)`;;

let rh_primes_round_mesh_inclusion = new_definition
 `rh_primes_round_mesh_inclusion (B:real) (N:num) (d:real) (W:real->real) (R:real)
                            (r:real) (y:real) =
        sum {i | i < N}
          (\i. sum (rh_primes_round_periods B R)
                 (\k. if rh_primes_round_left B N d i k + r <= y /\
                         y <= rh_primes_round_right B N d i k - r
                      then W(rh_primes_round_left B N d i k) else &0))`;;

let rh_primes_round_mesh_boundary_charge = new_definition
 `rh_primes_round_mesh_boundary_charge (B:real) (N:num) (d:real) (R:real) (r:real)
                                  (y:real) =
        sum (rh_primes_round_periods B R)
          (\k. if ?i. i < N /\ abs(y - rh_primes_round_left B N d i k) <= r
               then &1 else &0)`;;

let RH_PRIMES_ROUND_SUM_ITE_LE_UNIQUE = prove
 (`!(Is:A->bool) (p:A->bool) (f:A->real) M.
        FINITE Is /\ &0 <= M /\ (!i. i IN Is /\ p i ==> f i <= M) /\
        (!i j. i IN Is /\ p i /\ j IN Is /\ p j ==> i = j)
        ==> sum Is (\i. if p i then f i else &0) <= M`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `?i:A. i IN Is /\ p i` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `sum Is (\i:A. if p i then f i else &0) =
                  sum Is (\i. if i = a then f a else &0)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[SUM_EQ];
      ASM_SIMP_TAC[SUM_DELTA]];
    SUBGOAL_THEN `sum Is (\i:A. if p i then f i else &0) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ_0 THEN ASM_MESON_TAC[]; ASM_REWRITE_TAC[]]]);;

let RH_PRIMES_ROUND_SINGLE_LE_SUM = prove
 (`!(s:A->bool) f a. FINITE s /\ a IN s /\ (!x. x IN s ==> &0 <= f x)
                     ==> f a <= sum s f`,
  ASM_SMT_TAC[SUM_POS_BOUND]);;

let RH_PRIMES_ROUND_MESH_INCLUSION_POS = prove
 (`!B N d W R r y.
        &0 < B /\ (!z. &0 <= W z)
        ==> &0 <= rh_primes_round_mesh_inclusion B N d W R r y /\
            &0 <= rh_primes_round_mesh_boundary_charge B N d R r y`,
  ASM_SMT_TAC[rh_primes_round_mesh_inclusion; rh_primes_round_mesh_boundary_charge;
    SUM_POS_LE]);;

let RH_PRIMES_ROUND_MESH_INCLUSION_BOUND = prove
 (`!B N d W R r y.
        rh_primes_round_mesh B N d /\ &4 * B <= R /\ (!z. &0 <= W z) /\
        (!z. W z <= &1) /\ (!a b. W a <= W b + abs(a - b))
        ==> (if abs y <= R / &2 then W y else &0) <=
            rh_primes_round_mesh_inclusion B N d W R r y +
            (rh_primes_round_mesh_boundary_charge B N d R r y + &2 * (B / &N))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_primes_round_mesh]) THEN
  MP_TAC(SPEC_ALL RH_PRIMES_ROUND_MESH_INCLUSION_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  MP_TAC(SPECL [`B:real`; `N:num`; `d:real`; `y:real`] RH_PRIMES_ROUND_MESH_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL RH_PRIMES_ROUND_MESH_BOUNDS) THEN
  MP_TAC(SPEC_ALL RH_PRIMES_ROUND_MESH_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `--R <= k * B /\ k * B + B <= R` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `k IN rh_primes_round_periods B R` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_primes_round_periods; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_CASES_TAC
   `rh_primes_round_left B N d i k + r <= y /\
    y <= rh_primes_round_right B N d i k - r`
  THENL
   [MATCH_MP_TAC(GEN_ALL(REAL_ARITH
     `w <= a + b /\ a <= inc /\ &0 <= bc /\ b <= e
      ==> w <= inc + (bc + e)`)) THEN
    EXISTS_TAC `W(rh_primes_round_left B N d i k):real` THEN
    EXISTS_TAC `y - rh_primes_round_left B N d i k` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[rh_primes_round_mesh_inclusion] THEN
      TRANS_TAC REAL_LE_TRANS `sum (rh_primes_round_periods B R) (\k'. if rh_primes_round_left
        B N d i k' + r <= y /\ y <= rh_primes_round_right B N d i k' - r then
        W(rh_primes_round_left B N d i k') else &0)` THEN
      CONJ_TAC THENL
       [W(MP_TAC o SPEC `k:real` o GEN `a:real` o PART_MATCH (rand o rand)
         RH_PRIMES_ROUND_SINGLE_LE_SUM o rand o snd) THEN
        ASM_SMT_TAC[RH_PRIMES_ROUND_PERIODS_FINITE];
        W(MP_TAC o SPEC `i:num` o GEN `a:num` o PART_MATCH (rand o rand)
          RH_PRIMES_ROUND_SINGLE_LE_SUM o rand o snd) THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        ASM_SMT_TAC[SUM_POS_LE]];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?j l. j < N /\ l IN rh_primes_round_periods B R /\
          abs(y - rh_primes_round_left B N d j l) <= r`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `rh_primes_round_left B N d i k + r <= y` THENL
     [MP_TAC(SPEC_ALL RH_PRIMES_ROUND_MESH_RIGHT_EQ_LEFT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `l:real`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`j:num`; `l:real`] THEN
      ASM_REWRITE_TAC[rh_primes_round_periods; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      MAP_EVERY EXISTS_TAC [`i:num`; `k:real`] THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `w <= &1 /\ &1 <= bc /\ &0 <= inc /\ &0 <= e ==> w <= inc + (bc + e)`) THEN
  REWRITE_TAC[rh_primes_round_mesh_boundary_charge] THEN
  W(MP_TAC o SPEC `l:real` o GEN `a:real` o PART_MATCH (rand o rand)
    RH_PRIMES_ROUND_SINGLE_LE_SUM o rand o lhand o rand o snd) THEN
  ASM_SMT_TAC[RH_PRIMES_ROUND_PERIODS_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* The expected score estimate.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_ROUND_MESH_EXPECTED_BOUND = prove
 (`!B N d (P:A->bool) x w W R delta M t.
        rh_primes_round_mesh B N d /\ &4 * B <= R /\ (!z. &0 <= W z) /\
        (!z. W z <= &1) /\ (!a b. W a <= W b + abs(a - b)) /\
        FINITE P /\ &0 <= M /\ (!p. p IN P ==> &0 <= w p /\ w p <= M) /\
        rh_primes_round_disperses B N d P x delta
        ==> sum P (\p. w p * (if abs(x p + t) <= R / &2 then W(x p + t) else &0))
            <= sum {i | i < N}
                 (\i. sum (rh_primes_round_periods B R)
                        (\k. W(rh_primes_round_left B N d i k) *
                             rh_primes_round_mesh_score B N d P x w (&3 * delta) i k t)) +
               (&2 * R / B * M + &(CARD P) * (M * (&2 * (B / &N))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_primes_round_mesh]) THEN
  SUBGOAL_THEN
   `sum P (\p. (w:A->real) p *
               rh_primes_round_mesh_inclusion B N d W R (&3 * delta) (x p + t)) =
    sum {i | i < N}
      (\i. sum (rh_primes_round_periods B R)
             (\k. W(rh_primes_round_left B N d i k) *
                  rh_primes_round_mesh_score B N d P x w (&3 * delta) i k t))`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_primes_round_mesh_inclusion; rh_primes_round_mesh_score; GSYM SUM_LMUL] THEN
    W(MP_TAC o PART_MATCH (lhs o rand) SUM_SWAP o lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhs o rand) SUM_SWAP o lhand o snd) THEN
    ASM_SMT_TAC[RH_PRIMES_ROUND_PERIODS_FINITE; SUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum P (\p. (w:A->real) p *
               rh_primes_round_mesh_boundary_charge B N d R (&3 * delta) (x p + t))
    <= &2 * R / B * M`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_primes_round_mesh_boundary_charge; GSYM SUM_LMUL] THEN
    W(MP_TAC o PART_MATCH (lhs o rand) SUM_SWAP o lhand o snd) THEN
    ASM_SIMP_TAC[RH_PRIMES_ROUND_PERIODS_FINITE] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC REAL_LE_TRANS `sum (rh_primes_round_periods B R) (\k. M)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[RH_PRIMES_ROUND_PERIODS_FINITE] THEN
      X_GEN_TAC `k:real` THEN DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRIMES_ROUND_PERIODS_INTEGER) THEN
      REWRITE_TAC[COND_RAND; REAL_MUL_RID; REAL_MUL_RZERO] THEN
      MATCH_MP_TAC RH_PRIMES_ROUND_SUM_ITE_LE_UNIQUE THEN ASM_SIMP_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`p:A`; `q:A`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [rh_primes_round_disperses]) THEN
      MAP_EVERY EXISTS_TAC [`t:real`; `k:real`; `i:num`; `i':num`] THEN
      ASM_REWRITE_TAC[REAL_ARITH `a + b - c = (a + b) - c`];
      ASM_SIMP_TAC[SUM_CONST; RH_PRIMES_ROUND_PERIODS_FINITE] THEN
      ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL; RH_PRIMES_ROUND_CARD_PERIODS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum P (\p. (w:A->real) p * (&2 * (B / &N))) <=
    &(CARD P) * (M * (&2 * (B / &N)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_BOUND; REAL_LE_RMUL]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum P (\p. (w:A->real) p * (rh_primes_round_mesh_inclusion B N d W R
    (&3 * delta) (x p + t) + (rh_primes_round_mesh_boundary_charge B N d R (&3 * delta) (x p +
    t) + &2 * (B / &N))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_LE; REAL_LE_LMUL; RH_PRIMES_ROUND_MESH_INCLUSION_BOUND]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ADD_LDISTRIB; SUM_ADD] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Rounding and transfer from a net.                                         *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_ROUND_MESH_LENGTH_LE = prove
 (`!B N d i k.
        rh_primes_round_mesh B N d
        ==> rh_primes_round_right B N d i k - rh_primes_round_left B N d i k
            <= &2 * (B / &N)`,
  ASM_SMT_TAC[RH_PRIMES_ROUND_MESH_LENGTH; rh_primes_round_mesh;
    rh_primes_round_left; rh_primes_round_right; rh_primes_round_cut]);;

let RH_PRIMES_ROUND_MESH_BOUNDED_SCORE = prove
 (`!B N d (P:A->bool) x w M r i k t.
        rh_primes_round_mesh B N d /\ FINITE P /\
        (!p q. p IN P /\ q IN P /\ ~(p = q) ==> &2 * (B / &N) < abs(x p - x q)) /\
        &0 <= M /\ (!p. p IN P ==> &0 <= w p /\ w p <= M) /\ &0 <= r
        ==> &0 <= rh_primes_round_mesh_score B N d P x w r i k t /\
            rh_primes_round_mesh_score B N d P x w r i k t <= M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_primes_round_mesh_score] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE];
    MATCH_MP_TAC RH_PRIMES_ROUND_SUM_ITE_LE_UNIQUE THEN
    ASM_SMT_TAC[RH_PRIMES_ROUND_MESH_LENGTH_LE]]);;

let RH_PRIMES_ROUND_MESH_SCORE_MONO = prove
 (`!B N d (P:A->bool) x w r r' i k t t'.
        FINITE P /\ (!p. p IN P ==> &0 <= w p) /\ abs(t - t') <= r - r'
        ==> rh_primes_round_mesh_score B N d P x w r i k t <=
            rh_primes_round_mesh_score B N d P x w r' i k t'`,
  ASM_SMT_TAC[rh_primes_round_mesh_score; SUM_LE]);;

let RH_PRIMES_ROUND_MESH_EXISTS_NET = prove
 (`!R delta.
        &0 <= R /\ &0 < delta
        ==> ?Ts. FINITE Ts /\ &(CARD Ts) <= &2 * R / delta + &1 /\
                 !t. abs t <= R ==> ?y. y IN Ts /\ abs(t - y) <= delta`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (\i. i * delta - R)
                {i | integer i /\ &0 <= i /\ i <= floor(&2 * R / delta)}` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_INTSEG] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&(CARD {i | integer i /\ &0 <= i /\ i <= floor(&2 * R / delta)})` THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LE; CARD_IMAGE_LE; FINITE_INTSEG] THEN
    MP_TAC(SPECL [`&0`; `floor(&2 * R / delta)`] REAL_CARD_INTSEG_INT) THEN
    ASM_SMT_TAC[INTEGER_CLOSED; FLOOR; REAL_LE_DIV];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  EXISTS_TAC `floor((t + R) / delta) * delta - R` THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC `floor((t + R) / delta)` THEN ASM_SIMP_TAC[FLOOR; REAL_LE_FLOOR;
      INTEGER_CLOSED] THEN ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_TRANS; FLOOR;
        real_div;
      REAL_MUL_ASSOC; REAL_LE_RMUL];
    ASM_SMT_TAC[FLOOR; REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The main finite sampling assertion.                                       *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_ROUND_MESH_SAMPLE = prove
 (`!B N d (P:A->bool) x w W R delta M theta eps.
        rh_primes_round_mesh B N d /\ rh_primes_round_disperses B N d P x delta /\
        (!z. &0 <= W z) /\ (!a b. W a <= W b + abs(a - b)) /\
        (!z n. sum(0..n) (\j. W(z + &j * B)) <= &1) /\
        &4 * B <= R /\ &0 < delta /\ FINITE P /\
        (!p q. p IN P /\ q IN P /\ ~(p = q) ==> &2 * (B / &N) < abs(x p - x q)) /\
        &0 <= M /\ (!p. p IN P ==> &0 <= w p /\ w p <= M) /\
        &0 < theta /\ theta * M <= &1 /\
        &2 * R / delta + &1 <= exp(theta * eps - &N * (theta * M) pow 2)
        ==> ?a. (!i. i < N
                     ==> integer(a i) /\
                         --R <= rh_primes_round_left B N d i (a i) /\
                         rh_primes_round_right B N d i (a i) <= R) /\
                !t. abs t <= R
                    ==> sum P (\p. w p * (if abs(x p + t) <= R / &2
                                          then W(x p + t) else &0))
                        <= (sum {i | i < N}
                              (\i. rh_primes_round_mesh_score B N d P x w delta
                                     i (a i) t) + eps) +
                           (&2 * R / B * M + &(CARD P) * (M * (&2 * (B / &N))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_primes_round_mesh]) THEN
  SUBGOAL_THEN `!z. (W:real->real) z <= &1` ASSUME_TAC THENL
   [X_GEN_TAC `z:real` THEN FIRST_ASSUM(MP_TAC o SPECL [`z:real`; `0`]) THEN
    REWRITE_TAC[SUM_SING_NUMSEG; REAL_MUL_LZERO; REAL_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_PRIMES_ROUND_MESH_EXISTS_NET) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ts:real->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(rh_primes_round_periods B R = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_ROUND_ZERO_MEM_PERIODS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. sum (rh_primes_round_periods B R)
            (\k. (W:real->real)(rh_primes_round_left B N d i k)) <= &1`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_primes_round_left; RH_PRIMES_ROUND_PERIODS_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i k t. &0 <= rh_primes_round_mesh_score B N d (P:A->bool) x w (&2 * delta) i k t /\
            rh_primes_round_mesh_score B N d P x w (&2 * delta) i k t <= M`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_ROUND_MESH_BOUNDED_SCORE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&(CARD(Ts:real->bool)) <= exp(theta * eps - &N * (theta * M) pow 2)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`Ts:real->bool`; `rh_primes_round_periods B R`;
    `\i k t. rh_primes_round_mesh_score B N d (P:A->bool) x w (&2 * delta) i k t`;
    `\i k. (W:real->real)(rh_primes_round_left B N d i k)`;
    `M:real`; `theta:real`; `eps:real`; `N:num`] RH_PRIMES_ROUND_CHOOSE_OPTIONS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_PRIMES_ROUND_PERIODS_FINITE]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:num->real` THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    UNDISCH_TAC `!i. (a:num->real) i IN rh_primes_round_periods B R` THEN
    REWRITE_TAC[rh_primes_round_periods; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RH_PRIMES_ROUND_MESH_BOUNDS];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  UNDISCH_TAC `!t. abs t <= R ==> ?y. y IN Ts /\ abs(t - y) <= delta` THEN
  DISCH_THEN(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL RH_PRIMES_ROUND_MESH_EXPECTED_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> l <= a + e ==> l <= b + e`) THEN
  TRANS_TAC REAL_LE_TRANS `sum {i | i < N} (\i. sum (rh_primes_round_periods B R) (\k.
    (W:real->real)(rh_primes_round_left B N d i k) * rh_primes_round_mesh_score B N d
    (P:A->bool) x w (&2 * delta) i k y))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    ASM_SMT_TAC[SUM_LE; RH_PRIMES_ROUND_PERIODS_FINITE; REAL_LE_LMUL;
                RH_PRIMES_ROUND_MESH_SCORE_MONO];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum {i | i < N} (\i. rh_primes_round_mesh_score B N d (P:A->bool) x
    w (&2 * delta) i (a i) y) + eps` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> a + e <= b + e`) THEN
    MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    ASM_SMT_TAC[RH_PRIMES_ROUND_MESH_SCORE_MONO]]);;
