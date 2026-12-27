(* ========================================================================= *)
(* Arithmetic data for the catalyst (extraction in characteristic zero):     *)
(* boxes of amplifier copies, output values, shared interpolation scalars    *)
(* and catalyst boxes, and their existence with small losses for all large   *)
(* m (RH_ACTIVATION_EXTRACTION_EXISTS_BOX, stated for K = Q).                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - A box over a commutative ring is a number B and four finite sets W,    *)
(*    C, Z, Z' of ring elements with six conditions: the polymorphic record  *)
(*    type (R)rh_activation_extraction_box with constructor                  *)
(*    rh_activation_extraction_box_mk and accessors _b, _w, _c, _z,          *)
(*    _z_prime (for B, W, C, Z, Z'), with the validity predicate             *)
(*    rh_activation_extraction_box k b for a ring k:R ring: the four sets    *)
(*    are finite subsets of the carrier, then the conditions: B is           *)
(*    positive, W and Z are not empty, 0 is not in C, B card W < card C,     *)
(*    and z + c w is in Z' for z in Z, c in C, w in W.                       *)
(*  - RH_ACTIVATION_EXTRACTION_EXISTS_BOX (K = Q): the ring of integers is   *)
(*    integer_ring, the width bound is rh_width_le, the integers modulo p    *)
(*    are integer_mod_ring p, and the injectivity of a map to them on Z is   *)
(*    injectivity on the set rh_activation_extraction_box_z b; for all       *)
(*    large m is explicit (all m at least some N).                           *)
(*                                                                           *)
(* Priority: prioritize_real; naturals, integers and ring elements typed.    *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 20 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_primes_digit_defs.ml";;
needs "RH/rh_primes_digit_box.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Boxes.                                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_activation_extraction_box_INDUCT,rh_activation_extraction_box_RECURSION =
  define_type
   "rh_activation_extraction_box =
      rh_activation_extraction_box_mk num (R->bool) (R->bool) (R->bool)
                                      (R->bool)";;

let rh_activation_extraction_box_b = define
 `rh_activation_extraction_box_b
    (rh_activation_extraction_box_mk n (w:R->bool) c z z') = n`;;

let rh_activation_extraction_box_w = define
 `rh_activation_extraction_box_w
    (rh_activation_extraction_box_mk n (w:R->bool) c z z') = w`;;

let rh_activation_extraction_box_c = define
 `rh_activation_extraction_box_c
    (rh_activation_extraction_box_mk n (w:R->bool) c z z') = c`;;

let rh_activation_extraction_box_z = define
 `rh_activation_extraction_box_z
    (rh_activation_extraction_box_mk n (w:R->bool) c z z') = z`;;

let rh_activation_extraction_box_z_prime = define
 `rh_activation_extraction_box_z_prime
    (rh_activation_extraction_box_mk n (w:R->bool) c z z') = z'`;;

let rh_activation_extraction_box = new_definition
 `rh_activation_extraction_box (k:R ring) (b:(R)rh_activation_extraction_box) <=>
        FINITE (rh_activation_extraction_box_w b) /\
        FINITE (rh_activation_extraction_box_c b) /\
        FINITE (rh_activation_extraction_box_z b) /\
        FINITE (rh_activation_extraction_box_z_prime b) /\
        rh_activation_extraction_box_w b SUBSET ring_carrier k /\
        rh_activation_extraction_box_c b SUBSET ring_carrier k /\
        rh_activation_extraction_box_z b SUBSET ring_carrier k /\
        rh_activation_extraction_box_z_prime b SUBSET ring_carrier k /\
        0 < rh_activation_extraction_box_b b /\
        ~(rh_activation_extraction_box_w b = {}) /\
        ~(rh_activation_extraction_box_z b = {}) /\
        ~(ring_0 k IN rh_activation_extraction_box_c b) /\
        rh_activation_extraction_box_b b * CARD (rh_activation_extraction_box_w b)
        < CARD (rh_activation_extraction_box_c b) /\
        (!z c w. z IN rh_activation_extraction_box_z b /\
                 c IN rh_activation_extraction_box_c b /\
                 w IN rh_activation_extraction_box_w b
                 ==> ring_add k z (ring_mul k c w) IN
                     rh_activation_extraction_box_z_prime b)`;;

(* ------------------------------------------------------------------------- *)
(* Existence of small-loss catalyst boxes (K = Q).                           *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_EXTRACTION_BOX_NAT_NEAR = prove
 (`!x. &0 <= x ==> ?n. x <= &n /\ &n <= x + &1`,
  ASM_SMT_TAC[FLOOR_POS; FLOOR]);;

let RH_ACTIVATION_EXTRACTION_BOX_INTERVAL = prove
 (`!tt z:int. z IN IMAGE (\n. &n - &tt) {n | n <= 2 * tt} <=> abs z <= &tt`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_TAC THEN EXISTS_TAC `num_of_int(z + &tt)` THEN
    ASM_SMT_TAC[]]);;

let RH_ACTIVATION_EXTRACTION_BOX_INTERVAL_CARD = prove
 (`!tt. FINITE (IMAGE (\n. (&n:int) - &tt) {n | n <= 2 * tt}) /\
       CARD (IMAGE (\n. (&n:int) - &tt) {n | n <= 2 * tt}) = 2 * tt + 1`,
  ASM_SMT_TAC[FINITE_IMAGE; FINITE_NUMSEG_LE; CARD_IMAGE_INJ; CARD_NUMSEG_LE]);;

let RH_ACTIVATION_EXTRACTION_BOX_LOG_C = prove
 (`!y eps. &0 < eps /\ &1 <= y /\ &54 <= y * eps pow 3
           ==> log(&2 * y pow 2) <= y * eps`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 * y pow 2 <= exp(y * eps)` ASSUME_TAC THENL
   [SUBGOAL_THEN `exp(y * eps) = exp(y * eps / &3) pow 3` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(y * eps / &3) pow 3` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `(y * eps / &3) pow 3 - &2 * y pow 2 =
                    y pow 2 * (y * eps pow 3 - &54) / &27`
      MP_TAC THENL [CONV_TAC REAL_FIELD; ALL_TAC] THEN
      ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2];
      ASM_SMT_TAC[REAL_POW_LE2; REAL_LE_MUL; REAL_EXP_LE_X]];
    ALL_TAC] THEN
  ASM_SMT_TAC[LOG_MONO_LE_IMP; REAL_POW_LT; LOG_EXP]);;

let RH_ACTIVATION_EXTRACTION_BOX_LOG_Z = prove
 (`!tt D n0 eps. &0 < eps /\ &1 <= &n0 * eps /\ tt = D * n0
                ==> log(&(2 * (tt + D) + 1)) <= log(&(2 * tt + 1)) + eps`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&(2 * (tt + D) + 1) <= &(2 * tt + 1) * exp eps` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&(2 * tt + 1) * (&1 + eps)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
      SUBGOAL_THEN `&D <= (&D * &n0) * eps` MP_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
        ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_LMUL];
        ASM_SMT_TAC[]];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS; REAL_EXP_LE_X]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `log(&(2 * tt + 1) * exp eps)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[LOG_MONO_LE_IMP];
    SIMP_TAC[LOG_MUL; REAL_EXP_POS_LT; REAL_OF_NUM_LT; LOG_EXP;
             ARITH_RULE `0 < 2 * tt + 1`; REAL_LE_REFL]]);;

let RH_ACTIVATION_EXTRACTION_BOX_ASYMP = prove
 (`!c1 H. &1 <= c1 /\ &0 <= H
          ==> ?N. 1 <= N /\
                  !m. N <= m ==> log c1 + &3 * H * &m < &m pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `log c1 + &3 * H + &1` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `MAX N 1` THEN
  REWRITE_TAC[ARITH_RULE `1 <= MAX N 1`] THEN X_GEN_TAC `m:num` THEN
  REWRITE_TAC[ARITH_RULE `MAX N 1 <= m <=> N <= m /\ 1 <= m`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= log c1` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `log c1 + &3 * H + &1 <= &m /\ &1 <= &m` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&m * (log c1 + &3 * H + &1) <= &m pow 2 /\
                log c1 <= &m * log c1`
  MP_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_POW_2; REAL_LE_LMUL];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

let RH_ACTIVATION_EXTRACTION_BOX_TWO_T = prove
 (`!N0 NB n0 H m.
        &0 <= H /\ exp(H * &m) <= &N0 /\ &N0 <= exp(H * &m) + &1
        ==> &(2 * ((MAX (2 * N0 + 1) NB + 1) * (2 * N0 + 1)) * N0 * n0) <=
            (&108 * (&2 + &NB) * &n0) * exp(&3 * H * &m)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `E = exp(H * &m)` THEN
  SUBGOAL_THEN `&1 <= E` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_LE_X; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(&3 * H * &m) = E pow 3` SUBST1_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[GSYM REAL_EXP_N]; ALL_TAC] THEN
  ABBREV_TAC `X = &N0 + &1` THEN
  SUBGOAL_THEN `&1 <= X /\ X <= &3 * E` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `&(MAX (2 * N0 + 1) NB + 1) <= (&2 + &NB) * X /\
                &(2 * N0 + 1) <= &2 * X /\ &N0 <= X`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&(2 * N0 + 1) + &NB + &1` THEN ASM_SMT_TAC[REAL_OF_NUM_MUL];
      ASM_SMT_TAC[];
      EXPAND_TAC "X" THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&2 * (((&2 + &NB) * X) * (&2 * X)) * X * &n0` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL2; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * (((&2 + &NB) * X) * (&2 * X)) * X * &n0 =
    (&4 * (&2 + &NB) * &n0) * X pow 3 /\
    (&108 * (&2 + &NB) * &n0) * E pow 3 =
    (&4 * (&2 + &NB) * &n0) * (&3 * E) pow 3`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL; REAL_POW_LE2]);;

let RH_ACTIVATION_EXTRACTION_EXISTS_BOX = prove
 (`!H eps.
        &0 <= H /\ &0 < eps
        ==> ?N. !m. N <= m
                ==> ?b. rh_activation_extraction_box integer_ring b /\
                        (!x. rh_width_le x (H * &m)
                             ==> x IN rh_activation_extraction_box_w b) /\
                        (!p. 0 < p /\ &m pow 2 <= log(&p)
                             ==> !fh. ring_homomorphism
                                        (integer_ring,integer_mod_ring p) fh
                                      ==> !x y. x IN rh_activation_extraction_box_z b /\
                                                y IN rh_activation_extraction_box_z b /\
                                                fh x = fh y
                                                ==> x = y) /\
                        log(&(CARD(rh_activation_extraction_box_c b))) <=
                        &(rh_activation_extraction_box_b b) * eps /\
                        log(&(CARD(rh_activation_extraction_box_z_prime b))) <=
                        log(&(CARD(rh_activation_extraction_box_z b))) + eps`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?n0. 1 <= n0 /\ &1 <= &n0 * eps` (X_CHOOSE_THEN `n0:num` STRIP_ASSUME_TAC) THENL
   [MP_TAC(SPEC `eps:real` REAL_ARCH) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?NB. 1 <= NB /\ &54 <= &NB * eps pow 3` (X_CHOOSE_THEN `NB:num` STRIP_ASSUME_TAC) THENL
   [MP_TAC(SPEC `eps pow 3` REAL_ARCH) THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    DISCH_THEN(X_CHOOSE_TAC `k:num` o SPEC `&54`) THEN
    EXISTS_TAC `k + 1` THEN ASM_SMT_TAC[REAL_POW_LE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&108 * (&2 + &NB) * &n0`; `H:real`] RH_ACTIVATION_EXTRACTION_BOX_ASYMP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&1 <= &n0` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= &NB * &n0` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `exp(H * &m)` RH_ACTIVATION_EXTRACTION_BOX_NAT_NEAR) THEN
  REWRITE_TAC[REAL_EXP_POS_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `(B:num) = MAX (2 * N0 + 1) NB` THEN
  ABBREV_TAC `(kk:num) = (B + 1) * (2 * N0 + 1)` THEN
  ABBREV_TAC `(D:num) = kk * N0` THEN
  ABBREV_TAC `(tt:num) = D * n0` THEN
  SUBGOAL_THEN `1 <= (B:num) /\ 2 * N0 + 1 <= B /\ (NB:num) <= B` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(B:num) * (2 * N0 + 1) < kk /\ 1 <= kk` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `rh_activation_extraction_box_mk B
                (IMAGE (\n. (&n:int) - &N0) {n | n <= 2 * N0})
                (IMAGE (\n. &n:int) (1..kk))
                (IMAGE (\n. (&n:int) - &tt) {n | n <= 2 * tt})
                (IMAGE (\n. (&n:int) - &(tt + D)) {n | n <= 2 * (tt + D)})` THEN
  REWRITE_TAC[rh_activation_extraction_box; rh_activation_extraction_box_b;
    rh_activation_extraction_box_w; rh_activation_extraction_box_c; rh_activation_extraction_box_z;
    rh_activation_extraction_box_z_prime; INTEGER_RING; SUBSET_UNIV;
    RH_ACTIVATION_EXTRACTION_BOX_INTERVAL_CARD] THEN
  SUBGOAL_THEN `CARD(IMAGE (\n. &n:int) (1..kk)) = kk` SUBST1_TAC THENL
   [ASM_SIMP_TAC[CARD_IMAGE_INJ; FINITE_NUMSEG; CARD_NUMSEG_1; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[RH_ACTIVATION_EXTRACTION_BOX_INTERVAL; IMAGE_EQ_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG];
    ASM_ARITH_TAC;
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN EXISTS_TAC `0` THEN ARITH_TAC;
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN EXISTS_TAC `0` THEN ARITH_TAC;
    REWRITE_TAC[IN_IMAGE; IN_NUMSEG; INT_OF_NUM_EQ] THEN ARITH_TAC;
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_IMAGE; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs(&x * w:int) <= &kk * &N0` MP_TAC THENL
   [ASM_SIMP_TAC[INT_ABS_MUL; INT_ABS_NUM; INT_LE_MUL2; INT_OF_NUM_LE; INT_POS; INT_ABS_POS];
    ALL_TAC] THEN
  ASM_SMT_TAC[INT_OF_NUM_MUL];
    ASM_SMT_TAC[rh_width_le];
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN X_GEN_TAC `fh:int->int` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!z:int. fh z = z rem &p` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT; INTEGER_RING_OF_INT; I_THM; INTEGER_MOD_RING_OF_INT];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[INT_REM_EQ] THEN
  STRIP_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p:int` THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC INT_LET_TRANS `&(2 * tt):int` THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_LT; GSYM REAL_OF_NUM_LT] THEN
  SUBGOAL_THEN `2 * (tt:num) =
                2 * ((MAX (2 * N0 + 1) NB + 1) * (2 * N0 + 1)) * N0 * n0`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["tt"; "D"; "kk"; "B"] THEN REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LET_TRANS `(&108 * (&2 + &NB) * &n0) * exp(&3 * H * &m)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_ACTIVATION_EXTRACTION_BOX_TWO_T THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &108 * (&2 + &NB) * &n0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LTE_TRANS `exp(&m pow 2)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_ADD; EXP_LOG; REAL_EXP_MONO_LT];
    TRANS_TAC REAL_LE_TRANS `exp(log(&p))` THEN
    ASM_SIMP_TAC[REAL_EXP_MONO_LE; EXP_LOG; REAL_OF_NUM_LT; REAL_LE_REFL]];
    TRANS_TAC REAL_LE_TRANS `log(&2 * &B pow 2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
      EXPAND_TAC "kk" THEN MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `((B:num) + 1) * B` THEN ASM_SMT_TAC[EXP_2; MULT_ASSOC;
        LE_MULT_RCANCEL]];
    MATCH_MP_TAC RH_ACTIVATION_EXTRACTION_BOX_LOG_C THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    TRANS_TAC REAL_LE_TRANS `&NB * eps pow 3` THEN
    ASM_SIMP_TAC[REAL_LE_RMUL; REAL_OF_NUM_LE; REAL_POW_LE; REAL_LT_IMP_LE]];
    ASM_SMT_TAC[RH_ACTIVATION_EXTRACTION_BOX_LOG_Z]]);;
