(* ========================================================================= *)
(* The sharp count of short vectors of algebraic integers: the constant      *)
(* beal_width_sphere_term, the mean square size beal_width_ms of a vector    *)
(* of O_K^n over coordinates and complex embeddings, and the theorem that    *)
(* for every slack e > 0 some even block length 2 b has, at all large        *)
(* scales t, more than L t^(2 [K:Q] b) vectors of mean square at most        *)
(* (t exp(beal_width_sphere_term k + e))^2.                                  *)
(*                                                                           *)
(*   beal_width_sphere_term k       the constant: beal_log_root_disc k / 2 - *)
(*                                  log(2 pi exp 1) / 2                      *)
(*   beal_width_ms k n x            the mean square size of x, over the      *)
(*                                  coordinates i < n and the complex        *)
(*                                  embeddings                               *)
(*   BEAL_WIDTH_MS_EQ_SUM           beal_width_ms k n x as the double sum    *)
(*                                  divided by n [K:Q]                       *)
(*   BEAL_WIDTH_EXISTS_SPHERE_BLOCK the count                                *)
(*                                                                           *)
(* THE PROOF OF THE COUNT. BEAL_WIDTH_EXISTS_SPHERE_BLOCK follows from the   *)
(* count PBEAL_X4_BALL of Beal/pbeal_x4b.ml (a Gaussian sum and theta        *)
(* inversion, no volume), with PBEAL_X4_BALL_FINITE, by elementary           *)
(* arithmetic:                                                               *)
(*   Let n = [K:Q], d the discriminant, st = beal_width_sphere_term k =      *)
(*   log|d| / (2 n) - log(2 pi exp 1) / 2 (BEAL_LOG_ROOT_DISC_MUL).          *)
(*   PBEAL_X4_BALL gives C, b0 with: for b0 <= b and b sqrt b <= R the set   *)
(*   U(b,R) of the x in O_K^b (x j = 0 for j >= b) with                      *)
(*   sum_(j<b) sum_sg |sg(x j)|^2 <= R^2 has at least                        *)
(*   exp(n b (log(R / sqrt(n b)) + log(2 pi exp 1) / 2) -                    *)
(*   (b / 2) log|d| - C sqrt b) elements. Put R = sqrt(n b) t exp(st + e),   *)
(*   t > 0. Then (i) the sum is <= R^2 iff                                   *)
(*   beal_width_ms k b x <= (t exp(st + e))^2, since beal_width_ms k b x =   *)
(*   sum / (b n) (BEAL_WIDTH_MS_EQ_SUM) and b n > 0; (ii) the exponent is    *)
(*   n b log t + n b e - C sqrt b, because                                   *)
(*   n b (st + log(2 pi exp 1) / 2) = (b / 2) log|d|; so                     *)
(*   CARD U >= t^(n b) exp(n b e - C sqrt b). Since n b e - C sqrt b tends   *)
(*   to infinity with b, choose b = 2 b' with b' > 0, b0 <= b and            *)
(*   L < exp(n b e - C sqrt b); then for all t with t > 0 and                *)
(*   b sqrt b <= sqrt(n b) t exp(st + e) the set S = U(b,R) is finite, its   *)
(*   elements are distinct on the coordinates j < b, and                     *)
(*   L (t^(2 n))^b' = L t^(n b) < CARD S.                                    *)
(* The normalizations agree: the discriminant is number_field_discriminant   *)
(* on both sides (PBEAL_X4B_GRAM_DET: the Gram determinant of an integral    *)
(* basis for sum_sg |sg(x)|^2 is |d|), the radius of PBEAL_X4_BALL is for    *)
(* the sum over ALL complex embeddings (beal_width_ms is the mean over all   *)
(* ring homomorphisms K -> C), and log(2 pi exp 1) / 2 is the same           *)
(* constant. So the proof needs no ball volume, no Stirling bound and no     *)
(* measure theory; the needs line for Beal/pbeal_x4b.ml is there for that    *)
(* proof.                                                                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The number field is k:K ring with number_field k (as                    *)
(*   Beal/beal_packet.ml); O_K is ring_of_integers k; the degree [K:Q] is    *)
(*   extension_degree (subfield_generated k {},k) I; the ring homomorphisms  *)
(*   K -> C are complex_embeddings k; the logarithmic root discriminant is   *)
(*   beal_log_root_disc k (Beal/beal_lib_log_root_disc.ml).                  *)
(* - A vector of n integers is x:num->K with x i in the integers for         *)
(*   i < n, NOT normalized outside (as the vectors of Beal/beal_packet.ml);  *)
(*   the length n is an explicit argument of beal_width_ms. The two          *)
(*   expectations are sum / CARD, in the shape of beal_packet_leaf_shaped    *)
(*   (0 / 0 = 0 for n = 0).                                                  *)
(* - A finite set of such vectors is a finite set S of such functions that   *)
(*   are pairwise different ON THE COORDINATES i < n (so that CARD S counts  *)
(*   the vectors): FINITE S, integrality, and                                *)
(*   !x y. x IN S /\ y IN S /\ (!i. i < n ==> x i = y i) ==> x = y.          *)
(* - At all large scales t is eventually (\t. ...) at_posinfinity            *)
(*   (EVENTUALLY_AT_POSINFINITY: ?b. !t. t >= b ==> ...).                    *)
(* - The half block length is b: k is the field.                             *)
(* Further statements: the two arithmetic lemmas of the proof,               *)
(* BEAL_WIDTH_SPHERE_CHOICE and BEAL_WIDTH_SPHERE_EXPONENT.                  *)
(* Inputs: Beal/beal_lib_log_root_disc.ml (beal_log_root_disc and its        *)
(* unfoldings); Beal/pbeal_x4b.ml (PBEAL_X4_BALL, PBEAL_X4_BALL_FINITE;      *)
(* with Beal/pbeal_x4b_a.ml, Library/ring_det.ml, ANT/linear_forms.ml,       *)
(* ANT/infinite_places.ml); from ANT: complex_embeddings,                    *)
(* COMPLEX_EMBEDDINGS_HAS_SIZE, number_field_discriminant.                   *)
(* Used in Beal/beal_width_shape.ml and Beal/beal_width_shape_b.ml           *)
(* (beal_width_sphere_term, beal_width_ms, BEAL_WIDTH_MS_EQ_SUM,             *)
(* BEAL_WIDTH_EXISTS_SPHERE_BLOCK; no other statement of this file is used   *)
(* elsewhere) and in Beal/beal_width_setup.ml (beal_width_sphere_term).      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 9 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_lib_log_root_disc.ml";;
needs "Beal/pbeal_x4b.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Sharp volume constant.                                                    *)
(* ------------------------------------------------------------------------- *)

let beal_width_sphere_term = new_definition
 `beal_width_sphere_term (k:K ring) =
    beal_log_root_disc k / &2 - log(&2 * pi * exp(&1)) / &2`;;

(* ------------------------------------------------------------------------- *)
(* Conclusion: the mean square size and the count.                           *)
(* ------------------------------------------------------------------------- *)

(* Mean square size, over coordinate and embedding *)
let beal_width_ms = new_definition
 `beal_width_ms (k:K ring) (n:num) (x:num->K) =
    sum {i | i < n}
        (\i. sum (complex_embeddings k) (\sg. norm(sg (x i)) pow 2) /
             &(CARD(complex_embeddings k))) / &n`;;

let BEAL_WIDTH_MS_EQ_SUM = prove
 (`!(k:K ring) (n:num) (x:num->K).
        number_field k
        ==> beal_width_ms k n x =
            sum {i | i < n}
                (\i. sum (complex_embeddings k) (\sg. norm(sg (x i)) pow 2)) /
            (&n * &(extension_degree (subfield_generated k {},k) I))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HAS_SIZE] o
    MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ASM_REWRITE_TAC[beal_width_ms; real_div; SUM_RMUL; REAL_INV_MUL] THEN
  REAL_ARITH_TAC);;

(* The choice of the block length: the exponent dg b e - C sqrt b of the     *)
(* count is eventually large (dg is the degree as a real number)             *)
let BEAL_WIDTH_SPHERE_CHOICE = prove
 (`!dg e C L (b0:num).
        &1 <= dg /\ &0 < e /\ &0 <= L
        ==> ?b:num. 0 < b /\ b0 <= 2 * b /\
                    L < exp(dg * &(2 * b) * e - C * sqrt(&(2 * b)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `M = max (&1) ((abs C + &1 + log(L + &1)) / (dg * e))` THEN
  MP_TAC(SPEC `M pow 2 + &b0 + &1` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  SUBGOAL_THEN `&0 <= M pow 2 /\ &1 <= M` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_POW_2] THEN EXPAND_TAC "M" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `q = sqrt(&(2 * N))` THEN
  SUBGOAL_THEN `M <= q /\ q * q = &(2 * N)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RSQRT; SQRT_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log(L + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs C + &1 + log(L + &1) <= (dg * e) * q` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_LT_MUL];
    ALL_TAC] THEN
  TRANS_TAC REAL_LTE_TRANS `exp(log(L + &1))` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `exp(log(L + &1)) = L + &1` SUBST1_TAC THENL
     [MATCH_MP_TAC EXP_LOG THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  UNDISCH_THEN `q * q = &(2 * N)` (SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `dg * (q * q) * e - C * q = q * ((dg * e) * q - C)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= (q - &1) * y /\ l <= y ==> l <= q * y`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

(* The exponent of PBEAL_X4_BALL at the radius s t W, with s = sqrt(dg bl),  *)
(* log W = lrd / 2 - c0 + e (all variables are real)                         *)
let BEAL_WIDTH_SPHERE_EXPONENT = prove
 (`!dg bl t W e c0 ld lrd C sq s.
        &0 < t /\ &0 < s /\ &0 < W /\ log W = lrd / &2 - c0 + e /\
        dg * lrd = ld
        ==> dg * bl * (log((s * t * W) / s) + c0) - bl / &2 * ld - C * sq =
            dg * bl * log t + (dg * bl * e - C * sq)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(s * t * W) / s = t * W` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[LOG_MUL]);;

(* With a fixed positive shaping slack, some fixed even block length gives   *)
(* an arbitrarily prescribed excess factor L in the sphere count at all      *)
(* large scales. From PBEAL_X4_BALL and PBEAL_X4_BALL_FINITE (head           *)
(* comment).                                                                 *)
let BEAL_WIDTH_EXISTS_SPHERE_BLOCK = prove
 (`!(k:K ring) e L.
        number_field k /\ &0 < e /\ &0 <= L
        ==> ?b:num.
              0 < b /\
              eventually
               (\t. ?S. FINITE S /\
                        (!x i. x IN S /\ i < 2 * b
                               ==> x i IN ring_carrier (ring_of_integers k)) /\
                        (!x y. x IN S /\ y IN S /\
                               (!i. i < 2 * b ==> x i = y i)
                               ==> x = y) /\
                        L * (t pow (2 * extension_degree
                                          (subfield_generated k {},k) I))
                            pow b < &(CARD S) /\
                        (!x. x IN S
                             ==> beal_width_ms k (2 * b) x <=
                                 (t * exp(beal_width_sphere_term k + e))
                                 pow 2))
               at_posinfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `b0:num`) o
    MATCH_MP PBEAL_X4_BALL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LOG_ROOT_DISC_MUL) THEN
  ABBREV_TAC `n = extension_degree (subfield_generated (k:K ring) {},k) I` THEN
  SUBGOAL_THEN `&1 <= &n` ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_DEGREE_POS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&n`; `e:real`; `C:real`; `L:real`; `b0:num`] BEAL_WIDTH_SPHERE_CHOICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  SUBGOAL_THEN `&0 < &n * &(2 * b)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  ABBREV_TAC `s = sqrt(&n * &(2 * b))` THEN
  ABBREV_TAC `W = exp(beal_width_sphere_term (k:K ring) + e)` THEN
  SUBGOAL_THEN `&0 < s /\ s pow 2 = &n * &(2 * b)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < W` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  EXISTS_TAC `max (&1) ((&(2 * b) * sqrt(&(2 * b))) / (s * W))` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= t /\ &(2 * b) * sqrt(&(2 * b)) <= s * t * W`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&(2 * b) * sqrt(&(2 * b))) / (s * W) <= t` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LT_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `{x | (!j. j < 2 * b ==> x j IN ring_carrier(ring_of_integers (k:K ring))) /\
         (!j. ~(j < 2 * b) ==> x j = ring_0 k) /\
         sum {j | j < 2 * b}
             (\j. sum (complex_embeddings k) (\g. norm(g(x j)) pow 2))
         <= (s * t * W) pow 2}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PBEAL_X4_BALL_FINITE THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[FUN_EQ_THM];
    FIRST_X_ASSUM(MP_TAC o SPECL [`2 * b`; `s * t * W`]) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a < x ==> x <= c ==> a < c`) THEN
  MP_TAC(SPECL
   [`&n`; `&(2 * b)`; `t:real`; `W:real`; `e:real`;
    `log(&2 * pi * exp(&1)) / &2`;
    `log(abs(real_of_int(number_field_discriminant (k:K ring))))`;
    `beal_log_root_disc (k:K ring)`; `C:real`; `sqrt(&(2 * b))`; `s:real`]
   BEAL_WIDTH_SPHERE_EXPONENT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[LOG_EXP; beal_width_sphere_term];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[REAL_EXP_ADD; REAL_EXP_N] THEN ASM_SMT_TAC[EXP_LOG; REAL_POW_POW;
    REAL_LT_RMUL; REAL_POW_LT];
    ASM_SMT_TAC[BEAL_WIDTH_MS_EQ_SUM; REAL_LE_LDIV_EQ; REAL_POW_MUL]]);;

type_invention_error := false;;
