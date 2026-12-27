(* ========================================================================= *)
(* Generator and representative estimates for a digit prime of a general     *)
(* number field K, exact division by generator powers, and the integral      *)
(* quotients beta_j / beta_i^t (for i t <= j) with their log-width bounds    *)
(* (error term (t + 1) C). General version of RH/rh_primes_digit_basic.ml    *)
(* (K = Q).                                                                  *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - A digit prime is Q with erh_digit_prime k Q                            *)
(*    (RH/erh_primes_digit_defs.ml); its q, beta, rep, the width constant    *)
(*    C, the digit cost c, alpha and the representatives modulo q are        *)
(*    erh_digit_prime_q Q, _beta Q, _rep Q, _cc Q, _c k Q, _alpha Q,         *)
(*    _rep_one Q. Elements of O_K are elements of the carrier of             *)
(*    ring_of_integers k, with the operations of k; divisibility in O_K is   *)
(*    ring_divides (ring_of_integers k) (which includes the carrier          *)
(*    membership of both sides); the zero is ring_0 k.                       *)
(*  - A residue x modulo q^j is                                              *)
(*    x IN ring_carrier(integer_mod_ring(q EXP j)); a complex embedding is   *)
(*    a ring homomorphism emb from ring_of_integers k to complex_ring.       *)
(*  - The exact quotient of x by beta_i^t is                                 *)
(*    erh_digit_prime_div_pow k Q i t x, a Hilbert choice of the quotient    *)
(*    in ring_of_integers k (unique, beta i being nonzero in a domain) and   *)
(*    ring_0 k when not divisible; erh_digit_prime_div and                   *)
(*    erh_digit_prime_quot_pow are defined from it. They take k first (they  *)
(*    use the ring operations), then Q.                                      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 35 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/erh_primes_digit_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The prime q and the main-term width c.                                    *)
(* ------------------------------------------------------------------------- *)

let ERH_DIGIT_PRIME_SPAN_BETA = prove
 (`!(k:A ring) Q j.
        erh_digit_prime k Q
        ==> ideal_generated (ring_of_integers k) {erh_digit_prime_beta Q j} =
            ideal_pow (ring_of_integers k) (erh_digit_prime_p Q) j`,
  SIMP_TAC[erh_digit_prime]);;

let ERH_DIGIT_PRIME_P_IDEAL = prove
 (`!(k:A ring) Q.
        erh_digit_prime k Q
        ==> prime_ideal (ring_of_integers k) (erh_digit_prime_p Q) /\
            ring_ideal (ring_of_integers k) (erh_digit_prime_p Q) /\
            ~(erh_digit_prime_p Q = {ring_0 k}) /\
            erh_digit_prime_p Q SUBSET ring_carrier(ring_of_integers k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ERH_DIGIT_PRIME_P_IN) THEN
  REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN
  MESON_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET]);;

let ERH_DIGIT_PRIME_INTEGRAL_DOMAIN = prove
 (`!(k:A ring) Q. erh_digit_prime k Q ==> integral_domain(ring_of_integers k)`,
  MESON_TAC[ERH_DIGIT_PRIME_NUMBER_FIELD; NUMBER_FIELD_IMP_FIELD;
            INTEGRAL_DOMAIN_RING_OF_INTEGERS]);;

let ERH_DIGIT_PRIME_BETA_IN_K = prove
 (`!(k:A ring) Q j.
        erh_digit_prime k Q ==> erh_digit_prime_beta Q j IN ring_carrier k`,
  MESON_TAC[ERH_DIGIT_PRIME_BETA_IN; RING_OF_INTEGERS_SUBSET; SUBSET]);;

let ERH_DIGIT_PRIME_Q_POS = prove
 (`!(k:A ring) Q. erh_digit_prime k Q ==> 0 < erh_digit_prime_q Q`,
  MESON_TAC[ERH_DIGIT_PRIME_PRIME_Q; PRIME_IMP_NZ;
            ARITH_RULE `0 < q <=> ~(q = 0)`]);;

let ERH_DIGIT_PRIME_Q_ONE_LT = prove
 (`!(k:A ring) Q. erh_digit_prime k Q ==> 1 < erh_digit_prime_q Q`,
  MESON_TAC[ERH_DIGIT_PRIME_PRIME_Q; PRIME_GE_2;
            ARITH_RULE `2 <= q ==> 1 < q`]);;

let ERH_DIGIT_PRIME_C_POS = prove
 (`!(k:A ring) Q. erh_digit_prime k Q ==> &0 < erh_digit_prime_c k Q`,
  ASM_SMT_TAC[erh_digit_prime_c; erh_digit_cost; REAL_LT_DIV; LOG_POS_LT;
    ERH_DIGIT_PRIME_Q_ONE_LT; ERH_DIGIT_PRIME_NUMBER_FIELD;
    NUMBER_FIELD_DEGREE_POS]);;

(* ------------------------------------------------------------------------- *)
(* Widths of the representatives and generators.                             *)
(* ------------------------------------------------------------------------- *)

let ERH_DIGIT_PRIME_WIDTH_REP = prove
 (`!(k:A ring) Q j x.
        erh_digit_prime k Q /\
        x IN ring_carrier(integer_mod_ring(erh_digit_prime_q Q EXP j))
        ==> erh_width_le (ring_of_integers k) (erh_digit_prime_rep Q j x)
              (&j * erh_digit_prime_c k Q + erh_digit_prime_cc Q)`,
  SIMP_TAC[erh_digit_prime; erh_digit_prime_c]);;

let ERH_DIGIT_PRIME_WIDTH_REP_ONE = prove
 (`!(k:A ring) Q x.
        erh_digit_prime k Q /\
        x IN ring_carrier(integer_mod_ring(erh_digit_prime_q Q))
        ==> erh_width_le (ring_of_integers k) (erh_digit_prime_rep_one Q x)
              (erh_digit_prime_c k Q + erh_digit_prime_cc Q)`,
  ASM_SMT_TAC[erh_digit_prime_rep_one; ERH_DIGIT_PRIME_WIDTH_REP; REAL_MUL_LID]);;

let ERH_DIGIT_PRIME_WIDTH_BETA = prove
 (`!(k:A ring) Q j.
        erh_digit_prime k Q
        ==> erh_width_le (ring_of_integers k) (erh_digit_prime_beta Q j)
              (&j * erh_digit_prime_c k Q + erh_digit_prime_cc Q)`,
  SIMP_TAC[erh_digit_prime; erh_digit_prime_c]);;

let ERH_DIGIT_PRIME_WIDTH_ALPHA = prove
 (`!(k:A ring) Q.
        erh_digit_prime k Q
        ==> erh_width_le (ring_of_integers k) (erh_digit_prime_alpha Q)
              (erh_digit_prime_c k Q + erh_digit_prime_cc Q)`,
  ASM_SMT_TAC[erh_digit_prime_alpha; ERH_DIGIT_PRIME_WIDTH_BETA; REAL_MUL_LID]);;

let ERH_DIGIT_PRIME_BETA_LOWER = prove
 (`!(k:A ring) Q j emb.
        erh_digit_prime k Q /\
        ring_homomorphism(ring_of_integers k,complex_ring) emb
        ==> exp(&j * erh_digit_prime_c k Q - erh_digit_prime_cc Q) <=
            norm(emb(erh_digit_prime_beta Q j))`,
  SIMP_TAC[erh_digit_prime; erh_digit_prime_c]);;

(* ------------------------------------------------------------------------- *)
(* The generators: nonvanishing and divisibility.                            *)
(* ------------------------------------------------------------------------- *)

let ERH_DIGIT_PRIME_BETA_NE_ZERO = prove
 (`!(k:A ring) Q j.
        erh_digit_prime k Q ==> ~(erh_digit_prime_beta Q j = ring_0 k)`,
  ASM_SMT_TAC[ERH_DIGIT_PRIME_SPAN_BETA; IDEAL_GENERATED_EQ_0; RING_OF_INTEGERS;
    IDEAL_POW_EQ_ZERO; ERH_DIGIT_PRIME_INTEGRAL_DOMAIN; ERH_DIGIT_PRIME_P_IDEAL]);;

let ERH_DIGIT_PRIME_BETA_DVD_BETA = prove
 (`!(k:A ring) Q i j.
        erh_digit_prime k Q /\ i <= j
        ==> ring_divides (ring_of_integers k)
              (erh_digit_prime_beta Q i) (erh_digit_prime_beta Q j)`,
  ASM_SMT_TAC[SUBSET_IDEALS_GENERATED_SING; ERH_DIGIT_PRIME_BETA_IN;
    ERH_DIGIT_PRIME_SPAN_BETA; IDEAL_POW_ANTIMONO; ERH_DIGIT_PRIME_P_IDEAL]);;

let ERH_DIGIT_PRIME_ALPHA_DVD_BETA = prove
 (`!(k:A ring) Q j.
        erh_digit_prime k Q /\ 0 < j
        ==> ring_divides (ring_of_integers k)
              (erh_digit_prime_alpha Q) (erh_digit_prime_beta Q j)`,
  REWRITE_TAC[erh_digit_prime_alpha] THEN
  MESON_TAC[ERH_DIGIT_PRIME_BETA_DVD_BETA; ARITH_RULE `0 < j <=> 1 <= j`]);;

let ERH_DIGIT_PRIME_BETA_POW_DVD_BETA = prove
 (`!(k:A ring) Q i j t.
        erh_digit_prime k Q /\ i * t <= j
        ==> ring_divides (ring_of_integers k)
              (ring_pow k (erh_digit_prime_beta Q i) t)
              (erh_digit_prime_beta Q j)`,
  ASM_SMT_TAC[RING_OF_INTEGERS; SUBSET_IDEALS_GENERATED_SING; ERH_DIGIT_PRIME_BETA_IN;
    RING_POW; IDEAL_POW_PRINCIPAL; ERH_DIGIT_PRIME_SPAN_BETA; ERH_DIGIT_PRIME_P_IDEAL;
    IDEAL_POW_MUL; IDEAL_POW_ANTIMONO]);;

(* ------------------------------------------------------------------------- *)
(* Exact division by generator powers (0 when not divisible).                *)
(* ------------------------------------------------------------------------- *)

let erh_digit_prime_div_pow = new_definition
 `erh_digit_prime_div_pow (k:A ring) (Q:(A)erh_digit_prime_data) i t x =
        if ring_divides (ring_of_integers k)
             (ring_pow k (erh_digit_prime_beta Q i) t) x
        then @y. y IN ring_carrier(ring_of_integers k) /\
                 x = ring_mul k (ring_pow k (erh_digit_prime_beta Q i) t) y
        else ring_0 k`;;

let ERH_DIGIT_PRIME_DIV_POW_IN = prove
 (`!(k:A ring) Q i t x.
        erh_digit_prime_div_pow k Q i t x IN ring_carrier(ring_of_integers k)`,
  ASM_SMT_TAC[erh_digit_prime_div_pow; ring_divides; RING_OF_INTEGERS; RING_0]);;

let ERH_DIGIT_PRIME_MUL_DIV_POW = prove
 (`!(k:A ring) Q i t x.
        ring_divides (ring_of_integers k)
          (ring_pow k (erh_digit_prime_beta Q i) t) x
        ==> ring_mul k (ring_pow k (erh_digit_prime_beta Q i) t)
                       (erh_digit_prime_div_pow k Q i t x) = x`,
  ASM_SMT_TAC[erh_digit_prime_div_pow; ring_divides; RING_OF_INTEGERS]);;

let ERH_DIGIT_PRIME_WIDTH_DIV_POW = prove
 (`!(k:A ring) Q i t x h.
        erh_digit_prime k Q /\ erh_width_le (ring_of_integers k) x h
        ==> erh_width_le (ring_of_integers k)
              (erh_digit_prime_div_pow k Q i t x)
              (h - &t * (&i * erh_digit_prime_c k Q - erh_digit_prime_cc Q))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `ring_divides (ring_of_integers k)
      (ring_pow k (erh_digit_prime_beta (Q:(A)erh_digit_prime_data) i) t) x`
  THENL
   [ALL_TAC;
    ASM_SMT_TAC[erh_digit_prime_div_pow; ERH_WIDTH_LE_ZERO; RING_OF_INTEGERS]] THEN
  MP_TAC(SPEC_ALL ERH_DIGIT_PRIME_DIV_POW_IN) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ERH_DIGIT_PRIME_MUL_DIV_POW) THEN
  SPEC_TAC(`erh_digit_prime_div_pow k (Q:(A)erh_digit_prime_data) i t x`,
           `y:A`) THEN
  GEN_TAC THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[erh_width_le] THEN X_GEN_TAC `emb:A->complex` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `emb:A->complex` o CONJUNCT2 o
    GEN_REWRITE_RULE I [erh_width_le]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k (erh_digit_prime_beta (Q:(A)erh_digit_prime_data) i) t) y =
    ring_mul (ring_of_integers k)
      (ring_pow (ring_of_integers k) (erh_digit_prime_beta Q i) t) y`
  SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                     MATCH_MP RING_HOMOMORPHISM_POW th;
                                     RING_POW; ERH_DIGIT_PRIME_BETA_IN]) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_POW; COMPLEX_NORM_MUL;
              COMPLEX_NORM_POW] THEN
  MP_TAC(ISPECL [`k:A ring`; `Q:(A)erh_digit_prime_data`; `i:num`;
                 `emb:A->complex`] ERH_DIGIT_PRIME_BETA_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `(emb:A->complex) y` NORM_POS_LE) THEN
  SPEC_TAC(`&i * erh_digit_prime_c k (Q:(A)erh_digit_prime_data) -
            erh_digit_prime_cc Q`, `a:real`) THEN
  SPEC_TAC(`norm((emb:A->complex)
                   (erh_digit_prime_beta (Q:(A)erh_digit_prime_data) i))`,
           `nb:real`) THEN
  SPEC_TAC(`norm((emb:A->complex) y)`, `ny:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SIMP_TAC[REAL_EXP_SUB; REAL_EXP_N; REAL_LE_RDIV_EQ; REAL_POW_LT;
    REAL_EXP_POS_LT] THEN
  SUBGOAL_THEN `exp a pow t * ny <= nb pow t * ny` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE2; REAL_EXP_POS_LE];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Division by beta_j.                                                       *)
(* ------------------------------------------------------------------------- *)

let erh_digit_prime_div = new_definition
 `erh_digit_prime_div (k:A ring) (Q:(A)erh_digit_prime_data) j x =
        erh_digit_prime_div_pow k Q j 1 x`;;

let ERH_DIGIT_PRIME_MUL_DIV = prove
 (`!(k:A ring) Q j x.
        erh_digit_prime k Q /\
        ring_divides (ring_of_integers k) (erh_digit_prime_beta Q j) x
        ==> ring_mul k (erh_digit_prime_beta Q j)
                       (erh_digit_prime_div k Q j x) = x`,
  ASM_SMT_TAC[erh_digit_prime_div; RING_POW_1; ERH_DIGIT_PRIME_BETA_IN_K;
    ERH_DIGIT_PRIME_MUL_DIV_POW]);;

let ERH_DIGIT_PRIME_WIDTH_DIV = prove
 (`!(k:A ring) Q j x h.
        erh_digit_prime k Q /\ erh_width_le (ring_of_integers k) x h
        ==> erh_width_le (ring_of_integers k) (erh_digit_prime_div k Q j x)
              (h - &j * erh_digit_prime_c k Q + erh_digit_prime_cc Q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_digit_prime_div] THEN
  MATCH_MP_TAC ERH_WIDTH_LE_MONO THEN
  EXISTS_TAC `h - &1 * (&j * erh_digit_prime_c k Q -
                        erh_digit_prime_cc (Q:(A)erh_digit_prime_data))` THEN
  ASM_SIMP_TAC[ERH_DIGIT_PRIME_WIDTH_DIV_POW] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The integral quotient beta_j / beta_i^t for i t <= j.                     *)
(* ------------------------------------------------------------------------- *)

let erh_digit_prime_quot_pow = new_definition
 `erh_digit_prime_quot_pow (k:A ring) (Q:(A)erh_digit_prime_data) j i t =
        erh_digit_prime_div_pow k Q i t (erh_digit_prime_beta Q j)`;;

let ERH_DIGIT_PRIME_MUL_QUOT_POW = prove
 (`!(k:A ring) Q i j t.
        erh_digit_prime k Q /\ i * t <= j
        ==> ring_mul k (ring_pow k (erh_digit_prime_beta Q i) t)
                       (erh_digit_prime_quot_pow k Q j i t) =
            erh_digit_prime_beta Q j`,
  SIMP_TAC[erh_digit_prime_quot_pow; ERH_DIGIT_PRIME_MUL_DIV_POW;
           ERH_DIGIT_PRIME_BETA_POW_DVD_BETA]);;

let ERH_DIGIT_PRIME_QUOT_POW_MUL = prove
 (`!(k:A ring) Q i j t.
        erh_digit_prime k Q /\ i * t <= j
        ==> ring_mul k (erh_digit_prime_quot_pow k Q j i t)
                       (ring_pow k (erh_digit_prime_beta Q i) t) =
            erh_digit_prime_beta Q j`,
  ASM_SMT_TAC[ERH_DIGIT_PRIME_MUL_QUOT_POW; RING_MUL_SYM; erh_digit_prime_quot_pow;
    ERH_DIGIT_PRIME_BETA_IN_K; ERH_DIGIT_PRIME_DIV_POW_IN; RING_OF_INTEGERS_SUBSET;
    RING_POW]);;

let ERH_DIGIT_PRIME_WIDTH_QUOT_POW = prove
 (`!(k:A ring) Q j i t.
        erh_digit_prime k Q
        ==> erh_width_le (ring_of_integers k) (erh_digit_prime_quot_pow k Q j i t)
              (&j * erh_digit_prime_c k Q - &t * (&i * erh_digit_prime_c k Q) +
               (&t + &1) * erh_digit_prime_cc Q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_digit_prime_quot_pow] THEN
  MATCH_MP_TAC ERH_WIDTH_LE_MONO THEN
  EXISTS_TAC `(&j * erh_digit_prime_c k Q + erh_digit_prime_cc Q) -
              &t * (&i * erh_digit_prime_c k Q -
                    erh_digit_prime_cc (Q:(A)erh_digit_prime_data))` THEN
  ASM_SIMP_TAC[ERH_DIGIT_PRIME_WIDTH_DIV_POW; ERH_DIGIT_PRIME_WIDTH_BETA] THEN
  REAL_ARITH_TAC);;
