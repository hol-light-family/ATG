(* ========================================================================= *)
(* Digit reductions, for a general number field K: the residue field is      *)
(* Z/q; reduction at one precision truncates to any earlier precision; each  *)
(* new layer is an additive copy of the residue field, by multiplication     *)
(* with the corresponding beta. General version of                           *)
(* RH/rh_primes_digit_residue.ml (K = Q).                                    *)
(*                                                                           *)
(* Encodings:                                                                *)
(*  - A digit prime is Q with erh_digit_prime k Q; an integer of K is        *)
(*    x IN ring_carrier(ring_of_integers k); Z/n is integer_mod_ring n       *)
(*    (carrier the integers 0 .. n - 1), its 0 is &0; Z/q^1 is Z/q.          *)
(*    Surjectivity of a map is an IMAGE equation on carriers.                *)
(*  - The truncation from Z/q^n to Z/q^j is erh_digit_prime_trunc Q j        *)
(*    (reduction mod q^j, independent of n, as for K = Q); its ring-map      *)
(*    property from Z/q^n needs j <= n (ERH_DIGIT_PRIME_TRUNC_HOM).          *)
(*  - The layer j (an additive map from Z/q to Z/q^(j+1)) is the function    *)
(*    erh_digit_prime_layer k Q j with its additivity on the carrier         *)
(*    (ERH_DIGIT_PRIME_LAYER_ADD, ERH_DIGIT_PRIME_LAYER_CARRIER).            *)
(*  - Exactness of the layer and the truncation                              *)
(*    (ERH_DIGIT_PRIME_LAYER_EXACT) is: for y in Z/q^(j+1), the truncation   *)
(*    of y to precision j is 0 iff y is the layer j of some x in Z/q.        *)
(*                                                                           *)
(* Overload priority: prioritize_int (stated in the preamble).               *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 28 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/erh_primes_digit_basic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
prioritize_int();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Reductions: surjectivity and kernels.                                     *)
(* ------------------------------------------------------------------------- *)

let ERH_DIGIT_PRIME_SURJECTIVE_RED = prove
 (`!(k:A ring) Q j.
        erh_digit_prime k Q
        ==> IMAGE (erh_digit_prime_red Q j) (ring_carrier(ring_of_integers k)) =
            ring_carrier(integer_mod_ring(erh_digit_prime_q Q EXP j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; SUBSET; FORALL_IN_IMAGE;
    IN_IMAGE] THEN ASM_SMT_TAC[ERH_DIGIT_PRIME_RED_HOM;
    RING_HOMOMORPHISM_IN_CARRIER; ERH_DIGIT_PRIME_RED_REP; ERH_DIGIT_PRIME_REP_IN]);;

let ERH_DIGIT_PRIME_KER_RED = prove
 (`!(k:A ring) Q j.
        erh_digit_prime k Q
        ==> ring_kernel
              (ring_of_integers k,integer_mod_ring(erh_digit_prime_q Q EXP j))
              (erh_digit_prime_red Q j) =
            ideal_pow (ring_of_integers k) (erh_digit_prime_p Q) j`,
  SIMP_TAC[erh_digit_prime]);;

let ERH_DIGIT_PRIME_RED_EQ_ZERO = prove
 (`!(k:A ring) Q j x.
        erh_digit_prime k Q /\ x IN ring_carrier(ring_of_integers k)
        ==> (erh_digit_prime_red Q j x = &0 <=>
             ring_divides (ring_of_integers k) (erh_digit_prime_beta Q j) x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `erh_digit_prime_red Q j x = &0 <=>
    (x:A) IN ring_kernel
            (ring_of_integers k,integer_mod_ring(erh_digit_prime_q Q EXP j))
            (erh_digit_prime_red (Q:(A)erh_digit_prime_data) j)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM; INTEGER_MOD_RING_CLAUSES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ERH_DIGIT_PRIME_KER_RED; GSYM ERH_DIGIT_PRIME_SPAN_BETA;
               IN_IDEAL_GENERATED_SING_EQ; ERH_DIGIT_PRIME_BETA_IN]);;

let ERH_DIGIT_PRIME_RED_BETA = prove
 (`!(k:A ring) Q j.
        erh_digit_prime k Q
        ==> erh_digit_prime_red Q j (erh_digit_prime_beta Q j) = &0`,
  ASM_SMT_TAC[ERH_DIGIT_PRIME_BETA_IN; ERH_DIGIT_PRIME_RED_EQ_ZERO; RING_DIVIDES_REFL]);;

let ERH_DIGIT_PRIME_RED_SUB = prove
 (`!(k:A ring) Q i u v.
        erh_digit_prime k Q /\
        u IN ring_carrier(ring_of_integers k) /\
        v IN ring_carrier(ring_of_integers k)
        ==> erh_digit_prime_red Q i (ring_sub k u v) =
            ring_sub (integer_mod_ring(erh_digit_prime_q Q EXP i))
              (erh_digit_prime_red Q i u) (erh_digit_prime_red Q i v)`,
  ASM_SMT_TAC[RING_OF_INTEGERS; RING_HOMOMORPHISM_SUB; ERH_DIGIT_PRIME_RED_HOM]);;

let ERH_DIGIT_PRIME_RED_EQ = prove
 (`!(k:A ring) Q i u v.
        erh_digit_prime k Q /\
        u IN ring_carrier(ring_of_integers k) /\
        v IN ring_carrier(ring_of_integers k)
        ==> (erh_digit_prime_red Q i u = erh_digit_prime_red Q i v <=>
             erh_digit_prime_red Q i (ring_sub k u v) = &0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ERH_DIGIT_PRIME_RED_SUB] THEN
  MP_TAC(ISPEC `integer_mod_ring(erh_digit_prime_q
                  (Q:(A)erh_digit_prime_data) EXP i)` RING_SUB_EQ_0) THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  ASM_MESON_TAC[ERH_DIGIT_PRIME_RED_HOM; RING_HOMOMORPHISM_IN_CARRIER]);;

let ERH_DIGIT_PRIME_BETA_MUL_IN = prove
 (`!(k:A ring) Q j z.
        erh_digit_prime k Q /\ z IN ring_carrier(ring_of_integers k)
        ==> ring_mul k (erh_digit_prime_beta Q j) z IN
            ring_carrier(ring_of_integers k)`,
  ASM_SMT_TAC[RING_OF_INTEGERS; RING_MUL; ERH_DIGIT_PRIME_BETA_IN]);;

(* ------------------------------------------------------------------------- *)
(* The residue field (erh_digit_prime_res and erh_digit_prime_rep_one).      *)
(* ------------------------------------------------------------------------- *)

let ERH_DIGIT_PRIME_RES_REP_ONE = prove
 (`!(k:A ring) Q x.
        erh_digit_prime k Q /\
        x IN ring_carrier(integer_mod_ring(erh_digit_prime_q Q))
        ==> erh_digit_prime_res Q (erh_digit_prime_rep_one Q x) = x`,
  ASM_SMT_TAC[erh_digit_prime_res; erh_digit_prime_rep_one; ERH_DIGIT_PRIME_RED_REP;
    EXP_1]);;

let ERH_DIGIT_PRIME_RES_EQ_ZERO = prove
 (`!(k:A ring) Q x.
        erh_digit_prime k Q /\ x IN ring_carrier(ring_of_integers k)
        ==> (erh_digit_prime_res Q x = &0 <=>
             ring_divides (ring_of_integers k) (erh_digit_prime_alpha Q) x)`,
  SIMP_TAC[erh_digit_prime_res; erh_digit_prime_alpha;
           ERH_DIGIT_PRIME_RED_EQ_ZERO]);;

let ERH_DIGIT_PRIME_RES_ALPHA = prove
 (`!(k:A ring) Q.
        erh_digit_prime k Q
        ==> erh_digit_prime_res Q (erh_digit_prime_alpha Q) = &0`,
  SIMP_TAC[erh_digit_prime_res; erh_digit_prime_alpha; ERH_DIGIT_PRIME_RED_BETA]);;

(* ------------------------------------------------------------------------- *)
(* Truncation to a lower precision.                                          *)
(* ------------------------------------------------------------------------- *)

let erh_digit_prime_trunc = new_definition
 `erh_digit_prime_trunc (Q:(A)erh_digit_prime_data) (j:num) (x:int) =
        x rem &(erh_digit_prime_q Q EXP j)`;;

let ERH_DIGIT_PRIME_TRUNC_HOM = prove
 (`!(k:A ring) Q j n.
        erh_digit_prime k Q /\ j <= n
        ==> ring_homomorphism
              (integer_mod_ring(erh_digit_prime_q Q EXP n),
               integer_mod_ring(erh_digit_prime_q Q EXP j))
              (erh_digit_prime_trunc Q j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `erh_digit_prime_trunc (Q:(A)erh_digit_prime_data) j =
                \x. x rem &(erh_digit_prime_q Q EXP j)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; erh_digit_prime_trunc]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RINGS; DIVIDES_EXP_LE_IMP]);;

let ERH_DIGIT_PRIME_TRUNC_SURJECTIVE = prove
 (`!(k:A ring) Q j n.
        erh_digit_prime k Q /\ j <= n
        ==> IMAGE (erh_digit_prime_trunc Q j)
                  (ring_carrier(integer_mod_ring(erh_digit_prime_q Q EXP n))) =
            ring_carrier(integer_mod_ring(erh_digit_prime_q Q EXP j))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ERH_DIGIT_PRIME_Q_POS) THEN
  SUBGOAL_THEN `erh_digit_prime_q (Q:(A)erh_digit_prime_data) EXP j <=
                erh_digit_prime_q Q EXP n` ASSUME_TAC THENL
   [REWRITE_TAC[LE_EXP] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[IN_IMAGE; erh_digit_prime_trunc; INTEGER_MOD_RING_CARRIER_REM_EQ;
    IN_INTEGER_MOD_RING_CARRIER; EXP_EQ_0]);;

let ERH_DIGIT_PRIME_TRUNC_RED = prove
 (`!(k:A ring) Q j n x.
        erh_digit_prime k Q /\ j <= n /\ x IN ring_carrier(ring_of_integers k)
        ==> erh_digit_prime_trunc Q j (erh_digit_prime_red Q n x) =
            erh_digit_prime_red Q j x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_digit_prime_trunc] THEN
  ABBREV_TAC `m = erh_digit_prime_red (Q:(A)erh_digit_prime_data) n x` THEN
  SUBGOAL_THEN
   `ring_of_int k m IN ring_carrier(ring_of_integers (k:A ring)) /\
    (!i. erh_digit_prime_red (Q:(A)erh_digit_prime_data) i (ring_of_int k m) =
         m rem &(erh_digit_prime_q Q EXP i)) /\
    m rem &(erh_digit_prime_q Q EXP n) = m`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MESON_TAC[RING_OF_INT; RING_OF_INTEGERS];
      ASM_MESON_TAC[ERH_DIGIT_PRIME_RED_HOM; RING_HOMOMORPHISM_RING_OF_INT;
        INTEGER_MOD_RING_OF_INT; RING_OF_INTEGERS];
      ASM_MESON_TAC[ERH_DIGIT_PRIME_RED_HOM; RING_HOMOMORPHISM_IN_CARRIER;
        INTEGER_MOD_RING_CARRIER_REM_EQ]];
    ALL_TAC] THEN
  MAP_EVERY (fun i -> MP_TAC(ISPECL
   [`k:A ring`; `Q:(A)erh_digit_prime_data`; i; `x:A`; `ring_of_int k m:A`]
   ERH_DIGIT_PRIME_RED_EQ)) [`n:num`; `j:num`] THEN
  ASM_SIMP_TAC[ERH_DIGIT_PRIME_RED_EQ_ZERO; ERH_RING_OF_INTEGERS_CLOSED] THEN
  ASM_MESON_TAC[ERH_DIGIT_PRIME_BETA_DVD_BETA; RING_DIVIDES_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Layers.                                                                   *)
(* ------------------------------------------------------------------------- *)

let ERH_DIGIT_PRIME_RED_BETA_MUL_EQ_ZERO = prove
 (`!(k:A ring) Q j x.
        erh_digit_prime k Q /\ x IN ring_carrier(ring_of_integers k)
        ==> (erh_digit_prime_red Q (j + 1)
               (ring_mul k (erh_digit_prime_beta Q j) x) = &0 <=>
             erh_digit_prime_res Q x = &0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (erh_digit_prime_beta (Q:(A)erh_digit_prime_data) j) x =
    ring_mul (ring_of_integers k) (erh_digit_prime_beta Q j) x`
  SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ASM_SIMP_TAC[ERH_DIGIT_PRIME_RED_EQ_ZERO; ERH_DIGIT_PRIME_RES_EQ_ZERO;
               RING_MUL; ERH_DIGIT_PRIME_BETA_IN] THEN
  ASM_SIMP_TAC[GSYM SUBSET_IDEALS_GENERATED_SING; RING_MUL;
               ERH_DIGIT_PRIME_BETA_IN; erh_digit_prime_alpha] THEN
  ASM_SIMP_TAC[GSYM IDEAL_PROD_PRINCIPAL; ERH_DIGIT_PRIME_BETA_IN] THEN
  SUBGOAL_THEN
   `ideal_generated (ring_of_integers k)
      {erh_digit_prime_beta (Q:(A)erh_digit_prime_data) (j + 1)} =
    ideal_prod (ring_of_integers k)
      (ideal_generated (ring_of_integers k) {erh_digit_prime_beta Q j})
      (ideal_generated (ring_of_integers k) {erh_digit_prime_beta Q 1})`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_PRIME_SPAN_BETA; IDEAL_POW_SUC; ERH_DIGIT_PRIME_P_IDEAL;
     IDEAL_POW_1; IDEAL_PROD_COMM; RING_IDEAL_IMP_SUBSET;
     RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  ASM_SMT_TAC[IDEAL_PROD_PRINCIPAL_SUBSET_CANCEL; ERH_DIGIT_PRIME_INTEGRAL_DOMAIN;
    ERH_DIGIT_PRIME_BETA_IN; RING_IDEAL_IDEAL_GENERATED; RING_OF_INTEGERS;
    ERH_DIGIT_PRIME_BETA_NE_ZERO]);;

let ERH_DIGIT_PRIME_RED_BETA_MUL_EQ = prove
 (`!(k:A ring) Q j x y.
        erh_digit_prime k Q /\
        x IN ring_carrier(ring_of_integers k) /\
        y IN ring_carrier(ring_of_integers k)
        ==> (erh_digit_prime_red Q (j + 1)
               (ring_mul k (erh_digit_prime_beta Q j) x) =
             erh_digit_prime_red Q (j + 1)
               (ring_mul k (erh_digit_prime_beta Q j) y) <=>
             erh_digit_prime_res Q x = erh_digit_prime_res Q y)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ERH_DIGIT_PRIME_RED_EQ; ERH_DIGIT_PRIME_BETA_MUL_IN;
    erh_digit_prime_res] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_mul k (erh_digit_prime_beta (Q:(A)erh_digit_prime_data) j) x)
               (ring_mul k (erh_digit_prime_beta Q j) y) =
    ring_mul k (erh_digit_prime_beta Q j) (ring_sub k x y)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUB_LDISTRIB THEN
    ASM_MESON_TAC[ERH_DIGIT_PRIME_BETA_IN_K; RING_OF_INTEGERS_SUBSET; SUBSET];
    ASM_SIMP_TAC[ERH_DIGIT_PRIME_RED_BETA_MUL_EQ_ZERO; erh_digit_prime_res;
      ERH_RING_OF_INTEGERS_CLOSED]]);;

let erh_digit_prime_layer = new_definition
 `erh_digit_prime_layer (k:A ring) (Q:(A)erh_digit_prime_data) j x =
        erh_digit_prime_red Q (j + 1)
          (ring_mul k (erh_digit_prime_beta Q j) (erh_digit_prime_rep_one Q x))`;;

let ERH_DIGIT_PRIME_LAYER_CARRIER = prove
 (`!(k:A ring) Q j x.
        erh_digit_prime k Q /\
        x IN ring_carrier(integer_mod_ring(erh_digit_prime_q Q))
        ==> erh_digit_prime_layer k Q j x IN
            ring_carrier(integer_mod_ring(erh_digit_prime_q Q EXP (j + 1)))`,
  ASM_SMT_TAC[erh_digit_prime_layer; RING_HOMOMORPHISM_IN_CARRIER; ERH_DIGIT_PRIME_RED_HOM;
    ERH_DIGIT_PRIME_BETA_MUL_IN; ERH_DIGIT_PRIME_REP_ONE_IN]);;

let ERH_DIGIT_PRIME_LAYER_ADD = prove
 (`!(k:A ring) Q j x y.
        erh_digit_prime k Q /\
        x IN ring_carrier(integer_mod_ring(erh_digit_prime_q Q)) /\
        y IN ring_carrier(integer_mod_ring(erh_digit_prime_q Q))
        ==> erh_digit_prime_layer k Q j
              (ring_add (integer_mod_ring(erh_digit_prime_q Q)) x y) =
            ring_add (integer_mod_ring(erh_digit_prime_q Q EXP (j + 1)))
              (erh_digit_prime_layer k Q j x) (erh_digit_prime_layer k Q j y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_digit_prime_layer] THEN
  ABBREV_TAC `rx = erh_digit_prime_rep_one (Q:(A)erh_digit_prime_data) x` THEN
  ABBREV_TAC `ry = erh_digit_prime_rep_one (Q:(A)erh_digit_prime_data) y` THEN
  SUBGOAL_THEN
   `ring_add (integer_mod_ring(erh_digit_prime_q
               (Q:(A)erh_digit_prime_data) EXP (j + 1)))
      (erh_digit_prime_red Q (j + 1) (ring_mul k (erh_digit_prime_beta Q j) rx))
      (erh_digit_prime_red Q (j + 1) (ring_mul k (erh_digit_prime_beta Q j) ry)) =
    erh_digit_prime_red Q (j + 1)
      (ring_mul k (erh_digit_prime_beta Q j) (ring_add k rx ry))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `ring_mul k (erh_digit_prime_beta (Q:(A)erh_digit_prime_data) j)
        (ring_add k rx ry) =
      ring_add (ring_of_integers k)
        (ring_mul k (erh_digit_prime_beta Q j) rx)
        (ring_mul k (erh_digit_prime_beta Q j) ry)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS; RING_ADD_LDISTRIB; ERH_DIGIT_PRIME_BETA_IN_K;
       RING_OF_INTEGERS_SUBSET; ERH_DIGIT_PRIME_REP_ONE_IN];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; ERH_DIGIT_PRIME_RED_HOM;
      ERH_DIGIT_PRIME_BETA_MUL_IN; ERH_DIGIT_PRIME_REP_ONE_IN];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_OF_INTEGERS; RING_ADD; ERH_DIGIT_PRIME_RED_BETA_MUL_EQ;
    ERH_DIGIT_PRIME_REP_ONE_IN; ERH_DIGIT_PRIME_RES_REP_ONE; RING_HOMOMORPHISM_ADD;
    ERH_DIGIT_PRIME_RES_HOM]);;

let ERH_DIGIT_PRIME_LAYER_RES = prove
 (`!(k:A ring) Q j x.
        erh_digit_prime k Q /\ x IN ring_carrier(ring_of_integers k)
        ==> erh_digit_prime_layer k Q j (erh_digit_prime_res Q x) =
            erh_digit_prime_red Q (j + 1)
              (ring_mul k (erh_digit_prime_beta Q j) x)`,
  ASM_SMT_TAC[erh_digit_prime_layer; ERH_DIGIT_PRIME_RES_HOM; RING_HOMOMORPHISM_IN_CARRIER;
    ERH_DIGIT_PRIME_RED_BETA_MUL_EQ; ERH_DIGIT_PRIME_REP_ONE_IN;
    ERH_DIGIT_PRIME_RES_REP_ONE]);;

let ERH_DIGIT_PRIME_LAYER_INJECTIVE = prove
 (`!(k:A ring) Q j x y.
        erh_digit_prime k Q /\
        x IN ring_carrier(integer_mod_ring(erh_digit_prime_q Q)) /\
        y IN ring_carrier(integer_mod_ring(erh_digit_prime_q Q)) /\
        erh_digit_prime_layer k Q j x = erh_digit_prime_layer k Q j y
        ==> x = y`,
  ASM_SMT_TAC[erh_digit_prime_layer; ERH_DIGIT_PRIME_RED_BETA_MUL_EQ;
    ERH_DIGIT_PRIME_REP_ONE_IN; ERH_DIGIT_PRIME_RES_REP_ONE]);;

let ERH_DIGIT_PRIME_LAYER_EXACT = prove
 (`!(k:A ring) Q j y.
        erh_digit_prime k Q /\
        y IN ring_carrier(integer_mod_ring(erh_digit_prime_q Q EXP (j + 1)))
        ==> (erh_digit_prime_trunc Q j y = &0 <=>
             ?x. x IN ring_carrier(integer_mod_ring(erh_digit_prime_q Q)) /\
                 erh_digit_prime_layer k Q j x = y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `Q:(A)erh_digit_prime_data`; `j + 1`]
    ERH_DIGIT_PRIME_SURJECTIVE_RED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `y:int` o REWRITE_RULE[EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  ASM_SIMP_TAC[ERH_DIGIT_PRIME_TRUNC_RED; ARITH_RULE `j <= j + 1`] THEN
  EQ_TAC THENL
   [ASM_SIMP_TAC[ERH_DIGIT_PRIME_RED_EQ_ZERO; ring_divides] THEN
    ASM_SMT_TAC[ERH_DIGIT_PRIME_RES_HOM; RING_HOMOMORPHISM_IN_CARRIER;
      ERH_DIGIT_PRIME_LAYER_RES; RING_OF_INTEGERS];
    DISCH_THEN(X_CHOOSE_THEN `x:int` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REWRITE_TAC[erh_digit_prime_layer] THEN
    DISCH_THEN(MP_TAC o AP_TERM `erh_digit_prime_trunc (Q:(A)erh_digit_prime_data) j`) THEN
    ASM_SMT_TAC[ERH_DIGIT_PRIME_TRUNC_RED; ERH_DIGIT_PRIME_REP_ONE_IN;
      ERH_DIGIT_PRIME_BETA_MUL_IN; ERH_DIGIT_PRIME_RED_EQ_ZERO; ring_divides;
      ERH_DIGIT_PRIME_BETA_IN; RING_OF_INTEGERS]]);;
