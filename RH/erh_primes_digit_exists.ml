(* ========================================================================= *)
(* Existence of digit primes with arbitrarily large q and a uniform width    *)
(* constant, for a general number field K: take a principal finite place P   *)
(* with e = 1 and N(P) = q a large prime (ERH_HECKE_PRINCIPAL_PRIMES),       *)
(* reduction maps O_K to Z/q^j with kernel P^j (ERH_EXISTS_RED: the residue  *)
(* ring of P^j has characteristic q^j and q^j elements), balanced            *)
(* generators of P^j (ERH_EXISTS_BALANCED_GENERATOR) and representatives     *)
(* obtained by rounding coordinates (ERH_APPROX_INT, ERH_EXISTS_REP).        *)
(* General version of RH/rh_primes_digit_exists.ml (K = Q, from Bertrand's   *)
(* postulate).                                                               *)
(*                                                                           *)
(* Encodings:                                                                *)
(*  - Conventions of RH/erh_primes_digit_defs.ml (the record                 *)
(*    erh_digit_prime_data, the predicate erh_digit_prime k Q, widths        *)
(*    erh_width_le r x h) and RH/erh_primes_digit_coord.ml                   *)
(*    (erh_width_coord_cost k).                                              *)
(*  - ERH_HAS_DIGIT_PRIMES: every number field k:A ring has digit primes     *)
(*    with arbitrarily large q (no constant names this property), for every  *)
(*    type A (the binder aty only carries the type).                         *)
(*    ERH_EXISTS_DIGIT_PRIME_UNIFORM is for every number field k:A ring;     *)
(*    the uniform width constant is the value of erh_digit_prime_cc.         *)
(*  - In ERH_EXISTS_RED the place is P IN tr_arith_fin_place k, e = 1 is     *)
(*    tr_arith_fin_place_e k P = 1, the reduction map is a ring              *)
(*    homomorphism from ring_of_integers k to integer_mod_ring n, its        *)
(*    kernel is ring_kernel, ideal powers are ideal_pow.                     *)
(*  - ERH_APPROX_INT and ERH_EXISTS_REP (beta nonzero with f beta = 0) are   *)
(*    stated with carrier hypotheses (x IN ring_carrier k,                   *)
(*    x IN ring_carrier(integer_mod_ring n)), and n nonzero in               *)
(*    ERH_EXISTS_REP (every use has n = q^j).                                *)
(*  - Proof of ERH_EXISTS_RED: e = 1 and N(P) = q prime give                 *)
(*    v_P(n) = v_q(n) for rational integers n, so n is in P^j iff q^j        *)
(*    divides n; then the prime subring of O_K/P^j has q^j elements, as      *)
(*    many as O_K/P^j, so every residue is an integer one.                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_primes_digit_defs.ml";;
needs "RH/erh_primes_digit_coord.ml";;
needs "RH/erh_primes_digit_balance.ml";;
needs "RH/erh_hecke_dual.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Reduction maps with kernel P^j (ERH_EXISTS_RED).                          *)
(* ------------------------------------------------------------------------- *)

(* Integers in ideals and in powers of an unramified prime of degree one,  *)
(* representatives of residues by integers (internal).                     *)

let ERH_DIGIT_EXISTS_INT_IN_IDEAL = prove
 (`!(r:A ring) j x.
        ring_ideal r j
        ==> (ring_of_int r x IN j <=>
             &(ring_char(quotient_ring r j)) divides x)`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT; RING_HOMOMORPHISM_RING_COSET;
    RING_COSET_EQ_IDEAL; RING_OF_INT; QUOTIENT_RING_0; RING_OF_INT_EQ_0]);;

let ERH_DIGIT_EXISTS_NUM_IN_POW = prove
 (`!(r:A ring) P q j n.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ring_char r = 0 /\ ring_char(quotient_ring r P) = q /\ prime q /\
        ideal_valuation r P (ideal_generated r {ring_of_num r q}) = 1
        ==> (ring_of_num r n IN ideal_pow r P j <=> q EXP j divides n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_SIMP_TAC[DIVIDES_0; RING_OF_NUM_0; IN_RING_IDEAL_0;
                 RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DEDEKIND_IN_IDEAL_POW_VALUATION; RING_OF_NUM; RING_OF_NUM_EQ_0;
    DIVIDES_ZERO] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ASM_SMT_TAC[INDEX_DECOMPOSITION; RING_OF_INT_OF_NUM;
    ERH_DIGIT_EXISTS_INT_IN_IDEAL; num_divides; DEDEKIND_IN_IDEAL_POW_VALUATION;
    IDEAL_POW_1; RING_OF_NUM; RING_OF_NUM_MUL; RING_OF_NUM_EXP;
    IDEAL_VALUATION_PRINCIPAL_MUL; IDEAL_VALUATION_PRINCIPAL_POW; LE_INDEX;
      RING_OF_NUM_EQ_0; DIVIDES_ZERO]);;

let ERH_DIGIT_EXISTS_INT_IN_POW = prove
 (`!(r:A ring) P q j a.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ring_char r = 0 /\ ring_char(quotient_ring r P) = q /\ prime q /\
        ideal_valuation r P (ideal_generated r {ring_of_num r q}) = 1
        ==> (ring_of_int r a IN ideal_pow r P j <=> &(q EXP j) divides a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`a:int`,`a:int`) THEN REWRITE_TAC[FORALL_INT_CASES; RING_OF_INT_CASES;
    INT_DIVIDES_RNEG; GSYM num_divides] THEN
  ASM_SMT_TAC[RING_IDEAL_IDEAL_POW; RING_NEG_NEG;
    RING_OF_NUM; IN_RING_IDEAL_NEG; ERH_DIGIT_EXISTS_NUM_IN_POW]);;

let ERH_DIGIT_EXISTS_COSET_INT = prove
 (`!(r:A ring) J N.
        ring_ideal r J /\ ~(N = 0) /\
        FINITE(ring_carrier(quotient_ring r J)) /\
        CARD(ring_carrier(quotient_ring r J)) = N /\
        (!a. ring_of_int r a IN J <=> &N divides a)
        ==> !x. x IN ring_carrier r
                ==> ?a. ring_sub r x (ring_of_int r a) IN J`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_char(quotient_ring r (J:A->bool)) = N` ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_DIGIT_EXISTS_INT_IN_IDEAL; DIVIDES_ANTISYM; num_divides];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{ring_of_int (quotient_ring r J) n | n IN (:int)} =
    ring_carrier(quotient_ring r (J:A->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_SIMP_TAC[CARD_PRIME_SUBRING; SUBSET;
      FORALL_IN_GSPEC; RING_OF_INT];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_coset r J (x:A) IN ring_carrier(quotient_ring r J)`
  MP_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT;
    RING_HOMOMORPHISM_RING_COSET; RING_COSET_EQ; RING_OF_INT]);;

let ERH_DIGIT_EXISTS_EPI_INTEGER_MOD_RING = prove
 (`!(r:A ring) j n.
        ring_ideal r j /\
        (!a. ring_of_int r a IN j <=> &n divides a) /\
        (!x. x IN ring_carrier r
             ==> ?a. ring_sub r x (ring_of_int r a) IN j)
        ==> ?f. ring_epimorphism(r,integer_mod_ring n) f /\
                ring_kernel(r,integer_mod_ring n) f = j /\
                !a. f(ring_of_int r a) = a rem &n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(integer_ring,quotient_ring (r:A ring) j)
                     (\a. ring_coset r j (ring_of_int r a))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`integer_ring`; `r:A ring`; `quotient_ring (r:A ring) j`;
      `ring_of_int (r:A ring)`; `ring_coset (r:A ring) j`]
     RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                 RING_HOMOMORPHISM_RING_COSET; o_DEF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `quotient_ring (r:A ring) j`; `integer_mod_ring n`;
    `\a. ring_coset (r:A ring) j (ring_of_int r a)`;
    `ring_of_int (integer_mod_ring n)`]
   RING_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                  RING_EPIMORPHISM_ALT] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; ring_image; SUBSET; FORALL_IN_GSPEC;
        IN_IMAGE; INTEGER_RING; IN_UNIV; RING_COSET_EQ; RING_OF_INT];
      REWRITE_TAC[RING_KERNEL_INTEGER_MOD_RING; INTEGER_RING_IDEAL_GENERATED_SING;
        ring_kernel; SUBSET; IN_ELIM_THM; INTEGER_RING; IN_UNIV] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_OF_INT]];
    REWRITE_TAC[INTEGER_RING; IN_UNIV; INTEGER_MOD_RING_OF_INT] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:(A->bool)->int` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `\x:A. (h:(A->bool)->int)(ring_coset r j x)` THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_RING_COSET; o_DEF];
    ASM_SMT_TAC[ring_image; IN_IMAGE; INTEGER_MOD_RING_CARRIER_REM_EQ;
      RING_OF_INT];
    REWRITE_TAC[ring_kernel; EXTENSION; IN_ELIM_THM; INTEGER_MOD_RING] THEN
    ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_COSET_EQ; RING_OF_INT;
      RING_COSET_EQ_IDEAL; INT_REM_EQ_0]]);;

let ERH_DIGIT_EXISTS_PLACE_FACTS = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k /\
        tr_arith_fin_place_e k P = 1 /\
        prime(ideal_norm (ring_of_integers k) P)
        ==> dedekind_domain(ring_of_integers k) /\
            prime_ideal (ring_of_integers k) P /\
            ~(P = {ring_0(ring_of_integers k)}) /\
            ring_char(ring_of_integers k) = 0 /\
            ring_char(quotient_ring (ring_of_integers k) P) =
            ideal_norm (ring_of_integers k) P /\
            ideal_valuation (ring_of_integers k) P
              (ideal_generated (ring_of_integers k)
                {ring_of_num (ring_of_integers k)
                   (ideal_norm (ring_of_integers k) P)}) = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_char(quotient_ring (ring_of_integers k) P) =
    ideal_norm (ring_of_integers k) (P:A->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABS_NORM_EQ; PRIME_EXP; EXP_1;
     tr_arith_fin_place_res_prime];
    ALL_TAC] THEN
  UNDISCH_TAC `tr_arith_fin_place_e k (P:A->bool) = 1` THEN
  REWRITE_TAC[tr_arith_fin_place_e] THEN DISCH_TAC THEN
  UNDISCH_TAC `(P:A->bool) IN tr_arith_fin_place k` THEN
  REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  ASM_SMT_TAC[DEDEKIND_RING_OF_INTEGERS; ring_of_integers;
    RING_CHAR_SUBRING_GENERATED; number_field; RAMIFICATION_INDEX_INTEGER_RING;
    PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS]);;

let ERH_EXISTS_RED = prove
 (`!(k:A ring) P j.
        number_field k /\ P IN tr_arith_fin_place k /\
        tr_arith_fin_place_e k P = 1 /\
        prime(ideal_norm (ring_of_integers k) P)
        ==> ?f. ring_homomorphism
                  (ring_of_integers k,
                   integer_mod_ring(ideal_norm (ring_of_integers k) P EXP j)) f /\
                ring_kernel
                  (ring_of_integers k,
                   integer_mod_ring(ideal_norm (ring_of_integers k) P EXP j)) f =
                ideal_pow (ring_of_integers k) P j`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP ERH_DIGIT_EXISTS_PLACE_FACTS th)) THEN
  ASM_SMT_TAC[ERH_DIGIT_EXISTS_INT_IN_POW; RING_IDEAL_IDEAL_POW;
    ERH_DIGIT_EXISTS_EPI_INTEGER_MOD_RING; ERH_DIGIT_EXISTS_COSET_INT; EXP_EQ_0;
    PRIME_GE_2; IDEAL_NORM_IDEAL_POW; PRIME_IMP_RING_IDEAL;
    RING_OF_INTEGERS_FINITE_QUOTIENT; RING_OF_INTEGERS; ideal_norm;
    RING_EPIMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* Rounding to integers and representatives of residues (ERH_APPROX_INT,     *)
(* ERH_EXISTS_REP).                                                          *)
(* ------------------------------------------------------------------------- *)

let ERH_APPROX_INT = prove
 (`!(k:A ring) x.
        number_field k /\ x IN ring_carrier k
        ==> ?y. y IN ring_carrier(ring_of_integers k) /\
                erh_width_le k (ring_sub k x y) (erh_width_coord_cost k)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `n = extension_degree (subfield_generated k {},k) (I:A->A)` THEN
  SUBGOAL_THEN
   `?d. ~(d = 0) /\
        ring_mul k (ring_of_num k d) (x:A) IN ring_carrier(ring_of_integers k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_INTEGRAL_MULTIPLE; INT_IMAGE; RING_OF_INT_CASES;
      RING_OF_INTEGERS; RING_MUL_LNEG; RING_NEG_NEG; RING_OF_NUM; RING_NEG];
    ALL_TAC] THEN
  ABBREV_TAC `z = ring_mul k (ring_of_num k d) (x:A)` THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`] ERH_INTEGRAL_COORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "zs" o CONJUNCT2) THEN
  ABBREV_TAC `c = erh_integral_coord (k:A ring) z` THEN
  SUBGOAL_THEN
   `!i. i < n ==> erh_integral_basis k i IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_INTEGRAL_BASIS; FREE_BASIS_IN_CARRIER;
     RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `\i. (c:num->int) i div &d`]
    ERH_INTEGRAL_LINCOMB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  EXISTS_TAC
   `ring_sum (k:A ring) {i | i < n}
      (\i. ring_mul k (ring_of_int k ((c:num->int) i div &d))
                      (erh_integral_basis k i))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_sub (k:A ring) x (ring_sum k {i | i < n}
      (\i. ring_mul k (ring_of_int k ((c:num->int) i div &d))
                      (erh_integral_basis k i)))`;
    `&0`; `d:num`; `\i. (c:num->int) i rem &d`] ERH_WIDTH_LE_OF_COORD_K) THEN
  ASM_REWRITE_TAC[REAL_ADD_LID; REAL_EXP_0; REAL_MUL_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUB; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  TRANS_TAC EQ_TRANS
   `ring_sub (k:A ring) z
     (ring_sum k {i | i < n}
       (\i. ring_mul k (ring_of_num k d)
              (ring_mul k (ring_of_int k ((c:num->int) i div &d))
                          (erh_integral_basis k i))))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_LDISTRIB; RING_OF_NUM; RING_SUM_LMUL;
                 FINITE_NUMSEG_LT; RING_MUL; RING_OF_INT; IN_ELIM_THM;
                 RING_SUM];
    ALL_TAC] THEN
  REMOVE_THEN "zs" SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_OF_INT; RING_OF_NUM; RING_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[INT_REM_DIV; RING_OF_INT_SUB; RING_OF_INT_MUL;
              RING_OF_INT_OF_NUM] THEN
  MATCH_MP_TAC(RING_RULE
   `!k a1 a2 a3 a4:A.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k
        ==> ring_sub k (ring_mul k a1 a4) (ring_mul k a3 (ring_mul k a2 a4)) =
            ring_mul k (ring_sub k a1 (ring_mul k a2 a3)) a4`) THEN
  ASM_SIMP_TAC[RING_OF_INT; RING_OF_NUM]);;

let ERH_EXISTS_REP = prove
 (`!(k:A ring) n (f:A->int) beta h x.
        number_field k /\ ~(n = 0) /\
        ring_homomorphism(ring_of_integers k,integer_mod_ring n) f /\
        ~(beta = ring_0 k) /\ f beta = &0 /\
        erh_width_le (ring_of_integers k) beta h /\
        x IN ring_carrier(integer_mod_ring n)
        ==> ?y. f y = x /\
                erh_width_le (ring_of_integers k) y
                  (h + erh_width_coord_cost k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `(beta:A) IN ring_carrier(ring_of_integers k) /\ beta IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_width_le; RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `X = ring_of_int k x:A` THEN
  SUBGOAL_THEN `(X:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->int) X = x` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS; RING_HOMOMORPHISM_RING_OF_INT;
     INTEGER_MOD_RING_OF_INT; INTEGER_MOD_RING_CARRIER_REM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(X:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_div k X (beta:A)`] ERH_APPROX_INT) THEN
  ASM_SIMP_TAC[RING_DIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `ring_sub k X (ring_mul k beta (t:A))` THEN
  SUBGOAL_THEN
   `ring_sub k X (ring_mul k beta (t:A)) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ERH_RING_OF_INTEGERS_CLOSED]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k X (ring_mul k beta (t:A)) =
      ring_sub (ring_of_integers k) X (ring_mul (ring_of_integers k) beta t)`
    SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL]) THEN
    REWRITE_TAC[INTEGER_MOD_RING; INTEGER_MOD_RING_SUB; INT_MUL_LZERO;
                INT_REM_ZERO; INT_SUB_RZERO] THEN
    ASM_SMT_TAC[INTEGER_MOD_RING_CARRIER_REM_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC ERH_WIDTH_LE_OF_EMBEDDING THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `emb:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub k X (ring_mul k beta (t:A)) =
    ring_mul k beta (ring_sub k (ring_div k X beta) t)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_LDISTRIB; RING_DIV] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[ring_div] THEN
    TRANS_TAC EQ_TRANS `ring_mul k X (ring_mul k beta (ring_inv k beta)):A` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!k a b c:A. a IN ring_carrier k /\ b IN ring_carrier k /\
                    c IN ring_carrier k
                    ==> ring_mul k b (ring_mul k a c) =
                        ring_mul k a (ring_mul k b c)`) THEN
      ASM_SIMP_TAC[RING_INV];
      ASM_SIMP_TAC[FIELD_MUL_RINV; RING_MUL_RID]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_SUB; RING_DIV]) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_NORM_MUL; REAL_EXP_ADD] THEN
  ASM_SMT_TAC[REAL_LE_MUL2; NORM_POS_LE; ERH_WIDTH_LE_EMBEDDING; erh_width_le]);;

(* ------------------------------------------------------------------------- *)
(* Digit primes with a uniform width constant                                *)
(* (ERH_EXISTS_DIGIT_PRIME_UNIFORM) and for every number field               *)
(* (ERH_HAS_DIGIT_PRIMES).                                                   *)
(* ------------------------------------------------------------------------- *)

(* Balanced generators of all powers of a principal prime (internal).      *)

let ERH_DIGIT_EXISTS_GENERATORS = prove
 (`!(k:A ring) P B.
        number_field k /\ P IN tr_arith_fin_place k /\
        principal_ideal (ring_of_integers k) P /\
        prime(ideal_norm (ring_of_integers k) P) /\ &0 < B /\
        (!J h. principal_ideal (ring_of_integers k) J /\
               ~(J = {ring_0 k}) /\
               &(ideal_norm (ring_of_integers k) J) =
               exp(&(extension_degree (subfield_generated k {},k) I) * h)
               ==> ?y. y IN ring_carrier(ring_of_integers k) /\
                       ideal_generated (ring_of_integers k) {y} = J /\
                       !emb. ring_homomorphism(ring_of_integers k,
                                               complex_ring) emb
                             ==> exp(h - B) <= norm(emb y) /\
                                 norm(emb y) <= exp(h + B))
        ==> !j. ?y. (j = 0 ==> y = ring_1 k) /\
                    y IN ring_carrier(ring_of_integers k) /\
                    ideal_generated (ring_of_integers k) {y} =
                    ideal_pow (ring_of_integers k) P j /\
                    !emb. ring_homomorphism(ring_of_integers k,complex_ring) emb
                          ==> exp(&j * erh_digit_cost k
                                        (ideal_norm (ring_of_integers k) P) -
                                  B) <= norm(emb y) /\
                              norm(emb y) <=
                              exp(&j * erh_digit_cost k
                                        (ideal_norm (ring_of_integers k) P) +
                                  B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN
  ASM_CASES_TAC `j = 0` THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_1 k:A` THEN
    REWRITE_TAC[IDEAL_POW_0; REAL_MUL_LZERO; REAL_SUB_LZERO; REAL_ADD_LID] THEN
    ONCE_REWRITE_TAC[GSYM(el 1 (CONJUNCTS RING_OF_INTEGERS))] THEN
    SIMP_TAC[RING_1; IDEAL_GENERATED_SING_EQ_CARRIER; RING_UNIT_1] THEN
    X_GEN_TAC `emb:A->complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_arith_fin_place; IN_ELIM_THM]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers k) (P:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[principal_ideal; RING_POW; IDEAL_POW_PRINCIPAL];
    ASM_SMT_TAC[RING_OF_INTEGERS; IDEAL_POW_EQ_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `j:num`]
    IDEAL_NORM_IDEAL_POW) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS; RING_OF_INTEGERS_FINITE_QUOTIENT];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[erh_digit_cost] THEN
  ABBREV_TAC `q = ideal_norm (ring_of_integers k) (P:A->bool)` THEN
  ABBREV_TAC `d = extension_degree (subfield_generated k {},k) (I:A->A)` THEN
  SUBGOAL_THEN `~(&d = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_DEGREE_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &q` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&d * &j * log(&q) / &d = &j * log(&q)` SUBST1_TAC THENL
   [UNDISCH_TAC `~(&d = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_EXP_N; EXP_LOG; REAL_OF_NUM_POW]);;

let ERH_EXISTS_DIGIT_PRIME_UNIFORM = prove
 (`!k:A ring.
        number_field k
        ==> ?C. !n. ?Q:(A)erh_digit_prime_data.
                        erh_digit_prime k Q /\ n < erh_digit_prime_q Q /\
                        erh_digit_prime_cc Q = C`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC o
    MATCH_MP ERH_EXISTS_BALANCED_GENERATOR) THEN
  EXISTS_TAC `B + erh_width_coord_cost (k:A ring)` THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(SPEC_ALL ERH_HECKE_PRINCIPAL_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL ERH_DIGIT_EXISTS_GENERATORS) THEN
  ASM_REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `beta:num->A` (LABEL_TAC "beta")) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] ERH_EXISTS_RED) THEN
  ASM_REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `red:num->A->int` (LABEL_TAC "red")) THEN
  ABBREV_TAC `q = ideal_norm (ring_of_integers k) (P:A->bool)` THEN
  SUBGOAL_THEN `&0 < erh_width_coord_cost (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ERH_WIDTH_COORD_COST_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. ~((beta:num->A) j = ring_0 k)` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(fun th -> USE_THEN "beta"
     (MP_TAC o REWRITE_RULE[th] o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      SPEC `j:num`)) THEN
    MP_TAC(ISPEC `ring_of_integers k:A ring` IDEAL_GENERATED_0) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `(P:A->bool) IN tr_arith_fin_place k` THEN
    REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN
    ASM_SMT_TAC[IDEAL_POW_EQ_ZERO; PRIME_IMP_RING_IDEAL;
      DEDEKIND_IMP_INTEGRAL_DOMAIN; DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. (red:num->A->int) j (beta j) = &0` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN
    USE_THEN "beta" (STRIP_ASSUME_TAC o SPEC `j:num`) THEN
    USE_THEN "red" (STRIP_ASSUME_TAC o SPEC `j:num`) THEN
    SUBGOAL_THEN
     `(beta:num->A) j IN
      ring_kernel (ring_of_integers k,integer_mod_ring(q EXP j)) (red j)`
    MP_TAC THENL
     [ASM_SMT_TAC[IDEAL_GENERATED_INC];
      SIMP_TAC[ring_kernel; IN_ELIM_THM; INTEGER_MOD_RING]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. erh_width_le (ring_of_integers k) ((beta:num->A) j)
          (&j * erh_digit_cost k q + B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[erh_width_le];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?rep. !j x. x IN ring_carrier(integer_mod_ring(q EXP j))
                ==> (red:num->A->int) j (rep j x) = x /\
                    erh_width_le (ring_of_integers k) (rep j x)
                      ((&j * erh_digit_cost k q + B) +
                       erh_width_coord_cost k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_SMT_TAC[ERH_EXISTS_REP; EXP_EQ_0];
    ALL_TAC] THEN
  EXISTS_TAC
   `erh_digit_prime_mk q P (beta:num->A) red rep
                       (B + erh_width_coord_cost (k:A ring))` THEN
  REWRITE_TAC[erh_digit_prime_q; erh_digit_prime_cc] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[erh_digit_prime; erh_digit_prime_q; erh_digit_prime_p;
              erh_digit_prime_beta; erh_digit_prime_red; erh_digit_prime_rep;
              erh_digit_prime_cc] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[];
    USE_THEN "beta" (MP_TAC o SPEC `0`) THEN SIMP_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[erh_width_le];
    ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_ADD_ASSOC];
    ASM_SMT_TAC[ERH_WIDTH_LE_MONO];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `exp(&j * erh_digit_cost (k:A ring) q - B)` THEN
    ASM_SMT_TAC[REAL_EXP_MONO_LE]]);;

let ERH_HAS_DIGIT_PRIMES = prove
 (`!aty:A->bool.
        !(k:A ring) n.
            number_field k
            ==> ?Q:(A)erh_digit_prime_data.
                    erh_digit_prime k Q /\ n < erh_digit_prime_q Q`,
  ASM_SMT_TAC[ERH_EXISTS_DIGIT_PRIME_UNIFORM]);;
