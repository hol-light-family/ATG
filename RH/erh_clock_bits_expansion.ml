(* ========================================================================= *)
(* Uniform fixed-length signed binary expansion of the integers of a general *)
(* number field K of bounded log width, coordinatewise in an integral basis, *)
(* and its existence for all large B (the general version of                 *)
(* RH/rh_clock_bits_expansion.ml, which is the case K = Q).                  *)
(*                                                                           *)
(*   erh_clock_bits_expansion kh B J bit c  the expansion: data and validity *)
(*   ERH_CLOCK_BITS_EXPANSION               its existence for all large B    *)
(*                                                                           *)
(* Encoding. The number field K is kh:A ring, O_K is ring_of_integers kh,    *)
(* the width bound on O_K is erh_width_le (ring_of_integers kh) of           *)
(* RH/erh_primes_digit_defs.ml (it includes the typing x in O_K). The data   *)
(* of an expansion are J:idx->bool (the index set, a finite set of the       *)
(* universal index type of Tensor/tr_basic.ml, so that products of index     *)
(* sets can be formed), bit:idx->A->A and c:idx->A, with the predicate       *)
(* erh_clock_bits_expansion kh B J bit c: J is finite; the bits are 0 or 1   *)
(* (ring_0 kh, ring_1 kh; for indices in J and integers x of K); CARD J is   *)
(* at most B^3; every x of log width at most B is the sum of the c i times   *)
(* bit i x (the sum is ring_sum (ring_of_integers kh) J, products are        *)
(* ring_mul kh); the c i have log width at most B^2. The values of c are in  *)
(* O_K by the width bound; those of bit are 0 or 1 at the integers.          *)
(*                                                                           *)
(* In ERH_CLOCK_BITS_EXPANSION, for all large B is written with an explicit  *)
(* threshold, for kh with number_field kh. The proof uses an integral basis  *)
(* of O_K and the coordinate bounds of RH/erh_primes_digit_coord.ml.         *)
(*  - Internal: the definitions erh_clock_bits_expansion_digit L z t (the    *)
(*    binary digit t of the positive part of z for t < L, of the negative    *)
(*    part for L <= t < 2L) and erh_clock_bits_expansion_sgn L t (the        *)
(*    matching signed power of 2), and the lemmas                            *)
(*    ERH_CLOCK_BITS_EXPANSION_ISUM, _REINDEX, _REP, _C_WIDTH,               *)
(*    _POW2_LE. The witness: index codes ixpair (Ixn i) (Ixn t) for          *)
(*    coordinates i < [K:Q] and t < 16 B, bit = the digit of the coordinate, *)
(*    c = sgn times the basis element. The proof also uses                   *)
(*    RH_CLOCK_BITS_ISUM_DIGITS, RH_CLOCK_BITS_IXN_SELECT and                *)
(*    RH_CLOCK_BITS_POS_PART_LT of RH/rh_clock_bits_expansion.ml, which do   *)
(*    not depend on K.                                                       *)
(*                                                                           *)
(* Priority: prioritize_real; ring elements are typed.                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/numfield.ml";;
needs "RH/erh_primes_digit_defs.ml";;
needs "RH/erh_primes_digit_coord.ml";;
needs "Tensor/tr_basic.ml";;
needs "RH/rh_clock_bits_expansion.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let erh_clock_bits_expansion = new_definition
 `erh_clock_bits_expansion (kh:A ring) (B:num) (J:idx->bool)
                           (bit:idx->A->A) (c:idx->A) <=>
        FINITE J /\
        (!i x. i IN J /\ x IN ring_carrier(ring_of_integers kh)
               ==> bit i x = ring_0 kh \/ bit i x = ring_1 kh) /\
        CARD J <= B EXP 3 /\
        (!x. erh_width_le (ring_of_integers kh) x (&B)
             ==> ring_sum (ring_of_integers kh) J
                   (\i. ring_mul kh (c i) (bit i x)) = x) /\
        (!i. i IN J ==> erh_width_le (ring_of_integers kh) (c i) (&B pow 2))`;;

(* ------------------------------------------------------------------------- *)
(* Internal definitions and lemmas: signed binary digits of an integer       *)
(* coordinate, the reindexing of a sum over pair codes, the representation   *)
(* of an integer of K by its coordinate digits, the width of a coefficient.  *)
(* ------------------------------------------------------------------------- *)

let erh_clock_bits_expansion_digit = new_definition
 `erh_clock_bits_expansion_digit (L:num) (z:int) (t:num) =
    (num_of_int (if t < L then max z (&0) else max (--z) (&0)) DIV
     2 EXP (if t < L then t else t - L)) MOD 2`;;

let erh_clock_bits_expansion_sgn = new_definition
 `erh_clock_bits_expansion_sgn (L:num) (t:num) =
    if t < L then (&2:int) pow t else --((&2:int) pow (t - L))`;;

let ERH_CLOCK_BITS_EXPANSION_ISUM = prove
 (`!L z. num_of_int(max z (&0)) < 2 EXP L /\
         num_of_int(max (--z) (&0)) < 2 EXP L
         ==> isum {t | t < 2 * L}
               (\t. erh_clock_bits_expansion_sgn L t *
                    &(erh_clock_bits_expansion_digit L z t)) = z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{t:num | t < 2 * L} = {t | t < L} UNION IMAGE (\t. t + L) {t | t < L}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `t:num` THEN EQ_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC `(t:num) < L` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `t - L:num` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; DISJOINT; EXTENSION; IN_INTER; IN_IMAGE;
      IN_ELIM_THM; NOT_IN_EMPTY] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[ISUM_IMAGE; ARITH_RULE `t + L = t' + L <=> t = t':num`; o_DEF] THEN
  TRANS_TAC EQ_TRANS
   `isum {k:num | k < L}
      (\k. (&2:int) pow k * &((num_of_int(max z (&0)) DIV 2 EXP k) MOD 2)) +
    isum {k:num | k < L}
      (\k. --((&2:int) pow k *
              &((num_of_int(max (--z) (&0)) DIV 2 EXP k) MOD 2)))` THEN
  CONJ_TAC THENL
   [BINOP_TAC THEN MATCH_MP_TAC ISUM_EQ THEN SIMP_TAC[IN_ELIM_THM;
      erh_clock_bits_expansion_sgn; erh_clock_bits_expansion_digit;
      ARITH_RULE `~((k:num) + n < n) /\ (k + n) - n = k`] THEN
    REWRITE_TAC[INT_MUL_LNEG];
    ASM_SMT_TAC[ISUM_NEG; RH_CLOCK_BITS_ISUM_DIGITS; MOD_LT]]);;

let ERH_CLOCK_BITS_EXPANSION_REINDEX = prove
 (`!(r:A ring) n m (Fn:idx->A).
        (!i t. i < n /\ t < m ==> Fn (ixpair (Ixn i) (Ixn t)) IN ring_carrier r)
        ==> ring_sum r (IMAGE (\p. ixpair (Ixn (FST p)) (Ixn (SND p)))
                              ({i | i < n} CROSS {t | t < m})) Fn =
            ring_sum r {i | i < n}
              (\i. ring_sum r {t | t < m} (\t. Fn (ixpair (Ixn i) (Ixn t))))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; TR_BASIC_IXPAIR;
                PAIR_EQ; injectivity "idx"];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_SUM_PRODUCT; FINITE_NUMSEG_LT; IN_ELIM_THM; CROSS] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM]);;

let ERH_CLOCK_BITS_EXPANSION_REP = prove
 (`!(kh:A ring) L x.
        number_field kh /\ x IN ring_carrier(ring_of_integers kh) /\
        (!i. num_of_int(max (erh_integral_coord kh x i) (&0)) < 2 EXP L /\
             num_of_int(max (--(erh_integral_coord kh x i)) (&0)) < 2 EXP L)
        ==> ring_sum kh
              {i | i < extension_degree (subfield_generated kh {},kh) I}
              (\i. ring_sum kh {t | t < 2 * L}
                     (\t. ring_mul kh
                            (ring_mul kh
                               (ring_of_int kh (erh_clock_bits_expansion_sgn L t))
                               (erh_integral_basis kh i))
                            (ring_of_num kh
                               (erh_clock_bits_expansion_digit L
                                  (erh_integral_coord kh x i) t)))) = x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < extension_degree (subfield_generated kh {},kh) I
        ==> erh_integral_basis kh i IN ring_carrier (kh:A ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; ERH_INTEGRAL_BASIS; free_basis];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kh:A ring`; `x:A`] ERH_INTEGRAL_COORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [CONJUNCT2 th]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (kh:A ring) {t | t < 2 * L}
      (\t. ring_mul kh
             (ring_of_int kh (erh_clock_bits_expansion_sgn L t *
                              &(erh_clock_bits_expansion_digit L
                                  (erh_integral_coord kh (x:A) i) t)))
             (erh_integral_basis kh i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_OF_NUM] THEN
    MP_TAC(ISPECL [`kh:A ring`; `erh_clock_bits_expansion_sgn L t`] RING_OF_INT) THEN
    MP_TAC(ISPECL [`kh:A ring`;
      `erh_clock_bits_expansion_digit L (erh_integral_coord (kh:A ring) (x:A) i) t`]
      RING_OF_NUM) THEN
    SUBGOAL_THEN `erh_integral_basis kh i IN ring_carrier (kh:A ring)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_RMUL; FINITE_NUMSEG_LT; RING_OF_INT] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`\t. erh_clock_bits_expansion_sgn L t *
         &(erh_clock_bits_expansion_digit L
             (erh_integral_coord (kh:A ring) (x:A) i) t)`;
    `{t:num | t < 2 * L}`]
   (MATCH_MP RING_HOMOMORPHISM_SUM
      (ISPEC `kh:A ring` RING_HOMOMORPHISM_INTEGER_RING_OF_INT))) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; INTEGER_RING; IN_UNIV; INTEGER_RING_SUM; o_DEF] THEN
  ASM_SMT_TAC[ERH_CLOCK_BITS_EXPANSION_ISUM]);;

let ERH_CLOCK_BITS_EXPANSION_C_WIDTH = prove
 (`!(kh:A ring) i s h.
        number_field kh /\ i < extension_degree (subfield_generated kh {},kh) I /\
        abs(real_of_int s) <= exp h
        ==> erh_width_le (ring_of_integers kh)
              (ring_mul kh (ring_of_int kh s) (erh_integral_basis kh i))
              (h + erh_width_coord_cost kh)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ERH_WIDTH_LE_OF_COORD THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `erh_integral_coord (kh:A ring)
      (ring_mul kh (ring_of_int kh s) (erh_integral_basis kh i)) =
    \j. if j = i then s else &0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ERH_INTEGRAL_COORD_UNIQUE THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (kh:A ring)
        {j | j < extension_degree (subfield_generated kh {},kh) I}
        (\j. if j = i then ring_mul kh (ring_of_int kh s) (erh_integral_basis kh i)
             else ring_0 kh)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; ERH_INTEGRAL_BASIS; free_basis; RING_MUL;
        RING_OF_INT];
      ASM_SMT_TAC[RING_SUM_EQ; RING_OF_INT_0; RING_MUL_LZERO;
        ERH_INTEGRAL_BASIS; free_basis; RING_OF_INTEGERS]];
    ALL_TAC] THEN
  ASM_SMT_TAC[ERH_INTEGRAL_BASIS; free_basis; RING_OF_INTEGERS; RING_MUL; RING_OF_INT]);;

let ERH_CLOCK_BITS_EXPANSION_POW2_LE = prove
 (`!t. &2 pow t <= exp(&t)`,
  ASM_SMT_TAC[REAL_EXP_N; REAL_POW_LE2; REAL_EXP_LE_X]);;

let ERH_CLOCK_BITS_EXPANSION = prove
 (`!kh:A ring.
        number_field kh
        ==> ?B0. !B. B0 <= B
                     ==> ?J bit c. erh_clock_bits_expansion kh B J bit c`,
  (GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `erh_width_coord_cost (kh:A ring)` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ERH_WIDTH_COORD_COST_POS) THEN
  EXISTS_TAC `16 * extension_degree (subfield_generated (kh:A ring) {},kh) I + N + 9` THEN
  X_GEN_TAC `B:num` THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE (\p. ixpair (Ixn (FST p)) (Ixn (SND p)))
       ({i | i < extension_degree (subfield_generated (kh:A ring) {},kh) I} CROSS
        {t | t < 2 * 8 * B})`;
    `\a x. ring_of_num (kh:A ring)
             (erh_clock_bits_expansion_digit (8 * B)
                (erh_integral_coord kh x (@i. ixfst a = Ixn i))
                (@t. ixsnd a = Ixn t))`;
    `\a. ring_mul (kh:A ring)
           (ring_of_int kh (erh_clock_bits_expansion_sgn (8 * B) (@t. ixsnd a = Ixn t)))
           (erh_integral_basis kh (@i. ixfst a = Ixn i))`] THEN
  REWRITE_TAC[erh_clock_bits_expansion; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
    IN_ELIM_THM; TR_BASIC_IXPAIR; RH_CLOCK_BITS_IXN_SELECT] THEN
  REPEAT CONJ_TAC) THENL
  [(SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG_LT]);
   (REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[erh_clock_bits_expansion_digit; MOD_2_CASES] THEN
  COND_CASES_TAC THEN REWRITE_TAC[RING_OF_NUM_0; RING_OF_NUM_1]);
   (TRANS_TAC LE_TRANS `CARD ({i | i < extension_degree (subfield_generated (kh:A ring)
      {},kh) I} CROSS {t | t < 2 * 8 * B})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_LE THEN SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SIMP_TAC[CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  TRANS_TAC LE_TRANS `B * B:num` THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `(n:num) * 2 * 8 * B = (16 * n) * B`] THEN
    MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC;
    REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; EXP; MULT_CLAUSES] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(B:num) * B = B * B * 1`] THEN
    REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]);
   (X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[erh_width_le]) THEN
  SUBGOAL_THEN
   `!i. num_of_int(max (erh_integral_coord (kh:A ring) x i) (&0)) < 2 EXP (8 * B) /\
        num_of_int(max (--(erh_integral_coord kh x i)) (&0)) < 2 EXP (8 * B)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ARITH_RULE `8 * B = 4 * (2 * B)`] THEN
    MATCH_MP_TAC RH_CLOCK_BITS_POS_PART_LT THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `exp(&B + erh_width_coord_cost (kh:A ring))` THEN
    ASM_SMT_TAC[ERH_WIDTH_LE_COORD; REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_RING_OF_INTEGERS o
    lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                TR_BASIC_IXPAIR; RH_CLOCK_BITS_IXN_SELECT] THEN
    ASM_SMT_TAC[RING_OF_INTEGERS; RING_MUL; RING_OF_INT; RING_OF_NUM; ERH_INTEGRAL_BASIS;
      free_basis];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ERH_CLOCK_BITS_EXPANSION_REINDEX o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPAIR; RING_MUL; RING_OF_INT;
     RING_OF_NUM; RING_OF_INTEGERS_SUBSET; ERH_INTEGRAL_BASIS; free_basis];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_BASIC_IXPAIR; RH_CLOCK_BITS_IXN_SELECT] THEN
  MATCH_MP_TAC ERH_CLOCK_BITS_EXPANSION_REP THEN ASM_SIMP_TAC[]);
   (MAP_EVERY X_GEN_TAC [`i:num`; `t:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(N:num) <= N * B` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(N:num) = N * 1`] THEN
    REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(8 + N) * B <= (B:num) * B` ASSUME_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&(8 * B) + &N <= &B pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_OF_NUM_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC ERH_WIDTH_LE_MONO THEN
  EXISTS_TAC `(&B pow 2 - erh_width_coord_cost (kh:A ring)) +
              erh_width_coord_cost kh` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC ERH_CLOCK_BITS_EXPANSION_C_WIDTH THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `exp(&(8 * B))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[erh_clock_bits_expansion_sgn] THEN COND_CASES_TAC THEN
    REWRITE_TAC[int_neg_th; int_pow_th; int_of_num_th; REAL_ABS_NEG;
                REAL_ABS_POW; REAL_ABS_NUM] THEN
    MATCH_MP_TAC REAL_LE_TRANS THENL
     [EXISTS_TAC `exp(&t)`; EXISTS_TAC `exp(&(t - 8 * B))`] THEN
    REWRITE_TAC[ERH_CLOCK_BITS_EXPANSION_POW2_LE; REAL_EXP_MONO_LE;
                REAL_OF_NUM_LE] THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC])]);;
