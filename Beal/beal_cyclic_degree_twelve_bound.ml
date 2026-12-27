(* ========================================================================= *)
(* The bridge (the files Beal/beal_cyclic_*.ml): the degree-twelve bound.    *)
(* For a primitive sum t, n, q with t cube-full and n, q 4-full and of       *)
(* height at least 60,                                                       *)
(*   .2001 log t <= 4.39 + log(sqrt n + sqrt q) / 3                          *)
(* (BEAL_CYCLIC_DEGREE_TWELVE_VIA_GLOBAL).                                   *)
(*                                                                           *)
(* Notation: as in Beal/beal_cyclic_degree_twelve_local.ml and               *)
(* Beal/beal_cyclic_degree_six_bound.ml; beal_cyclic_degree_twelve_upper n q *)
(* is log 2 + log(sqrt n + sqrt q) / 3; the natural numbers are t, n, q as   *)
(* in the two bounds, the signed integers are xx, yy.                        *)
(*                                                                           *)
(* The statements.                                                           *)
(* - BEAL_CYCLIC_DEGREE_TWELVE_ARCH is stated for complex numbers, the       *)
(*   exponent as &2 / &(beal_cyclic_shape_n beal_cyclic_hex).                *)
(* - BEAL_CYCLIC_DEGREE_TWELVE_ENVELOPE: the envelope r is a finite set of   *)
(*   algebraic numbers.                                                      *)
(* - BEAL_CYCLIC_DEGREE_TWELVE_COST is numerical: 4.3881832... <= 4.39       *)
(*   (margin 1.8e-3), with log 12 + budget(31/8) = 1.903... > 0; logarithms  *)
(*   of 2, 3, 23, 31.                                                        *)
(*                                                                           *)
(* The proofs. BEAL_CYCLIC_DEGREE_TWELVE_COST is proved by BEAL_NUM_TAC of   *)
(* Beal/beal_numerics.ml. Lemmas (prefix BEAL_CYCLIC_DEGREE_TWELVE_BOUND_):  *)
(* _NORM4 (norm z ^ 2 = sqrt n when z^4 = xx and |xx| = n),                  *)
(* _CONCAVE (x + y <= 2 c^(1/3) when x^3 + y^3 = 2 c, by                     *)
(* (x + y)^3 <= 4 (x^3 + y^3)), _ROOTS4 (the roots of z^4 = c form a finite  *)
(* set of at most 4 elements, by BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ROOTS2 of   *)
(* Beal/beal_cyclic_shape.ml for the roots of z^2 = c), _ENV_SET (the        *)
(* set of the envelope with its membership rule), _ENV_ALG, _AVOIDS,         *)
(* _INV_RATIO (two identities used in the proof of                           *)
(* BEAL_CYCLIC_DEGREE_TWELVE_ENVELOPE), _SUM_FEE, _SUM_CAP (the prime sums   *)
(* of fee and cap), _ROT_ALG. The archimedean estimate is applied to the     *)
(* image of each point of the packet.                                        *)
(*                                                                           *)
(* Inputs: BEAL_CYCLIC_BRIDGE (index set {0,1,2,3}),                         *)
(* BEAL_CYCLIC_DEGREE_TWELVE_PACKET_MARKED, _PACKET_UNMARKED,                *)
(* _PACKET_TO_FIN, BEAL_CYCLIC_DEGREE_SIX_INT_EXACT, BEAL_JEXACT_OF_POW,     *)
(* the prime sums, the roots of both shapes; for                             *)
(* BEAL_CYCLIC_DEGREE_TWELVE_ARCH the concavity of t |-> t rpow (1/3) and    *)
(* the parallelogram law.                                                    *)
(* Priority: num (integer, real and complex quantities are annotated).       *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_primitive_sum.ml";;
needs "Beal/beal_cyclic_bounds.ml";;
needs "Beal/beal_cyclic_cover.ml";;
needs "Beal/beal_cyclic_shape.ml";;
needs "Beal/beal_cyclic_jets.ml";;
needs "Beal/beal_cyclic_jets_valuation.ml";;
needs "Beal/beal_cyclic_jets_algebra.ml";;
needs "Beal/beal_cyclic_jets_cast.ml";;
needs "Beal/beal_cyclic_local.ml";;
needs "Beal/beal_cyclic_global.ml";;
needs "Beal/beal_cyclic_prime_sum.ml";;
needs "Beal/beal_cyclic_local_root.ml";;
needs "Beal/beal_cyclic_degree_six_bound.ml";;
needs "Beal/beal_cyclic_degree_twelve_local.ml";;
needs "Beal/beal_numerics.ml";;
needs "Beal/beal_cyclic_bridge.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The local packet at all primes.                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_CYCLIC_DEGREE_TWELVE_SIGNED = prove
 (`!t n q. beal_primitive_sum t n q
           ==> ?(xx:int) (yy:int).
                  num_of_int(abs xx) = n /\ num_of_int(abs yy) = q /\
                  xx - yy = &t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_primitive_sum] THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`&n:int`; `-- &q:int`];
    MAP_EVERY EXISTS_TAC [`&n:int`; `&q:int`];
    MAP_EVERY EXISTS_TAC [`-- &n:int`; `-- &q:int`]] THEN
  ASM_SMT_TAC[]);;

let BEAL_CYCLIC_DEGREE_TWELVE_INPUT_BOUND = prove
 (`!p f (xx:int) n u.
        beal_pabs p f /\ num_of_int(abs xx) = n /\ 0 < n /\
        beal_full 4 n /\ u pow 4 = Cx(real_of_int xx)
        ==> beal_jbound p f u (&0)
                        (-- &2 * beal_cyclic_degree_twelve_e2 p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` BEAL_CYCLIC_DEGREE_TWELVE_ES) THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PABS_PRIME) THEN
  SUBGOAL_THEN
   `beal_vexact p f (Cx(&4)) (&2 * beal_cyclic_degree_twelve_e2 p)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `Cx(&4) = Cx(&2) * Cx(&2)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM CX_MUL] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&2 * e = e + e`; BEAL_VEXACT_MUL;
      BEAL_CYCLIC_DEGREE_TWELVE_VAL_TWO];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `xx:int`; `n:num`]
    BEAL_CYCLIC_DEGREE_SIX_INT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `p divides n` THENL
   [SUBGOAL_THEN `&4 <= &(index p n)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[BEAL_CYCLIC_DEGREE_SIX_BOUND_FULL_LE]; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_JBOUND_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`&(index p n) / &4`;
      `&(index p n) / &4 - &1 - &2 * beal_cyclic_degree_twelve_e2 p`] THEN
    ASM_SIMP_TAC[BEAL_JEXACT_BOUND; BEAL_JEXACT_OF_POW] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `index p n = 0` SUBST_ALL_TAC THENL
     [ASM_SIMP_TAC[INDEX_ZERO]; ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `u:complex`; `&0`;
                  `&2 * beal_cyclic_degree_twelve_e2 p`; `&0`; `4`]
      BEAL_JEXACT_OF_POW) THEN
    ASM_SMT_TAC[BEAL_JBOUND_EXACT; BEAL_JBOUND_INTCAST;
      BEAL_CYCLIC_DEGREE_SIX_BOUND_JEXACT_VAL; BEAL_JEXACT_BOUND]]);;

let BEAL_CYCLIC_DEGREE_TWELVE_PACKET = prove
 (`!p f t n q (xx:int) (yy:int) i u v.
        beal_pabs p f /\
        beal_primitive_sum t n q /\
        beal_full 3 t /\ beal_full 4 n /\ beal_full 4 q /\
        num_of_int(abs xx) = n /\ num_of_int(abs yy) = q /\
        xx - yy = &t /\
        beal_cyclic_shape_root beal_cyclic_square i /\
        u pow 4 = Cx(real_of_int xx) /\ v pow 4 = Cx(real_of_int yy)
        ==> beal_cyclic_degree_twelve_packet p f i u v (&(index p t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PABS_PRIME) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PRIMITIVE_SUM_POS_COPRIME) THEN
  SUBGOAL_THEN
   `beal_jexact p f (u pow 4 - v pow 4) (&(index p t)) (&(index p t) - &1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CX_SUB; BEAL_CYCLIC_DEGREE_SIX_INT_EXACT;
     INT_ABS_NUM; NUM_OF_INT_OF_NUM];
    ALL_TAC] THEN
  ASM_CASES_TAC `p divides t` THENL
   [MATCH_MP_TAC BEAL_CYCLIC_DEGREE_TWELVE_PACKET_MARKED THEN
    ASM_SMT_TAC[BEAL_CYCLIC_DEGREE_SIX_BOUND_FULL_LE; INDEX_ZERO; coprime;
      PRIME_1; BEAL_CYCLIC_DEGREE_SIX_INT_EXACT];
    SUBGOAL_THEN `index p t = 0` SUBST_ALL_TAC THENL
     [ASM_SIMP_TAC[INDEX_ZERO]; ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_CYCLIC_DEGREE_TWELVE_PACKET_UNMARKED;
      BEAL_CYCLIC_DEGREE_SIX_BOUND_JEXACT_VAL;
      BEAL_CYCLIC_DEGREE_TWELVE_INPUT_BOUND]]);;

(* ------------------------------------------------------------------------- *)
(* Archimedean estimate.                                                     *)
(* ------------------------------------------------------------------------- *)

let beal_cyclic_degree_twelve_upper = new_definition
 `beal_cyclic_degree_twelve_upper (n:num) (q:num) =
        log(&2) + log(sqrt(&n) + sqrt(&q)) / &3`;;

let BEAL_CYCLIC_DEGREE_TWELVE_BOUND_NORM4 = prove
 (`!(xx:int) n (z:complex).
        num_of_int(abs xx) = n /\ z pow 4 = Cx(real_of_int xx)
        ==> norm z pow 2 = sqrt(&n)`,
  ASM_SMT_TAC[SQRT_UNIQUE; REAL_LE_POW_2; COMPLEX_NORM_POW;
    COMPLEX_NORM_CX]);;

let BEAL_CYCLIC_DEGREE_TWELVE_BOUND_CONCAVE = prove
 (`!x y c. &0 <= x /\ &0 <= y /\ &0 <= c /\ x pow 3 + y pow 3 = &2 * c
           ==> x + y <= &2 * c rpow (&1 / &3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LE2_REV THEN
  EXISTS_TAC `3` THEN REWRITE_TAC[ARITH_EQ] THEN
  SUBGOAL_THEN
   `&0 <= c rpow (&1 / &3) /\ (c rpow (&1 / &3)) pow 3 = c`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RPOW_POS_LE; RPOW_POW; RPOW_RPOW];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_POW_MUL] THEN
  MP_TAC(SPECL [`x + y:real`; `(x - y) pow 2`] REAL_LE_MUL) THEN
  ASM_SMT_TAC[REAL_LE_POW_2]);;

let BEAL_CYCLIC_DEGREE_TWELVE_ARCH = prove
 (`!n q (xx:int) (yy:int) (i:complex) (u:complex) (v:complex).
        0 < n /\ num_of_int(abs xx) = n /\ num_of_int(abs yy) = q /\
        ~(xx = yy) /\
        beal_cyclic_shape_root beal_cyclic_square i /\
        u pow 4 = Cx(real_of_int xx) /\ v pow 4 = Cx(real_of_int yy)
        ==> log(norm(beal_cyclic_degree_twelve_a i u v) rpow
                  (&2 / &(beal_cyclic_shape_n beal_cyclic_hex)) +
                norm(beal_cyclic_degree_twelve_b u v) rpow
                  (&2 / &(beal_cyclic_shape_n beal_cyclic_hex)))
            <= beal_cyclic_degree_twelve_upper n q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_cyclic_degree_twelve_upper; beal_cyclic_shape_n;
              beal_cyclic_degree_twelve_a; beal_cyclic_degree_twelve_b;
              COMPLEX_NORM_MUL] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP BEAL_CYCLIC_SHAPE_ROOT_NORM) THEN
  REWRITE_TAC[REAL_MUL_LID] THEN
  MP_TAC(SPECL [`xx:int`; `n:num`; `u:complex`]
    BEAL_CYCLIC_DEGREE_TWELVE_BOUND_NORM4) THEN
  MP_TAC(SPECL [`yy:int`; `q:num`; `v:complex`]
    BEAL_CYCLIC_DEGREE_TWELVE_BOUND_NORM4) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `c = sqrt(&n) + sqrt(&q)` THEN
  SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL
   [ASM_SMT_TAC[SQRT_POS_LE; SQRT_POS_LT];
    ALL_TAC] THEN
  ABBREV_TAC `x = norm(u + v:complex) rpow (&2 / &3)` THEN
  ABBREV_TAC `y = norm(u - v:complex) rpow (&2 / &3)` THEN
  SUBGOAL_THEN `&0 <= x /\ &0 < y /\ x pow 3 + y pow 3 = &2 * c`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RPOW_POS_LE; NORM_POS_LE; RPOW_POS_LT; COMPLEX_NORM_NZ;
     COMPLEX_SUB_0; CX_INJ; RPOW_POW; RPOW_RPOW;
       BEAL_CYCLIC_DEGREE_SIX_BOUND_PARALLELOGRAM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_DEGREE_TWELVE_BOUND_CONCAVE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `log(&2 * c rpow (&1 / &3))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[LOG_MUL; RPOW_POS_LT; LOG_RPOW; REAL_OF_NUM_LT; ARITH] THEN
    REAL_ARITH_TAC]);;

let BEAL_CYCLIC_DEGREE_TWELVE_TALL = prove
 (`!t n q. beal_primitive_sum t n q /\ &60 <= beal_log_ht t n q
           ==> &9 + &2 / &3 * log(&2) <=
               beal_cyclic_degree_twelve_upper n q`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_log_ht; beal_cyclic_degree_twelve_upper] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `0 < n /\ 0 < MAX t (MAX n q) /\ MAX t (MAX n q) <= n + q`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_primitive_sum];
    ALL_TAC] THEN
  ABBREV_TAC `c = sqrt(&n) + sqrt(&q)` THEN
  SUBGOAL_THEN `&0 < c /\ &n + &q <= c pow 2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LTE_ADD THEN SIMP_TAC[SQRT_POS_LE; REAL_POS] THEN
      MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT];
      ASM_SMT_TAC[SQRT_POW_2; REAL_LE_MUL; SQRT_POS_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `log(&(MAX t (MAX n q))) <= &2 * log c` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM LOG_POW] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_MESON_TAC[REAL_LE_TRANS; REAL_OF_NUM_ADD; REAL_OF_NUM_LE];
    MP_TAC(SPEC `&2` LOG_POS_LT) THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Finite envelope: the at most eight ratios i (r + 1)/(r - 1), i^2 = -1,    *)
(* r^4 = xx / yy.                                                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ROOTS4 = prove
 (`!c:complex. FINITE {z | z pow 4 = c} /\ CARD {z | z pow 4 = c} <= 4`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `{z | z pow 4 = c} =
    {z | z pow 2 = csqrt c} UNION {z | z pow 2 = --(csqrt c)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN
    X_GEN_TAC `z:complex` THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM CSQRT] THEN
    CONV_TAC COMPLEX_RING;
    ASM_SMT_TAC[FINITE_UNION; BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ROOTS2;
      CARD_UNION_LE]]);;

let BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ENV_SET = prove
 (`!c:complex.
        ?r. FINITE r /\ CARD r <= 8 /\
            !t. t IN r <=>
                ?i z. i pow 2 = --Cx(&1) /\ z pow 4 = c /\
                      t = beal_cyclic_degree_twelve_a i z (Cx(&1)) /
                          beal_cyclic_degree_twelve_b z (Cx(&1))`,
  GEN_TAC THEN
  EXISTS_TAC
   `IMAGE (\x. beal_cyclic_degree_twelve_a (FST x) (SND x) (Cx(&1)) /
               beal_cyclic_degree_twelve_b (SND x) (Cx(&1)))
          ({i | i pow 2 = --Cx(&1)} CROSS {z | z pow 4 = c})` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ROOTS2;
           BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ROOTS4] THEN
  CONJ_TAC THENL
   [TRANS_TAC LE_TRANS `CARD({i | i pow 2 = --Cx(&1)} CROSS {z | z pow 4 =
      (c:complex)})` THEN
    SIMP_TAC[CARD_IMAGE_LE; FINITE_CROSS; CARD_CROSS;
             BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ROOTS2;
             BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ROOTS4] THEN
    GEN_REWRITE_TAC RAND_CONV [ARITH_RULE `8 = 2 * 4`] THEN
    ASM_SIMP_TAC[LE_MULT2; BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ROOTS2;
      BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ROOTS4];
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MESON_TAC[]]);;

let BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ENV_ALG = prove
 (`!c i z. c IN ring_carrier algebraic_numbers /\
           i pow 2 = --Cx(&1) /\ z pow 4 = c
           ==> i IN ring_carrier algebraic_numbers /\
               z IN ring_carrier algebraic_numbers`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PBEAL_M3_ALG_OF_POW THENL
   [EXISTS_TAC `2`; EXISTS_TAC `4`] THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN PBEAL_M3_ALG_TAC);;

let BEAL_CYCLIC_DEGREE_TWELVE_BOUND_AVOIDS = prove
 (`!i z. i pow 2 = --Cx(&1) /\ ~(z pow 4 = Cx(&1))
         ==> ~(beal_cyclic_degree_twelve_a i z (Cx(&1)) /
               beal_cyclic_degree_twelve_b z (Cx(&1)) = Cx(&0)) /\
             ~(beal_cyclic_degree_twelve_a i z (Cx(&1)) /
               beal_cyclic_degree_twelve_b z (Cx(&1)) = Cx(&1)) /\
             ~(beal_cyclic_degree_twelve_a i z (Cx(&1)) /
               beal_cyclic_degree_twelve_b z (Cx(&1)) = --Cx(&1))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cyclic_degree_twelve_a; beal_cyclic_degree_twelve_b] THEN
  CONV_TAC COMPLEX_FIELD);;

let BEAL_CYCLIC_DEGREE_TWELVE_BOUND_INV_RATIO = prove
 (`!i z. i pow 2 = --Cx(&1) /\ ~(z pow 4 = Cx(&1))
         ==> inv(beal_cyclic_degree_twelve_a i z (Cx(&1)) /
                 beal_cyclic_degree_twelve_b z (Cx(&1))) =
             beal_cyclic_degree_twelve_a (--i) (--z) (Cx(&1)) /
             beal_cyclic_degree_twelve_b (--z) (Cx(&1))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cyclic_degree_twelve_a; beal_cyclic_degree_twelve_b] THEN
  CONV_TAC COMPLEX_FIELD);;

let BEAL_CYCLIC_DEGREE_TWELVE_ENVELOPE = prove
 (`!(xx:int) (yy:int) w.
        ~(xx = yy) /\ ~(yy = &0)
        ==> ?r. FINITE r /\ r SUBSET ring_carrier algebraic_numbers /\
                CARD r <= 8 /\
                beal_cyclic_inverse_stable w r /\
                (!t. t IN r
                     ==> ~(t = Cx(&0)) /\ ~(t = Cx(&1)) /\
                         ~(t = --Cx(&1))) /\
                (!i u v.
                     beal_cyclic_shape_root beal_cyclic_square i /\
                     u pow 4 = Cx(real_of_int xx) /\
                     v pow 4 = Cx(real_of_int yy)
                     ==> beal_cyclic_degree_twelve_a i u v /
                         beal_cyclic_degree_twelve_b u v IN r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(Cx(real_of_int xx) / Cx(real_of_int yy)) IN
    ring_carrier algebraic_numbers /\
    ~(Cx(real_of_int xx) / Cx(real_of_int yy) = Cx(&1)) /\
    ~(Cx(real_of_int yy) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
    UNDISCH_TAC `~(xx:int = yy)` THEN UNDISCH_TAC `~(yy:int = &0)` THEN
    REWRITE_TAC[int_eq; GSYM CX_INJ; int_of_num_th] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  X_CHOOSE_THEN `r:complex->bool` STRIP_ASSUME_TAC
   (SPEC `Cx(real_of_int xx) / Cx(real_of_int yy)`
     BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ENV_SET) THEN
  EXISTS_TAC `r:complex->bool` THEN
  ASM_REWRITE_TAC[SUBSET; beal_cyclic_inverse_stable] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `i:complex` (X_CHOOSE_THEN `z:complex`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`Cx(real_of_int xx) / Cx(real_of_int yy)`; `i:complex`;
                  `z:complex`] BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ENV_ALG) THEN
    ASM_REWRITE_TAC[beal_cyclic_degree_twelve_a;
                    beal_cyclic_degree_twelve_b] THEN
    STRIP_TAC THEN PBEAL_M3_ALG_TAC;
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `i:complex` (X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC))
     ASSUME_TAC) THEN
    MP_TAC(SPECL [`Cx(real_of_int xx) / Cx(real_of_int yy)`; `i:complex`;
                  `z:complex`] BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ENV_ALG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_QBAR_HOM_CLAUSES o
      MATCH_MP BEAL_QBAR_ENDO_HOM) THEN
    SUBGOAL_THEN
     `(g:complex->complex) i pow 2 = --Cx(&1) /\
      g z pow 4 = Cx(real_of_int xx) / Cx(real_of_int yy)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ALGEBRAIC_NUMBERS_CLOSED; PBEAL_M3_ALG_INT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:complex->complex)
        (beal_cyclic_degree_twelve_a i z (Cx(&1)) /
         beal_cyclic_degree_twelve_b z (Cx(&1))) =
      beal_cyclic_degree_twelve_a (g i) (g z) (Cx(&1)) /
      beal_cyclic_degree_twelve_b (g z) (Cx(&1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[beal_cyclic_degree_twelve_a;
                  beal_cyclic_degree_twelve_b] THEN
      SUBGOAL_THEN
       `Cx(&1) IN ring_carrier algebraic_numbers /\
        z + Cx(&1) IN ring_carrier algebraic_numbers /\
        z - Cx(&1) IN ring_carrier algebraic_numbers /\
        i * (z + Cx(&1)) IN ring_carrier algebraic_numbers`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN PBEAL_M3_ALG_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THEN DISCH_THEN(K ALL_TAC) THENL
     [ASM_SMT_TAC[];
      MAP_EVERY EXISTS_TAC
       [`--((g:complex->complex) i)`; `--((g:complex->complex) z)`] THEN
      ASM_SIMP_TAC[BEAL_CYCLIC_DEGREE_TWELVE_BOUND_INV_RATIO; COMPLEX_POW_NEG;
        ARITH]];
    ASM_SMT_TAC[BEAL_CYCLIC_DEGREE_TWELVE_BOUND_AVOIDS];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(v = Cx(&0))` ASSUME_TAC THENL
     [ASM_SMT_TAC[COMPLEX_POW_ZERO];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`i:complex`; `u / v:complex`] THEN
    ASM_REWRITE_TAC[COMPLEX_POW_DIV] THEN CONJ_TAC THENL
     [UNDISCH_TAC `beal_cyclic_shape_root beal_cyclic_square i` THEN
      REWRITE_TAC[beal_cyclic_shape_root; beal_cyclic_shape_e] THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[beal_cyclic_degree_twelve_a;
                  beal_cyclic_degree_twelve_b] THEN
      SUBGOAL_THEN
       `i * (u + v) = (i * (u / v + Cx(&1))) * v /\
        u - v = (u / v - Cx(&1)) * v`
       (CONJUNCTS_THEN SUBST1_TAC) THENL
       [UNDISCH_TAC `~(v = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
      ASM_SIMP_TAC[BEAL_CYCLIC_DEGREE_TWELVE_LOCAL_DIV_SCALE]]]);;

let BEAL_CYCLIC_DEGREE_TWELVE_COST = prove
 (`log(&2) + beal_cyclic_shape_delta beal_cyclic_hex +
   max (&0) (log(&12) + beal_cyclic_budget beal_cyclic_degree_twelve_q) +
   (log(&2) + log(&3) / &2)
   <= &439 / &100`,
  REWRITE_TAC[beal_cyclic_shape_delta; beal_cyclic_shape_e;
              beal_cyclic_budget; beal_cyclic_degree_twelve_q] THEN
  BEAL_NUM_TAC);;

(* ------------------------------------------------------------------------- *)
(* The first clause of the bounds of degree twelve.                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_CYCLIC_DEGREE_TWELVE_BOUND_SUM_FEE = prove
 (`beal_cyclic_has_prime_sum beal_cyclic_degree_twelve_fee
                             (log(&2) + log(&3) / &2)`,
  MP_TAC(MATCH_MP BEAL_CYCLIC_HAS_PRIME_SUM_ADD
   (CONJ BEAL_CYCLIC_HAS_PRIME_SUM_TWO
         (SPEC `&2` (MATCH_MP BEAL_CYCLIC_HAS_PRIME_SUM_DIV_CONST
            BEAL_CYCLIC_HAS_PRIME_SUM_THREE)))) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; beal_cyclic_degree_twelve_fee;
              beal_cyclic_degree_twelve_e2; beal_cyclic_degree_twelve_e3]);;

let BEAL_CYCLIC_DEGREE_TWELVE_BOUND_SUM_CAP = prove
 (`beal_cyclic_has_prime_sum beal_cyclic_degree_twelve_cap
                             (&2 / &3 * log(&2))`,
  MP_TAC(SPEC `&2 / &3` (MATCH_MP BEAL_CYCLIC_HAS_PRIME_SUM_CONST_MUL
    BEAL_CYCLIC_HAS_PRIME_SUM_TWO)) THEN
  ASM_SMT_TAC[FUN_EQ_THM; beal_cyclic_degree_twelve_cap;
    beal_cyclic_degree_twelve_e2]);;

let BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ROT_ALG = prove
 (`!i u j. i IN ring_carrier algebraic_numbers /\
           u IN ring_carrier algebraic_numbers
           ==> beal_cyclic_degree_twelve_rot i u j IN
               ring_carrier algebraic_numbers`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cyclic_degree_twelve_rot] THEN
  REPEAT COND_CASES_TAC THEN PBEAL_M3_ALG_TAC);;

let BEAL_CYCLIC_DEGREE_TWELVE_VIA_GLOBAL = prove
 (`!t n q. beal_primitive_sum t n q /\
               beal_full 3 t /\ beal_full 4 n /\ beal_full 4 q /\
               &60 <= beal_log_ht t n q
               ==> &2001 / &10000 * log(&t) <=
                   &439 / &100 + log(sqrt(&n) + sqrt(&q)) / &3`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_DEGREE_TWELVE_SIGNED) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PRIMITIVE_SUM_POS_COPRIME) THEN
  SUBGOAL_THEN `~(xx:int = yy) /\ ~(yy:int = &0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* The fourth roots, a root of each shape, the envelope. *)
  ABBREV_TAC `u = csqrt(csqrt(Cx(real_of_int xx)))` THEN
  ABBREV_TAC `v = csqrt(csqrt(Cx(real_of_int yy)))` THEN
  SUBGOAL_THEN
   `u pow 4 = Cx(real_of_int xx) /\ v pow 4 = Cx(real_of_int yy)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "v"] THEN
    REWRITE_TAC[ARITH_RULE `4 = 2 * 2`; GSYM COMPLEX_POW_POW; CSQRT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `u IN ring_carrier algebraic_numbers /\
    v IN ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_M3_ALG_OF_POW; PBEAL_M3_ALG_INT];
    ALL_TAC] THEN
  X_CHOOSE_THEN `i:complex` STRIP_ASSUME_TAC
   (SPEC `beal_cyclic_square` BEAL_CYCLIC_SHAPE_EXISTS_ROOT) THEN
  X_CHOOSE_THEN `w:complex` STRIP_ASSUME_TAC
   (SPEC `beal_cyclic_hex` BEAL_CYCLIC_SHAPE_EXISTS_ROOT) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_DEGREE_TWELVE_ENVELOPE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:complex->bool` STRIP_ASSUME_TAC) THEN
  (* The points of the packet are algebraic and their ratios are in rr. *)
  SUBGOAL_THEN
   `!j. beal_cyclic_degree_twelve_rot i u j IN
        ring_carrier algebraic_numbers /\
        beal_cyclic_degree_twelve_rot i u j pow 4 = Cx(real_of_int xx)`
  (LABEL_TAC "rot") THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ROT_ALG;
     BEAL_CYCLIC_DEGREE_TWELVE_ROT_POW];
    ALL_TAC] THEN
  (* The two prime sums. *)
  SUBGOAL_THEN
   `beal_cyclic_has_prime_sum
      (\p. beal_cyclic_degree_twelve_rate * &(index p t) -
           beal_cyclic_degree_twelve_fee p)
      (beal_cyclic_degree_twelve_rate * log(&t) -
       (log(&2) + log(&3) / &2))`
  (LABEL_TAC "ps") THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_HAS_PRIME_SUM_FACTORIZATION;
     BEAL_CYCLIC_HAS_PRIME_SUM_CONST_MUL; BEAL_CYCLIC_HAS_PRIME_SUM_SUB;
     BEAL_CYCLIC_DEGREE_TWELVE_BOUND_SUM_FEE];
    ALL_TAC] THEN
  LABEL_TAC "cap" BEAL_CYCLIC_DEGREE_TWELVE_BOUND_SUM_CAP THEN
  (* The global inequality for the four points. *)
  MP_TAC(SPECL
   [`beal_cyclic_hex`; `w:complex`; `rr:complex->bool`; `0..3`;
    `\j:num. beal_cyclic_degree_twelve_a i
               (beal_cyclic_degree_twelve_rot i u j) v`;
    `\j:num. beal_cyclic_degree_twelve_b
               (beal_cyclic_degree_twelve_rot i u j) v`;
    `beal_cyclic_degree_twelve_q`;
    `beal_cyclic_degree_twelve_upper n q`;
    `\p. beal_cyclic_degree_twelve_rate * &(index p t) -
         beal_cyclic_degree_twelve_fee p`;
    `beal_cyclic_degree_twelve_cap`]
    BEAL_CYCLIC_BRIDGE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; NUMSEG_EMPTY; CARD_NUMSEG; IN_NUMSEG;
                  LE_0] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "rot" (STRIP_ASSUME_TAC o SPEC `j:num`) THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[beal_cyclic_degree_twelve_a] THEN PBEAL_M3_ALG_TAC;
        REWRITE_TAC[beal_cyclic_degree_twelve_b] THEN PBEAL_M3_ALG_TAC;
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[beal_cyclic_degree_twelve_q] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPLICATE_TAC 2
     (CONJ_TAC THENL [ASM_SMT_TAC[beal_cyclic_has_prime_sum]; ALL_TAC]) THEN
    CONJ_TAC THENL
     [(* The archimedean estimate at every embedding. *)
      MAP_EVERY X_GEN_TAC [`j:num`; `em:complex->complex`] THEN
      STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_QBAR_HOM_CLAUSES) THEN
      USE_THEN "rot" (STRIP_ASSUME_TAC o SPEC `j:num`) THEN
      ABBREV_TAC `z = beal_cyclic_degree_twelve_rot i u j` THEN
      SUBGOAL_THEN
       `(em:complex->complex) (beal_cyclic_degree_twelve_a i z v) =
        beal_cyclic_degree_twelve_a (em i) (em z) (em v) /\
        em (beal_cyclic_degree_twelve_b z v) =
        beal_cyclic_degree_twelve_b (em z) (em v)`
       (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[beal_cyclic_degree_twelve_a;
                    beal_cyclic_degree_twelve_b] THEN
        SUBGOAL_THEN `z + v IN ring_carrier algebraic_numbers`
        ASSUME_TAC THENL [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC BEAL_CYCLIC_DEGREE_TWELVE_ARCH THEN
      MAP_EVERY EXISTS_TAC [`xx:int`; `yy:int`] THEN
      ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_ROOT_MAP];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [(* The packet at every absolute value above every prime. *)
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(SPEC_ALL BEAL_CYCLIC_DEGREE_TWELVE_PACKET) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP BEAL_CYCLIC_DEGREE_TWELVE_PACKET_TO_FIN) THEN
      DISCH_THEN(X_CHOOSE_THEN `gg:num->real`
       (CONJUNCTS_THEN2 (LABEL_TAC "pt") ASSUME_TAC)) THEN
      EXISTS_TAC
       `\j:num. gg j -
                beal_cyclic_shape_pad_min beal_cyclic_hex p f
                  (beal_cyclic_degree_twelve_a i
                     (beal_cyclic_degree_twelve_rot i u j) v)
                  (beal_cyclic_degree_twelve_b
                     (beal_cyclic_degree_twelve_rot i u j) v)` THEN
      ASM_REWRITE_TAC[REAL_SUB_ADD; ETA_AX] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REMOVE_THEN "pt" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [UNDISCH_TAC `j <= 3` THEN ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[beal_cyclic_degree_twelve_point;
                  beal_cyclic_degree_twelve_good];
      ASM_SMT_TAC[beal_cyclic_has_prime_sum; BEAL_CYCLIC_DEGREE_TWELVE_TALL]];
    USE_THEN "ps" (SUBST1_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [beal_cyclic_has_prime_sum]) THEN
    REWRITE_TAC[beal_cyclic_shape_n; beal_cyclic_degree_twelve_upper;
                beal_cyclic_degree_twelve_rate] THEN
    SUBGOAL_THEN `log(&3 * &(CARD(rr:complex->bool)) / &2) <= log(&12)`
    MP_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      SUBGOAL_THEN `1 <= CARD(rr:complex->bool) /\ CARD rr <= 8` MP_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> 1 <= n`) THEN
        ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
        EXISTS_TAC
         `beal_cyclic_degree_twelve_a i u v /
          beal_cyclic_degree_twelve_b u v` THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC];
      MP_TAC BEAL_CYCLIC_DEGREE_TWELVE_COST THEN REAL_ARITH_TAC]]);;
