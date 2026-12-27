(* ========================================================================= *)
(* GRH for Dirichlet L-functions from ERH: for q <> 0 the Dedekind zeta      *)
(* function of the cyclotomic field K of the q-th roots of unity inside C    *)
(* is, for Re s > 1, a finite product of Euler factors at the primes         *)
(* dividing q times the product of the Dirichlet L-functions of all the      *)
(* characters mod q; and a generic transfer of the critical-line property    *)
(* from an entire function to the factors of such a product.                 *)
(*                                                                           *)
(* It serves ERH_GRH_DIRICHLET_L_CRITICAL_LINE and the forms derived from    *)
(* it, which are proved in RH/grh_main.ml and RH/grh_lfun.ml.                *)
(*                                                                           *)
(* Notation: K is subfield_generated complex_ring applied to the singleton   *)
(* of the root of unity cexp(2 pi ii / q), and X is the set of the Dirichlet *)
(* characters mod q (dirichlet_character q c, 100/dirichlet.ml).             *)
(*                                                                           *)
(*  - ERH_GRH_CHARPROD (generic, any index type): if X is finite, v x has    *)
(*    order dividing f on X, and the power sums of v over X are CARD X or 0  *)
(*    according as f divides j or not, then the product over X of            *)
(*    1 - v(x) y is (1 - y^f)^(CARD X DIV f).                                *)
(*  - ERH_GRH_DIRICHLET_CHARPROD: its instance at v(c) = c(p), p a prime not *)
(*    dividing q, f = order q p.                                             *)
(*  - ERH_GRH_CYCLO_FACTS: K is a number field, it contains the root of      *)
(*    unity, of multiplicative order q there; ERH_GRH_CYCLO_LOCAL: at a      *)
(*    prime p not dividing q, the product over the places of K above p of    *)
(*    1 - N(P)^-s is the product over X of 1 - c(p) p^-s.                    *)
(*  - ERH_GRH_DIRICHLET_EULER: the Euler product of L(s,c) for Re s > 1, as  *)
(*    the limit of the products over the primes p <= n.                      *)
(*  - ERH_GRH_DEDEKIND_EULER_PLACES / _PRIMES: the Euler product of the      *)
(*    Dedekind zeta function over the finite places, and grouped by the      *)
(*    rational primes (family_products, Multivariate/family_sums.ml).        *)
(*  - ERH_GRH_CYCLO_FACTOR: for Re s > 1, zeta_K(s) = E(s) times the product *)
(*    over X of dirichlet_lfunction q c s, E(s) being the product over the   *)
(*    primes p dividing q of the inverse local factors of K above p.         *)
(*  - ERH_GRH_ZERO_TRANSFER (generic, any index type): if g is entire and    *)
(*    its zeros in 0 < Re s < 1 are on Re s = 1/2, X is finite, e is         *)
(*    holomorphic on Re s > 0, each L x is holomorphic on Re s > 0 minus the *)
(*    point 1, and g(s) = e(s) (s - 1) times the product over X of L x s for *)
(*    Re s > 1, then every zero of every L x in 0 < Re s < 1 is on the line. *)
(*  - ERH_GRH_EULER_LOCAL_HOLOMORPHIC: the inverse local factor of a finite  *)
(*    place is holomorphic on Re s > 0.                                      *)
(*                                                                           *)
(* The lemmas ERH_GRH_CHARPROD and ERH_GRH_ZERO_TRANSFER are stated          *)
(* abstractly so that GRH for other families of L-functions (characters of   *)
(* abelian extensions) can reuse them.                                       *)
(*                                                                           *)
(* Overload priority: complex (stated in the preamble).                      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/cyclotomic_subfields.ml";;
needs "RH/erh_hecke_zeta.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Products over a group of characters.                                      *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_CARD_CHARACTERS = prove
 (`!q. 1 <= q ==> CARD {c | dirichlet_character q c} = phi q`,
  SIMP_TAC[CARD_DIRICHLET_CHARACTERS_NZ; ARITH_RULE `1 <= q ==> ~(q = 0)`]);;
let ERH_GRH_POWER_SUMS = prove
 (`!q p j. 1 <= q
           ==> vsum {c | dirichlet_character q c} (\c. c p pow j) =
               if order q p divides j then Cx(&(phi q)) else Cx(&0)`,
  ASM_SMT_TAC[VSUM_EQ; DIRICHLET_CHARACTER_POW;
    DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS; ORDER_DIVIDES]);;

let ERH_GRH_INV_MUL_EQ_1 = prove
 (`!z w. ~(z = Cx(&0)) ==> (inv z * w = Cx(&1) <=> w = z)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN POP_ASSUM MP_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

let ERH_GRH_FIBRE_COUNT = prove
 (`!(X:A->bool) (v:A->complex) f z.
        FINITE X /\ ~(f = 0) /\ (!x. x IN X ==> v x pow f = Cx(&1)) /\
        (!j. vsum X (\x. v x pow j) =
             if f divides j then Cx(&(CARD X)) else Cx(&0)) /\
        z pow f = Cx(&1)
        ==> f * CARD {x | x IN X /\ v x = z} = CARD X`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_POW_ZERO; CX_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum (X:A->bool) (\x. vsum {j | j < f} (\j. (inv z * v x) pow j)) =
    Cx(&f) * Cx(&(CARD {x | x IN X /\ (v:A->complex) x = z}))`
  MP_TAC THENL
   [TRANS_TAC EQ_TRANS
     `vsum (X:A->bool)
        (\x. if (v:A->complex) x = z then Cx(&f) else Cx(&0))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[VSUM_ROOT_UNITY_POWERS; COMPLEX_POW_MUL;
        COMPLEX_POW_INV; COMPLEX_INV_1; COMPLEX_MUL_LID; ERH_GRH_INV_MUL_EQ_1];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`\x:A. (v:A->complex) x = z`; `X:A->bool`;
                             `\x:A. Cx(&f)`] VSUM_RESTRICT_SET)) THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[VSUM_CONST; FINITE_RESTRICT; COMPLEX_CMUL; COMPLEX_MUL_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum (X:A->bool) (\x. vsum {j | j < f} (\j. (inv z * v x) pow j)) =
    Cx(&(CARD X))`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[COMPLEX_POW_MUL; VSUM_COMPLEX_LMUL] THEN
    TRANS_TAC EQ_TRANS
     `vsum {j | j < f}
        (\j. if j = 0 then Cx(&(CARD(X:A->bool))) else Cx(&0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN ASM_SMT_TAC[DIVIDES_0; DIVIDES_LE;
       complex_pow; COMPLEX_MUL_LID; COMPLEX_MUL_RZERO];
      ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VSUM_DELTA; IN_ELIM_THM; LE_1]];
    ALL_TAC] THEN
  ASM_SMT_TAC[CX_MUL; CX_INJ; REAL_OF_NUM_MUL]);;

let ERH_GRH_CHARPROD = prove
 (`!(X:A->bool) (v:A->complex) f y.
        FINITE X /\ ~(f = 0) /\ (!x. x IN X ==> v x pow f = Cx(&1)) /\
        (!j. vsum X (\x. v x pow j) =
             if f divides j then Cx(&(CARD X)) else Cx(&0))
        ==> cproduct X (\x. Cx(&1) - v x * y) =
            (Cx(&1) - y pow f) pow (CARD X DIV f)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `X:A->bool = {}` THENL
   [ASM_SIMP_TAC[CPRODUCT_CLAUSES; CARD_CLAUSES; DIV_0; complex_pow];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(X:A->bool) = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CARD_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z pow f = Cx(&1)
        ==> CARD {x | x IN X /\ (v:A->complex) x = z} = CARD(X:A->bool) DIV f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL ERH_GRH_FIBRE_COUNT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[DIV_MULT];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (v:A->complex) X = {z | z pow f = Cx(&1)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN EQ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(SPEC_ALL ERH_GRH_FIBRE_COUNT) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `{x | x IN X /\ (v:A->complex) x = z} = {}` THENL
     [ASM_REWRITE_TAC[CARD_CLAUSES; MULT_CLAUSES] THEN ASM_MESON_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`v:A->complex`; `\x:A. Cx(&1) - v x * y`; `X:A->bool`]
    CPRODUCT_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `cproduct {z | z pow f = Cx(&1)}
      (\z. (Cx(&1) - z * y) pow (CARD(X:A->bool) DIV f))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[CPRODUCT_CONST; FINITE_RESTRICT];
    ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_IMAGE; CPRODUCT_POW; CPRODUCT_ONE_SUB_ROOTS_UNITY]);;

let ERH_GRH_DIRICHLET_CHARPROD = prove
 (`!q p y. ~(q = 0) /\ prime p /\ ~(p divides q)
           ==> cproduct {c | dirichlet_character q c} (\c. Cx(&1) - c p * y) =
               (Cx(&1) - y pow order q p) pow (phi q DIV order q p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= q` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`{c | dirichlet_character q c}`; `\c:num->complex. c p`;
                 `order q p`; `y:complex`] ERH_GRH_CHARPROD) THEN
  ASM_SIMP_TAC[ERH_GRH_CARD_CHARACTERS; ERH_GRH_POWER_SUMS;
               FINITE_DIRICHLET_CHARACTERS; ORDER_EQ_0] THEN
  ASM_SMT_TAC[DIRICHLET_CHARACTER_POW; DIRICHLET_CHARACTER_CONG; ORDER_WORKS;
    DIRICHLET_CHARACTER_EQ_1; COPRIME_SYM; PRIME_COPRIME_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The cyclotomic field K and its local factors at p not dividing q.         *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_ZETA_ORDER = prove
 (`!N:num. ~(N = 0)
           ==> ring_order complex_ring (cexp(Cx(&2) * Cx pi * ii /
             Cx(&N))) = N`,
  SIMP_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL; RING_ORDER_COMPLEX_ROOT_OF_UNITY]);;

let ERH_GRH_CYCLO_FACTS = prove
 (`!N. ~(N = 0)
       ==> number_field
            (subfield_generated complex_ring
               {cexp(Cx(&2) * Cx pi * ii / Cx(&N))}) /\
           cexp(Cx(&2) * Cx pi * ii / Cx(&N)) IN
           ring_carrier(subfield_generated complex_ring
                          {cexp(Cx(&2) * Cx pi * ii / Cx(&N))}) /\
           ring_order (subfield_generated complex_ring
                          {cexp(Cx(&2) * Cx pi * ii / Cx(&N))})
                      (cexp(Cx(&2) * Cx pi * ii / Cx(&N))) = N /\
           subfield_generated
             (subfield_generated complex_ring
                {cexp(Cx(&2) * Cx pi * ii / Cx(&N))})
             {cexp(Cx(&2) * Cx pi * ii / Cx(&N))} =
           subfield_generated complex_ring
             {cexp(Cx(&2) * Cx pi * ii / Cx(&N))}`,
  ASM_SMT_TAC[ERH_GRH_ZETA_ORDER; SUBFIELD_GENERATED_INC; COMPLEX_RING_CLAUSES;
    RING_ORDER_SUBFIELD_GENERATED;
    SUBFIELD_GENERATED_IDEMPOT; CYCLOTOMIC_SUBFIELD_DEGREE; FIELD_COMPLEX_RING;
    RING_CHAR_COMPLEX_RING]);;

let ERH_GRH_CYCLO_LOCAL = prove
 (`!q p s. ~(q = 0) /\ prime p /\ ~(p divides q)
           ==> cproduct (tr_arith_p_place (subfield_generated complex_ring
                           {cexp(Cx(&2) * Cx pi * ii / Cx(&q))}) p)
                 (\P. Cx(&1) -
                      inv(Cx(&(ideal_norm (ring_of_integers
                            (subfield_generated complex_ring
                               {cexp(Cx(&2) * Cx pi * ii / Cx(&q))})) P))
                          cpow s)) =
               cproduct {c | dirichlet_character q c}
                 (\c. Cx(&1) - c p * inv(Cx(&p) cpow s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `q:num` ERH_GRH_CYCLO_FACTS) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `z = cexp(Cx(&2) * Cx pi * ii / Cx(&q))` THEN
  ABBREV_TAC `K = subfield_generated complex_ring {z}` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_P_PLACE_EQ] THEN
  MP_TAC(ISPECL [`K:complex ring`; `z:complex`; `q:num`; `p:num`; `0`; `q:num`]
    CYCLOTOMIC_FIELD_PRIME_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[EXP; MULT_CLAUSES] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `cproduct {P | prime_ideal (ring_of_integers K) P /\
                  ring_of_num K p IN (P:complex->bool)}
      (\P. Cx(&1) - inv(Cx(&p) cpow s) pow order q p)` THEN
  ASM_SMT_TAC[CPRODUCT_EQ; RING_OF_INTEGERS_IDEAL_NORM_PRIME_Q; CPOW_NUM_EXP;
    COMPLEX_POW_INV; NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q; CPRODUCT_CONST;
    ERH_GRH_DIRICHLET_CHARPROD; ORDER_EQ_0; COPRIME_SYM; PRIME_COPRIME_EQ;
    DIV_MULT]);;

(* ------------------------------------------------------------------------- *)
(* Euler products of L(s,c) and of Dedekind zeta functions.                  *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_EULER_TERM_NORM = prove
 (`!q c p s. dirichlet_character q c /\ prime p /\ &0 < Re s
             ==> norm(c p * inv(Cx(&p) cpow s)) < &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= p /\ &1 < &p` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_GE_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; NORM_CPOW_NUM] THEN
  MP_TAC(ISPECL [`q:num`; `c:num->complex`; `p:num`]
    DIRICHLET_CHARACTER_NORM_LE) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `&0 < inv(&p rpow Re s) /\ inv(&p rpow Re s) < &1`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV; REAL_INV_LT_1; RPOW_MONO_LT; RPOW_0];
    ALL_TAC] THEN
  MP_TAC(ISPEC `(c:num->complex) p` NORM_POS_LE) THEN
  SPEC_TAC(`inv(&p rpow Re s)`,`t:real`) THEN
  SPEC_TAC(`norm((c:num->complex) p)`,`a:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  TRANS_TAC REAL_LET_TRANS `&1 * t` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let ERH_GRH_DIRICHLET_EULER = prove
 (`!q c s. ~(q = 0) /\ dirichlet_character q c /\ &1 < Re s
           ==> ((\n. cproduct {p | prime p /\ p <= n}
                       (\p. inv(Cx(&1) - c p * inv(Cx(&p) cpow s))))
                --> dirichlet_lfunction q c s) sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `\n. (c:num->complex) n / Cx(&n) cpow s`
    EULER_PRODUCT_MULTIPLICATIVE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_MUL th]) THEN
      REWRITE_TAC[CPOW_NUM_MUL; complex_div; COMPLEX_INV_MUL] THEN
      CONV_TAC COMPLEX_RING;
      ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_1; CPOW_1; COMPLEX_DIV_1];
      ASM_SMT_TAC[REAL_SUMMABLE_DIRICHLET_SERIES_BOUND; RPOW_0;
        DIRICHLET_CHARACTER_NORM_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `infsum (from 1) (\n. (c:num->complex) n / Cx(&n) cpow s) =
    dirichlet_lfunction q c s`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INFSUM_UNIQUE THEN MATCH_MP_TAC DIRICHLET_LFUNCTION_SUMS THEN
    ASM_MESON_TAC[DIRICHLET_CHARACTER_PERIODIC];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MATCH_MP_TAC
    (MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] LIM_TRANSFORM_EVENTUALLY) th)) THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `0` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN
  SUBGOAL_THEN
   `(\r. (c:num->complex)(p EXP r) / Cx(&(p EXP r)) cpow s) =
    (\r. (c p * inv(Cx(&p) cpow s)) pow r)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[DIRICHLET_CHARACTER_POW; CPOW_NUM_EXP; complex_div;
     COMPLEX_POW_MUL; COMPLEX_POW_INV];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUMS_GP; ERH_GRH_EULER_TERM_NORM; complex_pow; complex_div;
    COMPLEX_MUL_LID]);;

let ERH_GRH_DEDEKIND_EULER_PLACES = prove
 (`!(k:A ring) s. number_field k /\ &1 < Re s
    ==> ((\P. inv(Cx(&1) -
                  inv(Cx(&(ideal_norm (ring_of_integers k) P)) cpow s)))
         family_products dedekind_zeta k s) (tr_arith_fin_place k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\x:adele. Cx(&1)`;
     `{}:(A->bool)->bool`] ERH_HECKE_L_IS_L) THEN
  ASM_SIMP_TAC[ERH_HECKE_FINITE_ORDER_ONE; FINITE_EMPTY; EMPTY_SUBSET;
    erh_hecke_is_l; NOT_IN_EMPTY; erh_hecke_euler_den; ERH_HECKE_EULER_ONE;
    COMPLEX_MUL_LID; ERH_HECKE_TRIVIAL_L_EQ_DEDEKIND_ZETA]);;

let ERH_GRH_DEDEKIND_EULER_PRIMES = prove
 (`!(k:A ring) s. number_field k /\ &1 < Re s
    ==> ((\p. cproduct (tr_arith_p_place k p)
                (\P. inv(Cx(&1) -
                         inv(Cx(&(ideal_norm (ring_of_integers k) P)) cpow s))))
         family_products dedekind_zeta k s) {p | prime p}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:A ring)`; `tr_arith_fin_place (k:A ring)`;
    `{p | prime p}`;
    `\P. inv(Cx(&1) - inv(Cx(&(ideal_norm (ring_of_integers (k:A ring)) P))
                          cpow s))`;
    `dedekind_zeta (k:A ring) s`] FAMILY_PRODUCTS_FIBRES_FINITE) THEN
  ASM_SIMP_TAC[ERH_GRH_DEDEKIND_EULER_PLACES; IN_ELIM_THM;
    TR_ARITH_FIN_PLACE_RES_PRIME; GSYM tr_arith_p_place] THEN
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_P_PLACE_EQ; NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q]);;

let ERH_GRH_EULER_LOCAL_HOLOMORPHIC = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> (\s. inv(Cx(&1) -
                     inv(Cx(&(ideal_norm (ring_of_integers k) P)) cpow s)))
            holomorphic_on {s | &0 < Re s}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `\x:adele. Cx(&1)`; `P:A->bool`] ERH_HECKE_EULER_DEN_HOLOMORPHIC) THEN
    ASM_REWRITE_TAC[erh_hecke_euler_den; ERH_HECKE_EULER_ONE; COMPLEX_MUL_LID];
    ASM_SMT_TAC[ERH_HECKE_L_DEN_NONZERO; erh_hecke_euler_den;
      ERH_HECKE_EULER_ONE; COMPLEX_MUL_LID; ERH_HECKE_FINITE_ORDER_ONE]]);;

(* ------------------------------------------------------------------------- *)
(* The factorization of zeta_K into Dirichlet L-functions.                   *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_CPRODUCT_SWAP = prove
 (`!f:A->B->complex s t.
        FINITE s /\ FINITE t
        ==> cproduct s (\i. cproduct t (f i)) =
            cproduct t (\j. cproduct s (\i. f i j))`,
  REWRITE_TAC[cproduct] THEN
  MATCH_ACCEPT_TAC(MATCH_MP ITERATE_SWAP MONOIDAL_COMPLEX_MUL));;

let ERH_GRH_FINITE_PRIMES_LE = prove
 (`!n. FINITE {p | prime p /\ p <= n}`,
  REWRITE_TAC[FINITE_ATMOST]);;

let ERH_GRH_CYCLO_FACTOR = prove
 (`!q s. ~(q = 0) /\ &1 < Re s
         ==> dedekind_zeta (subfield_generated complex_ring
                              {cexp(Cx(&2) * Cx pi * ii / Cx(&q))}) s =
             cproduct {p | prime p /\ p divides q}
               (\p. cproduct (tr_arith_p_place (subfield_generated complex_ring
                                {cexp(Cx(&2) * Cx pi * ii / Cx(&q))}) p)
                      (\P. inv(Cx(&1) -
                               inv(Cx(&(ideal_norm (ring_of_integers
                                   (subfield_generated complex_ring
                                     {cexp(Cx(&2) * Cx pi * ii / Cx(&q))})) P))
                                   cpow s)))) *
             cproduct {c | dirichlet_character q c}
               (\c. dirichlet_lfunction q c s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `q:num` ERH_GRH_CYCLO_FACTS) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `z = cexp(Cx(&2) * Cx pi * ii / Cx(&q))` THEN
  ABBREV_TAC `K = subfield_generated complex_ring {z}` THEN STRIP_TAC THEN
  ABBREV_TAC
   `D = \p. cproduct (tr_arith_p_place (K:complex ring) p)
              (\P. inv(Cx(&1) -
                       inv(Cx(&(ideal_norm
                                 (ring_of_integers (K:complex ring)) P))
                           cpow s)))` THEN
  ABBREV_TAC
   `C = \p. cproduct {c | dirichlet_character q c}
              (\c. inv(Cx(&1) - c p * inv(Cx(&p) cpow s)))` THEN
  SUBGOAL_THEN `!p. prime p ==> FINITE(tr_arith_p_place (K:complex ring) p)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_P_PLACE_EQ;
                 NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. prime p /\ ~(p divides q) ==> (D:num->complex) p = C p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MAP_EVERY EXPAND_TAC ["D"; "C"] THEN
    ASM_SIMP_TAC[CPRODUCT_INV; FINITE_DIRICHLET_CHARACTERS] THEN
    AP_TERM_TAC THEN
    MP_TAC(SPEC_ALL ERH_GRH_CYCLO_LOCAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. prime p /\ p divides q ==> (C:num->complex) p = Cx(&1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CPRODUCT_EQ_1; DIRICHLET_CHARACTER_EQ_0; PRIME_COPRIME_EQ;
     COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO; COMPLEX_INV_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. cproduct {p | prime p /\ p <= n} (D:num->complex)) -->
     dedekind_zeta (K:complex ring) s) sequentially`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FAMILY_PRODUCTS_SEQUENTIALLY THEN
    EXISTS_TAC `{p:num | prime p}` THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[ERH_GRH_DEDEKIND_EULER_PRIMES];
      ASM_SMT_TAC[ERH_GRH_FINITE_PRIMES_LE];
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. cproduct {p | prime p /\ p <= n} (C:num->complex)) -->
     cproduct {c | dirichlet_character q c} (\c. dirichlet_lfunction q c s))
    sequentially`
  ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN
    GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ABS_CONV)
     [GEN_ALL(MATCH_MP ERH_GRH_CPRODUCT_SWAP (CONJ
       (SPEC_ALL ERH_GRH_FINITE_PRIMES_LE)
       (SPEC_ALL FINITE_DIRICHLET_CHARACTERS)))] THEN
    MATCH_MP_TAC LIM_CPRODUCT THEN
    ASM_SMT_TAC[FINITE_DIRICHLET_CHARACTERS; ERH_GRH_DIRICHLET_EULER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. q <= n
        ==> cproduct {p | prime p /\ p <= n} (D:num->complex) =
            cproduct {p | prime p /\ p divides q} D *
            cproduct {p | prime p /\ p <= n} (C:num->complex)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `cproduct {p | prime p /\ p <= n}
        (\p. (if p divides q then (D:num->complex) p else Cx(&1)) * C p)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[CPRODUCT_EQ; COMPLEX_MUL_RID; COMPLEX_MUL_LID];
      ALL_TAC] THEN
    SIMP_TAC[CPRODUCT_MUL; ERH_GRH_FINITE_PRIMES_LE] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `cproduct {p | prime p /\ p divides q}
        (\p. if p divides q then (D:num->complex) p else Cx(&1))` THEN
    ASM_SMT_TAC[CPRODUCT_SUPERSET; DIVIDES_LE; CPRODUCT_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
  EXISTS_TAC `\n. cproduct {p | prime p /\ p <= n} (D:num->complex)` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\n. cproduct {p | prime p /\ p divides q} (D:num->complex) *
                  cproduct {p | prime p /\ p <= n} (C:num->complex)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_SEQUENTIALLY];
    MATCH_MP_TAC LIM_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Zero transfer from an entire function to the factors of a product.        *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_ZERO_TRANSFER = prove
 (`!g e (L:A->complex->complex) X.
     g holomorphic_on (:complex) /\
     (!s. &0 < Re s /\ Re s < &1 /\ g s = Cx(&0) ==> Re s = &1 / &2) /\
     FINITE X /\ e holomorphic_on {s | &0 < Re s} /\
     (!x. x IN X ==> L x holomorphic_on ({s | &0 < Re s} DELETE Cx(&1))) /\
     (!s. &1 < Re s ==> g s = e s * (s - Cx(&1)) * cproduct X (\x. L x s))
     ==> !x s. x IN X /\ &0 < Re s /\ Re s < &1 /\ L x s = Cx(&0)
               ==> Re s = &1 / &2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rh") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `open {s | &0 < Re s} /\ convex {s | &0 < Re s} /\
                open {s | &1 < Re s}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_RE_GT; CONVEX_HALFSPACE_RE_GT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN ({s | &0 < Re s} DELETE Cx(&1))
        ==> g w - e w * (w - Cx(&1)) *
                  cproduct X (\x. (L:A->complex->complex) x w) = Cx(&0)`
  (LABEL_TAC "eq") THENL
   [MATCH_MP_TAC ANALYTIC_CONTINUATION THEN
    MAP_EVERY EXISTS_TAC [`{s | &1 < Re s}`; `Cx(&2)`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[OPEN_DELETE];
      ASM_SIMP_TAC[CONNECTED_OPEN_DELETE; CONVEX_CONNECTED; DIMINDEX_2; LE_REFL];
      MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
       [ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET]; ALL_TAC] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
       [ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET];
        ALL_TAC] THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID;
        HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_CPRODUCT];
      ASM_SMT_TAC[RE_CX];
      REWRITE_TAC[IN_DELETE; IN_ELIM_THM; RE_CX; CX_INJ] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC INTERIOR_LIMIT_POINT THEN ASM_SIMP_TAC[INTERIOR_OPEN;
        IN_ELIM_THM; RE_CX] THEN REAL_ARITH_TAC;
      ASM_SMT_TAC[COMPLEX_SUB_REFL]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RE_CX; CPRODUCT_EQ_0; COMPLEX_MUL_RZERO;
    COMPLEX_SUB_RZERO]);;
