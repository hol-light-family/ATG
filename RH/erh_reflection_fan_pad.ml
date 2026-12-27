(* ========================================================================= *)
(* A finite padding group for the integer split, for a general number field  *)
(* K: bounded-width pads with a small-loss alphabet, and their existence for *)
(* all large Q. General version of RH/rh_reflection_fan_pad.ml (K = Q        *)
(* there).                                                                   *)
(*                                                                           *)
(*   erh_fan_pad k Q h G H red rep tag     the pads                          *)
(*   ERH_FAN_PADS_EXIST                    pads exist for all large Q        *)
(*                                                                           *)
(* Encoding (k:A ring, its ring of integers ring_of_integers k, and the      *)
(* width bound erh_width_le (ring_of_integers k), which includes the         *)
(* membership in ring_of_integers k, as in                                   *)
(* RH/erh_reflection_fan_splitting.ml).                                      *)
(* - A pad has two alphabets: the finite abelian group G and the finite set  *)
(*   H. The file that uses the pads (RH/erh_reflection_fan_binary.ml) puts   *)
(*   views and shares on them, which have idx-coded data                     *)
(*   (RH/rh_label_shares.ml), so G is an abelian group G:idx group with      *)
(*   finite carrier and H a finite set H:idx->bool.                          *)
(* - The data red, rep and tag are functions red:A->idx, rep:idx->A,         *)
(*   tag:A->idx. The predicate erh_fan_pad k Q h G H red rep tag is: G       *)
(*   abelian with finite carrier, H finite, red a group homomorphism from    *)
(*   the additive group ring_additive_group (ring_of_integers k)             *)
(*   (Library/ring_groups.ml) to G, tag maps ring_of_integers k into H (that *)
(*   rep g is in ring_of_integers k is part of its width bound), then the    *)
(*   conditions: red (rep g) = g, tag is injective on the differences        *)
(*   x - rep g, the bounds for log (CARD (group_carrier G)) and              *)
(*   log (CARD H), and the width bounds for rep g and for x - rep g, for     *)
(*   elements g, g' of the carrier of G (x and y in ring_of_integers k by    *)
(*   their width hypotheses). The difference x - rep g is                    *)
(*   ring_sub (ring_of_integers k) x (rep g) (equal to ring_sub k,           *)
(*   RING_OF_INTEGERS).                                                      *)
(* - The cardinalities CARD (group_carrier G) and CARD H are both at least   *)
(*   1, so that log is taken at positive arguments; the logarithm of Q is    *)
(*   lib_rlog Q (Q is any real).                                             *)
(* - ERH_FAN_PADS_EXIST has an existential pad, for k with number_field k.   *)
(* - The coordinates are those of RH/erh_primes_digit_coord.ml: the          *)
(*   integral basis erh_integral_basis k indexed by the i < d, d = [K:Q],    *)
(*   the integer coordinates erh_integral_coord k and the transfer cost      *)
(*   erh_width_coord_cost k. The pad of the proof: G is a copy on the idx    *)
(*   set ixnums (L EXP d) (ISOMORPHIC_COPY_OF_GROUP) of the product group of *)
(*   d copies of integer_mod_group L; red x is the copy of the coordinates   *)
(*   of x reduced mod L, rep g has the coordinates of the preimage of g, in  *)
(*   0 .. L - 1, tag x is the idx code ixfun of the coordinates reduced mod  *)
(*   M and H is the idx product ixpi of the residues mod M. The lengths L    *)
(*   and M come from ERH_FAN_PAD_LENGTHS (stated for the d coordinates); the *)
(*   other internal lemmas are ERH_FAN_PAD_REPR, _COORD_INJ, _INT_EQ,        *)
(*   _RED_HOM and ERH_FAN_PAD_CONSTRUCT (the pad from the lengths). The      *)
(*   proofs use RH_FAN_PAD_NAT_NEAR, _POW_GE, _LOG_L, _INT_SEG_CARD of       *)
(*   RH/rh_reflection_fan_pad.ml, which do not depend on K.                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Tensor/tr_basic.ml";;
needs "Tensor/lib_real_log.ml";;
needs "RH/erh_primes_digit_width.ml";;
needs "RH/erh_primes_digit_coord.ml";;
needs "RH/rh_reflection_fan_pad.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Bounded width pads.                                                       *)
(* ------------------------------------------------------------------------- *)

let erh_fan_pad = new_definition
 `erh_fan_pad (k:A ring) (Q:real) (h:real) (G:idx group) (H:idx->bool)
              (red:A->idx) (rep:idx->A) (tag:A->idx) <=>
        abelian_group G /\ FINITE (group_carrier G) /\ FINITE H /\
        group_homomorphism (ring_additive_group (ring_of_integers k),G) red /\
        (!x. x IN ring_carrier(ring_of_integers k) ==> tag x IN H) /\
        (!g. g IN group_carrier G ==> red (rep g) = g) /\
        (!x y g g'.
            erh_width_le (ring_of_integers k) x h /\
            erh_width_le (ring_of_integers k) y h /\
            g IN group_carrier G /\ g' IN group_carrier G /\
            tag (ring_sub (ring_of_integers k) x (rep g)) =
            tag (ring_sub (ring_of_integers k) y (rep g'))
            ==> ring_sub (ring_of_integers k) x (rep g) =
                ring_sub (ring_of_integers k) y (rep g')) /\
        log(&(CARD (group_carrier G))) <= Q pow 6 /\
        log(&(CARD H)) <= log(&(CARD (group_carrier G))) + &1 / Q pow 496 /\
        (!g. g IN group_carrier G
             ==> erh_width_le (ring_of_integers k) (rep g)
                   (h + &1000 * lib_rlog Q)) /\
        (!x g. erh_width_le (ring_of_integers k) x h /\ g IN group_carrier G
               ==> erh_width_le (ring_of_integers k)
                     (ring_sub (ring_of_integers k) x (rep g))
                     (h + &1000 * lib_rlog Q))`;;

(* ------------------------------------------------------------------------- *)
(* Internal: the lengths L and M of the two alphabets.                       *)
(* ------------------------------------------------------------------------- *)

let ERH_FAN_PAD_LENGTHS = prove
 (`!Q h c (d:num).
        &1000 <= Q /\ &0 < c /\ c <= log Q /\ &0 <= h /\ h <= Q pow 4 /\
        &d <= Q
        ==> ?L M. 0 < L /\ 0 < M /\ &L + &2 * exp(h + c) <= &M /\
                  &d * log(&L) <= Q pow 6 /\
                  &d * log(&M) <= &d * log(&L) + &1 / Q pow 496 /\
                  log(&L) + c + log(&2) <= h + &1000 * log Q`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = exp(h + c)` THEN
  SUBGOAL_THEN `&1 <= t` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_LE_X];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1000 <= Q pow 497 /\ &0 < Q pow 496 /\ &0 < Q pow 497`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_FAN_PAD_POW_GE; REAL_POW_LT; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= t * Q pow 497` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `&3 * t * Q pow 497` RH_FAN_PAD_NAT_NEAR) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `&L + &2 * t` RH_FAN_PAD_NAT_NEAR) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`L:num`; `M:num`] THEN
  SUBGOAL_THEN `&3 <= &L /\ &L <= &M` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `0 < L /\ 0 < M` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`Q:real`; `h + c:real`; `L:num`] RH_FAN_PAD_LOG_L) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `&0 <= log Q /\ log(&2) <= log Q /\ log Q < Q /\
                &0 <= log(&L)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_POS; LOG_MONO_LE_IMP; LOG_LT_X];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* d log L <= Q^6 *)
    SUBGOAL_THEN `&d * log(&L) <= Q * log(&L)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `Q * log(&L) <= Q * (Q pow 4 + &500 * Q)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `Q pow 2 <= Q pow 5 /\ &0 <= Q pow 5 /\
                  Q pow 6 = Q * Q pow 5 /\ Q * Q pow 4 = Q pow 5 /\
                  Q * Q = Q pow 2`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_POW_MONO; REAL_POW_LE; real_pow];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1000 * Q pow 5 <= Q * Q pow 5` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[];
    (* d log M <= d log L + 1/Q^496 *)
    SUBGOAL_THEN `log(&M) - log(&L) <= &1 / Q pow 497` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `(&M - &L) / &L` THEN
      CONJ_TAC THENL
       [MP_TAC(SPEC `(&M - &L) / &L` LOG_LE) THEN ANTS_TAC THENL
         [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `&1 + (&M - &L) / &L = &M / &L` SUBST1_TAC THENL
         [UNDISCH_TAC `&3 <= &L` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
        ASM_SIMP_TAC[LOG_DIV; REAL_ARITH `&3 <= x ==> &0 < x`;
                     REAL_ARITH `&3 <= x /\ x <= y ==> &0 < y`];
        ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= log(&M) - log(&L)` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_SUB_LE; LOG_MONO_LE_IMP];
      ALL_TAC] THEN
    SUBGOAL_THEN `&d * (log(&M) - log(&L)) <= Q * (&1 / Q pow 497)`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
    SUBGOAL_THEN `Q * (&1 / Q pow 497) = &1 / Q pow 496` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Q pow 496` THEN UNDISCH_TAC `&0 < Q` THEN
      CONV_TAC REAL_FIELD;
      REAL_ARITH_TAC];
    (* log L + c + log 2 <= h + 1000 log Q *)
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Internal: integral coordinates, representatives and the reduction.        *)
(* ------------------------------------------------------------------------- *)

let ERH_FAN_PAD_REPR = prove
 (`!(k:A ring) (c:num->int).
        number_field k
        ==> ring_sum k {i | i < extension_degree (subfield_generated k {},k) I}
              (\i. ring_mul k (ring_of_int k (c i)) (erh_integral_basis k i))
            IN ring_carrier(ring_of_integers k) /\
            erh_integral_coord k
              (ring_sum k {i | i < extension_degree (subfield_generated k {},k) I}
                 (\i. ring_mul k (ring_of_int k (c i)) (erh_integral_basis k i))) =
            (\i. if i < extension_degree (subfield_generated k {},k) I then c i
                 else &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `d = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_RING_OF_INTEGERS; RING_SUM; RING_MUL; RING_OF_INT;
      RING_OF_INTEGERS; ERH_INTEGRAL_BASIS; free_basis];
    ALL_TAC] THEN
  MATCH_MP_TAC ERH_INTEGRAL_COORD_UNIQUE THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [SIMP_TAC[GSYM NOT_LT]; ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM]);;

let ERH_FAN_PAD_COORD_INJ = prove
 (`!(k:A ring) u v.
        number_field k /\
        u IN ring_carrier(ring_of_integers k) /\
        v IN ring_carrier(ring_of_integers k) /\
        (!i. i < extension_degree (subfield_generated k {},k) I
             ==> erh_integral_coord k u i = erh_integral_coord k v i)
        ==> u = v`,
  ASM_SMT_TAC[ERH_INTEGRAL_COORD; RING_SUM_EQ]);;

let ERH_FAN_PAD_INT_EQ = prove
 (`!(a:int) b g g' t (L:num) (M:num).
        abs(real_of_int a) <= t /\ abs(real_of_int b) <= t /\
        &0 <= g /\ g < &L /\ &0 <= g' /\ g' < &L /\ &L + &2 * t <= &M /\
        (a - g) rem &M = (b - g') rem &M
        ==> a - g = b - g'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN
  EXISTS_TAC `&M:int` THEN ASM_SMT_TAC[INT_REM_EQ]);;

let ERH_FAN_PAD_RED_HOM = prove
 (`!(k:A ring) L.
        number_field k /\ 0 < L
        ==> group_homomorphism
              (ring_additive_group (ring_of_integers k),
               product_group
                 {i | i < extension_degree (subfield_generated k {},k) I}
                 (\i. integer_mod_group L))
              (\x. RESTRICTION
                     {i | i < extension_degree (subfield_generated k {},k) I}
                     (\i. erh_integral_coord k x i rem &L))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `d = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; PRODUCT_GROUP;
    INTEGER_MOD_GROUP] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CARTESIAN_PRODUCT;
                IN_ELIM_THM] THEN
    ASM_SMT_TAC[RESTRICTION; IN; RESTRICTION_IN_EXTENSIONAL];
    ASM_SMT_TAC[RING_OF_INTEGERS; ERH_INTEGRAL_COORD_ADD; RESTRICTION_EXTENSION;
      RESTRICTION; INT_ADD_REM]]);;

(* ------------------------------------------------------------------------- *)
(* Internal: the pad from the lengths.                                       *)
(* ------------------------------------------------------------------------- *)

let ERH_FAN_PAD_CONSTRUCT = prove
 (`!(k:A ring) Q h L M.
        number_field k /\ 0 < L /\ 0 < M /\
        &L + &2 * exp(h + erh_width_coord_cost k) <= &M /\
        &(extension_degree (subfield_generated k {},k) I) * log(&L) <= Q pow 6 /\
        &(extension_degree (subfield_generated k {},k) I) * log(&M) <=
        &(extension_degree (subfield_generated k {},k) I) * log(&L) +
        &1 / Q pow 496 /\
        log(&L) + erh_width_coord_cost k + log(&2) <= h + &1000 * lib_rlog Q /\
        log(&2) <= &1000 * lib_rlog Q
        ==> ?G H red rep tag. erh_fan_pad k Q h G H red rep tag`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `d = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  ABBREV_TAC `cc = erh_width_coord_cost (k:A ring)` THEN
  ABBREV_TAC `J = {i:num | i < d}` THEN
  SUBGOAL_THEN `FINITE (J:num->bool) /\ CARD J = d /\ (!i. i IN J <=> i < d)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `G0 = product_group (J:num->bool) (\i:num. integer_mod_group L)` THEN
  SUBGOAL_THEN
   `group_carrier (G0:(num->int) group) =
    cartesian_product (J:num->bool) (\i:num. {m:int | &0 <= m /\ m < &L}) /\
    abelian_group G0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G0" THEN
    ASM_SIMP_TAC[PRODUCT_GROUP; INTEGER_MOD_GROUP; ABELIAN_PRODUCT_GROUP;
                 ABELIAN_INTEGER_MOD_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (group_carrier (G0:(num->int) group)) /\
    CARD (group_carrier G0) = L EXP d`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_CARD_CARTESIAN_PRODUCT; RH_FAN_PAD_INT_SEG_CARD;
                 NPRODUCT_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G0:(num->int) group`; `ixnums (L EXP d)`]
                ISOMORPHIC_COPY_OF_GROUP) THEN
  ASM_SIMP_TAC[CARD_EQ_CARD; TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:idx group`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "iso"))) THEN
  SUBGOAL_THEN `abelian_group (G:idx group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ISOMORPHIC_GROUP_ABELIANNESS]; ALL_TAC] THEN
  REMOVE_THEN "iso" MP_TAC THEN
  ASM_REWRITE_TAC[isomorphic_group; group_isomorphism; GROUP_ISOMORPHISMS;
                  IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(num->int)->idx`
   (X_CHOOSE_THEN `finv:idx->num->int`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fv" o CONJUNCT2)))) THEN
  MP_TAC(GEN `g:idx`
   (ISPECL [`k:A ring`; `(finv:idx->num->int) g`] ERH_FAN_PAD_REPR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!g. g IN ixnums (L EXP d)
        ==> erh_width_le (ring_of_integers (k:A ring))
              (ring_sum k J
                (\i. ring_mul k (ring_of_int k ((finv:idx->num->int) g i))
                                (erh_integral_basis k i)))
              (log(&L) + cc)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:idx` THEN
    DISCH_THEN(fun th -> USE_THEN "fv" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    EXPAND_TAC "cc" THEN MATCH_MP_TAC ERH_WIDTH_LE_OF_COORD THEN
    ASM_SIMP_TAC[EXP_LOG; REAL_OF_NUM_LT] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`G:idx group`;
    `ixpi (J:num->bool) (\i:num. IMAGE ixint {m:int | &0 <= m /\ m < &M})`;
    `\x:A. (f:(num->int)->idx)
             (RESTRICTION (J:num->bool)
                (\i. erh_integral_coord (k:A ring) x i rem &L))`;
    `\g:idx. ring_sum (k:A ring) (J:num->bool)
               (\i. ring_mul k (ring_of_int k ((finv:idx->num->int) g i))
                               (erh_integral_basis k i))`;
    `\x:A. ixfun (J:num->bool)
             (\i. ixint (erh_integral_coord (k:A ring) x i rem &M))`] THEN
  ASM_REWRITE_TAC[erh_fan_pad; TR_BASIC_FINITE_IXNUMS] THEN
  REPEAT CONJ_TAC THENL
   [(* FINITE H *)
    ASM_SMT_TAC[TR_BASIC_FINITE_IXPI; RH_FAN_PAD_INT_SEG_CARD];
    (* red is a homomorphism *)
    MP_TAC(SPEC_ALL ERH_FAN_PAD_RED_HOM) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o
      MATCH_MP GROUP_HOMOMORPHISM_COMPOSE o CONJ th)) THEN
    REWRITE_TAC[o_DEF];
    (* tag maps into H *)
    ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; FUN_IN_IMAGE];
    (* red (rep g) = g *)
    X_GEN_TAC `g:idx` THEN
    DISCH_THEN(fun th -> USE_THEN "fv" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    SUBGOAL_THEN
     `RESTRICTION J (\i. (if i < d then (finv:idx->num->int) g i else &0) rem &L) =
      finv g`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RESTRICTION_UNIQUE; INT_REM_LT];
    (* tag is injective on the differences *)
    REPEAT GEN_TAC THEN
    REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 4 DISCH_TAC THEN
    USE_THEN "fv" (fun th -> MAP_EVERY (STRIP_ASSUME_TAC o MATCH_MP th o ASSUME)
      [`(g:idx) IN ixnums (L EXP d)`; `(g':idx) IN ixnums (L EXP d)`]) THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier(ring_of_integers (k:A ring)) /\
                  (y:A) IN ring_carrier(ring_of_integers k)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[erh_width_le]; ALL_TAC] THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; TR_BASIC_IXNUM_INJ; RING_OF_INTEGERS;
                 ERH_INTEGRAL_COORD_SUB] THEN
    DISCH_TAC THEN MATCH_MP_TAC ERH_FAN_PAD_COORD_INJ THEN
    EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[ERH_INTEGRAL_COORD_SUB; REWRITE_RULE[RING_OF_INTEGERS]
      (ISPEC `ring_of_integers (k:A ring)` RING_SUB)] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC ERH_FAN_PAD_INT_EQ THEN
    MAP_EVERY EXISTS_TAC [`exp(h + cc)`; `L:num`; `M:num`] THEN
    ASM_SMT_TAC[ERH_WIDTH_LE_COORD];
    (* log |G| <= Q^6 *)
    ASM_SIMP_TAC[TR_BASIC_CARD_IXNUMS; GSYM REAL_OF_NUM_POW; LOG_POW;
      REAL_OF_NUM_LT];
    (* log |H| <= log |G| + 1/Q^496 *)
    ASM_SIMP_TAC[TR_BASIC_CARD_IXPI; RH_FAN_PAD_INT_SEG_CARD; NPRODUCT_CONST;
      TR_BASIC_CARD_IXNUMS; GSYM REAL_OF_NUM_POW; LOG_POW; REAL_OF_NUM_LT];
    (* the width of rep g *)
    ASM_SMT_TAC[ERH_WIDTH_LE_MONO; LOG_POS];
    (* the width of x - rep g *)
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ERH_WIDTH_LE_MONO THEN
    EXISTS_TAC `max h (log(&L) + cc) + log(&2)` THEN
    ASM_SMT_TAC[ERH_WIDTH_LE_SUB]]);;

(* ------------------------------------------------------------------------- *)
(* Existence of pads for all large Q.                                        *)
(* ------------------------------------------------------------------------- *)

let ERH_FAN_PADS_EXIST = prove
 (`!k:A ring.
        number_field k
        ==> ?C. !Q h. C <= Q /\ &0 <= h /\ h <= Q pow 4
                      ==> ?G H red rep tag. erh_fan_pad k Q h G H red rep tag`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `d = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  ABBREV_TAC `cc = erh_width_coord_cost (k:A ring)` THEN
  SUBGOAL_THEN `&0 < cc` ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_WIDTH_COORD_COST_POS];
    ALL_TAC] THEN
  EXISTS_TAC `max (&1000) (max (exp cc) (&d))` THEN
  REWRITE_TAC[REAL_MAX_LE] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Q /\ cc <= log Q` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_EXP; LOG_MONO_LE_IMP; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Q:real`; `h:real`; `cc:real`; `d:num`] ERH_FAN_PAD_LENGTHS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:num` (X_CHOOSE_THEN `M:num` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC ERH_FAN_PAD_CONSTRUCT THEN
  MAP_EVERY EXISTS_TAC [`L:num`; `M:num`] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS] THEN
  SUBGOAL_THEN `&0 <= log Q /\ log(&2) <= log Q` MP_TAC THENL
   [ASM_SMT_TAC[LOG_MONO_LE_IMP];
    REAL_ARITH_TAC]);;
