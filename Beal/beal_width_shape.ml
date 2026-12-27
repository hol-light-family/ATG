(* ========================================================================= *)
(* The initial leaf of the width step, first part: a projection lemma for    *)
(* finite sets (a random matrix over a finite field maps a large set of      *)
(* vectors almost onto), the residue field at an auxiliary prime, the sizes  *)
(* beal_width_small and beal_width_power of vectors of integers, candidate   *)
(* sets of short vectors, and the shapes (a pre-matrix M and signals sig     *)
(* that realize every word over the residue field after M and reduction)     *)
(* with their bounds.                                                        *)
(* This file has all the definitions, the lemmas on projections, the         *)
(* residue field, the auxiliary prime and the sizes, three projections of    *)
(* beal_width_candidates, the projections of beal_width_shape and            *)
(* beal_width_shape_bounds, and BEAL_WIDTH_SHAPE_WIDTH; the existence chain  *)
(* (BEAL_WIDTH_EXISTS_CANDIDATES, BEAL_WIDTH_CANDIDATES_REPEAT_BLOCK,        *)
(* _INJ_MOD, _ENCODE, BEAL_WIDTH_LIFT_MATRIX, BEAL_WIDTH_EXISTS_SHAPES) is   *)
(* in Beal/beal_width_shape_b.ml.                                            *)
(*                                                                           *)
(*   beal_width_miss s p y          1 on the points that p misses            *)
(*   beal_width_ker t x y           the centered collision kernel            *)
(*   beal_width_res k v : (idx)ring the residue field at v, on codes         *)
(*   beal_width_res_red k v         the reduction to it, with                *)
(*                                  BEAL_WIDTH_RES_RED (a ring homomorphism) *)
(*   beal_width_start k v           the width at the auxiliary prime         *)
(*   beal_width_power k q B x       the mean-square size of x with margin B  *)
(*   beal_width_small k q C x       the coordinate size of x is at most C    *)
(*   beal_width_candidates k v B L W C q d S                                 *)
(*                                  S is a candidate set (S the finite set   *)
(*                                  of the vectors)                          *)
(*   :beal_width_shape              num#(num->num->K)#(idx->num->K), the     *)
(*                                  triple (d,M,sig); validity               *)
(*                                  beal_width_shape k v D q S               *)
(*   beal_width_shape_d S, beal_width_shape_m S, beal_width_shape_sig S      *)
(*                                  the components of S                      *)
(*   beal_width_shape_leaf k v S    the leaf of a shape                      *)
(*   beal_width_shape_bounds k v q S B e C                                   *)
(*                                  the bounds of a shape                    *)
(*   beal_width_words d X           the words of length d over X (X a        *)
(*                                  finite set of idx), a set of codes       *)
(*   beal_width_word d y i          the value of the word y at i             *)
(*   beal_width_word_mk d f         the word with the values f i             *)
(* The theorems: BEAL_WIDTH_EXPECT_KER, _CORRELATE_KER, _MISS_LE,            *)
(* _EXISTS_PROJECTION, _EXISTS_PAIR, _EXPECT_KER_ZERO, _MATRIX_PROJECT       *)
(* (projections); BEAL_WIDTH_RES_FIELD, _RES_FINITE, _RES_CARD,              *)
(* _RES_RED_SURJECTIVE, _RES_RED_EQ_ZERO (the residue field);                *)
(* BEAL_WIDTH_START_POW, _CHOOSE_PRIME, _VANISH_SHORT (the auxiliary         *)
(* prime); BEAL_WIDTH_SMALL_SUB, _POWER_SUB, _SMALL_OF_MS, _POWER_BOUND,     *)
(* _ENLARGE (the sizes); BEAL_WIDTH_SHAPE_LEN, _TARGET, _SUB_DVD,            *)
(* BEAL_WIDTH_SHAPE_WIDTH; BEAL_WIDTH_SHAPE_BOUNDS_MAT, _SIGNAL, _POWER_LE.  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The number field is k:K ring with number_field k; its ring of integers  *)
(*   is ring_of_integers k, written O below; a finite place is               *)
(*   v IN tr_arith_fin_place k (Tensor/tr_arith_place_defs.ml: the nonzero   *)
(*   prime ideals of O, so the prime ideal of v is v itself); the degree     *)
(*   over Q is extension_degree (subfield_generated k {},k) I; the ring      *)
(*   homomorphisms K -> C are complex_embeddings k; the integer D in O is    *)
(*   ring_of_num O D (as in Beal/beal_width_laws.ml).                        *)
(* - THE RESIDUE FIELD IS A RING ON CODES: beal_width_res k v =              *)
(*   beal_ix_ring (quotient_ring O v) (Beal/beal_lib_ix.ml), a ring with     *)
(*   carrier ixnums (CARD ..), and the reduction is                          *)
(*   beal_width_res_red k v x = the code of the coset of x. Reasons: the     *)
(*   residue field enters as data where finite sets are sets of idx: the     *)
(*   alphabet of the leaf beal_width_shape_leaf k v S is the set of the      *)
(*   words over it (alphabets of leaves are sets of idx,                     *)
(*   Beal/beal_packet.ml); the digits of Beal/beal_width_low.ml and of       *)
(*   beal_width_setup_expand; the finite field of beal_segre_saturated and   *)
(*   the value groups of the probes of Beal/beal_width_prefixes.ml,          *)
(*   Beal/beal_width_step.ml, Beal/beal_width_result.ml ((idx)ring). It is   *)
(*   the treatment of the residue ring in                                    *)
(*   Beal/beal_sector_tap_support_mod_o.ml. BEAL_WIDTH_RES_ISO and           *)
(*   BEAL_WIDTH_RES_RED_EQ reduce every question to the ring of cosets.      *)
(* - The functions from {i | i < d} to a finite set X of idx, the words of   *)
(*   length d over X, are the set of codes beal_width_words d X =            *)
(*   ixpi (ixnums d) (\i. X); the value at i < d is beal_width_word d y i    *)
(*   and the word with the values f i is beal_width_word_mk d f (the         *)
(*   constants beal_packet_letter and beal_packet_assign_mk of               *)
(*   Beal/beal_packet.ml are the model). Used for the alphabet of the leaf   *)
(*   here and for the digits in Beal/beal_width_low.ml.                      *)
(* - A vector of q integers is x:num->K, integral for i < q and not          *)
(*   normalized outside (Beal/beal_packet.ml, Beal/beal_width_sphere.ml); a  *)
(*   matrix with d rows and q columns is num->num->A and its product with    *)
(*   the vector x is rmatrix_apply r {i | i < d} {j | j < q} M x; x - y is   *)
(*   \i. ring_sub O (x i) (y i).                                             *)
(* - Expectations are sum / CARD (with 0 / 0 = 0).                           *)
(* - The projection lemmas are stated for finite SETS of arbitrary types X,  *)
(*   Y, I (s:X->bool, t:Y->bool, u:I->bool with FINITE; nonempty is          *)
(*   ~(s = {})); a finite commutative group is G:Y group with                *)
(*   FINITE (group_carrier G) and abelian_group G, written multiplicatively  *)
(*   as all HOL groups (a - b is group_div G a b, a + b is group_mul G a b); *)
(*   a finite field is ff:C ring with field ff and FINITE (ring_carrier      *)
(*   ff), and the vectors of length d over it in BEAL_WIDTH_MATRIX_PROJECT   *)
(*   are rvector ff {i | i < d} (Library/rmatrix.ml: the functions that are  *)
(*   ARB outside i < d), the set in which rmatrix_apply takes its values.    *)
(* - A candidate set is the finite set S of its vectors, pairwise different  *)
(*   on the coordinates i < q (the encoding of a finite set of vectors of    *)
(*   Beal/beal_width_sphere.ml).                                             *)
(* - A shape is a tuple (d,M,sig) with a validity predicate                  *)
(*   (Beal/beal_width_setup.ml stores a shape and builds leaves from it);    *)
(*   sig is a function on the codes of the words of length d over the        *)
(*   residue field.                                                          *)
(* - For all sufficiently large real t is eventually (\t. ...)               *)
(*   at_posinfinity.                                                         *)
(* - log in beal_width_start has the argument CARD of a finite field (at     *)
(*   least 2) for a finite place of a number field; BEAL_WIDTH_START_POW,    *)
(*   _VANISH_SHORT and BEAL_WIDTH_SHAPE_WIDTH have number_field k and        *)
(*   v IN tr_arith_fin_place k. sqrt in BEAL_WIDTH_SMALL_OF_MS has a         *)
(*   nonnegative argument.                                                   *)
(* - BEAL_WIDTH_EXISTS_PAIR has the typing hypotheses p x IN group_carrier G *)
(*   and z IN group_carrier G.                                               *)
(* - BEAL_WIDTH_MATRIX_PROJECT: the injectivity of v is injectivity on the   *)
(*   coordinates j < q; the matrix has its entries in the field for i < d,   *)
(*   j < q.                                                                  *)
(* - BEAL_WIDTH_SMALL_SUB, _POWER_SUB have the integrality of x and y;       *)
(*   BEAL_WIDTH_SMALL_SUB is proved for every ring k.                        *)
(* Further statements: the coding (BEAL_WIDTH_WORD, _WORD_MK,                *)
(* _WORD_WORD_MK, _WORD_EXT, _WORDS_FINITE, _WORDS_CARD, _WORDS_NONEMPTY);   *)
(* BEAL_WIDTH_RES_ISO, _RES_CARRIER, _RES_RED_IN, _RES_RED_EQ; three of the  *)
(* conditions of a candidate set (BEAL_WIDTH_CANDIDATES_INTEGER, _INJ,       *)
(* _SMALL);                                                                  *)
(* BEAL_WIDTH_SHAPE_CLAUSES, _TUPLE, _M_INTEGER, _SIG_INTEGER,               *)
(* BEAL_WIDTH_SHAPE_LEAF_CLAUSES, BEAL_WIDTH_SHAPE_LEAF (the leaf of a shape *)
(* is a leaf).                                                               *)
(* Inputs: Beal/beal_width_sphere.ml (beal_width_ms,                         *)
(* beal_width_sphere_term); Beal/beal_packet.ml (:beal_packet_leaf,          *)
(* beal_packet_is_leaf, beal_packet_leaf_width); Beal/beal_lib_ix.ml         *)
(* (beal_ix_ring, beal_ix_code); through the prelude:                        *)
(* Tensor/tr_arith_place_defs.ml (tr_arith_fin_place), Tensor/tr_basic.ml    *)
(* (ixpi, ixapp, ixfun, ixnums), Library/rmatrix.ml (rmatrix_apply,          *)
(* rvector), Library/ringtheory.ml, Library/grouptheory.ml.                  *)
(* Lemmas of the proofs: BEAL_WIDTH_PROJ_SUM_DELTA, _PROJ_CARD_NZ (sums of   *)
(* deltas, a nonempty finite set), BEAL_WIDTH_PROJ_SUM_LTRANS,               *)
(* _PROJ_SUM_RTRANS (a sum over a finite group is invariant under            *)
(* translation), BEAL_WIDTH_PROJ_GROUP_LEMMA, BEAL_WIDTH_PROJ_APPLY_ADD,     *)
(* _PROJ_APPLY_COLUMN (the action of a sum of matrices and of a matrix with  *)
(* one nonzero column, by components), BEAL_WIDTH_EXPECT_LE (sum / c is      *)
(* monotone), BEAL_WIDTH_SUM_TERM_LE (one term of a sum of nonnegative       *)
(* terms), BEAL_WIDTH_RVECTOR_CARD (the number of the vectors of length d    *)
(* over a finite ring; used in Beal/beal_width_shape_b.ml too).              *)
(* Proofs. BEAL_WIDTH_MATRIX_PROJECT applies BEAL_WIDTH_EXPECT_KER_ZERO to   *)
(* the groups rmatrix_additive_group ff {i | i < d} {j | j < q} and          *)
(* product_group {i | i < d} (\i. ring_additive_group ff), whose carrier is  *)
(* rvector ff {i | i < d}. BEAL_WIDTH_VANISH_SHORT uses the norm of the      *)
(* principal ideal (NUMBER_FIELD_IDEAL_NORM_PRINCIPAL_EMBEDDINGS and         *)
(* IDEAL_NORM_SUBSET_DIVIDES).                                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 75 of the 81 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_width_sphere.ml";;
needs "Beal/beal_packet.ml";;
needs "Beal/beal_lib_ix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Projecting the candidate set.                                             *)
(* ------------------------------------------------------------------------- *)

(* 1 on the points that p misses *)
let beal_width_miss = new_definition
 `beal_width_miss (s:X->bool) (p:X->Y) (y:Y) =
    if y IN IMAGE p s then &0 else &1`;;

(* The centered collision kernel *)
let beal_width_ker = new_definition
 `beal_width_ker (t:Y->bool) (x:Y) (y:Y) =
    (if x = y then &(CARD t) else &0) - &1`;;

let BEAL_WIDTH_PROJ_SUM_DELTA = prove
 (`!(s:A->bool) a b.
        sum s (\x. if a = x then b else &0) = if a IN s then b else &0`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(\x:A. if a = x then b else &0) = (\x. if x = a then b else &0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[]; REWRITE_TAC[SUM_DELTA]]);;

let BEAL_WIDTH_PROJ_CARD_NZ = prove
 (`!(t:A->bool) x. FINITE t /\ x IN t ==> ~(&(CARD t) = &0)`,
  ASM_SMT_TAC[CARD_EQ_0]);;

let BEAL_WIDTH_EXPECT_KER = prove
 (`!(t:Y->bool) x.
        FINITE t /\ x IN t
        ==> sum t (\y. beal_width_ker t x y) / &(CARD t) = &0`,
  ASM_SIMP_TAC[beal_width_ker; SUM_SUB; SUM_CONST; BEAL_WIDTH_PROJ_SUM_DELTA;
    REAL_MUL_RID; REAL_SUB_REFL; real_div; REAL_MUL_LZERO]);;

let BEAL_WIDTH_CORRELATE_KER = prove
 (`!(t:Y->bool) x z.
        FINITE t /\ x IN t /\ z IN t
        ==> sum t (\y. beal_width_ker t x y * beal_width_ker t z y) /
            &(CARD t) =
            beal_width_ker t x z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:Y. beal_width_ker t x y * beal_width_ker t z y =
          (if x = y then (if z = x then &(CARD t) * &(CARD t) else &0)
           else &0) -
          (if x = y then &(CARD t) else &0) -
          (if z = y then &(CARD t) else &0) + &1`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SMT_TAC[beal_width_ker];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_SUB; SUM_CONST; BEAL_WIDTH_PROJ_SUM_DELTA;
    beal_width_ker] THEN
  SUBGOAL_THEN `~(&(CARD(t:Y->bool)) = &0)` MP_TAC THENL
   [ASM_MESON_TAC[BEAL_WIDTH_PROJ_CARD_NZ]; ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [EQ_SYM_EQ] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC REAL_FIELD);;

let BEAL_WIDTH_MISS_LE = prove
 (`!(s:X->bool) (t:Y->bool) p.
        FINITE s /\ ~(s = {}) /\ FINITE t /\ (!x. x IN s ==> p x IN t)
        ==> sum t (\y. beal_width_miss s p y) / &(CARD t) <=
            sum s (\x. sum s (\z. beal_width_ker t (p x) (p z)) / &(CARD s)) /
            &(CARD s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?a:X. a IN s` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(&(CARD(s:X->bool)) = &0) /\ ~(&(CARD(t:Y->bool)) = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_WIDTH_PROJ_CARD_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sum t (\y:Y. sum s (\x:X. beal_width_ker t (p x) y) pow 2) =
    &(CARD t) *
    sum s (\x:X. sum s (\z. beal_width_ker (t:Y->bool) (p x) (p z)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_2; REAL_MUL_SUM] THEN
    MP_TAC(ISPECL
     [`\(y:Y) (x:X). sum s (\z:X. beal_width_ker (t:Y->bool) (p x) y *
                                  beal_width_ker t (p z) y)`;
      `t:Y->bool`; `s:X->bool`] SUM_SWAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\(y:Y) (z:X). beal_width_ker (t:Y->bool) (p (x:X)) y *
                     beal_width_ker t (p z) y`;
      `t:Y->bool`; `s:X->bool`] SUM_SWAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `z:X` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`t:Y->bool`; `(p:X->Y) x`; `(p:X->Y) z`]
      BEAL_WIDTH_CORRELATE_KER) THEN
    ASM_SIMP_TAC[REAL_FIELD
     `~(n = &0) ==> (a / n = b <=> a = n * b)`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:Y. y IN t
          ==> beal_width_miss s (p:X->Y) y <=
              sum s (\x. beal_width_ker t (p x) y) pow 2 / &(CARD s) pow 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:Y` THEN DISCH_TAC THEN REWRITE_TAC[beal_width_miss] THEN
    COND_CASES_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:X. x IN s ==> beal_width_ker t ((p:X->Y) x) y = -- &1`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:X` THEN DISCH_TAC THEN REWRITE_TAC[beal_width_ker] THEN
      COND_CASES_TAC THENL [ASM SET_TAC[]; REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_CONST] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `~(&(CARD(s:X->bool)) = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum t (\y:Y. sum s (\x:X. beal_width_ker t (p x) y) pow 2 /
                 &(CARD s) pow 2) / &(CARD t)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[real_div; REAL_LE_RMUL; REAL_LE_INV_EQ; SUM_LE];
    ASM_REWRITE_TAC[real_div; SUM_RMUL] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `~(&(CARD(s:X->bool)) = &0)` THEN
    UNDISCH_TAC `~(&(CARD(t:Y->bool)) = &0)` THEN CONV_TAC REAL_FIELD]);;

let BEAL_WIDTH_EXISTS_PROJECTION = prove
 (`!(u:I->bool) (s:X->bool) (t:Y->bool) p.
        FINITE u /\ ~(u = {}) /\ FINITE s /\ ~(s = {}) /\ FINITE t /\
        (!i x. i IN u /\ x IN s ==> p i x IN t) /\
        (!x z. x IN s /\ z IN s /\ ~(x = z)
               ==> sum u (\i. beal_width_ker t (p i x) (p i z)) / &(CARD u) =
                   &0)
        ==> ?i. i IN u /\
                sum t (\y. beal_width_miss s (p i) y) / &(CARD t) <=
                &(CARD t) / &(CARD s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~(&(CARD(s:X->bool)) = &0) /\ ~(&(CARD(t:Y->bool)) = &0) /\
    ~(&(CARD(u:I->bool)) = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_PROJ_CARD_NZ]; ALL_TAC] THEN
  REFUTE_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`; REAL_NOT_LE]) THEN
  MP_TAC(ISPECL
   [`\i:I. &(CARD(t:Y->bool)) / &(CARD(s:X->bool))`;
    `\i:I. sum s (\x:X. sum s (\z. beal_width_ker (t:Y->bool)
                                    (p i x) (p i z)) / &(CARD s)) /
           &(CARD s)`;
    `u:I->bool`] SUM_LT_ALL) THEN
  ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_MISS_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CONST] THEN REWRITE_TAC[real_div; SUM_RMUL] THEN
  SUBGOAL_THEN
   `sum u (\i:I. sum s (\x:X. sum s (\z. beal_width_ker (t:Y->bool)
                                           (p i x) (p i z)))) =
    &(CARD s) * &(CARD u) * (&(CARD t) - &1)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`\(i:I) (x:X). sum s (\z:X. beal_width_ker (t:Y->bool)
                                    (p i x) (p i z))`;
      `u:I->bool`; `s:X->bool`] SUM_SWAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `sum s (\x:X. &(CARD(u:I->bool)) * (&(CARD(t:Y->bool)) - &1))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[SUM_CONST]] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\(i:I) (z:X). beal_width_ker (t:Y->bool) (p i (x:X)) (p i z)`;
      `u:I->bool`; `s:X->bool`] SUM_SWAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `sum s (\z:X. if z = x
                   then &(CARD(u:I->bool)) * (&(CARD(t:Y->bool)) - &1)
                   else &0)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[SUM_DELTA]] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `z:X` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[beal_width_ker; SUM_CONST];
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:X`; `z:X`]) THEN
      ASM_SIMP_TAC[REAL_FIELD `~(n = &0) ==> (a / n = &0 <=> a = &0)`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((&(CARD(s:X->bool)) * &(CARD(u:I->bool)) * (&(CARD(t:Y->bool)) - &1)) *
     inv(&(CARD s))) * inv(&(CARD s)) =
    &(CARD u) * &(CARD t) * inv(&(CARD s)) - &(CARD u) * inv(&(CARD s))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(&(CARD(s:X->bool)) = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_INV_EQ]);;

let BEAL_WIDTH_PROJ_SUM_LTRANS = prove
 (`!(G:A group) (f:A->real) z.
        z IN group_carrier G
        ==> sum (group_carrier G) (\y. f (group_mul G z y)) =
            sum (group_carrier G) f`,
  ASM_SMT_TAC[SUM_IMAGE; GROUP_MUL_LCANCEL; LEFT_COSET_AS_IMAGE;
    LEFT_COSET_CARRIER; o_DEF]);;

let BEAL_WIDTH_PROJ_SUM_RTRANS = prove
 (`!(G:A group) (f:A->real) z.
        z IN group_carrier G
        ==> sum (group_carrier G) (\y. f (group_mul G y z)) =
            sum (group_carrier G) f`,
  ASM_SMT_TAC[SUM_IMAGE; GROUP_MUL_RCANCEL; RIGHT_COSET_AS_IMAGE;
    RIGHT_COSET_CARRIER; o_DEF]);;

let BEAL_WIDTH_PROJ_GROUP_LEMMA = prove
 (`!(G:A group) a b y.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
        y IN group_carrier G
        ==> (group_mul G (group_div G a b) y = group_id G <=>
             b = group_mul G a y)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `group_div G (a:A) b = group_inv G y` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `group_div G (a:A) b`; `y:A`]
      (GROUP_RULE
        `!G x y:A. x IN group_carrier G /\ y IN group_carrier G
                   ==> (group_mul G x y = group_id G <=>
                        x = group_inv G y)`)) THEN
    ASM_SIMP_TAC[GROUP_DIV];
    ASM_SIMP_TAC[ABELIAN_GROUP_DIV_EQ; GROUP_INV] THEN
    MP_TAC(ISPECL [`G:A group`; `a:A`; `b:A`; `y:A`]
      (GROUP_RULE
        `!G a b y:A. a IN group_carrier G /\ b IN group_carrier G /\
                     y IN group_carrier G
                     ==> (a = group_mul G b (group_inv G y) <=>
                          b = group_mul G a y)`)) THEN
    ASM_SIMP_TAC[]]);;

let BEAL_WIDTH_EXISTS_PAIR = prove
 (`!(G:Y group) (s:X->bool) p z.
        FINITE (group_carrier G) /\ abelian_group G /\
        (!x. x IN s ==> p x IN group_carrier G) /\
        z IN group_carrier G /\
        sum (group_carrier G) (\y. beal_width_miss s p y) /
        &(CARD(group_carrier G)) < &1 / &2
        ==> ?x y. x IN s /\ y IN s /\ group_div G (p x) (p y) = z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?y:Y. y IN group_carrier G /\
          beal_width_miss s (p:X->Y) (group_mul G z y) +
          beal_width_miss s p y < &1`
  STRIP_ASSUME_TAC THENL
   [REFUTE_THEN(ASSUME_TAC o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`; REAL_NOT_LT]) THEN
    MP_TAC(ISPECL
     [`\y:Y. &1`;
      `\y:Y. beal_width_miss s (p:X->Y) (group_mul G z y) +
             beal_width_miss s p y`;
      `group_carrier (G:Y group)`] SUM_LE) THEN
    ASM_SIMP_TAC[SUM_CONST; SUM_ADD] THEN
    MP_TAC(ISPECL [`G:Y group`; `\y:Y. beal_width_miss s (p:X->Y) y`;
                   `z:Y`] BEAL_WIDTH_PROJ_SUM_LTRANS) THEN
    ASM_SMT_TAC[REAL_LT_LDIV_EQ; CARD_EQ_0];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_width_miss; IN_IMAGE; group_div; GROUP_MUL_ASSOC; GROUP_INV;
    GROUP_MUL_RINV; GROUP_MUL_RID]);;

let BEAL_WIDTH_EXPECT_KER_ZERO = prove
 (`!(H:I group) (G:Y group) f g.
        FINITE (group_carrier H) /\ abelian_group H /\
        FINITE (group_carrier G) /\ abelian_group G /\
        (!i. i IN group_carrier H
             ==> f i IN group_carrier G /\ g i IN group_carrier G) /\
        (!y. y IN group_carrier G
             ==> ?j. j IN group_carrier H /\
                     !i. i IN group_carrier H
                         ==> group_div G (g (group_mul H i j))
                                         (f (group_mul H i j)) =
                             group_mul G (group_div G (g i) (f i)) y)
        ==> sum (group_carrier H)
                (\i. beal_width_ker (group_carrier G) (f i) (g i)) /
            &(CARD(group_carrier H)) = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&(CARD(group_carrier(G:Y group))) = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_PROJ_CARD_NZ; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum (group_carrier H)
        (\i:I. beal_width_ker (group_carrier (G:Y group)) (f i) (g i)) = &0`
   (fun th -> REWRITE_TAC[th; real_div; REAL_MUL_LZERO]) THEN
  SUBGOAL_THEN
   `!y:Y. y IN group_carrier G
          ==> sum (group_carrier H)
                  (\i:I. beal_width_ker (group_carrier G) (f i)
                                        (group_mul G (g i) y)) =
              sum (group_carrier H)
                  (\i. beal_width_ker (group_carrier G) (f i) (g i))`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:Y` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:Y`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:I`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hj"))) THEN
    MP_TAC(ISPECL
     [`H:I group`;
      `\i:I. beal_width_ker (group_carrier (G:Y group)) (f i) (g i)`;
      `j:I`] BEAL_WIDTH_PROJ_SUM_RTRANS) THEN
    ASM_SMT_TAC[SUM_EQ; beal_width_ker; GROUP_MUL; BEAL_WIDTH_PROJ_GROUP_LEMMA;
      GROUP_DIV_EQ_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(CARD(group_carrier(G:Y group))) *
    sum (group_carrier H)
        (\i:I. beal_width_ker (group_carrier G) (f i) (g i)) = &0`
  MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[REAL_ENTIRE]] THEN
  TRANS_TAC EQ_TRANS
   `sum (group_carrier G)
        (\y:Y. sum (group_carrier H)
                   (\i:I. beal_width_ker (group_carrier G) (f i)
                                         (group_mul G (g i) y)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_CONST; SUM_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(y:Y) (i:I). beal_width_ker (group_carrier (G:Y group)) (f i)
                                  (group_mul G (g i) y)`;
    `group_carrier (G:Y group)`; `group_carrier (H:I group)`] SUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`G:Y group`;
    `\y:Y. beal_width_ker (group_carrier (G:Y group)) (f (i:I)) y`;
    `(g:I->Y) i`] BEAL_WIDTH_PROJ_SUM_LTRANS) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`group_carrier (G:Y group)`; `(f:I->Y) i`]
    BEAL_WIDTH_EXPECT_KER) THEN
  ASM_SIMP_TAC[REAL_FIELD `~(n = &0) ==> (a / n = &0 <=> a = &0)`]);;

let BEAL_WIDTH_PROJ_APPLY_ADD = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a b v i.
        FINITE t /\ a IN rmatrix r s t /\ b IN rmatrix r s t /\
        (!j. j IN t ==> v j IN ring_carrier r) /\ i IN s
        ==> rmatrix_apply r s t (rmatrix_add r s t a b) v i =
            ring_add r (rmatrix_apply r s t a v i)
                       (rmatrix_apply r s t b v i)`,
  ASM_SMT_TAC[RMATRIX_APPLY_COMPONENT; RING_SUM_EQ;
    RMATRIX_ADD_COMPONENT; RING_ADD_RDISTRIB; RMATRIX_ENTRY; RING_SUM_ADD;
    RING_MUL]);;

let BEAL_WIDTH_PROJ_APPLY_COLUMN = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (c:K->A) j0 w i.
        i IN s /\ j0 IN t /\ c i IN ring_carrier r /\
        (!j. j IN t ==> w j IN ring_carrier r)
        ==> rmatrix_apply r s t
              (RESTRICTION s (\i. RESTRICTION t
                 (\j. if j = j0 then c i else ring_0 r))) w i =
            ring_mul r (c i) (w j0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) t
      (\j:L. if j = j0 then ring_mul r ((c:K->A) i) (w j0) else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:L` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL]]);;

(* The vectors of length d over ff (rvector) are finite; their number *)
let BEAL_WIDTH_RVECTOR_CARD = prove
 (`!(ff:A ring) (d:num).
        FINITE (ring_carrier ff)
        ==> FINITE (rvector ff {i:num | i < d}) /\
            CARD (rvector ff {i:num | i < d}) = CARD (ring_carrier ff) EXP d`,
  ASM_SMT_TAC[rvector; TR_BASIC_CARD_CARTESIAN_PRODUCT; FINITE_NUMSEG_LT;
    NPRODUCT_CONST; CARD_NUMSEG_LT]);;

(* The vectors of length d over the field are rvector ff {i | i < d} *)
let BEAL_WIDTH_MATRIX_PROJECT = prove
 (`!(s:X->bool) (ff:C ring) (q:num) (d:num) (v:X->num->C).
        FINITE s /\ ~(s = {}) /\ field ff /\ FINITE (ring_carrier ff) /\
        (!x j. x IN s /\ j < q ==> v x j IN ring_carrier ff) /\
        (!x y. x IN s /\ y IN s /\ (!j. j < q ==> v x j = v y j) ==> x = y)
        ==> ?M. (!i j. i < d /\ j < q ==> M i j IN ring_carrier ff) /\
                sum (rvector ff {i | i < d})
                    (\y. beal_width_miss s
                           (\x. rmatrix_apply ff {i | i < d} {j | j < q}
                                              M (v x)) y) /
                &(CARD(rvector ff {i | i < d})) <=
                &(CARD(ring_carrier ff)) pow d / &(CARD s)`,
  REPEAT STRIP_TAC THEN POP_ASSUM(LABEL_TAC "vinj") THEN
  MP_TAC(ISPECL [`ff:C ring`; `d:num`] BEAL_WIDTH_RVECTOR_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE (rmatrix (ff:C ring) {i:num | i < d} {j:num | j < q})`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rmatrix; TR_BASIC_CARD_CARTESIAN_PRODUCT; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rmatrix (ff:C ring) {i:num | i < d} {j:num | j < q}`; `s:X->bool`;
    `rvector (ff:C ring) {i:num | i < d}`;
    `\(M:num->num->C) (x:X).
        rmatrix_apply (ff:C ring) {i:num | i < d} {j:num | j < q} M (v x)`]
   BEAL_WIDTH_EXISTS_PROJECTION) THEN
  ASM_REWRITE_TAC[RMATRIX_APPLY] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`ff:C ring`; `{i:num | i < d}`; `{j:num | j < q}`]
        RMATRIX_0) THEN SET_TAC[];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`rmatrix_additive_group (ff:C ring) {i:num | i < d} {j:num | j < q}`;
      `product_group {i:num | i < d} (\i. ring_additive_group (ff:C ring))`;
      `\(M:num->num->C).
          rmatrix_apply (ff:C ring) {i:num | i < d} {j:num | j < q}
                        M (v (x:X))`;
      `\(M:num->num->C).
          rmatrix_apply (ff:C ring) {i:num | i < d} {j:num | j < q}
                        M (v (z:X))`] BEAL_WIDTH_EXPECT_KER_ZERO) THEN
    ASM_REWRITE_TAC[RMATRIX_ADDITIVE_GROUP; ABELIAN_RMATRIX_ADDITIVE_GROUP;
      group_div; PRODUCT_GROUP; ABELIAN_PRODUCT_GROUP;
      ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP; GSYM rvector;
      RMATRIX_APPLY] THEN DISCH_THEN MATCH_MP_TAC THEN
    REMOVE_THEN "vinj" (fun vinj ->
      SUBGOAL_THEN `?j0:num. j0 < q /\ ~((v:X->num->C) x j0 = v z j0)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[vinj]; ALL_TAC]) THEN
    ABBREV_TAC `c0 = ring_sub ff ((v:X->num->C) z j0) (v x j0)` THEN
    SUBGOAL_THEN `(c0:C) IN ring_carrier ff /\ ~(c0 = ring_0 ff)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_SUB; RING_SUB_EQ_0];
      ALL_TAC] THEN
    X_GEN_TAC `y:num->C` THEN REWRITE_TAC[IN_RVECTOR] THEN STRIP_TAC THEN
    EXISTS_TAC
     `RESTRICTION {i:num | i < d}
        (\i. RESTRICTION {j:num | j < q}
               (\j. if j = j0 then ring_div ff ((y:num->C) i) c0
                    else ring_0 (ff:C ring)))` THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [REWRITE_TAC[RMATRIX_RESTRICTION] THEN ASM_SMT_TAC[RING_0; RING_DIV];
      DISCH_TAC] THEN
    X_GEN_TAC `M:num->num->C` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `!w:num->C.
        (!j. j IN {j:num | j < q} ==> w j IN ring_carrier ff)
        ==> rmatrix_apply ff {i:num | i < d} {j:num | j < q}
              (rmatrix_add ff {i | i < d} {j | j < q} M
                (RESTRICTION {i:num | i < d}
                  (\i. RESTRICTION {j:num | j < q}
                         (\j. if j = j0 then ring_div ff ((y:num->C) i) c0
                              else ring_0 (ff:C ring))))) w i =
            ring_add ff
              (rmatrix_apply ff {i:num | i < d} {j:num | j < q} M w i)
              (ring_mul ff (ring_div ff (y i) c0) (w j0)) /\
            rmatrix_apply ff {i:num | i < d} {j:num | j < q} M w i IN
            ring_carrier ff`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:num->C` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[BEAL_WIDTH_PROJ_APPLY_ADD; FINITE_NUMSEG_LT] THEN
        AP_TERM_TAC THEN
        MATCH_MP_TAC BEAL_WIDTH_PROJ_APPLY_COLUMN THEN
        ASM_SMT_TAC[RING_DIV];
        MP_TAC(ISPECL
         [`ff:C ring`; `{i:num | i < d}`; `{j:num | j < q}`;
          `M:num->num->C`; `w:num->C`] RMATRIX_APPLY) THEN
        ASM_SIMP_TAC[IN_RVECTOR]];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `(v:X->num->C) z`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(v:X->num->C) x`) THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `(y:num->C) i =
      ring_mul ff (ring_div ff (y i) c0)
                  (ring_sub ff ((v:X->num->C) z j0) (v x j0))`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
    THENL
     [ASM_SMT_TAC[ring_div; RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
       RING_MUL_RID];
      ALL_TAC] THEN
    RING_TAC THEN
    ASM_SIMP_TAC[RING_DIV];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num->num->C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `M:num->num->C` THEN ASM_SMT_TAC[RMATRIX_ENTRY; REAL_OF_NUM_POW]);;

(* ------------------------------------------------------------------------- *)
(* The coding of the words of length d over X, X a set of idx.               *)
(* ------------------------------------------------------------------------- *)

(* The words of length d over X as a set of codes *)
let beal_width_words = new_definition
 `beal_width_words (d:num) (X:idx->bool) = ixpi (ixnums d) (\i:idx. X)`;;

(* The value of the word y at i *)
let beal_width_word = new_definition
 `beal_width_word (d:num) (y:idx) (i:num) = ixapp (ixnums d) y (Ixn i)`;;

(* The word with the values f i *)
let beal_width_word_mk = new_definition
 `beal_width_word_mk (d:num) (f:num->idx) =
    ixfun (ixnums d) (\c. f (@i. c = Ixn i))`;;

(* The values of a word lie in X *)
let BEAL_WIDTH_WORD = prove
 (`!(d:num) X y (i:num).
        y IN beal_width_words d X /\ i < d ==> beal_width_word d y i IN X`,
  ASM_SMT_TAC[beal_width_word; TR_BASIC_IXAPP_IN_IXPI; beal_width_words;
    TR_BASIC_FINITE_IXNUMS; TR_BASIC_IN_IXNUMS]);;

(* The typing of a word given by its values *)
let BEAL_WIDTH_WORD_MK = prove
 (`!(d:num) X f.
        (!i. i < d ==> f i IN X)
        ==> beal_width_word_mk d f IN beal_width_words d X`,
  ASM_SMT_TAC[beal_width_word_mk; beal_width_words; TR_BASIC_IXFUN_IN_IXPI;
    TR_BASIC_FINITE_IXNUMS; TR_BASIC_IN_IXNUMS]);;

(* The values of a word given by its values *)
let BEAL_WIDTH_WORD_WORD_MK = prove
 (`!(d:num) f (i:num).
        i < d ==> beal_width_word d (beal_width_word_mk d f) i = f i`,
  ASM_SMT_TAC[beal_width_word; beal_width_word_mk; TR_BASIC_IXAPP_IXFUN;
    TR_BASIC_FINITE_IXNUMS; TR_BASIC_IN_IXNUMS]);;

(* Words with the same values are equal *)
let BEAL_WIDTH_WORD_EXT = prove
 (`!(d:num) X x y.
        x IN beal_width_words d X /\ y IN beal_width_words d X /\
        (!i. i < d ==> beal_width_word d x i = beal_width_word d y i)
        ==> x = y`,
  ASM_SMT_TAC[beal_width_words; beal_width_word; TR_BASIC_IXPI_EXT;
    TR_BASIC_FINITE_IXNUMS; TR_BASIC_IN_IXNUMS]);;

let BEAL_WIDTH_WORDS_FINITE = prove
 (`!(d:num) X. FINITE X ==> FINITE (beal_width_words d X)`,
  ASM_SMT_TAC[beal_width_words; TR_BASIC_FINITE_IXPI; TR_BASIC_FINITE_IXNUMS]);;

let BEAL_WIDTH_WORDS_CARD = prove
 (`!(d:num) X. FINITE X ==> CARD (beal_width_words d X) = CARD X EXP d`,
  ASM_SMT_TAC[beal_width_words; TR_BASIC_CARD_IXPI; TR_BASIC_FINITE_IXNUMS;
    NPRODUCT_CONST; TR_BASIC_CARD_IXNUMS]);;

let BEAL_WIDTH_WORDS_NONEMPTY = prove
 (`!(d:num) X. ~(X = {}) ==> ~(beal_width_words d X = {})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:idx`) THEN
  EXISTS_TAC `beal_width_word_mk d (\i:num. (a:idx))` THEN
  MATCH_MP_TAC BEAL_WIDTH_WORD_MK THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary prime: the residue field of a finite place, on codes.           *)
(* ------------------------------------------------------------------------- *)

(* The residue field at v, on codes *)
let beal_width_res = new_definition
 `beal_width_res (k:K ring) (v:K->bool) =
    beal_ix_ring (quotient_ring (ring_of_integers k) v)`;;

(* The reduction to the residue field: the code of the coset *)
let beal_width_res_red = new_definition
 `beal_width_res_red (k:K ring) (v:K->bool) (x:K) =
    beal_ix_code (ring_carrier (quotient_ring (ring_of_integers k) v))
                 (ring_coset (ring_of_integers k) v x)`;;

(* The code of the cosets is a ring isomorphism onto the copy *)
let BEAL_WIDTH_RES_ISO = prove
 (`!(k:K ring) v.
        number_field k /\ v IN tr_arith_fin_place k
        ==> ring_isomorphism
              (quotient_ring (ring_of_integers k) v,beal_width_res k v)
              (beal_ix_code
                 (ring_carrier (quotient_ring (ring_of_integers k) v)))`,
  ASM_SMT_TAC[beal_width_res; BEAL_IX_RING;
    TR_ARITH_FIN_PLACE_FINITE_QUOTIENT]);;

let BEAL_WIDTH_RES_CARRIER = prove
 (`!(k:K ring) v.
        number_field k /\ v IN tr_arith_fin_place k
        ==> ring_carrier (beal_width_res k v) =
            ixnums (CARD (ring_carrier
                            (quotient_ring (ring_of_integers k) v)))`,
  ASM_SMT_TAC[beal_width_res; BEAL_IX_RING_CARRIER;
    TR_ARITH_FIN_PLACE_FINITE_QUOTIENT]);;

let BEAL_WIDTH_RES_FIELD = prove
 (`!(k:K ring) v.
        number_field k /\ v IN tr_arith_fin_place k
        ==> field (beal_width_res k v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`quotient_ring (ring_of_integers (k:K ring)) v`;
                 `beal_width_res (k:K ring) v`] ISOMORPHIC_RING_FIELDNESS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[isomorphic_ring] THEN ASM_MESON_TAC[BEAL_WIDTH_RES_ISO];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_IMP_FIELD THEN
  ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_FINITE_QUOTIENT] THEN
  UNDISCH_TAC `(v:K->bool) IN tr_arith_fin_place k` THEN
  REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_QUOTIENT_RING; PRIME_IMP_RING_IDEAL]);;

let BEAL_WIDTH_RES_FINITE = prove
 (`!(k:K ring) v.
        number_field k /\ v IN tr_arith_fin_place k
        ==> FINITE (ring_carrier (beal_width_res k v))`,
  SIMP_TAC[BEAL_WIDTH_RES_CARRIER; TR_BASIC_FINITE_IXNUMS]);;

let BEAL_WIDTH_RES_CARD = prove
 (`!(k:K ring) v.
        number_field k /\ v IN tr_arith_fin_place k
        ==> CARD (ring_carrier (beal_width_res k v)) =
            ideal_norm (ring_of_integers k) v`,
  SIMP_TAC[BEAL_WIDTH_RES_CARRIER; TR_BASIC_CARD_IXNUMS; ideal_norm]);;

(* The reduction is a ring homomorphism *)
let BEAL_WIDTH_RES_RED = prove
 (`!(k:K ring) v.
        number_field k /\ v IN tr_arith_fin_place k
        ==> ring_homomorphism (ring_of_integers k,beal_width_res k v)
                              (beal_width_res_red k v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_width_res_red (k:K ring) v =
    beal_ix_code (ring_carrier (quotient_ring (ring_of_integers k) v)) o
    ring_coset (ring_of_integers k) v`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; beal_width_res_red]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `quotient_ring (ring_of_integers (k:K ring)) v` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN
    MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
    UNDISCH_TAC `(v:K->bool) IN tr_arith_fin_place k` THEN
    SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM];
    ASM_SMT_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM; BEAL_WIDTH_RES_ISO]]);;

(* The typing of the map *)
let BEAL_WIDTH_RES_RED_IN = prove
 (`!(k:K ring) v x.
        number_field k /\ v IN tr_arith_fin_place k /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_width_res_red k v x IN ring_carrier (beal_width_res k v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RES_RED) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let BEAL_WIDTH_RES_RED_SURJECTIVE = prove
 (`!(k:K ring) v y.
        number_field k /\ v IN tr_arith_fin_place k /\
        y IN ring_carrier (beal_width_res k v)
        ==> ?x. x IN ring_carrier (ring_of_integers k) /\
                beal_width_res_red k v x = y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_width_res_red] THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers (k:K ring)) v` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
    UNDISCH_TAC `(v:K->bool) IN tr_arith_fin_place k` THEN
    SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RES_ISO) THEN
  ASM_REWRITE_TAC[RING_ISOMORPHISM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPEC `y:idx` o GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y:K->bool`
    (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [MATCH_MP (CONJUNCT1 QUOTIENT_RING) th]) THEN
  ASM_SMT_TAC[]);;

(* The code is injective on the cosets: two integers have the same residue   *)
(* iff their difference lies in the prime                                    *)
let BEAL_WIDTH_RES_RED_EQ = prove
 (`!(k:K ring) v x y.
        number_field k /\ v IN tr_arith_fin_place k /\
        x IN ring_carrier (ring_of_integers k) /\
        y IN ring_carrier (ring_of_integers k)
        ==> (beal_width_res_red k v x = beal_width_res_red k v y <=>
             ring_sub (ring_of_integers k) x y IN v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_width_res_red] THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers (k:K ring)) v` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
    UNDISCH_TAC `(v:K->bool) IN tr_arith_fin_place k` THEN
    SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_carrier (quotient_ring (ring_of_integers (k:K ring)) v)`;
    `ring_coset (ring_of_integers (k:K ring)) v x`;
    `ring_coset (ring_of_integers (k:K ring)) v y`] BEAL_IX_CODE_INJ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_FINITE_QUOTIENT; QUOTIENT_RING;
      IN_ELIM_THM] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_COSET_EQ THEN ASM_REWRITE_TAC[]);;

let BEAL_WIDTH_RES_RED_EQ_ZERO = prove
 (`!(k:K ring) v x.
        number_field k /\ v IN tr_arith_fin_place k /\
        x IN ring_carrier (ring_of_integers k)
        ==> (beal_width_res_red k v x = ring_0 (beal_width_res k v) <=>
             x IN v)`,
  ASM_SMT_TAC[BEAL_WIDTH_RES_RED; ring_homomorphism; BEAL_WIDTH_RES_RED_EQ;
    RING_0; RING_SUB_RZERO]);;

(* The width at the auxiliary prime *)
let beal_width_start = new_definition
 `beal_width_start (k:K ring) (v:K->bool) =
    log(&(CARD(ring_carrier(beal_width_res k v)))) /
    (&2 * &(extension_degree (subfield_generated k {},k) I))`;;

let BEAL_WIDTH_START_POW = prove
 (`!(k:K ring) v.
        number_field k /\ v IN tr_arith_fin_place k
        ==> exp(beal_width_start k v) pow
            (2 * extension_degree (subfield_generated k {},k) I) =
            &(CARD(ring_carrier(beal_width_res k v)))`,
  ASM_SMT_TAC[REAL_EXP_N; beal_width_start; NUMBER_FIELD_DEGREE_POS;
    CARD_EQ_0; BEAL_WIDTH_RES_FINITE; RING_CARRIER_NONEMPTY;
    REAL_OF_NUM_MUL; EXP_LOG; REAL_DIV_LMUL]);;

let BEAL_WIDTH_CHOOSE_PRIME = prove
 (`!(k:K ring) (D:num) (P:real->bool).
        number_field k /\ 0 < D /\ eventually P at_posinfinity
        ==> ?v. v IN tr_arith_fin_place k /\
                ~(ring_of_num (ring_of_integers k) D IN v) /\
                P (exp (beal_width_start k v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `b:real`))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_DEGREE_POS) THEN
  ABBREV_TAC `n = extension_degree (subfield_generated (k:K ring) {},k) I` THEN
  X_CHOOSE_TAC `N:num` (SPEC `abs b pow (2 * n)` REAL_ARCH_SIMPLE) THEN
  X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC (SPEC `D + N:num` EUCLID) THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`] TR_ARITH_P_PLACES_NONEMPTY) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; TR_ARITH_MEM_P_PLACES] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:K->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `v:K->bool` THEN ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_NAT_CAST_MEM; DIVIDES_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_START_POW) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_RES_CARD; TR_ARITH_FIN_PLACE_ABS_NORM_EQ] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`2 * n`; `exp(beal_width_start (k:K ring) v)`; `b:real`]
    REAL_POW_LT2) THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LE; MULT_EQ_0; ARITH_EQ; NOT_IMP] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `1`; `tr_arith_fin_place_f (k:K ring) v`] LE_EXP) THEN
  ASM_SMT_TAC[REAL_EXP_POS_LT; TR_ARITH_FIN_PLACE_F_POS]);;

let BEAL_WIDTH_VANISH_SHORT = prove
 (`!(k:K ring) v x r.
        number_field k /\ v IN tr_arith_fin_place k /\
        x IN ring_carrier (ring_of_integers k) /\
        beal_width_res_red k v x = ring_0 (beal_width_res k v) /\
        (!sg. sg IN complex_embeddings k ==> norm(sg x) <= r) /\
        r < exp(beal_width_start k v) pow 2
        ==> x = ring_0 k`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers (k:K ring)) v` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
    UNDISCH_TAC `(v:K->bool) IN tr_arith_fin_place k` THEN
    SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `x:K`]
    NUMBER_FIELD_IDEAL_NORM_PRINCIPAL_EMBEDDINGS) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC `J = ideal_generated (ring_of_integers (k:K ring)) {x}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers (k:K ring)) J /\ J SUBSET v /\ (x:K) IN J`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_MINIMAL;
     IDEAL_GENERATED_INC_GEN; BEAL_WIDTH_RES_RED_EQ_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (ring_of_integers (k:K ring)) J))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_FINITE_QUOTIENT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:K ring)`; `J:K->bool`; `v:K->bool`]
    IDEAL_NORM_SUBSET_DIVIDES) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP IDEAL_NORM_POS) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(ARITH_RULE
   `c < b ==> 1 <= c ==> ~(b <= c \/ c = 0)`) THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_LT] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HAS_SIZE] o
    MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_DEGREE_POS) THEN
  TRANS_TAC REAL_LET_TRANS
   `r pow (extension_degree (subfield_generated (k:K ring) {},k) I)` THEN
  ASM_SMT_TAC[PRODUCT_LE; NORM_POS_LE; PRODUCT_CONST;
    BEAL_WIDTH_RES_CARD; BEAL_WIDTH_START_POW; REAL_POW_POW;
    REAL_POW_LT2; COMPLEX_EMBEDDINGS_NONEMPTY]);;

(* ------------------------------------------------------------------------- *)
(* Candidates: sizes of vectors of integers.                                 *)
(* ------------------------------------------------------------------------- *)

(* Mean-square size with margin *)
let beal_width_power = new_definition
 `beal_width_power (k:K ring) (q:num) (B:real) (x:num->K) =
    sum {i | i < q}
        (\i. sum (complex_embeddings k)
                 (\sg. &1 + (norm(sg (x i)) + B) pow 2) /
             &(CARD(complex_embeddings k))) / &q`;;

(* Coordinate size *)
let beal_width_small = new_definition
 `beal_width_small (k:K ring) (q:num) (C:real) (x:num->K) <=>
    !(i:num) sg. i < q /\ sg IN complex_embeddings k ==> norm(sg (x i)) <= C`;;

let BEAL_WIDTH_SMALL_SUB = prove
 (`!(k:K ring) (q:num) C x y.
        (!i. i < q
             ==> x i IN ring_carrier (ring_of_integers k) /\
                 y i IN ring_carrier (ring_of_integers k)) /\
        beal_width_small k q C x /\ beal_width_small k q C y
        ==> beal_width_small k q (&2 * C)
              (\i. ring_sub (ring_of_integers k) (x i) (y i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_width_small] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  SUBGOAL_THEN
   `(x:num->K) i IN ring_carrier k /\ (y:num->K) i IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,complex_ring) (sg:K->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:K->complex) IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
  REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; GSYM complex_sub] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(a:real^2) <= c /\ norm(b) <= c
    ==> norm(vector_sub a b) <= &2 * c`) THEN
  ASM_SIMP_TAC[]);;

(* Expectations (sum / c with c not negative) are monotone *)
let BEAL_WIDTH_EXPECT_LE = prove
 (`!(s:A->bool) f g c.
        FINITE s /\ &0 <= c /\ (!x. x IN s ==> f x <= g x)
        ==> sum s f / c <= sum s g / c`,
  ASM_SMT_TAC[real_div; REAL_LE_RMUL; REAL_LE_INV_EQ; SUM_LE]);;

(* One term of a sum of nonnegative terms *)
let BEAL_WIDTH_SUM_TERM_LE = prove
 (`!(s:A->bool) f a.
        FINITE s /\ a IN s /\ (!x. x IN s ==> &0 <= f x) ==> f a <= sum s f`,
  ASM_SMT_TAC[SUM_SUBSET_SIMPLE; SUM_SING]);;

let BEAL_WIDTH_POWER_SUB = prove
 (`!(k:K ring) (q:num) B x y.
        number_field k /\ &0 <= B /\
        (!i. i < q
             ==> x i IN ring_carrier (ring_of_integers k) /\
                 y i IN ring_carrier (ring_of_integers k))
        ==> beal_width_power k q B
              (\i. ring_sub (ring_of_integers k) (x i) (y i)) <=
            &2 * (beal_width_power k q B x + beal_width_power k q B y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_width_power] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {i:num | i < q}
        (\i. sum (complex_embeddings (k:K ring))
                 (\sg. &2 * ((&1 + (norm(sg ((x:num->K) i)) + B) pow 2) +
                             (&1 + (norm(sg ((y:num->K) i)) + B) pow 2))) /
             &(CARD(complex_embeddings k))) / &q` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_WIDTH_EXPECT_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; REAL_POS; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_WIDTH_EXPECT_LE THEN ASM_REWRITE_TAC[REAL_POS] THEN
    X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(x:num->K) i IN ring_carrier k /\ (y:num->K) i IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism (k,complex_ring) (sg:K->complex)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(sg:K->complex) IN complex_embeddings k` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
    REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; GSYM complex_sub] THEN
    MP_TAC(ISPECL [`(sg:K->complex) ((x:num->K) i)`;
                   `(sg:K->complex) ((y:num->K) i)`]
     (NORM_ARITH `!a b:real^2. norm(a - b) <= norm a + norm b`)) THEN
    MP_TAC(ISPEC `(sg:K->complex) ((x:num->K) i)` NORM_POS_LE) THEN
    MP_TAC(ISPEC `(sg:K->complex) ((y:num->K) i)` NORM_POS_LE) THEN
    MP_TAC(ISPEC `(sg:K->complex) ((x:num->K) i) - sg ((y:num->K) i)`
      NORM_POS_LE) THEN
    SPEC_TAC(`norm((sg:K->complex) ((x:num->K) i) - sg ((y:num->K) i))`,
             `m:real`) THEN
    SPEC_TAC(`norm((sg:K->complex) ((x:num->K) i))`,`u:real`) THEN
    SPEC_TAC(`norm((sg:K->complex) ((y:num->K) i))`,`w:real`) THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`2`; `m + B:real`; `(u + B) + (w + B):real`]
      REAL_POW_LE2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `(u + B) - (w + B):real` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  ASM_SIMP_TAC[SUM_LMUL; SUM_ADD] THEN
  REWRITE_TAC[real_div; REAL_ADD_RDISTRIB; GSYM REAL_MUL_ASSOC] THEN
  ASM_SIMP_TAC[SUM_LMUL; SUM_ADD; FINITE_NUMSEG_LT] THEN
  REAL_ARITH_TAC);;

let BEAL_WIDTH_SMALL_OF_MS = prove
 (`!(k:K ring) (q:num) W (x:num->K).
        number_field k /\ &0 <= W /\ beal_width_ms k q x <= W pow 2
        ==> beal_width_small k q
              (W * sqrt(&q * &(extension_degree
                                 (subfield_generated k {},k) I))) x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_width_small] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_DEGREE_POS) THEN
  ABBREV_TAC `n = extension_degree (subfield_generated (k:K ring) {},k) I` THEN
  SUBGOAL_THEN `&0 < &q * &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LT; LT_MULT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
  REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; SQRT_POS_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_MUL; SQRT_POW_2; REAL_LT_IMP_LE] THEN
  TRANS_TAC REAL_LE_TRANS `beal_width_ms (k:K ring) q x * (&q * &n)` THEN
  ASM_SIMP_TAC[REAL_LE_RMUL; REAL_LT_IMP_LE; BEAL_WIDTH_MS_EQ_SUM;
    REAL_DIV_RMUL; REAL_LT_IMP_NZ] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (complex_embeddings (k:K ring))
        (\sg. norm(sg ((x:num->K) i)) pow 2)` THEN
  ASM_SMT_TAC[BEAL_WIDTH_SUM_TERM_LE; REAL_LE_POW_2; FINITE_NUMSEG_LT;
    SUM_POS_LE]);;

let BEAL_WIDTH_POWER_BOUND = prove
 (`!(k:K ring) (q:num) C B (x:num->K).
        number_field k /\ ~(q = 0) /\ &0 <= B /\ beal_width_small k q C x
        ==> beal_width_power k q B x <=
            beal_width_ms k q x + (&1 + B pow 2 + &2 * C * B)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_width_power; beal_width_ms] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HAS_SIZE] o
    MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_DEGREE_POS) THEN
  ABBREV_TAC `n = extension_degree (subfield_generated (k:K ring) {},k) I` THEN
  SUBGOAL_THEN `~(&n = &0) /\ ~(&q = &0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {i:num | i < q}
        (\i. sum (complex_embeddings (k:K ring))
                 (\sg. norm(sg ((x:num->K) i)) pow 2 +
                       (&1 + B pow 2 + &2 * C * B)) /
             &(CARD(complex_embeddings k))) / &q` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_WIDTH_EXPECT_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; REAL_POS; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_WIDTH_EXPECT_LE THEN ASM_REWRITE_TAC[REAL_POS] THEN
    X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `sg:K->complex`] o
      GEN_REWRITE_RULE I [beal_width_small]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`norm((sg:K->complex) ((x:num->K) i))`; `C:real`;
                   `B:real`] REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_CONST; real_div; REAL_ADD_RDISTRIB] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  UNDISCH_TAC `~(&n = &0)` THEN UNDISCH_TAC `~(&q = &0)` THEN
  CONV_TAC REAL_FIELD);;

let BEAL_WIDTH_ENLARGE = prove
 (`!A A' B C.
        &0 < A /\ A < A'
        ==> eventually
             (\t. (t * A) pow 2 + (&1 + B pow 2 + &2 * (t * C) * B) <=
                  (t * A') pow 2)
             at_posinfinity`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  SUBGOAL_THEN `&0 < A' pow 2 - A pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LT2];
    ALL_TAC] THEN
  EXISTS_TAC
   `max (&1) ((&1 + B pow 2 + &2 * C * B) / (A' pow 2 - A pow 2))` THEN
  X_GEN_TAC `t:real` THEN ASM_SIMP_TAC[REAL_MAX_LE; REAL_LE_LDIV_EQ] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`t:real`; `&1 + B pow 2 + &2 * C * B`;
                 `t * (A' pow 2 - A pow 2)`] REAL_LE_LMUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`&1`; `t:real`; `&1 + B pow 2`] REAL_LE_RMUL) THEN
  ASM_SMT_TAC[REAL_LE_POW_2]);;

(* The candidate sets: S is the finite set of the vectors. The conjuncts:    *)
(* S is finite; the vectors are integral; they are pairwise different on     *)
(* the coordinates i < q; the size of S; the vectors are small; the bound    *)
(* on their power.                                                           *)
let beal_width_candidates = new_definition
 `beal_width_candidates (k:K ring) (v:K->bool) (B:real) (L:real) (W:real)
                        (C:real) (q:num) (d:num) (S:(num->K)->bool) <=>
    FINITE S /\
    (!x (i:num). x IN S /\ i < q
                 ==> x i IN ring_carrier (ring_of_integers k)) /\
    (!x y. x IN S /\ y IN S /\ (!i:num. i < q ==> x i = y i) ==> x = y) /\
    L * &(CARD(ring_carrier(beal_width_res k v))) pow d <= &(CARD S) /\
    (!x. x IN S ==> beal_width_small k q C x) /\
    (!x. x IN S ==> beal_width_power k q B x <= W pow 2)`;;

(* The vectors are integral *)
let BEAL_WIDTH_CANDIDATES_INTEGER = prove
 (`!(k:K ring) v B L W C q d S x i.
        beal_width_candidates k v B L W C q d S /\ x IN S /\ i < q
        ==> x i IN ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_width_candidates]);;

(* The vectors are pairwise different on the coordinates i < q *)
let BEAL_WIDTH_CANDIDATES_INJ = prove
 (`!(k:K ring) v B L W C q d S x y.
        beal_width_candidates k v B L W C q d S /\ x IN S /\ y IN S /\
        (!i. i < q ==> x i = y i)
        ==> x = y`,
  REWRITE_TAC[beal_width_candidates] THEN MESON_TAC[]);;

let BEAL_WIDTH_CANDIDATES_SMALL = prove
 (`!(k:K ring) v B L W C q d S x.
        beal_width_candidates k v B L W C q d S /\ x IN S
        ==> beal_width_small k q C x`,
  SIMP_TAC[beal_width_candidates]);;

(* ------------------------------------------------------------------------- *)
(* The shapes: the triples (d,M,sig).                                        *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_width_shape",`:num#(num->num->K)#(idx->num->K)`);;

let beal_width_shape_d = new_definition
 `beal_width_shape_d (S:beal_width_shape) = FST S`;;

let beal_width_shape_m = new_definition
 `beal_width_shape_m (S:beal_width_shape) = FST(SND S)`;;

let beal_width_shape_sig = new_definition
 `beal_width_shape_sig (S:beal_width_shape) = SND(SND S)`;;

(* The valid shapes: initial leaf and pre-matrix data. The conjuncts:        *)
(* q = 2 * d; the typing of M and sig; the target condition                  *)
(* (BEAL_WIDTH_SHAPE_TARGET) and the divisibility                            *)
(* (BEAL_WIDTH_SHAPE_SUB_DVD).                                               *)
let beal_width_shape = new_definition
 `beal_width_shape (k:K ring) (v:K->bool) (D:num) (q:num)
                   (S:beal_width_shape) <=>
    q = 2 * beal_width_shape_d S /\
    (!(i:num) (j:num).
        i < q /\ j < q
        ==> beal_width_shape_m S i j IN ring_carrier (ring_of_integers k)) /\
    (!x (i:num).
        x IN beal_width_words (beal_width_shape_d S)
                              (ring_carrier (beal_width_res k v)) /\
        i < q
        ==> beal_width_shape_sig S x i IN
            ring_carrier (ring_of_integers k)) /\
    (!x (i:num).
        x IN beal_width_words (beal_width_shape_d S)
                              (ring_carrier (beal_width_res k v)) /\
        i < q
        ==> beal_width_res_red k v
              (rmatrix_apply (ring_of_integers k) {i | i < q} {j | j < q}
                 (beal_width_shape_m S) (beal_width_shape_sig S x) i) =
            if i < beal_width_shape_d S
            then beal_width_word (beal_width_shape_d S) x i
            else ring_0 (beal_width_res k v)) /\
    (!(x:num->K) (i:num).
        (!j. j < q ==> x j IN ring_carrier (ring_of_integers k)) /\ i < q
        ==> ring_divides (ring_of_integers k)
              (ring_pow (ring_of_integers k)
                        (ring_of_num (ring_of_integers k) D) 2)
              (ring_sub (ring_of_integers k)
                 (rmatrix_apply (ring_of_integers k) {i | i < q} {j | j < q}
                    (beal_width_shape_m S) x i)
                 (x i)))`;;

(* The components of an explicit shape *)
let BEAL_WIDTH_SHAPE_CLAUSES = prove
 (`!(d:num) (M:num->num->K) (sg:idx->num->K).
        beal_width_shape_d (d,M,sg) = d /\
        beal_width_shape_m (d,M,sg) = M /\
        beal_width_shape_sig (d,M,sg) = sg`,
  REWRITE_TAC[beal_width_shape_d; beal_width_shape_m; beal_width_shape_sig]);;

(* The validity of an explicit shape *)
let BEAL_WIDTH_SHAPE_TUPLE = prove
 (`!(k:K ring) v (D:num) (q:num) (d:num) M sg.
        beal_width_shape k v D q (d,M,sg) <=>
        q = 2 * d /\
        (!(i:num) (j:num).
            i < q /\ j < q ==> M i j IN ring_carrier (ring_of_integers k)) /\
        (!x (i:num).
            x IN beal_width_words d (ring_carrier (beal_width_res k v)) /\
            i < q
            ==> sg x i IN ring_carrier (ring_of_integers k)) /\
        (!x (i:num).
            x IN beal_width_words d (ring_carrier (beal_width_res k v)) /\
            i < q
            ==> beal_width_res_red k v
                  (rmatrix_apply (ring_of_integers k) {i | i < q} {j | j < q}
                     M (sg x) i) =
                if i < d then beal_width_word d x i
                else ring_0 (beal_width_res k v)) /\
        (!(x:num->K) (i:num).
            (!j. j < q ==> x j IN ring_carrier (ring_of_integers k)) /\ i < q
            ==> ring_divides (ring_of_integers k)
                  (ring_pow (ring_of_integers k)
                            (ring_of_num (ring_of_integers k) D) 2)
                  (ring_sub (ring_of_integers k)
                     (rmatrix_apply (ring_of_integers k)
                        {i | i < q} {j | j < q} M x i)
                     (x i)))`,
  REWRITE_TAC[beal_width_shape; BEAL_WIDTH_SHAPE_CLAUSES]);;

let BEAL_WIDTH_SHAPE_LEN = prove
 (`!(k:K ring) v D q S.
        beal_width_shape k v D q S ==> q = 2 * beal_width_shape_d S`,
  SIMP_TAC[beal_width_shape]);;

(* The typing of M *)
let BEAL_WIDTH_SHAPE_M_INTEGER = prove
 (`!(k:K ring) v D q S i j.
        beal_width_shape k v D q S /\ i < q /\ j < q
        ==> beal_width_shape_m S i j IN ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_width_shape]);;

(* The typing of sig *)
let BEAL_WIDTH_SHAPE_SIG_INTEGER = prove
 (`!(k:K ring) v D q S x i.
        beal_width_shape k v D q S /\
        x IN beal_width_words (beal_width_shape_d S)
                              (ring_carrier (beal_width_res k v)) /\
        i < q
        ==> beal_width_shape_sig S x i IN ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_width_shape]);;

let BEAL_WIDTH_SHAPE_TARGET = prove
 (`!(k:K ring) v D q S x i.
        beal_width_shape k v D q S /\
        x IN beal_width_words (beal_width_shape_d S)
                              (ring_carrier (beal_width_res k v)) /\
        i < q
        ==> beal_width_res_red k v
              (rmatrix_apply (ring_of_integers k) {i | i < q} {j | j < q}
                 (beal_width_shape_m S) (beal_width_shape_sig S x) i) =
            if i < beal_width_shape_d S
            then beal_width_word (beal_width_shape_d S) x i
            else ring_0 (beal_width_res k v)`,
  SIMP_TAC[beal_width_shape]);;

let BEAL_WIDTH_SHAPE_SUB_DVD = prove
 (`!(k:K ring) v D q S (x:num->K) i.
        beal_width_shape k v D q S /\
        (!j. j < q ==> x j IN ring_carrier (ring_of_integers k)) /\ i < q
        ==> ring_divides (ring_of_integers k)
              (ring_pow (ring_of_integers k)
                        (ring_of_num (ring_of_integers k) D) 2)
              (ring_sub (ring_of_integers k)
                 (rmatrix_apply (ring_of_integers k) {i | i < q} {j | j < q}
                    (beal_width_shape_m S) x i)
                 (x i))`,
  SIMP_TAC[beal_width_shape]);;

(* The leaf of a shape: its alphabet is the words over the residue field *)
let beal_width_shape_leaf = new_definition
 `beal_width_shape_leaf (k:K ring) (v:K->bool) (S:beal_width_shape) =
    ((beal_width_words (beal_width_shape_d S)
                       (ring_carrier (beal_width_res k v)),
      beal_width_shape_sig S):beal_packet_leaf)`;;

(* The components of the leaf of a shape *)
let BEAL_WIDTH_SHAPE_LEAF_CLAUSES = prove
 (`!(k:K ring) v S.
        beal_packet_leaf_alpha (beal_width_shape_leaf k v S) =
        beal_width_words (beal_width_shape_d S)
                         (ring_carrier (beal_width_res k v)) /\
        beal_packet_leaf_sig (beal_width_shape_leaf k v S) =
        beal_width_shape_sig S`,
  REWRITE_TAC[beal_width_shape_leaf; BEAL_PACKET_LEAF_CLAUSES]);;

(* The leaf of a shape is a leaf *)
let BEAL_WIDTH_SHAPE_LEAF = prove
 (`!(k:K ring) v D q S.
        number_field k /\ v IN tr_arith_fin_place k /\
        beal_width_shape k v D q S
        ==> beal_packet_is_leaf k q (beal_width_shape_leaf k v S)`,
  ASM_SIMP_TAC[beal_packet_is_leaf; BEAL_WIDTH_SHAPE_LEAF_CLAUSES;
    BEAL_WIDTH_WORDS_FINITE; BEAL_WIDTH_RES_FINITE; BEAL_WIDTH_WORDS_NONEMPTY;
    RING_CARRIER_NONEMPTY; BEAL_WIDTH_SHAPE_SIG_INTEGER]);;

let BEAL_WIDTH_SHAPE_WIDTH = prove
 (`!(k:K ring) v D q S.
        number_field k /\ v IN tr_arith_fin_place k /\
        beal_width_shape k v D q S /\ 0 < q
        ==> beal_packet_leaf_width k q (beal_width_shape_leaf k v S) =
            beal_width_start k v`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_packet_leaf_width; BEAL_WIDTH_SHAPE_LEAF_CLAUSES;
    beal_width_start; BEAL_WIDTH_WORDS_CARD; BEAL_WIDTH_RES_FINITE;
    GSYM REAL_OF_NUM_POW] THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP BEAL_WIDTH_SHAPE_LEN) THEN
  SUBGOAL_THEN `&0 < &(CARD(ring_carrier(beal_width_res (k:K ring) v)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < n <=> ~(n = 0)`; CARD_EQ_0;
      BEAL_WIDTH_RES_FINITE; RING_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_POW; GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN
   `~(&(beal_width_shape_d (S:beal_width_shape)) = &0) /\
    ~(&(extension_degree (subfield_generated (k:K ring) {},k) I) = &0)`
  MP_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_DEGREE_POS];
    CONV_TAC REAL_FIELD]);;

(* The bounds of a shape (the conjunction of three conditions) *)
let beal_width_shape_bounds = new_definition
 `beal_width_shape_bounds (k:K ring) (v:K->bool) (q:num)
                          (S:beal_width_shape) (B:real) (e:real) (C:real) <=>
    (!i:num. i < q ==> beal_width_small k q C (beal_width_shape_m S i)) /\
    (!x. x IN beal_width_words (beal_width_shape_d S)
                               (ring_carrier (beal_width_res k v))
         ==> beal_width_small k q C (beal_width_shape_sig S x)) /\
    sum (beal_width_words (beal_width_shape_d S)
                          (ring_carrier (beal_width_res k v)))
        (\x. beal_width_power k q B (beal_width_shape_sig S x)) /
    &(CARD(beal_width_words (beal_width_shape_d S)
                            (ring_carrier (beal_width_res k v)))) <=
    exp(beal_width_start k v + beal_width_sphere_term k + e) pow 2`;;

let BEAL_WIDTH_SHAPE_BOUNDS_MAT = prove
 (`!(k:K ring) v q S B e C i.
        beal_width_shape_bounds k v q S B e C /\ i < q
        ==> beal_width_small k q C (beal_width_shape_m S i)`,
  SIMP_TAC[beal_width_shape_bounds]);;

let BEAL_WIDTH_SHAPE_BOUNDS_SIGNAL = prove
 (`!(k:K ring) v q S B e C x.
        beal_width_shape_bounds k v q S B e C /\
        x IN beal_width_words (beal_width_shape_d S)
                              (ring_carrier (beal_width_res k v))
        ==> beal_width_small k q C (beal_width_shape_sig S x)`,
  SIMP_TAC[beal_width_shape_bounds]);;

let BEAL_WIDTH_SHAPE_BOUNDS_POWER_LE = prove
 (`!(k:K ring) v q S B e C.
        beal_width_shape_bounds k v q S B e C
        ==> sum (beal_width_words (beal_width_shape_d S)
                                  (ring_carrier (beal_width_res k v)))
                (\x. beal_width_power k q B (beal_width_shape_sig S x)) /
            &(CARD(beal_width_words (beal_width_shape_d S)
                                    (ring_carrier (beal_width_res k v)))) <=
            exp(beal_width_start k v + beal_width_sphere_term k + e) pow 2`,
  SIMP_TAC[beal_width_shape_bounds]);;

type_invention_error := false;;
