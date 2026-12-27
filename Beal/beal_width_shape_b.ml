(* ========================================================================= *)
(* The initial leaf of the width step, second part: the existence chain of   *)
(* the initial leaf: candidate sets of short vectors at an auxiliary prime   *)
(* (from the sphere count), their repetition in blocks, their injectivity    *)
(* modulo the prime, the encoding of every word over the residue field by a  *)
(* short vector after a matrix, the lift of that matrix to the integers      *)
(* with M = 1 modulo D^2, and the theorem BEAL_WIDTH_EXISTS_SHAPES. No       *)
(* definition: all definitions are in Beal/beal_width_shape.ml, whose head   *)
(* describes the encoding.                                                   *)
(*                                                                           *)
(* The theorems: BEAL_WIDTH_EXISTS_CANDIDATES,                               *)
(* BEAL_WIDTH_CANDIDATES_REPEAT_BLOCK, _INJ_MOD, _ENCODE,                    *)
(* BEAL_WIDTH_LIFT_MATRIX, BEAL_WIDTH_EXISTS_SHAPES.                         *)
(*                                                                           *)
(* Encoding (see Beal/beal_width_shape.ml).                                  *)
(* - That there is a candidate set is ?S. beal_width_candidates k v B L W C  *)
(*   q d S, S a finite set of vectors num->K that are pairwise different on  *)
(*   the coordinates i < q.                                                  *)
(* - The words of length d over the residue field are the codes              *)
(*   y IN beal_width_words d (ring_carrier (beal_width_res k v)), with the   *)
(*   values beal_width_word d y i; the function f of                         *)
(*   BEAL_WIDTH_CANDIDATES_ENCODE and the component sig of a shape live on   *)
(*   these codes. A matrix over the residue field is tt:num->num->idx (T is  *)
(*   a HOL constant) with entries in the carrier for i < d, j < q, and its   *)
(*   product with the reduction of a vector x is                             *)
(*   rmatrix_apply (beal_width_res k v) {i | i < d} {j | j < q} tt           *)
(*   (\j. beal_width_res_red k v (x j)), read at i < d.                      *)
(* - In BEAL_WIDTH_EXISTS_CANDIDATES b is the half block length (q = 2 * b,  *)
(*   d = b).                                                                 *)
(* - BEAL_WIDTH_CANDIDATES_ENCODE and BEAL_WIDTH_LIFT_MATRIX state the       *)
(*   typing of the objects whose existence they assert (the entries of tt    *)
(*   and M, the values of f).                                                *)
(* - BEAL_WIDTH_CANDIDATES_INJ_MOD: the injectivity of the reduction of the  *)
(*   vectors is stated on the set S for the coordinates i < q.               *)
(* Inputs: Beal/beal_width_shape.ml (everything).                            *)
(* Used in Beal/beal_width_setup.ml (BEAL_WIDTH_EXISTS_SETUP uses            *)
(* BEAL_WIDTH_EXISTS_SHAPES).                                                *)
(* Lemmas of the proofs: BEAL_WIDTH_SUM_BLOCKS, _SUM_DIV_BLOCKS,             *)
(* _POWER_BLOCKS (a sum over i < m * q in m blocks of length q; the power    *)
(* of a concatenation is the mean of the powers), BEAL_WIDTH_WORDS_SUM (the  *)
(* transport between the codes of the words and rvector ff {i | i < d},      *)
(* whose number is BEAL_WIDTH_RVECTOR_CARD of Beal/beal_width_shape.ml),     *)
(* BEAL_WIDTH_RED_APPLY_SUB, BEAL_WIDTH_RES_LIFT                             *)
(* (representatives divisible by D^2), BEAL_WIDTH_APPLY_ONE_ADD (the action  *)
(* of 1 + G), BEAL_WIDTH_SMALL_MONO.                                         *)
(* Proofs. BEAL_WIDTH_EXISTS_CANDIDATES is BEAL_WIDTH_EXISTS_SPHERE_BLOCK    *)
(* (Beal/beal_width_sphere.ml) at e / 2 with BEAL_WIDTH_CHOOSE_PRIME for     *)
(* the conjunction of three eventual properties (EVENTUALLY_AND),            *)
(* BEAL_WIDTH_SMALL_OF_MS, _POWER_BOUND, _ENLARGE, _START_POW.               *)
(* BEAL_WIDTH_CANDIDATES_REPEAT_BLOCK concatenates m vectors (the            *)
(* coordinate c of the block j is c + q * j, that is x (i DIV q)             *)
(* (i MOD q)): S' is the image of the functions {j | j < m} -> S (fixed      *)
(* outside) under concatenation, for q = 0 too (the concatenation is then    *)
(* injective because S has at most one element).                             *)
(* BEAL_WIDTH_CANDIDATES_INJ_MOD is BEAL_WIDTH_VANISH_SHORT with _SMALL_SUB  *)
(* and BEAL_WIDTH_RES_RED_EQ. BEAL_WIDTH_CANDIDATES_ENCODE is                *)
(* BEAL_WIDTH_MATRIX_PROJECT at X = num->K, s = S, ff = beal_width_res k v,  *)
(* then BEAL_WIDTH_EXISTS_PAIR in the group of the vectors                   *)
(* rvector ff {i | i < d} under addition (product_group {i | i < d}          *)
(* (\i. ring_additive_group ff)); f is chosen on rvector ff {i | i < d} and  *)
(* composed with the decoding of a word (the transport is                    *)
(* BEAL_WIDTH_WORDS_SUM). BEAL_WIDTH_LIFT_MATRIX uses BEAL_WIDTH_RES_LIFT,   *)
(* BEAL_WIDTH_RES_RED and the finiteness of the residue field and of         *)
(* complex_embeddings k; the bound C is 1 + the sum of all norms of the      *)
(* chosen lifts.                                                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_width_shape.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Candidates.                                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_WIDTH_EXISTS_CANDIDATES = prove
 (`!(k:K ring) (D:num) B L e.
        number_field k /\ 0 < D /\ &0 <= B /\ &0 <= L /\ &0 < e
        ==> ?v. v IN tr_arith_fin_place k /\
                ~(ring_of_num (ring_of_integers k) D IN v) /\
                ?C. &0 <= C /\
                    &2 * C < exp(beal_width_start k v) pow 2 /\
                    ?b:num.
                       0 < b /\
                       ?S. beal_width_candidates k v B L
                             (exp(beal_width_start k v) *
                              exp(beal_width_sphere_term k + e))
                             C (2 * b) b S`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `e / &2`; `L:real`]
    BEAL_WIDTH_EXISTS_SPHERE_BLOCK) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `n = extension_degree (subfield_generated (k:K ring) {},k) I` THEN
  ABBREV_TAC `A = exp(beal_width_sphere_term (k:K ring) + e / &2)` THEN
  ABBREV_TAC `A' = exp(beal_width_sphere_term (k:K ring) + e)` THEN
  ABBREV_TAC `C0 = A * sqrt(&(2 * b) * &n)` THEN
  SUBGOAL_THEN `&0 < A /\ A < A'` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_POS_LT; REAL_EXP_MONO_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C0` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; SQRT_POS_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `D:num`;
    `\t:real.
        &2 * C0 < t /\
        (t * A) pow 2 + (&1 + B pow 2 + &2 * (t * C0) * B) <=
        (t * A') pow 2 /\
        ?S. FINITE S /\
            (!(x:num->K) (i:num).
                x IN S /\ i < 2 * b
                ==> x i IN ring_carrier (ring_of_integers (k:K ring))) /\
            (!(x:num->K) y.
                x IN S /\ y IN S /\ (!i:num. i < 2 * b ==> x i = y i)
                ==> x = y) /\
            L * (t pow (2 * n)) pow b < &(CARD S) /\
            (!x:num->K. x IN S
                 ==> beal_width_ms k (2 * b) x <= (t * A) pow 2)`]
   BEAL_WIDTH_CHOOSE_PRIME) THEN
  ASM_REWRITE_TAC[EVENTUALLY_AND] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
      EXISTS_TAC `&2 * C0 + &1` THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[BEAL_WIDTH_ENLARGE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:K->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  ABBREV_TAC `t = exp(beal_width_start (k:K ring) v)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `S:(num->K)->bool` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  EXISTS_TAC `v:K->bool` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `t * C0:real` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LT_LMUL];
    ALL_TAC] THEN
  EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `S:(num->K)->bool` THEN
  SUBGOAL_THEN
   `!x:num->K. x IN S ==> beal_width_small k (2 * b) (t * C0) x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_SMALL_OF_MS; REAL_LE_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_width_candidates] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_START_POW];
    ALL_TAC] THEN
  X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `2 * b`; `t * C0:real`; `B:real`; `x:num->K`]
    BEAL_WIDTH_POWER_BOUND) THEN
  ASM_SMT_TAC[]);;

(* A sum over i < m * q in m blocks of length q (i = c + q * j) *)
let BEAL_WIDTH_SUM_BLOCKS = prove
 (`!(m:num) (q:num) (g:num->real).
        sum {i | i < m * q} g =
        sum {j | j < m} (\j. sum {c | c < q} (\c. g (c + q * j)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`{j:num | j < m}`; `\j:num. {c:num | c < q}`;
    `\(j:num) (c:num). (g:num->real) (c + q * j)`] SUM_SUM_PRODUCT) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\t:num. t DIV q,t MOD q` THEN
  EXISTS_TAC `\(j:num,c:num). c + q * j` THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN
  ASM_SMT_TAC[DIV_MULT_ADD; DIV_LT; RDIV_LT_EQ]);;

let BEAL_WIDTH_SUM_DIV_BLOCKS = prove
 (`!(m:num) (q:num) (A:num->real).
        sum {j | j < m} A / &(m * q) =
        sum {j | j < m} (\j. A j / &q) / &m`,
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; real_div; REAL_INV_MUL; SUM_RMUL] THEN
  REAL_ARITH_TAC);;

(* The power of a vector made of m blocks is the mean of the powers *)
let BEAL_WIDTH_POWER_BLOCKS = prove
 (`!(k:K ring) (q:num) (m:num) B (x:num->num->K).
        beal_width_power k (m * q) B (\i. x (i DIV q) (i MOD q)) =
        sum {j | j < m} (\j. beal_width_power k q B (x j)) / &m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_width_power; BEAL_WIDTH_SUM_BLOCKS] THEN
  TRANS_TAC EQ_TRANS
   `sum {j:num | j < m}
        (\j. sum {c:num | c < q}
               (\c. sum (complex_embeddings (k:K ring))
                        (\sg. &1 + (norm(sg ((x:num->num->K) j c)) + B)
                                   pow 2) /
                    &(CARD(complex_embeddings k)))) / &(m * q)` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `c:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c + q * j) DIV q = j /\ (c + q * j) MOD q = c`
     (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT_ADD; MOD_MULT_ADD; DIV_LT; MOD_LT; ADD_CLAUSES];
    ASM_SMT_TAC[BEAL_WIDTH_SUM_DIV_BLOCKS]]);;

let BEAL_WIDTH_CANDIDATES_REPEAT_BLOCK = prove
 (`!(k:K ring) v B L W C (q:num) (d:num) S (m:num).
        number_field k /\ v IN tr_arith_fin_place k /\
        beal_width_candidates k v B L W C q d S /\ &1 <= L /\ 0 < m
        ==> ?S'. beal_width_candidates k v B L W C (m * q) (m * d) S'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_width_candidates] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "int")
   (CONJUNCTS_THEN2 (LABEL_TAC "inj")
   (CONJUNCTS_THEN2 (LABEL_TAC "size")
   (CONJUNCTS_THEN2 (LABEL_TAC "small") (LABEL_TAC "bound")))))) THEN
  ABBREV_TAC
   `F' = {x:num->num->K |
            (!j. j IN {j:num | j < m} ==> x j IN S) /\
            (!j. ~(j IN {j:num | j < m})
                 ==> x j = (\i:num. ring_0 (k:K ring)))}` THEN
  ABBREV_TAC `cat = \(x:num->num->K) (i:num). x (i DIV q) (i MOD q)` THEN
  SUBGOAL_THEN
   `FINITE (F':(num->num->K)->bool) /\
    CARD F' = CARD (S:(num->K)->bool) EXP m`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "F'" THEN
    MP_TAC(ISPECL
     [`\i:num. ring_0 (k:K ring)`; `CARD(S:(num->K)->bool)`;
      `S:(num->K)->bool`; `m:num`; `{j:num | j < m}`] HAS_SIZE_FUNSPACE) THEN
    ASM_REWRITE_TAC[HAS_SIZE; FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:num->num->K.
        x IN F' <=>
        (!j:num. j < m ==> x j IN S) /\
        (!j. ~(j < m) ==> x j = (\i:num. ring_0 (k:K ring)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "F'" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:num->num->K) (i:num).
        (cat:(num->num->K)->num->K) x i = x (i DIV q) (i MOD q)`
  ASSUME_TAC THENL [EXPAND_TAC "cat" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. i < m * q ==> i DIV q < m /\ i MOD q < q`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RDIV_LT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(j:num) (c:num).
        j < m /\ c < q
        ==> c + q * j < m * q /\
            (c + q * j) DIV q = j /\ (c + q * j) MOD q = c`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT_ADD; MOD_MULT_ADD; DIV_LT; MOD_LT; ADD_CLAUSES] THEN
    TRANS_TAC LTE_TRANS `q + q * j:num` THEN
    ASM_REWRITE_TAC[LT_ADD_RCANCEL] THEN
    REWRITE_TAC[ARITH_RULE `q + q * j = (j + 1) * q`; LE_MULT_RCANCEL] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:num->num->K) y.
        x IN F' /\ y IN F' /\
        (!i:num. i < m * q ==> cat x i = (cat y i:K))
        ==> x = y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
    ASM_CASES_TAC `j:num < m` THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `c:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c + q * j:num`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (cat:(num->num->K)->num->K) F'` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    SUBGOAL_THEN
     `CARD (IMAGE (cat:(num->num->K)->num->K) F') = CARD F'`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[CARD_IMAGE_INJ];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [MULT_SYM] THEN
    REWRITE_TAC[GSYM REAL_POW_POW] THEN
    ABBREV_TAC
     `y = &(CARD(ring_carrier(beal_width_res (k:K ring) v))) pow d` THEN
    TRANS_TAC REAL_LE_TRANS `(L * y) pow m` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      MP_TAC(SPECL [`1`; `m:num`; `L:real`] REAL_POW_MONO) THEN
      ASM_SMT_TAC[REAL_POW_LE];
      ASM_SMT_TAC[REAL_POW_LE2; REAL_LE_MUL; REAL_POW_LE]];
    ASM_SMT_TAC[beal_width_small];
    X_GEN_TAC `x:num->num->K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(cat:(num->num->K)->num->K) x = (\i. x (i DIV q) (i MOD q))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    REWRITE_TAC[BEAL_WIDTH_POWER_BLOCKS] THEN
    TRANS_TAC REAL_LE_TRANS `sum {j:num | j < m} (\j. W pow 2) / &m` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_WIDTH_EXPECT_LE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; REAL_POS; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      SUBGOAL_THEN `~(&m = &0)` MP_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
        CONV_TAC REAL_FIELD]]]);;

let BEAL_WIDTH_CANDIDATES_INJ_MOD = prove
 (`!(k:K ring) v B L W C (q:num) (d:num) S.
        number_field k /\ v IN tr_arith_fin_place k /\
        beal_width_candidates k v B L W C q d S /\
        &2 * C < exp(beal_width_start k v) pow 2
        ==> !x y. x IN S /\ y IN S /\
                  (!i. i < q
                       ==> beal_width_res_red k v (x i) =
                           beal_width_res_red k v (y i))
                  ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_WIDTH_CANDIDATES_INJ THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `v:K->bool`; `B:real`; `L:real`; `W:real`; `C:real`;
    `q:num`; `d:num`; `S:(num->K)->bool`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`;
    `ring_sub (ring_of_integers k) ((x:num->K) i) (y i)`; `&2 * C`]
   BEAL_WIDTH_VANISH_SHORT) THEN
  ASM_SIMP_TAC[RING_SUB; BEAL_WIDTH_RES_RED_EQ_ZERO;
    BEAL_WIDTH_CANDIDATES_INTEGER] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_WIDTH_RES_RED_EQ; BEAL_WIDTH_CANDIDATES_INTEGER];
      MP_TAC(SPEC_ALL BEAL_WIDTH_SMALL_SUB) THEN
      ASM_SMT_TAC[BEAL_WIDTH_CANDIDATES_INTEGER; BEAL_WIDTH_CANDIDATES_SMALL;
        beal_width_small]];
    ASM_SMT_TAC[RING_OF_INTEGERS; RING_SUB_EQ_0;
      BEAL_WIDTH_CANDIDATES_INTEGER]]);;

(* The transport between the codes of the words of length d over ff and the  *)
(* vectors rvector ff {i | i < d}: a sum over the words is a sum over the    *)
(* vectors                                                                   *)
let BEAL_WIDTH_WORDS_SUM = prove
 (`!(ff:(idx)ring) (d:num) (h:(num->idx)->real).
        sum (beal_width_words d (ring_carrier ff))
            (\y. h (RESTRICTION {i:num | i < d}
                      (\i. beal_width_word d y i))) =
        sum (rvector ff {i:num | i < d}) h`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC
   `\y:idx. RESTRICTION {i:num | i < d} (\i. beal_width_word d y i)` THEN
  EXISTS_TAC `\u:num->idx. beal_width_word_mk d u` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:num->idx` THEN REWRITE_TAC[IN_RVECTOR; IN_ELIM_THM] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_WIDTH_WORD_MK THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RVECTOR_EQ THEN
    MAP_EVERY EXISTS_TAC [`ff:(idx)ring`; `{i:num | i < d}`] THEN
    ASM_SMT_TAC[IN_RVECTOR; RVECTOR_RESTRICTION; RESTRICTION;
      BEAL_WIDTH_WORD_WORD_MK];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[RVECTOR_RESTRICTION; IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[BEAL_WIDTH_WORD]; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_WIDTH_WORD_EXT THEN
    ASM_SMT_TAC[BEAL_WIDTH_WORD_MK; RESTRICTION; BEAL_WIDTH_WORD;
      BEAL_WIDTH_WORD_WORD_MK]]);;

(* The matrix action after reduction commutes with differences *)
let BEAL_WIDTH_RED_APPLY_SUB = prove
 (`!(k:K ring) v (q:num) (d:num) tt (a:num->K) b (i:num).
        number_field k /\ v IN tr_arith_fin_place k /\
        (!(i:num) (j:num).
            i < d /\ j < q
            ==> tt i j IN ring_carrier (beal_width_res k v)) /\
        (!j. j < q
             ==> a j IN ring_carrier (ring_of_integers k) /\
                 b j IN ring_carrier (ring_of_integers k)) /\
        i < d
        ==> rmatrix_apply (beal_width_res k v) {i | i < d} {j | j < q} tt
              (\j. beal_width_res_red k v
                     (ring_sub (ring_of_integers k) (a j) (b j))) i =
            ring_sub (beal_width_res k v)
              (rmatrix_apply (beal_width_res k v) {i | i < d} {j | j < q} tt
                 (\j. beal_width_res_red k v (a j)) i)
              (rmatrix_apply (beal_width_res k v) {i | i < d} {j | j < q} tt
                 (\j. beal_width_res_red k v (b j)) i)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; IN_ELIM_THM] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (beal_width_res (k:K ring) v) {j:num | j < q}
      (\j. ring_sub (beal_width_res k v)
             (ring_mul (beal_width_res k v) ((tt:num->num->idx) i j)
                       (beal_width_res_red k v ((a:num->K) j)))
             (ring_mul (beal_width_res k v) (tt i j)
                       (beal_width_res_red k v ((b:num->K) j))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_HOMOMORPHISM_SUB;
     RING_SUB_LDISTRIB; BEAL_WIDTH_RES_RED_IN; BEAL_WIDTH_RES_RED];
    MATCH_MP_TAC RING_SUM_SUB THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[BEAL_WIDTH_RES_RED_IN]]);;

(* Short vectors representing every target after matrix and reduction *)
let BEAL_WIDTH_CANDIDATES_ENCODE = prove
 (`!(k:K ring) v B L W C (q:num) (d:num) S.
        number_field k /\ v IN tr_arith_fin_place k /\
        beal_width_candidates k v B L W C q d S /\
        &0 <= B /\ &2 < L /\ &0 <= C /\
        &2 * C < exp(beal_width_start k v) pow 2
        ==> ?tt f.
              (!(i:num) (j:num).
                  i < d /\ j < q
                  ==> tt i j IN ring_carrier (beal_width_res k v)) /\
              (!y (i:num).
                  y IN beal_width_words d
                         (ring_carrier (beal_width_res k v)) /\
                  i < q
                  ==> f y i IN ring_carrier (ring_of_integers k)) /\
              (!y (i:num).
                  y IN beal_width_words d
                         (ring_carrier (beal_width_res k v)) /\
                  i < d
                  ==> rmatrix_apply (beal_width_res k v)
                        {i | i < d} {j | j < q} tt
                        (\j. beal_width_res_red k v (f y j)) i =
                      beal_width_word d y i) /\
              (!y. y IN beal_width_words d
                          (ring_carrier (beal_width_res k v))
                   ==> beal_width_small k q (&2 * C) (f y)) /\
              sum (beal_width_words d (ring_carrier (beal_width_res k v)))
                  (\y. beal_width_power k q B (f y)) /
              &(CARD(beal_width_words d
                       (ring_carrier (beal_width_res k v)))) <=
              (&1 + &3 * inv L) * W pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_CANDIDATES_INJ_MOD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "injmod") THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(GEN_REWRITE_RULE I [beal_width_candidates] th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "int")
   (CONJUNCTS_THEN2 (LABEL_TAC "inj")
   (CONJUNCTS_THEN2 (LABEL_TAC "size")
   (CONJUNCTS_THEN2 (LABEL_TAC "small") (LABEL_TAC "bound")))))) THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RES_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RES_FINITE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`beal_width_res (k:K ring) v`; `d:num`]
    BEAL_WIDTH_RVECTOR_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `c = &(CARD(ring_carrier(beal_width_res (k:K ring) v)))` THEN
  SUBGOAL_THEN `&0 < c pow d` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LT; CARD_EQ_0;
     RING_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &(CARD(S:(num->K)->bool))` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(S:(num->K)->bool = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`S:(num->K)->bool`; `beal_width_res (k:K ring) v`; `q:num`; `d:num`;
    `\(x:num->K) (j:num). beal_width_res_red (k:K ring) v (x j)`]
   BEAL_WIDTH_MATRIX_PROJECT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_RES_RED_IN];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tt:num->num->idx`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ABBREV_TAC
   `p = \x:num->K.
          rmatrix_apply (beal_width_res (k:K ring) v)
            {i:num | i < d} {j:num | j < q} (tt:num->num->idx)
            (\j. beal_width_res_red k v (x j))` THEN
  SUBGOAL_THEN
   `!x:num->K.
        (p:(num->K)->num->idx) x =
        rmatrix_apply (beal_width_res (k:K ring) v)
          {i:num | i < d} {j:num | j < q} (tt:num->num->idx)
          (\j. beal_width_res_red k v (x j))`
  (LABEL_TAC "pdef") THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `mm = sum (rvector (beal_width_res (k:K ring) v) {i:num | i < d})
             (\y. beal_width_miss S (p:(num->K)->num->idx) y) /
         c pow d` THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < L /\ mm <= inv L /\ mm < &1 / &2` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ (b ==> c)) ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `c pow d / &(CARD(S:(num->K)->bool))` THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      TRANS_TAC REAL_LE_TRANS `inv L * (L * c pow d)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
        UNDISCH_TAC `&0 < L` THEN CONV_TAC REAL_FIELD;
        ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LE_INV_EQ; REAL_LT_IMP_LE]];
      DISCH_TAC THEN TRANS_TAC REAL_LET_TRANS `inv L` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`&2`; `L:real`] REAL_LT_INV2) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN rvector (beal_width_res (k:K ring) v) {i:num | i < d}
        ==> ?z:num->K.
              (!i. i < q ==> z i IN ring_carrier (ring_of_integers k)) /\
              (!i. i < d
                   ==> rmatrix_apply (beal_width_res k v)
                         {i:num | i < d} {j:num | j < q} (tt:num->num->idx)
                         (\j. beal_width_res_red k v (z j)) i = u i) /\
              beal_width_small k q (&2 * C) z /\
              beal_width_power k q B z <=
              (&1 + &3 * beal_width_miss S (p:(num->K)->num->idx) u) *
              W pow 2`
  MP_TAC THENL
   [X_GEN_TAC `u:num->idx` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(u:num->idx) IN IMAGE (p:(num->K)->num->idx) S` THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
      DISCH_THEN(X_CHOOSE_THEN `x:num->K` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `x:num->K` THEN
      ASM_SMT_TAC[beal_width_miss; beal_width_small];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`product_group {i:num | i < d}
         (\i. ring_additive_group (beal_width_res (k:K ring) v))`;
      `S:(num->K)->bool`; `p:(num->K)->num->idx`; `u:num->idx`]
     BEAL_WIDTH_EXISTS_PAIR) THEN
    ASM_REWRITE_TAC[group_div; PRODUCT_GROUP; ABELIAN_PRODUCT_GROUP;
      ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP; GSYM rvector;
      GSYM REAL_OF_NUM_POW] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[RMATRIX_APPLY];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num->K` (X_CHOOSE_THEN `b:num->K`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "ueq"))))) THEN
    EXISTS_TAC
     `\i:num. ring_sub (ring_of_integers k) ((a:num->K) i) (b i)` THEN
    ASM_REWRITE_TAC[beal_width_miss] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[BEAL_WIDTH_RED_APPLY_SUB] THEN
      USE_THEN "ueq" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; ring_sub];
      MATCH_MP_TAC BEAL_WIDTH_SMALL_SUB THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`k:K ring`; `q:num`; `B:real`; `a:num->K`; `b:num->K`]
        BEAL_WIDTH_POWER_SUB) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:(num->idx)->num->K` (LABEL_TAC "f0")) THEN
  EXISTS_TAC `tt:num->num->idx` THEN
  EXISTS_TAC
   `\y:idx. (f0:(num->idx)->num->K)
              (RESTRICTION {i:num | i < d} (\i. beal_width_word d y i))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!y. y IN beal_width_words d (ring_carrier (beal_width_res (k:K ring) v))
        ==> RESTRICTION {i:num | i < d} (\i. beal_width_word d y i) IN
            rvector (beal_width_res k v) {i:num | i < d}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RVECTOR_RESTRICTION; IN_ELIM_THM; BEAL_WIDTH_WORD];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[RESTRICTION];
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_width_res (k:K ring) v`; `d:num`;
    `\u:num->idx. beal_width_power (k:K ring) q B
                    ((f0:(num->idx)->num->K) u)`] BEAL_WIDTH_WORDS_SUM) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[BEAL_WIDTH_WORDS_CARD; GSYM REAL_OF_NUM_POW] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (rvector (beal_width_res (k:K ring) v) {i:num | i < d})
        (\u. (&1 + &3 * beal_width_miss S (p:(num->K)->num->idx) u) *
             W pow 2) / c pow d` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_WIDTH_EXPECT_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_RMUL; SUM_ADD; SUM_CONST; SUM_LMUL;
    GSYM REAL_OF_NUM_POW] THEN
  SUBGOAL_THEN
   `sum (rvector (beal_width_res (k:K ring) v) {i:num | i < d})
        (\u. beal_width_miss S (p:(num->K)->num->idx) u) =
    c pow d * mm`
  SUBST1_TAC THENL
   [EXPAND_TAC "mm" THEN ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((c pow d * &1 + &3 * c pow d * mm) * W pow 2) / c pow d =
    (&1 + &3 * mm) * W pow 2`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < c pow d` THEN CONV_TAC REAL_FIELD;
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_POW_2]]);;

(* ------------------------------------------------------------------------- *)
(* Shape and existence.                                                      *)
(* ------------------------------------------------------------------------- *)

(* Every residue has a representative divisible by D^2 when D is a unit      *)
(* modulo the prime (for BEAL_WIDTH_LIFT_MATRIX)                             *)
let BEAL_WIDTH_RES_LIFT = prove
 (`!(k:K ring) v (D:num).
        number_field k /\ v IN tr_arith_fin_place k /\
        ~(ring_of_num (ring_of_integers k) D IN v)
        ==> ?lf. !y. y IN ring_carrier (beal_width_res k v)
                       ==> lf y IN ring_carrier (ring_of_integers k) /\
                           beal_width_res_red k v (lf y) = y /\
                           ring_divides (ring_of_integers k)
                             (ring_pow (ring_of_integers k)
                                (ring_of_num (ring_of_integers k) D) 2)
                             (lf y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RES_RED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `dd = ring_pow (ring_of_integers k)
           (ring_of_num (ring_of_integers (k:K ring)) D) 2` THEN
  SUBGOAL_THEN `(dd:K) IN ring_carrier (ring_of_integers k)` ASSUME_TAC THENL
   [EXPAND_TAC "dd" THEN SIMP_TAC[RING_POW; RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_width_res_red (k:K ring) v dd IN
    ring_carrier (beal_width_res (k:K ring) v) /\
    ~(beal_width_res_red (k:K ring) v dd = ring_0 (beal_width_res k v))`
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_RES_RED_IN; RING_HOMOMORPHISM_POW; RING_OF_NUM;
     INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
     BEAL_WIDTH_RES_RED_EQ_ZERO; BEAL_WIDTH_RES_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC `b = beal_width_res_red (k:K ring) v dd` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`;
                 `ring_div (beal_width_res (k:K ring) v) y b`]
    BEAL_WIDTH_RES_RED_SURJECTIVE) THEN
  ASM_SIMP_TAC[RING_DIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:K` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul (ring_of_integers k) dd (a:K)` THEN
  ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    REWRITE_TAC[ring_div] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul (beal_width_res (k:K ring) v) y
        (ring_mul (beal_width_res k v) b
                  (ring_inv (beal_width_res k v) b))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r b y c:A.
            b IN ring_carrier r /\ y IN ring_carrier r /\
            c IN ring_carrier r
            ==> ring_mul r b (ring_mul r y c) =
                ring_mul r y (ring_mul r b c)`) THEN
      ASM_SIMP_TAC[RING_INV];
      ASM_SIMP_TAC[FIELD_MUL_RINV; RING_MUL_RID; BEAL_WIDTH_RES_FIELD]];
    ASM_SMT_TAC[ring_divides; RING_MUL]]);;

(* The action of a matrix 1 + G *)
let BEAL_WIDTH_APPLY_ONE_ADD = prove
 (`!(r:A ring) (s:K->bool) (gg:K->K->A) x i.
        FINITE s /\ i IN s /\
        (!j. j IN s ==> gg i j IN ring_carrier r /\ x j IN ring_carrier r)
        ==> rmatrix_apply r s s
              (\i j. ring_add r (if i = j then ring_1 r else ring_0 r)
                                (gg i j)) x i =
            ring_add r (x i)
                       (ring_sum r s (\j. ring_mul r (gg i j) (x j)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) s
      (\j:K. ring_add r (if j = i then (x:K->A) i else ring_0 r)
                        (ring_mul r (gg i j) (x j)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_ADD_RDISTRIB; RING_1; RING_MUL_LID; RING_0;
     RING_MUL_LZERO];
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[RING_0; RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[RING_SUM_DELTA]]);;

let BEAL_WIDTH_LIFT_MATRIX = prove
 (`!(k:K ring) v (D:num).
        number_field k /\ v IN tr_arith_fin_place k /\
        ~(ring_of_num (ring_of_integers k) D IN v)
        ==> ?C. !(q:num) (d:num) tt.
                  (!(i:num) (j:num).
                      i < d /\ j < q
                      ==> tt i j IN ring_carrier (beal_width_res k v))
                  ==> ?M. (!(i:num) (j:num).
                              i < q /\ j < q
                              ==> M i j IN
                                  ring_carrier (ring_of_integers k)) /\
                          (!i:num. i < q
                                   ==> beal_width_small k q C (M i)) /\
                          (!(x:num->K) (i:num).
                              (!j. j < q
                                   ==> x j IN
                                       ring_carrier (ring_of_integers k)) /\
                              i < q
                              ==> ring_divides (ring_of_integers k)
                                    (ring_pow (ring_of_integers k)
                                       (ring_of_num (ring_of_integers k) D)
                                       2)
                                    (ring_sub (ring_of_integers k)
                                       (rmatrix_apply (ring_of_integers k)
                                          {i | i < q} {j | j < q} M x i)
                                       (x i))) /\
                          (!(x:num->K) (i:num).
                              (!j. j < q
                                   ==> x j IN
                                       ring_carrier (ring_of_integers k)) /\
                              i < q
                              ==> beal_width_res_red k v
                                    (rmatrix_apply (ring_of_integers k)
                                       {i | i < q} {j | j < q} M x i) =
                                  if i < d
                                  then rmatrix_apply (beal_width_res k v)
                                         {i | i < d} {j | j < q} tt
                                         (\j. beal_width_res_red k v (x j)) i
                                  else ring_0 (beal_width_res k v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RES_LIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `lf:idx->K`) THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RES_RED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  ABBREV_TAC `ff = beal_width_res (k:K ring) v` THEN
  ABBREV_TAC
   `C0 = sum (ring_carrier (ff:(idx)ring))
             (\y. sum (complex_embeddings (k:K ring))
                      (\sg. norm(sg ((lf:idx->K) y))))` THEN
  SUBGOAL_THEN
   `!y sg. y IN ring_carrier (ff:(idx)ring) /\
           sg IN complex_embeddings (k:K ring)
           ==> norm(sg ((lf:idx->K) y)) <= C0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "C0" THEN
    TRANS_TAC REAL_LE_TRANS
     `sum (complex_embeddings (k:K ring))
          (\sg. norm(sg ((lf:idx->K) y)))` THEN
    ASM_SMT_TAC[BEAL_WIDTH_SUM_TERM_LE; NORM_POS_LE; SUM_POS_LE;
      BEAL_WIDTH_RES_FINITE];
    ALL_TAC] THEN
  EXISTS_TAC `&1 + C0` THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `gg = \(i:num) (j:num).
            (lf:idx->K)
              (ring_sub ff (if i < d then (tt:num->num->idx) i j
                            else ring_0 ff)
                           (if i = j then ring_1 ff else ring_0 ff))` THEN
  SUBGOAL_THEN
   `!(i:num) (j:num).
        j < q
        ==> (gg:num->num->K) i j IN ring_carrier (ring_of_integers k) /\
            beal_width_res_red k v (gg i j) =
            ring_sub ff (if i < d then (tt:num->num->idx) i j
                         else ring_0 ff)
                        (if i = j then ring_1 ff else ring_0 ff) /\
            ring_divides (ring_of_integers k)
              (ring_pow (ring_of_integers k)
                 (ring_of_num (ring_of_integers k) D) 2) (gg i j) /\
            (!sg. sg IN complex_embeddings k ==> norm(sg (gg i j)) <= C0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "gg" THEN
    ASM_SMT_TAC[RING_SUB; RING_0; RING_1];
    ALL_TAC] THEN
  EXISTS_TAC
   `\(i:num) (j:num).
        ring_add (ring_of_integers k)
          (if i = j then ring_1 (ring_of_integers k)
           else ring_0 (ring_of_integers (k:K ring)))
          ((gg:num->num->K) i j)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_ADD; RING_0; RING_1];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[beal_width_small] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `sg:K->complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism (k,complex_ring) (sg:K->complex)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(sg:K->complex) IN complex_embeddings k` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(gg:num->num->K) i j IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                   TR_TENSOR_LAYOUT_COND_01]) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(a:real^2) <= &1 /\ norm(b:real^2) <= c
      ==> norm(a + b) <= &1 + c`) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0; COMPLEX_RING_CLAUSES;
      COMPLEX_NORM_CX];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ring_of_integers (k:K ring)`; `{j:num | j < q}`;
      `gg:num->num->K`; `x:num->K`; `i:num`] BEAL_WIDTH_APPLY_ONE_ADD) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_sub (ring_of_integers k)
        (ring_add (ring_of_integers k) ((x:num->K) i)
           (ring_sum (ring_of_integers k) {j:num | j < q}
              (\j. ring_mul (ring_of_integers k) ((gg:num->num->K) i j)
                            (x j))))
        (x i) =
      ring_sum (ring_of_integers k) {j:num | j < q}
        (\j. ring_mul (ring_of_integers k) ((gg:num->num->K) i j) (x j))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                  ==> ring_sub r (ring_add r a b) a = b`) THEN
      ASM_SIMP_TAC[RING_SUM];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_DIVIDES_SUM THEN
    ASM_SMT_TAC[RING_POW; RING_OF_NUM; RING_DIVIDES_RMUL];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; IN_ELIM_THM] THEN
    FIRST_ASSUM(fun th ->
     W(MP_TAC o PART_MATCH (lhand o rand)
       (MATCH_MP (INST_TYPE [`:num`,`:K`] RING_HOMOMORPHISM_SUM) th) o
       lhand o snd)) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[RING_MUL; RING_ADD; RING_0; RING_1];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum ff {j:num | j < q}
        (\j. ring_mul ff
               (if i < d then (tt:num->num->idx) i j else ring_0 ff)
               (beal_width_res_red (k:K ring) v (x j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                     MATCH_MP RING_HOMOMORPHISM_ADD th; RING_ADD;
                     TR_TENSOR_LAYOUT_COND_01]) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       `beal_width_res_red (k:K ring) v
          (if (i:num) = j then ring_1 (ring_of_integers k)
           else ring_0 (ring_of_integers k)) =
        if i = j then ring_1 ff else ring_0 ff`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0];
        ALL_TAC] THEN
      MATCH_MP_TAC(RING_RULE
       `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                  ==> ring_add r a (ring_sub r b a) = b`) THEN
      CONJ_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SMT_TAC[RING_MUL_LZERO;
      BEAL_WIDTH_RES_RED_IN]]);;

(* beal_width_small is monotone in the bound *)
let BEAL_WIDTH_SMALL_MONO = prove
 (`!(k:K ring) (q:num) C C' (x:num->K).
        beal_width_small k q C x /\ C <= C' ==> beal_width_small k q C' x`,
  ASM_SMT_TAC[beal_width_small]);;

(* Shapes in every positive multiple of a certain block length, with a       *)
(* fixed auxiliary prime and uniform bounds on entries                       *)
let BEAL_WIDTH_EXISTS_SHAPES = prove
 (`!(k:K ring) (D:num) B e.
        number_field k /\ 0 < D /\ &0 <= B /\ &0 < e
        ==> ?v C. v IN tr_arith_fin_place k /\ &0 <= C /\
                  ?b:num.
                     0 < b /\
                     !m:num.
                        0 < m
                        ==> ?S. beal_width_shape k v D (m * b) S /\
                                beal_width_shape_bounds k v (m * b) S B e C`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < exp e - &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_LT_1];
    ALL_TAC] THEN
  ABBREV_TAC `L = &3 + &3 / (exp e - &1)` THEN
  SUBGOAL_THEN `&3 < L /\ &1 + &3 * inv L <= exp e` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LT_DIV];
      DISCH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= h - &1 ==> &1 + x <= h`) THEN
    ASM_SMT_TAC[real_div; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `D:num`; `B:real`; `L:real`; `e / &2`]
    BEAL_WIDTH_EXISTS_CANDIDATES) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:K->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `C:real`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `b:num`
           (CONJUNCTS_THEN2 ASSUME_TAC
             (X_CHOOSE_TAC `S:(num->K)->bool`))))))))) THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_LIFT_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` (LABEL_TAC "lift")) THEN
  MAP_EVERY EXISTS_TAC [`v:K->bool`; `max R (&2 * C)`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `2 * b` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `B:real`; `L:real`;
    `exp(beal_width_start (k:K ring) v) *
     exp(beal_width_sphere_term k + e / &2)`;
    `C:real`; `2 * b`; `b:num`; `S:(num->K)->bool`; `m:num`]
   BEAL_WIDTH_CANDIDATES_REPEAT_BLOCK) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `S':(num->K)->bool`) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `B:real`; `L:real`;
    `exp(beal_width_start (k:K ring) v) *
     exp(beal_width_sphere_term k + e / &2)`;
    `C:real`; `m * 2 * b`; `m * b:num`; `S':(num->K)->bool`]
   BEAL_WIDTH_CANDIDATES_ENCODE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tt:num->num->idx`
   (X_CHOOSE_THEN `f:idx->num->K`
     (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "fint")
     (CONJUNCTS_THEN2 (LABEL_TAC "fmat")
     (CONJUNCTS_THEN2 (LABEL_TAC "fsmall") (LABEL_TAC "fpow"))))))) THEN
  REMOVE_THEN "lift"
   (MP_TAC o SPECL [`m * 2 * b`; `m * b:num`; `tt:num->num->idx`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num->num->K`
   (CONJUNCTS_THEN2 (LABEL_TAC "mint")
   (CONJUNCTS_THEN2 (LABEL_TAC "msmall")
   (CONJUNCTS_THEN2 (LABEL_TAC "mdvd") (LABEL_TAC "mred"))))) THEN
  EXISTS_TAC `(m * b:num,(M:num->num->K),(f:idx->num->K))` THEN
  REWRITE_TAC[BEAL_WIDTH_SHAPE_TUPLE; beal_width_shape_bounds;
              BEAL_WIDTH_SHAPE_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[BEAL_WIDTH_SMALL_MONO];
    ASM_SMT_TAC[BEAL_WIDTH_SMALL_MONO];
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      REAL_LE_TRANS)) THEN
    TRANS_TAC REAL_LE_TRANS
     `exp e *
      (exp(beal_width_start (k:K ring) v) *
       exp(beal_width_sphere_term k + e / &2)) pow 2` THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_POW_2; REAL_POW_2;
      REAL_EXP_ADD]]);;

type_invention_error := false;;
