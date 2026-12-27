(* ========================================================================= *)
(* The test on the common seed. The test price of the seed letter (the       *)
(* product of the slot letters of the primes below the cutoff) recovers the  *)
(* slot letter of the prime of the model, so the potential is at most the    *)
(* test price of the seed plus the seed loss; this is the law                *)
(* beal_lm_bose_laws_ask_seed of Beal/beal_bose.ml, and the seed loss tends  *)
(* to zero (the law BEAL_BOSE_TENDS_SEED_LOSS of                             *)
(* Beal/beal_bose_existence.ml).                                             *)
(*                                                                           *)
(*   beal_lm_bose_impl_seed_label Lm k emb b                                 *)
(*                                      the residues of the seed values      *)
(*   BEAL_LM_BOSE_IMPL_SEED_LABEL       typing of the label                  *)
(*   BEAL_LM_BOSE_IMPL_EVENTUALLY_ROOT  roots of unity are eventually in the *)
(*                                      stage subrings                       *)
(*   BEAL_LM_BOSE_IMPL_INV_FIN_ORDER    the inverse of an element of finite  *)
(*                                      order has finite order               *)
(*   BEAL_LM_BOSE_IMPL_SEED_SLOT        the test price of the slot letter is *)
(*                                      at most that of the seed letter      *)
(*   BEAL_LM_BOSE_IMPL_SEED_BOUND       the potential is at most the test    *)
(*                                      price of the seed plus the seed loss *)
(*   BEAL_LM_BOSE_IMPL_ASK_SEED         the law beal_lm_bose_laws_ask_seed   *)
(*   BEAL_LM_BOSE_IMPL_TENDS_SEED_LOSS  the seed loss tends to zero          *)
(*                                                                           *)
(* Encoding: as Beal/beal_bose_slot.ml (the field k:A ring with emb, the     *)
(* labels as functions (B)beal_lm_iota->idx->idx defined with the            *)
(* abstraction on the right) and Beal/beal_bose_seed_basic.ml.               *)
(* - x is of finite order: x IN ring_carrier k /\ ?m. 0 < m /\               *)
(*   ring_pow k x m = ring_1 k (the form of Beal/beal_bose_seed_basic.ml);   *)
(*   the inverse is ring_inv k x.                                            *)
(* - The seed letter is the constant family \i. beal_bose_seed b (a finite   *)
(*   nonempty set of idx: BEAL_BOSE_SEED_FINITE, _NONEMPTY); the seed value  *)
(*   is beal_bose_seed_value k b x; the cutoff, the field size and the seed  *)
(*   loss are beal_bose_seed_cutoff, beal_bose_seed_q, beal_bose_seed_loss.  *)
(* - BEAL_LM_BOSE_IMPL_ASK_SEED HAS EXACTLY THE TEXT OF THE CONJUNCT of      *)
(*   beal_lm_bose_laws_ask_seed (:A) p Lm (Beal/beal_bose.ml) under the      *)
(*   hypothesis beal_lm_local_model p Lm, so that the Bose law               *)
(*   BEAL_BOSE_LAWS_ASK_SEED of Beal/beal_bose_existence.ml is               *)
(*   its closure. In it the abbreviations are unfolded: the request for the  *)
(*   seed label is                                                           *)
(*   beal_pc_probe_read .. (beal_lm_ask Lm si (vec 0) (beal_cone_up h) s)    *)
(*   (\i x. beal_lm_red Lm i (emb (beal_bose_seed_value k b x))) on the atom *)
(*   environments of the seed, which is what REWRITE_TAC with                *)
(*   beal_lm_bose_impl_request, beal_lm_bose_impl_radial_ask and             *)
(*   beal_lm_bose_impl_seed_label makes of                                   *)
(*   beal_lm_bose_impl_request Lm si (\i. beal_bose_seed b)                  *)
(*   (beal_lm_bose_impl_seed_label Lm k emb b) h s.                          *)
(* - BEAL_LM_BOSE_IMPL_TENDS_SEED_LOSS has the text of the law               *)
(*   BEAL_BOSE_TENDS_SEED_LOSS: z a net on any type Z, b tends to infinity   *)
(*   along z as lib_tendsto b z at_posinfinity, the prime is prime p.        *)
(* - BEAL_LM_BOSE_IMPL_EVENTUALLY_ROOT and BEAL_LM_BOSE_IMPL_INV_FIN_ORDER   *)
(*   are about any ring k (the first asks for a ring homomorphism from k and *)
(*   no more): a finite order element of any ring is integral                *)
(*   (BEAL_BOSE_SEED_FIN_ORDER_INTEGRAL) and its ring_inv has finite order   *)
(*   (RING_INV_POW).                                                         *)
(* Lemmas: BEAL_BOSE_SEED_TEST_PI_SPLIT (splitting off a coordinate of       *)
(* ixpi), _PRODUCT_FIN_ORDER (a product of elements of finite order),        *)
(* _VALUE_SPLIT, _SLOT_FACTOR (the seed letter as the slot letter of p times *)
(* the letter of the other primes, with the bijection and the factor of the  *)
(* seed value) for BEAL_LM_BOSE_IMPL_SEED_SLOT, and _GROWTH (the arithmetic  *)
(* step), _EVENTUALLY_POS (a function that tends to infinity is eventually   *)
(* positive) for BEAL_LM_BOSE_IMPL_TENDS_SEED_LOSS.                          *)
(* Inputs: Beal/beal_bose_slot.ml, Beal/beal_cone.ml (the cost laws          *)
(* BEAL_CONE_COSTS_...).                                                     *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose_slot.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Roots of unity are eventually in the stage subrings.                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_EVENTUALLY_ROOT = prove
 (`!p (Lm:beal_lm) (k:A ring) emb x.
        beal_lm_local_model p Lm /\
        ring_homomorphism (k,(beal_cone_pm_ring (beal_lm_pm Lm))) emb /\
        x IN ring_carrier k /\
        (?m:num. 0 < m /\ ring_pow k x m = ring_1 k)
        ==> eventually (\i. emb x IN beal_lm_s Lm i) beal_lm_u`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_LM_EVENTUALLY_MEM_S THEN EXISTS_TAC `p:num` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_LM_MEM_O_OF_IS_INTEGRAL THEN EXISTS_TAC `p:num` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_BOSE_SEED_FIN_ORDER_INTEGRAL THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    EXISTS_TAC `m:num` THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_1]]);;

let BEAL_LM_BOSE_IMPL_INV_FIN_ORDER = prove
 (`!(k:A ring) x.
        x IN ring_carrier k /\
        (?m:num. 0 < m /\ ring_pow k x m = ring_1 k)
        ==> ring_inv k x IN ring_carrier k /\
            (?m:num. 0 < m /\ ring_pow k (ring_inv k x) m = ring_1 k)`,
  ASM_SMT_TAC[RING_INV; RING_INV_POW; RING_INV_1]);;

(* ------------------------------------------------------------------------- *)
(* The common seed.                                                          *)
(* ------------------------------------------------------------------------- *)

(* The seed label: the residues of the seed values *)
let beal_lm_bose_impl_seed_label = new_definition
 `beal_lm_bose_impl_seed_label (Lm:beal_lm) (k:A ring) (emb:A->B) (b:real) =
    \(i:(B)beal_lm_iota) (x:idx).
        beal_lm_red Lm i (emb (beal_bose_seed_value k b x))`;;

(* typing of the label (for every x) *)
let BEAL_LM_BOSE_IMPL_SEED_LABEL = prove
 (`!p (Lm:beal_lm) (k:A ring) emb b i x.
        beal_lm_local_model p Lm
        ==> beal_lm_bose_impl_seed_label Lm k emb b i x IN
            ring_carrier (beal_lm_r Lm i)`,
  REWRITE_TAC[beal_lm_bose_impl_seed_label; BEAL_LM_RED]);;

(* Four lemmas for BEAL_LM_BOSE_IMPL_SEED_SLOT. The first, for a product     *)
(* letter ixpi J A: splitting off the coordinate j is a bijection from the   *)
(* pairs. The second: a product of elements of finite order has finite       *)
(* order. The third and the fourth: the seed value of a split seed is the    *)
(* slot value at the prime p times the product r of the slot values at the   *)
(* other primes; the fourth packages the letter Y of the other primes, the   *)
(* bijection e and the factor r for the proof below.                         *)
let BEAL_BOSE_SEED_TEST_PI_SPLIT = prove
 (`!(J:K->bool) A j.
        FINITE J /\ j IN J
        ==> BIJ (\z. ixfun J (\i. if i = j then ixfst z
                                 else ixapp (J DELETE j) (ixsnd z) i))
                (ixprod (A j) (ixpi (J DELETE j) A)) (ixpi J A)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BIJ; INJ; SURJ] THEN
  SUBGOAL_THEN
   `!z. z IN ixprod (A (j:K)) (ixpi (J DELETE j) A)
        ==> ixfun J (\i. if i = j then ixfst z
                         else ixapp (J DELETE j) (ixsnd z) i) IN ixpi J A`
  ASSUME_TAC THENL
   [REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
    ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IN_IXPI; FINITE_DELETE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXFUN_EQ; TR_BASIC_IXPROD_FST_SND; TR_BASIC_IXPI_EXT;
      FINITE_DELETE];
    X_GEN_TAC `w:idx` THEN REWRITE_TAC[TR_BASIC_IN_IXPI] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:K->idx` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ixpair ((g:K->idx) j) (ixfun (J DELETE j) g)` THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_IXFUN_IN_IXPI;
      TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN; FINITE_DELETE]]);;

let BEAL_BOSE_SEED_TEST_PRODUCT_FIN_ORDER = prove
 (`!(k:A ring) (s:K->bool) f.
        (!a. a IN s
             ==> f a IN ring_carrier k /\
                 ?m:num. 0 < m /\ ring_pow k (f a) m = ring_1 k)
        ==> ring_product k s f IN ring_carrier k /\
            ?m:num. 0 < m /\ ring_pow k (ring_product k s f) m = ring_1 k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\y:A. y IN ring_carrier k /\ ?m:num. 0 < m /\ ring_pow k y m = ring_1 k`;
    `f:K->A`; `s:K->bool`] RING_PRODUCT_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_1] THEN EXISTS_TAC `1` THEN
    REWRITE_TAC[RING_POW_ONE; ARITH];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))))) THEN
  ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `m * n:num` THEN
  ASM_SMT_TAC[RING_MUL_POW; LT_MULT; RING_POW_MUL; RING_POW_ONE; RING_MUL_LID;
    RING_1]);;

let BEAL_BOSE_SEED_TEST_VALUE_SPLIT = prove
 (`!(k:A ring) b p x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        prime p /\ p < beal_bose_seed_cutoff b
        ==> beal_bose_seed_value k b
              (ixfun (beal_bose_seed_index b)
                 (\p'. if p' = p then x
                       else ixapp (beal_bose_seed_index b DELETE p) y p')) =
            ring_mul k
              (beal_bose_seed_slot k p (beal_bose_seed_cutoff b) x)
              (ring_product k (beal_bose_seed_index b DELETE p)
                 (\p'. beal_bose_seed_slot k p' (beal_bose_seed_cutoff b)
                         (ixapp (beal_bose_seed_index b DELETE p) y p')))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_bose_seed_value] THEN
  SUBGOAL_THEN `(p:num) IN beal_bose_seed_index b` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[BEAL_BOSE_SEED_MEM_INDEX]; ALL_TAC] THEN
  ASSUME_TAC(SPEC `b:real` BEAL_BOSE_SEED_INDEX_FINITE) THEN
  SUBGOAL_THEN
   `beal_bose_seed_index b = p INSERT (beal_bose_seed_index b DELETE p)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th])
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE;
               TR_BASIC_IXAPP_IXFUN; BEAL_BOSE_SEED_SLOT] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[RING_PRODUCT_EQ; TR_BASIC_IXAPP_IXFUN]);;

let BEAL_BOSE_SEED_TEST_SLOT_FACTOR = prove
 (`!(k:A ring) b p.
        algebraically_closed_field k /\ ring_char k = 0 /\
        prime p /\ p < beal_bose_seed_cutoff b
        ==> ?(Y:idx->bool) (e:idx->idx) (r:idx->A).
                FINITE Y /\ ~(Y = {}) /\
                BIJ e
                  (ixprod (ixnums (beal_bose_seed_q p
                                     (beal_bose_seed_cutoff b))) Y)
                  (beal_bose_seed b) /\
                (!y. r y IN ring_carrier k /\
                     ?m:num. 0 < m /\ ring_pow k (r y) m = ring_1 k) /\
                (!z. z IN ixprod (ixnums (beal_bose_seed_q p
                                            (beal_bose_seed_cutoff b))) Y
                     ==> beal_bose_seed_value k b (e z) =
                         ring_mul k
                           (beal_bose_seed_slot k p
                              (beal_bose_seed_cutoff b) (ixfst z))
                           (r (ixsnd z)))`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC `b:real` BEAL_BOSE_SEED_INDEX_FINITE) THEN
  SUBGOAL_THEN `(p:num) IN beal_bose_seed_index b` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[BEAL_BOSE_SEED_MEM_INDEX]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ixpi (beal_bose_seed_index b DELETE p)
          (\p'. ixnums (beal_bose_seed_q p' (beal_bose_seed_cutoff b)))`;
    `\z:idx. ixfun (beal_bose_seed_index b)
               (\p'. if p' = p then ixfst z
                     else ixapp (beal_bose_seed_index b DELETE p)
                                (ixsnd z) p')`;
    `\y:idx. ring_product (k:A ring) (beal_bose_seed_index b DELETE p)
               (\p'. beal_bose_seed_slot k p' (beal_bose_seed_cutoff b)
                       (ixapp (beal_bose_seed_index b DELETE p) y p'))`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPI; FINITE_DELETE; TR_BASIC_FINITE_IXNUMS];
    REWRITE_TAC[TR_BASIC_IXPI_EQ_EMPTY; IN_DELETE;
                BEAL_BOSE_SEED_MEM_INDEX] THEN
    ASM_SMT_TAC[TR_BASIC_IN_IXNUMS; BEAL_BOSE_SEED_Q_NE_ZERO];
    ASM_SMT_TAC[BEAL_BOSE_SEED_TEST_PI_SPLIT; beal_bose_seed];
    ASM_SMT_TAC[BEAL_BOSE_SEED_TEST_PRODUCT_FIN_ORDER; BEAL_BOSE_SEED_MEM_INDEX;
      BEAL_BOSE_SEED_SLOT_FIN_ORDER];
    ASM_SMT_TAC[BEAL_BOSE_SEED_TEST_VALUE_SPLIT]]);;

let BEAL_LM_BOSE_IMPL_SEED_SLOT = prove
 (`!p (Lm:beal_lm) si (k:A ring) emb b h s.
        beal_lm_local_model p Lm /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        ring_homomorphism (k,beal_cone_pm_ring (beal_lm_pm Lm)) emb /\
        p < beal_bose_seed_cutoff b /\ &0 < s
        ==> beal_lm_bose_impl_test_price Lm si
              (\i. ixnums (beal_bose_seed_q p (beal_bose_seed_cutoff b)))
              (beal_lm_bose_impl_slot_label p Lm k emb
                 (beal_bose_seed_cutoff b)) h s <=
            beal_lm_bose_impl_test_price Lm si
              (\i. beal_bose_seed b)
              (beal_lm_bose_impl_seed_label Lm k emb b) h s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PRIME) THEN
  MP_TAC(SPEC_ALL BEAL_BOSE_SEED_TEST_SLOT_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y:idx->bool` (X_CHOOSE_THEN `e:idx->idx`
    (X_CHOOSE_THEN `r:idx->A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `FINITE (ixnums (beal_bose_seed_q p (beal_bose_seed_cutoff b))) /\
    ~(ixnums (beal_bose_seed_q p (beal_bose_seed_cutoff b)) = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_IN_IXNUMS;
     BEAL_BOSE_SEED_Q_NE_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `(\i. beal_bose_seed b):(B)beal_lm_iota->idx->bool`;
    `\i:(B)beal_lm_iota.
        ixprod (ixnums (beal_bose_seed_q p (beal_bose_seed_cutoff b)))
               (Y:idx->bool)`;
    `beal_lm_bose_impl_seed_label (Lm:beal_lm) (k:A ring) emb b`;
    `\(i:(B)beal_lm_iota) (z:idx).
        beal_lm_bose_impl_seed_label (Lm:beal_lm) (k:A ring) emb b i
          ((e:idx->idx) z)`;
    `\i:(B)beal_lm_iota. (e:idx->idx)`;
    `h:real`; `s:real`] BEAL_LM_BOSE_IMPL_TEST_PRICE_EQUIV) THEN
  ASM_SIMP_TAC[BEAL_BOSE_SEED_FINITE; BEAL_BOSE_SEED_NONEMPTY;
    BEAL_LM_BOSE_IMPL_SEED_LABEL; TR_BASIC_FINITE_IXPROD;
      TR_BASIC_IXPROD_EQ_EMPTY] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_TEST_PRICE_RECOVER THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `\(i:(B)beal_lm_iota) (y:idx). beal_lm_red
    (Lm:beal_lm) i ((emb:A->B) (ring_inv k ((r:idx->A) y)))`] THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_SEED_LABEL; BEAL_LM_BOSE_IMPL_SLOT_LABEL;
    BEAL_LM_RED; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
    EVENTUALLY_FORALL] THEN
  X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `k:A ring`; `emb:A->B`;
    `beal_bose_seed_value (k:A ring) b ((e:idx->idx) z)`]
   BEAL_LM_BOSE_IMPL_EVENTUALLY_ROOT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_BOSE_SEED_VALUE_FIN_ORDER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `k:A ring`; `emb:A->B`;
    `ring_inv (k:A ring) ((r:idx->A) (ixsnd z))`]
   BEAL_LM_BOSE_IMPL_EVENTUALLY_ROOT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_INV_FIN_ORDER];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_lm_bose_impl_seed_label; beal_lm_bose_impl_slot_label] THEN
  ASM_SMT_TAC[BEAL_LM_RED_MUL; RING_HOMOMORPHISM_MUL; BEAL_BOSE_SEED_VALUE;
    RING_INV; RING_MUL_ASSOC; RING_MUL_RINV; RING_MUL_RID; BEAL_BOSE_SEED_SLOT;
      RING_UNIT_POW_EQ; RING_UNIT_1]);;

let BEAL_LM_BOSE_IMPL_SEED_BOUND = prove
 (`!p (Lm:beal_lm) si (k:A ring) emb h b s.
        beal_lm_local_model p Lm /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        ring_homomorphism (k,beal_cone_pm_ring (beal_lm_pm Lm)) emb /\
        &0 < s
        ==> beal_lm_pot Lm si h s <=
            beal_lm_bose_impl_test_price Lm si
              (\i. beal_bose_seed b)
              (beal_lm_bose_impl_seed_label Lm k emb b) h s +
            beal_bose_seed_loss p h b s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `(\i. beal_bose_seed b):(B)beal_lm_iota->idx->bool`;
    `beal_lm_bose_impl_seed_label (Lm:beal_lm) (k:A ring) emb b`;
    `h:real`; `s:real`] BEAL_LM_BOSE_IMPL_TEST_PRICE_NONNEG) THEN
  ASM_REWRITE_TAC[BEAL_BOSE_SEED_FINITE; BEAL_BOSE_SEED_NONEMPTY] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_BOSE_IMPL_SEED_LABEL]; DISCH_TAC] THEN
  REWRITE_TAC[beal_bose_seed_loss] THEN COND_CASES_TAC THENL
   [ASM_CASES_TAC `h <= &0` THENL
     [ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_POT_OF_NONPOS; BEAL_BOSE_COST_OF_NONPOS;
       REAL_MUL_LZERO; REAL_ADD_RID; REAL_ARITH `h <= &0 ==> max h (&0) = &0`];
      MP_TAC(ISPECL
       [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `k:A ring`; `emb:A->B`;
        `beal_bose_seed_cutoff b`; `h:real`; `s:real`]
       BEAL_LM_BOSE_IMPL_SLOT_BOUND) THEN
      MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_SEED_SLOT) THEN
      ASM_SIMP_TAC[REAL_ARITH `~(h <= &0) ==> max h (&0) = h /\ &0 < h`] THEN
      REAL_ARITH_TAC];
    ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_POT_LE]]);;

(* The law beal_lm_bose_laws_ask_seed of Beal/beal_bose.ml *)
let BEAL_LM_BOSE_IMPL_ASK_SEED = prove
 (`!p (Lm:beal_lm) si h b s (k:A ring) emb.
        beal_lm_local_model p Lm /\
        algebraically_closed_field k /\
        ring_char k = 0 /\
        ring_homomorphism (k,beal_cone_pm_ring (beal_lm_pm Lm)) emb /\
        &0 < s
        ==> beal_asym_le beal_lm_u
              (beal_pc_probe_cap (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i))
                 (beal_lm_ask Lm si (vec 0) (beal_cone_up h) s) (vec 0))
              (\i. beal_pc_read_cost (beal_lm_series Lm)
                     (\i. beal_cone_env_atom si (beal_bose_seed b))
                     (beal_pc_probe_read (beal_lm_series Lm) si
                        (\i. ring_additive_group (beal_lm_r Lm i))
                        (\i. beal_cone_env_atom si (beal_bose_seed b))
                        (beal_lm_ask Lm si (vec 0) (beal_cone_up h) s)
                        (\i x. beal_lm_red Lm i (emb (beal_bose_seed_value k b x))))
                     i +
                   beal_bose_seed_loss p h b s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_ASK_GROUPS) THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_SEED_BOUND) THEN
  ASM_REWRITE_TAC[beal_lm_bose_impl_seed_label] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `(\i. beal_bose_seed b):(B)beal_lm_iota->idx->bool`;
    `beal_lm_bose_impl_seed_label (Lm:beal_lm) (k:A ring) emb b`;
    `h:real`; `s:real`] BEAL_LM_BOSE_IMPL_COST_REQUEST) THEN
  ASM_REWRITE_TAC[BEAL_BOSE_SEED_FINITE; BEAL_BOSE_SEED_NONEMPTY;
                  beal_lm_bose_impl_request; beal_lm_bose_impl_radial_ask;
                  beal_lm_bose_impl_seed_label] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[BEAL_LM_RED]; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_LEN_RADIAL_ASK) THEN
  ASM_REWRITE_TAC[beal_lm_bose_impl_radial_ask] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. ring_additive_group (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_ask (Lm:beal_lm) si (vec 0) (beal_cone_up h) s`]
   BEAL_PC_PROBE_CAP_ZERO) THEN
  ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[BEAL_LM_U]);;

(* A lemma for BEAL_LM_BOSE_IMPL_TENDS_SEED_LOSS: the arithmetic step of the *)
(* proof, a <= m * s when b / m is small and c <= b * s                      *)
let BEAL_BOSE_SEED_TEST_GROWTH = prove
 (`!a c b m s.
        &0 < c /\ &0 < b /\ &0 < m /\
        abs(b / m) < c / (abs a + &1) /\ c <= b * s
        ==> a <= m * s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < abs a + &1` ASSUME_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(b / m) * (abs a + &1) < c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `b * ((abs a + &1) / m) < b * s` MP_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_LMUL_EQ; REAL_LT_LDIV_EQ] THEN REAL_ARITH_TAC);;

(* A function that tends to infinity is eventually positive *)
let BEAL_BOSE_SEED_TEST_EVENTUALLY_POS = prove
 (`!(b:Z->real) z.
        lib_tendsto b z at_posinfinity ==> eventually (\i. &0 < b i) z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `\x:real. &0 < x` o
    GEN_REWRITE_RULE I [lib_tendsto]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&1` THEN
  REAL_ARITH_TAC);;

(* The seed loss tends to zero (the law BEAL_BOSE_TENDS_SEED_LOSS) *)
let BEAL_LM_BOSE_IMPL_TENDS_SEED_LOSS = prove
 (`!(z:(Z)net) p h b s c.
        prime p /\ lib_tendsto b z at_posinfinity /\ &0 < c /\
        eventually (\i. c <= b i * s i) z
        ==> ((\i. beal_bose_seed_loss p h (b i) (s i)) ---> &0) z`,
  REPEAT GEN_TAC THEN INTRO_TAC "pr tb cpos ev" THEN
  MP_TAC(ISPECL
   [`b:Z->real`; `beal_bose_seed_cutoff`; `z:(Z)net`; `at_posinfinity`;
    `sequentially`] LIB_TENDSTO_COMPOSE) THEN
  ASM_REWRITE_TAC[BEAL_BOSE_SEED_TENDS_CUTOFF] THEN
  DISCH_THEN(LABEL_TAC "tcut") THEN
  MP_TAC(ISPECL
   [`\i:Z. beal_bose_seed_cutoff (b i)`; `beal_bose_seed_q p`; `z:(Z)net`;
    `sequentially`; `sequentially`] LIB_TENDSTO_COMPOSE) THEN
  ASM_SIMP_TAC[BEAL_BOSE_SEED_TENDS_Q] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `eventually (\i:Z. p < beal_bose_seed_cutoff (b i)) z /\
    eventually (\i:Z. &0 < b i) z`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_BOSE_SEED_TEST_EVENTUALLY_POS] THEN
    USE_THEN "tcut" (MP_TAC o SPEC `\n:num. p < n` o
      GEN_REWRITE_RULE I [lib_tendsto]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `p + 1` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lib_tendsto
      (\i:Z. &(beal_bose_seed_q p (beal_bose_seed_cutoff (b i))) * s i)
      z at_posinfinity`
  ASSUME_TAC THENL
   [REWRITE_TAC[lib_tendsto; EVENTUALLY_AT_POSINFINITY] THEN
    X_GEN_TAC `P:real->bool` THEN
    DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN
    MP_TAC(SPEC `p:num` BEAL_BOSE_SEED_TENDS_DIV_Q) THEN
    ASM_REWRITE_TAC[tendsto_real] THEN
    DISCH_THEN(MP_TAC o SPEC `c / (abs a + &1)`) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < abs a + &1`] THEN
    DISCH_THEN(fun th ->
      USE_THEN "tb" (MP_TAC o C MATCH_MP th o
        GEN_REWRITE_RULE I [lib_tendsto])) THEN
    REWRITE_TAC[REAL_SUB_RZERO] THEN
    UNDISCH_TAC `eventually (\i:Z. &0 < b i) z` THEN
    UNDISCH_TAC `eventually (\i:Z. c <= b i * s i) z` THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_BOSE_SEED_TEST_GROWTH;
      BEAL_BOSE_SEED_Q_NE_ZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\i:Z. beal_bose_cost h
            (&(beal_bose_seed_q p (beal_bose_seed_cutoff (b i))) * s i) +
          max h (&0) *
          beal_bose_seed_bit_fee
            (beal_bose_seed_q p (beal_bose_seed_cutoff (b i)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO; beal_bose_seed_loss];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
   [REAL_ARITH `&0 = &0 + max h (&0) * &0`] THEN
  MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tendsto_real; BEAL_BOSE_COST_TENDSTO_AT_TOP; lib_tendsto];
    MATCH_MP_TAC REALLIM_LMUL THEN
    ASM_SMT_TAC[tendsto_real; BEAL_LM_BOSE_IMPL_TENDS_BIT_FEE; lib_tendsto]]);;

type_invention_error := false;;
