(* ========================================================================= *)
(* The common seed alphabet. For a prime p and n the field size              *)
(* q p n = p^(n+1); in an algebraically closed field of characteristic 0 a   *)
(* primitive root of unity of order q p n - 1, the slot values (its powers,  *)
(* label 0 duplicating label 1) and the Teichmuller list (label 0 is 0); the *)
(* prime cutoff of a zoom index b, the seed alphabet of b (one label below   *)
(* q p (cutoff b) for every prime p below the cutoff), the seed value (the   *)
(* product of the slot values, a root of unity), and the growth of the       *)
(* cutoff, of the field sizes and of the logarithm of the size of            *)
(* the alphabet.                                                             *)
(*                                                                           *)
(*   beal_bose_seed_q p n          :num        the field size p^(n+1)        *)
(*   beal_bose_seed_root k p n     :A          the primitive root of unity   *)
(*   beal_bose_seed_slot k p n x   :A          the slot value of the label x *)
(*   beal_bose_seed_teich k p n x  :A          the Teichmuller list          *)
(*   beal_bose_seed_cutoff b       :num        the prime cutoff              *)
(*   beal_bose_seed_index b        :num->bool  the primes below the cutoff   *)
(*   beal_bose_seed b              :idx->bool  the seed alphabet             *)
(*   beal_bose_seed_value k b x    :A          the seed value                *)
(* Theorems (BEAL_BOSE_SEED_...): the field size (_ONE_LT_Q, _Q_NE_ZERO);    *)
(* the root (_ROOT_EXISTS, _ROOT_IS_PRIMITIVE_ROOT); the slot values         *)
(* (_SLOT_POW, _SLOT_FIN_ORDER, _SLOT_NE_ZERO, _SLOT_INTEGRAL); the          *)
(* Teichmuller list (_TEICH_ZERO, _TEICH_POW, _TEICH_INTEGRAL,               *)
(* _TEICH_INJECTIVE); the index set is finite, the seed alphabet finite and  *)
(* not empty (_INDEX_FINITE, _FINITE, _NONEMPTY); the seed value             *)
(* (_VALUE_FIN_ORDER, _VALUE_INTEGRAL, _NORM_EMBEDDING_VALUE); growth        *)
(* (_TENDS_CUTOFF, _TENDS_LOG_CARD, _TENDS_Q, _TENDS_DIV_Q).                 *)
(* Auxiliary statements: BEAL_BOSE_SEED_SLOT_IXN (the definition at a code), *)
(* BEAL_BOSE_SEED_SLOT, BEAL_BOSE_SEED_TEICH, BEAL_BOSE_SEED_VALUE (typing:  *)
(* the values are in the carrier of k), BEAL_BOSE_SEED_FIN_ORDER_INTEGRAL    *)
(* (finite order implies integral), BEAL_BOSE_SEED_CUTOFF_BOUNDS,            *)
(* BEAL_BOSE_SEED_MEM_INDEX (membership in the index set unfolded),          *)
(* BEAL_BOSE_SEED_POW5_STEP, BEAL_BOSE_SEED_POW5 (m EXP 5 <= 2 EXP m for 23  *)
(* <= m: lemmas of the proof of BEAL_BOSE_SEED_TENDS_DIV_Q).                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A prime is p:num with the hypothesis prime p.                           *)
(* - The field is k:A ring with algebraically_closed_field k /\              *)
(*   ring_char k = 0 (Library/fieldtheory.ml; field k is part of the first). *)
(*   Powers, products, 0, 1 are ring_pow, ring_product, ring_0, ring_1 of k. *)
(* - z is a primitive root of unity of order m: z IN ring_carrier k /\       *)
(*   ring_order k z = m (ring_order of Library/ringtheory.ml:                *)
(*   ring_pow k z l = ring_1 k <=> m divides l, RING_ORDER_UNIQUE). The      *)
(*   root is chosen by @; BEAL_BOSE_SEED_ROOT_EXISTS is the existence        *)
(*   theorem, from ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY.       *)
(* - The labels below q p n are the set ixnums (beal_bose_seed_q p n) of     *)
(*   idx; the number of the label x is the a with x = Ixn a; the label 0 is  *)
(*   Ixn 0. So beal_bose_seed_slot and beal_bose_seed_teich are functions    *)
(*   idx -> A, as their uses need them (labels on the assignment set         *)
(*   ixnums (beal_bose_seed_q p n): beal_lm_bose_impl_teich_label,           *)
(*   beal_lm_bose_impl_slot_label of Beal/beal_bose_slot.ml).                *)
(*   BEAL_BOSE_SEED_SLOT_IXN is the value at a code. Outside the codes Ixn a *)
(*   the functions are junk, but still a power of the root (and never        *)
(*   Ixn 0): the statements that hold there have no carrier hypothesis.      *)
(* - The index set beal_bose_seed_index b is a set of natural numbers; the   *)
(*   seed alphabet beal_bose_seed b is the finite set of idx                 *)
(*   ixpi (index b) (\p. ixnums (q p (cutoff b))); the label of x at p is    *)
(*   ixapp (beal_bose_seed_index b) x p; the size of the alphabet is         *)
(*   CARD (beal_bose_seed b) (the set is finite: BEAL_BOSE_SEED_FINITE).     *)
(* - y is of finite order:  y IN ring_carrier k /\                           *)
(*   ?m. 0 < m /\ ring_pow k y m = ring_1 k.                                 *)
(* - y is integral: integral_element (integer_ring,k) (ring_of_int k) y      *)
(*   (the form of Beal/beal_local_model.ml, BEAL_LM_MEM_O_OF_IS_INTEGRAL).   *)
(* - An embedding into the complex numbers is sg with                        *)
(*   ring_homomorphism (k,complex_ring) sg; the norm is the norm of complex  *)
(*   numbers.                                                                *)
(* - beal_bose_seed_cutoff b is num_of_int(int_of_real(floor(sqrt(sqrt       *)
(*   b)))) for &0 <= b and 0 for b < &0 (the HOL sqrt is odd).               *)
(*   BEAL_BOSE_SEED_CUTOFF_BOUNDS says what it is.                           *)
(* - The logarithm is lib_rlog (its argument, a cardinal of a nonempty       *)
(*   finite set, is positive: BEAL_BOSE_SEED_FINITE,                         *)
(*   BEAL_BOSE_SEED_NONEMPTY).                                               *)
(* - f tends to infinity: lib_tendsto f at_posinfinity sequentially (f       *)
(*   from the reals to N), lib_tendsto f sequentially sequentially (N to N); *)
(*   f tends to 0 at infinity on the reals: (f ---> &0) at_posinfinity.      *)
(* - BEAL_BOSE_SEED_TEICH_INJECTIVE is stated for x, y in                    *)
(*   ixnums (beal_bose_seed_q p n).                                          *)
(* - BEAL_BOSE_SEED_SLOT_POW, _SLOT_FIN_ORDER, _SLOT_NE_ZERO,                *)
(*   _SLOT_INTEGRAL, _TEICH_POW, _TEICH_INTEGRAL and the statements about    *)
(*   beal_bose_seed_value hold for every x:idx and are stated without        *)
(*   x IN ixnums (beal_bose_seed_q p n), x IN beal_bose_seed b.              *)
(*                                                                           *)
(* Inputs: through Beal/beal_prelude.ml: Tensor/tr_basic.ml (idx, ixnums,    *)
(* ixpi, ixapp), Library/ringtheory.ml (ring_order, ring_product),           *)
(* Library/fieldtheory.ml (algebraically_closed_field), ANT/integral.ml      *)
(* (integral_element), Tensor/lib_real_log.ml, Tensor/lib_nets.ml. No other  *)
(* Beal file.                                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 41 of the 43 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The field size of one slot.                                               *)
(* ------------------------------------------------------------------------- *)

(* The field size: p^(n+1) *)
let beal_bose_seed_q = new_definition
 `beal_bose_seed_q (p:num) (n:num) = p EXP (n + 1)`;;

let BEAL_BOSE_SEED_ONE_LT_Q = prove
 (`!p n. prime p ==> 1 < beal_bose_seed_q p n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_bose_seed_q] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM(SPEC `n + 1` EXP_ONE)] THEN
  REWRITE_TAC[EXP_MONO_LT; ADD_EQ_0; ARITH] THEN ASM_ARITH_TAC);;

let BEAL_BOSE_SEED_Q_NE_ZERO = prove
 (`!p n. prime p ==> ~(beal_bose_seed_q p n = 0)`,
  MESON_TAC[BEAL_BOSE_SEED_ONE_LT_Q; ARITH_RULE `1 < q ==> ~(q = 0)`]);;

(* ------------------------------------------------------------------------- *)
(* Labels: the primitive root, the slot values, the Teichmuller list.        *)
(* ------------------------------------------------------------------------- *)

(* The existence theorem of the choice *)
let BEAL_BOSE_SEED_ROOT_EXISTS = prove
 (`!(k:A ring) p n.
        algebraically_closed_field k /\ ring_char k = 0 /\ prime p
        ==> ?z. z IN ring_carrier k /\
                ring_order k z = beal_bose_seed_q p n - 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `beal_bose_seed_q p n - 1`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ANTS_TAC THENL
   [MP_TAC(SPECL [`p:num`; `n:num`] BEAL_BOSE_SEED_ONE_LT_Q) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    SIMP_TAC[]]);;

(* The root: a primitive root of unity of order q p n - 1 *)
let beal_bose_seed_root = new_definition
 `beal_bose_seed_root (k:A ring) (p:num) (n:num) =
    @z. z IN ring_carrier k /\ ring_order k z = beal_bose_seed_q p n - 1`;;

let BEAL_BOSE_SEED_ROOT_IS_PRIMITIVE_ROOT = prove
 (`!(k:A ring) p n.
        algebraically_closed_field k /\ ring_char k = 0 /\ prime p
        ==> beal_bose_seed_root k p n IN ring_carrier k /\
            ring_order k (beal_bose_seed_root k p n) =
            beal_bose_seed_q p n - 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[beal_bose_seed_root] THEN
  CONV_TAC SELECT_CONV THEN MATCH_MP_TAC BEAL_BOSE_SEED_ROOT_EXISTS THEN
  ASM_REWRITE_TAC[]);;

(* The slot values: root^(a - 1) at the label x = Ixn a *)
let beal_bose_seed_slot = new_definition
 `beal_bose_seed_slot (k:A ring) (p:num) (n:num) (x:idx) =
    ring_pow k (beal_bose_seed_root k p n) ((@a. x = Ixn a) - 1)`;;

(* The slot value at the code of a number *)
let BEAL_BOSE_SEED_SLOT_IXN = prove
 (`!(k:A ring) p n a.
        beal_bose_seed_slot k p n (Ixn a) =
        ring_pow k (beal_bose_seed_root k p n) (a - 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_bose_seed_slot; TR_BASIC_IDX_INJ] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN MESON_TAC[]);;

(* Typing of slot *)
let BEAL_BOSE_SEED_SLOT = prove
 (`!(k:A ring) p n x.
        algebraically_closed_field k /\ ring_char k = 0 /\ prime p
        ==> beal_bose_seed_slot k p n x IN ring_carrier k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_bose_seed_slot] THEN
  MATCH_MP_TAC RING_POW THEN
  ASM_SIMP_TAC[BEAL_BOSE_SEED_ROOT_IS_PRIMITIVE_ROOT]);;

(* The Teichmuller list: 0 at the label 0, the slot value elsewhere *)
let beal_bose_seed_teich = new_definition
 `beal_bose_seed_teich (k:A ring) (p:num) (n:num) (x:idx) =
    if x = Ixn 0 then ring_0 k else beal_bose_seed_slot k p n x`;;

(* Typing of teich *)
let BEAL_BOSE_SEED_TEICH = prove
 (`!(k:A ring) p n x.
        algebraically_closed_field k /\ ring_char k = 0 /\ prime p
        ==> beal_bose_seed_teich k p n x IN ring_carrier k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_bose_seed_teich] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; BEAL_BOSE_SEED_SLOT]);;

let BEAL_BOSE_SEED_SLOT_POW = prove
 (`!(k:A ring) p n x.
        algebraically_closed_field k /\ ring_char k = 0 /\ prime p
        ==> ring_pow k (beal_bose_seed_slot k p n x)
                       (beal_bose_seed_q p n - 1) = ring_1 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_bose_seed_slot] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `n:num`]
    BEAL_BOSE_SEED_ROOT_IS_PRIMITIVE_ROOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_POW_POW; RING_POW_EQ_1] THEN
  MATCH_MP_TAC DIVIDES_LMUL THEN REWRITE_TAC[DIVIDES_REFL]);;

let BEAL_BOSE_SEED_SLOT_FIN_ORDER = prove
 (`!(k:A ring) p n x.
        algebraically_closed_field k /\ ring_char k = 0 /\ prime p
        ==> beal_bose_seed_slot k p n x IN ring_carrier k /\
            ?m. 0 < m /\
                ring_pow k (beal_bose_seed_slot k p n x) m = ring_1 k`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_BOSE_SEED_SLOT] THEN
  EXISTS_TAC `beal_bose_seed_q p n - 1` THEN
  ASM_SIMP_TAC[BEAL_BOSE_SEED_SLOT_POW] THEN
  MP_TAC(SPECL [`p:num`; `n:num`] BEAL_BOSE_SEED_ONE_LT_Q) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let BEAL_BOSE_SEED_SLOT_NE_ZERO = prove
 (`!(k:A ring) p n x.
        algebraically_closed_field k /\ ring_char k = 0 /\ prime p
        ==> ~(beal_bose_seed_slot k p n x = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `n:num`; `x:idx`]
    BEAL_BOSE_SEED_SLOT_POW) THEN
  ASM_REWRITE_TAC[RING_POW_ZERO] THEN
  MP_TAC(SPECL [`p:num`; `n:num`] BEAL_BOSE_SEED_ONE_LT_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `1 < q ==> ~(q - 1 = 0)`] THEN
  ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; FIELD_NONTRIVIAL]);;

(* An element of finite order is integral (also for                          *)
(* BEAL_LM_BOSE_IMPL_EVENTUALLY_ROOT of Beal/beal_bose_seed_test.ml)         *)
let BEAL_BOSE_SEED_FIN_ORDER_INTEGRAL = prove
 (`!(k:A ring) y.
        y IN ring_carrier k /\ (?m. 0 < m /\ ring_pow k y m = ring_1 k)
        ==> integral_element (integer_ring,k) (ring_of_int k) y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:A`; `m:num`]
    ROOT_OF_UNITY_IN_RING_OF_INTEGERS) THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < m ==> ~(m = 0)`] THEN
  REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM]);;

let BEAL_BOSE_SEED_SLOT_INTEGRAL = prove
 (`!(k:A ring) p n x.
        algebraically_closed_field k /\ ring_char k = 0 /\ prime p
        ==> integral_element (integer_ring,k) (ring_of_int k)
              (beal_bose_seed_slot k p n x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_BOSE_SEED_FIN_ORDER_INTEGRAL THEN
  MATCH_MP_TAC BEAL_BOSE_SEED_SLOT_FIN_ORDER THEN ASM_REWRITE_TAC[]);;

let BEAL_BOSE_SEED_TEICH_ZERO = prove
 (`!(k:A ring) p n. beal_bose_seed_teich k p n (Ixn 0) = ring_0 k`,
  REWRITE_TAC[beal_bose_seed_teich]);;

let BEAL_BOSE_SEED_TEICH_POW = prove
 (`!(k:A ring) p n x.
        algebraically_closed_field k /\ ring_char k = 0 /\ prime p
        ==> ring_pow k (beal_bose_seed_teich k p n x) (beal_bose_seed_q p n) =
            beal_bose_seed_teich k p n x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_bose_seed_teich] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_POW_ZERO; BEAL_BOSE_SEED_Q_NE_ZERO] THEN
  MP_TAC(SPECL [`p:num`; `n:num`] BEAL_BOSE_SEED_ONE_LT_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_bose_seed_q p n = (beal_bose_seed_q p n - 1) + 1`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_ADD; BEAL_BOSE_SEED_SLOT; BEAL_BOSE_SEED_SLOT_POW; RING_POW_1;
               RING_MUL_LID]);;

let BEAL_BOSE_SEED_TEICH_INTEGRAL = prove
 (`!(k:A ring) p n x.
        algebraically_closed_field k /\ ring_char k = 0 /\ prime p
        ==> integral_element (integer_ring,k) (ring_of_int k)
              (beal_bose_seed_teich k p n x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_bose_seed_teich] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[BEAL_BOSE_SEED_SLOT_INTEGRAL; INTEGRAL_ELEMENT_0;
               RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

(* The Teichmuller list is injective on ixnums (beal_bose_seed_q p n) *)
let BEAL_BOSE_SEED_TEICH_INJECTIVE = prove
 (`!(k:A ring) p n x y.
        algebraically_closed_field k /\ ring_char k = 0 /\ prime p /\
        x IN ixnums (beal_bose_seed_q p n) /\
        y IN ixnums (beal_bose_seed_q p n) /\
        beal_bose_seed_teich k p n x = beal_bose_seed_teich k p n y
        ==> x = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_BASIC_IN_IXNUMS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC)
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)
          MP_TAC))))) THEN
  ASM_REWRITE_TAC[beal_bose_seed_teich; TR_BASIC_IDX_INJ;
                  BEAL_BOSE_SEED_SLOT_IXN] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `n:num`]
    BEAL_BOSE_SEED_ROOT_IS_PRIMITIVE_ROOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `n:num`] BEAL_BOSE_SEED_ONE_LT_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `a = 0` THEN ASM_CASES_TAC `b = 0` THEN
  ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`; `n:num`; `Ixn b`]
      BEAL_BOSE_SEED_SLOT_NE_ZERO) THEN
    ASM_REWRITE_TAC[BEAL_BOSE_SEED_SLOT_IXN] THEN MESON_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `n:num`; `Ixn a`]
      BEAL_BOSE_SEED_SLOT_NE_ZERO) THEN
    ASM_REWRITE_TAC[BEAL_BOSE_SEED_SLOT_IXN] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `r = beal_bose_seed_root (k:A ring) p n` THEN
  SUBGOAL_THEN `ring_regular (k:A ring) r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_REGULAR] THEN DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`] RING_POW_RING_ORDER) THEN
    ASM_REWRITE_TAC[RING_0; RING_POW_ZERO] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 < q ==> ~(q - 1 = 0)`] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_EQ] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a - 1`; `b - 1`; `beal_bose_seed_q p n - 1`]
    CONG_IMP_EQ) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The prime cutoff, the index set, the seed alphabet.                       *)
(* ------------------------------------------------------------------------- *)

(* The prime cutoff: the floor of sqrt (sqrt b) *)
let beal_bose_seed_cutoff = new_definition
 `beal_bose_seed_cutoff (b:real) =
    if &0 <= b then num_of_int(int_of_real(floor(sqrt(sqrt b)))) else 0`;;

(* What the cutoff is                                                        *)
let BEAL_BOSE_SEED_CUTOFF_BOUNDS = prove
 (`(!b. &0 <= b
        ==> &(beal_bose_seed_cutoff b) <= sqrt(sqrt b) /\
            sqrt(sqrt b) < &(beal_bose_seed_cutoff b) + &1) /\
   (!b. b <= &0 ==> beal_bose_seed_cutoff b = 0)`,
  CONJ_TAC THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_bose_seed_cutoff] THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= sqrt(sqrt b)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_POS_LE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `&(num_of_int(int_of_real(floor(sqrt(sqrt b))))) = floor(sqrt(sqrt b))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o MATCH_MP FLOOR_POS) THEN
      REWRITE_TAC[GSYM int_of_num; NUM_OF_INT_OF_NUM];
      REWRITE_TAC[FLOOR]];
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `b = &0` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[SQRT_0; FLOOR_NUM; GSYM int_of_num; NUM_OF_INT_OF_NUM]]);;

(* The index set: the primes below the cutoff *)
let beal_bose_seed_index = new_definition
 `beal_bose_seed_index (b:real) =
    {p | prime p /\ p < beal_bose_seed_cutoff b}`;;

(* Membership in the index set *)
let BEAL_BOSE_SEED_MEM_INDEX = prove
 (`!b p. p IN beal_bose_seed_index b <=>
         prime p /\ p < beal_bose_seed_cutoff b`,
  REWRITE_TAC[beal_bose_seed_index; IN_ELIM_THM]);;

let BEAL_BOSE_SEED_INDEX_FINITE = prove
 (`!b. FINITE (beal_bose_seed_index b)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{p | p < beal_bose_seed_cutoff b}` THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; beal_bose_seed_index; IN_ELIM_THM] THEN
  SIMP_TAC[]);;

(* The seed alphabet: one label below q p (cutoff b) for each index p *)
let beal_bose_seed = new_definition
 `beal_bose_seed (b:real) =
    ixpi (beal_bose_seed_index b)
         (\p. ixnums (beal_bose_seed_q p (beal_bose_seed_cutoff b)))`;;

let BEAL_BOSE_SEED_FINITE = prove
 (`!b. FINITE (beal_bose_seed b)`,
  GEN_TAC THEN REWRITE_TAC[beal_bose_seed] THEN
  MATCH_MP_TAC TR_BASIC_FINITE_IXPI THEN
  REWRITE_TAC[BEAL_BOSE_SEED_INDEX_FINITE; TR_BASIC_FINITE_IXNUMS]);;

let BEAL_BOSE_SEED_NONEMPTY = prove
 (`!b. ~(beal_bose_seed b = {})`,
  GEN_TAC THEN
  REWRITE_TAC[beal_bose_seed; TR_BASIC_IXPI_EQ_EMPTY; BEAL_BOSE_SEED_MEM_INDEX] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `p:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; TR_BASIC_IN_IXNUMS] THEN
  DISCH_THEN(MP_TAC o SPEC `Ixn 0`) THEN REWRITE_TAC[TR_BASIC_IDX_INJ] THEN
  MP_TAC(SPECL [`p:num`; `beal_bose_seed_cutoff b`] BEAL_BOSE_SEED_Q_NE_ZERO) THEN
  ASM_REWRITE_TAC[] THEN
  MESON_TAC[ARITH_RULE `~(q = 0) ==> 0 < q`]);;

(* ------------------------------------------------------------------------- *)
(* The seed value.                                                           *)
(* ------------------------------------------------------------------------- *)

(* The seed value: the product over the index set of the slot values *)
let beal_bose_seed_value = new_definition
 `beal_bose_seed_value (k:A ring) (b:real) (x:idx) =
    ring_product k (beal_bose_seed_index b)
      (\p. beal_bose_seed_slot k p (beal_bose_seed_cutoff b)
             (ixapp (beal_bose_seed_index b) x p))`;;

(* Typing of value; it holds for every ring k *)
let BEAL_BOSE_SEED_VALUE = prove
 (`!(k:A ring) b x. beal_bose_seed_value k b x IN ring_carrier k`,
  REWRITE_TAC[beal_bose_seed_value; RING_PRODUCT]);;

let BEAL_BOSE_SEED_VALUE_FIN_ORDER = prove
 (`!(k:A ring) b x.
        algebraically_closed_field k /\ ring_char k = 0
        ==> beal_bose_seed_value k b x IN ring_carrier k /\
            ?m. 0 < m /\ ring_pow k (beal_bose_seed_value k b x) m = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_bose_seed_value] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\y:A. y IN ring_carrier k /\ ?m. 0 < m /\ ring_pow k y m = ring_1 k`;
    `\p:num. beal_bose_seed_slot (k:A ring) p (beal_bose_seed_cutoff b)
               (ixapp (beal_bose_seed_index b) x p)`;
    `beal_bose_seed_index b`] RING_PRODUCT_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_1] THEN EXISTS_TAC `1` THEN
    REWRITE_TAC[RING_POW_ONE; ARITH];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 (K ALL_TAC)
         (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))))) THEN
    ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `m * n:num` THEN
    ASM_SIMP_TAC[RING_MUL_POW; LT_MULT] THEN
    SUBGOAL_THEN
     `ring_pow k (u:A) (m * n) = ring_1 k /\
      ring_pow k (v:A) (m * n) = ring_1 k`
     (fun th -> REWRITE_TAC[th])
    THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MULT_SYM] THEN
        ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE]];
      SIMP_TAC[RING_MUL_LID; RING_1]];
    X_GEN_TAC `q:num` THEN REWRITE_TAC[BEAL_BOSE_SEED_MEM_INDEX] THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_BOSE_SEED_SLOT_FIN_ORDER THEN ASM_REWRITE_TAC[]]);;

let BEAL_BOSE_SEED_VALUE_INTEGRAL = prove
 (`!(k:A ring) b x.
        algebraically_closed_field k /\ ring_char k = 0
        ==> integral_element (integer_ring,k) (ring_of_int k)
              (beal_bose_seed_value k b x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_BOSE_SEED_FIN_ORDER_INTEGRAL THEN
  MATCH_MP_TAC BEAL_BOSE_SEED_VALUE_FIN_ORDER THEN ASM_REWRITE_TAC[]);;

let BEAL_BOSE_SEED_NORM_EMBEDDING_VALUE = prove
 (`!(k:A ring) sg b x.
        algebraically_closed_field k /\ ring_char k = 0 /\
        ring_homomorphism (k,complex_ring) sg
        ==> norm(sg (beal_bose_seed_value k b x)) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `b:real`; `x:idx`]
    BEAL_BOSE_SEED_VALUE_FIN_ORDER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_POW] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPECL
    [`beal_bose_seed_value (k:A ring) b x`; `m:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real` o SYM) THEN
  REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`norm((sg:A->complex) (beal_bose_seed_value k b x))`;
                 `m:num`] REAL_POW_EQ_1_IMP) THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < m ==> ~(m = 0)`; REAL_ABS_NORM]);;

(* ------------------------------------------------------------------------- *)
(* Growth.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The cutoff tends to infinity *)
let BEAL_BOSE_SEED_TENDS_CUTOFF = prove
 (`lib_tendsto beal_bose_seed_cutoff at_posinfinity sequentially`,
  REWRITE_TAC[lib_tendsto; EVENTUALLY_SEQUENTIALLY;
              EVENTUALLY_AT_POSINFINITY] THEN
  X_GEN_TAC `P:num->bool` THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `&N pow 4` THEN X_GEN_TAC `b:real` THEN
  REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `&0 <= b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N pow 4` THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
    ALL_TAC] THEN
  MP_TAC(SPEC `b:real` (CONJUNCT1 BEAL_BOSE_SEED_CUTOFF_BOUNDS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&N <= sqrt(sqrt b)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RSQRT THEN MATCH_MP_TAC REAL_LE_RSQRT THEN
    REWRITE_TAC[REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&N < &(beal_bose_seed_cutoff b) + &1` MP_TAC THENL
   [ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT] THEN ARITH_TAC]);;

let BEAL_BOSE_SEED_SQRT_SQRT_POW = prove
 (`!b. &0 <= b ==> sqrt(sqrt b) pow 4 = b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `sqrt(sqrt b) pow 4 = (sqrt(sqrt b) pow 2) pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SQRT_POW_2; SQRT_POS_LE]);;

let BEAL_BOSE_SEED_LOG_CARD_LE = prove
 (`!b. 1 <= beal_bose_seed_cutoff b
       ==> lib_rlog(&(CARD(beal_bose_seed b))) <=
           &2 * &(beal_bose_seed_cutoff b) pow 3`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `c = beal_bose_seed_cutoff b` THEN
  SUBGOAL_THEN
   `CARD(beal_bose_seed b) =
    nproduct (beal_bose_seed_index b) (\p. beal_bose_seed_q p c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_bose_seed] THEN
    ASM_SIMP_TAC[TR_BASIC_CARD_IXPI; BEAL_BOSE_SEED_INDEX_FINITE;
                 TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS];
    ALL_TAC] THEN
  SIMP_TAC[REAL_OF_NUM_NPRODUCT; BEAL_BOSE_SEED_INDEX_FINITE] THEN
  SUBGOAL_THEN
   `!p. p IN beal_bose_seed_index b ==> &0 < &(beal_bose_seed_q p c)`
  ASSUME_TAC THENL
   [REWRITE_TAC[BEAL_BOSE_SEED_MEM_INDEX; REAL_OF_NUM_LT; LT_NZ] THEN
    MESON_TAC[BEAL_BOSE_SEED_Q_NE_ZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS; PRODUCT_POS_LT; BEAL_BOSE_SEED_INDEX_FINITE;
               LOG_PRODUCT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum (beal_bose_seed_index b) (\p. &2 * &c * &c)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN
    REWRITE_TAC[BEAL_BOSE_SEED_INDEX_FINITE; BEAL_BOSE_SEED_MEM_INDEX] THEN
    X_GEN_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[beal_bose_seed_q; GSYM REAL_OF_NUM_POW] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    SUBGOAL_THEN `&0 < &p` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_POW] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&(c + 1) * &c` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&p` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC LOG_LT_X THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC];
      REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_POS] THEN
      REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC];
    SIMP_TAC[SUM_CONST; BEAL_BOSE_SEED_INDEX_FINITE] THEN
    SUBGOAL_THEN `&(CARD(beal_bose_seed_index b)) <= &c` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN
      MP_TAC(ISPECL [`beal_bose_seed_index b`; `{p:num | p < c}`]
        CARD_SUBSET) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[SUBSET; BEAL_BOSE_SEED_MEM_INDEX; IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 * &c pow 3 = &c * (&2 * &c * &c)` SUBST1_TAC THENL
     [CONV_TAC REAL_RING; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS])]);;

let BEAL_BOSE_SEED_TENDS_LOG_CARD = prove
 (`((\b. lib_rlog(&(CARD(beal_bose_seed b))) / b) ---> &0) at_posinfinity`,
  REWRITE_TAC[REALLIM_AT_POSINFINITY; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `&2 / e` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  ABBREV_TAC `N = (n:num) + 1` THEN
  SUBGOAL_THEN `&2 < e * &N /\ 1 <= N` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; EXPAND_TAC "N" THEN ARITH_TAC] THEN
    SUBGOAL_THEN `&2 / e < &N` MP_TAC THENL
     [EXPAND_TAC "N" THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
      ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `&N pow 4` THEN X_GEN_TAC `b:real` THEN
  REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N pow 4` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= b /\ &0 < b` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `b:real` (CONJUNCT1 BEAL_BOSE_SEED_CUTOFF_BOUNDS)) THEN
  MP_TAC(SPEC `b:real` BEAL_BOSE_SEED_LOG_CARD_LE) THEN
  MP_TAC(SPEC `b:real` BEAL_BOSE_SEED_SQRT_SQRT_POW) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = beal_bose_seed_cutoff b` THEN
  DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&N <= sqrt(sqrt b)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RSQRT THEN MATCH_MP_TAC REAL_LE_RSQRT THEN
    REWRITE_TAC[REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(N:num) <= c` ASSUME_TAC THENL
   [SUBGOAL_THEN `&N < &c + &1` MP_TAC THENL
     [ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&c pow 4 <= b` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `lib_rlog(&(CARD(beal_bose_seed b))) <= &2 * &c pow 3`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= lib_rlog(&(CARD(beal_bose_seed b)))` ASSUME_TAC THENL
   [MATCH_MP_TAC LIB_RLOG_NONNEG THEN
    REWRITE_TAC[REAL_ABS_NUM; REAL_OF_NUM_LE] THEN
    MP_TAC(SPEC `b:real` BEAL_BOSE_SEED_NONEMPTY) THEN
    SIMP_TAC[GSYM CARD_EQ_0; BEAL_BOSE_SEED_FINITE] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `r = lib_rlog(&(CARD(beal_bose_seed b)))` THEN
  SUBGOAL_THEN `abs(r / b) = r / b` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&2 * &c pow 3` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `e * &c pow 4` THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]] THEN
  SUBGOAL_THEN `e * &c pow 4 = (e * &c) * &c pow 3` SUBST1_TAC THENL
   [CONV_TAC REAL_RING; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_RMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `e * &N` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_OF_NUM_LE];
    MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC]);;

(* The field sizes q p n tend to infinity with n *)
let BEAL_BOSE_SEED_TENDS_Q = prove
 (`!p. prime p
       ==> lib_tendsto (beal_bose_seed_q p) sequentially sequentially`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lib_tendsto; EVENTUALLY_SEQUENTIALLY] THEN
  X_GEN_TAC `P:num->bool` THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[beal_bose_seed_q] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP (m + 1)` THEN CONJ_TAC THENL
   [MP_TAC(SPEC `m + 1` LT_POW2_REFL) THEN ASM_ARITH_TAC;
    MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_REWRITE_TAC[]]);;

(* Exponentials beat fifth powers (lemmas of the proof of                    *)
(* BEAL_BOSE_SEED_TENDS_DIV_Q)                                               *)
let BEAL_BOSE_SEED_POW5_STEP = prove
 (`!m. 23 <= m ==> (m + 1) EXP 5 <= 2 * m EXP 5`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`23 * (m + 1)`; `24 * m`; `5`] EXP_MONO_LE_IMP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MULT_EXP] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `6436343 * a <= 7962624 * b ==> a <= 2 * b`) THEN
  ASM_REWRITE_TAC[]);;

let BEAL_BOSE_SEED_POW5 = prove
 (`!m. 23 <= m ==> m EXP 5 <= 2 EXP m`,
  SUBGOAL_THEN `!d. (23 + d) EXP 5 <= 2 EXP (23 + d)` ASSUME_TAC THENL
   [INDUCT_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES; EXP] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 * (23 + d) EXP 5` THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN
    REWRITE_TAC[ADD1] THEN MATCH_MP_TAC BEAL_BOSE_SEED_POW5_STEP THEN ARITH_TAC;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `m - 23`) THEN
    ASM_SIMP_TAC[ARITH_RULE `23 <= m ==> 23 + (m - 23) = m`]]);;

let BEAL_BOSE_SEED_TENDS_DIV_Q = prove
 (`!p. prime p
       ==> ((\b. b / &(beal_bose_seed_q p (beal_bose_seed_cutoff b))) ---> &0)
           at_posinfinity`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REALLIM_AT_POSINFINITY; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `&1 / e` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  ABBREV_TAC `M = (n:num) + 23` THEN
  EXISTS_TAC `&M pow 4` THEN X_GEN_TAC `b:real` THEN
  REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&M pow 4` THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
    ALL_TAC] THEN
  MP_TAC(SPEC `b:real` (CONJUNCT1 BEAL_BOSE_SEED_CUTOFF_BOUNDS)) THEN
  MP_TAC(SPEC `b:real` BEAL_BOSE_SEED_SQRT_SQRT_POW) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = beal_bose_seed_cutoff b` THEN
  DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&M <= sqrt(sqrt b)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RSQRT THEN MATCH_MP_TAC REAL_LE_RSQRT THEN
    REWRITE_TAC[REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(M:num) <= c` ASSUME_TAC THENL
   [SUBGOAL_THEN `&M < &c + &1` MP_TAC THENL
     [ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT] THEN ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `m = (c:num) + 1` THEN
  SUBGOAL_THEN `23 <= m /\ &1 < e * &m` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&1 / e < &m` MP_TAC THENL
     [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&n` THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `b < &m pow 4` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    EXPAND_TAC "m" THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    MATCH_MP_TAC REAL_POW_LT2 THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
    ASM_SIMP_TAC[SQRT_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&m pow 5 <= &(beal_bose_seed_q p c)` ASSUME_TAC THENL
   [REWRITE_TAC[beal_bose_seed_q; REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP m` THEN
    ASM_SIMP_TAC[BEAL_BOSE_SEED_POW5] THEN MATCH_MP_TAC EXP_MONO_LE_IMP THEN
    ASM_SIMP_TAC[PRIME_GE_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &m pow 4` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &(beal_bose_seed_q p c)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&m pow 5` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LT THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(b / &(beal_bose_seed_q p c)) = b / &(beal_bose_seed_q p c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
  MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `&m pow 4` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `e * &m pow 5` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `e * &m pow 5 = (e * &m) * &m pow 4` SUBST1_TAC THENL
     [CONV_TAC REAL_RING; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

type_invention_error := false;;
