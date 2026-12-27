(* ========================================================================= *)
(* The width lemmas, for any ring and for the integers of a general number   *)
(* field K. The second argument of erh_width_le is a log width; it may be    *)
(* negative in this predicate (impose nonnegativity separately). General     *)
(* version of RH/rh_primes_digit_width.ml (K = Q, integers only).            *)
(*                                                                           *)
(* Encodings:                                                                *)
(*  - The lemmas up to ERH_WIDTH_LE_SUB_SAME are stated for any ring         *)
(*    r:A ring of Library/ringtheory.ml (HOL rings are commutative rings     *)
(*    with 1, which covers the uses: Z, O_K, K). Ring operations are         *)
(*    ring_0 r, ring_1 r, ring_add r, ring_mul r, ring_neg r, ring_sub r,    *)
(*    ring_of_num r, ring_of_int r; sums are ring_sum r s f over FINITE      *)
(*    sets s, with the number of terms CARD s and the real sums sum s. As    *)
(*    erh_width_le includes the carrier membership, the lemmas need no       *)
(*    carrier hypotheses.                                                    *)
(*  - ERH_WIDTH_LE_MAP takes a ring homomorphism f from r to s.              *)
(*  - The second width is named h' (k names the number field here).          *)
(*  - ERH_EXISTS_EMBEDDING_OF_RING_OF_INTEGERS: a ring homomorphism from     *)
(*    ring_of_integers k to complex_ring agrees on the integers with a ring  *)
(*    homomorphism from k to complex_ring.                                   *)
(*  - ERH_WIDTH_LE_EMBEDDING, _PLACE, _OF_EMBEDDING, _OF_PLACE are about the *)
(*    integers of k: the last two assume                                     *)
(*    x IN ring_carrier(ring_of_integers k); an infinite place is a          *)
(*    w IN infinite_places k, used as a function (ANT/infinite_places.ml).   *)
(*    The first two have no number_field hypothesis.                         *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 29 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ANT/infinite_places.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/nf_valuation.ml";;
needs "RH/rh_primes_digit_defs.ml";;
needs "RH/erh_primes_digit_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Basic facts on the complex ring used below.                               *)
(* ------------------------------------------------------------------------- *)

let ERH_WIDTH_LE_HOM_0 = prove
 (`!(r:A ring) emb.
        ring_homomorphism(r,complex_ring) emb ==> emb(ring_0 r) = Cx(&0)`,
  MESON_TAC[RING_HOMOMORPHISM_0; COMPLEX_RING_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The integers of k are closed under the operations of k.                   *)
(* ------------------------------------------------------------------------- *)

let ERH_RING_OF_INTEGERS_CLOSED = prove
 (`!(k:A ring) x y.
        x IN ring_carrier(ring_of_integers k) /\
        y IN ring_carrier(ring_of_integers k)
        ==> ring_add k x y IN ring_carrier(ring_of_integers k) /\
            ring_sub k x y IN ring_carrier(ring_of_integers k) /\
            ring_mul k x y IN ring_carrier(ring_of_integers k)`,
  ONCE_REWRITE_TAC[GSYM RING_OF_INTEGERS] THEN
  SIMP_TAC[RING_ADD; RING_SUB; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The carrier, monotonicity, zero and one, ring maps, naturals, products,   *)
(* sums.                                                                     *)
(* ------------------------------------------------------------------------- *)

let ERH_WIDTH_LE_IN_CARRIER = prove
 (`!(r:A ring) x h. erh_width_le r x h ==> x IN ring_carrier r`,
  SIMP_TAC[erh_width_le]);;

let ERH_WIDTH_LE_MONO = prove
 (`!(r:A ring) x h h'.
        erh_width_le r x h /\ h <= h' ==> erh_width_le r x h'`,
  REWRITE_TAC[erh_width_le] THEN
  MESON_TAC[REAL_LE_TRANS; REAL_EXP_MONO_LE]);;

let ERH_WIDTH_LE_ZERO = prove
 (`!(r:A ring) h. erh_width_le r (ring_0 r) h`,
  SIMP_TAC[erh_width_le; RING_0; ERH_WIDTH_LE_HOM_0; COMPLEX_NORM_CX;
           REAL_ABS_NUM; REAL_EXP_POS_LE]);;

let ERH_WIDTH_LE_ONE = prove
 (`!(r:A ring). erh_width_le r (ring_1 r) (&0)`,
  ASM_SMT_TAC[erh_width_le; RING_1; REAL_EXP_0; RING_HOMOMORPHISM_1;
    COMPLEX_RING_CLAUSES; COMPLEX_NORM_CX]);;

let ERH_WIDTH_LE_MAP = prove
 (`!(r:A ring) (s:B ring) f x h.
        erh_width_le r x h /\ ring_homomorphism(r,s) f
        ==> erh_width_le s (f x) h`,
  ASM_SMT_TAC[erh_width_le; RING_HOMOMORPHISM_IN_CARRIER; o_THM;
    RING_HOMOMORPHISM_COMPOSE]);;

let ERH_WIDTH_LE_NAT_CAST = prove
 (`!(r:A ring) n h. &n <= exp h ==> erh_width_le r (ring_of_num r n) h`,
  ASM_SMT_TAC[erh_width_le; RING_OF_NUM; RING_HOMOMORPHISM_RING_OF_NUM;
    COMPLEX_RING_OF_NUM; COMPLEX_NORM_CX]);;

let ERH_WIDTH_LE_MUL = prove
 (`!(r:A ring) x y h h'.
        erh_width_le r x h /\ erh_width_le r y h'
        ==> erh_width_le r (ring_mul r x y) (h + h')`,
  REWRITE_TAC[erh_width_le] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `emb:A->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_NORM_MUL; REAL_EXP_ADD] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE]);;

let ERH_WIDTH_LE_ADD_OF_LE = prove
 (`!(r:A ring) x y h h' u.
        erh_width_le r x h /\ erh_width_le r y h' /\ exp h + exp h' <= exp u
        ==> erh_width_le r (ring_add r x y) u`,
  REWRITE_TAC[erh_width_le] THEN ASM_SMT_TAC[RING_ADD; RING_HOMOMORPHISM_ADD;
    COMPLEX_RING_CLAUSES; NORM_TRIANGLE]);;

let ERH_WIDTH_LE_ADD_SAME = prove
 (`!(r:A ring) x y h.
        erh_width_le r x h /\ erh_width_le r y h
        ==> erh_width_le r (ring_add r x y) (h + log(&2))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ERH_WIDTH_LE_ADD_OF_LE THEN
  ASM_SMT_TAC[REAL_EXP_ADD; EXP_LOG]);;

let ERH_WIDTH_LE_ADD = prove
 (`!(r:A ring) x y h h'.
        erh_width_le r x h /\ erh_width_le r y h'
        ==> erh_width_le r (ring_add r x y) (max h h' + log(&2))`,
  ASM_SMT_TAC[ERH_WIDTH_LE_ADD_SAME; ERH_WIDTH_LE_MONO]);;

let ERH_WIDTH_LE_SUM_OF_LE = prove
 (`!(r:A ring) (f:B->A) (u:B->real) s h.
        FINITE s /\
        (!i. i IN s ==> erh_width_le r (f i) (u i)) /\
        sum s (\i. exp(u i)) <= exp h
        ==> erh_width_le r (ring_sum r s f) h`,
  REWRITE_TAC[erh_width_le] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RING_SUM] THEN X_GEN_TAC `emb:A->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th]) THEN
  ASM_SMT_TAC[COMPLEX_RING_SUM; VSUM_NORM_LE; o_THM]);;

let ERH_WIDTH_LE_SUM_OF_CARD = prove
 (`!(r:A ring) (f:B->A) s h h'.
        FINITE s /\
        (!i. i IN s ==> erh_width_le r (f i) h) /\
        &(CARD s) <= exp h'
        ==> erh_width_le r (ring_sum r s f) (h + h')`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ERH_WIDTH_LE_SUM_OF_LE THEN
  EXISTS_TAC `\i:B. (h:real)` THEN ASM_SIMP_TAC[SUM_CONST; REAL_EXP_ADD] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* Integers, negation and subtraction.                                       *)
(* ------------------------------------------------------------------------- *)

let ERH_WIDTH_LE_INT_CAST = prove
 (`!(r:A ring) n h.
        abs(real_of_int n) <= exp h ==> erh_width_le r (ring_of_int r n) h`,
  ASM_SMT_TAC[erh_width_le; RING_OF_INT; RING_HOMOMORPHISM_RING_OF_INT;
    COMPLEX_RING_OF_INT; COMPLEX_NORM_CX]);;

let ERH_WIDTH_LE_NEG = prove
 (`!(r:A ring) x h. erh_width_le r x h ==> erh_width_le r (ring_neg r x) h`,
  ASM_SMT_TAC[erh_width_le; RING_NEG; RING_HOMOMORPHISM_NEG; COMPLEX_RING_CLAUSES;
    NORM_NEG]);;

let ERH_WIDTH_LE_SUB = prove
 (`!(r:A ring) x y h h'.
        erh_width_le r x h /\ erh_width_le r y h'
        ==> erh_width_le r (ring_sub r x y) (max h h' + log(&2))`,
  ASM_SMT_TAC[ring_sub; ERH_WIDTH_LE_ADD; ERH_WIDTH_LE_NEG]);;

let ERH_WIDTH_LE_SUB_SAME = prove
 (`!(r:A ring) x y h.
        erh_width_le r x h /\ erh_width_le r y h
        ==> erh_width_le r (ring_sub r x y) (h + log(&2))`,
  ASM_SMT_TAC[ring_sub; ERH_WIDTH_LE_ADD_SAME; ERH_WIDTH_LE_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Integers of a number field: embeddings and infinite places.               *)
(* ------------------------------------------------------------------------- *)

let ERH_WIDTH_HOM_MONO_LEMMA = prove
 (`!(k:A ring) emb.
        number_field k /\
        ring_homomorphism(ring_of_integers k,complex_ring) emb
        ==> ring_monomorphism(ring_of_integers k,complex_ring) emb`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (ring_of_integers k)
            (ring_kernel(ring_of_integers k,complex_ring) (emb:A->complex))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL; EXTENSION; ring_kernel; IN_ELIM_THM;
      IN_SING] THEN
    ASM_SMT_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `ring_kernel(ring_of_integers k,complex_ring) (emb:A->complex)`]
    IDEAL_NORM_IN_IDEAL) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `ring_kernel(ring_of_integers k,complex_ring) (emb:A->complex)`]
    IDEAL_NORM_POS) THEN
  ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
  SPEC_TAC(`ideal_norm (ring_of_integers k)
             (ring_kernel(ring_of_integers k,complex_ring) (emb:A->complex))`,
           `n:num`) THEN
  GEN_TAC THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; COMPLEX_RING_OF_NUM;
    COMPLEX_RING_CLAUSES; CX_INJ]);;

let ERH_EXISTS_EMBEDDING_OF_RING_OF_INTEGERS = prove
 (`!(k:A ring) emb.
        number_field k /\
        ring_homomorphism(ring_of_integers k,complex_ring) emb
        ==> ?emb'. ring_homomorphism(k,complex_ring) emb' /\
                   !x. x IN ring_carrier(ring_of_integers k)
                       ==> emb' x = emb x`,
  ASM_SMT_TAC[FRACTION_FIELD_MAP; RING_OF_INTEGERS_FRACTION_FIELD;
    FIELD_COMPLEX_RING; ERH_WIDTH_HOM_MONO_LEMMA; I_THM;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let ERH_WIDTH_LE_EMBEDDING = prove
 (`!(k:A ring) x h emb.
        erh_width_le (ring_of_integers k) x h /\
        ring_homomorphism(k,complex_ring) emb
        ==> norm(emb x) <= exp h`,
  ASM_SMT_TAC[erh_width_le; ring_of_integers;
    RING_HOMOMORPHISM_FROM_SUBRING_GENERATED]);;

let ERH_WIDTH_LE_PLACE = prove
 (`!(k:A ring) x h w.
        erh_width_le (ring_of_integers k) x h /\ w IN infinite_places k
        ==> w x <= exp h`,
  REWRITE_TAC[infinite_places; IN_IMAGE; complex_embeddings; IN_ELIM_THM] THEN
  ASM_SMT_TAC[ERH_WIDTH_LE_EMBEDDING]);;

let ERH_WIDTH_LE_OF_EMBEDDING = prove
 (`!(k:A ring) x h.
        number_field k /\ x IN ring_carrier(ring_of_integers k) /\
        (!emb. ring_homomorphism(k,complex_ring) emb ==> norm(emb x) <= exp h)
        ==> erh_width_le (ring_of_integers k) x h`,
  ASM_SMT_TAC[erh_width_le; ERH_EXISTS_EMBEDDING_OF_RING_OF_INTEGERS]);;

let ERH_WIDTH_LE_PLACE_OF_EMBEDDING = prove
 (`!(k:A ring) emb.
        ring_homomorphism(k,complex_ring) emb
        ==> ?v. v IN infinite_places k /\
                !x. x IN ring_carrier k ==> norm(emb x) = v x`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\x:A. norm(RESTRICTION (ring_carrier k) (emb:A->complex) x)` THEN
  SIMP_TAC[RESTRICTION; infinite_places; IN_IMAGE] THEN
  EXISTS_TAC `RESTRICTION (ring_carrier k) (emb:A->complex)` THEN
  REWRITE_TAC[RESTRICTION; complex_embeddings; IN_ELIM_THM;
              RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_EQ; RESTRICTION]);;

let ERH_WIDTH_LE_OF_PLACE = prove
 (`!(k:A ring) x h.
        number_field k /\ x IN ring_carrier(ring_of_integers k) /\
        (!w. w IN infinite_places k ==> w x <= exp h)
        ==> erh_width_le (ring_of_integers k) x h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ERH_WIDTH_LE_OF_EMBEDDING THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `emb:A->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->real` STRIP_ASSUME_TAC o
    MATCH_MP ERH_WIDTH_LE_PLACE_OF_EMBEDDING) THEN
  ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]);;
