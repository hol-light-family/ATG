(* ========================================================================= *)
(* Two lemmas on a field k of characteristic 0: its prime subfield is the    *)
(* field of fractions of the integers along ring_of_int k                    *)
(* (FIELD_OF_FRACTIONS_INTEGER_PRIME_SUBFIELD), and an element algebraic     *)
(* over the prime subfield has a multiple n x, n <> 0 a natural number, that *)
(* is integral over the integers                                             *)
(* (ALGEBRAIC_OVER_PRIME_SUBFIELD_NUM_INTEGRAL_MULTIPLE).                    *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 13 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Library/prime.ml";;
needs "Library/ringtheory.ml";;
needs "Library/fieldtheory.ml";;
needs "Multivariate/transcendentals.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "FLT/nonarchabv.ml";;
type_invention_error := true;;

let finiteplacelog_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General: a nonarchimedean f has f(n) or f(n + 1) >= 1 on integers.        *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM_SUC_MAX = prove
 (`!(k:A ring) (f:A->real) n.
        field k /\ nonarchimedean_absolute_value k f
        ==> &1 <= max (f(ring_of_num k n)) (f(ring_of_num k (n + 1)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
  SUBGOAL_THEN `(f:A->real)(ring_1 k) = &1` (SUBST1_TAC o SYM) THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN ASM_MESON_TAC[field]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 k = ring_add k (ring_of_num k (n + 1))
                          (ring_neg k (ring_of_num (k:A ring) n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`] RING_OF_NUM) THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `max ((f:A->real)(ring_of_num k (n + 1)))
                  (f(ring_neg k (ring_of_num k n)))` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN SIMP_TAC[RING_OF_NUM; RING_NEG];
    ASM_SIMP_TAC[ABSOLUTE_VALUE_NEG; RING_OF_NUM] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* General: if f(p) < 1 for a nonarchimedean f then f(q) = 1 for every       *)
(* q coprime to p (Bezout).                                                  *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM_COPRIME = prove
 (`!(k:A ring) (f:A->real) p q.
        field k /\ nonarchimedean_absolute_value k f /\
        f(ring_of_num k p) < &1 /\ coprime(p,q)
        ==> f(ring_of_num k q) = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
  SUBGOAL_THEN
   `!m n. (f:A->real)(ring_of_num k (m * n)) =
          f(ring_of_num k m) * f(ring_of_num k n)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM_MUL; ABSOLUTE_VALUE_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m n. (f:A->real)(ring_of_num k m) * f(ring_of_num k n) <=
          f(ring_of_num k m)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `ring_of_num (k:A ring) m`]
      ABSOLUTE_VALUE_POS) THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `n:num`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    MP_TAC(ISPECL [`(f:A->real)(ring_of_num k m)`;
                   `&1 - (f:A->real)(ring_of_num k n)`] REAL_LE_MUL) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `(x:real) <= &1 /\ &1 <= x ==> x = &1`) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [COPRIME_BEZOUT]) THEN
  REWRITE_TAC[ARITH_RULE `m - n = 1 <=> m = n + 1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num` (X_CHOOSE_THEN `y:num` MP_TAC)) THEN
  STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `q * y:num`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM_SUC_MAX);
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `p * y:num`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM_SUC_MAX)] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL t (ASSUME
   `!m n. (f:A->real)(ring_of_num k m) * f(ring_of_num k n) <=
          f(ring_of_num k m)`)))
   [[`p:num`; `x:num`]; [`p:num`; `y:num`];
    [`q:num`; `x:num`]; [`q:num`; `y:num`]] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* General: then f(n) = f(p) pow (index p n) for n <> 0 and p prime.         *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM_INDEX = prove
 (`!(k:A ring) (f:A->real) p n.
        field k /\ nonarchimedean_absolute_value k f /\ prime p /\
        f(ring_of_num k p) < &1 /\ ~(n = 0)
        ==> f(ring_of_num k n) = f(ring_of_num k p) pow (index p n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
  MP_TAC(SPECL [`n:num`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [SYM th])
   (ASSUME_TAC o REWRITE_RULE[ASSUME `~(n = 0)`]))) THEN
  SUBGOAL_THEN `~(ring_1 k = ring_0(k:A ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[field]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP; ABSOLUTE_VALUE_MUL;
               ABSOLUTE_VALUE_POW; RING_OF_NUM; RING_POW] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `p:num`; `m:num`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* General: Z -> Q is the fraction field of the prime subfield in            *)
(* characteristic 0.                                                         *)
(* ------------------------------------------------------------------------- *)

let FIELD_OF_FRACTIONS_INTEGER_PRIME_SUBFIELD = prove
 (`!k:A ring.
        field k /\ ring_char k = 0
        ==> field_of_fractions (integer_ring,subfield_generated k {})
                               (ring_of_int k)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[field_of_fractions; INTEGER_RING; IN_UNIV;
    FIELD_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism; RING_OF_INT_EQ_CHAR_0;
     RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
     RING_OF_INT_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRIME_SUBFIELD_CHAR_0; FORALL_IN_GSPEC;
               CONJUNCT2 SUBFIELD_GENERATED] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[ring_div] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_mul r y z = ring_1 r ==> ring_mul r y (ring_mul r x z) = (x:A)`)) THEN
  ASM_SIMP_TAC[RING_OF_INT; RING_INV; FIELD_MUL_RINV;
    RING_OF_INT_EQ_0_CHAR_0]);;

(* ------------------------------------------------------------------------- *)
(* General: an element algebraic over Q has a multiple n x, n <> 0 a         *)
(* natural number, that is integral over Z.                                  *)
(* ------------------------------------------------------------------------- *)

let ALGEBRAIC_OVER_PRIME_SUBFIELD_NUM_INTEGRAL_MULTIPLE = prove
 (`!k:A ring x.
     field k /\ ring_char k = 0 /\
     algebraic_over (subfield_generated k {},k) I x
     ==> ?n. ~(n = 0) /\
             integral_element (integer_ring,k) (ring_of_int k)
               (ring_mul k (ring_of_num k n) x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field_extension(subfield_generated k {},k) (I:A->A)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `ring_of_int(k:A ring)`; `I:A->A`; `x:A`]
    INTEGRAL_ELEMENT_DENOMINATOR) THEN
  ASM_SIMP_TAC[FIELD_OF_FRACTIONS_INTEGER_PRIME_SUBFIELD] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[field_extension; INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGER_RING; IN_UNIV; I_O_ID; I_THM] THEN
  ASM_SMT_TAC[INT_IMAGE; RING_OF_INT_NEG; RING_OF_INT_OF_NUM; algebraic_over;
    RING_MUL_LNEG; RING_NEG_NEG; RING_MUL; RING_OF_NUM; INTEGRAL_ELEMENT_NEG;
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

the_interface := finiteplacelog_saved_interface;;
