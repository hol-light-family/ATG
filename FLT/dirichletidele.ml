(* ========================================================================= *)
(* Dirichlet characters as idele class characters of rational_field.         *)
(*                                                                           *)
(* For a Dirichlet character c mod N (100/dirichlet.ml),                     *)
(* dirichlet_idele_char N c is the idele character x |-> c(r)^-1, r the unit *)
(* residue mod N of the idele x (FLT/ratidele.ml).                           *)
(*                                                                           *)
(* The main theorems: DIRICHLET_IDELE_CHAR_FINITE_ORDER (C2),                *)
(* HECKE_CHARACTER_RAT_EXISTS_ADMITS_MODULUS,                                *)
(* FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS and                    *)
(* FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR (C3-C5).                          *)
(* ========================================================================= *)
(* Pruned for this repository: 92 of the 110 theorems of this file are kept. *)

(* The interface at load time; the last line of the file restores it.        *)
let dirichletidele_iface0 = !the_interface;;

(* The needs of FLT/ load first; ANT/places.ml (for                          *)
(* RATIONAL_FIELD_COMPLEX_EMBEDDINGS) and 100/dirichlet.ml (which sets the   *)
(* complex priority) load after them, under prioritize_real, the_interface   *)
(* restored.                                                                 *)
needs "FLT/ratidele.ml";;
needs "FLT/heckechar.ml";;
needs "FLT/cft_descent.ml";;
let dirichletidele_saved_interface = !the_interface;;
prioritize_real();;
needs "ANT/places.ml";;
needs "100/dirichlet.ml";;
the_interface := dirichletidele_saved_interface;;

prioritize_real();;

(* D1 dirichlet_idele_char.                                                  *)
let dirichlet_idele_char = new_definition
 `dirichlet_idele_char (N:num) (c:num->complex)
    (x:real_adele) =
        complex_inv(c(num_of_int(rat_idele_unit_residue N x rem (&N:int))))`;;

(* H1 DIRICHLET_IDELE_CHAR_EQ_1: the character is 1 at an idele whose        *)
(* unit residue is 1 mod N.                                                  *)
let DIRICHLET_IDELE_CHAR_EQ_1 = prove
 (`!N (c:num->complex)
   (x:real_adele).
        ~(N = 0) /\ dirichlet_character N c /\
        (rat_idele_unit_residue N x == (&1:int)) (mod (&N:int))
        ==> dirichlet_idele_char N c x = Cx(&1)`,
  ASM_SMT_TAC[dirichlet_idele_char; COMPLEX_INV_1; DIRICHLET_CHARACTER_EQ_1;
    DIRICHLET_CHARACTER_CONG; num_congruent; INT_CONG_LREM]);;

let RAT_IDEAL_VALUATION_INDEX_LE = prove
 (`!N p. ~(N = 0) /\ prime p /\ p divides N
      ==> index p N <= ideal_valuation (ring_of_integers rational_field)
            (ideal_generated (ring_of_integers rational_field) {&p:real})
            (ideal_generated (ring_of_integers rational_field) {&N:real})`,
  REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP RAT_IDELE_PRIME_IDEAL_GENERATED (ASSUME `prime p`)) THEN
  ASM_SIMP_TAC[GSYM DEDEKIND_IN_IDEAL_POW_VALUATION; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
    RING_OF_INTEGERS_RATIONAL_FIELD; RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES; INTEGER_CLOSED;
    REAL_OF_NUM_EQ] THEN
  SIMP_TAC[IDEAL_POW_PRINCIPAL; RING_OF_INTEGERS_RATIONAL_FIELD;
           INTEGER_CLOSED] THEN
  ASM_SMT_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES; REAL_OF_NUM_POW;
    RING_OF_INTEGERS_RATIONAL_FIELD_IN_IDEAL_GENERATED; num_divides;
    PRIMEPOW_DIVIDES_INDEX]);;

let RAT_IDELE_UNIT_PADIC_AT_ONE = prove
 (`!N (v:real_finite_adele) p.
     ~(N = 0) /\ prime p /\ p divides N /\
     ring_unit (finite_adele_ring(ring_of_integers rational_field)) v /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\
          ~(P = {ring_0(ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P v =
              &0) /\
     (v (ideal_generated (ring_of_integers rational_field) {&p}) =
      ring_1(fraction_ring(adic_completion_ring (ring_of_integers
        rational_field)
                            (ideal_generated (ring_of_integers rational_field)
                              {&p}))) \/
      &(index p N) <=
      finite_adele_valuation (ring_of_integers rational_field)
       (ideal_generated (ring_of_integers rational_field) {&p})
       (ring_sub (finite_adele_ring (ring_of_integers rational_field)) v
                 (ring_1(finite_adele_ring (ring_of_integers
                   rational_field)))))
     ==> real_of_int(&1) IN
         rat_idele_unit_padic_at p (ring_1(infinite_adele_ring
           rational_field),v)
          (index p N)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(MATCH_MP RAT_IDELE_PRIME_IDEAL_GENERATED (ASSUME `prime p`)) THEN
  SUBGOAL_THEN
   `(v:real_finite_adele)
    (ideal_generated (ring_of_integers rational_field) {&p}) IN
    higher_units_at (ring_of_integers rational_field)
     (ideal_generated (ring_of_integers rational_field) {&p}) (index p N)`
  MP_TAC THENL
   [ASM_SIMP_TAC[HIGHER_UNITS_AT_FINITE_ADELE_VALUATION;
                 RATIONAL_INTEGERS_DEDEKIND_FRACTIONS];
    REWRITE_TAC[higher_units_at; IN_IMAGE; principal_units; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:num->real->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `rat_idele_unit_int_at
     (ideal_generated (ring_of_integers rational_field) {&p})
     (ring_1(infinite_adele_ring rational_field),
      (v:real_finite_adele)) = z` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_FRACTIONATE; ring_monomorphism; RING_UNIT_IN_CARRIER;
      RAT_IDELE_UNIT_INT_AT_FINITE_UNIT];
    ASM_SIMP_TAC[rat_idele_unit_padic_at]] THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`;
                 `ideal_generated (ring_of_integers rational_field)
                   {&p:real}`;
                 `index p N`] ADIC_COMPLETION_IDEAL_POW_SUBSET) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_sub (adic_completion_ring (ring_of_integers rational_field)
               (ideal_generated (ring_of_integers rational_field) {&p}))
     z (ring_1(adic_completion_ring (ring_of_integers rational_field)
               (ideal_generated (ring_of_integers rational_field)
                 {&p})))`) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`;
                 `ideal_generated (ring_of_integers rational_field)
                   {&p:real}`;
                 `index p N`]
                   RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`z:num->real->bool`;
     `ring_1(adic_completion_ring (ring_of_integers rational_field)
               (ideal_generated (ring_of_integers rational_field) {&p}))`]
      (MATCH_MP RING_HOMOMORPHISM_SUB th)) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th) THEN
    MP_TAC(CONJUNCT1(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]
      th))) THEN
  ASM_SMT_TAC[RING_SUB_EQ_0; RING_1; QUOTIENT_RING_0; RING_IDEAL_IDEAL_POW;
    QUOTIENT_RING_1; RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES;
    IN_RING_COSET_SELF; RING_UNIT_IN_CARRIER]);;

let RAT_IDELE_UNIT_RESIDUES_ONE = prove
 (`!N (v:real_finite_adele) p.
     ~(N = 0) /\ prime p /\ p divides N /\
     ring_unit (finite_adele_ring(ring_of_integers rational_field)) v /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\
          ~(P = {ring_0(ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P v =
              &0) /\
     (v (ideal_generated (ring_of_integers rational_field) {&p}) =
      ring_1(fraction_ring(adic_completion_ring (ring_of_integers
        rational_field)
                            (ideal_generated (ring_of_integers rational_field)
                              {&p}))) \/
      &(index p N) <=
      finite_adele_valuation (ring_of_integers rational_field)
       (ideal_generated (ring_of_integers rational_field) {&p})
       (ring_sub (finite_adele_ring (ring_of_integers rational_field)) v
                 (ring_1(finite_adele_ring (ring_of_integers
                   rational_field)))))
     ==> rat_idele_unit_residues N
          (ring_1(infinite_adele_ring rational_field),v) p = &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP RAT_IDELE_UNIT_PADIC_AT_ONE th)
    THEN MP_TAC th) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `1 < p EXP index p N` ASSUME_TAC THENL
   [MP_TAC(SPECL [`N:num`; `p:num`; `1`] PRIMEPOW_DIVIDES_INDEX) THEN
    ASM_SMT_TAC[PRIME_GE_2; EXP_1; LTE_TRANS; LE_EXP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`;
    `(ideal_generated (ring_of_integers rational_field) {&p:real})`;
    `(rat_idele_unit_padic_at p (ring_1(infinite_adele_ring
    rational_field),v))`]
    ADIC_COMPLETION_RING_COMPONENTS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IDEAL_GENERATED; rat_idele_unit_padic_at;
     RAT_IDELE_UNIT_INT_AT_FINITE_UNIT; RING_UNIT_IN_CARRIER; RAT_IDELE_PRIME_IDEALS];
    DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC o SPEC `index p N` o
               CONJUNCT1)] THEN
  ASM_REWRITE_TAC[rat_idele_unit_residues; RESTRICTION; IN_ELIM_THM] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `m:int` THEN BETA_TAC THEN EQ_TAC THENL
   [ALL_TAC; ASM_SMT_TAC[]] THEN
  STRIP_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN
  EXISTS_TAC `&(p EXP index p N):int` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS_RATIONAL_FIELD]) THEN
  SUBGOAL_THEN
    `ring_coset (ring_of_integers rational_field) (ideal_pow (ring_of_integers
    rational_field) (ideal_generated (ring_of_integers rational_field)
    {&p:real}) (index p N)) (real_of_int m) =
                ring_coset (ring_of_integers rational_field) (ideal_pow
                  (ring_of_integers rational_field) (ideal_generated
                  (ring_of_integers rational_field) {&p:real}) (index p N))
                  (real_of_int(&1))` MP_TAC THENL
   [ASM_SMT_TAC[IN_RING_COSET; RING_IDEAL_IDEAL_POW; INTEGER_REAL_OF_INT;
     RING_OF_INTEGERS_RATIONAL_FIELD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_POW; RING_OF_INTEGERS_RATIONAL_FIELD;
    INTEGER_REAL_OF_INT; IDEAL_POW_PRINCIPAL; INTEGER_CLOSED;
    RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES; GSYM int_sub_th; REAL_OF_NUM_POW;
    RING_OF_INTEGERS_RATIONAL_FIELD_IN_IDEAL_GENERATED] THEN
  CONV_TAC INTEGER_RULE);;

let DIVIDES_PRIME_POWER_INDEX = prove
 (`!N n. ~(N = 0) /\
         (!p. prime p /\ p divides N ==> p EXP index p N divides n)
         ==> N divides n`,
  ASM_SMT_TAC[DIVIDES_INDEX; PRIMEPOW_DIVIDES_INDEX; PRIME_1; INDEX_ZERO]);;

let INT_CONG_1_PRIME_POWERS = prove
 (`!N (r:int). ~(N = 0) /\
         (!p. prime p /\ p divides N ==> r rem &(p EXP index p N) = &1)
         ==> (r == &1) (mod &N)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `N divides num_of_int(abs(r - &1:int))` MP_TAC THENL
   [MATCH_MP_TAC DIVIDES_PRIME_POWER_INDEX THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SIMP_TAC[num_divides; INT_OF_NUM_OF_INT; INT_ABS_POS; INT_DIVIDES_RABS] THEN
    MP_TAC(SPECL [`r:int`; `r:int`; `&(p EXP index p N):int`]
                 INT_CONG_RREM) THEN
    ASM_SIMP_TAC[INTEGER_RULE `!x n:int. (x == x) (mod n)`] THEN
    REWRITE_TAC[int_congruent; int_divides] THEN MESON_TAC[];
    ASM_SMT_TAC[num_divides; INT_DIVIDES_RABS; int_congruent;
      int_divides]]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_IM0 = prove
 (`!z:(real->complex)->complex.
        z IN ring_carrier(infinite_adele_ring rational_field)
        ==> Im(z (RESTRICTION (ring_carrier rational_field) Cx)) = &0`,
  GEN_TAC THEN REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `RESTRICTION (ring_carrier rational_field) Cx`
    o CONJUNCT2) THEN
  REWRITE_TAC[RATIONAL_FIELD_CX_COMPLEX_EMBEDDING] THEN
  ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION; o_THM; CNJ_CX; REAL_CNJ; real]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_COORD_MUL = prove
 (`!x y:real_adele.
     x IN ring_carrier(adele_ring rational_field) /\
     y IN ring_carrier(adele_ring rational_field)
     ==> rat_idele_arch_coord (ring_mul (adele_ring rational_field) x y) =
         rat_idele_arch_coord x * rat_idele_arch_coord y`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC
   [`a:(real->complex)->complex`; `b:real_finite_adele`; `c:(real->complex)->complex`;
    `d:real_finite_adele`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `a:(real->complex)->complex` DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_IM0) THEN
  MP_TAC(SPEC `c:(real->complex)->complex` DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_IM0) THEN
  ASM_REWRITE_TAC[rat_idele_arch_coord; INFINITE_ADELE_RING; RESTRICTION;
                  RATIONAL_FIELD_CX_COMPLEX_EMBEDDING] THEN
  ASM_SMT_TAC[complex_mul; RE]);;

let RAT_IDELE_ARCH_COORD_NONZERO = prove
 (`!x:real_adele.
     ring_unit (adele_ring rational_field) x
     ==> ~(rat_idele_arch_coord x = &0)`,
  ASM_SMT_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_INFINITE_ADELE_RING;
    rat_idele_arch_coord; DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_IM0;
    RATIONAL_FIELD_CX_COMPLEX_EMBEDDING; COMPLEX_EQ; RE_CX; IM_CX]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_SIGN_MUL = prove
 (`!x y:real_adele.
     ring_unit (adele_ring rational_field) x /\
     ring_unit (adele_ring rational_field) y
     ==> rat_idele_arch_sign (ring_mul (adele_ring rational_field) x y) =
         rat_idele_arch_sign x * rat_idele_arch_sign y`,
  ASM_SMT_TAC[rat_idele_arch_sign; DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_COORD_MUL;
    RING_UNIT_IN_CARRIER; RAT_IDELE_ARCH_COORD_NONZERO; REAL_MUL_POS_LT]);;

let RAT_DEDEKIND_VALUATION_QUOTIENT_CHAR = prove
 (`!P Q. prime_ideal (ring_of_integers rational_field) P /\
         ~(P = {ring_0(ring_of_integers rational_field)}) /\
         prime_ideal (ring_of_integers rational_field) Q /\
         ~(Q = {ring_0(ring_of_integers rational_field)})
         ==> dedekind_valuation (ring_of_integers rational_field,
             rational_field)
               I P (&(ring_char(quotient_ring
                       (ring_of_integers rational_field) Q))) =
             if Q = P then &1 else &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?q. prime q /\
                    Q = ideal_generated (ring_of_integers rational_field)
                          {&q:real}`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RAT_IDELE_PRIME_IDEALS]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_QUOTIENT_CHAR] THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                 `I:real->real`; `P:real->bool`; `&q:real`]
                DEDEKIND_VALUATION_IMAGE) THEN
  ASM_SMT_TAC[I_THM; RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_CLOSED;
    RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES; field_of_fractions;
    RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; PRIME_IMP_NZ; IDEAL_VALUATION_PRIME]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_VAL_ZPOW = prove
 (`!P t (n:int).
     prime_ideal (ring_of_integers rational_field) P /\
     ~(P = {ring_0(ring_of_integers rational_field)}) /\
     rational t /\ ~(t = &0)
     ==> dedekind_valuation (ring_of_integers rational_field,rational_field)
           I P (t zpow n) =
         n * dedekind_valuation
               (ring_of_integers rational_field,rational_field) I P t`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[real_zpow; DEDEKIND_VALUATION_INV;
    RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD;
    RATIONAL_CLOSED; REAL_POW_EQ_0; RATIONAL_FIELD_OPS; DEDEKIND_VALUATION_POW]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_VAL_PRODUCT = prove
 (`!P (s:(real->bool)->bool) (f:(real->bool)->real).
     prime_ideal (ring_of_integers rational_field) P /\
     ~(P = {ring_0(ring_of_integers rational_field)}) /\
     FINITE s /\ (!i. i IN s ==> rational(f i) /\ ~(f i = &0))
     ==> rational(product s f) /\ ~(product s f = &0) /\
         dedekind_valuation (ring_of_integers rational_field,rational_field)
           I P (product s f) =
         isum s (\i. dedekind_valuation
                      (ring_of_integers rational_field,rational_field)
                      I P (f i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:(real->bool)->bool`,`s:(real->bool)->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[PRODUCT_CLAUSES; ISUM_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_SMT_TAC[RATIONAL_CLOSED; DEDEKIND_VALUATION_1;
    RATIONAL_FIELD_CLAUSES; field_of_fractions; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
    DEDEKIND_VALUATION_MUL; REAL_ENTIRE; IN_RATIONAL_FIELD]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHAR_FACTOR = prove
 (`!Q (n:int).
     prime_ideal (ring_of_integers rational_field) Q /\
     ~(Q = {ring_0(ring_of_integers rational_field)})
     ==> rational(&(ring_char(quotient_ring
                    (ring_of_integers rational_field) Q)) zpow n) /\
         ~(&(ring_char(quotient_ring
                (ring_of_integers rational_field) Q)) zpow n = &0)`,
  ASM_SMT_TAC[RAT_IDELE_PRIME_IDEALS; RING_OF_INTEGERS_RATIONAL_FIELD_QUOTIENT_CHAR; REAL_ZPOW_EQ_0;
    PRIME_IMP_NZ; real_zpow; RATIONAL_CLOSED]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_VAL_RHO = prove
 (`!x:real_adele P.
     ring_unit (adele_ring rational_field) x /\
     prime_ideal (ring_of_integers rational_field) P /\
     ~(P = {ring_0(ring_of_integers rational_field)})
     ==> rational(rat_idele_normalizer x) /\
         ~(rat_idele_normalizer x = &0) /\
         dedekind_valuation (ring_of_integers rational_field,rational_field)
           I P (rat_idele_normalizer x) =
         finite_adele_valuation (ring_of_integers rational_field) P (SND x)`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
  MAP_EVERY X_GEN_TAC
   [`a:(real->complex)->complex`; `b:real_finite_adele`; `P:real->bool`] THEN
  STRIP_TAC THEN REWRITE_TAC[rat_idele_normalizer] THEN
  MP_TAC(ISPECL
   [`P:real->bool`;
    `{P | prime_ideal (ring_of_integers rational_field) P /\
          ~(P = {ring_0(ring_of_integers rational_field)}) /\
          ~(finite_adele_valuation (ring_of_integers rational_field) P
             (b:real_finite_adele) =
            &0)}`;
    `\P. &(ring_char(quotient_ring (ring_of_integers rational_field) P)) zpow
         finite_adele_valuation (ring_of_integers rational_field) P
          (b:real_finite_adele)`]
   DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_VAL_PRODUCT) THEN
  ASM_SIMP_TAC[FINITE_ADELE_VALUATION_FINITE; IN_ELIM_THM;
               DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHAR_FACTOR;
               RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `isum {P | prime_ideal (ring_of_integers rational_field) P /\
              ~(P = {ring_0(ring_of_integers rational_field)}) /\
              ~(finite_adele_valuation (ring_of_integers rational_field) P
                 (b:real_finite_adele) =
                &0)}
     (\Q. dedekind_valuation (ring_of_integers rational_field,rational_field)
            I P (&(ring_char(quotient_ring
                     (ring_of_integers rational_field) Q)) zpow
                 finite_adele_valuation (ring_of_integers rational_field) Q
                     b)) =
    finite_adele_valuation (ring_of_integers rational_field) P b`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `isum {P | prime_ideal (ring_of_integers rational_field) P /\
                ~(P = {ring_0(ring_of_integers rational_field)}) /\
                ~(finite_adele_valuation (ring_of_integers rational_field) P
                   (b:real_finite_adele)
                       =
                  &0)}
       (\Q. if Q = P
            then finite_adele_valuation (ring_of_integers rational_field) P b
            else &0)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ISUM_EQ; RAT_DEDEKIND_VALUATION_QUOTIENT_CHAR; RAT_IDELE_PRIME_IDEALS;
       RING_OF_INTEGERS_RATIONAL_FIELD_QUOTIENT_CHAR; PRIME_IMP_NZ;
       DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_VAL_ZPOW; RATIONAL_NUM];
      ASM_SMT_TAC[ISUM_DELTA]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RATIONAL_CLOSED; DEDEKIND_VALUATION_NEG; RATIONAL_FIELD_CLAUSES;
    IN_RATIONAL_FIELD; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; field_of_fractions;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; rat_idele_arch_sign]);;

let RAT_IDELE_NORMALIZER_NONZERO = prove
 (`!x. ring_unit (adele_ring rational_field) x
       ==> rational(rat_idele_normalizer x) /\ ~(rat_idele_normalizer x = &0)`,
  ASM_SMT_TAC[DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_VAL_RHO; RAT_IDELE_PRIME_IDEALS; PRIME_2]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_VAL_INTEGER = prove
 (`!x. rational x /\ ~(x = &0) /\
       (!P. prime_ideal (ring_of_integers rational_field) P /\
            ~(P = {ring_0(ring_of_integers rational_field)})
            ==> &0 <= dedekind_valuation
                        (ring_of_integers rational_field,rational_field)
                        I P x)
       ==> integer x`,
  ASM_SMT_TAC[RING_OF_S_INTEGERS_EMPTY; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; IMAGE_I;
    RING_OF_INTEGERS_RATIONAL_FIELD; ring_of_s_integers; SUBRING_GENERATED_INC_GEN;
      IN_RATIONAL_FIELD]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RAT_EQ = prove
 (`!s t. rational s /\ ~(s = &0) /\ rational t /\ ~(t = &0) /\
         (&0 < s <=> &0 < t) /\
         (!P. prime_ideal (ring_of_integers rational_field) P /\
              ~(P = {ring_0(ring_of_integers rational_field)})
              ==> dedekind_valuation
                    (ring_of_integers rational_field,rational_field) I P s =
                  dedekind_valuation
                    (ring_of_integers rational_field,rational_field) I P t)
         ==> s = t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. rational x /\ ~(x = &0) /\ rational y /\ ~(y = &0) /\
          (!P. prime_ideal (ring_of_integers rational_field) P /\
               ~(P = {ring_0(ring_of_integers rational_field)})
               ==> dedekind_valuation
                     (ring_of_integers rational_field,rational_field) I P x =
                   dedekind_valuation
                     (ring_of_integers rational_field,rational_field) I P y)
          ==> &1 <= abs(x / y)`
  (fun th -> MP_TAC(SPECL [`s:real`; `t:real`] th) THEN
             MP_TAC(SPECL [`t:real`; `s:real`] th)) THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_ABS_INTEGER_LEMMA THEN
    ASM_REWRITE_TAC[REAL_DIV_EQ_0] THEN MATCH_MP_TAC
      DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_VAL_INTEGER THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_DIV_EQ_0; real_div] THEN
    X_GEN_TAC `P:real->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                   `I:real->real`; `P:real->bool`; `x:real`; `inv y:real`]
                  DEDEKIND_VALUATION_MUL) THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                   `I:real->real`; `P:real->bool`; `y:real`]
                  DEDEKIND_VALUATION_INV) THEN
    ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
                 RATIONAL_FIELD_CLAUSES;
                 RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD; RATIONAL_CLOSED;
                 REAL_INV_EQ_0] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_ABS_DIV; REAL_LE_RDIV_EQ; REAL_ABS_NZ]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RHO_POS = prove
 (`!x:real_adele.
     ring_unit (adele_ring rational_field) x
     ==> &0 < rat_idele_arch_sign x * rat_idele_normalizer x`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
  MAP_EVERY X_GEN_TAC
   [`a:(real->complex)->complex`; `b:real_finite_adele`] THEN
  STRIP_TAC THEN REWRITE_TAC[rat_idele_normalizer] THEN
  ASM_SMT_TAC[PRODUCT_POS_LT; FINITE_ADELE_VALUATION_FINITE; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
    RAT_IDELE_PRIME_IDEALS; RING_OF_INTEGERS_RATIONAL_FIELD_QUOTIENT_CHAR; real_zpow;
    REAL_LT_INV_EQ; REAL_POW_LT; PRIME_IMP_NZ; rat_idele_arch_sign]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RHO_MUL = prove
 (`!x y:real_adele.
     ring_unit (adele_ring rational_field) x /\
     ring_unit (adele_ring rational_field) y
     ==> rat_idele_normalizer (ring_mul (adele_ring rational_field) x y) =
         rat_idele_normalizer x * rat_idele_normalizer y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RAT_EQ THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_ENTIRE; RAT_IDELE_NORMALIZER_NONZERO; RING_UNIT_MUL] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_SIGN_MUL;
     DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RHO_POS; REAL_MUL_POS_LT; RING_UNIT_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `P:real->bool` THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `finite_adele_valuation (ring_of_integers rational_field) P
      (SND(x:real_adele)) +
    finite_adele_valuation (ring_of_integers rational_field) P
      (SND(y:real_adele))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_VAL_RHO; RING_UNIT_MUL] THEN
    SUBGOAL_THEN
     `!u v:real_adele.
        SND(ring_mul (adele_ring rational_field) u v) =
        ring_mul (finite_adele_ring(ring_of_integers rational_field))
                 (SND u) (SND v)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING];
      ALL_TAC] THEN
    ASM_SMT_TAC[FINITE_ADELE_VALUATION_MUL; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
      RING_UNIT_IN_CARRIER; FINITE_IDELE_COMPONENT_NONZERO; ADELE_RING_UNIT_SND];
    ASM_SMT_TAC[DEDEKIND_VALUATION_MUL; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
      RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD;
        DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_VAL_RHO]]);;

let RAT_ADELE_MAP_UNIT = prove
 (`!q. rational q /\ ~(q = &0)
       ==> ring_unit (adele_ring rational_field) (adele_map rational_field q)`,
  ASM_SMT_TAC[RING_UNIT_ADELE_MAP; NUMBER_FIELD_RATIONAL_FIELD; FIELD_UNIT; FIELD_RATIONAL_FIELD;
    RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RHO_PRINCIPAL = prove
 (`!q. rational q /\ ~(q = &0)
       ==> rat_idele_normalizer (adele_map rational_field q) = q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`adele_map rational_field q`;
                 `ideal_generated (ring_of_integers rational_field)
                    {&2:real}`] DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_VAL_RHO) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RAT_IDELE_PRIME_IDEALS; RAT_ADELE_MAP_UNIT] THEN MESON_TAC[PRIME_2];
    STRIP_TAC] THEN
  SUBGOAL_THEN `rat_idele_arch_coord (adele_map rational_field q) = q`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[rat_idele_arch_coord; adele_map; infinite_adele_map; RESTRICTION;
      RATIONAL_FIELD_CX_COMPLEX_EMBEDDING; IN_RATIONAL_FIELD; RE_CX];
    ALL_TAC] THEN
  ASM_SMT_TAC[DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RAT_EQ;
    DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RHO_POS; rat_idele_arch_sign;
    DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_VAL_RHO; adele_map; FINITE_ADELE_VALUATION_MAP;
    RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD;
      RAT_ADELE_MAP_UNIT]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_EQ = prove
 (`!N x y:real_adele.
     (!P. prime_ideal (ring_of_integers rational_field) P /\
          ~(P = {ring_0(ring_of_integers rational_field)})
          ==> rat_idele_unit_at P x = rat_idele_unit_at P y)
     ==> rat_idele_unit_residue N x = rat_idele_unit_residue N y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rat_idele_unit_residues N x = rat_idele_unit_residues N y`
   (fun th -> REWRITE_TAC[rat_idele_unit_residue; th]) THEN
  REWRITE_TAC[rat_idele_unit_residues; FUN_EQ_THM; RESTRICTION; IN_ELIM_THM]
  THEN X_GEN_TAC `p:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `rat_idele_unit_at (ideal_generated (ring_of_integers rational_field)
                         {&p}) x =
    rat_idele_unit_at (ideal_generated (ring_of_integers rational_field)
                         {&p}) y`
   (fun th -> REWRITE_TAC[rat_idele_unit_padic_at; rat_idele_unit_int_at; th])
  THEN ASM_SMT_TAC[RAT_IDELE_PRIME_IDEALS]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_FIN_OPS_AT = prove
 (`!(r:A ring) a b P.
     prime_ideal r P /\ ~(P = {ring_0 r})
     ==> ring_mul (finite_adele_ring r) a b P =
         ring_mul (fraction_ring(adic_completion_ring r P)) (a P) (b P) /\
         (ring_unit (finite_adele_ring r) a
          ==> ring_inv (finite_adele_ring r) a P =
              ring_inv (fraction_ring(adic_completion_ring r P)) (a P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c d. ring_mul (finite_adele_ring(r:A ring)) c d (P:A->bool) =
          ring_mul (fraction_ring(adic_completion_ring r P)) (c P) (d P)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM];
    ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`finite_adele_ring(r:A ring)`; `a:finite_adele`] RING_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `P:A->bool`) THEN
  ASM_REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_RINV_UNIQUE; ADELICGL2_FINITE_ADELE_EVAL; RING_INV; RING_UNIT_IN_CARRIER]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_FIN_UNIT_AT = prove
 (`!(r:A ring) a P.
     ring_unit (finite_adele_ring r) a /\
     prime_ideal r P /\ ~(P = {ring_0 r})
     ==> ring_unit (fraction_ring(adic_completion_ring r P)) (a P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(finite_adele_ring(r:A ring))
        ==> z (P:A->bool) IN
            ring_carrier(fraction_ring(adic_completion_ring r P))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:finite_adele`;
                 `ring_inv (finite_adele_ring r) (a:finite_adele)`;
                 `P:A->bool`] DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_FIN_OPS_AT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ring_unit] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  EXISTS_TAC `ring_inv (finite_adele_ring r) (a:finite_adele) (P:A->bool)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_INV; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_mul (finite_adele_ring (r:A ring)) a
      (ring_inv (finite_adele_ring r) a) (P:A->bool) =
    ring_mul (fraction_ring (adic_completion_ring r P)) (a P)
      (ring_inv (finite_adele_ring r) a P)` THEN
  ASM_SIMP_TAC[RING_MUL_RINV; FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_UNIT_AT_PRINCIPAL = prove
 (`!q P. rational q /\ ~(q = &0) /\
         prime_ideal (ring_of_integers rational_field) P /\
         ~(P = {ring_0(ring_of_integers rational_field)})
         ==> rat_idele_unit_at P (adele_map rational_field q) =
             ring_1(fraction_ring(adic_completion_ring
                                   (ring_of_integers rational_field) P))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rat_idele_unit_at; DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RHO_PRINCIPAL; adele_map;
    ring_div] THEN
  MATCH_MP_TAC RING_MUL_RINV THEN
  MATCH_MP_TAC DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_FIN_UNIT_AT THEN ASM_REWRITE_TAC[ETA_AX] THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                 `I:real->real`] GROUP_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; group_homomorphism;
              SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
  ASM_SMT_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_ONE = prove
 (`!N. ~(N = 0)
       ==> (rat_idele_unit_residue N
              (ring_1(infinite_adele_ring rational_field),
           ring_1(finite_adele_ring(ring_of_integers rational_field))) == &1)
               (mod &N)`,
  ASM_SIMP_TAC[INT_CONG_1_PRIME_POWERS; RAT_IDELE_UNIT_RESIDUES_ONE; RING_UNIT_1;
    RAT_IDELE_PRIME_IDEAL_GENERATED; FINITE_ADELE_VALUATION_1; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
    FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM; RAT_IDELE_UNIT_RESIDUE; RING_1]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_PRINCIPAL = prove
 (`!N q. ~(N = 0) /\ rational q /\ ~(q = &0)
         ==> (rat_idele_unit_residue N (adele_map rational_field q) == &1)
             (mod &N)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rat_idele_unit_residue N (adele_map rational_field q) =
    rat_idele_unit_residue N
          (ring_1(infinite_adele_ring rational_field),
           ring_1(finite_adele_ring(ring_of_integers rational_field)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_EQ THEN
    ASM_SIMP_TAC[DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_UNIT_AT_PRINCIPAL;
      RAT_IDELE_UNIT_AT_FINITE_UNIT; RING_1; FINITE_ADELE_VALUATION_1;
      RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM];
    ASM_SIMP_TAC[DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_ONE]]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_FRACT_INJ = prove
 (`!(r:A ring) a b.
     a IN ring_carrier r /\ b IN ring_carrier r /\
     ring_fractionate r {x | ring_regular r x} a =
     ring_fractionate r {x | ring_regular r x} b
     ==> a = b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_sub r a b:A`] RING_FRACTIONATE_EQ_0) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_FRACTIONATE
           (SPEC_ALL RING_MULTSYS_REGULAR)) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_SUB; fraction_ring; RING_SUB_REFL; ring_homomorphism]);;

let RAT_FINITE_IDELE_VALUATION_MUL_0 = prove
 (`!(u:real_finite_adele) w.
     ring_unit (finite_adele_ring(ring_of_integers rational_field)) u /\
     ring_unit (finite_adele_ring(ring_of_integers rational_field)) w /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\
          ~(P = {ring_0 (ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P u =
              &0) /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\
          ~(P = {ring_0 (ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P w =
              &0)
     ==> !Q. prime_ideal (ring_of_integers rational_field) Q /\
             ~(Q = {ring_0 (ring_of_integers rational_field)})
             ==> finite_adele_valuation (ring_of_integers rational_field) Q
                  (ring_mul (finite_adele_ring(ring_of_integers
                     rational_field)) u w) = &0`,
  SIMP_TAC[FINITE_IDELE_VALUATION_MUL; INT_ADD_LID;
           RATIONAL_INTEGERS_DEDEKIND_FRACTIONS]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_UNIT_INT_MUL = prove
 (`!(u:real_finite_adele) w P.
     ring_unit (finite_adele_ring(ring_of_integers rational_field)) u /\
         ring_unit (finite_adele_ring(ring_of_integers rational_field)) w /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\ ~(P = {ring_0
         (ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P u =
              &0) /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\ ~(P = {ring_0
         (ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P w =
              &0) /\
     prime_ideal (ring_of_integers rational_field) P /\ ~(P = {ring_0
         (ring_of_integers rational_field)})
     ==> rat_idele_unit_int_at P (ring_1(infinite_adele_ring rational_field),
         ring_mul (finite_adele_ring(ring_of_integers rational_field)) u w) =
         ring_mul (adic_completion_ring (ring_of_integers rational_field)
             (P:real->bool)) (rat_idele_unit_int_at P
                 (ring_1(infinite_adele_ring rational_field),u))
                     (rat_idele_unit_int_at P (ring_1(infinite_adele_ring
                         rational_field),w))`,
  ASM_SMT_TAC[RAT_FINITE_IDELE_VALUATION_MUL_0; RAT_IDELE_UNIT_INT_AT_FINITE_UNIT;
    RING_UNIT_IN_CARRIER; RING_MUL; DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_FRACT_INJ;
    RING_HOMOMORPHISM_FRACTIONATE; RING_MULTSYS_REGULAR; RING_HOMOMORPHISM_MUL;
    DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_FIN_OPS_AT; fraction_ring]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_COSET_INT = prove
 (`!p e m m'.
     prime p
     ==> (real_of_int m' IN
          ring_coset (ring_of_integers rational_field)
            (ideal_pow (ring_of_integers rational_field)
               (ideal_generated (ring_of_integers rational_field) {&p}) e)
            (real_of_int m) <=>
          (m' == m) (mod &(p EXP e)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[IN_RING_COSET; RING_OF_INTEGERS_RATIONAL_FIELD;
    INTEGER_REAL_OF_INT; IDEAL_POW_PRINCIPAL; INTEGER_CLOSED; RING_COSET_EQ;
    RING_IDEAL_IDEAL_GENERATED; RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES; GSYM int_sub_th;
    REAL_OF_NUM_POW; RING_OF_INTEGERS_RATIONAL_FIELD_IN_IDEAL_GENERATED] THEN
  CONV_TAC INTEGER_RULE);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_PADIC_COMPONENT = prove
 (`!p e (y:num->real->bool) m.
     y IN ring_carrier(adic_completion_ring (ring_of_integers rational_field)
            (ideal_generated (ring_of_integers rational_field) {&p})) /\
     real_of_int m IN y e
     ==> y e = ring_coset (ring_of_integers rational_field)
                 (ideal_pow (ring_of_integers rational_field)
                    (ideal_generated (ring_of_integers rational_field) {&p})
                    e)
                 (real_of_int m)`,
  ASM_SMT_TAC[ADIC_COMPLETION_RING_COMPONENTS; RING_IDEAL_IDEAL_GENERATED; IN_RING_COSET;
    RING_IDEAL_IDEAL_POW; RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_REAL_OF_INT]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUES_MUL = prove
 (`!N (u:real_finite_adele) w p.
     ~(N = 0) /\ ring_unit (finite_adele_ring(ring_of_integers
         rational_field)) u /\ ring_unit (finite_adele_ring(ring_of_integers
             rational_field)) w /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\ ~(P = {ring_0
         (ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P u =
              &0) /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\ ~(P = {ring_0
         (ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P w =
              &0) /\
     prime p /\ p divides N
     ==> (rat_idele_unit_residues N (ring_1(infinite_adele_ring
         rational_field),ring_mul (finite_adele_ring(ring_of_integers
             rational_field)) u w) p ==
          rat_idele_unit_residues N (ring_1(infinite_adele_ring
              rational_field),u) p *
          rat_idele_unit_residues N (ring_1(infinite_adele_ring
              rational_field),w) p) (mod &(p EXP index p N))`,
  REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP RAT_IDELE_PRIME_IDEAL_GENERATED (ASSUME `prime p`)) THEN
  MP_TAC(SPEC_ALL RAT_FINITE_IDELE_VALUATION_MUL_0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!v. ring_unit (finite_adele_ring(ring_of_integers rational_field)) v /\
        (!Q. prime_ideal (ring_of_integers rational_field) Q /\ ~(Q = {ring_0
            (ring_of_integers rational_field)})
             ==> finite_adele_valuation (ring_of_integers rational_field) Q v
                 = &0)
        ==> rat_idele_unit_int_at (ideal_generated (ring_of_integers
            rational_field) {&p}) (ring_1(infinite_adele_ring rational_field),
                v) IN ring_carrier (adic_completion_ring (ring_of_integers
                    rational_field) (ideal_generated (ring_of_integers
                        rational_field) {&p})) /\
            real_of_int(rat_idele_unit_residues N (ring_1(infinite_adele_ring
                rational_field),v) p) IN
            rat_idele_unit_int_at (ideal_generated (ring_of_integers
                rational_field) {&p}) (ring_1(infinite_adele_ring
                    rational_field),v) (index p N)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RAT_IDELE_UNIT_INT_AT_FINITE_UNIT; RAT_IDELE_UNIT_RESIDUES;
                 RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `u:real_finite_adele`) THEN
  FIRST_ASSUM(MP_TAC o SPEC `w:real_finite_adele`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul (finite_adele_ring(ring_of_integers
      rational_field)) u w`) THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_UNIT_INT_MUL] THEN
  SPEC_TAC(`rat_idele_unit_residues N (ring_1(infinite_adele_ring
      rational_field),ring_mul (finite_adele_ring(ring_of_integers
          rational_field)) u w) p`,`c:int`) THEN
  SPEC_TAC(`rat_idele_unit_residues N (ring_1(infinite_adele_ring
      rational_field),w) p`,`b:int`) THEN
  SPEC_TAC(`rat_idele_unit_residues N (ring_1(infinite_adele_ring
      rational_field),u) p`,`a:int`) THEN
  SPEC_TAC(`rat_idele_unit_int_at (ideal_generated (ring_of_integers
      rational_field) {&p}) (ring_1(infinite_adele_ring rational_field),w)`,
          `yw:num->real->bool`) THEN
  SPEC_TAC(`rat_idele_unit_int_at (ideal_generated (ring_of_integers
      rational_field) {&p}) (ring_1(infinite_adele_ring rational_field),u)`,
          `yu:num->real->bool`) THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `index p N`; `yu:num->real->bool`; `a:int`]
    DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_PADIC_COMPONENT) THEN
  MP_TAC(SPECL [`p:num`; `index p N`; `yw:num->real->bool`; `b:int`]
    DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_PADIC_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`(ring_of_integers rational_field)`; `ideal_generated
      (ring_of_integers rational_field) {&(p:num)}`; `yu:num->real->bool`;
          `yw:num->real->bool`;
                 `index p N`; `real_of_int a`; `real_of_int b`]
    ADIC_COMPLETION_RING_MUL_COMPONENT) THEN
  ASM_SMT_TAC[RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_REAL_OF_INT;
    RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES; DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_COSET_INT]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CONG_CRT = prove
 (`!N (x:int) (y:int).
     ~(N = 0) /\
     (!p. prime p /\ p divides N ==> (x == y) (mod &(p EXP index p N)))
     ==> (x == y) (mod &N)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_CONG] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `num_of_int(abs(x - y:int))`]
         DIVIDES_PRIME_POWER_INDEX) THEN
  ASM_SMT_TAC[num_divides; INT_DIVIDES_RABS]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_REM = prove
 (`!N (v:real_finite_adele) p.
     ~(N = 0) /\
     ring_unit (finite_adele_ring(ring_of_integers rational_field)) v /\
     (!Q. prime_ideal (ring_of_integers rational_field) Q /\
          ~(Q = {ring_0 (ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) Q v =
              &0) /\
     prime p /\ p divides N
     ==> rat_idele_unit_residue N (ring_1(infinite_adele_ring rational_field),
         v)
           rem &(p EXP index p N) =
         rat_idele_unit_residues N
           (ring_1(infinite_adele_ring rational_field),v) p`,
  ASM_SMT_TAC[RAT_IDELE_UNIT_RESIDUE; RING_UNIT_IN_CARRIER]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_MUL_UNIT = prove
 (`!N (u:real_finite_adele) w.
     ~(N = 0) /\ ring_unit (finite_adele_ring(ring_of_integers
         rational_field)) u /\ ring_unit (finite_adele_ring(ring_of_integers
             rational_field)) w /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\ ~(P = {ring_0
         (ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P u =
              &0) /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\ ~(P = {ring_0
         (ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P w =
              &0)
     ==> (rat_idele_unit_residue N (ring_1(infinite_adele_ring
         rational_field),ring_mul (finite_adele_ring(ring_of_integers
             rational_field)) u w) ==
          rat_idele_unit_residue N (ring_1(infinite_adele_ring
              rational_field),u) *
          rat_idele_unit_residue N (ring_1(infinite_adele_ring
              rational_field),w)) (mod &N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RAT_FINITE_IDELE_VALUATION_MUL_0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CONG_CRT THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUES_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [`N:num`; t; `p:num`]
               DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_REM))
   [`u:real_finite_adele`; `w:real_finite_adele`;
    `ring_mul (finite_adele_ring(ring_of_integers rational_field)) u w`] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MP_TAC(SPECL [`rat_idele_unit_residue N (ring_1(infinite_adele_ring
      rational_field),u)`;
                `&(p EXP index p N):int`] INT_REM_MOD_SELF) THEN
  MP_TAC(SPECL [`rat_idele_unit_residue N (ring_1(infinite_adele_ring
      rational_field),w)`;
                `&(p EXP index p N):int`] INT_REM_MOD_SELF) THEN
  MP_TAC(SPECL [`rat_idele_unit_residue N (ring_1(infinite_adele_ring
      rational_field),ring_mul (finite_adele_ring(ring_of_integers
          rational_field)) u w)`;
                `&(p EXP index p N):int`] INT_REM_MOD_SELF) THEN
  CONV_TAC INTEGER_RULE);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_UNIT_AT_MUL = prove
 (`!(x:real_adele) y P.
     ring_unit (adele_ring rational_field) x /\
     ring_unit (adele_ring rational_field) y /\
     prime_ideal (ring_of_integers rational_field) P /\
     ~(P = {ring_0 (ring_of_integers rational_field)})
     ==> rat_idele_unit_at P (ring_mul (adele_ring rational_field) x y) =
         ring_mul (fraction_ring(adic_completion_ring
                                   (ring_of_integers rational_field) P))
           (rat_idele_unit_at P x) (rat_idele_unit_at P y)`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(ISPEC `rational_field` ADELE_RING_UNIT_SND) THEN
  SUBGOAL_THEN
   `SND(ring_mul (adele_ring rational_field) x y) =
    ring_mul (finite_adele_ring(ring_of_integers rational_field))
      (SND x) (SND y)`
  ASSUME_TAC THENL
   [MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`y:real_adele`; `x:real_adele`] THEN
    ASM_SIMP_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. rational q /\ ~(q = &0)
        ==> ring_unit (finite_adele_ring(ring_of_integers rational_field))
              (finite_adele_map ((ring_of_integers rational_field),
                                 rational_field) I q)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                   `I:real->real`] GROUP_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; group_homomorphism;
                SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_VAL_RHO) THEN
  MP_TAC(ISPECL [`y:real_adele`;
                 `P:real->bool`] DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_VAL_RHO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rat_idele_unit_at; DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RHO_MUL] THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                 `I:real->real`] RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
  DISCH_THEN(MP_TAC o SPECL [`rat_idele_normalizer x`;
                             `rat_idele_normalizer y`]) THEN
  ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES;
                  IN_RATIONAL_FIELD] THEN
  DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`ring_of_integers rational_field`; t;
                                      `P:real->bool`]
                                        DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_FIN_UNIT_AT))
   [`SND(x:real_adele)`; `SND(y:real_adele)`;
    `finite_adele_map (ring_of_integers rational_field,rational_field) I
       (rat_idele_normalizer x)`;
    `finite_adele_map (ring_of_integers rational_field,rational_field) I
       (rat_idele_normalizer y)`] THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_FIN_OPS_AT; ring_div; RING_INV_MUL;
               RING_UNIT_IN_CARRIER]
      THEN
  MATCH_MP_TAC(RING_RULE
   `!(r:B ring) a b c d.
      a IN ring_carrier r /\ b IN ring_carrier r /\
      c IN ring_carrier r /\ d IN ring_carrier r
      ==> ring_mul r (ring_mul r a b) (ring_mul r c d) =
          ring_mul r (ring_mul r a c) (ring_mul r b d)`) THEN
  ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]);;

let RING_MUL_UNIT_MUL_INV = prove
 (`!(r:A ring) d s.
     ring_unit r d /\ s IN ring_carrier r
     ==> ring_mul r d (ring_mul r s (ring_inv r d)) = s`,
  ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV; RING_MUL_SYM; RING_MUL_ASSOC;
    RING_MUL_LID]);;

let RAT_IDELE_UNIT_SPLIT = prove
 (`!x:real_adele.
     ring_unit (adele_ring rational_field) x
     ==> ?u. ring_unit (finite_adele_ring(ring_of_integers
       rational_field)) u
         /\
             (!P. prime_ideal (ring_of_integers rational_field) P /\
                  ~(P = {ring_0(ring_of_integers rational_field)})
                  ==> finite_adele_valuation (ring_of_integers
        rational_field)
                        P u = &0) /\
             (!P. prime_ideal (ring_of_integers rational_field) P /\
                  ~(P = {ring_0(ring_of_integers rational_field)})
                  ==> rat_idele_unit_at P x = u P) /\
             SND x =
             ring_mul (finite_adele_ring(ring_of_integers rational_field))
               (finite_adele_map (ring_of_integers rational_field,
                                  rational_field) I
                  (rat_idele_normalizer x)) u`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(ISPEC `rational_field` ADELE_RING_UNIT_SND) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RAT_IDELE_NORMALIZER_NONZERO) THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring(ring_of_integers rational_field))
      (finite_adele_map (ring_of_integers rational_field,rational_field) I
         (rat_idele_normalizer(x:real_adele)))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RAT_ADELE_MAP_UNIT; adele_map];
    ALL_TAC] THEN
  ABBREV_TAC
   `d = finite_adele_map (ring_of_integers rational_field,rational_field) I
          (rat_idele_normalizer(x:real_adele))` THEN
  EXISTS_TAC `ring_mul (finite_adele_ring(ring_of_integers rational_field))
      (SND(x:real_adele))
        (ring_inv
            (finite_adele_ring(ring_of_integers rational_field)) d)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV];
    ASM_SMT_TAC[FINITE_ADELE_VALUATION_MUL; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
      RING_UNIT_IN_CARRIER; FINITE_IDELE_COMPONENT_NONZERO; RING_UNIT_INV;
      FINITE_ADELE_VALUATION_INV; FINITE_ADELE_VALUATION_MAP; RATIONAL_FIELD_CLAUSES;
      IN_RATIONAL_FIELD; DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_VAL_RHO];
    ASM_SIMP_TAC[DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_FIN_OPS_AT; rat_idele_unit_at; ring_div];
    ASM_SMT_TAC[RING_MUL_UNIT_MUL_INV; RING_UNIT_IN_CARRIER]]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_MUL = prove
 (`!N (x:real_adele) y.
     ~(N = 0) /\ ring_unit (adele_ring rational_field) x /\
     ring_unit (adele_ring rational_field) y
     ==> (rat_idele_unit_residue N (ring_mul (adele_ring rational_field) x y)
         ==
          rat_idele_unit_residue N x * rat_idele_unit_residue N y) (mod &N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RAT_IDELE_UNIT_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:real_finite_adele` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `y:real_adele` RAT_IDELE_UNIT_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:real_finite_adele` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `rat_idele_unit_residue N (ring_mul (adele_ring rational_field) x y) =
    rat_idele_unit_residue N
      (ring_1(infinite_adele_ring rational_field),
       ring_mul (finite_adele_ring(ring_of_integers rational_field)) u w) /\
    rat_idele_unit_residue N x =
    rat_idele_unit_residue N (ring_1(infinite_adele_ring rational_field),u) /\
    rat_idele_unit_residue N y =
    rat_idele_unit_residue N (ring_1(infinite_adele_ring rational_field),w)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_EQ THEN
    ASM_SMT_TAC[RAT_IDELE_UNIT_AT_FINITE_UNIT; RING_UNIT_IN_CARRIER; RING_MUL;
      DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_UNIT_AT_MUL;
      DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_FIN_OPS_AT; RAT_FINITE_IDELE_VALUATION_MUL_0];
    MATCH_MP_TAC DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_MUL_UNIT THEN ASM_REWRITE_TAC[]]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHAR_INT_MUL = prove
 (`!N (c:num->complex) (i:int) (j:int).
     ~(N = 0) /\ dirichlet_character N c
     ==> c(num_of_int((i * j) rem &N)) =
         c(num_of_int(i rem &N)) * c(num_of_int(j rem &N))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?a b. (i:int) rem &N = &a /\ (j:int) rem &N = &b`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC [`num_of_int((i:int) rem &N)`;
                          `num_of_int((j:int) rem &N)`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM INT_MUL_REM] THEN
  ASM_REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_REM; NUM_OF_INT_OF_NUM] THEN
  ASM_SMT_TAC[DIRICHLET_CHARACTER_MUL; DIRICHLET_CHARACTER_CONG; CONG_LMOD; CONG_REFL]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHAR_RES_MUL = prove
 (`!N (c:num->complex) (x:real_adele) y.
     ~(N = 0) /\ dirichlet_character N c /\
     ring_unit (adele_ring rational_field) x /\
     ring_unit (adele_ring rational_field) y
     ==> c(num_of_int(rat_idele_unit_residue N
                        (ring_mul (adele_ring rational_field) x y) rem &N)) =
         c(num_of_int(rat_idele_unit_residue N x rem &N)) *
         c(num_of_int(rat_idele_unit_residue N y rem &N))`,
  ASM_SMT_TAC[DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_MUL; INT_REM_EQ;
    DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHAR_INT_MUL]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHI_HOM = prove
 (`!N (c:num->complex).
     ~(N = 0) /\ dirichlet_character N c
     ==> group_homomorphism (unit_group(adele_ring rational_field),
                             unit_group complex_ring)
                            (dirichlet_idele_char N c)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  ASM_SMT_TAC[COMPLEX_RING_CLAUSES; FIELD_UNIT; FIELD_COMPLEX_RING; RING_UNIT_INV;
    RING_MUL_RINV; COMPLEX_MUL_LZERO; CX_INJ; DIRICHLET_IDELE_CHAR_EQ_1; adele_ring; PROD_RING;
      DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_ONE; dirichlet_idele_char;
        DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHAR_RES_MUL; COMPLEX_INV_MUL]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHI_PRINCIPAL = prove
 (`!N (c:num->complex) (x:real_adele).
     ~(N = 0) /\ dirichlet_character N c /\
     x IN principal_ideles rational_field
     ==> dirichlet_idele_char N c x = Cx(&1)`,
  ASM_SMT_TAC[principal_ideles; IN_IMAGE; DIRICHLET_IDELE_CHAR_EQ_1;
    DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_PRINCIPAL; FIELD_UNIT; FIELD_RATIONAL_FIELD;
    RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHI_POW_PHI = prove
 (`!N (c:num->complex) (x:real_adele).
     ~(N = 0) /\ dirichlet_character N c /\
     ring_unit (adele_ring rational_field) x
     ==> dirichlet_idele_char N c x pow phi N = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHI_HOM) THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                  IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real_adele` o
             CONJUNCT1) THEN ASM_SIMP_TAC[FIELD_UNIT; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
               IN_UNIV; dirichlet_idele_char; COMPLEX_INV_EQ_0; COMPLEX_POW_INV] THEN
  ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_0; DIRICHLET_CHARACTER_POW; DIRICHLET_CHARACTER_CONG;
    FERMAT_LITTLE; DIRICHLET_CHARACTER_EQ_1; COMPLEX_INV_1]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_ONE_BOX = prove
 (`!N (v:real_finite_adele).
     ~(N = 0) /\
     ring_unit (finite_adele_ring(ring_of_integers rational_field)) v /\
     (!Q. prime_ideal (ring_of_integers rational_field) Q /\
          ~(Q = {ring_0 (ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) Q v =
              &0) /\
     (!p. prime p /\ p divides N
          ==> v (ideal_generated (ring_of_integers rational_field) {&p}) =
              ring_1(fraction_ring(adic_completion_ring
                (ring_of_integers rational_field)
                (ideal_generated (ring_of_integers rational_field) {&p}))) \/
              &(ideal_valuation (ring_of_integers rational_field)
                  (ideal_generated (ring_of_integers rational_field)
                      {&p:real})
                  (ideal_generated (ring_of_integers rational_field)
                     {&N:real})) <=
              finite_adele_valuation (ring_of_integers rational_field)
                (ideal_generated (ring_of_integers rational_field) {&p})
                (ring_sub (finite_adele_ring (ring_of_integers
                    rational_field))
                   v (ring_1(finite_adele_ring
                              (ring_of_integers rational_field)))))
     ==> (rat_idele_unit_residue N
            (ring_1(infinite_adele_ring rational_field),v) == &1) (mod &N)`,
  ASM_SMT_TAC[INT_CONG_1_PRIME_POWERS; DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_REM;
    RAT_IDELE_UNIT_RESIDUES_ONE; RAT_IDEAL_VALUATION_INDEX_LE]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHI_BOX = prove
 (`!N (c:num->complex) (y:real_adele).
     ~(N = 0) /\ dirichlet_character N c /\
     ring_unit (adele_ring rational_field) y /\
     &0 < rat_idele_arch_coord y /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\
          ~(P = {ring_0 (ring_of_integers rational_field)})
          ==> SND y P IN higher_units_at (ring_of_integers rational_field) P
                (ideal_valuation (ring_of_integers rational_field) P
                   (ideal_generated (ring_of_integers rational_field)
                       {&N:real})))
     ==> dirichlet_idele_char N c y = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers rational_field) P /\
        ~(P = {ring_0 (ring_of_integers rational_field)})
        ==> finite_adele_valuation (ring_of_integers rational_field) P
              (SND(y:real_adele)) = &0 /\
            (SND y P =
             ring_1(fraction_ring(adic_completion_ring
                      (ring_of_integers rational_field) P)) \/
             &(ideal_valuation (ring_of_integers rational_field) P
                   (ideal_generated (ring_of_integers rational_field)
                       {&N:real})) <=
             finite_adele_valuation (ring_of_integers rational_field) P
               (ring_sub (finite_adele_ring (ring_of_integers rational_field))
                  (SND y)
                  (ring_1(finite_adele_ring
                           (ring_of_integers rational_field)))))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HIGHER_UNITS_AT_FINITE_ADELE_VALUATION; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
      ADELE_RING_UNIT_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `rat_idele_normalizer (y:real_adele) = &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[rat_idele_normalizer; rat_idele_arch_sign;
      TAUT `(a /\ b /\ ~c) <=> ~(a /\ b ==> c)`; EMPTY_GSPEC; PRODUCT_CLAUSES; REAL_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC DIRICHLET_IDELE_CHAR_EQ_1 THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `rat_idele_unit_residue N (y:real_adele) =
    rat_idele_unit_residue N
      (ring_1(infinite_adele_ring rational_field),SND y)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_EQ THEN X_GEN_TAC `P:real->bool`
    THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RAT_IDELE_UNIT_AT_FINITE_UNIT; RING_UNIT_IN_CARRIER; ADELE_RING_UNIT_SND] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `SND(y:real_adele)`;
                   `P:real->bool`] DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_FIN_UNIT_AT) THEN
    ASM_SIMP_TAC[ADELE_RING_UNIT_SND] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                   `I:real->real`] RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RATIONAL_FIELD_CLAUSES; rat_idele_unit_at; FINITE_ADELE_RING; RESTRICTION;
      IN_ELIM_THM; RING_DIV_1; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SMT_TAC[DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_ONE_BOX; RAT_IDELE_PRIME_IDEALS;
    ADELE_RING_UNIT_SND]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CONE_OPEN = prove
 (`open_in (infinite_idele_topology rational_field)
    {z | ring_unit (infinite_adele_ring rational_field) z /\
         &0 < Re(z (RESTRICTION (ring_carrier rational_field) Cx))}`,
  SUBGOAL_THEN
   `continuous_map (infinite_idele_topology rational_field,euclidean)
      (\z:(real->complex)->complex. z (RESTRICTION (ring_carrier
          rational_field) Cx))`
  MP_TAC THENL
   [ASM_SIMP_TAC[infinite_idele_topology; infinite_adele_topology; CONTINUOUS_MAP_FROM_SUBTOPOLOGY;
      CONTINUOUS_MAP_PRODUCT_PROJECTION; RATIONAL_FIELD_CX_COMPLEX_EMBEDDING];
    DISCH_THEN(MP_TAC o SPEC `{w:complex | Re w > &0}` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] OPEN_IN_CONTINUOUS_MAP_PREIMAGE)) THEN
    REWRITE_TAC[GSYM OPEN_IN; OPEN_HALFSPACE_RE_GT; TOPSPACE_INFINITE_IDELE_TOPOLOGY; IN_ELIM_THM;
      real_gt]]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_NZ_FINITE = prove
 (`!N. ~(N = 0)
       ==> FINITE {P | prime_ideal (ring_of_integers rational_field) P /\
                       ~(P = {ring_0 rational_field}) /\
                       ~(ideal_valuation (ring_of_integers rational_field) P
                          (ideal_generated (ring_of_integers rational_field)
                             {&N:real}) = 0)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers rational_field) = ring_0
      rational_field`
  (SUBST1_TAC o SYM) THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MATCH_MP_TAC IDEAL_VALUATION_FINITE_SUPPORT THEN
  SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; NUMBER_FIELD_RATIONAL_FIELD; RING_IDEAL_IDEAL_GENERATED;
    RING_OF_INTEGERS; RATIONAL_FIELD_CLAUSES; IDEAL_GENERATED_SING; RING_OF_INTEGERS_RATIONAL_FIELD;
    INTEGER_CLOSED; EXTENSION; IN_ELIM_THM; IN_SING] THEN
  ASM_SMT_TAC[RING_DIVIDES_REFL; RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_CLOSED]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_ONE_BOX = prove
 (`!N. ring_1(adele_ring rational_field) IN
       {x | x IN group_carrier(unit_group(adele_ring rational_field)) /\
            FST x IN {z | ring_unit (infinite_adele_ring rational_field) z /\
                          &0 < Re(z (RESTRICTION (ring_carrier rational_field)
                              Cx))} /\
            !P. prime_ideal (ring_of_integers rational_field) P /\
                ~(P = {ring_0 rational_field})
                ==> SND x P IN higher_units_at (ring_of_integers
                    rational_field) P
                      (ideal_valuation (ring_of_integers rational_field) P
                         (ideal_generated (ring_of_integers rational_field)
                            {&N:real}))}`,
  GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM; UNIT_GROUP; RING_UNIT_1] THEN
  REWRITE_TAC[adele_ring; PROD_RING; RING_UNIT_1] THEN CONJ_TAC THENL
   [SIMP_TAC[infinite_adele_ring; SUBRING_GENERATED; PRODUCT_RING;
       RESTRICTION;
             RATIONAL_FIELD_CX_COMPLEX_EMBEDDING; COMPLEX_RING_CLAUSES; RE_CX;
             REAL_LT_01];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[FINITE_ADELE_RING; RING_OF_INTEGERS; RESTRICTION;
        IN_ELIM_THM] THEN
    ASM_SMT_TAC[HIGHER_UNITS_AT_SUBGROUP; subgroup_of; UNIT_GROUP]]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_KERNEL_OPEN = prove
 (`!N (c:num->complex).
     ~(N = 0) /\ dirichlet_character N c
     ==> open_in (idele_topology rational_field)
           (group_kernel (unit_group(adele_ring rational_field),
                          unit_group complex_ring)
              (dirichlet_idele_char N c))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
  MAP_EVERY EXISTS_TAC
   [`unit_group(adele_ring rational_field)`;
    `{x | x IN group_carrier(unit_group(adele_ring rational_field)) /\
          FST x IN {z | ring_unit (infinite_adele_ring rational_field) z /\
                        &0 < Re(z (RESTRICTION (ring_carrier rational_field)
                            Cx))} /\
          !P. prime_ideal (ring_of_integers rational_field) P /\
              ~(P = {ring_0 rational_field})
              ==> SND x P IN higher_units_at (ring_of_integers rational_field)
                  P
                    (ideal_valuation (ring_of_integers rational_field) P
                       (ideal_generated (ring_of_integers rational_field)
                          {&N:real}))}`] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; NUMBER_FIELD_RATIONAL_FIELD];
    ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL; DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHI_HOM];
    ASM_SIMP_TAC[IDELE_TOPOLOGY_BOX_OPEN; NUMBER_FIELD_RATIONAL_FIELD;
      DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CONE_OPEN;
      DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_NZ_FINITE];
    MP_TAC(SPEC `N:num` DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_ONE_BOX) THEN
      REWRITE_TAC[UNIT_GROUP];
    ASM_SIMP_TAC[SUBSET; group_kernel; UNIT_GROUP; IN_ELIM_THM; COMPLEX_RING_CLAUSES;
      DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHI_BOX; rat_idele_arch_coord; RING_OF_INTEGERS]]);;

let DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHI_CONT = prove
 (`!N (c:num->complex).
     ~(N = 0) /\ dirichlet_character N c
     ==> continuous_map (idele_topology rational_field,euclidean)
           (dirichlet_idele_char N c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map (idele_topology rational_field,
                    discrete_topology(group_carrier(unit_group complex_ring)))
                   (dirichlet_idele_char N c)`
  MP_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_MAP_GROUP_HOMOMORPHISM_DISCRETE; TOPOLOGICAL_GROUP_IDELES;
     NUMBER_FIELD_RATIONAL_FIELD; DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHI_HOM;
     DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_KERNEL_OPEN];
    DISCH_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT1(SPEC_ALL
        I_O_ID))] THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_FROM_DISCRETE_TOPOLOGY;
      TOPSPACE_EUCLIDEAN]]);;

(* C2 DIRICHLET_IDELE_CHAR_FINITE_ORDER: the character is a Hecke character  *)
(* (multiplicative, 1 on the principal ideles, continuous since its kernel   *)
(* is open: it contains a box neighbourhood of 1) of finite order phi(N).    *)
(* Its lemmas stand above it in proof order; among them                      *)
(* DIVIDES_PRIME_POWER_INDEX and INT_CONG_1_PRIME_POWERS are the prime-power *)
(* step (N divides n when every p^(index p N), p | N, does), and             *)
(* RAT_IDELE_UNIT_SPLIT (the unit part of an idele) and                      *)
(* RAT_IDELE_ARCH_COORD_NONZERO serve C2 and C4. The block also exports,     *)
(* statements unchanged, its local lemmas lemma_residue_mul as               *)
(* RAT_IDELE_UNIT_RESIDUE_MUL, lemma_cong_crt as INT_CONG_PRIME_POWERS,      *)
(* lemma_coord_mul as RAT_IDELE_ARCH_COORD_MUL, lemma_coset_int as           *)
(* RAT_IDEAL_POW_COSET_INT, lemma_fin_ops_at as                              *)
(* FINITE_ADELE_RING_MUL_INV_AT, lemma_fract_inj as                          *)
(* RING_FRACTIONATE_REGULAR_INJ, lemma_im0 as                                *)
(* INFINITE_ADELE_IM_CX_EMBEDDING, lemma_residue_eq as                       *)
(* RAT_IDELE_UNIT_RESIDUE_EQ, lemma_residue_one as                           *)
(* RAT_IDELE_UNIT_RESIDUE_ONE, lemma_residue_rem as                          *)
(* RAT_IDELE_UNIT_RESIDUE_REM, lemma_rho_pos as                              *)
(* RAT_IDELE_ARCH_SIGN_NORMALIZER_POS, lemma_val_rho as                      *)
(* RAT_IDELE_NORMALIZER_VALUATION.                                           *)
let [DIRICHLET_IDELE_CHAR_FINITE_ORDER; RAT_IDELE_UNIT_RESIDUE_MUL;
     INT_CONG_PRIME_POWERS; RAT_IDELE_ARCH_COORD_MUL; RAT_IDEAL_POW_COSET_INT;
     FINITE_ADELE_RING_MUL_INV_AT; RING_FRACTIONATE_REGULAR_INJ;
     INFINITE_ADELE_IM_CX_EMBEDDING; RAT_IDELE_UNIT_RESIDUE_EQ;
     RAT_IDELE_UNIT_RESIDUE_ONE; RAT_IDELE_UNIT_RESIDUE_REM;
     RAT_IDELE_ARCH_SIGN_NORMALIZER_POS; RAT_IDELE_NORMALIZER_VALUATION] =
  CONJUNCTS (end_itlist CONJ
  [prove
   (`!N (c:num->complex).
          ~(N = 0) /\ dirichlet_character N c
          ==> finite_order_hecke_character rational_field
               (dirichlet_idele_char N c)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[finite_order_hecke_character; hecke_character] THEN
    ASM_SIMP_TAC[DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHI_HOM;
      DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHI_PRINCIPAL;
                 DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHI_CONT] THEN
    EXISTS_TAC `phi N` THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CHI_POW_PHI] THEN
    MP_TAC(SPEC `N:num` PHI_LOWERBOUND_1_STRONG) THEN ASM_ARITH_TAC);
  DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_MUL;
    DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_CONG_CRT;
    DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_COORD_MUL;
    DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_COSET_INT;
   DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_FIN_OPS_AT;
     DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_FRACT_INJ; DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_IM0;
     DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_EQ;
   DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_ONE;
     DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RESIDUE_REM;
     DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_RHO_POS;
     DIRICHLET_IDELE_CHAR_FINITE_ORDER_LEMMA_VAL_RHO]);;

(* C3 HECKE_CHARACTER_RAT_EXISTS_ADMITS_MODULUS:                             *)
(* a finite-order Hecke character of rational_field admits a                 *)
(* modulus (N) with N nonzero.                                               *)
let HECKE_CHARACTER_RAT_EXISTS_ADMITS_MODULUS = prove
 (`!(chi:real_adele->complex).
        finite_order_hecke_character rational_field chi
        ==> ?N. ~(N = 0) /\
                hecke_admits_modulus rational_field chi
                (ideal_generated (ring_of_integers rational_field) {&N:real})`,
  GEN_TAC THEN REWRITE_TAC[finite_order_hecke_character; hecke_character] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `chi:real_adele->complex`]
    HECKE_CHARACTER_EXISTS_ADMITS_MODULUS) THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:real->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?a:real. a IN m /\ ~(a = &0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RING_IDEAL_0; RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `integer(a:real)` MP_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INTEGERS_RATIONAL_FIELD] THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    REWRITE_TAC[integer] THEN
    DISCH_THEN(X_CHOOSE_TAC `d:num`)] THEN
  EXISTS_TAC `d:num` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HECKE_ADMITS_MODULUS_MONO THEN
  EXISTS_TAC `m:real->bool` THEN
  ASM_SMT_TAC[NUMBER_FIELD_RATIONAL_FIELD; RING_IDEAL_IDEAL_GENERATED; IN_RING_IDEAL_NEG;
    RING_OF_INTEGERS; RATIONAL_FIELD_CLAUSES; IDEAL_GENERATED_INC; RING_IDEAL_IMP_SUBSET;
    IDEAL_GENERATED_MINIMAL; SING_SUBSET]);;

let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_EMB_EQ = prove
 (`!s:real->complex.
        s IN complex_embeddings rational_field
        ==> s = RESTRICTION (ring_carrier rational_field) Cx`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `x:real` THEN COND_CASES_TAC THENL
   [ASM_MESON_TAC[RATIONAL_FIELD_COMPLEX_EMBEDDINGS];
    UNDISCH_TAC `(s:real->complex) IN complex_embeddings rational_field` THEN
    ASM_SIMP_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL]]);;

let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_ROOT = prove
 (`!n (a:(real->complex)->complex)
     (b:real_finite_adele).
     ~(n = 0) /\ ring_unit (adele_ring rational_field) (a,b) /\
     b = ring_1(finite_adele_ring(ring_of_integers rational_field)) /\
     &0 < rat_idele_arch_coord (a,b)
     ==> ?w. ring_unit (adele_ring rational_field) w /\
             ring_pow (adele_ring rational_field) w n = (a,b)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = Re(a(RESTRICTION (ring_carrier rational_field) Cx))` THEN
  SUBGOAL_THEN `a IN ring_carrier(infinite_adele_ring rational_field)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_unit; adele_ring; PROD_RING; IN_CROSS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (t:real)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN UNDISCH_TAC `&0 < rat_idele_arch_coord
      ((a:(real->complex)->complex),
       (b:real_finite_adele))` THEN
    REWRITE_TAC[rat_idele_arch_coord];
    ALL_TAC] THEN
  SUBGOAL_THEN `!G:real->complex. G IN complex_embeddings rational_field
                  ==> (a:(real->complex)->complex) G = Cx t` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_EMB_EQ;
     INFINITE_ADELE_IM_CX_EMBEDDING; COMPLEX_EQ; RE_CX; IM_CX];
    ALL_TAC] THEN
  ABBREV_TAC `w0 = RESTRICTION (complex_embeddings rational_field)
                    (\G:real->complex. Cx(root n t))` THEN
  SUBGOAL_THEN `w0 IN ring_carrier(infinite_adele_ring rational_field)`
  ASSUME_TAC THENL
   [EXPAND_TAC "w0" THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    X_GEN_TAC `G:real->complex` THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP
               FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_EMB_EQ) THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier rational_field)
       (cnj o RESTRICTION (ring_carrier rational_field) Cx) =
      RESTRICTION (ring_carrier rational_field) Cx`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN MESON_TAC[CNJ_CX];
      REWRITE_TAC[RESTRICTION; RATIONAL_FIELD_CX_COMPLEX_EMBEDDING; CNJ_CX]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. ring_pow (adele_ring rational_field) (w0,b) m =
                    (ring_pow (infinite_adele_ring rational_field) w0 m,
                     ring_pow (finite_adele_ring(ring_of_integers
                                 rational_field)) b m)` ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring] THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_pow; PROD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow (adele_ring rational_field) (w0,b) n =
                ((a:(real->complex)->complex),b)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INFINITE_ADELE_RING_POW; RING_POW_ONE;
                 PAIR_EQ] THEN
    EXPAND_TAC "w0" THEN
    UNDISCH_TAC `a IN ring_carrier(infinite_adele_ring rational_field)` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                EXTENSIONAL] THEN
    ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION; CX_POW; REAL_POW_ROOT];
    ALL_TAC] THEN
  ASM_SMT_TAC[num_CASES; ring_pow; RING_UNIT_MUL_EQ; adele_ring; PROD_RING; IN_CROSS; RING_1;
    RING_POW]);;

let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_BALL_VAL = prove
 (`!r P (a:A) y.
     dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
     a IN ring_carrier r /\ ~(a = ring_0 r) /\
     y IN IMAGE (ring_fractionate (adic_completion_ring r P)
                  {b | ring_regular (adic_completion_ring r P) b})
            (ideal_generated (adic_completion_ring r P)
              (IMAGE (adic_completion_ring_map r P) (ideal_generated r {a})))
     ==> y = ring_0(fraction_ring(adic_completion_ring r P)) \/
         &(ideal_valuation r P (ideal_generated r {a})) <=
         dedekind_valuation
          (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
          (ring_fractionate (adic_completion_ring r P)
            {b | ring_regular (adic_completion_ring r P) b})
          (ideal_generated (adic_completion_ring r P)
            (IMAGE (adic_completion_ring_map r P) P)) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `e = ideal_valuation r P (ideal_generated r {a:A})` THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (P:A->bool)`;
    `fraction_ring(adic_completion_ring r (P:A->bool))`;
    `ring_fractionate (adic_completion_ring r P)
      {b | ring_regular (adic_completion_ring r (P:A->bool)) b}`;
    `ideal_generated (adic_completion_ring r P)
      (IMAGE (adic_completion_ring_map r P) (P:A->bool))`; `e:num`]
   DVR_DEDEKIND_VALUATION_IDEAL_POW) THEN
  ASM_SIMP_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; DVR_IMP_DEDEKIND;
               DEDEKIND_IMP_INTEGRAL_DOMAIN; DEDEKIND_ADIC_COMPLETION] THEN
  DISCH_THEN(MP_TAC o SPEC `y:adic_number` o
    MATCH_MP (SET_RULE `(s:B->bool) = {x | Q x} ==> !y. y IN s ==> Q y`)) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  UNDISCH_TAC
   `(y:adic_number) IN
    IMAGE (ring_fractionate (adic_completion_ring r P)
             {b | ring_regular (adic_completion_ring r P) b})
     (ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) (ideal_generated r {a:A})))` THEN
  MATCH_MP_TAC(SET_RULE `(s:B->bool) SUBSET t ==> (y:C) IN IMAGE (f:B->C) s
    ==> y IN IMAGE f t`) THEN
  MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
  SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN
  SUBGOAL_THEN `ideal_generated r {a:A} SUBSET ideal_pow r P e`
  MP_TAC THENL
   [ASM_SMT_TAC[DEDEKIND_IDEAL_SUBSET_POW_VALUATION; RING_IDEAL_IDEAL_GENERATED;
     IDEAL_GENERATED_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {a:A}`]
    RING_IDEAL_IMP_SUBSET) THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; SUBSET; FORALL_IN_IMAGE; DEDEKIND_ADIC_COMPLETION_POW]);;

let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_RES_BOUNDS = prove
 (`!M (u:real_finite_adele).
      ~(M = 0) /\
      u IN group_carrier(unit_group(finite_adele_ring
                                      (ring_of_integers rational_field))) /\
      (!P. prime_ideal (ring_of_integers rational_field) P /\
           ~(P = {ring_0(ring_of_integers rational_field)})
           ==> finite_adele_valuation (ring_of_integers rational_field) P u =
               &0)
      ==> &0 <= rat_idele_unit_residue M
                 (ring_1(infinite_adele_ring rational_field),u) /\
          rat_idele_unit_residue M
           (ring_1(infinite_adele_ring rational_field),u) < &M`,
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; RAT_IDELE_UNIT_RESIDUE; RING_UNIT_IN_CARRIER]);;

let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_ADJ_ONE = prove
 (`!N (u:real_finite_adele).
     ~(N = 0) /\
     ring_unit (finite_adele_ring(ring_of_integers rational_field)) u /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\
          ~(P = {ring_0(ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P u =
              &0) /\
     (rat_idele_unit_residue N
       (ring_1(infinite_adele_ring rational_field),u) == &1) (mod &N)
     ==> idele_adjuster rational_field
          (ideal_generated (ring_of_integers rational_field) {&N:real})
          (ring_1(infinite_adele_ring rational_field),u)
          (ring_1 rational_field)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SIMP_TAC[IDELE_ADJUSTER_ONE; NUMBER_FIELD_RATIONAL_FIELD] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
    ALL_TAC;
    SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION; real_embeddings; IN_ELIM_THM;
             RE_CX; REAL_LT_01]] THEN
  X_GEN_TAC `P:real->bool` THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS]) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[finite_adele_valuation];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&N:real) IN ideal_generated (ring_of_integers rational_field) {&N}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_GENERATED_INC_GEN; RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_CLOSED];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_SMT_TAC[RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  ASM_CASES_TAC `N = 1` THENL
   [ASM_SMT_TAC[prime_ideal; PROPER_IDEAL; RING_OF_INTEGERS; RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_idele_unit_residue N
     (ring_1(infinite_adele_ring rational_field),u) = &1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&N:int` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`N:num`; `u:real_finite_adele`]
      FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_RES_BOUNDS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; RING_OF_INTEGERS];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers rational_field,rational_field) I (&1) =
    ring_1(finite_adele_ring(ring_of_integers rational_field))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP; RATIONAL_INTEGERS_DEDEKIND_FRACTIONS;
     RING_HOMOMORPHISM_1; RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `u:real_finite_adele`] RAT_IDELE_UNIT_RESIDUE_IDEAL_BALL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NUM_OF_INT_OF_NUM; finite_adele_ideal_ball; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `P:real->bool` o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS; FINITE_ADELE_RING_SUB; FINITE_ADELE_RING;
                  RESTRICTION; IN_ELIM_THM] THEN
  DISCH_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD;
    RATIONAL_FIELD_CARRIER]) THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
    `&N:real`;
    `ring_sub (fraction_ring(adic_completion_ring
        (ring_of_integers rational_field) P))
      ((u:real_finite_adele) P)
      (ring_1(fraction_ring(adic_completion_ring
        (ring_of_integers rational_field) P)))`]
          FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_BALL_VAL) THEN
  ASM_SMT_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RING_OF_INTEGERS;
    RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_CLOSED; RATIONAL_FIELD_CLAUSES; RING_SUB_EQ_0; RING_1;
      ADELICGL2_FINITE_ADELE_EVAL; RING_UNIT_IN_CARRIER]);;

let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_CHI_ROOT = prove
 (`!(chi:real_adele->complex)
    (a:(real->complex)->complex)
    (b:real_finite_adele).
     finite_order_hecke_character rational_field chi /\
     ring_unit (adele_ring rational_field) (a,b) /\
     b = ring_1(finite_adele_ring(ring_of_integers rational_field)) /\
     &0 < rat_idele_arch_coord (a,b)
     ==> chi (a,b) = Cx(&1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finite_order_hecke_character; hecke_character] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:real_adele`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  MP_TAC(ISPECL [`unit_group(adele_ring rational_field)`;
                 `unit_group complex_ring`; `chi:real_adele->complex`]
                GROUP_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[UNIT_GROUP_POW; COMPLEX_RING_POW; UNIT_GROUP; IN_ELIM_THM]);;

let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_ADJ_CHI = prove
 (`!(chi:real_adele->complex)
    N (u:real_finite_adele).
     ~(N = 0) /\
     hecke_admits_modulus rational_field chi
       (ideal_generated (ring_of_integers rational_field) {&N:real}) /\
     ring_unit (finite_adele_ring(ring_of_integers rational_field)) u /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\
          ~(P = {ring_0(ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P u =
              &0) /\
     (rat_idele_unit_residue N
       (ring_1(infinite_adele_ring rational_field),u) == &1) (mod &N)
     ==> chi (ring_1(infinite_adele_ring rational_field),u) = Cx(&1)`,
  ASM_SMT_TAC[hecke_admits_modulus; adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1;
    UNIT_IDELES_OUTSIDE; NUMBER_FIELD_RATIONAL_FIELD; RING_OF_INTEGERS;
    FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_ADJ_ONE]);;

let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_DECOMP = prove
 (`!x:real_adele.
     ring_unit (adele_ring rational_field) x
     ==> ?q (u:real_finite_adele)
          (z:real_adele).
           rational q /\ ~(q = &0) /\
           ring_unit (finite_adele_ring(ring_of_integers rational_field)) u /\
           (!P. prime_ideal (ring_of_integers rational_field) P /\
                ~(P = {ring_0(ring_of_integers rational_field)})
                ==> finite_adele_valuation (ring_of_integers rational_field)
                      P u = &0) /\
           (!P. prime_ideal (ring_of_integers rational_field) P /\
                ~(P = {ring_0(ring_of_integers rational_field)})
                ==> rat_idele_unit_at P x = u P) /\
           ring_unit (adele_ring rational_field) z /\
           SND z = ring_1(finite_adele_ring(ring_of_integers
          rational_field)) /\
           &0 < rat_idele_arch_coord z /\
           x = ring_mul (adele_ring rational_field)
                 (ring_mul (adele_ring rational_field)
                    (adele_map rational_field q)
                    (ring_1(infinite_adele_ring rational_field),u)) z`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `q = rat_idele_normalizer (x:real_adele)` THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RAT_IDELE_NORMALIZER_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RAT_IDELE_UNIT_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:real_finite_adele` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RAT_IDELE_ARCH_SIGN_NORMALIZER_POS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    RAT_IDELE_ARCH_COORD_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(!p p'. SND(ring_mul (adele_ring rational_field) p p') =
            ring_mul (finite_adele_ring(ring_of_integers rational_field))
              (SND p) (SND p')) /\
    (!p. ring_unit (adele_ring rational_field) p
         ==> ring_unit (finite_adele_ring(ring_of_integers rational_field))
               (SND p) /\
             SND p IN ring_carrier
               (finite_adele_ring(ring_of_integers rational_field)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; RING_UNIT_PROD_RING; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(SPEC `q:real` RAT_ADELE_MAP_UNIT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `rat_idele_arch_coord (adele_map rational_field q) = q /\
    rat_idele_arch_coord (ring_1(infinite_adele_ring rational_field),u) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[rat_idele_arch_coord; adele_map; infinite_adele_map; INFINITE_ADELE_RING;
      RESTRICTION; RATIONAL_FIELD_CX_COMPLEX_EMBEDDING; IN_RATIONAL_FIELD; RE_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring rational_field)
      (ring_mul (adele_ring rational_field) (adele_map rational_field q)
         (ring_1(infinite_adele_ring rational_field),u)) /\
    SND(ring_mul (adele_ring rational_field) (adele_map rational_field q)
         (ring_1(infinite_adele_ring rational_field),u)) =
    SND(x:real_adele) /\
    rat_idele_arch_coord
      (ring_mul (adele_ring rational_field) (adele_map rational_field q)
         (ring_1(infinite_adele_ring rational_field),u)) = q`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_MUL; RAT_IDELE_ARCH_COORD_MUL; RING_UNIT_IN_CARRIER; adele_map;
      adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `y = ring_mul (adele_ring rational_field) (adele_map rational_field q)
          (ring_1(infinite_adele_ring rational_field),u)` THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring rational_field)
      (ring_mul (adele_ring rational_field) x
         (ring_inv (adele_ring rational_field) y)) /\
    ring_mul (adele_ring rational_field) y
      (ring_mul (adele_ring rational_field) x
         (ring_inv (adele_ring rational_field) y)) = x`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_MUL; RING_UNIT_INV; RING_MUL_UNIT_MUL_INV; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_MUL_ASSOC; RING_INV; RING_UNIT_IN_CARRIER; RING_MUL_LINV; RING_MUL_LID;
    RAT_IDELE_ARCH_COORD_MUL; rat_idele_arch_sign; REAL_MUL_POS_LT; REAL_ENTIRE]);;

let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_CHI_RES_ONE = prove
 (`!(chi:real_adele->complex)
    N (x:real_adele).
     finite_order_hecke_character rational_field chi /\ ~(N = 0) /\
     hecke_admits_modulus rational_field chi
       (ideal_generated (ring_of_integers rational_field) {&N:real}) /\
     ring_unit (adele_ring rational_field) x /\
     (rat_idele_unit_residue N x == &1) (mod &N)
     ==> chi x = Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_DECOMP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:real` (X_CHOOSE_THEN `u:real_finite_adele`
    (X_CHOOSE_THEN `z:real_adele` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o check ((=) `x:real_adele` o
         lhs o concl)) THEN
  SUBGOAL_THEN
   `rat_idele_unit_residue N (ring_1(infinite_adele_ring rational_field),u) =
    rat_idele_unit_residue N (x:real_adele)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RAT_IDELE_UNIT_RESIDUE_EQ; RAT_IDELE_UNIT_AT_FINITE_UNIT; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`chi:real_adele->complex`; `FST(z:real_adele)`; `SND(z:real_adele)`]
                FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_CHI_ROOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `finite_order_hecke_character rational_field (chi:real_adele->complex)`
  THEN
  REWRITE_TAC[finite_order_hecke_character; hecke_character;
              group_homomorphism; UNIT_GROUP; IN_ELIM_THM;
              COMPLEX_RING_CLAUSES; principal_ideles; IN_IMAGE] THEN
  ASM_SMT_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD;
    RING_UNIT_MUL; COMPLEX_MUL_LID; adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1;
      FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_ADJ_CHI; RAT_ADELE_MAP_UNIT]);;

let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_PATCH = prove
 (`!(r:A ring) (a:finite_adele) S.
     ring_unit (finite_adele_ring r) a
     ==> ring_unit (finite_adele_ring r)
          (RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
            (\P. if P IN S then a P
                 else ring_1(fraction_ring(adic_completion_ring r P))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; cartesian_product; IN_ELIM_THM]
    THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM IN] THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
    ASM_SMT_TAC[RESTRICTION; RING_UNIT_1];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
    ASM_SMT_TAC[RESTRICTION; RING_UNIT_1; SUBRING_GENERATED]]);;

let RAT_FINITE_ADELE_MAP_NUM_UNIT = prove
 (`!n. ~(n = 0)
       ==> ring_unit (finite_adele_ring(ring_of_integers rational_field))
             (finite_adele_map (ring_of_integers rational_field,
                                rational_field) I (&n:real))`,
  ASM_SMT_TAC[RING_UNIT_ADELE_MAP; adele_map; adele_ring; RING_UNIT_PROD_RING;
    NUMBER_FIELD_RATIONAL_FIELD; FIELD_UNIT; FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
    IN_RATIONAL_FIELD; RATIONAL_NUM]);;

let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_VAL_M = prove
 (`!(m:num) (P:real->bool).
     ~(m = 0) /\ prime_ideal (ring_of_integers rational_field) P /\
     ~(P = {ring_0(ring_of_integers rational_field)}) /\ ~((&m:real) IN P)
     ==> finite_adele_valuation (ring_of_integers rational_field) P
          (finite_adele_map (ring_of_integers rational_field,rational_field)
            I (&m:real)) = &0`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FINITE_ADELE_VALUATION_MAP o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD;
     RATIONAL_NUM];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                 `I:real->real`; `P:real->bool`; `&m:real`]
                DEDEKIND_VALUATION_IMAGE) THEN
  REWRITE_TAC[I_THM] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_CLOSED;
     RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES; field_of_fractions;
     RATIONAL_INTEGERS_DEDEKIND_FRACTIONS];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
                 `ideal_generated (ring_of_integers rational_field)
                    {&m:real}`] IDEAL_VALUATION_EQ_0) THEN
  ASM_SMT_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RING_IDEAL_IDEAL_GENERATED;
    RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_CLOSED; IDEAL_GENERATED_INC_GEN; IN_SING;
    RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES]);;

let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_CRT_UNIT = prove
 (`!(m:num) (v:real_finite_adele).
     ~(m = 0) /\
     v = RESTRICTION {P | prime_ideal (ring_of_integers rational_field) P /\
                          ~(P = {ring_0(ring_of_integers rational_field)})}
          (\P. if P IN {P | ~((&m:real) IN P)}
               then finite_adele_map (ring_of_integers rational_field,
                      rational_field) I (&m:real) P
               else ring_1(fraction_ring(adic_completion_ring
                      (ring_of_integers rational_field) P)))
     ==> ring_unit (finite_adele_ring(ring_of_integers rational_field)) v /\
         (!P. prime_ideal (ring_of_integers rational_field) P /\
              ~(P = {ring_0(ring_of_integers rational_field)})
              ==> finite_adele_valuation (ring_of_integers rational_field) P v
                  = &0) /\
         (!P. prime_ideal (ring_of_integers rational_field) P /\
              ~(P = {ring_0(ring_of_integers rational_field)}) /\
              ~((&m:real) IN P)
              ==> v P = finite_adele_map (ring_of_integers rational_field,
                          rational_field) I (&m:real) P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `m:num` RAT_FINITE_ADELE_MAP_NUM_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_PATCH; ETA_AX];
    X_GEN_TAC `P:real->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(&m:real) IN P` THENL
     [TRANS_TAC EQ_TRANS
       `finite_adele_valuation (ring_of_integers rational_field) P
          (ring_1(finite_adele_ring(ring_of_integers rational_field)))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[finite_adele_valuation; RESTRICTION; IN_ELIM_THM; FINITE_ADELE_RING];
        ASM_SIMP_TAC[FINITE_ADELE_VALUATION_1;
                     RATIONAL_INTEGERS_DEDEKIND_FRACTIONS]];
      TRANS_TAC EQ_TRANS
       `finite_adele_valuation (ring_of_integers rational_field) P
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
             (&m:real))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[finite_adele_valuation; RESTRICTION; IN_ELIM_THM];
        ASM_SIMP_TAC[FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_VAL_M]]];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]]);;

let RAT_IDELE_UNIT_RESIDUE_NUM = prove
 (`!(N:num) (m:num)
    (v:real_finite_adele).
     ~(N = 0) /\ coprime(m:num,N:num) /\
     ring_unit (finite_adele_ring(ring_of_integers rational_field)) v /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\
          ~(P = {ring_0(ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P v
              = &0) /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\
          ~(P = {ring_0(ring_of_integers rational_field)}) /\
          ~((&m:real) IN P)
          ==> v P = finite_adele_map (ring_of_integers rational_field,
                      rational_field) I (&m:real) P)
     ==> (rat_idele_unit_residue N
            (ring_1(infinite_adele_ring rational_field),v) == &m)
         (mod &N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC INT_CONG_PRIME_POWERS THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM INT_CONG_LREM] THEN
  ASM_SIMP_TAC[RAT_IDELE_UNIT_RESIDUE_REM] THEN
  STRIP_ASSUME_TAC(MATCH_MP RAT_IDELE_PRIME_IDEAL_GENERATED (ASSUME `prime p`)) THEN
  SUBGOAL_THEN
   `~((&m:real) IN
      ideal_generated (ring_of_integers rational_field) {&p:real})`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_IN_IDEAL_GENERATED; num_divides;
     COPRIME_DIVISORS; COPRIME_REFL; PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_idele_unit_int_at
      (ideal_generated (ring_of_integers rational_field) {&p:real})
      (ring_1(infinite_adele_ring rational_field),
       v:real_finite_adele) =
    adic_completion_ring_map (ring_of_integers rational_field)
      (ideal_generated (ring_of_integers rational_field) {&p:real})
      (&m:real)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `adic_completion_ring_map (ring_of_integers rational_field)
        (ideal_generated (ring_of_integers rational_field) {&p:real})
        (&m:real) IN
      ring_carrier(adic_completion_ring (ring_of_integers rational_field)
        (ideal_generated (ring_of_integers rational_field) {&p:real}))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers rational_field`;
        `ideal_generated (ring_of_integers rational_field) {&p:real}`]
        RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
        RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_CLOSED];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_FRACTIONATE_REGULAR_INJ THEN
    EXISTS_TAC `adic_completion_ring (ring_of_integers rational_field) (ideal_generated
      (ring_of_integers rational_field) {&p:real})` THEN
    ASM_SIMP_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM; RING_UNIT_IN_CARRIER;
      RAT_IDELE_UNIT_INT_AT_FINITE_UNIT] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
      `I:real->real`;
      `ideal_generated (ring_of_integers rational_field) {&p:real}`]
      DEDEKIND_ADIC_COMPLETION_FIELD) THEN
    ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; I_THM; RING_OF_INTEGERS_RATIONAL_FIELD;
      INTEGER_CLOSED];
    ALL_TAC] THEN
  ASM_SMT_TAC[RAT_IDEAL_POW_COSET_INT; adic_completion_ring_map; RAT_IDELE_UNIT_RESIDUES;
    RING_UNIT_IN_CARRIER]);;

let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_CRT_IDELE = prove
 (`!(N:num) (m:num).
     ~(N = 0) /\ coprime(m:num,N:num)
     ==> ?y. ring_unit (adele_ring rational_field) y /\
             (rat_idele_unit_residue N y == &m) (mod &N)`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[RING_UNIT_1; COPRIME_0; INT_CONG_MOD_1;
    FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_CRT_UNIT; adele_ring;
    RING_UNIT_PROD_RING; RAT_IDELE_UNIT_RESIDUE_NUM]);;

let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_RES_INV = prove
 (`!N (x:real_adele).
     ~(N = 0) /\ ring_unit (adele_ring rational_field) x
     ==> (rat_idele_unit_residue N x *
          rat_idele_unit_residue N (ring_inv (adele_ring rational_field) x)
          == &1) (mod &N)`,
  ASM_SMT_TAC[adele_ring; PROD_RING; RAT_IDELE_UNIT_RESIDUE_MUL; RING_UNIT_INV; RING_MUL_RINV;
    RAT_IDELE_UNIT_RESIDUE_ONE; INT_CONG_SYM; INT_CONG_TRANS]);;

let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_CHI_EQ = prove
 (`!(chi:real_adele->complex)
    N (x:real_adele) y.
     finite_order_hecke_character rational_field chi /\ ~(N = 0) /\
     hecke_admits_modulus rational_field chi
       (ideal_generated (ring_of_integers rational_field) {&N:real}) /\
     ring_unit (adele_ring rational_field) x /\
     ring_unit (adele_ring rational_field) y /\
     (rat_idele_unit_residue N x == rat_idele_unit_residue N y) (mod &N)
     ==> chi x = chi y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`chi:real_adele->complex`;
    `N:num`; `ring_mul (adele_ring rational_field) x
                (ring_inv (adele_ring rational_field) y)`]
    FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_CHI_RES_ONE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
    MP_TAC(SPECL [`N:num`; `x:real_adele`;
      `ring_inv (adele_ring rational_field) y`] RAT_IDELE_UNIT_RESIDUE_MUL)
        THEN
    MP_TAC(SPECL [`N:num`; `y:real_adele`]
      FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_RES_INV) THEN
    ASM_SIMP_TAC[RING_UNIT_INV] THEN
    UNDISCH_TAC `(rat_idele_unit_residue N x == rat_idele_unit_residue N y)
                 (mod &N)` THEN
    MESON_TAC[INTEGER_RULE
     `!a b c d n:int. (a == b) (mod n) ==> (b * c == &1) (mod n) ==>
                     (d == a * c) (mod n) ==> (d == &1) (mod n)`];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`adele_ring rational_field`; `y:real_adele`; `x:real_adele`]
    RING_MUL_UNIT_MUL_INV) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group(adele_ring rational_field),
                        unit_group complex_ring)
     (chi:real_adele->complex)` MP_TAC THENL
   [ASM_SMT_TAC[finite_order_hecke_character; hecke_character];
    ALL_TAC] THEN
  ASM_SIMP_TAC[group_homomorphism; UNIT_GROUP; IN_ELIM_THM; RING_UNIT_MUL; RING_UNIT_INV;
    COMPLEX_RING_CLAUSES; COMPLEX_MUL_RID]);;

let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_RES_COPRIME = prove
 (`!N (x:real_adele).
     ~(N = 0) /\ ring_unit (adele_ring rational_field) x
     ==> &(num_of_int(rat_idele_unit_residue N x rem &N)) =
         rat_idele_unit_residue N x rem &N /\
         coprime(num_of_int(rat_idele_unit_residue N x rem &N),N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_RES_INV) THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; num_coprime; INT_REM_POS; INT_OF_NUM_EQ; INT_REM_DIV] THEN
  SPEC_TAC(`rat_idele_unit_residue N x div &N`,`q:int`) THEN
  SPEC_TAC(`rat_idele_unit_residue N
              (ring_inv (adele_ring rational_field) x)`,`b:int`) THEN
  SPEC_TAC(`rat_idele_unit_residue N x`,`a:int`) THEN
  SPEC_TAC(`&N:int`,`n:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* C4 FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS: a                  *)
(* finite-order Hecke character admitting the modulus (N) is the             *)
(* idele character of a Dirichlet character mod N. The local lemmas          *)
(* are in proof order.                                                       *)
let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS =
  prove
   (`!(chi:real_adele->complex)
     (N:num).
          finite_order_hecke_character rational_field chi /\ ~(N = 0) /\
          hecke_admits_modulus rational_field chi
           (ideal_generated (ring_of_integers rational_field) {&N:real})
          ==> ?c:num->complex.
                  dirichlet_character N c /\
                  !x. x IN group_carrier(unit_group(adele_ring rational_field))
                      ==> dirichlet_idele_char N c x = chi x`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_homomorphism (unit_group(adele_ring rational_field),
                          unit_group complex_ring)
       chi`
    MP_TAC THENL
     [ASM_SMT_TAC[finite_order_hecke_character; hecke_character];
      ALL_TAC] THEN
    SIMP_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
      COMPLEX_RING_CLAUSES; FIELD_UNIT; FIELD_COMPLEX_RING; IN_UNIV] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nz") (LABEL_TAC "mul" o last o
      CONJUNCTS)) THEN
    ABBREV_TAC
     `ys = \n. @y. ring_unit (adele_ring rational_field) y /\
             (rat_idele_unit_residue N y == &n) (mod &N)` THEN
    SUBGOAL_THEN
     `!n. coprime(n:num,N:num)
          ==> ring_unit (adele_ring rational_field) (ys n) /\
              (rat_idele_unit_residue N (ys n) == &n) (mod &N)`
    (LABEL_TAC "ys") THENL
     [ASM_SMT_TAC[FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_CRT_IDELE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x n.
        ring_unit (adele_ring rational_field) x /\ coprime(n:num,N:num) /\
        (rat_idele_unit_residue N x == &n) (mod &N)
        ==> (chi(ys n):complex) = chi x`
    (LABEL_TAC "h5") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC
      FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_CHI_EQ THEN
      EXISTS_TAC `N:num` THEN ASM_SMT_TAC[INT_CONG_SYM; INT_CONG_TRANS];
      ALL_TAC] THEN
    EXISTS_TAC `\n. if coprime(n:num,N:num)
                    then complex_inv(chi((ys:num->real_adele) n))
                    else Cx(&0)` THEN
    REWRITE_TAC[dirichlet_character; dirichlet_idele_char] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN
      SUBGOAL_THEN `coprime(n + N:num,N:num) <=> coprime(n:num,N:num)`
        ASSUME_TAC THENL
       [CONV_TAC NUMBER_RULE; ASM_REWRITE_TAC[]] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
      USE_THEN "h5" MATCH_MP_TAC THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_ADD] THEN
      USE_THEN "ys" (fun th -> MP_TAC(CONJUNCT2(MP (SPEC `n:num` th)
        (ASSUME `coprime(n:num,N:num)`)))) THEN CONV_TAC INTEGER_RULE;
      ASM_SMT_TAC[COMPLEX_INV_EQ_0];
      REPEAT GEN_TAC THEN
      REWRITE_TAC[COPRIME_LMUL] THEN
      ASM_CASES_TAC `coprime(m:num,N:num)` THEN ASM_CASES_TAC `coprime(n:num,
        N:num)` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; GSYM COMPLEX_INV_MUL] THEN
      AP_TERM_TAC THEN
      USE_THEN "ys" (fun th -> MP_TAC(MP (SPEC `n:num` th)
        (ASSUME `coprime(n:num,N:num)`))) THEN
      USE_THEN "ys" (fun th -> MP_TAC(MP (SPEC `m:num` th)
        (ASSUME `coprime(m:num,N:num)`))) THEN
      REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS `(chi(ring_mul (adele_ring rational_field) (ys(m:num)) (ys(n:num))):
        complex)` THEN
      CONJ_TAC THENL
       [USE_THEN "h5" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_UNIT_MUL; COPRIME_LMUL] THEN
        MP_TAC(MATCH_MP RAT_IDELE_UNIT_RESIDUE_MUL (CONJ (ASSUME `~(N = 0)`)
         (CONJ (ASSUME `ring_unit (adele_ring rational_field) (ys(m:num))`)
          (ASSUME `ring_unit (adele_ring rational_field) (ys(n:num))`)))) THEN
        REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
        UNDISCH_TAC `(rat_idele_unit_residue N (ys m) == &m) (mod &N)` THEN
        UNDISCH_TAC `(rat_idele_unit_residue N (ys n) == &n) (mod &N)` THEN
        CONV_TAC INTEGER_RULE;
        USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ASM_SMT_TAC[FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS_LEMMA_RES_COPRIME;
        COMPLEX_INV_INV;
        INT_CONG_RREM; INT_CONG_REFL]]);;

(* C5 FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR: every                         *)
(* finite-order Hecke character of rational_field is the idele               *)
(* character of a Dirichlet character.                                       *)
let FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR = prove
 (`!(chi:real_adele->complex).
        finite_order_hecke_character rational_field chi
        ==> ?(N:num) (c:num->complex).
                ~(N = 0) /\ dirichlet_character N c /\
                !x. x IN group_carrier(unit_group(adele_ring rational_field))
                    ==> dirichlet_idele_char N c x = chi x`,
  ASM_SMT_TAC[HECKE_CHARACTER_RAT_EXISTS_ADMITS_MODULUS;
    FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR_OF_MODULUS]);;

let DIRICHLET_IDELE_CHAR_MUL_NORM_DET_HECKE_GENERATOR_LEMMA_HDET = prove
 (`!(k:A ring) (P:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) P /\
     ~(P = {ring_0 k})
     ==> ring_matrix_det (adele_ring k) (hecke_generator k P) =
         uniformizer_idele k P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL HECKE_GENERATOR) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
  REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(hecke_generator (k:A ring) P)$1$1 IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(hecke_generator (k:A ring) P)$1$2 = ring_0(adele_ring k) /\
    (hecke_generator k P)$2$1 = ring_0(adele_ring k) /\
    (hecke_generator k P)$2$2 = ring_1(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[hecke_generator; finite_gl_embedding; local_gl_embedding;
             LAMBDA_BETA; DIMINDEX_2; ARITH; ring_mat2] THEN
    REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ; FINITE_ADELE_RING;
                finite_adele_splice; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_RID;
               RING_MUL_LZERO; RING_SUB_RZERO] THEN
  SIMP_TAC[hecke_generator; finite_gl_embedding; local_gl_embedding;
           LAMBDA_BETA; DIMINDEX_2; ARITH; ring_mat2] THEN
  REWRITE_TAC[uniformizer_idele; PAIR_EQ; finite_adele_splice;
              FINITE_ADELE_RING; RESTRICTION_EXTENSION;
              CONJUNCT1 RING_OF_INTEGERS] THEN
  SIMP_TAC[RESTRICTION] THEN MESON_TAC[]);;

let RAT_UNIFORMIZER_IDELE_VALUATION = prove
 (`!p. prime p
       ==> ring_unit (adele_ring rational_field)
             (uniformizer_idele rational_field
               (ideal_generated (ring_of_integers rational_field)
                 {&p:real})) /\
           !Q. prime_ideal (ring_of_integers rational_field) Q /\
               ~(Q = {ring_0(ring_of_integers rational_field)})
               ==> finite_adele_valuation (ring_of_integers rational_field) Q
                     (SND(uniformizer_idele rational_field
                           (ideal_generated (ring_of_integers rational_field)
                             {&p:real}))) =
                   if Q = ideal_generated (ring_of_integers rational_field)
                            {&p:real}
                   then &1 else &0`,
  ASM_SMT_TAC[UNIFORMIZER_IDELE_VALUATION; RAT_IDELE_PRIME_IDEALS; NUMBER_FIELD_RATIONAL_FIELD;
    RING_OF_INTEGERS]);;

let DIRICHLET_IDELE_CHAR_MUL_NORM_DET_HECKE_GENERATOR_LEMMA_YV = prove
 (`!p. prime p
       ==> ring_unit (finite_adele_ring(ring_of_integers rational_field))
             (ring_mul (finite_adele_ring(ring_of_integers rational_field))
               (finite_adele_map (ring_of_integers rational_field,
                                  rational_field) I (&p:real))
               (ring_inv (finite_adele_ring(ring_of_integers rational_field))
                 (SND(uniformizer_idele rational_field
                   (ideal_generated (ring_of_integers rational_field)
                     {&p:real}))))) /\
           (!Q. prime_ideal (ring_of_integers rational_field) Q /\
                ~(Q = {ring_0(ring_of_integers rational_field)})
                ==> finite_adele_valuation (ring_of_integers rational_field) Q
                     (ring_mul
                       (finite_adele_ring(ring_of_integers rational_field))
                       (finite_adele_map (ring_of_integers rational_field,
                                          rational_field) I (&p:real))
                       (ring_inv
                         (finite_adele_ring(ring_of_integers rational_field))
                         (SND(uniformizer_idele rational_field
                           (ideal_generated (ring_of_integers rational_field)
                             {&p:real}))))) = &0) /\
           (!Q. prime_ideal (ring_of_integers rational_field) Q /\
                ~(Q = {ring_0(ring_of_integers rational_field)}) /\
                ~((&p:real) IN Q)
                ==> ring_mul
                      (finite_adele_ring(ring_of_integers rational_field))
                      (finite_adele_map (ring_of_integers rational_field,
                                         rational_field) I (&p:real))
                      (ring_inv
                        (finite_adele_ring(ring_of_integers rational_field))
                        (SND(uniformizer_idele rational_field
                          (ideal_generated (ring_of_integers rational_field)
                            {&p:real})))) Q =
                    finite_adele_map (ring_of_integers rational_field,
                                      rational_field) I (&p:real) Q)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `p:num` RAT_UNIFORMIZER_IDELE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP ADELE_RING_UNIT_SND)
    ASSUME_TAC) THEN
  ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p:real}`
  THEN
  MP_TAC(SPEC `p:num` RAT_IDELE_PRIME_IDEAL_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&p:real) IN ring_carrier rational_field /\
                ~((&p:real) = ring_0 rational_field)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD; RATIONAL_NUM;
     PRIME_IMP_NZ];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RAT_FINITE_ADELE_MAP_NUM_UNIT o
    MATCH_MP PRIME_IMP_NZ) THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_IDELE_VALUATION_MUL; RING_UNIT_INV; FINITE_ADELE_VALUATION_INV;
     RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; FINITE_ADELE_VALUATION_MAP;
     RAT_DEDEKIND_VALUATION_QUOTIENT_CHAR; RING_OF_INTEGERS_RATIONAL_FIELD_QUOTIENT_CHAR];
    X_GEN_TAC `Q:real->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FINITE_ADELE_RING_MUL_INV_AT; uniformizer_idele] THEN
    SUBGOAL_THEN
     `ring_0 rational_field = ring_0(ring_of_integers rational_field)`
    SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ADELICGL2_FINITE_ADELE_EVAL; RING_UNIT_IN_CARRIER; RING_INV_1;
      RING_MUL_RID; RING_OF_INTEGERS_RATIONAL_FIELD_IN_IDEAL_GENERATED; int_of_num_th;
        INT_DIVIDES_REFL]]);;

let DIRICHLET_IDELE_CHAR_MUL_NORM_DET_HECKE_GENERATOR_LEMMA_CHIU = prove
 (`!N (c:num->complex) p.
     ~(N = 0) /\ dirichlet_character N c /\ prime p /\ ~(p divides N)
     ==> dirichlet_idele_char N c
           (uniformizer_idele rational_field
             (ideal_generated (ring_of_integers rational_field) {&p:real})) =
         c p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p:real}`
  THEN
  ABBREV_TAC `fp = finite_adele_map (ring_of_integers rational_field,
                                     rational_field) I (&p:real)` THEN
  ABBREV_TAC `s = SND(uniformizer_idele rational_field P)` THEN
  ABBREV_TAC
   `v = ring_mul (finite_adele_ring(ring_of_integers rational_field))
          (fp:real_finite_adele)
          (ring_inv (finite_adele_ring(ring_of_integers rational_field))
             (s:real_finite_adele))`
                 THEN
  MP_TAC(SPEC `p:num` DIRICHLET_IDELE_CHAR_MUL_NORM_DET_HECKE_GENERATOR_LEMMA_YV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `uniformizer_idele rational_field P =
    (ring_1(infinite_adele_ring rational_field),
     (s:real_finite_adele))` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[uniformizer_idele]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring(ring_of_integers rational_field))
      (s:real_finite_adele) /\
    ring_unit (finite_adele_ring(ring_of_integers rational_field))
      (fp:real_finite_adele)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[adele_ring; RING_UNIT_PROD_RING; RAT_FINITE_ADELE_MAP_NUM_UNIT; PRIME_IMP_NZ;
      RAT_UNIFORMIZER_IDELE_VALUATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rat_idele_unit_residue N
       (ring_1(infinite_adele_ring rational_field),
        (v:real_finite_adele)) ==
     &p) (mod &N)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RAT_IDELE_UNIT_RESIDUE_NUM; PRIME_COPRIME_EQ]; ALL_TAC]
       THEN
  SUBGOAL_THEN
   `rat_idele_unit_residue N
      (ring_1(infinite_adele_ring rational_field),
       (fp:real_finite_adele)) =
    rat_idele_unit_residue N (adele_map rational_field (&p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RAT_IDELE_UNIT_RESIDUE_EQ THEN X_GEN_TAC `Q:real->bool` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `rat_idele_arch_coord (adele_map rational_field (&p)) = &p /\
      rat_idele_arch_coord (ring_1(infinite_adele_ring rational_field),
         (fp:real_finite_adele)) = &1` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[rat_idele_arch_coord; adele_map; infinite_adele_map; INFINITE_ADELE_RING;
        RESTRICTION; RATIONAL_FIELD_CX_COMPLEX_EMBEDDING; IN_RATIONAL_FIELD; RE_CX; RATIONAL_NUM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[rat_idele_unit_at; rat_idele_normalizer; rat_idele_arch_sign; adele_map;
      REAL_OF_NUM_LT; LT_NZ; PRIME_IMP_NZ; REAL_LT_01];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL DIRICHLET_IDELE_CHAR_FINITE_ORDER)
  THEN ASM_REWRITE_TAC[finite_order_hecke_character; hecke_character;
                       group_homomorphism; UNIT_GROUP; IN_ELIM_THM;
                       COMPLEX_RING_CLAUSES; principal_ideles; IN_IMAGE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `dirichlet_idele_char N c (adele_map rational_field (&p)) = Cx(&1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD;
      RATIONAL_NUM; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring rational_field) (uniformizer_idele rational_field P)
      (ring_1(infinite_adele_ring rational_field),
       (v:real_finite_adele)) =
    (ring_1(infinite_adele_ring rational_field),
     (fp:real_finite_adele))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[adele_ring; PROD_RING; PAIR_EQ; RING_MUL_LID; RING_1] THEN
   ASM_SMT_TAC[RING_MUL_UNIT_MUL_INV; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dirichlet_idele_char N c
      (ring_1(infinite_adele_ring rational_field),
       (fp:real_finite_adele)) =
    Cx(&1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[dirichlet_idele_char];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dirichlet_idele_char N c
      (ring_1(infinite_adele_ring rational_field),
       (v:real_finite_adele)) =
    complex_inv(c p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[dirichlet_idele_char] THEN
    UNDISCH_TAC
     `(rat_idele_unit_residue N
         (ring_1(infinite_adele_ring rational_field),
          (v:real_finite_adele)) ==
       &p) (mod &N)` THEN
    REWRITE_TAC[GSYM INT_REM_EQ] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_OF_NUM_REM; NUM_OF_INT_OF_NUM] THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[DIRICHLET_CHARACTER_PERIODIC_GEN];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`uniformizer_idele rational_field P`;
    `(ring_1(infinite_adele_ring rational_field), (v:real_finite_adele))`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1]; ALL_TAC]
       THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`N:num`; `c:num->complex`; `p:num`]
    DIRICHLET_CHARACTER_EQ_0) THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN CONV_TAC COMPLEX_FIELD);;

(* Restore the interface of load time (dirichletidele_iface0, head).         *)
the_interface := dirichletidele_iface0;;
