(* ========================================================================= *)
(* The rational ideles: the sign normalizer and the unit residues of a       *)
(* finite idele.                                                             *)
(*                                                                           *)
(* An idele x of rational_field is a pair of an infinite and a finite adele, *)
(* as in FLT/heckechar.ml's unit_group(adele_ring k) at A = real; O is       *)
(* ring_of_integers rational_field, K_P = fraction_ring(adic_completion_ring *)
(* O P) and O_P = adic_completion_ring O P.                                  *)
(*                                                                           *)
(* Contents.                                                                 *)
(* Definitions:                                                              *)
(*   rat_idele_arch_coord     the real coordinate of FST x;                  *)
(*   rat_idele_arch_sign      its sign, &1 or -- &1;                         *)
(*   rat_idele_normalizer     rho: the sign times the product of the         *)
(*                            p zpow ord_P x over the primes P = (p);        *)
(*   rat_idele_unit_at        x_P / rho(x) in K_P;                           *)
(*   rat_idele_unit_int_at    the same as an element of O_P;                 *)
(*   rat_idele_unit_padic_at  at the prime ideal (p);                        *)
(*   rat_idele_unit_residues  its residues mod p^(index p N)                 *)
(*                            for the primes p dividing N;                   *)
(*   rat_idele_unit_residue   the residue mod N with those                   *)
(*                            residues.                                      *)
(* Theorem RAT_IDELE_UNIT_RESIDUE_IDEAL_BALL:                                *)
(* for ~(M = 0) and a                                                        *)
(* finite idele unit u with all valuations 0, u minus the image of the       *)
(* residue mod M of the idele (1,u) is in the ideal ball of the ideal (M).   *)
(* Its general lemmas are top-level theorems before it                       *)
(* (RAT_IDELE_UNIT_RESIDUES and RAT_IDELE_UNIT_RESIDUE say what the choices  *)
(* in the two residues give); its other lemmas (.._LEMMA_ names) stand above *)
(* it in proof order. CHINESE_REMAINDER_FAMILY (Library/multiplicative.ml)   *)
(* is cited through the last needs line.                                     *)
(* ========================================================================= *)

needs "FLT/adelicgl2.ml";;
needs "FLT/ideles.ml";;
needs "Library/multiplicative.ml";;

(* ------------------------------------------------------------------------- *)
(* Section 1. The definitions.                                               *)
(* ------------------------------------------------------------------------- *)

(* The type of an adele of a field of real numbers.                          *)
new_type_abbrev("real_adele",
  `:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->real->
    bool)->bool)`);;

(* R1 rat_idele_arch_coord.                                                  *)
let rat_idele_arch_coord = new_definition
 `rat_idele_arch_coord
   (x:real_adele) =
        Re(FST x (RESTRICTION (ring_carrier rational_field) Cx))`;;

(* R2 rat_idele_arch_sign.                                                   *)
let rat_idele_arch_sign = new_definition
 `rat_idele_arch_sign x =
        if &0 < rat_idele_arch_coord x then &1 else --(&1:real)`;;

(* R3 rat_idele_normalizer.                                                  *)
let rat_idele_normalizer = new_definition
 `rat_idele_normalizer x =
        rat_idele_arch_sign x *
        product {P | prime_ideal (ring_of_integers rational_field) P /\
                     ~(P = {ring_0(ring_of_integers rational_field)}) /\
                     ~(finite_adele_valuation (ring_of_integers rational_field)
                         P (SND x) = &0)}
                (\P. &(ring_char(quotient_ring
                                  (ring_of_integers rational_field) P)) zpow
                     finite_adele_valuation (ring_of_integers rational_field)
                       P (SND x))`;;

(* R4 rat_idele_unit_at.                                                     *)
let rat_idele_unit_at = new_definition
 `rat_idele_unit_at P x =
        ring_div (fraction_ring(adic_completion_ring
                                  (ring_of_integers rational_field) P))
                 (SND x P)
                 (finite_adele_map (ring_of_integers rational_field,
                                    rational_field) I
                                   (rat_idele_normalizer x) P)`;;

(* R5 rat_idele_unit_int_at.                                                 *)
let rat_idele_unit_int_at = new_definition
 `rat_idele_unit_int_at P x =
        @y. y IN ring_carrier(adic_completion_ring
                                (ring_of_integers rational_field) P) /\
            ring_fractionate (adic_completion_ring
                                (ring_of_integers rational_field) P)
             {a | ring_regular (adic_completion_ring
                                 (ring_of_integers rational_field) P) a} y =
            rat_idele_unit_at P x`;;

(* R6 rat_idele_unit_padic_at.                                               *)
let rat_idele_unit_padic_at = new_definition
 `rat_idele_unit_padic_at p x =
        rat_idele_unit_int_at
         (ideal_generated (ring_of_integers rational_field) {&p}) x`;;

(* R7 rat_idele_unit_residues.                                               *)
let rat_idele_unit_residues = new_definition
 `rat_idele_unit_residues N x =
        RESTRICTION {p | prime p /\ p divides N}
         (\p. @m. &0 <= m /\ m < &(p EXP index p N) /\
                  real_of_int m IN rat_idele_unit_padic_at p x (index p N))`;;

(* R8 rat_idele_unit_residue.                                                *)
let rat_idele_unit_residue = new_definition
 `rat_idele_unit_residue N x =
        @m. &0 <= m /\ m < &N /\
            !p. prime p /\ p divides N
                ==> m rem &(p EXP index p N) = rat_idele_unit_residues N x p`;;

(* ------------------------------------------------------------------------- *)
(* Section 2. The unit residue of a finite idele unit.                       *)
(* ------------------------------------------------------------------------- *)

(* Lemmas of the unit residue of a finite idele unit with all valuations 0.  *)

let RATIONAL_INTEGERS_DEDEKIND_FRACTIONS = prove
 (`dedekind_domain(ring_of_integers rational_field) /\
   field_of_fractions(ring_of_integers rational_field,rational_field) I`,
  SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; NUMBER_FIELD_RATIONAL_FIELD]);;

let RATIONAL_FIELD_CX_COMPLEX_EMBEDDING = prove
 (`RESTRICTION (ring_carrier rational_field) Cx IN
   complex_embeddings rational_field`,
  SIMP_TAC[complex_embeddings; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL; ring_homomorphism;
    RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD; COMPLEX_RING_CLAUSES; SUBSET; RESTRICTION; IN_UNIV;
    RATIONAL_CLOSED; CX_NEG; CX_ADD; CX_MUL]);;

let RAT_IDELE_NORMALIZER_FINITE_UNIT = prove
 (`!u. (!P. prime_ideal (ring_of_integers rational_field) P /\
            ~(P = {ring_0(ring_of_integers rational_field)})
            ==> finite_adele_valuation (ring_of_integers rational_field) P u =
                &0)
       ==> rat_idele_normalizer
             (ring_1(infinite_adele_ring rational_field),u) = &1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rat_idele_normalizer; rat_idele_arch_sign; rat_idele_arch_coord;
              INFINITE_ADELE_RING; RESTRICTION;
                RATIONAL_FIELD_CX_COMPLEX_EMBEDDING; RE_CX;
              REAL_LT_01; REAL_MUL_LID] THEN
  SUBGOAL_THEN
   `{P | prime_ideal (ring_of_integers rational_field) P /\
         ~(P = {ring_0(ring_of_integers rational_field)}) /\
         ~(finite_adele_valuation (ring_of_integers rational_field) P u =
           &0)} = {}`
   (fun th -> REWRITE_TAC[th; PRODUCT_CLAUSES]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]);;

let RAT_IDELE_UNIT_AT_FINITE_UNIT = prove
 (`!u P. u IN ring_carrier(finite_adele_ring(ring_of_integers
   rational_field)) /\
         prime_ideal (ring_of_integers rational_field) P /\
         ~(P = {ring_0(ring_of_integers rational_field)}) /\
         (!P. prime_ideal (ring_of_integers rational_field) P /\
              ~(P = {ring_0(ring_of_integers rational_field)})
              ==> finite_adele_valuation (ring_of_integers rational_field) P
                u =
                  &0)
         ==> rat_idele_unit_at P
               (ring_1(infinite_adele_ring rational_field),u) = u P`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rat_idele_unit_at;
    RAT_IDELE_NORMALIZER_FINITE_UNIT] THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_FINITE_ADELE_MAP
    RATIONAL_INTEGERS_DEDEKIND_FRACTIONS) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
             GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; FINITE_ADELE_RING] THEN
  ASM_SMT_TAC[RESTRICTION; RING_DIV_1; ADELICGL2_FINITE_ADELE_EVAL]);;

let RAT_IDELE_UNIT_INT_AT_FINITE_UNIT = prove
 (`!u P. u IN ring_carrier(finite_adele_ring(ring_of_integers
   rational_field)) /\
         prime_ideal (ring_of_integers rational_field) P /\
         ~(P = {ring_0(ring_of_integers rational_field)}) /\
         (!P. prime_ideal (ring_of_integers rational_field) P /\
              ~(P = {ring_0(ring_of_integers rational_field)})
              ==> finite_adele_valuation (ring_of_integers rational_field) P
                u =
                  &0)
         ==> rat_idele_unit_int_at P
               (ring_1(infinite_adele_ring rational_field),u) IN
             ring_carrier(adic_completion_ring (ring_of_integers
               rational_field)
                            P) /\
             ring_fractionate
              (adic_completion_ring (ring_of_integers rational_field) P)
              {a | ring_regular
                    (adic_completion_ring (ring_of_integers rational_field) P)
                    a}
              (rat_idele_unit_int_at P
                (ring_1(infinite_adele_ring rational_field),u)) = u P`,
  ASM_SMT_TAC[rat_idele_unit_int_at; RAT_IDELE_UNIT_AT_FINITE_UNIT; FINITE_ADELE_VALUATION_INTEGRAL;
    RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; IN_IMAGE]);;

let RAT_IDELE_CRT =
  prove
   (`!N (f:num->int).
       ~(N = 0) /\
       (!p. prime p /\ p divides N ==> &0 <= f p /\ f p < &(p EXP index p N))
       ==> ?m. &0 <= m /\ m < &N /\
               !p. prime p /\ p divides N ==> m rem &(p EXP index p N) = f p`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`{p | prime p /\ p divides N}`; `\p. p EXP index p N`;
                   `\p. num_of_int((f:num->int) p)`]
      CHINESE_REMAINDER_FAMILY) THEN
    REWRITE_TAC[IN_ELIM_THM; pairwise] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[FINITE_DIVISORS];
        ASM_SMT_TAC[COPRIME_EXP; COPRIME_SYM; DISTINCT_PRIME_COPRIME]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `x:num`) THEN
    EXISTS_TAC `&(x MOD N):int` THEN
    ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT; MOD_LT_EQ; INT_OF_NUM_REM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`(f:num->int) p`,`z:int`) THEN REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS;
      NUM_OF_INT_OF_NUM; INT_OF_NUM_LT; INT_OF_NUM_EQ] THEN
    X_GEN_TAC `b:num` THEN REPEAT DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `b MOD (p EXP index p N)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[MOD_LT]] THEN
    REWRITE_TAC[GSYM CONG] THEN
    MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC `x:num` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `N:num` THEN
    ASM_SIMP_TAC[CONG_LMOD; CONG_REFL; PRIMEPOW_DIVIDES_INDEX; LE_REFL]);;

let RAT_IDELE_PRIME_IDEALS = prove
 (`!P. prime_ideal (ring_of_integers rational_field) P /\
       ~(P = {ring_0(ring_of_integers rational_field)}) <=>
       ?p. prime p /\
           P = ideal_generated (ring_of_integers rational_field) {&p}`,
  GEN_TAC THEN
  SUBGOAL_THEN `!n. ring_of_num real_ring n = &n` ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_of_num; REAL_RING_CLAUSES; REAL_OF_NUM_SUC];
    ALL_TAC] THEN
  ASM_SMT_TAC[ring_of_integers; SUBRING_GENERATED; RATIONAL_FIELD_CLAUSES;
    RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL; rational_field; FIELD_REAL_RING; RING_CHAR_EQ_0;
    REAL_RING_CLAUSES]);;

let RAT_IDELE_PRIME_IDEAL_GENERATED = prove
 (`!p. prime p
       ==> prime_ideal (ring_of_integers rational_field)
            (ideal_generated (ring_of_integers rational_field) {&p}) /\
           ~(ideal_generated (ring_of_integers rational_field) {&p} =
             {ring_0(ring_of_integers rational_field)})`,
  MESON_TAC[RAT_IDELE_PRIME_IDEALS]);;

let RAT_IDELE_UNIT_PADIC_RESIDUE_EXISTS = prove
 (`!u p e.
     u IN ring_carrier(finite_adele_ring(ring_of_integers rational_field)) /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\
          ~(P = {ring_0(ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P u =
              &0) /\
     prime p
     ==> ?m. &0 <= m /\ m < &(p EXP e) /\
             real_of_int m IN
             rat_idele_unit_padic_at p
               (ring_1(infinite_adele_ring rational_field),u) e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rat_idele_unit_padic_at] THEN
  ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p}` THEN
  MP_TAC(SPEC `p:num` RAT_IDELE_PRIME_IDEAL_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RAT_IDELE_UNIT_INT_AT_FINITE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SPEC_TAC(`rat_idele_unit_int_at P
              (ring_1(infinite_adele_ring rational_field),u)`,
           `y:num->real->bool`) THEN
  X_GEN_TAC `y:num->real->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
                 `y:num->real->bool`] ADIC_COMPLETION_RING_COMPONENTS) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC o SPEC `e:num` o
             CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?k. a = real_of_int k` (X_CHOOSE_THEN `k:int` SUBST_ALL_TAC)
  THENL
   [ASM_MESON_TAC[REAL_OF_INT_OF_REAL;
     RING_OF_INTEGERS_RATIONAL_FIELD];
    ALL_TAC] THEN
  EXISTS_TAC `k rem &(p EXP e)` THEN
  MP_TAC(SPECL [`k:int`; `&(p EXP e):int`] INT_DIVISION) THEN
  ASM_SIMP_TAC[INT_ABS_NUM; INT_OF_NUM_EQ; EXP_EQ_0; PRIME_IMP_NZ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (fun th -> REWRITE_TAC[])) THEN
  ASM_SIMP_TAC[IN_RING_COSET; RING_COSET_EQ; RING_IDEAL_IDEAL_POW;
               RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_REAL_OF_INT]
                 THEN
  EXPAND_TAC "P" THEN
  SIMP_TAC[IDEAL_POW_PRINCIPAL; RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_CLOSED;
    RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES; GSYM int_sub_th; REAL_OF_NUM_POW;
    RING_OF_INTEGERS_RATIONAL_FIELD_IN_IDEAL_GENERATED;
    INTEGER_RULE `n divides (a - b:int) <=> (a == b) (mod n)`; INT_CONG_LREM] THEN
  CONV_TAC INTEGER_RULE);;

(* What the two choices in rat_idele_unit_residues and                       *)
(* rat_idele_unit_residue give for (1,u), u with all valuations 0.           *)

let RAT_IDELE_UNIT_RESIDUES = prove
 (`!N u p.
     u IN ring_carrier(finite_adele_ring(ring_of_integers rational_field)) /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\
          ~(P = {ring_0(ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P u =
              &0) /\
     prime p /\ p divides N
     ==> &0 <= rat_idele_unit_residues N
                (ring_1(infinite_adele_ring rational_field),u) p /\
         rat_idele_unit_residues N
          (ring_1(infinite_adele_ring rational_field),u) p <
         &(p EXP index p N) /\
         real_of_int(rat_idele_unit_residues N
                      (ring_1(infinite_adele_ring rational_field),u) p) IN
         rat_idele_unit_int_at
          (ideal_generated (ring_of_integers rational_field) {&p})
          (ring_1(infinite_adele_ring rational_field),u) (index p N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[rat_idele_unit_residues; RESTRICTION; IN_ELIM_THM;
                  GSYM rat_idele_unit_padic_at] THEN
  ASM_SMT_TAC[RAT_IDELE_UNIT_PADIC_RESIDUE_EXISTS]);;

let RAT_IDELE_UNIT_RESIDUE = prove
 (`!N u.
     ~(N = 0) /\
     u IN ring_carrier(finite_adele_ring(ring_of_integers rational_field)) /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\
          ~(P = {ring_0(ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P u =
              &0)
     ==> &0 <= rat_idele_unit_residue N
                (ring_1(infinite_adele_ring rational_field),u) /\
         rat_idele_unit_residue N
          (ring_1(infinite_adele_ring rational_field),u) < &N /\
         !p. prime p /\ p divides N
             ==> rat_idele_unit_residue N
                  (ring_1(infinite_adele_ring rational_field),u) rem
                 &(p EXP index p N) =
                 rat_idele_unit_residues N
                  (ring_1(infinite_adele_ring rational_field),u) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `rat_idele_unit_residues N
    (ring_1(infinite_adele_ring rational_field),u)`] RAT_IDELE_CRT) THEN
  ASM_SMT_TAC[RAT_IDELE_UNIT_RESIDUES; rat_idele_unit_residue]);;

let RAT_IDELE_UNIT_PADIC_KERNEL = prove
 (`!p e (y:num->real->bool) m.
     prime p /\
     y IN ring_carrier(adic_completion_ring (ring_of_integers rational_field)
       (ideal_generated (ring_of_integers rational_field) {&p})) /\
     real_of_int m IN y e
     ==> ?w. w IN ring_carrier(adic_completion_ring (ring_of_integers
       rational_field) (ideal_generated (ring_of_integers rational_field)
         {&p})) /\
             ring_sub (adic_completion_ring (ring_of_integers rational_field)
               (ideal_generated (ring_of_integers rational_field) {&p}))
               y (adic_completion_ring_map (ring_of_integers rational_field)
                 (ideal_generated (ring_of_integers rational_field) {&p})
                   (real_of_int m)) =
             ring_mul (adic_completion_ring (ring_of_integers rational_field)
               (ideal_generated (ring_of_integers rational_field) {&p}))
               (adic_completion_ring_map (ring_of_integers rational_field)
                 (ideal_generated (ring_of_integers rational_field) {&p}) (&p
                   pow e)) w`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p:real}`
  THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers rational_field) (P:real->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `adic_completion_ring_map (ring_of_integers rational_field) P
      (real_of_int m) IN
    ring_carrier(adic_completion_ring (ring_of_integers rational_field) P)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; RING_OF_INTEGERS_RATIONAL_FIELD;
      INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `&p:real`;
    `ring_sub (adic_completion_ring (ring_of_integers rational_field) P) y
       (adic_completion_ring_map (ring_of_integers rational_field) P
          (real_of_int m))`; `e:num`]
    ADIC_COMPLETION_RING_PRINCIPAL_KERNEL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_SUB; RING_OF_INTEGERS_RATIONAL_FIELD;
    INTEGER_CLOSED] THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`; `e:num`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT) THEN
  DISCH_THEN(MP_TAC o SPECL [`y:num->real->bool`;
    `adic_completion_ring_map (ring_of_integers rational_field) P
       (real_of_int m)`] o
             MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[adic_completion_ring_map] THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
    `y:num->real->bool`] ADIC_COMPLETION_RING_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC o SPEC `e:num` o
             CONJUNCT1) THEN
  SUBGOAL_THEN
   `(y:num->real->bool) e =
    ring_coset (ring_of_integers rational_field)
      (ideal_pow (ring_of_integers rational_field) P e) (real_of_int m)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_RING_COSET; RING_IDEAL_IDEAL_POW;
      RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset (ring_of_integers rational_field)
      (ideal_pow (ring_of_integers rational_field) P e) (real_of_int m) IN
    ring_carrier(quotient_ring (ring_of_integers rational_field)
      (ideal_pow (ring_of_integers rational_field) P e))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW; IN_ELIM_THM] THEN
    MESON_TAC[RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_REFL; QUOTIENT_RING_0; RING_IDEAL_IDEAL_POW]);;

let RAT_IDELE_UNIT_RESIDUE_IDEAL_BALL_LEMMA_UNIT = prove
 (`!p c. prime p /\ ~(p divides c)
         ==> ring_unit
              (adic_completion_ring (ring_of_integers rational_field)
                (ideal_generated (ring_of_integers rational_field) {&p}))
              (adic_completion_ring_map (ring_of_integers rational_field)
                (ideal_generated (ring_of_integers rational_field) {&p})
                (&c))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ADIC_COMPLETION_RING_UNIT o snd) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers rational_field`;
                   `ideal_generated (ring_of_integers rational_field) {&p}`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
      RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_CLOSED];
    DISCH_THEN SUBST1_TAC] THEN
  X_GEN_TAC `n:num` THEN SIMP_TAC[adic_completion_ring_map; RING_UNIT_QUOTIENT_RING_COSET;
    RING_IDEAL_IDEAL_POW; RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_CLOSED] THEN
  SIMP_TAC[IDEAL_POW_PRINCIPAL; RING_OF_INTEGERS_RATIONAL_FIELD;
           INTEGER_CLOSED] THEN
  REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES] THEN
  SUBGOAL_THEN `?z:int. (&c * z == &1) (mod &(p EXP n))`
   (X_CHOOSE_THEN `z:int` MP_TAC)
  THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `coprime(c:int,m) ==> ?z. (c * z == &1) (mod m)`) THEN
    ASM_SMT_TAC[num_coprime; COPRIME_EXP; COPRIME_SYM; PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> EXISTS_TAC `real_of_int z` THEN MP_TAC th) THEN
  MP_TAC(SPECL [`p EXP n`; `&c * z - &1:int`]
    RING_OF_INTEGERS_RATIONAL_FIELD_IN_IDEAL_GENERATED) THEN
  REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; REAL_OF_NUM_POW;
              INTEGER_REAL_OF_INT] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC INTEGER_RULE);;

let RAT_IDELE_UNIT_RESIDUE_IDEAL_BALL_LEMMA_DIVM = prove
 (`!p M w.
     prime p /\ ~(M = 0) /\ w IN ring_carrier(adic_completion_ring
       (ring_of_integers rational_field) (ideal_generated (ring_of_integers
         rational_field) {&p}))
     ==> ring_mul (adic_completion_ring (ring_of_integers rational_field)
       (ideal_generated (ring_of_integers rational_field) {&p}))
           (adic_completion_ring_map (ring_of_integers rational_field)
             (ideal_generated (ring_of_integers rational_field) {&p}) (&p pow
               index p M)) w IN
         ideal_generated (adic_completion_ring (ring_of_integers
           rational_field) (ideal_generated (ring_of_integers rational_field)
             {&p}))
           (IMAGE (adic_completion_ring_map (ring_of_integers rational_field)
             (ideal_generated (ring_of_integers rational_field) {&p}))
                  (ideal_generated (ring_of_integers rational_field) {&M}))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL RAT_IDELE_UNIT_RESIDUE_IDEAL_BALL_LEMMA_UNIT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `v:num->real->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`;
                 `ideal_generated (ring_of_integers rational_field) {&p:real}`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ABBREV_TAC `f = adic_completion_ring_map (ring_of_integers rational_field)
    (ideal_generated (ring_of_integers rational_field) {&p})` THEN
  ABBREV_TAC `Zp = adic_completion_ring (ring_of_integers rational_field)
    (ideal_generated (ring_of_integers rational_field) {&p:real})` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. integer x ==> (f:real->num->real->bool) x IN ring_carrier Zp`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE;
      RING_OF_INTEGERS_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:real->num->real->bool)(&M) =
    ring_mul Zp (f(&p pow index p M)) (f(&c))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES;
     RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_CLOSED; REAL_OF_NUM_POW; REAL_OF_NUM_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul Zp ((f:real->num->real->bool)(&c)) (ring_mul Zp v w) = w`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID]; ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE `!s t x:A. x IN s /\ s SUBSET t ==> x IN t`) THEN
  EXISTS_TAC `ideal_generated Zp {(f:real->num->real->bool)(&M)}` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; INTEGER_CLOSED; ring_divides; RING_MUL] THEN
    EXISTS_TAC `ring_mul Zp (v:num->real->bool) w` THEN
    ASM_SIMP_TAC[RING_MUL; INTEGER_CLOSED; GSYM RING_MUL_ASSOC];
    ASM_SIMP_TAC[IDEAL_GENERATED_MONO; SING_SUBSET; FUN_IN_IMAGE; IN_IDEAL_GENERATED_SELF;
      RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_CLOSED]]);;

let RAT_IDELE_UNIT_RESIDUE_IDEAL_BALL_LEMMA_MAP_COMP = prove
 (`!(k:A ring) (P:A->bool) (b:A).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ b IN ring_carrier(ring_of_integers k)
        ==> finite_adele_map (ring_of_integers k,k) I b P =
            ring_fractionate (adic_completion_ring (ring_of_integers k) P)
             {a | ring_regular (adic_completion_ring (ring_of_integers k) P)
                               a}
             (adic_completion_ring_map (ring_of_integers k) P b)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM;
                  RING_OF_INTEGERS] THEN
  ASM_SMT_TAC[RING_OF_INTEGERS_FRACTION_FIELD; DEDEKIND_ADIC_COMPLETION_FIELD; RING_OF_INTEGERS;
    I_THM]);;

(* The type of a finite adele of a field of real numbers.                    *)
new_type_abbrev("real_finite_adele",
  `:(real->bool)->(num->real->bool)#(num->real->bool)->bool`);;

let RAT_IDELE_UNIT_RESIDUE_IDEAL_BALL_LEMMA_BALL_AT = prove
 (`!M (u:real_finite_adele) m P.
     ~(M = 0) /\
     u IN ring_carrier(finite_adele_ring (ring_of_integers rational_field)) /\
     (!P. prime_ideal (ring_of_integers rational_field) P /\ ~(P = {ring_0
       (ring_of_integers rational_field)})
          ==> finite_adele_valuation (ring_of_integers rational_field) P u =
            &0) /\
     (!p. prime p /\ p divides M
          ==> real_of_int m IN rat_idele_unit_padic_at p
            (ring_1(infinite_adele_ring rational_field),u) (index p M)) /\
     prime_ideal (ring_of_integers rational_field) P /\ ~(P = {ring_0
       (ring_of_integers rational_field)})
     ==> ring_sub (finite_adele_ring (ring_of_integers rational_field)) u
          (finite_adele_map ((ring_of_integers
            rational_field),rational_field) I (real_of_int m)) P IN
         IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers
           rational_field) P) {a | ring_regular (adic_completion_ring
             (ring_of_integers rational_field) P) a})
               (ideal_generated (adic_completion_ring (ring_of_integers
                 rational_field) P)
                 (IMAGE (adic_completion_ring_map (ring_of_integers
                   rational_field) P)
                        (ideal_generated (ring_of_integers rational_field)
                          {&M})))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[FINITE_ADELE_RING_COMPONENTS]
    THEN
  ABBREV_TAC `y = rat_idele_unit_int_at P (ring_1(infinite_adele_ring
    rational_field),u)` THEN
  MP_TAC(SPEC_ALL RAT_IDELE_UNIT_INT_AT_FINITE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`rational_field`; `P:real->bool`; `real_of_int m`]
    RAT_IDELE_UNIT_RESIDUE_IDEAL_BALL_LEMMA_MAP_COMP) THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; NUMBER_FIELD_RATIONAL_FIELD;
              RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_REAL_OF_INT]
                THEN
  ANTS_TAC THENL [ASM_MESON_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `adic_completion_ring_map (ring_of_integers rational_field) P
    (real_of_int m) IN
                ring_carrier (adic_completion_ring (ring_of_integers
                  rational_field) P)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(ring_of_integers rational_field)`; `P:real->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
      RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers rational_field)
    P)`; `{a | ring_regular (adic_completion_ring (ring_of_integers
      rational_field) P) a}`]
    RING_HOMOMORPHISM_FRACTIONATE) THEN
  REWRITE_TAC[RING_MULTSYS_REGULAR; GSYM fraction_ring] THEN
  DISCH_THEN(MP_TAC o SPECL [`y:num->real->bool`;
    `adic_completion_ring_map (ring_of_integers rational_field) P
      (real_of_int m)`] o
    MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN
  SUBGOAL_THEN `?p. prime p /\ P = ideal_generated (ring_of_integers
    rational_field) {&p}`
  (X_CHOOSE_THEN `p:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
   [ASM_MESON_TAC[RAT_IDELE_PRIME_IDEALS]; ALL_TAC] THEN
  SUBGOAL_THEN `real_of_int m IN (y:num->real->bool) (index p M)`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `(p:num) divides M` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
      ASM_REWRITE_TAC[rat_idele_unit_padic_at];
      ALL_TAC] THEN
    SUBGOAL_THEN `index p M = 0` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[INDEX_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(ring_of_integers rational_field)`; `ideal_generated
      (ring_of_integers rational_field) {&p}`;
                   `y:num->real->bool`] ADIC_COMPLETION_RING_COMPONENTS) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC o SPEC `0` o
               CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_RATIONAL_FIELD; IN_RING_COSET; RING_COSET_EQ;
      RING_IDEAL_IDEAL_POW; INTEGER_REAL_OF_INT; IDEAL_POW_0; RING_SUB];
    ALL_TAC] THEN
  ASM_SMT_TAC[RAT_IDELE_UNIT_PADIC_KERNEL; RAT_IDELE_UNIT_RESIDUE_IDEAL_BALL_LEMMA_DIVM]);;

let RAT_IDELE_UNIT_RESIDUE_IDEAL_BALL_LEMMA_COSET_REM = prove
 (`!p e (y:num->real->bool) m.
     prime p /\
     y IN ring_carrier(adic_completion_ring (ring_of_integers rational_field)
                         (ideal_generated (ring_of_integers rational_field)
                           {&p})) /\
     real_of_int(m rem &(p EXP e)) IN y e
     ==> real_of_int m IN y e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(ring_of_integers rational_field)`; `(ideal_generated
    (ring_of_integers rational_field) {&p})`;
                 `y:num->real->bool`] ADIC_COMPLETION_RING_COMPONENTS) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC o SPEC `e:num` o
             CONJUNCT1) THEN
  UNDISCH_TAC `real_of_int(m rem &(p EXP e)) IN (y:num->real->bool) e` THEN
  ASM_SIMP_TAC[IN_RING_COSET; RING_IDEAL_IDEAL_POW; RING_OF_INTEGERS_RATIONAL_FIELD;
    INTEGER_REAL_OF_INT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_POW; RING_OF_INTEGERS_RATIONAL_FIELD;
    INTEGER_REAL_OF_INT; IDEAL_POW_PRINCIPAL; INTEGER_CLOSED;
    RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES; GSYM int_sub_th; REAL_OF_NUM_POW;
    RING_OF_INTEGERS_RATIONAL_FIELD_IN_IDEAL_GENERATED;
    INTEGER_RULE `n divides (a - b:int) <=> (a == b) (mod n)`; INT_CONG_RREM] THEN
  CONV_TAC INTEGER_RULE);;

let RAT_IDELE_UNIT_RESIDUE_IDEAL_BALL =
  prove
   (`!M (u:real_finite_adele).
      ~(M = 0) /\
      u IN group_carrier(unit_group(finite_adele_ring
                                      (ring_of_integers rational_field))) /\
      (!P. prime_ideal (ring_of_integers rational_field) P /\
           ~(P = {ring_0(ring_of_integers rational_field)})
           ==> finite_adele_valuation (ring_of_integers rational_field) P u =
               &0)
      ==> ring_sub (finite_adele_ring(ring_of_integers rational_field)) u
           (finite_adele_map (ring_of_integers rational_field,rational_field) I
             (&(num_of_int(rat_idele_unit_residue M
                            (ring_1(infinite_adele_ring rational_field),u)))))
          IN finite_adele_ideal_ball (ring_of_integers rational_field)
              (ideal_generated (ring_of_integers rational_field) {&M})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `u IN ring_carrier(finite_adele_ring (ring_of_integers
      rational_field))` ASSUME_TAC THENL
     [UNDISCH_TAC `u IN group_carrier(unit_group(finite_adele_ring
       (ring_of_integers rational_field)))` THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN MESON_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `u:real_finite_adele`] RAT_IDELE_UNIT_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `m = rat_idele_unit_residue M (ring_1(infinite_adele_ring
      rational_field),u)` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&(num_of_int m):real = real_of_int m` SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[finite_adele_ideal_ball; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`(ring_of_integers rational_field)`; `rational_field`;
        `I:real->real`]
        RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
      ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
        IN_RATIONAL_FIELD; RATIONAL_INTEGER; INTEGER_REAL_OF_INT];
      X_GEN_TAC `q:real->bool` THEN STRIP_TAC THEN
      MATCH_MP_TAC RAT_IDELE_UNIT_RESIDUE_IDEAL_BALL_LEMMA_BALL_AT THEN
      ASM_SMT_TAC[RAT_IDELE_UNIT_RESIDUES; RAT_IDELE_UNIT_RESIDUE_IDEAL_BALL_LEMMA_COSET_REM;
        rat_idele_unit_padic_at; RAT_IDELE_UNIT_INT_AT_FINITE_UNIT; RAT_IDELE_PRIME_IDEALS]]);;
