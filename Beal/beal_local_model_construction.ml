(* ========================================================================= *)
(* The construction of local models: every price on a field of               *)
(* characteristic 0 in which the prime p is small and which receives the     *)
(* algebraic numbers carries a local model (BEAL_LM_EXISTS_OF_PRICE), and    *)
(* the chosen one, beal_lm_make, whose stage subrings contain a given        *)
(* finite set of lab scalars (BEAL_LM_MEM_MAKE).                             *)
(*                                                                           *)
(*   beal_lm_construction_ball p P S n     the elements of S of absolute     *)
(*                                         value <= |p|^n                    *)
(*   beal_lm_construction_ring_at p P S n  the quotient ring of S by the     *)
(*                                         ball                              *)
(*   beal_lm_construction_pi p P S n       the quotient map                  *)
(*   beal_lm_construction_scalars p P      the integers of P whose residue   *)
(*                                         modulo the ball of radius |p| is  *)
(*                                         integral over Z                   *)
(*   beal_lm_with_price Lm P               the model Lm with the price P     *)
(*   beal_lm_make p P base                 the chosen local model above the  *)
(*                                         price P                           *)
(*                                                                           *)
(* Theorems.                                                                 *)
(* - BEAL_LM_CONSTRUCTION_PRIMITIVE, _INTEGRAL_OF_PRIMITIVE: two facts on    *)
(*   integer polynomials.                                                    *)
(* - The balls, their quotients, the scalars: BEAL_LM_CONSTRUCTION_BALL      *)
(*   (the ball is an ideal), _PI and _PI_EQ_ZERO (the quotient map is a      *)
(*   surjective ring homomorphism with kernel the ball), _AEVAL_ZERO,        *)
(*   _CAST_POW, _SCALARS (the scalars are a subring), _SCALARS_LE_INT,       *)
(*   _ALG_MEM, _LT_MEM, _INTEGRAL, _FINITE_OF_COVER, _FINITE.                *)
(* - The construction: BEAL_LM_EXISTS_OF_PRICE; BEAL_LM_WITH_PRICE_CLAUSES   *)
(*   and BEAL_LM_WITH_PRICE (the components and the typing of                *)
(*   beal_lm_with_price); BEAL_LM_MAKE (beal_lm_make is a local model; the   *)
(*   existence that its @ needs is BEAL_LM_EXISTS_OF_PRICE),                 *)
(*   BEAL_LM_MAKE_PM and BEAL_LM_MEM_MAKE.                                   *)
(*                                                                           *)
(* Encoding (as in Beal/beal_local_model.ml).                                *)
(* - A price is P:beal_pmb with beal_cone_price_model P; k below is          *)
(*   beal_cone_pm_ring P. A subring is a set S with S subring_of k; that it  *)
(*   lies in the integers is the hypothesis S SUBSET beal_cone_pm_int P (S   *)
(*   is an explicit argument of beal_lm_construction_ball, _ring_at and      *)
(*   _pi). The ring S is subring_generated k S.                              *)
(* - beal_lm_construction_ring_at is the quotient ring of                    *)
(*   Library/ringtheory.ml, of type (B->bool)ring (cosets), and              *)
(*   beal_lm_construction_pi is ring_coset. These quotients can be infinite  *)
(*   (beal_lm_construction_scalars uses the quotient of the integers of P    *)
(*   by the ball with n = 1), so they are NOT carried by idx. The stage      *)
(*   rings of a local model are (idx)rings: the proof of                     *)
(*   BEAL_LM_EXISTS_OF_PRICE takes R i = beal_ix_ring q and                  *)
(*   pi i = \x. beal_ix_code (ring_carrier q) (ring_coset .. x) for the      *)
(*   finite quotient q = beal_lm_construction_ring_at p P (S i)              *)
(*   (beal_lm_prec i) (Beal/beal_lib_ix.ml, BEAL_IX_RING); the statement     *)
(*   does not show this.                                                     *)
(* - Z[X] is ring_carrier (poly_ring integer_ring (:1)) (polynomials are     *)
(*   functions (1->num)->int), the value of f at x is                        *)
(*   poly_extend (integer_ring,r) (ring_of_int r) (\v:1. x) f, as in         *)
(*   integral_element; that f is primitive (every integer dividing all       *)
(*   coefficients is a unit) is written out:                                 *)
(*   !c. (!m. c divides f m) ==> c divides &1.                               *)
(* - That a ring t is finitely generated as a ring is                        *)
(*   ?s. FINITE s /\ subring_generated t s = t; for the subring S it is said *)
(*   of the ring subring_generated k S.                                      *)
(* - base is a set with FINITE base (its elements need not be in the         *)
(*   carrier of k: only those in O matter).                                  *)
(* - beal_lm_make is the @ of the statement of BEAL_LM_EXISTS_OF_PRICE,      *)
(*   then beal_lm_with_price. The conditions on p and P are hypotheses of    *)
(*   the statements about it (BEAL_LM_MAKE, BEAL_LM_MEM_MAKE); with          *)
(*   beal_lm_with_price, BEAL_LM_MAKE_PM holds without any hypothesis.       *)
(* - prime p is a hypothesis of the statements on the balls and their        *)
(*   quotients throughout, also where primality plays no part                *)
(*   (BEAL_LM_CONSTRUCTION_BALL, _AEVAL_ZERO, _CAST_POW, _INTEGRAL,          *)
(*   _FINITE).                                                               *)
(*                                                                           *)
(* Inputs: Beal/beal_local_model.ml; Beal/beal_lib_ix.ml (used by the proof  *)
(* of BEAL_LM_EXISTS_OF_PRICE only); through the prelude                     *)
(* Library/ringtheory.ml (quotient_ring, ring_coset, poly_ring,              *)
(* poly_extend), ANT/integral.ml (integral_element).                         *)
(* FLT/finiteplacelog.ml (a tree file that is NOT in the prelude; it         *)
(* loads ANT/dedekind_extension.ml): the proof of                            *)
(* BEAL_LM_CONSTRUCTION_PRIMITIVE uses its                                   *)
(* ALGEBRAIC_OVER_PRIME_SUBFIELD_NUM_INTEGRAL_MULTIPLE (and                  *)
(* POLY_MAKE_PRIMITIVE of Library/ringtheory.ml for the primitive part).     *)
(* BEAL_LM_CONSTRUCTION_FINITE_OF_COVER uses the finite algebras of          *)
(* Algebra/algebras.ml and Algebra/integral_extensions.ml                    *)
(* (FINITE_ALGEBRA_RING_SPAN, FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL).    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_price_model.ml";;
needs "Beal/beal_local_model.ml";;
needs "Beal/beal_lib_ix.ml";;
needs "FLT/finiteplacelog.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two facts on integer polynomials (for any field, any ring).               *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_CONSTRUCTION_PRIMITIVE = prove
 (`!(k:B ring) x.
        field k /\ ring_char k = 0 /\
        algebraic_over (subfield_generated k {},k) I x
        ==> ?f. f IN ring_carrier (poly_ring integer_ring (:1)) /\
                (!c. (!m. c divides f m) ==> c divides &1) /\
                poly_extend (integer_ring,k) (ring_of_int k) (\v:1. x) f =
                ring_0 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_over]; ALL_TAC] THEN
  (* a multiple n x is integral: a monic integer relation for n x *)
  MP_TAC(ISPECL [`k:B ring`; `x:B`]
    ALGEBRAIC_OVER_PRIME_SUBFIELD_NUM_INTEGRAL_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `k:B ring`; `ring_of_int (k:B ring)`;
    `ring_mul k (ring_of_num k n) (x:B)`] INTEGRAL_ELEMENT_RELATION) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING;
                  IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `c:num->int`
    (LABEL_TAC "rel"))) THEN
  (* the integer relation for x, with the coefficients a i *)
  ABBREV_TAC
   `a = \i. if i < d then (c:num->int) i * &n pow i else &n pow d` THEN
  SUBGOAL_THEN
   `ring_sum k {i | i < SUC d}
      (\i. ring_mul k (ring_of_int k (a i)) (ring_pow k (x:B) i)) =
    ring_0 k`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `{i | i < SUC d} = d INSERT {i | i < d}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; LT]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL; RING_MUL;
      RING_OF_INT; RING_POW] THEN
    REMOVE_THEN "rel" (SUBST1_TAC o SYM) THEN EXPAND_TAC "a" THEN
    REWRITE_TAC[LT_REFL] THEN BINOP_TAC THENL
     [ASM_SIMP_TAC[RING_OF_INT_POW; RING_OF_INT_OF_NUM; RING_MUL_POW;
                   RING_OF_NUM];
      ASM_SMT_TAC[RING_SUM_EQ; RING_OF_INT_MUL; RING_OF_INT_POW;
        RING_OF_INT_OF_NUM; RING_MUL_POW; RING_MUL_ASSOC; RING_OF_INT;
        RING_POW]];
    ALL_TAC] THEN
  (* the polynomial f0 with the coefficients a i, and its primitive part *)
  MP_TAC(ISPECL
   [`integer_ring`; `k:B ring`; `ring_of_int (k:B ring)`; `x:B`;
    `a:num->int`; `SUC d`] POLY_EXTEND_FROM_COEFFS) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING;
                  IN_UNIV] THEN
  ABBREV_TAC
   `f0 = \u:1->num. if u one < SUC d then (a:num->int) (u one) else &0` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ev")) THEN
  MP_TAC(ISPECL [`integer_ring`; `f0:(1->num)->int`] POLY_MAKE_PRIMITIVE) THEN
  ASM_REWRITE_TAC[UFD_INTEGER_RING] THEN ANTS_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES; POLY_0; INTEGER_RING] THEN
    DISCH_THEN(MP_TAC o C AP_THM `(\v. d):1->num`) THEN
    MAP_EVERY EXPAND_TAC ["f0"; "a"] THEN
    ASM_REWRITE_TAC[LT; LT_REFL; INT_POW_EQ_0; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
  INTRO_TAC "@c0 g. c0 gcar gnz eq deg prim" THEN
  EXISTS_TAC `g:(1->num)->int` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* primitive: a common divisor that is no unit has a prime factor *)
    X_GEN_TAC `e:int` THEN DISCH_TAC THEN
    ASM_CASES_TAC `abs(e:int) = &1` THENL
     [REWRITE_TAC[INT_DIVIDES_ONE] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `q:int` STRIP_ASSUME_TAC o
      MATCH_MP INT_PRIME_FACTOR) THEN
    USE_THEN "prim" (MP_TAC o SPEC `q:int`) THEN
    ASM_SMT_TAC[ring_prime; INTEGER_RING; IN_UNIV; INTEGER_RING_DIVIDES;
      INTEGER_RING_UNIT; INT_PRIME_DIVPROD; INT_PRIME_IMP_NZ; int_prime;
      POLY_CONST_DIVIDES_COEFFS_EQ; INT_DIVIDES_TRANS];
    ALL_TAC] THEN
  REMOVE_THEN "ev" MP_TAC THEN ASM_SIMP_TAC[POLY_RING_CLAUSES; POLY_EXTEND_MUL;
    POLY_EXTEND_CONST; RING_POLYNOMIAL; RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
    RING_POLYNOMIAL_CONST; INTEGER_RING; IN_UNIV; INTEGRAL_DOMAIN_MUL_EQ_0;
    FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_INT; POLY_EXTEND; RING_OF_INT_EQ_0_CHAR_0]);;

let BEAL_LM_CONSTRUCTION_INTEGRAL_OF_PRIMITIVE = prove
 (`!(r:C ring) p x f.
        prime p /\ ring_of_num r p = ring_0 r /\ x IN ring_carrier r /\
        f IN ring_carrier (poly_ring integer_ring (:1)) /\
        (!c. (!m. c divides f m) ==> c divides &1) /\
        poly_extend (integer_ring,r) (ring_of_int r) (\v:1. x) f = ring_0 r
        ==> integral_element (integer_ring,r) (ring_of_int r) x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_char (r:C ring) divides p` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `field (integer_mod_ring p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (integer_mod_ring p,(r:C ring)) (ring_of_int r)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT]; ALL_TAC] THEN
  (* the reduction q of f modulo p *)
  ABBREV_TAC
   `q:(1->num)->int = ring_of_int (integer_mod_ring p) o (f:(1->num)->int)` THEN
  SUBGOAL_THEN
   `(q:(1->num)->int) IN ring_carrier (poly_ring (integer_mod_ring p) (:1))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RING_POLYNOMIAL_CARRIER_COMPOSE;
      RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((q:(1->num)->int) = ring_0 (poly_ring (integer_mod_ring p) (:1)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN
    REWRITE_TAC[POLY_RING_CLAUSES; POLY_0; FUN_EQ_THM; o_THM;
                INTEGER_MOD_RING; INTEGER_MOD_RING_OF_INT; INT_REM_EQ_0] THEN
    ASM_SMT_TAC[INT_DIVIDES_ONE; PRIME_GE_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `q:(1->num)->int`]
    MONIC_ASSOCIATE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q':(1->num)->int`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_associates])))) THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(1->num)->int`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) o CONJUNCT2 o CONJUNCT2) THEN
  (* evaluation at x is a ring homomorphism on the polynomials over Z/p *)
  MP_TAC(ISPECL [`r:C ring`; `p:num`; `(:1)`; `\v:1. (x:C)`]
    RING_HOMOMORPHISM_POLY_EXTEND_INTEGER_MOD_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_extend (integer_ring,(r:C ring)) (ring_of_int r) (\v:1. x) q =
    ring_0 r`
  ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[POLY_EXTEND_INTEGER_MOD_RING_OF_INT];
    ALL_TAC] THEN
  (* the monic associate is a monic integer polynomial that vanishes at x *)
  ASM_REWRITE_TAC[integral_element] THEN
  EXISTS_TAC `q':(1->num)->int` THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[POLY_RING_INTEGER_MOD_RING_SUBSET; SUBSET];
    UNDISCH_TAC `monic (integer_mod_ring p) (q':(1->num)->int)` THEN
    REWRITE_TAC[monic; poly_deg; INTEGER_MOD_RING; INTEGER_RING] THEN
    ASM_SMT_TAC[INT_REM_EQ_SELF; PRIME_GE_2];
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_MUL_LZERO; POLY_EXTEND]]);;

(* ------------------------------------------------------------------------- *)
(* The balls of a subring of the integers, their quotients, the scalars.     *)
(* ------------------------------------------------------------------------- *)

(* The ball: the elements of S of absolute value <= |p|^n *)
let beal_lm_construction_ball = new_definition
 `beal_lm_construction_ball (p:num) (P:beal_pmb) (S:B->bool) (n:num) =
    {x | x IN S /\
         beal_cone_pm_av P x <=
         beal_cone_pm_av P (ring_of_num (beal_cone_pm_ring P) p) pow n}`;;

(* The ball is an ideal of S *)
let BEAL_LM_CONSTRUCTION_BALL = prove
 (`!p (P:beal_pmb) S n.
        prime p /\ beal_cone_price_model P /\
        S subring_of beal_cone_pm_ring P /\ S SUBSET beal_cone_pm_int P
        ==> ring_ideal (subring_generated (beal_cone_pm_ring P) S)
                       (beal_lm_construction_ball p P S n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_ULTRA) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subring_of]) THEN
  SUBGOAL_THEN
   `&0 <= beal_cone_pm_av (P:beal_pmb)
            (ring_of_num (beal_cone_pm_ring P) p) pow n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN
    ASM_MESON_TAC[ABSOLUTE_VALUE_POS; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN S ==> x IN ring_carrier (beal_cone_pm_ring P) /\
                     beal_cone_pm_av P x <= &1`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; BEAL_CONE_PM_MEM_INT]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_ideal; CARRIER_SUBRING_GENERATED_SUBRING;
    CONJUNCT2 SUBRING_GENERATED; beal_lm_construction_ball; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[IN_SUBRING_0];
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0];
    ASM_SMT_TAC[IN_SUBRING_NEG; ABSOLUTE_VALUE_NEG];
    ASM_SMT_TAC[IN_SUBRING_ADD; nonarchimedean_absolute_value];
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LE_MUL2; ABSOLUTE_VALUE_POS]]);;

(* The quotient ring of S by the ball *)
let beal_lm_construction_ring_at = new_definition
 `beal_lm_construction_ring_at (p:num) (P:beal_pmb) (S:B->bool) (n:num) =
    quotient_ring (subring_generated (beal_cone_pm_ring P) S)
                  (beal_lm_construction_ball p P S n)`;;

(* The quotient map *)
let beal_lm_construction_pi = new_definition
 `beal_lm_construction_pi (p:num) (P:beal_pmb) (S:B->bool) (n:num) =
    ring_coset (subring_generated (beal_cone_pm_ring P) S)
               (beal_lm_construction_ball p P S n)`;;

(* The quotient map is a surjective ring homomorphism *)
let BEAL_LM_CONSTRUCTION_PI = prove
 (`!p (P:beal_pmb) S n.
        prime p /\ beal_cone_price_model P /\
        S subring_of beal_cone_pm_ring P /\ S SUBSET beal_cone_pm_int P
        ==> ring_epimorphism
              (subring_generated (beal_cone_pm_ring P) S,
               beal_lm_construction_ring_at p P S n)
              (beal_lm_construction_pi p P S n)`,
  ASM_SMT_TAC[RING_EPIMORPHISM_RING_COSET; BEAL_LM_CONSTRUCTION_BALL;
    beal_lm_construction_ring_at; beal_lm_construction_pi]);;

(* The kernel of the quotient map is the ball *)
let BEAL_LM_CONSTRUCTION_PI_EQ_ZERO = prove
 (`!p (P:beal_pmb) S n x.
        prime p /\ beal_cone_price_model P /\
        S subring_of beal_cone_pm_ring P /\ S SUBSET beal_cone_pm_int P /\
        x IN S
        ==> (beal_lm_construction_pi p P S n x =
             ring_0 (beal_lm_construction_ring_at p P S n) <=>
             beal_cone_pm_av P x <=
             beal_cone_pm_av P (ring_of_num (beal_cone_pm_ring P) p) pow n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_CONSTRUCTION_BALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_KERNEL_RING_COSET) THEN
  REWRITE_TAC[EXTENSION; ring_kernel; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; beal_lm_construction_pi;
    beal_lm_construction_ring_at; beal_lm_construction_ball; IN_ELIM_THM]);;

let BEAL_LM_CONSTRUCTION_AEVAL_ZERO = prove
 (`!p (P:beal_pmb) S n x f.
        prime p /\ beal_cone_price_model P /\
        S subring_of beal_cone_pm_ring P /\ S SUBSET beal_cone_pm_int P /\
        x IN S /\ f IN ring_carrier (poly_ring integer_ring (:1))
        ==> (poly_extend
               (integer_ring,beal_lm_construction_ring_at p P S n)
               (ring_of_int (beal_lm_construction_ring_at p P S n))
               (\v:1. beal_lm_construction_pi p P S n x) f =
             ring_0 (beal_lm_construction_ring_at p P S n) <=>
             beal_cone_pm_av P
               (poly_extend (integer_ring,beal_cone_pm_ring P)
                  (ring_of_int (beal_cone_pm_ring P)) (\v:1. x) f) <=
             beal_cone_pm_av P (ring_of_num (beal_cone_pm_ring P) p) pow n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_CONSTRUCTION_PI) THEN
  ASM_REWRITE_TAC[ring_epimorphism] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`subring_generated (beal_cone_pm_ring (P:beal_pmb)) S`;
    `beal_lm_construction_ring_at p (P:beal_pmb) S n`;
    `beal_lm_construction_pi p (P:beal_pmb) S n`; `x:B`;
    `f:(1->num)->int`] POLY_EXTEND_INTEGER_RING_HOMOMORPHIC_IMAGE) THEN
  ASM_SMT_TAC[RING_OF_INT_SUBRING_GENERATED; POLY_EXTEND_INTO_SUBRING_GENERATED;
    CARRIER_SUBRING_GENERATED_SUBRING; RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
    POLY_EXTEND; BEAL_LM_CONSTRUCTION_PI_EQ_ZERO]);;

let BEAL_LM_CONSTRUCTION_CAST_POW = prove
 (`!p (P:beal_pmb) S n.
        prime p /\ beal_cone_price_model P /\
        S subring_of beal_cone_pm_ring P /\ S SUBSET beal_cone_pm_int P
        ==> ring_of_num (beal_lm_construction_ring_at p P S n) (p EXP n) =
            ring_0 (beal_lm_construction_ring_at p P S n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_CONSTRUCTION_PI) THEN
  ASM_REWRITE_TAC[ring_epimorphism] THEN
  DISCH_THEN(MP_TAC o SPEC `p EXP n` o
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o CONJUNCT1) THEN
  REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`p:num`; `P:beal_pmb`; `S:B->bool`; `n:num`;
                `ring_of_num (beal_cone_pm_ring (P:beal_pmb)) (p EXP n)`]
    BEAL_LM_CONSTRUCTION_PI_EQ_ZERO) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM; RING_OF_NUM_SUBRING_GENERATED;
     CARRIER_SUBRING_GENERATED_SUBRING];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE o
    MATCH_MP BEAL_CONE_PM_ULTRA) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CONE_PM_FIELD) THEN
  REWRITE_TAC[field] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_OF_NUM_EXP; ABSOLUTE_VALUE_POW; RING_OF_NUM;
               REAL_LE_REFL]);;

(* The scalars: the integers of P whose residue modulo the ball of radius    *)
(* |p| is integral over Z                                                    *)
let beal_lm_construction_scalars = new_definition
 `beal_lm_construction_scalars (p:num) (P:beal_pmb) =
    {x | x IN beal_cone_pm_int P /\
         integral_element
           (integer_ring,
            beal_lm_construction_ring_at p P (beal_cone_pm_int P) 1)
           (ring_of_int
              (beal_lm_construction_ring_at p P (beal_cone_pm_int P) 1))
           (beal_lm_construction_pi p P (beal_cone_pm_int P) 1 x)}`;;

(* The scalars are a subring *)
let BEAL_LM_CONSTRUCTION_SCALARS = prove
 (`!p (P:beal_pmb).
        prime p /\ beal_cone_price_model P
        ==> (beal_lm_construction_scalars p P) subring_of
            (beal_cone_pm_ring P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_INT_SUBRING) THEN
  MP_TAC(SPECL [`p:num`; `P:beal_pmb`; `beal_cone_pm_int (P:beal_pmb)`; `1`]
    BEAL_LM_CONSTRUCTION_PI) THEN
  ASM_REWRITE_TAC[SUBSET_REFL; ring_epimorphism] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`integer_ring`;
    `beal_lm_construction_ring_at p (P:beal_pmb) (beal_cone_pm_int P) 1`;
    `ring_of_int
       (beal_lm_construction_ring_at p (P:beal_pmb) (beal_cone_pm_int P) 1)`]
   INTEGRAL_CLOSURE_SUBRING) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; ring_homomorphism;
    CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2 SUBRING_GENERATED] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  ASM_SIMP_TAC[subring_of; beal_lm_construction_scalars; IN_ELIM_THM; SUBSET]);;

let BEAL_LM_CONSTRUCTION_SCALARS_LE_INT = prove
 (`!p (P:beal_pmb).
        beal_lm_construction_scalars p P SUBSET beal_cone_pm_int P`,
  ASM_SIMP_TAC[beal_lm_construction_scalars; SUBSET; IN_ELIM_THM]);;

let BEAL_LM_CONSTRUCTION_ALG_MEM = prove
 (`!p (P:beal_pmb) x.
        prime p /\ beal_cone_price_model P /\
        ring_char (beal_cone_pm_ring P) = 0 /\
        beal_cone_pm_av P x <= &1 /\
        algebraic_over
          (subfield_generated (beal_cone_pm_ring P) {},beal_cone_pm_ring P)
          I x
        ==> x IN beal_lm_construction_scalars p P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_FIELD) THEN
  MP_TAC(ISPECL [`beal_cone_pm_ring (P:beal_pmb)`; `x:B`]
    BEAL_LM_CONSTRUCTION_PRIMITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(1->num)->int` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_INT_SUBRING) THEN
  SUBGOAL_THEN `(x:B) IN beal_cone_pm_int P` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PM_MEM_INT; algebraic_over];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_lm_construction_scalars; IN_ELIM_THM] THEN
  MATCH_MP_TAC BEAL_LM_CONSTRUCTION_INTEGRAL_OF_PRIMITIVE THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `f:(1->num)->int`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_CONSTRUCTION_CAST_POW];
    ASM_SMT_TAC[BEAL_LM_CONSTRUCTION_PI; ring_epimorphism; FUN_IN_IMAGE;
      CARRIER_SUBRING_GENERATED_SUBRING];
    ASM_SIMP_TAC[BEAL_LM_CONSTRUCTION_AEVAL_ZERO; SUBSET_REFL] THEN
    ASM_SMT_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; BEAL_CONE_PM_ULTRA;
      ABSOLUTE_VALUE_0; ABSOLUTE_VALUE_POS; RING_OF_NUM]]);;

let BEAL_LM_CONSTRUCTION_LT_MEM = prove
 (`!p (P:beal_pmb) x.
        prime p /\ beal_cone_price_model P /\
        ring_char (beal_cone_pm_ring P) = 0 /\
        x IN ring_carrier (beal_cone_pm_ring P) /\
        beal_cone_pm_av P x < &1
        ==> x IN beal_lm_construction_scalars p P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE o
    MATCH_MP BEAL_CONE_PM_ULTRA) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_INT_SUBRING) THEN
  SUBGOAL_THEN
   `~(ring_1 (beal_cone_pm_ring (P:beal_pmb)) = ring_0 (beal_cone_pm_ring P))`
  ASSUME_TAC THENL [ASM_SMT_TAC[field]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < beal_cone_pm_av (P:beal_pmb) (ring_of_num (beal_cone_pm_ring P) p)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[absolute_value; RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO;
     PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_cone_pm_av (P:beal_pmb) x`;
    `beal_cone_pm_av (P:beal_pmb) (ring_of_num (beal_cone_pm_ring P) p)`]
   REAL_ARCH_POW_INV) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  SUBGOAL_THEN `(x:B) IN beal_cone_pm_int P` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_PM_MEM_INT; REAL_LT_IMP_LE];
      ALL_TAC] THEN
  ASM_SIMP_TAC[beal_lm_construction_scalars; IN_ELIM_THM] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_ROOT_OF_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`SUC m`; `&0:int`] THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; NOT_SUC; RING_OF_INT_0;
              INTEGER_RING; IN_UNIV] THEN
  MP_TAC(SPECL [`p:num`; `P:beal_pmb`; `beal_cone_pm_int (P:beal_pmb)`; `1`]
    BEAL_LM_CONSTRUCTION_PI) THEN
  ASM_SIMP_TAC[SUBSET_REFL; ring_epimorphism] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FUN_IN_IMAGE; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `SUC m`] o
    MATCH_MP RING_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               RING_POW_SUBRING_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[BEAL_LM_CONSTRUCTION_PI_EQ_ZERO; SUBSET_REFL; IN_SUBRING_POW;
    ABSOLUTE_VALUE_POW; REAL_POW_1; real_pow] THEN
  ASM_SMT_TAC[REAL_LE_RMUL;
    ABSOLUTE_VALUE_POS]);;

let BEAL_LM_CONSTRUCTION_INTEGRAL = prove
 (`!p (P:beal_pmb) S n x.
        prime p /\ beal_cone_price_model P /\
        S subring_of beal_cone_pm_ring P /\ S SUBSET beal_cone_pm_int P /\
        S SUBSET beal_lm_construction_scalars p P /\ x IN S
        ==> integral_element
              (integer_ring,beal_lm_construction_ring_at p P S n)
              (ring_of_int (beal_lm_construction_ring_at p P S n))
              (beal_lm_construction_pi p P S n x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE o
    MATCH_MP BEAL_CONE_PM_ULTRA) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_INT_SUBRING) THEN
  SUBGOAL_THEN
   `~(ring_1 (beal_cone_pm_ring (P:beal_pmb)) = ring_0 (beal_cone_pm_ring P))`
  ASSUME_TAC THENL [ASM_MESON_TAC[field]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier (beal_cone_pm_ring P)` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[subring_of]) THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN beal_lm_construction_scalars p P` MP_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[beal_lm_construction_scalars; IN_ELIM_THM; integral_element] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `f:(1->num)->int` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`p:num`; `P:beal_pmb`; `beal_cone_pm_int (P:beal_pmb)`; `1`;
                `x:B`; `f:(1->num)->int`] BEAL_LM_CONSTRUCTION_AEVAL_ZERO) THEN
  ASM_REWRITE_TAC[SUBSET_REFL; REAL_POW_1] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FUN_IN_IMAGE; CARRIER_SUBRING_GENERATED_SUBRING;
      BEAL_LM_CONSTRUCTION_PI; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial integer_ring (f:(1->num)->int)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `f IN ring_carrier (poly_ring integer_ring (:1))` THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_pow integer_ring (f:(1->num)->int) n IN
    ring_carrier (poly_ring integer_ring (:1))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POW; POLY_RING_CLAUSES];
    ALL_TAC] THEN
  EXISTS_TAC `poly_pow integer_ring (f:(1->num)->int) n` THEN
  ASM_SIMP_TAC[MONIC_POLY_POW; BEAL_LM_CONSTRUCTION_AEVAL_ZERO] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `beal_cone_pm_ring (P:beal_pmb)`; `(:1)`;
    `ring_of_int (beal_cone_pm_ring (P:beal_pmb))`; `\v:1. (x:B)`]
   RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:(1->num)->int`; `n:num`] o
    MATCH_MP RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[POLY_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; POLY_EXTEND] THEN
  ASM_SMT_TAC[REAL_POW_LE2; ABSOLUTE_VALUE_POS; POLY_EXTEND]);;

let BEAL_LM_CONSTRUCTION_FINITE_OF_COVER = prove
 (`!(r:C ring) (t:D ring) f n.
        (?s. FINITE s /\ subring_generated t s = t) /\
        ring_epimorphism (t,r) f /\
        (!x. x IN ring_carrier t
             ==> integral_element (integer_ring,r) (ring_of_int r) (f x)) /\
        ~(n = 0) /\ ring_of_num r n = ring_0 r
        ==> FINITE (ring_carrier r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_epimorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `s:D->bool` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_char (r:C ring) divides n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0]; ALL_TAC] THEN
  (* r is generated by the images of the generators, which are integral: it  *)
  (* is the integer span of a finite set g                                   *)
  FIRST_ASSUM(MP_TAC o SPEC `ring_carrier t INTER s:D->bool` o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE)) THEN
  ASM_REWRITE_TAC[INTER_SUBSET; GSYM SUBRING_GENERATED_RESTRICT] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `r:C ring`; `ring_of_int (r:C ring)`;
    `IMAGE (f:D->C) (ring_carrier t INTER s)`]
   FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_IMAGE;
               FINITE_INTER; FORALL_IN_IMAGE; IN_INTER] THEN
  ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_UNION_LEFT] THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[SUBRING_GENERATED_RESTRICT] THEN
  REWRITE_TAC[SET_RULE `(a:C->bool) INTER (a UNION u) = a`;
              SUBRING_GENERATED_RING_CARRIER; FINITE_ALGEBRA_RING_SPAN;
              RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))) THEN
  SUBGOAL_THEN `0 < n` ASSUME_TAC THENL [ASM_REWRITE_TAC[LT_NZ]; ALL_TAC] THEN
  (* which is also its span over Z/n, whose carrier is finite *)
  SUBGOAL_THEN
   `ring_span (integer_ring,(r:C ring)) (ring_of_int r) g =
    ring_span (integer_mod_ring n,r) (ring_of_int r) g`
  SUBST1_TAC THENL
   [AP_THM_TAC THEN MATCH_MP_TAC RING_SPAN_EQ_IMAGE THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; INTEGER_RING; IN_UNIV] THEN
      X_GEN_TAC `a:int` THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `a rem &n` THEN
      ASM_SIMP_TAC[RING_OF_INT_REM_CHAR_DIVIDES; INTEGER_MOD_RING;
                   IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      MATCH_MP_TAC IMAGE_SUBSET THEN REWRITE_TAC[INTEGER_RING; SUBSET_UNIV]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SPAN_FINITE; RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\c. ring_sum (r:C ring) g
                 (\x. ring_mul r (ring_of_int r (c x)) x))
          {c | IMAGE c g SUBSET ring_carrier (integer_mod_ring n) /\
               {x:C | ~(c x = &0)} SUBSET g}` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_RESTRICTED_FUNSPACE; FINITE_INTEGER_MOD_RING];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `c:C->int` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC `\x:C. if x IN g then (c:C->int) x else &0` THEN
    ASM_SMT_TAC[RING_SUM_EQ]]);;

let BEAL_LM_CONSTRUCTION_FINITE = prove
 (`!p (P:beal_pmb) S n.
        prime p /\ beal_cone_price_model P /\
        S subring_of beal_cone_pm_ring P /\ S SUBSET beal_cone_pm_int P /\
        S SUBSET beal_lm_construction_scalars p P /\
        (?s. FINITE s /\
             subring_generated (subring_generated (beal_cone_pm_ring P) S) s =
             subring_generated (beal_cone_pm_ring P) S)
        ==> FINITE (ring_carrier (beal_lm_construction_ring_at p P S n))`,
  ASM_SMT_TAC[BEAL_LM_CONSTRUCTION_FINITE_OF_COVER; BEAL_LM_CONSTRUCTION_PI;
    CARRIER_SUBRING_GENERATED_SUBRING; BEAL_LM_CONSTRUCTION_INTEGRAL; EXP_EQ_0;
    PRIME_IMP_NZ; BEAL_LM_CONSTRUCTION_CAST_POW]);;

(* ------------------------------------------------------------------------- *)
(* The construction.                                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_EXISTS_OF_PRICE = prove
 (`!p (P:beal_pmb) base.
        prime p /\ beal_cone_price_model P /\
        ring_char (beal_cone_pm_ring P) = 0 /\
        beal_cone_pm_av P (ring_of_num (beal_cone_pm_ring P) p) < &1 /\
        (?h. ring_homomorphism (algebraic_numbers,beal_cone_pm_ring P) h) /\
        FINITE base
        ==> ?Lm:beal_lm.
                beal_lm_local_model p Lm /\
                beal_lm_pm Lm = P /\
                !x. x IN base /\ x IN beal_lm_o Lm
                    ==> !i. x IN beal_lm_s Lm i`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_LM_CONSTRUCTION_SCALARS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_CONSTRUCTION_SCALARS_LE_INT) THEN
  DISCH_TAC THEN
  (* sg i, the generators of the stage i; St i, the subring they generate *)
  ABBREV_TAC
   `sg = \i:(B)beal_lm_iota.
           (base UNION IMAGE (\f:num->B. f (beal_lm_prec i)) (beal_lm_seqs i))
           INTER beal_lm_construction_scalars p (P:beal_pmb)` THEN
  ABBREV_TAC
   `St = \i:(B)beal_lm_iota.
           ring_carrier
             (subring_generated (beal_cone_pm_ring (P:beal_pmb))
                                ((sg:(B)beal_lm_iota->B->bool) i))` THEN
  SUBGOAL_THEN
   `(!i:(B)beal_lm_iota. FINITE((sg:(B)beal_lm_iota->B->bool) i)) /\
    (!i. sg i SUBSET beal_lm_construction_scalars p (P:beal_pmb))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INTER; FINITE_UNION; FINITE_IMAGE;
     BEAL_LM_SEQS_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i:(B)beal_lm_iota.
        (St:(B)beal_lm_iota->B->bool) i subring_of
        beal_cone_pm_ring (P:beal_pmb)) /\
    (!i. St i SUBSET beal_lm_construction_scalars p P) /\
    (!i x. x IN (sg:(B)beal_lm_iota->B->bool) i ==> x IN St i) /\
    (!i. subring_generated (beal_cone_pm_ring P) (St i) =
         subring_generated (beal_cone_pm_ring P) (sg i))`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "inc") (LABEL_TAC "gen")))) THENL
   [ASM_SMT_TAC[SUBRING_SUBRING_GENERATED; SUBRING_GENERATED_BY_SUBRING_GENERATED;
     SUBRING_GENERATED_MINIMAL; SUBRING_GENERATED_INC; subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:(B)beal_lm_iota. (St:(B)beal_lm_iota->B->bool) i SUBSET
                        beal_cone_pm_int (P:beal_pmb)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  (* the quotients are finite, the quotient maps are epimorphisms *)
  SUBGOAL_THEN
   `!(i:(B)beal_lm_iota) n.
        FINITE (ring_carrier
                 (beal_lm_construction_ring_at p (P:beal_pmb) (St i) n)) /\
        ring_epimorphism
          (subring_generated (beal_cone_pm_ring P) (St i),
           beal_lm_construction_ring_at p P (St i) n)
          (beal_lm_construction_pi p P (St i) n)`
  (LABEL_TAC "quo") THENL
   [ASM_SMT_TAC[BEAL_LM_CONSTRUCTION_FINITE; SUBRING_GENERATED_IDEMPOT;
      BEAL_LM_CONSTRUCTION_PI];
    REMOVE_THEN "gen" (K ALL_TAC)] THEN
  (* the model: the stage rings are the copies on idx of the quotients *)
  EXISTS_TAC
   `((P:beal_pmb),
     beal_lm_construction_scalars p P,
     (St:(B)beal_lm_iota->B->bool),
     (\i. beal_ix_ring
            (beal_lm_construction_ring_at p P (St i) (beal_lm_prec i))),
     (\i x. beal_ix_code
              (ring_carrier
                 (beal_lm_construction_ring_at p P (St i) (beal_lm_prec i)))
              (beal_lm_construction_pi p P (St i) (beal_lm_prec i) x))):beal_lm` THEN
  ASM_REWRITE_TAC[beal_lm_local_model; beal_lm_pm; beal_lm_o; beal_lm_s; beal_lm_r;
    beal_lm_pi; CONJ_ASSOC] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM CONJ_ASSOC];
    ASM_SMT_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_CONSTRUCTION_LT_MEM];
    ASM_SMT_TAC[BEAL_LM_CONSTRUCTION_ALG_MEM];
    X_GEN_TAC `x:num->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`0`; `{x:num->B}`] BEAL_LM_EVENTUALLY_GE_MEM) THEN
    REWRITE_TAC[FINITE_SING; LE_0; SING_SUBSET] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "inc" MATCH_MP_TAC THEN
    ASM_SMT_TAC[IN_IMAGE];
    GEN_TAC THEN MATCH_MP_TAC BEAL_IX_RING_FINITE THEN ASM_REWRITE_TAC[];
    (* pi i is the quotient map followed by the code *)
    X_GEN_TAC `i:(B)beal_lm_iota` THEN
    SUBGOAL_THEN
     `(\x:B. beal_ix_code
               (ring_carrier
                  (beal_lm_construction_ring_at p (P:beal_pmb) (St i)
                     (beal_lm_prec (i:(B)beal_lm_iota))))
               (beal_lm_construction_pi p P (St i) (beal_lm_prec i) x)) =
      beal_ix_code
        (ring_carrier
           (beal_lm_construction_ring_at p P (St i) (beal_lm_prec i))) o
      beal_lm_construction_pi p P (St i) (beal_lm_prec i)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; ring_epimorphism;
      RING_ISOMORPHISM_IMP_HOMOMORPHISM; BEAL_IX_RING];
    (* the condition of BEAL_LM_PI_SURJ *)
    REPEAT GEN_TAC THEN
    MP_TAC(ISPEC
     `beal_lm_construction_ring_at p (P:beal_pmb) (St i)
        (beal_lm_prec (i:(B)beal_lm_iota))` BEAL_IX_RING) THEN
    ASM_SMT_TAC[RING_ISOMORPHISM; ring_epimorphism;
      CARRIER_SUBRING_GENERATED_SUBRING; IN_IMAGE];
    (* the condition of BEAL_LM_PI_EQ_ZERO *)
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPEC
     `beal_lm_construction_ring_at p (P:beal_pmb) (St i)
        (beal_lm_prec (i:(B)beal_lm_iota))` BEAL_IX_RING) THEN
    ASM_SMT_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM; ring_homomorphism;
      BEAL_IX_CODE_INJ; RING_0; ring_epimorphism; FUN_IN_IMAGE;
      CARRIER_SUBRING_GENERATED_SUBRING; BEAL_LM_CONSTRUCTION_PI_EQ_ZERO]]);;

(* The same model with the price P *)
let beal_lm_with_price = new_definition
 `beal_lm_with_price (Lm:beal_lm) (P:beal_pmb) =
    (P,beal_lm_o Lm,beal_lm_s Lm,beal_lm_r Lm,beal_lm_pi Lm)`;;

(* The components of beal_lm_with_price *)
let BEAL_LM_WITH_PRICE_CLAUSES = prove
 (`!(Lm:beal_lm) P.
        beal_lm_pm (beal_lm_with_price Lm P) = P /\
        beal_lm_o (beal_lm_with_price Lm P) = beal_lm_o Lm /\
        beal_lm_s (beal_lm_with_price Lm P) = beal_lm_s Lm /\
        beal_lm_r (beal_lm_with_price Lm P) = beal_lm_r Lm /\
        beal_lm_pi (beal_lm_with_price Lm P) = beal_lm_pi Lm`,
  REWRITE_TAC[beal_lm_with_price; beal_lm_pm; beal_lm_o; beal_lm_s;
              beal_lm_r; beal_lm_pi]);;

(* Typing of beal_lm_with_price, for the price of Lm *)
let BEAL_LM_WITH_PRICE = prove
 (`!p (Lm:beal_lm) P.
        beal_lm_local_model p Lm /\ beal_lm_pm Lm = P
        ==> beal_lm_with_price Lm P = Lm /\
            beal_lm_local_model p (beal_lm_with_price Lm P)`,
  ASM_SMT_TAC[beal_lm_with_price; beal_lm_pm; beal_lm_o; beal_lm_s; beal_lm_r;
    beal_lm_pi]);;

(* The chosen local model above the price P *)
let beal_lm_make = new_definition
 `beal_lm_make (p:num) (P:beal_pmb) (base:B->bool) =
    beal_lm_with_price
      (@Lm. beal_lm_local_model p Lm /\
            beal_lm_pm Lm = P /\
            !x. x IN base /\ x IN beal_lm_o Lm ==> !i. x IN beal_lm_s Lm i)
      P`;;

(* The price of beal_lm_make *)
let BEAL_LM_MAKE_PM = prove
 (`!p (P:beal_pmb) base. beal_lm_pm (beal_lm_make p P base) = P`,
  REWRITE_TAC[beal_lm_make; BEAL_LM_WITH_PRICE_CLAUSES]);;

(* beal_lm_make is a local model *)
let BEAL_LM_MAKE = prove
 (`!p (P:beal_pmb) base.
        prime p /\ beal_cone_price_model P /\
        ring_char (beal_cone_pm_ring P) = 0 /\
        beal_cone_pm_av P (ring_of_num (beal_cone_pm_ring P) p) < &1 /\
        (?h. ring_homomorphism (algebraic_numbers,beal_cone_pm_ring P) h) /\
        FINITE base
        ==> beal_lm_local_model p (beal_lm_make p P base)`,
  ASM_SMT_TAC[BEAL_LM_EXISTS_OF_PRICE; beal_lm_make; BEAL_LM_WITH_PRICE]);;

let BEAL_LM_MEM_MAKE = prove
 (`!p (P:beal_pmb) base x i.
        prime p /\ beal_cone_price_model P /\
        ring_char (beal_cone_pm_ring P) = 0 /\
        beal_cone_pm_av P (ring_of_num (beal_cone_pm_ring P) p) < &1 /\
        (?h. ring_homomorphism (algebraic_numbers,beal_cone_pm_ring P) h) /\
        FINITE base /\
        x IN base /\ x IN beal_lm_o (beal_lm_make p P base)
        ==> x IN beal_lm_s (beal_lm_make p P base) i`,
  ASM_SMT_TAC[beal_lm_make; BEAL_LM_WITH_PRICE_CLAUSES; BEAL_LM_EXISTS_OF_PRICE]);;

type_invention_error := false;;
