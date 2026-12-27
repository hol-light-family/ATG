(* ========================================================================= *)
(* Algebraic numbers, and the absolute value above p on explicit numbers.    *)
(*                                                                           *)
(* Conventions. p is a prime, f an absolute value on the algebraic numbers   *)
(* with f(p) = 1/p (pbeal_pabs p f, Beal/pbeal_local_defs.ml). Integral      *)
(* means f x <= 1, unit means f x = 1.                                       *)
(*                                                                           *)
(* Main results:                                                             *)
(* - Algebraic numbers: PBEAL_M3_ALG_INT, _ALG_OF_POW (x is algebraic if a   *)
(*   power x^n, n nonzero, is), _ALG_CONSTS (zeta, rho, i),                  *)
(*   _ALG_EISENSTEIN, _ALG_VSUM (finite sums of algebraic numbers).          *)
(* - The absolute value: PBEAL_M3_PABS_CLAUSES (multiplicativity, powers,    *)
(*   inverses, the ultrametric inequality), PBEAL_M3_PABS_ULTRA,             *)
(*   PBEAL_M3_PABS_STRICT (equality when the absolute values differ),        *)
(*   PBEAL_M3_PABS_MUL_LE (a bound times an integral element),               *)
(*   PBEAL_M3_PABS_NUM_LE, _PABS_COPRIME (f n = 1 when p does not divide n), *)
(*   _PABS_NUM (f n = p^(-index p n)), PBEAL_M3_PABS_ROOT_OF_UNITY.          *)
(* - Proof tools: PBEAL_M3_ALG_TAC (membership in the algebraic numbers by   *)
(*   the closure rules, also under a function dd with algebraic values),     *)
(*   PBEAL_M3_PABS_LABEL_TAC, PBEAL_M3_INST_TAC.                             *)
(* Priority: num (real, complex and integer quantities are annotated).       *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 39 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;

needs "Beal/pbeal_local_defs.ml";;
needs "Beal/pbeal_eisenstein.ml";;
needs "FLT/finiteplacelog.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Algebraic numbers: integers, the constants, roots, Eisenstein integers,   *)
(* finite sums.                                                              *)
(* (ALGEBRAIC_NUMBERS_CLOSED of ANT/algebraic_numbers.ml gives the closure   *)
(* under the field operations.)                                              *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M3_ALG_INT = prove
 (`!n:int. Cx(real_of_int n) IN ring_carrier algebraic_numbers`,
  ASM_SMT_TAC[RING_OF_INT; ALGEBRAIC_NUMBERS_ARITH]);;

(* A number with an algebraic power is algebraic (used for the constants).   *)

let PBEAL_M3_ALG_OF_POW = prove
 (`!(x:complex) (n:num).
        ~(n = 0) /\ x pow n IN ring_carrier algebraic_numbers
        ==> x IN ring_carrier algebraic_numbers`,
  ASM_SMT_TAC[IN_ALGEBRAIC_NUMBERS; ALGEBRAIC_OVER_POW_EQ;
    FIELD_EXTENSION_SUBFIELD_GENERATED; FIELD_COMPLEX_RING;
    COMPLEX_RING_CLAUSES; COMPLEX_RING_POW]);;

let PBEAL_M3_ALG_CONSTS = prove
 (`pbeal_zeta IN ring_carrier algebraic_numbers /\
   pbeal_rho IN ring_carrier algebraic_numbers /\
   ii IN ring_carrier algebraic_numbers`,
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PBEAL_M3_ALG_OF_POW THEN EXISTS_TAC `3` THEN
    REWRITE_TAC[PBEAL_EIS_ZETA_CUBE; ARITH_EQ; ALGEBRAIC_NUMBERS_CLOSED];
    MATCH_MP_TAC PBEAL_M3_ALG_OF_POW THEN EXISTS_TAC `2` THEN
    REWRITE_TAC[PBEAL_EIS_RHO_SQUARE; ARITH_EQ] THEN
    SIMP_TAC[ALGEBRAIC_NUMBERS_CLOSED];
    MATCH_MP_TAC PBEAL_M3_ALG_OF_POW THEN EXISTS_TAC `2` THEN
    REWRITE_TAC[COMPLEX_POW_II_2; ARITH_EQ] THEN
    SIMP_TAC[ALGEBRAIC_NUMBERS_CLOSED]]);;

let PBEAL_M3_ALG_EISENSTEIN = prove
 (`!x. x IN ring_carrier(imag_quadratic_integers 3)
       ==> x IN ring_carrier algebraic_numbers`,
  ASM_SMT_TAC[PBEAL_EIS_IN_ZETA; ALGEBRAIC_NUMBERS_CLOSED; PBEAL_M3_ALG_INT;
    PBEAL_M3_ALG_CONSTS]);;

(* Finite sums of algebraic numbers.                                         *)

let PBEAL_M3_ALG_VSUM = prove
 (`!(s:K->bool) (a:K->complex).
        FINITE s /\ (!i. i IN s ==> a i IN ring_carrier algebraic_numbers)
        ==> vsum s a IN ring_carrier algebraic_numbers`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; ALGEBRAIC_NUMBERS_CLOSED;
           FORALL_IN_INSERT]);;

(* Proof tool: membership in the algebraic numbers by the closure rules,     *)
(* applied one by one: assumptions, natural numbers, integers, zeta, rho, i, *)
(* the field operations, and the values of a function dd for which an        *)
(* assumption !t. t IN ring_carrier algebraic_numbers ==> dd t IN ... is     *)
(* present. It fails unless it solves the goal.                              *)

let PBEAL_M3_ALG_TAC : tactic =
  let cths = CONJUNCTS ALGEBRAIC_NUMBERS_CLOSED in
  let acc = [el 0 cths; el 1 cths; el 2 cths; PBEAL_M3_ALG_INT] @
            CONJUNCTS PBEAL_M3_ALG_CONSTS in
  let mps = [el 3 cths; el 4 cths; el 5 cths; el 6 cths; el 7 cths;
             el 8 cths; el 9 cths] in
  let is_dd th =
    let tm = concl th in
    is_forall tm &&
    (let v,bod = dest_forall tm in
     is_imp bod &&
     (let a,c = dest_imp bod in
      can (term_match [] `(t:complex) IN ring_carrier algebraic_numbers`) a &&
      can (term_match []
            `(dd:complex->complex) t IN ring_carrier algebraic_numbers`) c)) in
  REPEAT(CONJ_TAC ORELSE FIRST_ASSUM ACCEPT_TAC ORELSE
         FIRST(map MATCH_ACCEPT_TAC acc) ORELSE
         FIRST(map MATCH_MP_TAC mps) ORELSE
         FIRST_ASSUM(fun th -> if is_dd th then MATCH_MP_TAC th
                               else NO_TAC)) THEN
  NO_TAC;;

(* ------------------------------------------------------------------------- *)
(* The absolute value in terms of the complex operations.                    *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M3_PABS_CLAUSES = prove
 (`!(p:num) (f:complex->real).
        pbeal_pabs p f
        ==> f(Cx(&0)) = &0 /\ f(Cx(&1)) = &1 /\
            (!x. x IN ring_carrier algebraic_numbers ==> &0 <= f x) /\
            (!x. x IN ring_carrier algebraic_numbers
                 ==> (f x = &0 <=> x = Cx(&0))) /\
            (!x. x IN ring_carrier algebraic_numbers ==> f(--x) = f x) /\
            (!x y. x IN ring_carrier algebraic_numbers /\
                   y IN ring_carrier algebraic_numbers
                   ==> f(x * y) = f x * f y) /\
            (!x. x IN ring_carrier algebraic_numbers
                 ==> f(inv x) = inv(f x)) /\
            (!x y. x IN ring_carrier algebraic_numbers /\
                   y IN ring_carrier algebraic_numbers
                   ==> f(x / y) = f x / f y) /\
            (!x n. x IN ring_carrier algebraic_numbers
                   ==> f(x pow n) = f x pow n) /\
            (!x y. x IN ring_carrier algebraic_numbers /\
                   y IN ring_carrier algebraic_numbers
                   ==> f(x + y) <= max (f x) (f y)) /\
            (!x y. x IN ring_carrier algebraic_numbers /\
                   y IN ring_carrier algebraic_numbers
                   ==> f(x - y) <= max (f x) (f y)) /\
            (!x y. x IN ring_carrier algebraic_numbers /\
                   y IN ring_carrier algebraic_numbers
                   ==> f(x - y) = f(y - x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pbeal_pabs] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MAP_EVERY (MP_TAC o ISPECL [`algebraic_numbers`; `f:complex->real`])
   [ABSOLUTE_VALUE_0; ABSOLUTE_VALUE_1; ABSOLUTE_VALUE_POS;
    ABSOLUTE_VALUE_EQ_0; ABSOLUTE_VALUE_NEG; ABSOLUTE_VALUE_MUL;
    ABSOLUTE_VALUE_INV; ABSOLUTE_VALUE_DIV; ABSOLUTE_VALUE_POW;
    NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE;
    NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE; ABSOLUTE_VALUE_SUB] THEN
  ASM_REWRITE_TAC[FIELD_ALGEBRAIC_NUMBERS; CONJUNCT2 ALGEBRAIC_NUMBERS;
                  ALGEBRAIC_NUMBERS_ARITH] THEN
  ASM_SMT_TAC[CX_INJ; ALGEBRAIC_NUMBERS_INV;
    ALGEBRAIC_NUMBERS_DIV]);;

(* Proof tools: the clauses of PBEAL_M3_PABS_CLAUSES as labelled assumptions *)
(* f0, f1, pos, eq0, neg, mul, inv, div, pow, add, sub, subsym (from an      *)
(* assumption pbeal_pabs p f), and the instance of a labelled clause with    *)
(* its side conditions discharged by closure of the algebraic numbers.       *)

let PBEAL_M3_PABS_LABEL_TAC : tactic =
  FIRST_ASSUM(fun th ->
    MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
     (zip ["f0";"f1";"pos";"eq0";"neg";"mul";"inv";"div";"pow";"add";"sub";
           "subsym"]
          (CONJUNCTS(MATCH_MP PBEAL_M3_PABS_CLAUSES th))));;

let PBEAL_M3_INST_TAC (lab:string) (tms:term list) : tactic =
  USE_THEN lab (fun th -> MP_TAC(SPECL tms th)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_CLOSED]; ALL_TAC];;

let PBEAL_M3_PABS_ULTRA = prove
 (`!(p:num) (f:complex->real) a b r.
        pbeal_pabs p f /\
        a IN ring_carrier algebraic_numbers /\
        b IN ring_carrier algebraic_numbers /\ f a <= r /\ f b <= r
        ==> f(a + b) <= r /\ f(a - b) <= r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN PBEAL_M3_PABS_LABEL_TAC THEN
  ASM_SMT_TAC[]);;

let PBEAL_M3_PABS_STRICT = prove
 (`!(p:num) (f:complex->real) x y.
        pbeal_pabs p f /\
        x IN ring_carrier algebraic_numbers /\
        y IN ring_carrier algebraic_numbers /\ f y < f x
        ==> f(x + y) = f x /\ f(y + x) = f x /\
            f(x - y) = f x /\ f(y - x) = f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN PBEAL_M3_PABS_LABEL_TAC THEN
  SUBGOAL_THEN `(f:complex->real)(x + y) = f x /\ f(x - y) = f x`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [PBEAL_M3_INST_TAC "add" [`x:complex`; `y:complex`] THEN
      PBEAL_M3_INST_TAC "sub" [`x + y:complex`; `y:complex`];
      PBEAL_M3_INST_TAC "sub" [`x:complex`; `y:complex`] THEN
      PBEAL_M3_INST_TAC "add" [`x - y:complex`; `y:complex`]] THEN
    REWRITE_TAC[COMPLEX_RING `(x + y) - y:complex = x`;
                COMPLEX_RING `(x - y) + y:complex = x`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[COMPLEX_ADD_SYM]; ASM_MESON_TAC[]]);;

(* A bound times an integral element.                                        *)

let PBEAL_M3_PABS_MUL_LE = prove
 (`!(p:num) (f:complex->real) a b r.
        pbeal_pabs p f /\
        a IN ring_carrier algebraic_numbers /\
        b IN ring_carrier algebraic_numbers /\ f a <= r /\ f b <= &1
        ==> f(a * b) <= r /\ f(b * a) <= r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN PBEAL_M3_PABS_LABEL_TAC THEN
  PBEAL_M3_INST_TAC "mul" [`a:complex`; `b:complex`] THEN
  PBEAL_M3_INST_TAC "mul" [`b:complex`; `a:complex`] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  PBEAL_M3_INST_TAC "pos" [`a:complex`] THEN
  PBEAL_M3_INST_TAC "pos" [`b:complex`] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`(f:complex->real) a`; `(f:complex->real) b`; `&1`]
    REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* Integers: at most 1, equal to 1 off p, the exact value.                   *)

let PBEAL_M3_PABS_NUM_LE = prove
 (`!(p:num) (f:complex->real).
        pbeal_pabs p f
        ==> (!n:num. f(Cx(&n)) <= &1) /\
            (!n:int. f(Cx(real_of_int n)) <= &1)`,
  REWRITE_TAC[pbeal_pabs] THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`algebraic_numbers`; `f:complex->real`; `n:num`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM);
    MP_TAC(ISPECL [`algebraic_numbers`; `f:complex->real`; `n:int`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INT)] THEN
  ASM_REWRITE_TAC[ALGEBRAIC_NUMBERS_ARITH]);;

(* If p does not divide n then f(n) = 1                                      *)
(* (NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM_COPRIME).                      *)

let PBEAL_M3_PABS_COPRIME = prove
 (`!(p:num) (f:complex->real).
        prime p /\ pbeal_pabs p f
        ==> (!n:num. ~(p divides n) ==> f(Cx(&n)) = &1) /\
            (!n:int. ~(&p divides n) ==> f(Cx(real_of_int n)) = &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [pbeal_pabs]) THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`algebraic_numbers`; `f:complex->real`; `p:num`; `n:num`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM_COPRIME) THEN
    ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_ARITH; FIELD_ALGEBRAIC_NUMBERS;
                 PRIME_COPRIME_EQ] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC REAL_INV_LT_1 THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_SIMP_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 < p`];
    DISCH_TAC THEN X_GEN_TAC `n:int` THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
     (SPEC `n:int` INT_IMAGE) THEN
    REWRITE_TAC[INT_DIVIDES_RNEG; GSYM num_divides; int_neg_th;
                int_of_num_th; CX_NEG] THEN
    ASM_MESON_TAC[PBEAL_M3_PABS_CLAUSES; ALGEBRAIC_NUMBERS_CLOSED]]);;

let PBEAL_M3_PABS_NUM = prove
 (`!(p:num) (f:complex->real) (n:num).
        prime p /\ pbeal_pabs p f /\ ~(n = 0)
        ==> f(Cx(&n)) = inv(&p) pow (index p n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [pbeal_pabs]) THEN
  MP_TAC(ISPECL [`algebraic_numbers`; `f:complex->real`; `p:num`; `n:num`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM_INDEX) THEN
  ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_ARITH; FIELD_ALGEBRAIC_NUMBERS] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC REAL_INV_LT_1 THEN
  REWRITE_TAC[REAL_OF_NUM_LT] THEN
  ASM_SIMP_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 < p`]);;

(* Roots of unity.                                                           *)

let PBEAL_M3_PABS_ROOT_OF_UNITY = prove
 (`!(p:num) (f:complex->real) (x:complex) (n:num).
        pbeal_pabs p f /\ x IN ring_carrier algebraic_numbers /\
        ~(n = 0) /\ x pow n = Cx(&1)
        ==> f x = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN PBEAL_M3_PABS_LABEL_TAC THEN
  ASM_SMT_TAC[REAL_POW_EQ_1_IMP]);;
