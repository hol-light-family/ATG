(* ========================================================================= *)
(* Beal's conjecture, the bridge: the calculus of valuation bounds for an    *)
(* absolute value above p.                                                   *)
(*                                                                           *)
(* Representation: Beal/beal_cyclic_jets.ml (p a prime, f an absolute value  *)
(* above p on the algebraic numbers: beal_pabs p f; beal_vbound, beal_vexact *)
(* include that their argument is an algebraic number).                      *)
(*                                                                           *)
(* The statements.                                                           *)
(* - Membership in the algebraic numbers is a hypothesis where no other      *)
(*   hypothesis of the statement provides it (BEAL_VBOUND_OF_NORM_LE,        *)
(*   BEAL_VEXACT_OF_LOG, BEAL_VEXACT_EXISTS). In BEAL_VEXACT_CANCEL_LEFT     *)
(*   and BEAL_VEXACT_OF_POW it follows from the hypotheses.                  *)
(* - The exponent of p in a natural number n is index p n                    *)
(*   (BEAL_VEXACT_NATCAST).                                                  *)
(*                                                                           *)
(* Inputs: PBEAL_M3_PABS_CLAUSES, PBEAL_M3_PABS_ULTRA, PBEAL_M3_PABS_STRICT, *)
(* PBEAL_M3_PABS_NUM, PBEAL_M3_ALG_OF_POW of                                 *)
(* Beal/pbeal_m3_coeff_a.ml (through BEAL_PABS); RPOW_* of the library.      *)
(* Proofs: BEAL_VEXACT_OF_POW: the exact valuation b of x exists, n * b = a  *)
(* by uniqueness.                                                            *)
(* Priority: num (real and complex quantities are annotated).                *)
(* ========================================================================= *)
(* Pruned for this repository: 38 of the 41 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_m3_coeff_a.ml";;
needs "Beal/beal_cyclic_jets.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Tools: the consequences of beal_pabs p f in the form the proofs use       *)
(* (the clauses of f are PBEAL_M3_PABS_CLAUSES of Beal/pbeal_m3_coeff_a.ml), *)
(* the prime as a real number, and a tactic that puts all of them among the  *)
(* assumptions of a goal that has the assumption beal_pabs p f (variables    *)
(* named p and f).                                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_PRIME_REAL = prove
 (`!p. prime p ==> &1 < &p /\ &0 < &p /\ &1 <= &p /\ &0 <= &p`,
  ASM_SMT_TAC[PRIME_GE_2]);;

let BEAL_PABS_PBEAL = prove
 (`!p f. beal_pabs p f ==> pbeal_pabs p f`,
  SIMP_TAC[BEAL_PABS]);;

let BEAL_PABS_PRIME = prove
 (`!p f. beal_pabs p f ==> prime p`,
  SIMP_TAC[BEAL_PABS]);;

let BEAL_PABS_P = prove
 (`!p f. beal_pabs p f ==> f(Cx(&p)) = inv(&p)`,
  SIMP_TAC[beal_pabs]);;

let BEAL_PABS_CLAUSES = prove
 (`!p (f:complex->real).
       beal_pabs p f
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
  ASM_SMT_TAC[BEAL_PABS_PBEAL; PBEAL_M3_PABS_CLAUSES]);;

let BEAL_JETS_TAC : tactic =
  SUBGOAL_THEN `beal_pabs p f` (fun th ->
    ASSUME_TAC(MATCH_MP BEAL_PABS_PRIME th) THEN
    ASSUME_TAC(MATCH_MP BEAL_PABS_PBEAL th) THEN
    STRIP_ASSUME_TAC(MATCH_MP BEAL_PABS_CLAUSES th) THEN
    STRIP_ASSUME_TAC(MATCH_MP BEAL_JETS_PRIME_REAL
                       (MATCH_MP BEAL_PABS_PRIME th)))
  THENL [ASM_REWRITE_TAC[]; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Zero, one, comparison, negation, sums.                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_VBOUND_ZERO = prove
 (`!p f a. beal_pabs p f ==> beal_vbound p f (Cx(&0)) a`,
  REPEAT STRIP_TAC THEN BEAL_JETS_TAC THEN
  ASM_REWRITE_TAC[beal_vbound] THEN CONJ_TAC THENL
   [PBEAL_M3_ALG_TAC; MATCH_MP_TAC RPOW_POS_LE THEN ASM_REWRITE_TAC[]]);;

let BEAL_VEXACT_ONE = prove
 (`!p f. beal_pabs p f ==> beal_vexact p f (Cx(&1)) (&0)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_TAC THEN
  ASM_REWRITE_TAC[beal_vexact; REAL_NEG_0; RPOW_0] THEN PBEAL_M3_ALG_TAC);;

let BEAL_VBOUND_OF_NORM_LE = prove
 (`!p (f:complex->real) x y a.
        beal_vbound p f x a /\
        y IN ring_carrier algebraic_numbers /\ f y <= f x
        ==> beal_vbound p f y a`,
  ASM_SMT_TAC[beal_vbound]);;

let BEAL_VEXACT_BOUND = prove
 (`!p (f:complex->real) x a. beal_vexact p f x a ==> beal_vbound p f x a`,
  SIMP_TAC[beal_vexact; beal_vbound; REAL_LE_REFL]);;

let BEAL_VBOUND_NEG = prove
 (`!p f x a. beal_pabs p f /\ beal_vbound p f x a
             ==> beal_vbound p f (--x) a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_vbound] THEN STRIP_TAC THEN
  BEAL_JETS_TAC THEN ASM_SIMP_TAC[] THEN PBEAL_M3_ALG_TAC);;

let BEAL_VEXACT_NEG = prove
 (`!p f x a. beal_pabs p f /\ beal_vexact p f x a
             ==> beal_vexact p f (--x) a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_vexact] THEN STRIP_TAC THEN
  BEAL_JETS_TAC THEN ASM_SIMP_TAC[] THEN PBEAL_M3_ALG_TAC);;

let BEAL_VBOUND_ADD = prove
 (`!p f x y a.
        beal_pabs p f /\ beal_vbound p f x a /\ beal_vbound p f y a
        ==> beal_vbound p f (x + y) a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_vbound] THEN STRIP_TAC THEN
  BEAL_JETS_TAC THEN CONJ_TAC THENL [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let BEAL_VBOUND_SUB = prove
 (`!p f x y a.
        beal_pabs p f /\ beal_vbound p f x a /\ beal_vbound p f y a
        ==> beal_vbound p f (x - y) a`,
  ASM_SIMP_TAC[complex_sub; BEAL_VBOUND_ADD; BEAL_VBOUND_NEG]);;

let BEAL_VBOUND_MONO = prove
 (`!p f x a b.
        beal_pabs p f /\ beal_vbound p f x a /\ b <= a
        ==> beal_vbound p f x b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_vbound] THEN STRIP_TAC THEN
  BEAL_JETS_TAC THEN ASM_SMT_TAC[REAL_LE_TRANS; RPOW_MONO_LE]);;

let BEAL_VBOUND_ADD_MIN = prove
 (`!p f x y a b.
        beal_pabs p f /\ beal_vbound p f x a /\ beal_vbound p f y b
        ==> beal_vbound p f (x + y) (min a b)`,
  ASM_SMT_TAC[BEAL_VBOUND_ADD; BEAL_VBOUND_MONO]);;

let BEAL_VBOUND_SUB_MIN = prove
 (`!p f x y a b.
        beal_pabs p f /\ beal_vbound p f x a /\ beal_vbound p f y b
        ==> beal_vbound p f (x - y) (min a b)`,
  ASM_SMT_TAC[BEAL_VBOUND_SUB; BEAL_VBOUND_MONO]);;

(* ------------------------------------------------------------------------- *)
(* Exact valuations: comparison, uniqueness, the strict triangle rule.       *)
(* ------------------------------------------------------------------------- *)

let BEAL_VEXACT_BOUND_IFF = prove
 (`!p f x a b.
        beal_pabs p f /\ beal_vexact p f x a
        ==> (beal_vbound p f x b <=> b <= a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_vexact; beal_vbound] THEN
  STRIP_TAC THEN BEAL_JETS_TAC THEN ASM_SMT_TAC[RPOW_MONO_LE_EQ]);;

let BEAL_VEXACT_UNIQUE = prove
 (`!p f x a b.
        beal_pabs p f /\ beal_vexact p f x a /\ beal_vexact p f x b
        ==> a = b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_vexact] THEN
  STRIP_TAC THEN BEAL_JETS_TAC THEN
  ASM_SMT_TAC[RPOW_INJ]);;

let BEAL_VEXACT_NORM_LT = prove
 (`!p f x y a b.
        beal_pabs p f /\ beal_vexact p f x a /\ beal_vbound p f y b /\ a < b
        ==> f y < f x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_vexact; beal_vbound] THEN
  STRIP_TAC THEN BEAL_JETS_TAC THEN ASM_SMT_TAC[REAL_LET_TRANS; RPOW_MONO_LT]);;

let BEAL_VEXACT_ADD_OF_LT = prove
 (`!p f x y a b.
        beal_pabs p f /\ beal_vexact p f x a /\ beal_vbound p f y b /\ a < b
        ==> beal_vexact p f (x + y) a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_VEXACT_NORM_LT) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `beal_vexact p f x a` THEN UNDISCH_TAC `beal_vbound p f y b` THEN
  REWRITE_TAC[beal_vexact; beal_vbound] THEN REPEAT STRIP_TAC THENL
   [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL PBEAL_M3_PABS_STRICT) THEN
  ASM_SIMP_TAC[BEAL_PABS_PBEAL]);;

let BEAL_VEXACT_ADD_OF_NE = prove
 (`!p f x y a b.
        beal_pabs p f /\ beal_vexact p f x a /\ beal_vexact p f y b /\
        ~(a = b)
        ==> beal_vexact p f (x + y) (min a b)`,
  ASM_SMT_TAC[BEAL_VEXACT_ADD_OF_LT; BEAL_VEXACT_BOUND; COMPLEX_ADD_SYM]);;

let BEAL_VEXACT_SUB_OF_NE = prove
 (`!p f x y a b.
        beal_pabs p f /\ beal_vexact p f x a /\ beal_vexact p f y b /\
        ~(a = b)
        ==> beal_vexact p f (x - y) (min a b)`,
  ASM_SMT_TAC[complex_sub; BEAL_VEXACT_ADD_OF_NE; BEAL_VEXACT_NEG]);;

let BEAL_VEXACT_NE = prove
 (`!p f x a. beal_pabs p f /\ beal_vexact p f x a ==> ~(x = Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_vexact] THEN STRIP_TAC THEN
  BEAL_JETS_TAC THEN ASM_SMT_TAC[RPOW_POS_LT]);;

(* ------------------------------------------------------------------------- *)
(* Products, inverses, quotients, powers.                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_VBOUND_MUL = prove
 (`!p f x y a b.
        beal_pabs p f /\ beal_vbound p f x a /\ beal_vbound p f y b
        ==> beal_vbound p f (x * y) (a + b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_vbound] THEN STRIP_TAC THEN
  BEAL_JETS_TAC THEN CONJ_TAC THENL [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_NEG_ADD; RPOW_ADD; REAL_LE_MUL2]);;

let BEAL_VEXACT_MUL = prove
 (`!p f x y a b.
        beal_pabs p f /\ beal_vexact p f x a /\ beal_vexact p f y b
        ==> beal_vexact p f (x * y) (a + b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_vexact] THEN STRIP_TAC THEN
  BEAL_JETS_TAC THEN CONJ_TAC THENL [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_NEG_ADD; RPOW_ADD]);;

let BEAL_VEXACT_INV = prove
 (`!p f x a. beal_pabs p f /\ beal_vexact p f x a
             ==> beal_vexact p f (inv x) (--a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_vexact] THEN STRIP_TAC THEN
  BEAL_JETS_TAC THEN CONJ_TAC THENL [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_NEG]);;

let BEAL_VBOUND_DIV = prove
 (`!p f x y a b.
        beal_pabs p f /\ beal_vbound p f x a /\ beal_vexact p f y b
        ==> beal_vbound p f (x / y) (a - b)`,
  ASM_SMT_TAC[complex_div; real_sub; BEAL_VBOUND_MUL; BEAL_VEXACT_BOUND; BEAL_VEXACT_INV]);;

let BEAL_VEXACT_DIV = prove
 (`!p f x y a b.
        beal_pabs p f /\ beal_vexact p f x a /\ beal_vexact p f y b
        ==> beal_vexact p f (x / y) (a - b)`,
  ASM_SMT_TAC[complex_div; real_sub; BEAL_VEXACT_MUL; BEAL_VEXACT_INV]);;

let BEAL_VEXACT_CANCEL_LEFT = prove
 (`!p f x y a b.
        beal_pabs p f /\ beal_vexact p f x a /\
        beal_vbound p f (x * y) (a + b)
        ==> beal_vbound p f y b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_vexact; beal_vbound] THEN
  STRIP_TAC THEN BEAL_JETS_TAC THEN
  SUBGOAL_THEN `&0 < (f:complex->real) x` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `y IN ring_carrier algebraic_numbers` ASSUME_TAC THENL
   [SUBGOAL_THEN `(y:complex) = (x * y) / x` SUBST1_TAC THENL
     [UNDISCH_TAC `~(x = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
    PBEAL_M3_ALG_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_NEG_ADD; RPOW_ADD; REAL_LE_LMUL_EQ]);;

let BEAL_VBOUND_POW = prove
 (`!p f x a n.
        beal_pabs p f /\ beal_vbound p f x a
        ==> beal_vbound p f (x pow n) (&n * a)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[complex_pow; BEAL_VEXACT_BOUND; BEAL_VEXACT_ONE];
    ASM_SMT_TAC[complex_pow; BEAL_VBOUND_MUL]]);;

let BEAL_VEXACT_POW = prove
 (`!p f x a n.
        beal_pabs p f /\ beal_vexact p f x a
        ==> beal_vexact p f (x pow n) (&n * a)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[complex_pow; REAL_MUL_LZERO; BEAL_VEXACT_ONE];
    REWRITE_TAC[complex_pow; GSYM REAL_OF_NUM_SUC] THEN
    ASM_SMT_TAC[BEAL_VEXACT_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The valuation as a logarithm; roots.                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_VEXACT_LOG_EQ = prove
 (`!p f x a. beal_pabs p f /\ beal_vexact p f x a
             ==> --(log(f x)) / log(&p) = a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_vexact] THEN STRIP_TAC THEN
  BEAL_JETS_TAC THEN ASM_SIMP_TAC[rpow; LOG_EXP] THEN
  SUBGOAL_THEN `&0 < log(&p)` MP_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[]; CONV_TAC REAL_FIELD]);;

let BEAL_VEXACT_OF_LOG = prove
 (`!p f x. beal_pabs p f /\
           x IN ring_carrier algebraic_numbers /\ ~(x = Cx(&0))
           ==> beal_vexact p f x (--(log(f x)) / log(&p))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_TAC THEN ASM_REWRITE_TAC[beal_vexact] THEN
  SUBGOAL_THEN `&0 < (f:complex->real) x` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(&p)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[rpow] THEN
  SUBGOAL_THEN
   `--(--log((f:complex->real) x) / log(&p)) * log(&p) = log((f:complex->real) x)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < log(&p)` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[EXP_LOG]]);;

let BEAL_VEXACT_EXISTS = prove
 (`!p f x. beal_pabs p f /\
           x IN ring_carrier algebraic_numbers /\ ~(x = Cx(&0))
           ==> ?a. beal_vexact p f x a`,
  MESON_TAC[BEAL_VEXACT_OF_LOG]);;

let BEAL_VEXACT_OF_POW = prove
 (`!p f x a n.
        beal_pabs p f /\ beal_vexact p f (x pow n) a /\ ~(n = 0)
        ==> beal_vexact p f x (a / &n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x IN ring_carrier algebraic_numbers` ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_M3_ALG_OF_POW; beal_vexact];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_VEXACT_NE; COMPLEX_POW_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_VEXACT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  SUBGOAL_THEN `a = &n * b` SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_VEXACT_UNIQUE; BEAL_VEXACT_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&n * b) / &n = b` (fun th -> ASM_REWRITE_TAC[th]) THEN
  UNDISCH_TAC `~(n = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Integers and primes.                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_VEXACT_NATCAST = prove
 (`!p f n. beal_pabs p f /\ ~(n = 0)
           ==> beal_vexact p f (Cx(&n)) (&(index p n))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_TAC THEN REWRITE_TAC[beal_vexact] THEN
  CONJ_TAC THENL [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[PBEAL_M3_PABS_NUM; RPOW_NEG; RPOW_POW; REAL_INV_POW]);;

let BEAL_VEXACT_SELF = prove
 (`!p f. beal_pabs p f ==> beal_vexact p f (Cx(&p)) (&1)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_TAC THEN REWRITE_TAC[beal_vexact] THEN
  CONJ_TAC THENL [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PABS_P; RPOW_NEG; RPOW_POW; REAL_POW_1]);;

let BEAL_VEXACT_PRIME = prove
 (`!p f q. beal_pabs p f /\ prime q
           ==> beal_vexact p f (Cx(&q)) (if p = q then &1 else &0)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_SIMP_TAC[BEAL_VEXACT_SELF];
    ALL_TAC] THEN
  BEAL_JETS_TAC THEN REWRITE_TAC[beal_vexact; REAL_NEG_0; RPOW_0] THEN
  CONJ_TAC THENL [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[PBEAL_M3_PABS_COPRIME; prime]);;
