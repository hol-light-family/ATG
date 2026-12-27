(* ========================================================================= *)
(* Two-sided root systems.                                                   *)
(*                                                                           *)
(* Source: HEIGHT Section 2.1 (elements of the tilt written multiplicatively *)
(* as systems of p-th roots, brackets, T_x), WINDOWS Section 2.1, BEAL       *)
(* Section 4.3 (Two lifts). A root system (pbeal_rootsys p f b) is a         *)
(* sequence b(n), n an integer, in the unit ball of C_p with                 *)
(* b(n+1)^p = b(n).                                                          *)
(*                                                                           *)
(* Statements (prime p, pbeal_pabs p f throughout):                          *)
(* - PBEAL_M4_RS_EXISTS: there is a root system through every element of the *)
(*   unit ball.                                                              *)
(* - PBEAL_M4_RS_INDEX: b(-k) = b(0)^(p^k), b(k)^(p^k) = b(0) and the norms. *)
(* - PBEAL_M4_RS_OPS: products and shifts of root systems are root systems;  *)
(*   so is the quotient c/b when b(0) is nonzero and the norm of c(0) is at  *)
(*   most that of b(0) (division of brackets).                               *)
(* - PBEAL_M4_RS_UNIQUE: two root systems congruent modulo p at all          *)
(*   nonnegative indices are equal.                                          *)
(* - PBEAL_M4_ROOTS: pbeal_roots p f t is a root system through t, for an    *)
(*   integral algebraic number t.                                            *)
(*                                                                           *)
(* Proofs. PBEAL_M4_RS_EXISTS: p-th roots in the unit ball                   *)
(* (PBEAL_M4_CP_ROOT) and dependent choice give the entries at the indices   *)
(* n >= 0; the entries at negative indices are the powers x^(p^k).           *)
(* PBEAL_M4_RS_INDEX: induction on k. PBEAL_M4_RS_OPS: the norm is           *)
(* multiplicative; for the quotient, the entries of b are nonzero            *)
(* (PBEAL_M4_ROOTS_NONZERO) and the norms of the entries of c are at most    *)
(* those of b at every index (PBEAL_M4_ROOTS_NORM_LE). PBEAL_M4_RS_UNIQUE:   *)
(* by PBEAL_M4_CP_POW_CONG and induction on m the entries at n >= 0 are      *)
(* congruent modulo p^(m+1) for every m, so they are equal                   *)
(* (PBEAL_M4_ROOTS_ARCH); the entries at negative indices are powers of the  *)
(* entry at 0. PBEAL_M4_ROOTS: PBEAL_M4_RS_EXISTS at the image of t.         *)
(*                                                                           *)
(* Lemmas (all with the prefix PBEAL_M4_ROOTS_): _CPFACTS (field, integral   *)
(* domain, 1 /= 0, absolute value), _STEP (the clauses of pbeal_rootsys at   *)
(* one index), _NORM_POW_LE, _NEG, _POS (the first two clauses of            *)
(* PBEAL_M4_RS_INDEX), _EXP_NZ, _NONZERO (all entries are nonzero if the     *)
(* entry at 0 is), _NORM_LE (norms compared at 0 are compared at every       *)
(* index), _ARCH, _CEMB (the image of an algebraic number and its norm); and *)
(* at the end of the file, for the later files: _CONST (the constant         *)
(* sequences 0 and 1 are root systems), _NORM_NEG (the norm of b(-k)).       *)
(*                                                                           *)
(* Inputs: Beal/pbeal_m4_cp.ml (PBEAL_M4_CP, PBEAL_M4_CP_ROOT,               *)
(* PBEAL_M4_CP_POW_CONG, PBEAL_M4_CP_NORM_POS, PBEAL_M4_CP_NORM_POW; only    *)
(* these five statements of it are used).                                    *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 22 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_m4_prelude.ml";;
needs "Beal/pbeal_defs.ml";;

needs "Beal/pbeal_local_defs.ml";;
needs "Beal/pbeal_m4_defs.ml";;
needs "Beal/pbeal_eisenstein.ml";;
needs "Beal/pbeal_m3_coeff_a.ml";;
needs "Beal/pbeal_m4_cp.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Facts on C_p in the form used below, and a tactic that puts them among    *)
(* the assumptions (the goal must have the assumptions prime p and           *)
(* pbeal_pabs p f with these variable names).                                *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_ROOTS_CPFACTS = prove
 (`!p f. prime p /\ pbeal_pabs p f
         ==> field(pbeal_cp f) /\
             integral_domain(pbeal_cp f) /\
             ~(ring_1(pbeal_cp f) = ring_0(pbeal_cp f)) /\
             absolute_value (pbeal_cp f) (pbeal_cnorm f)`,
  ASM_SMT_TAC[PBEAL_M4_CP; FIELD_IMP_INTEGRAL_DOMAIN; FIELD_NONTRIVIAL;
    NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]);;

let PBEAL_M4_ROOTS_CP_TAC : tactic =
  MP_TAC(SPECL [`p:num`; `f:complex->real`] PBEAL_M4_ROOTS_CPFACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC];;

let PBEAL_M4_ROOTS_NORM_POW_LE = prove
 (`!p f x n. prime p /\ pbeal_pabs p f /\ x IN ring_carrier(pbeal_cp f) /\
             pbeal_cnorm f x <= &1
             ==> ring_pow (pbeal_cp f) x n IN ring_carrier(pbeal_cp f) /\
                 pbeal_cnorm f (ring_pow (pbeal_cp f) x n) <= &1`,
  ASM_SMT_TAC[RING_POW; PBEAL_M4_CP_NORM_POW; REAL_POW_1_LE;
    PBEAL_M4_CP_NORM_POS]);;

(* ------------------------------------------------------------------------- *)
(* The clauses of a root system at one index; negative and positive indices. *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_ROOTS_STEP = prove
 (`!p f b n. pbeal_rootsys p f b
             ==> b n IN ring_carrier(pbeal_cp f) /\
                 pbeal_cnorm f (b n) <= &1 /\
                 ring_pow (pbeal_cp f) (b(n + &1)) p = b n`,
  SIMP_TAC[pbeal_rootsys]);;

let PBEAL_M4_ROOTS_NEG = prove
 (`!p f b k. prime p /\ pbeal_pabs p f /\ pbeal_rootsys p f b
             ==> b(-- &k) = ring_pow (pbeal_cp f) (b(&0)) (p EXP k)`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[PBEAL_M4_ROOTS_STEP; RING_POW_1];
    ASM_SMT_TAC[PBEAL_M4_ROOTS_STEP; RING_POW_POW; EXP]]);;

let PBEAL_M4_ROOTS_POS = prove
 (`!p f b k. prime p /\ pbeal_pabs p f /\ pbeal_rootsys p f b
             ==> ring_pow (pbeal_cp f) (b(&k)) (p EXP k) = b(&0)`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[PBEAL_M4_ROOTS_STEP; RING_POW_1];
    ASM_SMT_TAC[PBEAL_M4_ROOTS_STEP; EXP; RING_POW_MUL]]);;

let PBEAL_M4_ROOTS_EXP_NZ = prove
 (`!p k. prime p ==> ~(p EXP k = 0)`,
  SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* Existence, indices, operations, uniqueness.                               *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_RS_EXISTS = prove
 (`!p f x. prime p /\ pbeal_pabs p f /\
          x IN ring_carrier(pbeal_cp f) /\ pbeal_cnorm f x <= &1
          ==> ?b. pbeal_rootsys p f b /\ b(&0) = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\(n:num) (y:cp). y IN ring_carrier(pbeal_cp f) /\
                      pbeal_cnorm f y <= &1`;
    `\(n:num) (y:cp) (z:cp). ring_pow (pbeal_cp f) z p = y`;
    `x:cp`] DEPENDENT_CHOICE_FIXED) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[PBEAL_M4_CP_ROOT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num->cp` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `b = \n:int. if &0 <= n then (r:num->cp)(num_of_int n)
                else ring_pow (pbeal_cp f) x (p EXP (num_of_int(--n)))` THEN
  SUBGOAL_THEN
   `(!k. (b:int->cp)(&k) = r k) /\
    (!k. (b:int->cp)(-- &k) = ring_pow (pbeal_cp f) x (p EXP k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EXP; RING_POW_1];
    ALL_TAC] THEN
  EXISTS_TAC `b:int->cp` THEN ASM_REWRITE_TAC[pbeal_rootsys] THEN
  ONCE_REWRITE_TAC[FORALL_INT_CASES] THEN
  ASM_REWRITE_TAC[INT_OF_NUM_SUC] THEN
  ASM_SIMP_TAC[PBEAL_M4_ROOTS_NORM_POW_LE] THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[RING_POW_POW; EXP]]);;

let PBEAL_M4_RS_INDEX = prove
 (`!p f b k. prime p /\ pbeal_pabs p f /\ pbeal_rootsys p f b
            ==> b(-- &k) = ring_pow (pbeal_cp f) (b(&0)) (p EXP k) /\
                ring_pow (pbeal_cp f) (b(&k)) (p EXP k) = b(&0) /\
                pbeal_cnorm f (b(&k)) pow (p EXP k) = pbeal_cnorm f (b(&0))`,
  ASM_SMT_TAC[PBEAL_M4_ROOTS_NEG; PBEAL_M4_ROOTS_POS; PBEAL_M4_CP_NORM_POW;
    PBEAL_M4_ROOTS_STEP]);;

(* Nonvanishing and comparison of norms along root systems. *)

let PBEAL_M4_ROOTS_NONZERO = prove
 (`!p f b. prime p /\ pbeal_pabs p f /\ pbeal_rootsys p f b /\
           ~(b(&0) = ring_0(pbeal_cp f))
           ==> !n. ~(b n = ring_0(pbeal_cp f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN PBEAL_M4_ROOTS_CP_TAC THEN
  ONCE_REWRITE_TAC[FORALL_INT_CASES] THEN ASM_SMT_TAC[PBEAL_M4_RS_INDEX;
    PBEAL_M4_ROOTS_STEP; PBEAL_M4_ROOTS_EXP_NZ;
    INTEGRAL_DOMAIN_POW_EQ_0]);;

let PBEAL_M4_ROOTS_NORM_LE = prove
 (`!p f b c. prime p /\ pbeal_pabs p f /\
             pbeal_rootsys p f b /\ pbeal_rootsys p f c /\
             pbeal_cnorm f (c(&0)) <= pbeal_cnorm f (b(&0))
             ==> !n. pbeal_cnorm f (c n) <= pbeal_cnorm f (b n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[FORALL_INT_CASES] THEN CONJ_TAC THEN
  X_GEN_TAC `k:num` THEN
  MP_TAC(SPEC_ALL PBEAL_M4_RS_INDEX) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `c:int->cp`; `k:num`]
    PBEAL_M4_RS_INDEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `p EXP k` THEN
    ASM_SIMP_TAC[PBEAL_M4_ROOTS_EXP_NZ] THEN
    MATCH_MP_TAC PBEAL_M4_CP_NORM_POS THEN EXISTS_TAC `p:num` THEN
    ASM_SMT_TAC[PBEAL_M4_ROOTS_STEP];
    ASM_SMT_TAC[PBEAL_M4_ROOTS_STEP; PBEAL_M4_CP_NORM_POW; REAL_POW_LE2;
      PBEAL_M4_CP_NORM_POS]]);;

let PBEAL_M4_RS_OPS = prove
 (`!p f b c m.
        prime p /\ pbeal_pabs p f /\
        pbeal_rootsys p f b /\ pbeal_rootsys p f c
        ==> pbeal_rootsys p f (\n. ring_mul (pbeal_cp f) (b n) (c n)) /\
            pbeal_rootsys p f (\n. b(n + m)) /\
            (~(b(&0) = ring_0(pbeal_cp f)) /\
             pbeal_cnorm f (c(&0)) <= pbeal_cnorm f (b(&0))
             ==> pbeal_rootsys p f (\n. ring_div (pbeal_cp f) (c n) (b n)))`,
  let steps = MAP_EVERY (fun (b,n) ->
    MP_TAC(SPECL [`p:num`; `f:complex->real`; b; n] PBEAL_M4_ROOTS_STEP))
   [`b:int->cp`,`n:int`; `c:int->cp`,`n:int`;
    `b:int->cp`,`n + &1:int`; `c:int->cp`,`n + &1:int`] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN PBEAL_M4_ROOTS_CP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[pbeal_rootsys] THEN
    REWRITE_TAC[AND_FORALL_THM] THEN X_GEN_TAC `n:int` THEN
    steps THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL; RING_MUL_POW] THEN
    MATCH_MP_TAC(REAL_ARITH `x * y <= &1 * &1 ==> x * y <= &1`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SMT_TAC[PBEAL_M4_CP_NORM_POS];
    ASM_SMT_TAC[pbeal_rootsys];
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL PBEAL_M4_ROOTS_NONZERO) THEN
    MP_TAC(SPEC_ALL PBEAL_M4_ROOTS_NORM_LE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[pbeal_rootsys] THEN
    REWRITE_TAC[AND_FORALL_THM] THEN X_GEN_TAC `n:int` THEN
    steps THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[RING_DIV];
      ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV] THEN
      ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT; REAL_LE_LDIV_EQ];
      ASM_SIMP_TAC[ring_div; RING_MUL_POW; RING_INV; RING_POW_INV]]]);;

(* A nonnegative real number below all p^-(m+1) is zero. *)

let PBEAL_M4_ROOTS_ARCH = prove
 (`!p d. 2 <= p /\ &0 <= d /\ (!m. d <= inv(&p pow (m + 1))) ==> d = &0`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `d = &0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&1 < &p` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`inv(&p:real)`; `d:real`] REAL_ARCH_POW_INV) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_INV_LT_1];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
  REWRITE_TAC[REAL_NOT_LE; REAL_INV_POW] THEN
  ASM_SMT_TAC[REAL_POW_MONO_INV; REAL_LE_INV_EQ; REAL_INV_LE_1]);;

let PBEAL_M4_RS_UNIQUE = prove
 (`!p f b c.
        prime p /\ pbeal_pabs p f /\
        pbeal_rootsys p f b /\ pbeal_rootsys p f c /\
        (!n. pbeal_cnorm f (ring_sub (pbeal_cp f) (b(&n)) (c(&n))) <= inv(&p))
        ==> b = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN PBEAL_M4_ROOTS_CP_TAC THEN
  SUBGOAL_THEN
   `!m n. pbeal_cnorm f (ring_sub (pbeal_cp f) ((b:int->cp)(&n))
                                           ((c:int->cp)(&n)))
          <= inv(&p pow (m + 1))`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[ADD_CLAUSES; REAL_POW_1]; ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `b:int->cp`; `&n:int`]
      PBEAL_M4_ROOTS_STEP) THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `c:int->cp`; `&n:int`]
      PBEAL_M4_ROOTS_STEP) THEN
    ASM_SMT_TAC[PBEAL_M4_ROOTS_STEP; INT_OF_NUM_SUC; PBEAL_M4_CP_POW_CONG];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (b:int->cp)(&n) = (c:int->cp)(&n)` ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `b:int->cp`; `&n:int`]
      PBEAL_M4_ROOTS_STEP) THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `c:int->cp`; `&n:int`]
      PBEAL_M4_ROOTS_STEP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_SUB_EQ_0] THEN
    ASM_SIMP_TAC[GSYM ABSOLUTE_VALUE_EQ_0; RING_SUB] THEN
    MATCH_MP_TAC PBEAL_M4_ROOTS_ARCH THEN EXISTS_TAC `p:num` THEN
    ASM_SIMP_TAC[PRIME_GE_2] THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `pbeal_cp f` THEN
    ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN ASM_SMT_TAC[FORALL_INT_CASES;
    PBEAL_M4_ROOTS_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The chosen root systems.                                                  *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_ROOTS_CEMB = prove
 (`!p f t. prime p /\ pbeal_pabs p f /\ t IN ring_carrier algebraic_numbers
           ==> pbeal_cemb f t IN ring_carrier(pbeal_cp f) /\
               pbeal_cnorm f (pbeal_cemb f t) = f t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M4_CP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]);;

let PBEAL_M4_ROOTS = prove
 (`!p f t. prime p /\ pbeal_pabs p f /\
          t IN ring_carrier algebraic_numbers /\ f t <= &1
          ==> pbeal_rootsys p f (pbeal_roots p f t) /\
              pbeal_roots p f t (&0) = pbeal_cemb f t`,
  ASM_SMT_TAC[pbeal_roots; PBEAL_M4_RS_EXISTS; PBEAL_M4_ROOTS_CEMB]);;

(* ------------------------------------------------------------------------- *)
(* Further facts of general use: the constant root systems and the norms     *)
(* along a root system.                                                      *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_ROOTS_CONST = prove
 (`!p f. prime p /\ pbeal_pabs p f
         ==> pbeal_rootsys p f (\n. ring_0(pbeal_cp f)) /\
             pbeal_rootsys p f (\n. ring_1(pbeal_cp f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN PBEAL_M4_ROOTS_CP_TAC THEN
  ASM_SMT_TAC[pbeal_rootsys; RING_0; RING_1; RING_POW_ZERO; RING_POW_ONE;
    ABSOLUTE_VALUE_0; ABSOLUTE_VALUE_1; PRIME_IMP_NZ]);;

let PBEAL_M4_ROOTS_NORM_NEG = prove
 (`!p f b k. prime p /\ pbeal_pabs p f /\ pbeal_rootsys p f b
             ==> pbeal_cnorm f (b(-- &k)) =
                 pbeal_cnorm f (b(&0)) pow (p EXP k)`,
  ASM_SMT_TAC[PBEAL_M4_ROOTS_NEG; PBEAL_M4_CP_NORM_POW; PBEAL_M4_ROOTS_STEP]);;
