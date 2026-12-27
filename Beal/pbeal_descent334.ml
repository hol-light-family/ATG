(* ========================================================================= *)
(* An elementary descent for the signature (3,3,4): there are no integers    *)
(* t, s, d with s nonzero, t coprime to 243 s^8 and                          *)
(*                                                                           *)
(*                      d^2 + 243 s^8 = 4 t^4.                               *)
(*                                                                           *)
(* It is used in Beal/pbeal_cubes_fourth.ml for the case 3 | z of            *)
(* x^3 + y^3 = z^4 (the paper cites Bruin for this signature).               *)
(*                                                                           *)
(* The descent runs over pairs x, y of integers (pbeal_d334_pair) with       *)
(* x y nonzero, x + y a square coprime to x y, and x y of the shape          *)
(* +-4^k 243 t^8 (pbeal_d334_shape 243). Orient the pair so that 3 does not  *)
(* divide x. Then x = +-4^i a^8 and y = +-4^j 243 b^8                        *)
(* (PBEAL_D334_SHAPE_SPLIT), and residues modulo 32, 8 and 3 show that the   *)
(* sum is odd and that x = a^8 or x = 4 a^8 with a odd                       *)
(* (PBEAL_D334_CLASSIFY). With x = r^2 and x + y = w^2 the factors of        *)
(* -y = (r + w)(r - w), divided by 2 if both are even, form a new pair with  *)
(* a strictly smaller absolute product (PBEAL_D334_SMALLER_ORIENTED), so     *)
(* there is no pair at all (PBEAL_D334_PAIR_IMPOSSIBLE). The equation gives  *)
(* the pair 2 t^2 + d, 2 t^2 - d, or that pair divided by 4 when s is even   *)
(* (PBEAL_D334_NO_SECOND).                                                   *)
(*                                                                           *)
(* Main results: PBEAL_D334_PAIR_IMPOSSIBLE, PBEAL_D334_NO_SECOND. All       *)
(* names of this file start with pbeal_d334_ or PBEAL_D334_.                 *)
(*                                                                           *)
(* Encoding: up to sign is written out, x = y \/ x = --y; oddness is ~(&2    *)
(* divides x); the congruences modulo 32 are stated with (==) and evaluated  *)
(* with rem; the descent is by WF_INT_MEASURE_2 on abs(x * y); in the case   *)
(* of even s the divisibility of 2 t^2 + d and 2 t^2 - d by 4 is obtained    *)
(* from parities (d = 2 d1 with d1 odd). The facts on the primes 2 and 3 are *)
(* INT_PRIME_COPRIME_EQ of Library/integer.ml at 2 and 3, and coprime        *)
(* factors of a power come from INT_COPRIME_POW_ABS there.                   *)
(* Priority: int.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;

prioritize_real();;
prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* The primes 2 and 3 in the integers, and residues.                         *)
(* ------------------------------------------------------------------------- *)

let PBEAL_D334_COPRIME_2 = prove
 (`!x:int. coprime(&2,x) <=> ~(&2 divides x)`,
  SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME_2]);;

let PBEAL_D334_COPRIME_3 = prove
 (`!x:int. coprime(&3,x) <=> ~(&3 divides x)`,
  SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME; PRIME_CONV `prime 3`]);;

let PBEAL_D334_NOT_BOTH_EVEN = prove
 (`!(x:int) (y:int). coprime(x,y) ==> ~(&2 divides x /\ &2 divides y)`,
  MESON_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME_2; INTEGER_RULE
   `!d x y:int. coprime(x,y) /\ d divides x ==> coprime(d,y)`]);;

let PBEAL_D334_NOT_2_DIVIDES_243 = prove
 (`~((&2:int) divides &243)`,
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV);;

(* Every remainder modulo a positive number is a natural number below it,    *)
(* so that statements on residues can be checked case by case.               *)

let PBEAL_D334_REM_NUM = prove
 (`!(x:int) (m:num). ~(m = 0) ==> ?n. n < m /\ x rem &m = &n`,
  ASM_SMT_TAC[INT_OF_NUM_EXISTS]);;

let PBEAL_D334_SQUARE_MOD32 = prove
 (`!w:int. w pow 2 rem &32 = &0 \/ w pow 2 rem &32 = &1 \/
           w pow 2 rem &32 = &4 \/ w pow 2 rem &32 = &9 \/
           w pow 2 rem &32 = &16 \/ w pow 2 rem &32 = &17 \/
           w pow 2 rem &32 = &25`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  MP_TAC(SPECL [`w:int`; `32`] PBEAL_D334_REM_NUM) THEN
  REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC INT_REDUCE_CONV);;

let PBEAL_D334_SQUARE_MOD8 = prove
 (`!w:int. w pow 2 rem &8 = &0 \/ w pow 2 rem &8 = &1 \/
           w pow 2 rem &8 = &4`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  MP_TAC(SPECL [`w:int`; `8`] PBEAL_D334_REM_NUM) THEN
  REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC INT_REDUCE_CONV);;

let PBEAL_D334_SQUARE_MOD3 = prove
 (`!w:int. w pow 2 rem &3 = &0 \/ w pow 2 rem &3 = &1`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  MP_TAC(SPECL [`w:int`; `3`] PBEAL_D334_REM_NUM) THEN
  REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC INT_REDUCE_CONV);;

(* An integer that is 1 modulo 3 is not minus a square, nor minus four times *)
(* a square (u stands for a square or a fourth or eighth power).             *)

let PBEAL_D334_SIGN_MOD3 = prove
 (`!(x:int) (u:int).
        x rem &3 = &1 /\ (u rem &3 = &0 \/ u rem &3 = &1)
        ==> ~(x = --u) /\ ~(x = --(&4 * u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `\z:int. z rem &3`) THEN
  REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM INT_NEG_REM] THEN
  ONCE_REWRITE_TAC[GSYM INT_MUL_REM] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let PBEAL_D334_ODD_CASES = prove
 (`!x:int. ~(&2 divides x)
           ==> ?j. x = &4 * j + &1 \/ x = &4 * j + &3`,
  GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `x div &4` THEN
  MP_TAC(SPECL [`x:int`; `&4:int`] INT_DIVISION) THEN
  CONV_TAC INT_REDUCE_CONV THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o MATCH_MP (INT_ARITH
   `&0 <= r /\ r < &4 ==> r = &0 \/ r = &1 \/ r = &2 \/ r = &3`))) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  TRY(DISCH_THEN(fun th -> MP_TAC th THEN INT_ARITH_TAC) THEN NO_TAC) THEN
  DISCH_TAC THEN UNDISCH_TAC `~(&2 divides x)` THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN REWRITE_TAC[int_divides] THENL
   [EXISTS_TAC `&2 * x div &4`; EXISTS_TAC `&2 * x div &4 + &1`] THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

(* The eighth power of an odd integer is 1 modulo 32.                        *)

let PBEAL_D334_ODD_EIGHTH = prove
 (`!x:int. ~(&2 divides x) ==> (x pow 8 == &1) (mod &32)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP PBEAL_D334_ODD_CASES) THEN
  DISCH_THEN(X_CHOOSE_THEN `j:int` (DISJ_CASES_THEN SUBST1_TAC)) THEN
  SPEC_TAC(`j:int`,`j:int`) THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Coprime integers whose product is plus or minus an eighth power are plus  *)
(* or minus eighth powers (from INT_COPRIME_POW_ABS).                        *)
(* ------------------------------------------------------------------------- *)

let PBEAL_D334_EIGHTH_SPLIT = prove
 (`!(x:int) (b:int) (t:int).
        coprime(x,b) /\ (x * b = t pow 8 \/ x * b = --(t pow 8))
        ==> (?s. x = s pow 8 \/ x = --(s pow 8)) /\
            (?v. b = v pow 8 \/ b = --(v pow 8))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [MP_TAC(SPECL [`8`; `x:int`; `b:int`; `t:int`] INT_COPRIME_POW_ABS);
    MP_TAC(SPECL [`8`; `--x:int`; `b:int`; `t:int`]
      INT_COPRIME_POW_ABS)] THEN
  ASM_SMT_TAC[INT_COPRIME_LNEG]);;

(* ------------------------------------------------------------------------- *)
(* Shapes: x is, up to sign, 4^k c t^8.                                      *)
(* ------------------------------------------------------------------------- *)

let pbeal_d334_shape = new_definition
 `pbeal_d334_shape (c:int) (x:int) <=>
    ?(k:num) (t:int). x = &4 pow k * (c * t pow 8) \/
                      x = --(&4 pow k * (c * t pow 8))`;;

let PBEAL_D334_SHAPE_DIVIDES = prove
 (`!(c:int) (x:int). pbeal_d334_shape c x ==> c divides x`,
  REWRITE_TAC[pbeal_d334_shape] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC INTEGER_RULE);;

let PBEAL_D334_SHAPE_NEG = prove
 (`!(c:int) (x:int). pbeal_d334_shape c (--x) <=> pbeal_d334_shape c x`,
  ASM_SMT_TAC[pbeal_d334_shape]);;

(* If 4 x has the shape for 243, so has x.                                   *)

let PBEAL_D334_SHAPE_DIV4 = prove
 (`!x:int. pbeal_d334_shape (&243) (&4 * x) ==> pbeal_d334_shape (&243) x`,
  GEN_TAC THEN REWRITE_TAC[pbeal_d334_shape; LEFT_IMP_EXISTS_THM] THEN
  INDUCT_TAC THEN X_GEN_TAC `t:int` THENL
   [REWRITE_TAC[INT_POW; INT_MUL_LID] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(&2:int) divides t` MP_TAC THENL
     [SUBGOAL_THEN `(&2:int) divides (&243 * t pow 8)` MP_TAC THENL
       [REWRITE_TAC[int_divides] THEN
        FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC) THEN DISCH_TAC THENL
         [EXISTS_TAC `&2 * x:int`; EXISTS_TAC `--(&2 * x):int`] THEN
        POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
        ASM_SIMP_TAC[INT_2_DIVIDES_MUL; INT_2_DIVIDES_POW;
          PBEAL_D334_NOT_2_DIVIDES_243]];
      REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:int` SUBST_ALL_TAC)] THEN
    MAP_EVERY EXISTS_TAC [`3`; `b:int`] THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[INT_POW] THEN ASM_SMT_TAC[]]);;

(* A shape for 1 times c is a shape for c.                                   *)

let PBEAL_D334_SHAPE_MUL_CONST = prove
 (`!(c:int) (y:int). pbeal_d334_shape (&1) y ==> pbeal_d334_shape c (c * y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pbeal_d334_shape; INT_MUL_LID] THEN
  ASM_SMT_TAC[]);;

(* Coprime x and y with x odd and x y = +-4^k t^8 are shapes for 1.          *)

let PBEAL_D334_SHAPE_SPLIT_RIGHT = prove
 (`!(x:int) (y:int) (k:num) (t:int).
        coprime(x,y) /\ coprime(&2,x) /\
        (x * y = &4 pow k * t pow 8 \/ x * y = --(&4 pow k * t pow 8))
        ==> pbeal_d334_shape (&1) x /\ pbeal_d334_shape (&1) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `(&4:int) pow k divides y` MP_TAC THENL
    [MATCH_MP_TAC INT_COPRIME_DIVPROD THEN EXISTS_TAC `x:int` THEN
     CONJ_TAC THENL
      [ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
       ASM_SMT_TAC[INT_COPRIME_LPOW]];
     REWRITE_TAC[int_divides] THEN
     DISCH_THEN(X_CHOOSE_THEN `b:int` SUBST_ALL_TAC)]) THEN
  MP_TAC(SPEC_ALL PBEAL_D334_EIGHTH_SPLIT) THEN
  (ANTS_TAC THENL
    [CONJ_TAC THENL
      [UNDISCH_TAC `coprime(x:int,&4 pow k * b)` THEN
       CONV_TAC INTEGER_RULE;
       MP_TAC(SPECL [`&4:int`; `k:num`] INT_POW_EQ_0) THEN
       CONV_TAC INT_REDUCE_CONV THEN
       POP_ASSUM MP_TAC THEN CONV_TAC INT_RING];
     ALL_TAC]) THEN
  REWRITE_TAC[pbeal_d334_shape; INT_MUL_LID] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_TAC `s:int`) (X_CHOOSE_TAC `v:int`)) THEN
  (CONJ_TAC THENL
    [MAP_EVERY EXISTS_TAC [`0`; `s:int`] THEN
     ASM_REWRITE_TAC[INT_POW; INT_MUL_LID];
     ASM_SMT_TAC[]]));;

(* Coprime x and y with 3 not dividing x and x y a shape for 243: x is a     *)
(* shape for 1 and y a shape for 243.                                        *)

let PBEAL_D334_SHAPE_SPLIT = prove
 (`!(x:int) (y:int).
        coprime(x,y) /\ coprime(&3,x) /\ pbeal_d334_shape (&243) (x * y)
        ==> pbeal_d334_shape (&1) x /\ pbeal_d334_shape (&243) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&243:int) divides y` MP_TAC THENL
   [MATCH_MP_TAC INT_COPRIME_DIVPROD THEN EXISTS_TAC `x:int` THEN
    ASM_SIMP_TAC[PBEAL_D334_SHAPE_DIVIDES] THEN
    SUBST1_TAC(SYM(INT_REDUCE_CONV `(&3:int) pow 5`)) THEN
    ASM_REWRITE_TAC[INT_COPRIME_LPOW];
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:int` SUBST_ALL_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [pbeal_d334_shape]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP (INT_ARITH
   `x * &243 * b = p * &243 * t8 \/ x * &243 * b = --(p * &243 * t8)
    ==> x * b = p * t8 \/ x * b = --(p * t8)`)) THEN
  SUBGOAL_THEN `coprime(x:int,b)` ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(x:int,&243 * b)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `pbeal_d334_shape (&1) x /\ pbeal_d334_shape (&1) b`
   (fun th -> SIMP_TAC[th; PBEAL_D334_SHAPE_MUL_CONST]) THEN
  ASM_CASES_TAC `coprime(&2:int,x)` THENL
   [ASM_SIMP_TAC[PBEAL_D334_SHAPE_SPLIT_RIGHT];
    ONCE_REWRITE_TAC[CONJ_SYM] THEN
    MATCH_MP_TAC PBEAL_D334_SHAPE_SPLIT_RIGHT THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `t:int`] THEN
    SUBST1_TAC(SPECL [`b:int`; `x:int`] INT_MUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!n x b:int. coprime(x,b) /\ n divides x
                  ==> coprime(b,x) /\ coprime(n,b)`) THEN
    ASM_SMT_TAC[PBEAL_D334_COPRIME_2]]);;

(* A shape for c that 8 does not divide is +-c t^8 or +-4 c t^8, t odd.      *)

let PBEAL_D334_SHAPE_SMALL = prove
 (`!(c:int) (x:int).
        pbeal_d334_shape c x /\ ~(&8 divides x)
        ==> ?d t. ~(&2 divides t) /\ (d = &1 \/ d = &4) /\
                  (x = d * (c * t pow 8) \/ x = --(d * (c * t pow 8)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pbeal_d334_shape] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `t:int` ASSUME_TAC)) MP_TAC) THEN
  GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`(&4:int) pow k`; `t:int`]) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[DE_MORGAN_THM; int_divides] THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:int` SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `&4 pow k * c * &32 * u pow 8`;
      EXISTS_TAC `--(&4 pow k * c * &32 * u pow 8)`] THEN
    ASM_SMT_TAC[];
    ASM_CASES_TAC `k = 0` THENL [ASM_REWRITE_TAC[INT_POW]; ALL_TAC] THEN
    ASM_CASES_TAC `k = 1` THENL [ASM_REWRITE_TAC[INT_POW_1]; ALL_TAC] THEN
    DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN `?j. k = 2 + j` (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `k - 2` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `&2 * &4 pow j * c * t pow 8`;
      EXISTS_TAC `--(&2 * &4 pow j * c * t pow 8)`] THEN
    ASM_SMT_TAC[INT_POW_ADD]]);;

(* An odd shape for c is c or -c modulo 32.                                  *)

let PBEAL_D334_SHAPE_MOD32 = prove
 (`!(c:int) (x:int).
        pbeal_d334_shape c x /\ ~(&2 divides x)
        ==> (x == c) (mod &32) \/ (x == --c) (mod &32)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_D334_SHAPE_SMALL) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[INT_ARITH `&8:int = &2 * &4`; INTEGER_RULE
     `!t s x:int. (t * s) divides x ==> t divides x`];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP PBEAL_D334_ODD_EIGHTH)
    MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[INT_MUL_LID] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
     [DISJ1_TAC; DISJ2_TAC] THEN
    POP_ASSUM MP_TAC THEN
    SPEC_TAC(`(t:int) pow 8`,`u:int`) THEN
    SPEC_TAC(`&32:int`,`n:int`) THEN CONV_TAC INTEGER_RULE;
    DISCH_TAC THEN UNDISCH_TAC `~(&2 divides x)` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[int_divides] THENL
     [EXISTS_TAC `&2 * c * t pow 8`; EXISTS_TAC `--(&2 * c * t pow 8)`] THEN
    INT_ARITH_TAC]);;

(* Not both odd. The sum is 20, 14, 18 or 12 modulo 32.                      *)

let PBEAL_D334_NOT_BOTH_ODD = prove
 (`!(x:int) (y:int) (w:int).
        pbeal_d334_shape (&1) x /\ pbeal_d334_shape (&243) y /\
        x + y = w pow 2 /\
        ~(&2 divides x) /\ ~(&2 divides y)
        ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&1:int`; `x:int`] PBEAL_D334_SHAPE_MOD32) THEN
  MP_TAC(SPECL [`&243:int`; `y:int`] PBEAL_D334_SHAPE_MOD32) THEN
  MP_TAC(SPEC `w:int` PBEAL_D334_SQUARE_MOD32) THEN
  ASM_REWRITE_TAC[GSYM INT_REM_EQ] THEN
  UNDISCH_THEN `x + y:int = w pow 2` (SUBST1_TAC o SYM) THEN
  PURE_ONCE_REWRITE_TAC[GSYM INT_ADD_REM] THEN CONV_TAC INT_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

(* The sum is odd and x = t^8 or x = 4 t^8 with t odd.                       *)

let PBEAL_D334_CLASSIFY = prove
 (`!(x:int) (y:int) (w:int).
        coprime(x,y) /\ x + y = w pow 2 /\ coprime(&3,x) /\
        pbeal_d334_shape (&1) x /\ pbeal_d334_shape (&243) y
        ==> ~(&2 divides w) /\
            ?t. ~(&2 divides t) /\ (x = t pow 8 \/ x = &4 * t pow 8)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_D334_NOT_BOTH_EVEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[PBEAL_D334_NOT_BOTH_ODD; INT_2_DIVIDES_POW; INT_2_DIVIDES_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&8 divides x)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `~(&2 divides y)` ASSUME_TAC THENL
     [ASM_MESON_TAC[INT_ARITH `&8:int = &2 * &4`; INTEGER_RULE
       `!t s x:int. (t * s) divides x ==> t divides x`];
      ALL_TAC] THEN
    MP_TAC(SPECL [`&243:int`; `y:int`] PBEAL_D334_SHAPE_MOD32) THEN
    ASM_REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV THEN
    DISCH_TAC THEN MP_TAC(SPEC `w:int` PBEAL_D334_SQUARE_MOD8) THEN
    UNDISCH_THEN `x + y:int = w pow 2` (SUBST1_TAC o SYM) THEN
    PURE_ONCE_REWRITE_TAC[GSYM INT_ADD_REM] THEN
    SUBGOAL_THEN `x rem &8 = &0` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[INT_REM_EQ_0]; ALL_TAC] THEN
    MP_TAC(SPECL [`y:int`; `&8:int`; `&4:int`]
      (CONJUNCT1 INT_REM_REM_MUL)) THEN
    CONV_TAC INT_REDUCE_CONV THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `x rem &3 = &1` ASSUME_TAC THENL
   [MP_TAC(SPEC `w:int` PBEAL_D334_SQUARE_MOD3) THEN
    UNDISCH_THEN `x + y:int = w pow 2` (SUBST1_TAC o SYM) THEN
    PURE_ONCE_REWRITE_TAC[GSYM INT_ADD_REM] THEN
    SUBGOAL_THEN `y rem &3 = &0` SUBST1_TAC THENL
     [REWRITE_TAC[INT_REM_EQ_0] THEN
      ASM_MESON_TAC[PBEAL_D334_SHAPE_DIVIDES; INT_ARITH
       `&243:int = &3 * &81`; INTEGER_RULE
       `!t s x:int. (t * s) divides x ==> t divides x`];
      ALL_TAC] THEN
    ASM_SMT_TAC[INT_ADD_RID; INT_REM_REM; PBEAL_D334_COPRIME_3; INT_REM_EQ_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&1:int`; `x:int`] PBEAL_D334_SHAPE_SMALL) THEN
  ASM_REWRITE_TAC[INT_MUL_LID; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(SPECL [`x:int`; `(t:int) pow 8`] PBEAL_D334_SIGN_MOD3) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `(t:int) pow 4` PBEAL_D334_SQUARE_MOD3) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Pairs and the descent step.                                               *)
(* ------------------------------------------------------------------------- *)

let pbeal_d334_pair = new_definition
 `pbeal_d334_pair (x:int) (y:int) <=>
    ~(x * y = &0) /\ coprime(x + y,x * y) /\
    pbeal_d334_shape (&243) (x * y) /\ ?w. x + y = w pow 2`;;

let PBEAL_D334_PAIR_SWAP = prove
 (`!(x:int) (y:int). pbeal_d334_pair x y ==> pbeal_d334_pair y x`,
  ASM_SMT_TAC[pbeal_d334_pair]);;

let PBEAL_D334_PAIR_COPRIME = prove
 (`!(x:int) (y:int). pbeal_d334_pair x y ==> coprime(x,y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pbeal_d334_pair] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN CONV_TAC INTEGER_RULE);;

(* The descent step. For x = t^8: t^4 + w = 2 a, t^4 - w = 2 b and           *)
(* y = -4 a b; for x = 4 t^8: a = 2 t^4 + w, b = 2 t^4 - w and y = -a b.     *)

let PBEAL_D334_SMALLER_ORIENTED = prove
 (`!(x:int) (y:int).
        pbeal_d334_pair x y /\ coprime(&3,x)
        ==> ?a b. abs(a * b) < abs(x * y) /\ pbeal_d334_pair a b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PBEAL_D334_PAIR_COPRIME) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [pbeal_d334_pair]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `w:int`)))) THEN
  MP_TAC(SPEC_ALL PBEAL_D334_SHAPE_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_D334_CLASSIFY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `t:int`
    (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC))) THENL
   [SUBGOAL_THEN `?a b. t pow 4 + w = &2 * a /\ t pow 4 - w = &2 * b`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM int_divides; RIGHT_EXISTS_AND_THM;
        INT_2_DIVIDES_ADD; INT_2_DIVIDES_SUB;
        INT_2_DIVIDES_POW];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN
    SUBGOAL_THEN `y = --(&4 * a * b) /\ a + b = t pow 4`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`t pow 4 - w = &2 * b`; `t pow 4 + w = &2 * a`;
          `x = t pow 8`; `x + y = w pow 2`] THEN
        CONV_TAC INT_RING;
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(a * b = &0)` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`y = --(&4 * a * b)`; `~(x * y = &0)`] THEN
      CONV_TAC INT_RING;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `abs(x * y) = abs x * abs y` SUBST1_TAC THENL
       [REWRITE_TAC[INT_ABS_MUL]; ALL_TAC] THEN
      MP_TAC(SPECL [`&1:int`; `abs(x:int)`; `abs(y:int)`] INT_LE_RMUL) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[INT_ENTIRE];
        ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC [`~(a * b = &0)`; `y = --(&4 * a * b)`] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[pbeal_d334_pair] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `coprime(x:int,y)` THEN ASM_REWRITE_TAC[] THEN
      SUBST1_TAC(INT_RING `(t:int) pow 8 = t pow 4 * t pow 4`) THEN
      SPEC_TAC(`(t:int) pow 4`,`u:int`) THEN CONV_TAC INTEGER_RULE;
      ASM_SMT_TAC[PBEAL_D334_SHAPE_DIV4; PBEAL_D334_SHAPE_NEG];
      EXISTS_TAC `(t:int) pow 2` THEN ASM_SMT_TAC[]];
    MAP_EVERY EXISTS_TAC [`&2 * t pow 4 + w`; `&2 * t pow 4 - w`] THEN
    SUBGOAL_THEN `(&2 * t pow 4 + w) * (&2 * t pow 4 - w) = --y`
    ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`x = &4 * t pow 8`; `x + y = w pow 2`] THEN
      CONV_TAC INT_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(y = &0)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(x * y = &0)` THEN SIMP_TAC[INT_ENTIRE; DE_MORGAN_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ASSUME `(&2 * t pow 4 + w) * (&2 * t pow 4 - w) = --y`;
                  INT_ABS_NEG] THEN
      SUBGOAL_THEN `abs(x * y) = abs x * abs y` SUBST1_TAC THENL
       [REWRITE_TAC[INT_ABS_MUL]; ALL_TAC] THEN
      MP_TAC(SPECL [`&2:int`; `abs(x:int)`; `abs(y:int)`] INT_LE_RMUL) THEN
      ASM_SMT_TAC[INT_ENTIRE];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[pbeal_d334_pair; INT_NEG_EQ_0; PBEAL_D334_SHAPE_NEG] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `coprime(x:int,y)` THEN ASM_REWRITE_TAC[] THEN
      SUBST1_TAC(INT_RING
       `(&2 * t pow 4 + w) + (&2 * t pow 4 - w) = &4 * t pow 4`) THEN
      SUBST1_TAC(INT_RING
       `&4 * (t:int) pow 8 = (&4 * t pow 4) * t pow 4`) THEN
      SPEC_TAC(`&4 * (t:int) pow 4`,`s:int`) THEN
      SPEC_TAC(`(t:int) pow 4`,`u:int`) THEN CONV_TAC INTEGER_RULE;
      EXISTS_TAC `&2 * (t:int) pow 2` THEN CONV_TAC INT_RING]]);;

(* There is no pair. Descent on abs(x * y), after orienting the pair.        *)

let PBEAL_D334_PAIR_IMPOSSIBLE = prove
 (`!(x:int) (y:int). ~pbeal_d334_pair x y`,
  MATCH_MP_TAC WF_INT_MEASURE_2 THEN
  EXISTS_TAC `\(x:int) (y:int). abs(x * y)` THEN
  REWRITE_TAC[INT_ABS_POS] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?a b. abs(a * b) < abs(x * y) /\ pbeal_d334_pair a b`
  MP_TAC THENL
   [ASM_CASES_TAC `coprime(&3:int,x)` THENL
     [MATCH_MP_TAC PBEAL_D334_SMALLER_ORIENTED THEN ASM_REWRITE_TAC[];
      SUBST1_TAC(SPEC_ALL INT_MUL_SYM) THEN
      MATCH_MP_TAC PBEAL_D334_SMALLER_ORIENTED THEN
      ASM_SIMP_TAC[PBEAL_D334_PAIR_SWAP] THEN
      MATCH_MP_TAC(INTEGER_RULE
       `!n x y:int. coprime(x,y) /\ n divides x ==> coprime(n,y)`) THEN
      ASM_SMT_TAC[PBEAL_D334_PAIR_COPRIME; PBEAL_D334_COPRIME_3]];
    REWRITE_TAC[NOT_EXISTS_THM] THEN ASM_MESON_TAC[]]);;

(* The equation d^2 + 243 s^8 = 4 t^4 has no solution with s nonzero and t   *)
(* coprime to 243 s^8.                                                       *)

let PBEAL_D334_NO_SECOND = prove
 (`!(t:int) (s:int) (d:int).
        ~(s = &0) /\ coprime(t,&243 * s pow 8) /\
        d pow 2 + &243 * s pow 8 = &4 * t pow 4
        ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&243 * s pow 8 = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_ENTIRE; INT_POW_EQ_0] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `pbeal_d334_shape (&243) (&243 * s pow 8)` ASSUME_TAC THENL
   [REWRITE_TAC[pbeal_d334_shape] THEN MAP_EVERY EXISTS_TAC [`0`; `s:int`] THEN
    REWRITE_TAC[INT_POW; INT_MUL_LID];
    ALL_TAC] THEN
  ASM_CASES_TAC `&2 divides s` THENL
   [SUBGOAL_THEN `~(&2 divides t)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`t:int`; `&243 * s pow 8`] PBEAL_D334_NOT_BOTH_EVEN) THEN
      ASM_REWRITE_TAC[INT_2_DIVIDES_MUL; INT_2_DIVIDES_POW; ARITH_EQ];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `s1:int` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [int_divides]) THEN
    SUBGOAL_THEN `&2 divides d` MP_TAC THENL
     [SUBGOAL_THEN `&2 divides d pow 2` MP_TAC THENL
       [REWRITE_TAC[int_divides] THEN
        EXISTS_TAC `&2 * t pow 4 - &243 * &128 * s1 pow 8` THEN
        ASM_SMT_TAC[];
        SIMP_TAC[INT_2_DIVIDES_POW]];
      REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `d1:int` SUBST_ALL_TAC)] THEN
    SUBGOAL_THEN `~(&2 divides d1)` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `t pow 4 = d1 pow 2 + &2 * (&243 * &32 * s1 pow 8)`
       (MP_TAC o AP_TERM `\z:int. &2 divides z`) THENL
       [ASM_SMT_TAC[];
        ASM_SIMP_TAC[INT_2_DIVIDES_ADD; INT_2_DIVIDES_POW; INT_2_DIVIDES_MUL;
          INT_DIVIDES_REFL; ARITH_EQ]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?x1 y1. t pow 2 + d1 = &2 * x1 /\ t pow 2 - d1 = &2 * y1`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM int_divides; RIGHT_EXISTS_AND_THM;
        INT_2_DIVIDES_ADD; INT_2_DIVIDES_SUB;
        INT_2_DIVIDES_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `x1 + y1 = t pow 2 /\ &243 * (&2 * s1) pow 8 = &4 * &4 * x1 * y1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[];
        MAP_EVERY UNDISCH_TAC
         [`t pow 2 - d1 = &2 * y1`; `t pow 2 + d1 = &2 * x1`;
          `(&2 * d1) pow 2 + &243 * (&2 * s1) pow 8 = &4 * t pow 4`] THEN
        CONV_TAC INT_RING];
      ALL_TAC] THEN
    MP_TAC(SPECL [`x1:int`; `y1:int`] PBEAL_D334_PAIR_IMPOSSIBLE) THEN
    ASM_REWRITE_TAC[pbeal_d334_pair] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      UNDISCH_TAC `coprime(t:int,&243 * (&2 * s1) pow 8)` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
      ASM_SMT_TAC[PBEAL_D334_SHAPE_DIV4];
      EXISTS_TAC `t:int` THEN REFL_TAC];
    MP_TAC(SPECL [`&2 * t pow 2 + d`; `&2 * t pow 2 - d`]
      PBEAL_D334_PAIR_IMPOSSIBLE) THEN
    REWRITE_TAC[pbeal_d334_pair] THEN
    SUBGOAL_THEN
     `(&2 * t pow 2 + d) * (&2 * t pow 2 - d) = &243 * s pow 8`
    SUBST1_TAC THENL
     [UNDISCH_TAC `d pow 2 + &243 * s pow 8 = &4 * t pow 4` THEN
      CONV_TAC INT_RING;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!c t n a:int. coprime(t,n) /\ coprime(c,n) /\
                      a = (c * c) * t pow 2
                      ==> coprime(a,n)`) THEN
      MAP_EVERY EXISTS_TAC [`&2:int`; `t:int`] THEN
      ASM_REWRITE_TAC[PBEAL_D334_COPRIME_2; INT_2_DIVIDES_MUL;
                      INT_2_DIVIDES_POW; PBEAL_D334_NOT_2_DIVIDES_243] THEN
      INT_ARITH_TAC;
      EXISTS_TAC `&2 * t:int` THEN CONV_TAC INT_RING]]);;
