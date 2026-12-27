(* ========================================================================= *)
(* Two fourth powers and a cube: x^4 - y^4 = z^3 has no primitive solution.  *)
(*                                                                           *)
(* For nonzero integers x, y, z with coprime(x,y), x^4 - y^4 = z^3 is        *)
(* impossible (PBEAL_FOURTH_MINUS_CUBE).                                     *)
(*                                                                           *)
(* The proof uses the descent on cubes in arithmetic progression of          *)
(* Beal/pbeal_progression.ml (PBEAL_AP_DESCENT) and FLT3_INT of              *)
(* Baker/flt3.ml.                                                            *)
(*                                                                           *)
(* Proof. x^4 - y^4 = (x + y) (x - y) (x^2 + y^2). If x + y is odd the three *)
(* factors are pairwise coprime, hence cubes a^3, b^3, c^3                   *)
(* (PBEAL_FMC_EXTRACT with k = 2, from (x + y)^2 + (x - y)^2 =               *)
(* 2 (x^2 + y^2)), and (a^2)^3 + (b^2)^3 = 2 c^3 with a, b odd and coprime:  *)
(* a^2 + b^2 = 2 h with h odd and not divisible by 3                         *)
(* (PBEAL_FMC_SQUARES_HALF), and a^2 = b^2 would give x y = 0; this is       *)
(* excluded by PBEAL_AP_DESCENT (PBEAL_FMC_OPPOSITE). If x + y is even then  *)
(* x = u + v, y = u - v with coprime u, v, z = 2 t and                       *)
(* u v (u^2 + v^2) = t^3, so u = a^3, v = b^3, u^2 + v^2 = c^3               *)
(* (PBEAL_FMC_EXTRACT with k = 1) and (a^2)^3 + (b^2)^3 = c^3; by FLT3_INT   *)
(* a b c = 0, hence t = 0 and z = 0.                                         *)
(*                                                                           *)
(* Main results: PBEAL_FOURTH_MINUS_CUBE; helper names with prefix           *)
(* PBEAL_FMC.                                                                *)
(*                                                                           *)
(* The small congruences are proved by explicit division with remainder by   *)
(* 2 and 3.                                                                  *)
(*                                                                           *)
(* Priority: int for the lemmas; real, num for PBEAL_FOURTH_MINUS_CUBE and   *)
(* at the end of the file.                                                   *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;
needs "Beal/pbeal_progression.ml";;

prioritize_real();;
prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Coprime u, v and w with u^2 + v^2 = k w and u v w a cube: all three are   *)
(* cubes.                                                                    *)
(* ------------------------------------------------------------------------- *)

let PBEAL_FMC_EXTRACT = prove
 (`!u v w k z:int.
        coprime(u,v) /\ u pow 2 + v pow 2 = k * w /\ u * v * w = z pow 3
        ==> ?a b c. u = a pow 3 /\ v = b pow 3 /\ w = c pow 3 /\
                    coprime(a,b) /\
                    (a pow 2) pow 3 + (b pow 2) pow 3 = k * c pow 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`u * v:int`; `w:int`; `z:int`] PBEAL_AP_INT_COPRIME_CUBE) THEN
  ASM_REWRITE_TAC[GSYM INT_MUL_ASSOC] THEN ANTS_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(u:int) pow 2 + v pow 2 = k * w`; `coprime(u:int,v)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `c:int`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`u:int`; `v:int`; `m:int`] PBEAL_AP_INT_COPRIME_CUBE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
    (CONJUNCTS_THEN SUBST_ALL_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `c:int`] THEN
  ASM_SMT_TAC[INT_COPRIME_POW2]);;

(* ------------------------------------------------------------------------- *)
(* Squares of coprime odd integers: a^2 + b^2 is not divisible by 3 and is   *)
(* twice an odd integer.                                                     *)
(* ------------------------------------------------------------------------- *)

let PBEAL_FMC_SUM_SQUARES_MOD3 = prove
 (`!a b:int. coprime(a,b) ==> ~(&3 divides (a pow 2 + b pow 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(CONJUNCT2(CONJUNCT2 PBEAL_AP_INT_NOT_DIVIDES_SMALL)) THEN
  REWRITE_TAC[INT_ARITH `&2:int = &1 + &1`] THEN
  MP_TAC(SPEC `a:int` PBEAL_AP_INT_SQUARE_MOD3) THEN
  MP_TAC(SPEC `b:int` PBEAL_AP_INT_SQUARE_MOD3) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN SPEC_TAC(`&3:int`,`t:int`) THEN
  CONV_TAC INTEGER_RULE);;

let PBEAL_FMC_SQUARES_HALF = prove
 (`!a b:int.
        ~(&2 divides a) /\ ~(&2 divides b) /\ coprime(a,b)
        ==> ?h. a pow 2 + b pow 2 = &2 * h /\
                ~(&2 divides h) /\ ~(&3 divides h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_TAC `i:int` o MATCH_MP PBEAL_AP_INT_ODD_CASES)
   (CONJUNCTS_THEN2
     (X_CHOOSE_TAC `j:int` o MATCH_MP PBEAL_AP_INT_ODD_CASES)
     (MP_TAC o MATCH_MP PBEAL_FMC_SUM_SQUARES_MOD3))) THEN
  SUBGOAL_THEN
   `(a:int) pow 2 + b pow 2 =
    &2 * (&2 * (i pow 2 + i + j pow 2 + j) + &1)`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "n3") THEN
  EXISTS_TAC `&2 * (i pow 2 + i + j pow 2 + j) + &1:int` THEN
  REWRITE_TAC[INT_2_DIVIDES_ADD; INT_2_DIVIDES_MUL; INT_DIVIDES_REFL;
              PBEAL_AP_INT_NOT_DIVIDES_SMALL] THEN
  USE_THEN "n3" MP_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN
  SPEC_TAC(`&3:int`,`t:int`) THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* x + y odd.                                                                *)
(* ------------------------------------------------------------------------- *)

let PBEAL_FMC_OPPOSITE = prove
 (`!x y z:int.
        ~(x = &0) /\ ~(y = &0) /\ coprime(x,y) /\ ~(&2 divides (x + y))
        ==> ~(x pow 4 - y pow 4 = z pow 3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x + y:int`; `x - y:int`; `(x:int) pow 2 + y pow 2`;
                `&2:int`; `z:int`] PBEAL_FMC_EXTRACT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!X Y u v t:int.
          X + Y = t * u /\ X - Y = t * v /\ coprime(X,t) /\ coprime(u,v)
          ==> coprime(X,Y)`) THEN
      MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `&2:int`] THEN
      ASM_SIMP_TAC[PBEAL_AP_INT_ODD_COPRIME] THEN INT_ARITH_TAC;
      CONV_TAC INT_RING;
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC INT_RING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
    (X_CHOOSE_THEN `c:int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `~((&2:int) divides a) /\ ~((&2:int) divides b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_2_DIVIDES_SUB; INT_2_DIVIDES_ADD; INT_2_DIVIDES_POW];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL PBEAL_FMC_SQUARES_HALF) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`h:int`; `(a:int) pow 2`; `(b:int) pow 2`; `c:int`]
    PBEAL_AP_DESCENT) THEN
  REWRITE_TAC[NOT_IMP] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `x * y:int = &0` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(a:int) pow 2 = b pow 2`; `x + y:int = a pow 3`;
        `x - y:int = b pow 3`] THEN
      CONV_TAC INT_RING;
      ASM_REWRITE_TAC[INT_ENTIRE]];
    UNDISCH_TAC `coprime(a:int,b)` THEN CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;
prioritize_num();;

let PBEAL_FOURTH_MINUS_CUBE = prove
 (`!(x:int) (y:int) (z:int).
        ~(x = &0) /\ ~(y = &0) /\ ~(z = &0) /\ coprime(x,y)
        ==> ~(x pow 4 - y pow 4 = z pow 3)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(&2:int) divides (x + y)` THENL
   [ALL_TAC;
    MP_TAC(SPEC_ALL PBEAL_FMC_OPPOSITE) THEN
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `u:int` o GEN_REWRITE_RULE I [int_divides]) THEN
  ABBREV_TAC `v:int = u - y` THEN
  SUBGOAL_THEN `x:int = u + v /\ y = u - v`
   (CONJUNCTS_THEN SUBST_ALL_TAC)
  THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(u:int,v)` ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(u + v:int,u - v)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&2:int) divides z` MP_TAC THENL
   [ASM_SMT_TAC[INT_2_DIVIDES_POW; INT_2_DIVIDES_SUB; INT_2_DIVIDES_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int` SUBST_ALL_TAC) THEN
  MP_TAC(SPECL [`u:int`; `v:int`; `(u:int) pow 2 + v pow 2`; `&1:int`; `t:int`]
    PBEAL_FMC_EXTRACT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
    (X_CHOOSE_THEN `c:int` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`(a:int) pow 2`; `(b:int) pow 2`; `c:int`] FLT3_INT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(t:int) pow 3 = &0` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(a:int) pow 2 * b pow 2 * c = &0`;
      `(u + v:int) pow 4 - (u - v) pow 4 = (&2 * t) pow 3`;
      `u:int = a pow 3`; `v:int = b pow 3`;
      `(u:int) pow 2 + v pow 2 = c pow 3`] THEN
    CONV_TAC INT_RING;
    ASM_SMT_TAC[INT_POW_EQ_0]]);;
