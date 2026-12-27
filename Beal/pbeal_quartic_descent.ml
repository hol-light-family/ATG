(* ========================================================================= *)
(* The descent for u^4 - 3 v^4 = w^2 over the integers.                      *)
(*                                                                           *)
(* There are no integers u, v > 0, w with u coprime to 3 and to v and        *)
(* u^4 - 3 v^4 = w^2 (PBEAL_QUARTIC_DESCENT). Used for x^4 + y^4 = z^3 in    *)
(* Beal/pbeal_fourth_plus_cube.ml.                                           *)
(*                                                                           *)
(* The argument: v is even, v = 2 z; (u^2 + w)/2 and (u^2 - w)/2 are         *)
(* coprime with product 12 z^4 and sum u^2, which forces them to be p^4 and  *)
(* 12 q^4, so u^2 = p^4 + 12 q^4; then (u + p^2)/2 and (u - p^2)/2 are       *)
(* coprime with product 3 q^4, so they are r^4 and 3 s^4 with                *)
(* r^4 - 3 s^4 = +-p^2 (the sign is + modulo 3) and r < u.                   *)
(*                                                                           *)
(* Main results: PBEAL_QUARTIC_DESCENT; PBEAL_QD_COPRIME_POW_ABS and         *)
(* PBEAL_QD_EXTRACT_POW (coprime integer factors of an n-th power are n-th   *)
(* powers up to sign, with nonnegative roots, exactly for positive factors:  *)
(* from INT_COPRIME_POW_ABS of Library/integer.ml; exactly for odd n:        *)
(* INT_COPRIME_POW_ODD of Library/integer.ml);                               *)
(* PBEAL_QD_SUM_SQ3 (3 divides a^2 + w^2 only if 3 divides a);               *)
(* PBEAL_QD_ODD_SQ8, PBEAL_QD_ODD_FOURTH8 (odd squares and fourth powers are *)
(* 1 modulo 8); PBEAL_QD_DIVIDES_CONV (decides m divides n for integer       *)
(* numerals).                                                                *)
(*                                                                           *)
(* Proofs: residues are handled by explicit quotients (x = 2 k + 1,          *)
(* x^2 = 8 m + 1, ...) and a final divisibility between numerals; in         *)
(* PBEAL_QD_HALVES the hypothesis on p is that p divides a product only if   *)
(* it divides a factor; PBEAL_QD_V_EVEN (v is even) needs no coprimality     *)
(* hypothesis; the descent is an induction on a bound for u                  *)
(* (PBEAL_QD_DESCENT_BOUNDED).                                               *)
(* Priority: int (num is restored at the end of the file).                   *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;

prioritize_real();;
prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Divisibility between integer numerals, by evaluation of the remainder.    *)
(* ------------------------------------------------------------------------- *)

let PBEAL_QD_DIVIDES_CONV : conv =
  fun tm ->
    match tm with
      Comb(Comb(Const("int_divides",_),m),n)
        when is_intconst m && is_intconst n ->
          (GEN_REWRITE_CONV I [GSYM INT_REM_EQ_0] THENC INT_REDUCE_CONV) tm
    | _ -> failwith "PBEAL_QD_DIVIDES_CONV";;

let PBEAL_QD_DIVIDES_TAC : tactic =
  CONV_TAC(ONCE_DEPTH_CONV PBEAL_QD_DIVIDES_CONV) THEN REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* Odd numbers; odd squares and fourth powers modulo 8.                      *)
(* ------------------------------------------------------------------------- *)

let PBEAL_QD_ODD = prove
 (`!x:int. ~(&2 divides x) ==> ?k. x = &2 * k + &1`,
  ASM_SMT_TAC[INT_REM_2_DIVIDES]);;

let PBEAL_QD_ODD_SQ8 = prove
 (`!x:int. ~(&2 divides x) ==> ?m. x pow 2 = &8 * m + &1`,
  GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST1_TAC o
    MATCH_MP PBEAL_QD_ODD) THEN
  ASM_CASES_TAC `(&2:int) divides k` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `j:int` SUBST1_TAC o
      GEN_REWRITE_RULE I [int_divides]) THEN
    EXISTS_TAC `&2 * j pow 2 + j` THEN CONV_TAC INT_RING;
    FIRST_X_ASSUM(X_CHOOSE_THEN `j:int` SUBST1_TAC o
      MATCH_MP PBEAL_QD_ODD) THEN
    EXISTS_TAC `&2 * j pow 2 + &3 * j + &1` THEN CONV_TAC INT_RING]);;

let PBEAL_QD_ODD_FOURTH8 = prove
 (`!x:int. ~(&2 divides x) ==> ?m. x pow 4 = &8 * m + &1`,
  GEN_TAC THEN DISCH_THEN(X_CHOOSE_TAC `m:int` o
    MATCH_MP PBEAL_QD_ODD_SQ8) THEN
  EXISTS_TAC `&8 * m pow 2 + &2 * m` THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The prime 3: residues, coprimality, squares modulo 3.                     *)
(* ------------------------------------------------------------------------- *)

let PBEAL_QD_MOD3_CASES = prove
 (`!a:int. ?k. a = &3 * k \/ a = &3 * k + &1 \/ a = &3 * k + &2`,
  GEN_TAC THEN EXISTS_TAC `a div &3` THEN
  ASM_SMT_TAC[]);;

let PBEAL_QD_PRIME3 = prove
 (`!m n:int. &3 divides m * n <=> &3 divides m \/ &3 divides n`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC PRIME_INT_DIVPROD_EQ THEN
  CONV_TAC PRIME_CONV);;

let PBEAL_QD_COPRIME3 = prove
 (`!a:int. coprime(a,&3) <=> ~(&3 divides a)`,
  MESON_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME; PRIME_CONV `prime 3`;
            INT_COPRIME_SYM]);;

let PBEAL_QD_SQ3 = prove
 (`!a:int. ~(&3 divides a) ==> ?m. a pow 2 = &3 * m + &1`,
  GEN_TAC THEN
  X_CHOOSE_THEN `k:int` STRIP_ASSUME_TAC
   (SPEC `a:int` PBEAL_QD_MOD3_CASES) THEN
  ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN CONV_TAC INTEGER_RULE;
    DISCH_TAC THEN EXISTS_TAC `&3 * k pow 2 + &2 * k` THEN CONV_TAC INT_RING;
    DISCH_TAC THEN EXISTS_TAC `&3 * k pow 2 + &4 * k + &1` THEN
    CONV_TAC INT_RING]);;

let PBEAL_QD_SUM_SQ3 = prove
 (`!a w:int. &3 divides (a pow 2 + w pow 2) ==> &3 divides a`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `(&3:int) divides a` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP PBEAL_QD_SQ3) THEN
  MATCH_MP_TAC(SPEC `(&3:int) divides (&1 + &1)`
   (TAUT `!q. (p ==> r ==> q) /\ ~q ==> p ==> ~r`)) THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `w:int` PBEAL_QD_SQ3) THEN
    ASM_CASES_TAC `(&3:int) divides w` THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN SPEC_TAC(`&3:int`,`t:int`) THEN
    CONV_TAC INTEGER_RULE;
    CONV_TAC INT_REDUCE_CONV THEN PBEAL_QD_DIVIDES_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Coprime factors of an n-th power are n-th powers (up to sign), with       *)
(* nonnegative roots: INT_COPRIME_POW_ABS of Library/integer.ml applied to   *)
(* the absolute values of the roots. (For odd n see INT_COPRIME_POW_ODD      *)
(* there.)                                                                   *)
(* ------------------------------------------------------------------------- *)

let PBEAL_QD_COPRIME_POW_ABS = prove
 (`!n a b c:int.
        coprime(a,b) /\ a * b = c pow n
        ==> ?r s. &0 <= r /\ &0 <= s /\ abs a = r pow n /\ abs b = s pow n`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP INT_COPRIME_POW_ABS) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`abs r:int`; `abs s:int`] THEN
  ASM_SMT_TAC[INT_ABS_POS; INT_ABS_POW; INT_ABS_ABS]);;

let PBEAL_QD_EXTRACT_POW = prove
 (`!n a b z:int.
        ~(n = 0) /\ &0 < a /\ &0 < b /\ coprime(a,b) /\ a * b = z pow n
        ==> ?p q. &0 < p /\ &0 < q /\ a = p pow n /\ b = q pow n`,
  ASM_SMT_TAC[PBEAL_QD_COPRIME_POW_ABS; INT_POW_ZERO]);;

let PBEAL_QD_EXTRACT_SCALED = prove
 (`!a b k l z:int.
        &0 < a /\ &0 < b /\ coprime(a,b) /\ &0 < k /\ &0 < l /\
        k divides a /\ l divides b /\ a * b = k * l * z pow 4
        ==> ?p q. &0 < p /\ &0 < q /\ a = k * p pow 4 /\ b = l * q pow 4`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b1:int` SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a1:int` SUBST_ALL_TAC) THEN
  MP_TAC(SPECL [`4`; `a1:int`; `b1:int`; `z:int`] PBEAL_QD_EXTRACT_POW) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ARITH_EQ] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[INT_MUL_POS_LT];
      ASM_SMT_TAC[INT_MUL_POS_LT];
      UNDISCH_TAC `coprime(k * a1:int,l * b1)` THEN CONV_TAC INTEGER_RULE;
      MATCH_MP_TAC(INT_RING
       `!k l:int. ~(k = &0) /\ ~(l = &0) /\ (k * a) * (l * b) = k * l * c
                  ==> a * b = c`) THEN
      ASM_SMT_TAC[]];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Splitting x^2 - y^2 = 4 z into the two halves (x + y)/2 and (x - y)/2.    *)
(* ------------------------------------------------------------------------- *)

let PBEAL_QD_HALVES = prove
 (`!x y z p:int.
        &0 < x /\ &0 < z /\ coprime(x,z) /\ x pow 2 - y pow 2 = &4 * z /\
        (!m n:int. p divides m * n ==> p divides m \/ p divides n) /\
        p divides z
        ==> ?a b. &0 < a /\ &0 < b /\ coprime(a,b) /\ a * b = z /\
                  p divides b /\ x = a + b /\ (y = a - b \/ --y = a - b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&2:int) divides (x + y)` MP_TAC THENL
   [SUBGOAL_THEN `(&2:int) divides (x pow 2 - y pow 2)` MP_TAC THENL
     [ASM_REWRITE_TAC[int_divides] THEN EXISTS_TAC `&2 * z:int` THEN
      INT_ARITH_TAC;
      REWRITE_TAC[INT_2_DIVIDES_SUB; INT_2_DIVIDES_ADD; INT_2_DIVIDES_POW;
                  ARITH_EQ]];
    GEN_REWRITE_TAC LAND_CONV [int_divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:int`)] THEN
  ABBREV_TAC `b:int = x - a` THEN
  SUBGOAL_THEN `x:int = a + b /\ y:int = a - b` STRIP_ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `a * b:int = z` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:int) pow 2 - y pow 2 = &4 * z` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < a /\ &0 < b` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_MUL_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(a:int,b)` ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(x:int,z)` THEN
    UNDISCH_THEN `a * b:int = z` (SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:int`; `b:int`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`b:int`; `a:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `coprime(a:int,b)` THEN CONV_TAC INTEGER_RULE;
      ASM_INT_ARITH_TAC;
      INT_ARITH_TAC;
      INT_ARITH_TAC];
    MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* In a b = 12 z^4 with a + b a square, a, b coprime and b even, 12 | b.     *)
(* ------------------------------------------------------------------------- *)

let PBEAL_QD_FIRST_ORIENTATION = prove
 (`!a b z u:int.
        &0 < a /\ &0 < b /\ coprime(a,b) /\ a * b = &12 * z pow 4 /\
        &2 divides b /\ u pow 2 = a + b
        ==> &12 divides b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((&2:int) divides a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME_2; INTEGER_RULE
     `!d a b:int. coprime(a,b) /\ d divides b ==> coprime(d,a)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `?e:int. b = &4 * e` (X_CHOOSE_TAC `e:int`) THENL
   [UNDISCH_TAC `(&2:int) divides b` THEN
    GEN_REWRITE_TAC LAND_CONV [int_divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `c:int`) THEN
    SUBGOAL_THEN `(&2:int) divides a * c` MP_TAC THENL
     [REWRITE_TAC[int_divides] THEN EXISTS_TAC `&3 * z pow 4` THEN
      ASM_SMT_TAC[];
      ASM_REWRITE_TAC[INT_2_DIVIDES_MUL; int_divides] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&3:int) divides a \/ (&3:int) divides b` MP_TAC THENL
   [REWRITE_TAC[GSYM PBEAL_QD_PRIME3] THEN
    UNDISCH_THEN `a * b = &12 * z pow 4` SUBST1_TAC THEN
    REWRITE_TAC[int_divides] THEN EXISTS_TAC `&4 * z pow 4` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `(&3:int) divides b` THEN
    ASM_REWRITE_TAC[PBEAL_QD_PRIME3] THEN
    CONV_TAC(ONCE_DEPTH_CONV PBEAL_QD_DIVIDES_CONV) THEN
    REWRITE_TAC[int_divides] THEN
    ASM_SMT_TAC[]] THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `&3:int`; `&4:int`; `z:int`]
        PBEAL_QD_EXTRACT_SCALED) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[int_divides];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~((&2:int) divides p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_2_DIVIDES_MUL; INT_2_DIVIDES_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((&2:int) divides u)` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_2_DIVIDES_POW; INT_2_DIVIDES_ADD];
    ALL_TAC] THEN
  X_CHOOSE_TAC `m:int` (MATCH_MP PBEAL_QD_ODD_FOURTH8
    (ASSUME `~((&2:int) divides p)`)) THEN
  X_CHOOSE_TAC `n:int` (MATCH_MP PBEAL_QD_ODD_SQ8
    (ASSUME `~((&2:int) divides u)`)) THEN
  SUBGOAL_THEN `(&4:int) divides &2` MP_TAC THENL
   [REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `&2 * n - &6 * m - (q:int) pow 4` THEN
    ASM_SMT_TAC[];
    PBEAL_QD_DIVIDES_TAC]);;

(* ------------------------------------------------------------------------- *)
(* In u^4 - 3 v^4 = w^2 the number v is even (modulo 8).                     *)
(* ------------------------------------------------------------------------- *)

let PBEAL_QD_V_EVEN = prove
 (`!u v w:int. u pow 4 - &3 * v pow 4 = w pow 2 ==> &2 divides v`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(&2:int) divides v` THEN ASM_REWRITE_TAC[] THEN
  X_CHOOSE_TAC `n:int` (MATCH_MP PBEAL_QD_ODD_FOURTH8
    (ASSUME `~((&2:int) divides v)`)) THEN
  SUBGOAL_THEN `(&2:int) divides w <=> ~(&2 divides u)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(&2:int) divides w <=> &2 divides (w pow 2)` SUBST1_TAC THENL
     [REWRITE_TAC[INT_2_DIVIDES_POW; ARITH_EQ]; ALL_TAC] THEN
    UNDISCH_THEN `(u:int) pow 4 - &3 * v pow 4 = w pow 2`
     (SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[INT_2_DIVIDES_SUB; INT_2_DIVIDES_MUL; INT_2_DIVIDES_POW;
                    ARITH_EQ] THEN
    PBEAL_QD_DIVIDES_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `(&2:int) divides u` THENL
   [SUBGOAL_THEN `~((&2:int) divides w)`
     (X_CHOOSE_TAC `m:int` o MATCH_MP PBEAL_QD_ODD_SQ8)
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(&2:int) divides u` THEN
    GEN_REWRITE_TAC LAND_CONV [int_divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
    SUBGOAL_THEN `(&8:int) divides &4` MP_TAC THENL
     [REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `&2 * (k:int) pow 4 - &3 * n - m` THEN
      MAP_EVERY UNDISCH_TAC
       [`(w:int) pow 2 = &8 * m + &1`; `(v:int) pow 4 = &8 * n + &1`;
        `(u:int) pow 4 - &3 * v pow 4 = w pow 2`] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING;
      PBEAL_QD_DIVIDES_TAC];
    SUBGOAL_THEN `(&2:int) divides w` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [int_divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `j:int`) THEN
    X_CHOOSE_TAC `l:int` (MATCH_MP PBEAL_QD_ODD_FOURTH8
      (ASSUME `~((&2:int) divides u)`)) THEN
    SUBGOAL_THEN `(&4:int) divides &2` MP_TAC THENL
     [REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `&2 * l - &6 * n - (j:int) pow 2` THEN
      MAP_EVERY UNDISCH_TAC
       [`(u:int) pow 4 = &8 * l + &1`; `(v:int) pow 4 = &8 * n + &1`;
        `(u:int) pow 4 - &3 * v pow 4 = w pow 2`] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING;
      PBEAL_QD_DIVIDES_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* First step: u^2 = p^4 + 12 q^4.                                           *)
(* ------------------------------------------------------------------------- *)

let PBEAL_QD_FIRST_STEP = prove
 (`!u v w:int.
        &0 < u /\ coprime(u,&3) /\ &0 < v /\ coprime(u,v) /\
        u pow 4 - &3 * v pow 4 = w pow 2
        ==> ?p q. &0 < q /\ coprime(u,&3 * q pow 4) /\
                  u pow 2 = p pow 4 + &12 * q pow 4`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_QD_V_EVEN) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:int` SUBST_ALL_TAC) THEN
  MP_TAC(SPECL [`(u:int) pow 2`; `w:int`; `&12 * (z:int) pow 4`; `&2:int`]
        PBEAL_QD_HALVES) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_2_DIVIDES_MUL] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC INT_POW_LT THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[INT_POW_LT];
      SUBGOAL_THEN `&12 * (z:int) pow 4 = &3 * (&2 * z) pow 2 * z pow 2`
      SUBST1_TAC THENL [CONV_TAC INT_RING; ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC
       [`coprime(u:int,&2 * z)`; `coprime(u:int,&3)`] THEN
      SPEC_TAC(`&3:int`,`t:int`) THEN SPEC_TAC(`&2:int`,`d:int`) THEN
      CONV_TAC INTEGER_RULE;
      UNDISCH_TAC `(u:int) pow 4 - &3 * (&2 * z) pow 4 = w pow 2` THEN
      CONV_TAC INT_RING;
      PBEAL_QD_DIVIDES_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `&1:int`; `&12:int`; `z:int`]
        PBEAL_QD_EXTRACT_SCALED) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INT_DIVIDES_1; PBEAL_QD_FIRST_ORIENTATION] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[INT_MUL_LID] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:int` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:int` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(INTEGER_RULE
     `!a b t s:int. coprime(a,b) /\ u pow 2 = a + b /\ b = s * q pow 4 /\
                    coprime(u,t)
                    ==> coprime(u,t * q pow 4)`) THEN
  MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `&12:int`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The descent step and the theorem.                                         *)
(* ------------------------------------------------------------------------- *)

let PBEAL_QD_STEP = prove
 (`!u v w:int.
        &0 < u /\ coprime(u,&3) /\ &0 < v /\ coprime(u,v) /\
        u pow 4 - &3 * v pow 4 = w pow 2
        ==> ?r s t. &0 < r /\ r < u /\ coprime(r,&3) /\ &0 < s /\
                    coprime(r,s) /\ r pow 4 - &3 * s pow 4 = t pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PBEAL_QD_FIRST_STEP) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`u:int`; `(p:int) pow 2`; `&3 * (q:int) pow 4`; `&3:int`]
        PBEAL_QD_HALVES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PBEAL_QD_PRIME3] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[INT_POW_LT];
      CONV_TAC INT_RING;
      PBEAL_QD_DIVIDES_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `&1:int`; `&3:int`; `q:int`]
        PBEAL_QD_EXTRACT_SCALED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_DIVIDES_1] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[INT_MUL_LID] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int` (X_CHOOSE_THEN `s:int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `coprime(r:int,&3) /\ coprime(r:int,s)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(a:int,b)` THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`&3:int`,`t:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`r:int`; `s:int`; `p:int`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(INT_ARITH
     `r pow 1 <= r pow 4 /\ &0:int < s4 ==> r < r pow 4 + &3 * s4`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INT_POW_MONO THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_INT_ARITH_TAC;
      MATCH_MP_TAC INT_POW_LT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`(r:int) pow 2`; `p:int`] PBEAL_QD_SUM_SQ3) THEN
  ASM_SMT_TAC[INT_POW_2; PBEAL_QD_PRIME3; PBEAL_QD_COPRIME3]);;

let PBEAL_QD_DESCENT_BOUNDED = prove
 (`!n:num. !u v w:int.
        &0 < u /\ u < &n /\ coprime(u,&3) /\ &0 < v /\ coprime(u,v)
        ==> ~(u pow 4 - &3 * v pow 4 = w pow 2)`,
  INDUCT_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[PBEAL_QD_STEP]);;

let PBEAL_QUARTIC_DESCENT = prove
 (`!u v w:int.
        &0 < u /\ &0 < v /\ coprime(u,&3) /\ coprime(u,v)
        ==> ~(u pow 4 - &3 * v pow 4 = w pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `u:int` INT_OF_NUM_EXISTS) THEN
  ASM_SIMP_TAC[INT_LT_IMP_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
  MATCH_MP_TAC PBEAL_QD_DESCENT_BOUNDED THEN ASM_SMT_TAC[INT_OF_NUM_SUC]);;

prioritize_real();;
prioritize_num();;
