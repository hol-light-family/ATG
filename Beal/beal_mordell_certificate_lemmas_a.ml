(* ========================================================================= *)
(* COMPUTATION support (no computation here; loads in seconds).              *)
(*                                                                           *)
(* Beal's conjecture, signature (3,4,k), k >= 11: lemmas for the proof by    *)
(* inference of the exclusion BEAL_MORDELL_EXCLUSION_A0 .. _A24              *)
(* (Beal/beal_mordell_certificate.ml), part a: the enumeration of the forms  *)
(* and what is decided per form.                                             *)
(*                                                                           *)
(* The mathematical content of the check of the certificates is cut into     *)
(* lemmas that the prover of Beal/beal_mordell_certificate_tools_*.ml        *)
(* instantiates with numerals.                                               *)
(*                                                                           *)
(* - arithmetic of integer literals &n, -- &n from arithmetic of numerals    *)
(*   (..._IMUL, _IADD, _ISUB, _ILT, _ILE, _IABS, _INE);                      *)
(* - enumeration of an open interval of integers (..._ENUM_NIL, _ENUM_STEP,  *)
(*   and the plain forms _ENUM1_NIL, _ENUM1_STEP);                           *)
(* - parity of b c - a d (..._PARITY_ODD, _PARITY_DEAD), the fifth           *)
(*   coefficient (..._BDET);                                                 *)
(* - the levels b, c of BEAL_MORDELL_CASE_BOX (..._LEVEL_B, _LEVEL_C,        *)
(*   _LEVEL_B0, _LEVEL_C0);                                                  *)
(* - the level d: slope and raw as polynomials in d (..._POLY), the          *)
(*   admissible d form an interval and the d failing the necessary           *)
(*   inequalities form an interval inside it, by BEAL_MORDELL_SLOPE_MONO and *)
(*   BEAL_MORDELL_RAW_MONO (..._TRIPLE, _TRIPLE_MID and the plain forms      *)
(*   _TRIPLE1, _TRIPLE_MID1);                                                *)
(* - one form: Hessian and discriminant (..._FORM), content (..._CONTENT),   *)
(*   exponents (..._EXP_START, _EXP_STEP, _EXP_END), the four lines and the  *)
(*   sieve modulo 9 and 3 (..._LINE_VALUES, _DEAD_F, _DEAD_H, _LINES,        *)
(*   _LINES_ALL, _SIEVE).                                                    *)
(*                                                                           *)
(* Needs: Beal/beal_mordell_cubic.ml, _equations.ml, _key.ml, _sound.ml.     *)
(* Priority: num; integers annotated.                                        *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_mordell_cubic.ml";;
needs "Beal/beal_mordell_equations.ml";;
needs "Beal/beal_mordell_key.ml";;
needs "Beal/beal_mordell_sound.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Arithmetic of integer literals (&n and -- &n) from arithmetic of          *)
(* numerals.                                                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_IMUL = prove
 (`(!m n p. m * n = p ==> (&m:int) * &n = &p) /\
   (!m n p. m * n = p ==> --(&m:int) * &n = --(&p)) /\
   (!m n p. m * n = p ==> (&m:int) * --(&n) = --(&p)) /\
   (!m n p. m * n = p ==> --(&m:int) * --(&n) = &p) /\
   (!x:int. &0 * x = &0) /\
   (!x:int. x * &0 = &0)`,
  ASM_SMT_TAC[INT_OF_NUM_MUL]);;

let BEAL_MORDELL_CERTIFICATE_IADD = prove
 (`(!m n p. m + n = p ==> (&m:int) + &n = &p) /\
   (!m n p. m + n = p ==> --(&m:int) + --(&n) = --(&p)) /\
   (!m n p. n + p = m ==> (&m:int) + --(&n) = &p) /\
   (!m n p. m + p = n ==> (&m:int) + --(&n) = --(&p)) /\
   (!m n p. m + p = n ==> --(&m:int) + &n = &p) /\
   (!m n p. n + p = m ==> --(&m:int) + &n = --(&p))`,
  ASM_SMT_TAC[]);;

let BEAL_MORDELL_CERTIFICATE_ISUB = prove
 (`(!(x:int) n z. x + --(&n) = z ==> x - &n = z) /\
   (!(x:int) n z. x + &n = z ==> x - --(&n) = z) /\
   (!x:int. x - &0 = x)`,
  ASM_SMT_TAC[]);;

let BEAL_MORDELL_CERTIFICATE_ILT = prove
 (`(!m n. m < n ==> (&m:int) < &n) /\
   (!m n. 0 < m ==> --(&m:int) < &n) /\
   (!m n. n < m ==> --(&m:int) < --(&n))`,
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC);;

let BEAL_MORDELL_CERTIFICATE_ILE = prove
 (`(!m n. m <= n ==> (&m:int) <= &n) /\
   (!m n. --(&m:int) <= &n) /\
   (!m n. n <= m ==> --(&m:int) <= --(&n))`,
  ASM_SMT_TAC[]);;

let BEAL_MORDELL_CERTIFICATE_IABS = prove
 (`(!n. abs(&n:int) = &n) /\ (!n. abs(--(&n):int) = &n)`,
  REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM]);;

let BEAL_MORDELL_CERTIFICATE_INE = prove
 (`(!m n. ~(m = n) ==> ~((&m:int) = &n)) /\
   (!m n. 0 < m ==> ~(--(&m:int) = &n)) /\
   (!m n. 0 < n ==> ~((&m:int) = --(&n))) /\
   (!m n. ~(m = n) ==> ~(--(&m:int) = --(&n)))`,
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Enumeration of an open interval of integers, from the top down, for a     *)
(* property of the form P(s * e + r).                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_ENUM_NIL = prove
 (`!(P:int->bool) s r lo hi.
        hi <= lo + &1 ==> (!e. lo < e /\ e < hi ==> P(s * e + r))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN ASM_INT_ARITH_TAC);;

let BEAL_MORDELL_CERTIFICATE_ENUM_STEP = prove
 (`!(P:int->bool) s r lo lo1 hi dv.
        lo + &1 = lo1 /\ s * lo1 + r = dv /\ P dv /\
        (!e. lo1 < e /\ e < hi ==> P(s * e + r))
        ==> (!e. lo < e /\ e < hi ==> P(s * e + r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `e:int` THEN STRIP_TAC THEN
  ASM_CASES_TAC `e:int = lo1` THENL
   [ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Parity: the form of d for an odd leading coefficient, and the triples     *)
(* without any form for an even one.                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_PARITY_ODD = prove
 (`!a b c r a' k.
        a = &2 * a' + &1 /\ b * c = &2 * k + r /\
        (!e B m t. ~beal_mordell_case (a,b,c,&2 * e + r,B) m t)
        ==> !d B m t. ~beal_mordell_case (a,b,c,d,B) m t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl)) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`k - B - a' * d:int`; `B:int`; `m:num`; `t:int#int`]) THEN
  ASM_SMT_TAC[BEAL_MORDELL_CASE_ALT; beal_mordell_valid]);;

let BEAL_MORDELL_CERTIFICATE_PARITY_DEAD = prove
 (`!a b c a' k.
        a = &2 * a' /\ b * c = &2 * k + &1
        ==> !d B m t. ~beal_mordell_case (a,b,c,d,B) m t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [BEAL_MORDELL_CASE_ALT]) THEN
  ASM_REWRITE_TAC[beal_mordell_valid] THEN DISCH_TAC THEN
  MP_TAC(SPEC `&2:int` INT_DIVIDES_ONE) THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[int_divides] THEN
  EXISTS_TAC `B - k + a' * d:int` THEN ASM_INT_ARITH_TAC);;

(* The fifth coefficient is determined by the others *)

let BEAL_MORDELL_CERTIFICATE_BDET = prove
 (`!a b c d Bv.
        &2 * Bv = b * c - a * d /\
        (!m t. ~beal_mordell_case (a,b,c,d,Bv) m t)
        ==> !B m t. ~beal_mordell_case (a,b,c,d,B) m t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`t:int#int`,`t:int#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_SMT_TAC[beal_mordell_case;
    beal_mordell_valid]);;

(* ------------------------------------------------------------------------- *)
(* The plain forms of the enumeration lemmas (s = 1, r = 0).                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_ENUM1_NIL = prove
 (`!(P:int->bool) lo hi.
        hi <= lo + &1 ==> (!e. lo < e /\ e < hi ==> P e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN ASM_INT_ARITH_TAC);;

let BEAL_MORDELL_CERTIFICATE_ENUM1_STEP = prove
 (`!(P:int->bool) lo lo1 hi.
        lo + &1 = lo1 /\ P lo1 /\
        (!e. lo1 < e /\ e < hi ==> P e)
        ==> (!e. lo < e /\ e < hi ==> P e)`,
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The levels b and c of the enumeration (BEAL_MORDELL_CASE_BOX).            *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_LEVEL_B = prove
 (`!a. &0 < a /\
       (!b. -- &1 < b /\ b < a
            ==> !c d B m t. ~beal_mordell_case (a,b,c,d,B) m t)
       ==> !b c d B m t. ~beal_mordell_case (a,b,c,d,B) m t`,
  ASM_SMT_TAC[BEAL_MORDELL_CASE_BOX]);;

let BEAL_MORDELL_CERTIFICATE_LEVEL_C = prove
 (`!a b c0 c3.
       &0 < a /\ &222 < b * b - a * c0 /\ b * b - a * c3 < -- &222 /\
       (!c. c0 < c /\ c < c3
            ==> !d B m t. ~beal_mordell_case (a,b,c,d,B) m t)
       ==> !c d B m t. ~beal_mordell_case (a,b,c,d,B) m t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_MORDELL_CASE_BOX) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  STRIP_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:int`) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  REWRITE_TAC[GSYM INT_NOT_LE] THEN CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`a:int`; `c:int`; `c0:int`] INT_LE_LMUL);
    MP_TAC(SPECL [`a:int`; `c3:int`; `c:int`] INT_LE_LMUL)] THEN
  ASM_SMT_TAC[]);;

let BEAL_MORDELL_CERTIFICATE_LEVEL_B0 = prove
 (`(!b. &0 < b /\ b < &15
        ==> !c d B m t. ~beal_mordell_case (&0,b,c,d,B) m t)
   ==> !b c d B m t. ~beal_mordell_case (&0,b,c,d,B) m t`,
  STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_MORDELL_CASE_BOX) THEN
  ASM_SMT_TAC[]);;

let BEAL_MORDELL_CERTIFICATE_LEVEL_C0 = prove
 (`!b c3.
       &2 * b = c3 /\
       (!c. -- &1 < c /\ c < c3
            ==> !d B m t. ~beal_mordell_case (&0,b,c,d,B) m t)
       ==> !c d B m t. ~beal_mordell_case (&0,b,c,d,B) m t`,
  ASM_SMT_TAC[BEAL_MORDELL_CASE_BOX]);;

(* ------------------------------------------------------------------------- *)
(* The level d: slope and raw as polynomials in d, the bound on raw, and the *)
(* interval of d by monotonicity (BEAL_MORDELL_SLOPE_MONO, _RAW_MONO).       *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_POLY = prove
 (`!a b c a2 s0 r1 r0.
        a * a = a2 /\
        &2 * b * (b * b - a * c) - a * (b * c) = s0 /\
        &4 * b * b * b - &6 * a * b * c = r1 /\
        &4 * a * c * c * c - &3 * b * b * c * c = r0
        ==> (!d. beal_mordell_slope a b c d = a2 * d + s0) /\
            (!d. beal_mordell_raw a b c d = (a2 * d + r1) * d + r0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[beal_mordell_slope; beal_mordell_raw; beal_mordell_twiceb] THEN
  CONJ_TAC THEN GEN_TAC THEN CONV_TAC INT_RING);;

let BEAL_MORDELL_CERTIFICATE_BOUND_GEN = prove
 (`!a b c d B m t.
        beal_mordell_case (a,b,c,d,B) m t
        ==> abs(beal_mordell_raw a b c d) <= &148676`,
  ASM_SMT_TAC[BEAL_MORDELL_CASE_BOX]);;

let BEAL_MORDELL_CERTIFICATE_BOUND_AXIS = prove
 (`!b c K0.
        &816 * b * b = K0
        ==> !d B m t.
                beal_mordell_case (&0,b,c,d,B) m t
                ==> abs(beal_mordell_raw (&0) b c d) <= K0`,
  ASM_SMT_TAC[BEAL_MORDELL_CASE_BOX]);;

let BEAL_MORDELL_CERTIFICATE_AFFINE = prove
 (`!s r x y:int. &0 < s /\ x <= y ==> s * x + r <= s * y + r`,
  ASM_SMT_TAC[INT_LE_RADD; INT_LE_LMUL]);;

let BEAL_MORDELL_CERTIFICATE_TRIPLE_ENDS = prove
 (`!a b c s r K0 e0 e3 d0 d3 a2 s0 r1 r0 e B m t.
        &0 < s /\
        (!d B m t. beal_mordell_case (a,b,c,d,B) m t
                   ==> abs(beal_mordell_raw a b c d) <= K0) /\
        (!d. beal_mordell_slope a b c d = a2 * d + s0) /\
        (!d. beal_mordell_raw a b c d = (a2 * d + r1) * d + r0) /\
        s * e0 + r = d0 /\ s * e3 + r = d3 /\
        (a2 * d0 + s0 < &0 \/ (a2 * d0 + r1) * d0 + r0 < --K0) /\
        &0 <= a2 * d3 + s0 /\ K0 < (a2 * d3 + r1) * d3 + r0 /\
        beal_mordell_case (a,b,c,s * e + r,B) m t
        ==> e0 < e /\ e < e3`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_MORDELL_CASE_BOX) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM INT_NOT_LE] THEN CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `s * e + r:int`; `d0:int`]
      BEAL_MORDELL_SLOPE_MONO) THEN
    MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `s * e + r:int`; `d0:int`]
      BEAL_MORDELL_RAW_MONO) THEN
    ASM_SMT_TAC[BEAL_MORDELL_CERTIFICATE_AFFINE];
    MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `d3:int`; `s * e + r:int`]
      BEAL_MORDELL_RAW_MONO) THEN
    ASM_SMT_TAC[BEAL_MORDELL_CERTIFICATE_AFFINE]]);;

let BEAL_MORDELL_CERTIFICATE_TRIPLE = prove
 (`!a b c s r K0 e0 e3 d0 d3 a2 s0 r1 r0.
        &0 < s /\
        (!d B m t. beal_mordell_case (a,b,c,d,B) m t
                   ==> abs(beal_mordell_raw a b c d) <= K0) /\
        (!d. beal_mordell_slope a b c d = a2 * d + s0) /\
        (!d. beal_mordell_raw a b c d = (a2 * d + r1) * d + r0) /\
        s * e0 + r = d0 /\ s * e3 + r = d3 /\
        (a2 * d0 + s0 < &0 \/ (a2 * d0 + r1) * d0 + r0 < --K0) /\
        &0 <= a2 * d3 + s0 /\ K0 < (a2 * d3 + r1) * d3 + r0 /\
        (!e. e0 < e /\ e < e3
             ==> !B m t. ~beal_mordell_case (a,b,c,s * e + r,B) m t)
        ==> !e B m t. ~beal_mordell_case (a,b,c,s * e + r,B) m t`,
  ASM_SMT_TAC[BEAL_MORDELL_CERTIFICATE_TRIPLE_ENDS]);;

let BEAL_MORDELL_CERTIFICATE_TRIPLE_MID = prove
 (`!a b c s r K0 K e0 e1 e2 e3 d0 d1 d2 d3 a2 s0 r1 r0 A.
        &0 < s /\
        (!d B m t. beal_mordell_case (a,b,c,d,B) m t
                   ==> abs(beal_mordell_raw a b c d) <= K0) /\
        (!d. beal_mordell_slope a b c d = a2 * d + s0) /\
        (!d. beal_mordell_raw a b c d = (a2 * d + r1) * d + r0) /\
        s * e0 + r = d0 /\ s * e3 + r = d3 /\
        (a2 * d0 + s0 < &0 \/ (a2 * d0 + r1) * d0 + r0 < --K0) /\
        &0 <= a2 * d3 + s0 /\ K0 < (a2 * d3 + r1) * d3 + r0 /\
        s * e1 + r = d1 /\ s * e2 + r = d2 /\
        &0 <= a2 * d1 + s0 /\ --K < (a2 * d1 + r1) * d1 + r0 /\
        (a2 * d2 + r1) * d2 + r0 < K /\
        a * a = a2 /\ b * b - a * c = A /\
        (K <= &8 \/ K <= &3 * A * A \/ &64 * K <= &27 * a2 * a2 + &63) /\
        (!e. e0 < e /\ e < e1
             ==> !B m t. ~beal_mordell_case (a,b,c,s * e + r,B) m t) /\
        (!e. e2 < e /\ e < e3
             ==> !B m t. ~beal_mordell_case (a,b,c,s * e + r,B) m t)
        ==> !e B m t. ~beal_mordell_case (a,b,c,s * e + r,B) m t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `e:int < e1` THENL
  [ASM_SMT_TAC[BEAL_MORDELL_CERTIFICATE_TRIPLE_ENDS]; ALL_TAC] THEN
  ASM_CASES_TAC `e2:int < e` THENL
  [ASM_SMT_TAC[BEAL_MORDELL_CERTIFICATE_TRIPLE_ENDS]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_NOT_LT]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_MORDELL_CASE_BOX) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_MORDELL_CERT_NECESSARY) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `s * e + r:int`; `B:int`]
    BEAL_MORDELL_RAW_EQ) THEN
  ASM_SIMP_TAC[beal_mordell_valid; beal_mordell_hess_a] THEN
  MP_TAC(SPECL [`s:int`; `r:int`; `e1:int`; `e:int`]
    BEAL_MORDELL_CERTIFICATE_AFFINE) THEN
  MP_TAC(SPECL [`s:int`; `r:int`; `e:int`; `e2:int`]
    BEAL_MORDELL_CERTIFICATE_AFFINE) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `d1:int`; `s * e + r:int`]
    BEAL_MORDELL_RAW_MONO) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `s * e + r:int`; `d2:int`]
    BEAL_MORDELL_RAW_MONO) THEN
  ASM_SMT_TAC[]);;

(* The plain forms of the triple lemmas (s = 1, r = 0) *)

let BEAL_MORDELL_CERTIFICATE_TRIPLE1 = prove
 (`!a b c K0 e0 e3 a2 s0 r1 r0.
        (!d B m t. beal_mordell_case (a,b,c,d,B) m t
                   ==> abs(beal_mordell_raw a b c d) <= K0) /\
        (!d. beal_mordell_slope a b c d = a2 * d + s0) /\
        (!d. beal_mordell_raw a b c d = (a2 * d + r1) * d + r0) /\
        (a2 * e0 + s0 < &0 \/ (a2 * e0 + r1) * e0 + r0 < --K0) /\
        &0 <= a2 * e3 + s0 /\ K0 < (a2 * e3 + r1) * e3 + r0 /\
        (!e. e0 < e /\ e < e3
             ==> !B m t. ~beal_mordell_case (a,b,c,e,B) m t)
        ==> !e B m t. ~beal_mordell_case (a,b,c,e,B) m t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `c:int`; `&1:int`; `&0:int`; `K0:int`; `e0:int`;
    `e3:int`; `e0:int`; `e3:int`; `a2:int`; `s0:int`; `r1:int`; `r0:int`]
   BEAL_MORDELL_CERTIFICATE_TRIPLE) THEN
  REWRITE_TAC[INT_MUL_LID; INT_ADD_RID; INT_LT_01] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let BEAL_MORDELL_CERTIFICATE_TRIPLE_MID1 = prove
 (`!a b c K0 K e0 e1 e2 e3 a2 s0 r1 r0 A.
        (!d B m t. beal_mordell_case (a,b,c,d,B) m t
                   ==> abs(beal_mordell_raw a b c d) <= K0) /\
        (!d. beal_mordell_slope a b c d = a2 * d + s0) /\
        (!d. beal_mordell_raw a b c d = (a2 * d + r1) * d + r0) /\
        (a2 * e0 + s0 < &0 \/ (a2 * e0 + r1) * e0 + r0 < --K0) /\
        &0 <= a2 * e3 + s0 /\ K0 < (a2 * e3 + r1) * e3 + r0 /\
        &0 <= a2 * e1 + s0 /\ --K < (a2 * e1 + r1) * e1 + r0 /\
        (a2 * e2 + r1) * e2 + r0 < K /\
        a * a = a2 /\ b * b - a * c = A /\
        (K <= &8 \/ K <= &3 * A * A \/ &64 * K <= &27 * a2 * a2 + &63) /\
        (!e. e0 < e /\ e < e1
             ==> !B m t. ~beal_mordell_case (a,b,c,e,B) m t) /\
        (!e. e2 < e /\ e < e3
             ==> !B m t. ~beal_mordell_case (a,b,c,e,B) m t)
        ==> !e B m t. ~beal_mordell_case (a,b,c,e,B) m t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`a:int`; `b:int`; `c:int`; `&1:int`; `&0:int`; `K0:int`; `K:int`;
    `e0:int`; `e1:int`; `e2:int`; `e3:int`;
    `e0:int`; `e1:int`; `e2:int`; `e3:int`;
    `a2:int`; `s0:int`; `r1:int`; `r0:int`; `A:int`]
   BEAL_MORDELL_CERTIFICATE_TRIPLE_MID) THEN
  REWRITE_TAC[INT_MUL_LID; INT_ADD_RID; INT_LT_01] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* One form (a,b,c,d,B) with numerals: the Hessian coefficients and the      *)
(* discriminant, the content, the exponents.                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_FORM = prove
 (`!a b c d B A C z.
        b * b - a * c = A /\ c * c - b * d = C /\ B * B - A * C = z
        ==> beal_mordell_hess_a (a,b,c,d,B) = A /\
            beal_mordell_hess_c (a,b,c,d,B) = C /\
            beal_mordell_disc (a,b,c,d,B) = z`,
  ASM_SMT_TAC[beal_mordell_disc; beal_mordell_hess_a; beal_mordell_hess_c]);;

let BEAL_MORDELL_CERTIFICATE_CONTENT = prove
 (`!a b c d B A C n A' B' C'.
        b * b - a * c = A /\ c * c - b * d = C /\
        n * A' = A /\ n * B' = B /\ n * C' = C /\ &2 <= n
        ==> !m t. ~beal_mordell_case (a,b,c,d,B) m t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_MORDELL_CERT_CONTENT) THEN
  ASM_SMT_TAC[beal_mordell_hess_a; beal_mordell_hess_c; INT_DIVIDES_ONE;
    int_divides]);;

let BEAL_MORDELL_CERTIFICATE_EXP_START = prove
 (`!f m t. beal_mordell_case f m t ==> 5 <= m`,
  SIMP_TAC[BEAL_MORDELL_CASE_ALT]);;

let BEAL_MORDELL_CERTIFICATE_EXP_STEP = prove
 (`!f k k'.
        (!m t. beal_mordell_case f m t ==> k <= m) /\
        (!t. ~beal_mordell_case f k t) /\
        SUC k = k'
        ==> (!m t. beal_mordell_case f m t ==> k' <= m)`,
  ASM_SMT_TAC[]);;

let BEAL_MORDELL_CERTIFICATE_EXP_END = prove
 (`!f D th j.
        abs(beal_mordell_disc f) = &D /\ th <= D /\ 2 <= th /\
        2 EXP 167 < th EXP (2 * j + 1) /\
        (!m t. beal_mordell_case f m t ==> j <= m)
        ==> !m t. ~beal_mordell_case f m t`,
  ASM_SMT_TAC[BEAL_MORDELL_CERT_EXPONENT; NOT_LT; INT_OF_NUM_LE;
    INT_OF_NUM_POW; BEAL_MORDELL_CASE_ALT]);;

(* ------------------------------------------------------------------------- *)
(* The four lines: values of F and H on them, the lines dead by the sieve,   *)
(* the assembly.                                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_LINE_VALUES = prove
 (`!a b c d B.
        beal_mordell_fval (a,b,c,d,B) (&1,&0) = a /\
        beal_mordell_fval (a,b,c,d,B) (&0,&1) = d /\
        beal_mordell_fval (a,b,c,d,B) (&1,&1) = a + &3 * b + &3 * c + d /\
        beal_mordell_fval (a,b,c,d,B) (&1,-- &1) =
        a - &3 * b + &3 * c - d /\
        beal_mordell_hval (a,b,c,d,B) (&1,&0) = b * b - a * c /\
        beal_mordell_hval (a,b,c,d,B) (&0,&1) = c * c - b * d /\
        beal_mordell_hval (a,b,c,d,B) (&1,&1) =
        (b * b - a * c) + &2 * B + (c * c - b * d) /\
        beal_mordell_hval (a,b,c,d,B) (&1,-- &1) =
        (b * b - a * c) - &2 * B + (c * c - b * d)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_mordell_fval; beal_mordell_hval; beal_mordell_hdot;
              beal_mordell_hess_a; beal_mordell_hess_c] THEN
  CONV_TAC INT_RING);;

let BEAL_MORDELL_CERTIFICATE_NINE = prove
 (`!D k m. D = 3 * k /\ 2 <= m ==> (&9:int) divides &D pow m`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
  REWRITE_TAC[LE_EXISTS] THEN DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST1_TAC) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_POW_ADD; INT_POW_MUL] THEN
  CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN CONV_TAC INTEGER_RULE);;

let BEAL_MORDELL_CERTIFICATE_DEAD_F = prove
 (`!f m t r D k v q rho.
        abs(beal_mordell_disc f) = &D /\ D = 3 * k /\
        beal_mordell_fval f r = v /\ v = &9 * q + rho /\
        &0 < rho /\ rho < &9
        ==> beal_mordell_case f m t ==> beal_mordell_line t r ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_MORDELL_CERT_LINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(&9:int) divides &(3 * k) pow m` MP_TAC THENL
   [MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_NINE THEN EXISTS_TAC `k:num` THEN
    ASM_SMT_TAC[BEAL_MORDELL_CERTIFICATE_EXP_START];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((&9:int) divides rho)` MP_TAC THENL
   [ASM_SMT_TAC[INT_DIVIDES_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(q /\ r ==> p) /\ (q /\ s ==> p) ==> ~p ==> q ==> r \/ s ==> F`) THEN
  CONJ_TAC THEN
  SPEC_TAC(`(&(3 * k):int) pow m`,`w:int`) THEN
  SPEC_TAC(`&9:int`,`n:int`) THEN
  CONV_TAC INTEGER_RULE);;

let BEAL_MORDELL_CERTIFICATE_DEAD_H = prove
 (`!f m t r D k v q.
        abs(beal_mordell_disc f) = &D /\ D = 3 * k /\
        beal_mordell_hval f r = v /\ v = &3 * q
        ==> beal_mordell_case f m t ==> beal_mordell_line t r ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_MORDELL_CERT_LINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ANTS_TAC THENL
   [ONCE_REWRITE_TAC[GSYM INT_DIVIDES_RABS] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL];
    REWRITE_TAC[]] THEN
  SPEC_TAC(`&3:int`,`n:int`) THEN CONV_TAC INTEGER_RULE);;

let BEAL_MORDELL_CERTIFICATE_LINES = prove
 (`!f m.
        (!t. beal_mordell_case f m t ==> beal_mordell_line t (&1,&0) ==> F) /\
        (!t. beal_mordell_case f m t ==> beal_mordell_line t (&0,&1) ==> F) /\
        (!t. beal_mordell_case f m t ==> beal_mordell_line t (&1,&1) ==> F) /\
        (!t. beal_mordell_case f m t ==> beal_mordell_line t (&1,-- &1) ==> F)
        ==> !t. ~beal_mordell_case f m t`,
  ASM_SMT_TAC[BEAL_MORDELL_LINES]);;

let BEAL_MORDELL_CERTIFICATE_LINES_ALL = prove
 (`!f.
        (!m t. beal_mordell_case f m t
               ==> beal_mordell_line t (&1,&0) ==> F) /\
        (!m t. beal_mordell_case f m t
               ==> beal_mordell_line t (&0,&1) ==> F) /\
        (!m t. beal_mordell_case f m t
               ==> beal_mordell_line t (&1,&1) ==> F) /\
        (!m t. beal_mordell_case f m t
               ==> beal_mordell_line t (&1,-- &1) ==> F)
        ==> !m t. ~beal_mordell_case f m t`,
  ASM_SMT_TAC[BEAL_MORDELL_LINES]);;

(* ------------------------------------------------------------------------- *)
(* The sieve modulo 9 for a discriminant prime to 3: no line survives.       *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_NC9 = prove
 (`!v x q rho:int.
        x = &9 * q + rho /\
        ~(rho = v) /\ ~(rho + v = &9) /\ &0 <= rho /\ rho < &9 /\
        &0 < v /\ v < &9
        ==> ~((v == x) (mod &9)) /\ ~((v == --x) (mod &9))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `(&9:int) divides (v - rho)` MP_TAC THENL
     [POP_ASSUM MP_TAC THEN SPEC_TAC(`&9:int`,`n:int`) THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC];
    SUBGOAL_THEN `(&9:int) divides (v + rho - &9)` MP_TAC THENL
     [POP_ASSUM MP_TAC THEN
      SUBGOAL_THEN `v + rho - &9:int = v + rho - &1 * &9` SUBST1_TAC THENL
       [INT_ARITH_TAC; ALL_TAC] THEN
      SPEC_TAC(`&9:int`,`n:int`) THEN CONV_TAC INTEGER_RULE;
      ALL_TAC]] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN ASM_INT_ARITH_TAC);;

let BEAL_MORDELL_CERTIFICATE_SIEVE = prove
 (`!a b c d B m t D qd rd v k3 k4 q1 r1 q2 r2 q3 r3 q4 r4.
        abs(beal_mordell_disc (a,b,c,d,B)) = &D /\
        D = 9 * qd + rd /\ ((&rd:int) pow m == v) (mod &9) /\
        &0 < v /\ v < &9 /\
        a = &9 * q1 + r1 /\
        (~(r1 = v) /\ ~(r1 + v = &9) /\ &0 <= r1 /\ r1 < &9) /\
        d = &9 * q2 + r2 /\
        (~(r2 = v) /\ ~(r2 + v = &9) /\ &0 <= r2 /\ r2 < &9) /\
        a + &3 * b + &3 * c = k3 /\ k3 + d = &9 * q3 + r3 /\
        (~(r3 = v) /\ ~(r3 + v = &9) /\ &0 <= r3 /\ r3 < &9) /\
        a - &3 * b + &3 * c = k4 /\ k4 - d = &9 * q4 + r4 /\
        (~(r4 = v) /\ ~(r4 + v = &9) /\ &0 <= r4 /\ r4 < &9)
        ==> ~beal_mordell_case (a,b,c,d,B) m t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(abs(beal_mordell_disc (a,b,c,d,B)) pow m == v) (mod &9)`
  (LABEL_TAC "c0") THENL
   [ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!y:int. (x == y) (mod n) /\ (y == v) (mod n) ==> (x == v) (mod n)`) THEN
    EXISTS_TAC `(&rd:int) pow m` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_CONG_POW THEN SPEC_TAC(`&9:int`,`n:int`) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`v:int`; `a + &3 * b + &3 * c + d:int`; `q3:int`; `r3:int`]
    BEAL_MORDELL_CERTIFICATE_NC9) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    STRIP_TAC] THEN
  MP_TAC(SPECL [`v:int`; `a - &3 * b + &3 * c - d:int`; `q4:int`; `r4:int`]
    BEAL_MORDELL_CERTIFICATE_NC9) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_MORDELL_LINES) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`(a:int,b:int,c:int,d:int,B:int)`; `m:num`; `t:int#int`]
    BEAL_MORDELL_CERT_LINE) THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o MATCH_MP th o
    CONJ (ASSUME `beal_mordell_case (a,b,c,d,B) m t`))) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[BEAL_MORDELL_CERTIFICATE_LINE_VALUES] THEN
  DISCH_THEN(fun dth -> USE_THEN "c0" (fun c0 ->
    DISJ_CASES_THEN (fun th -> MP_TAC(MATCH_MP
      (INTEGER_RULE
        `!n w v x:int. (w == v) (mod n) /\ (w == x) (mod n)
                       ==> (v == x) (mod n)`)
      (CONJ c0 th))) dth)) THEN
  ASM_SIMP_TAC[BEAL_MORDELL_CERTIFICATE_NC9]);;
