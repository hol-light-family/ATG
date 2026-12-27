(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,k), k >= 11: the bounds on the          *)
(* coefficients of a case, that is, the ENUMERATION of the reduced forms as  *)
(* a mathematical statement.                                                 *)
(*                                                                           *)
(* BEAL_MORDELL_CASE_STEPS gives the bounds (from the definition of a case,  *)
(* from 2^167 < 37170^11, 27 * 25^4 > 256 * 37169, 3 * 223^2 > 4 * 37169,    *)
(* 15^2 > 222 and from BEAL_MORDELL_CASE_AXIS), and BEAL_MORDELL_CASE_BOX    *)
(* gives them in the form an enumeration uses: every case (a,b,c,d,B) lies   *)
(* in the FAMILY                                                             *)
(*     2 B = b c - a d,   slope >= 0,   |raw| <= 148676, and                 *)
(*     a = 0, 1 <= b <= 14, 0 <= c < 2 b, |raw| <= 816 b^2,   or             *)
(*     1 <= a <= 24, 0 <= b < a, |b^2 - a c| <= 222,                         *)
(* where raw a b c d = (b c - a d)^2 - 4 (b^2 - a c)(c^2 - b d) is 4 disc    *)
(* and slope a b c d = 2 b (b^2 - a c) - a (b c - a d) is 2 g for a valid    *)
(* cubic (the constants beal_mordell_raw and beal_mordell_slope;             *)
(* BEAL_MORDELL_RAW_EQ, BEAL_MORDELL_SLOPE_EQ). For fixed (a,b,c) the slope  *)
(* is non-decreasing in d and raw is non-decreasing in d where the slope is  *)
(* non-negative (BEAL_MORDELL_SLOPE_MONO, BEAL_MORDELL_RAW_MONO), so the     *)
(* admissible d form an interval that two boundary evaluations delimit.      *)
(*                                                                           *)
(* SIZE of the family (computed from these inequalities alone): 10,880       *)
(* triples (a,b,c); 367,086 quadruples (a,b,c,d); of these 138,646 have      *)
(* b c - a d odd (no B), 438 have |disc| < 2, 59,046 fail                    *)
(* 3 A^2 <= 4 |disc|, 14,022 fail 27 a^4 <= 256 |disc|, 60,325 have a        *)
(* common divisor of A, B, C (BEAL_MORDELL_CONTENT), and 94,609 remain       *)
(* (34,024 distinct |disc|, all <= 37169); with the admissible exponents     *)
(* m >= 5, |disc|^(2m+1) <= 2^167 they make 128,998 pairs (form, m).         *)
(*                                                                           *)
(* Needs: Beal/beal_mordell_cubic.ml, Beal/beal_mordell_equations.ml,        *)
(* Beal/beal_mordell_axis.ml (BEAL_MORDELL_CASE_AXIS).                       *)
(* Priority: num; integers annotated.                                        *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_mordell_cubic.ml";;
needs "Beal/beal_mordell_equations.ml";;
needs "Beal/beal_mordell_axis.ml";;

prioritize_real();;
prioritize_num();;

let beal_mordell_twiceb = new_definition
 `beal_mordell_twiceb (a:int) (b:int) (c:int) (d:int) = b * c - a * d`;;

let beal_mordell_raw = new_definition
 `beal_mordell_raw (a:int) (b:int) (c:int) (d:int) =
        beal_mordell_twiceb a b c d pow 2 -
        &4 * (b pow 2 - a * c) * (c pow 2 - b * d)`;;

let beal_mordell_slope = new_definition
 `beal_mordell_slope (a:int) (b:int) (c:int) (d:int) =
        &2 * b * (b pow 2 - a * c) - a * beal_mordell_twiceb a b c d`;;

(* slope is 2 g and raw is 4 disc for a valid cubic *)

let BEAL_MORDELL_SLOPE_EQ = prove
 (`!a b c d B.
        beal_mordell_valid (a,b,c,d,B)
        ==> beal_mordell_slope a b c d = &2 * beal_mordell_g (a,b,c,d,B)`,
  REWRITE_TAC[beal_mordell_valid; beal_mordell_slope; beal_mordell_twiceb;
              beal_mordell_g; beal_mordell_hess_a] THEN
  CONV_TAC INT_RING);;

let BEAL_MORDELL_RAW_EQ = prove
 (`!a b c d B.
        beal_mordell_valid (a,b,c,d,B)
        ==> beal_mordell_raw a b c d = &4 * beal_mordell_disc (a,b,c,d,B)`,
  REWRITE_TAC[beal_mordell_valid; beal_mordell_raw; beal_mordell_twiceb;
              beal_mordell_disc; beal_mordell_hess_a; beal_mordell_hess_c] THEN
  CONV_TAC INT_RING);;

(* Monotonicity in d *)

let BEAL_MORDELL_SLOPE_MONO = prove
 (`!a b c d e.
        d <= e ==> beal_mordell_slope a b c d <= beal_mordell_slope a b c e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_mordell_slope a b c e =
    beal_mordell_slope a b c d + (e - d) * a pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_mordell_slope; beal_mordell_twiceb] THEN
    CONV_TAC INT_RING;
    ASM_SMT_TAC[INT_LE_MUL; INT_LE_POW_2]]);;

let BEAL_MORDELL_RAW_MONO = prove
 (`!a b c d e.
        d <= e /\ &0 <= beal_mordell_slope a b c d
        ==> beal_mordell_raw a b c d <= beal_mordell_raw a b c e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_mordell_raw a b c e =
    beal_mordell_raw a b c d +
    (e - d) * (beal_mordell_slope a b c d + beal_mordell_slope a b c e)`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_mordell_raw; beal_mordell_slope; beal_mordell_twiceb] THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[INT_LE_ADDR] THEN MATCH_MP_TAC INT_LE_MUL THEN
    MP_TAC(SPEC_ALL BEAL_MORDELL_SLOPE_MONO) THEN
    ASM_INT_ARITH_TAC]);;

(* The bounds on the coefficients of a case *)

let BEAL_MORDELL_CASE_STEPS = prove
 (`!a b c d B m t.
        beal_mordell_case (a,b,c,d,B) m t
        ==> &0 <= a /\ a < &25 /\
            abs(beal_mordell_disc (a,b,c,d,B)) < &37170 /\
            abs(beal_mordell_hess_a (a,b,c,d,B)) < &223 /\
            (a = &0
             ==> &0 < b /\ b < &15 /\
                 abs(beal_mordell_disc (a,b,c,d,B)) <= &204 * b pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] BEAL_MORDELL_CASE_AXIS)) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BEAL_MORDELL_CASE_ALT]) THEN
  REWRITE_TAC[beal_mordell_normal; beal_mordell_hess_a] THEN
  ABBREV_TAC `D = abs(beal_mordell_disc (a,b,c,d,B))` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(D:int) < &37170` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&37170 pow 11 <= (D:int) pow (2 * m + 1)` MP_TAC THENL
     [TRANS_TAC INT_LE_TRANS `(D:int) pow 11` THEN CONJ_TAC THENL
       [MATCH_MP_TAC INT_POW_LE2 THEN ASM_INT_ARITH_TAC;
        MATCH_MP_TAC INT_POW_MONO THEN CONJ_TAC THENL
         [ASM_INT_ARITH_TAC; ASM_ARITH_TAC]];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:int) < &25` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`4`; `&25:int`; `a:int`] INT_POW_LE2) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((b:int) pow 2 - a * c) < &223` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`2`; `&223:int`; `abs((b:int) pow 2 - a * c)`] INT_POW_LE2) THEN
    ASM_REWRITE_TAC[INT_POW2_ABS] THEN CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_INT_ARITH_TAC;
    REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`2`; `&15:int`; `b:int`] INT_POW_LE2) THEN
    ASM_SMT_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN REFL_TAC]);;

(* The family that an enumeration runs through *)

let BEAL_MORDELL_CASE_BOX = prove
 (`!a b c d B m t.
        beal_mordell_case (a,b,c,d,B) m t
        ==> &2 * B = b * c - a * d /\
            &0 <= beal_mordell_slope a b c d /\
            abs(beal_mordell_raw a b c d) <= &148676 /\
            (a = &0 /\ &1 <= b /\ b <= &14 /\ &0 <= c /\ c < &2 * b /\
             abs(beal_mordell_raw a b c d) <= &816 * b pow 2 \/
             &1 <= a /\ a <= &24 /\ &0 <= b /\ b < a /\
             abs(b pow 2 - a * c) <= &222)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_MORDELL_CASE_STEPS) THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`t:int#int`,`t:int#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; beal_mordell_case] THEN
  ASM_SMT_TAC[BEAL_MORDELL_SLOPE_EQ; BEAL_MORDELL_RAW_EQ; beal_mordell_normal;
    beal_mordell_valid; beal_mordell_hess_a]);;
