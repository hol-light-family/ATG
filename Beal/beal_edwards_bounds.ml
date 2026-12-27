(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,5): bounds over the reals. Uniform      *)
(* bounds of the icosahedral forms by the Euclidean norm, the size of a      *)
(* point, and the estimates in a nearly reduced frame (among them the        *)
(* search ranges 768, 90000, 600 and the box 26 by 16).                      *)
(*                                                                           *)
(* Among the statements is the certificate check BEAL_EDWARDS_ANGULAR.       *)
(*                                                                           *)
(* Definitions. Below, dot, n, qt, det, Z, Y, c1, c2, size stand for         *)
(* beal_edwards_dot, beal_edwards_n, beal_edwards_quarter_turn,              *)
(* beal_edwards_det, beal_edwards_z, beal_edwards_y,                         *)
(* beal_edwards_polar_coeff1, beal_edwards_polar_coeff2,                     *)
(* beal_edwards_size.                                                        *)
(* - dot P Q, n P = dot P P (the squared norm), qt (u,v) = (-v,u).           *)
(* - beal_edwards_angular P: the five uniform inequalities                   *)
(*     |Z P| <= 320 N^6,  |Y P| <= 20736 N^10,                               *)
(*     256 N^6 <= -Z P  or  10000 N^10 <= -Y P,                              *)
(*     c1 P (qt P)^2 <= (144 N^6)^2,                                         *)
(*     (6 c2 P (qt P))^2 <= (Z P)^2,      N = n P.                           *)
(* - size P = max (|Z P|^5) (|Y P|^3) (the real analogue of                  *)
(*   beal_edwards_height).                                                   *)
(* - beal_edwards_short_pair P Q: det P Q ^ 2 = 1, 36/100 <= n P,            *)
(*   999/1000 n P <= n Q, |dot P Q| <= n P / 2 (a nearly reduced frame).     *)
(* The decimal constants are written as fractions (36/100, 999/1000, 1/2,    *)
(* 1156/1000, 31/10); beal_edwards_angular and beal_edwards_short_pair are   *)
(* conjunctions.                                                             *)
(*                                                                           *)
(* Statements.                                                               *)
(* - BEAL_EDWARDS_N_NONNEG, _GRAM, _DET_SQ_LE:                               *)
(*   0 <= n P; n P n Q = det^2 + dot^2; det^2 <= n P n Q.                    *)
(* - BEAL_EDWARDS_ANGULAR: beal_edwards_angular P for every P. A             *)
(*   CERTIFICATE CHECK: each inequality x <= y is proved from an identity    *)
(*   k (y - x) = w with an explicit k > 0 and an explicit w that is visibly  *)
(*   nonnegative (ten identities in the variables u, v, of degree up to 24;  *)
(*   with d = (u^2+v^2)^2 and t = u v (u^2 + u v - v^2) the forms are        *)
(*   polynomials in d and t, and a = 19 t + 3 d >= 0, b = 9 d - 22 t >= 0).  *)
(*   The identities are proved by REAL_POLY_CONV. BEAL_EDWARDS_CERT is the   *)
(*   step from the identity to the inequality.                               *)
(* - BEAL_EDWARDS_SIZE_LOW, _SIZE_HIGH:                                      *)
(*   10^12 N^30 <= size P <= 10^13 N^30.                                     *)
(* - BEAL_EDWARDS_SIZE_COMPARE: 999/1000 n P <= n Q implies                  *)
(*   size P <= 16 size Q.                                                    *)
(* - BEAL_EDWARDS_N_LOW, _N_HIGH: 1 <= size P implies 36/100 <= n P;         *)
(*   size P <= 2^270 implies n P <= 204. The second is the only place, with  *)
(*   BEAL_EDWARDS_SHORT_PAIR_BOX below, where the height bound 2^270 enters. *)
(* - For a short pair P Q: BEAL_EDWARDS_SHORT_PAIR_POS, _GRAM_LE,            *)
(*   _HIGH (n P <= 1156/1000), _HIGH2 (n Q <= 31/10), _BOUNDZ                *)
(*   (|Z P| <= 768), _BOUNDY (|Y P| <= 90000), _BOUNDB                       *)
(*   (2 |c1 P Q| <= 600 + |Z P|), _BOUNDC                                    *)
(*   (|c2 P Q| <= |c1 P Q| + 2 |Z P|), _SIZE_PLUS,                           *)
(*   _SIZE_MINUS (size Q <= 16 size (P + Q), 16 size (Q - P)), _BOX (if      *)
(*   size (m P + n Q) <= 2^270 for real m, n then |m| < 26 and |n| < 16).    *)
(*                                                                           *)
(* - Helpers (polynomial identities and two small facts):                    *)
(*   BEAL_EDWARDS_POW4_POS, BEAL_EDWARDS_N_ADD, BEAL_EDWARDS_N_SUB,          *)
(*   BEAL_EDWARDS_ABS_DET, BEAL_EDWARDS_BOUNDB_IDENT,                        *)
(*   BEAL_EDWARDS_BOUNDC_IDENT, BEAL_EDWARDS_DET_COMB; the tactics           *)
(*   BEAL_EDWARDS_POS_TAC and BEAL_EDWARDS_CERT_TAC.                         *)
(*                                                                           *)
(* The closed numerical facts behind the statements (all hold; the largest   *)
(* integers have 271 bits): 10^12 <= 256^5, 10^12 <= 10000^3,                *)
(* 320^5 <= 10^13, 20736^3 <= 10^13, 10^13 <= 16 10^12 (999/1000)^30,        *)
(* 10^13 (36/100)^30 < 1, 2^270 < 10^12 204^30 (ratio 1.025),                *)
(* 320 (1156/1000)^6 <= 768 (ratio 1.006), 20736 (1156/1000)^10 <= 90000     *)
(* (ratio 1.018), 204 31/10 < 26^2, 1156/1000 204 < 16^2.                    *)
(*                                                                           *)
(* Needs: Beal/beal_edwards_klein.ml.                                        *)
(* Priority: num (real quantities are annotated).                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_edwards_form.ml";;
needs "Beal/beal_edwards_klein.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The Euclidean structure of the plane.                                     *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_dot = new_definition
 `beal_edwards_dot (u1:real,v1:real) (u2:real,v2:real) =
    u1 * u2 + v1 * v2`;;

let beal_edwards_n = new_definition
 `beal_edwards_n (P:beal_edwards_point) = beal_edwards_dot P P`;;

let beal_edwards_quarter_turn = new_definition
 `beal_edwards_quarter_turn (u:real,v:real) = (--v,u)`;;

let BEAL_EDWARDS_N_NONNEG = prove
 (`!P:beal_edwards_point. &0 <= beal_edwards_n P`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_n; beal_edwards_dot] THEN
  ASM_SMT_TAC[REAL_LE_SQUARE]);;

let BEAL_EDWARDS_GRAM = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_n P * beal_edwards_n Q =
        beal_edwards_det P Q pow 2 + beal_edwards_dot P Q pow 2`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_n; beal_edwards_dot;
              beal_edwards_det] THEN
  REPEAT GEN_TAC THEN CONV_TAC(BINOP_CONV REAL_POLY_CONV) THEN REFL_TAC);;

let BEAL_EDWARDS_DET_SQ_LE = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_det P Q pow 2 <= beal_edwards_n P * beal_edwards_n Q`,
  REWRITE_TAC[BEAL_EDWARDS_GRAM; REAL_LE_ADDR; REAL_LE_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* Uniform bounds of the forms by the norm.                                  *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_angular = new_definition
 `beal_edwards_angular (P:beal_edwards_point) <=>
        abs(beal_edwards_z P) <= &320 * beal_edwards_n P pow 6 /\
        abs(beal_edwards_y P) <= &20736 * beal_edwards_n P pow 10 /\
        (&256 * beal_edwards_n P pow 6 <= --(beal_edwards_z P) \/
         &10000 * beal_edwards_n P pow 10 <= --(beal_edwards_y P)) /\
        beal_edwards_polar_coeff1 P (beal_edwards_quarter_turn P) pow 2 <=
        (&144 * beal_edwards_n P pow 6) pow 2 /\
        (&6 * beal_edwards_polar_coeff2 P (beal_edwards_quarter_turn P))
        pow 2 <= beal_edwards_z P pow 2`;;

(* The certificates. An inequality x <= y is proved from an identity         *)
(* k * (y - x) = w with k > 0 and w a sum of products of squares, numerals   *)
(* and quantities already known to be nonnegative.                           *)

let BEAL_EDWARDS_CERT = prove
 (`!(k:real) (w:real) (x:real) (y:real).
        &0 < k /\ &0 <= w /\ k * (y - x) = w ==> x <= y`,
  ASM_SMT_TAC[REAL_LE_LMUL_EQ]);;

let BEAL_EDWARDS_POW4_POS = prove
 (`!x:real. &0 <= x pow 4`,
  GEN_TAC THEN SUBST1_TAC(REAL_RING `(x:real) pow 4 = (x pow 2) pow 2`) THEN
  REWRITE_TAC[REAL_LE_POW_2]);;

let rec BEAL_EDWARDS_POS_TAC:tactic = fun g ->
  (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
   MATCH_ACCEPT_TAC REAL_POS ORELSE
   MATCH_ACCEPT_TAC REAL_LE_POW_2 ORELSE
   MATCH_ACCEPT_TAC BEAL_EDWARDS_POW4_POS ORELSE
   (MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN BEAL_EDWARDS_POS_TAC) ORELSE
   (MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN BEAL_EDWARDS_POS_TAC) ORELSE
   (MATCH_MP_TAC REAL_POW_LE THEN BEAL_EDWARDS_POS_TAC)) g;;

let BEAL_EDWARDS_CERT_TAC (names:string list) : tactic =
  REPEAT CONJ_TAC THENL
   [REAL_ARITH_TAC;
    BEAL_EDWARDS_POS_TAC;
    MAP_EVERY EXPAND_TAC names THEN
    REWRITE_TAC[beal_edwards_n; beal_edwards_dot; beal_edwards_quarter_turn;
                beal_edwards_z; beal_edwards_y; beal_edwards_polar_coeff1;
                beal_edwards_polar_coeff2] THEN
    CONV_TAC(BINOP_CONV REAL_POLY_CONV) THEN REFL_TAC];;

let BEAL_EDWARDS_ANGULAR = prove
 (`!P:beal_edwards_point. beal_edwards_angular P`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:real`; `v:real`] THEN
  ABBREV_TAC `e = u pow 2 - v pow 2` THEN
  ABBREV_TAC `f:real = u * v` THEN
  ABBREV_TAC `d = beal_edwards_n (u,v) pow 2` THEN
  ABBREV_TAC `t:real = f * (e + f)` THEN
  ABBREV_TAC `a = &19 * t + &3 * d` THEN
  ABBREV_TAC `b = &9 * d - &22 * t` THEN
  ABBREV_TAC `c = d - &5 * t` THEN
  SUBGOAL_THEN `&0 <= a` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_EDWARDS_CERT THEN
    MAP_EVERY EXISTS_TAC
     [`&12`;
      `(&6 * e + &19 * f) pow 2 + &11 * f pow 2`] THEN
    BEAL_EDWARDS_CERT_TAC ["c"; "a"; "b"; "t"; "d"; "f"; "e"];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= b` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_EDWARDS_CERT THEN
    MAP_EVERY EXISTS_TAC
     [`&9`;
      `(&9 * e - &11 * f) pow 2 + &5 * f pow 2`] THEN
    BEAL_EDWARDS_CERT_TAC ["c"; "a"; "b"; "t"; "d"; "f"; "e"];
    ALL_TAC] THEN
  REWRITE_TAC[beal_edwards_angular; REAL_ABS_BOUNDS] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_EDWARDS_CERT THEN
    MAP_EVERY EXISTS_TAC
     [`&237`;
      `&64 * (&137 * a + &86 * b) * (d - &3 * t) pow 2`] THEN
    BEAL_EDWARDS_CERT_TAC ["c"; "a"; "b"; "t"; "d"; "f"; "e"];
    MATCH_MP_TAC BEAL_EDWARDS_CERT THEN
    MAP_EVERY EXISTS_TAC
     [`&13312053`;
      `&64 * (&103055 * a pow 3 + &312090 * a pow 2 * b + &154932 * a *
      b pow 2 + &1166 * b pow 3)`] THEN
    BEAL_EDWARDS_CERT_TAC ["c"; "a"; "b"; "t"; "d"; "f"; "e"];
    MATCH_MP_TAC BEAL_EDWARDS_CERT THEN
    MAP_EVERY EXISTS_TAC
     [`&493039`;
      `&768 * (&108622 * a pow 3 + &182493 * a pow 2 * b + &174984 * a *
      b pow 2 + &99979 * b pow 3) * t pow 2`] THEN
    BEAL_EDWARDS_CERT_TAC ["c"; "a"; "b"; "t"; "d"; "f"; "e"];
    MATCH_MP_TAC BEAL_EDWARDS_CERT THEN
    MAP_EVERY EXISTS_TAC
     [`&9231169197`;
      `&256 * (&1508882 * a pow 5 + &35592295 * a pow 4 * b + &71581880 *
      a pow 3 * b pow 2 + &66103520 * a pow 2 * b pow 3 + &32494630 * a *
      b pow 4 + &4052387 * b pow 5)`] THEN
    BEAL_EDWARDS_CERT_TAC ["c"; "a"; "b"; "t"; "d"; "f"; "e"];
    ASM_CASES_TAC `c <= &0` THENL
     [DISJ1_TAC THEN ABBREV_TAC `r = --c` THEN
      SUBGOAL_THEN `&0 <= r` ASSUME_TAC THENL
       [EXPAND_TAC "r" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC BEAL_EDWARDS_CERT THEN
      MAP_EVERY EXISTS_TAC
       [`&12167`;
        `&64 * (&7223 * r pow 3 + &9300 * r pow 2 * b + &1662 * r * b pow 2 +
        &13 * b pow 3)`] THEN
      BEAL_EDWARDS_CERT_TAC ["r"; "c"; "a"; "b"; "t"; "d"; "f"; "e"];
      DISJ2_TAC THEN
      SUBGOAL_THEN `&0 <= c` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC BEAL_EDWARDS_CERT THEN
      MAP_EVERY EXISTS_TAC
       [`&2839714`;
        `&784027 * a pow 5 + &32874625 * a pow 4 * c + &309774190 * a pow 3 *
        c pow 2 + &1308981410 * a pow 2 * c pow 3 + &2331254375 * a * c pow 4 +
        &495307373 * c pow 5`] THEN
      BEAL_EDWARDS_CERT_TAC ["c"; "a"; "b"; "t"; "d"; "f"; "e"]];
    MATCH_MP_TAC BEAL_EDWARDS_CERT THEN
    MAP_EVERY EXISTS_TAC
     [`&38950081`;
      `&256 * (&1405684 * a pow 4 + &7501264 * a pow 3 * b + &27020895 *
      a pow 2 * b pow 2 + &22737874 * a * b pow 3 + &5472625 * b pow 4) *
      t pow 2`] THEN
    BEAL_EDWARDS_CERT_TAC ["c"; "a"; "b"; "t"; "d"; "f"; "e"];
    MATCH_MP_TAC BEAL_EDWARDS_CERT THEN
    MAP_EVERY EXISTS_TAC
     [`&6241`;
      `&1658880 * (&5 * a pow 2 + &1840 * a * b + &773 * b pow 2) * t pow 4`]
      THEN
    BEAL_EDWARDS_CERT_TAC ["c"; "a"; "b"; "t"; "d"; "f"; "e"]]);;

let beal_edwards_size = new_definition
 `beal_edwards_size (P:beal_edwards_point) =
    max (abs(beal_edwards_z P) pow 5) (abs(beal_edwards_y P) pow 3)`;;

let BEAL_EDWARDS_SIZE_LOW = prove
 (`!P:beal_edwards_point.
        &10 pow 12 * beal_edwards_n P pow 30 <= beal_edwards_size P`,
  GEN_TAC THEN
  MP_TAC(SPEC_ALL BEAL_EDWARDS_ANGULAR) THEN
  ASSUME_TAC(SPEC_ALL BEAL_EDWARDS_N_NONNEG) THEN
  REWRITE_TAC[beal_edwards_angular; beal_edwards_size; REAL_LE_MAX] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  MATCH_MP_TAC MONO_OR THEN CONJ_TAC THEN DISCH_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&256 * beal_edwards_n P pow 6) pow 5` THEN
    ASM_SMT_TAC[REAL_POW_LE;
      REAL_POW_LE2];
    TRANS_TAC REAL_LE_TRANS `(&10000 * beal_edwards_n P pow 10) pow 3` THEN
    ASM_SMT_TAC[REAL_POW_LE;
      REAL_POW_LE2]]);;

let BEAL_EDWARDS_SIZE_HIGH = prove
 (`!P:beal_edwards_point.
        beal_edwards_size P <= &10 pow 13 * beal_edwards_n P pow 30`,
  GEN_TAC THEN
  MP_TAC(SPEC_ALL BEAL_EDWARDS_ANGULAR) THEN
  ASSUME_TAC(SPEC_ALL BEAL_EDWARDS_N_NONNEG) THEN
  REWRITE_TAC[beal_edwards_angular; beal_edwards_size; REAL_MAX_LE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&320 * beal_edwards_n P pow 6) pow 5` THEN
    ASM_SMT_TAC[REAL_POW_LE2; REAL_POW_LE];
    TRANS_TAC REAL_LE_TRANS `(&20736 * beal_edwards_n P pow 10) pow 3` THEN
    ASM_SMT_TAC[REAL_POW_LE2; REAL_POW_LE]]);;

let BEAL_EDWARDS_SIZE_COMPARE = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        &999 / &1000 * beal_edwards_n P <= beal_edwards_n Q
        ==> beal_edwards_size P <= &16 * beal_edwards_size Q`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&10 pow 13 * beal_edwards_n P pow 30` THEN
  REWRITE_TAC[BEAL_EDWARDS_SIZE_HIGH] THEN
  TRANS_TAC REAL_LE_TRANS `&16 * (&10 pow 12 * beal_edwards_n Q pow 30)` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&16 * (&10 pow 12 * (&999 / &1000 * beal_edwards_n
      P) pow 30)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE; BEAL_EDWARDS_N_NONNEG];
      ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE2; BEAL_EDWARDS_N_NONNEG]];
    ASM_SMT_TAC[BEAL_EDWARDS_SIZE_LOW]]);;

let BEAL_EDWARDS_N_LOW = prove
 (`!P:beal_edwards_point.
        &1 <= beal_edwards_size P ==> &36 / &100 <= beal_edwards_n P`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_EDWARDS_SIZE_HIGH) THEN
  SUBGOAL_THEN `&10 pow 13 * beal_edwards_n P pow 30 < &1` MP_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `&10 pow 13 * (&36 / &100) pow 30` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[BEAL_EDWARDS_N_NONNEG] THEN
      ASM_REAL_ARITH_TAC;
      CONV_TAC REAL_RAT_REDUCE_CONV];
    ASM_REAL_ARITH_TAC]);;

let BEAL_EDWARDS_N_HIGH = prove
 (`!P:beal_edwards_point.
        beal_edwards_size P <= &2 pow 270 ==> beal_edwards_n P <= &204`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_EDWARDS_SIZE_LOW) THEN
  SUBGOAL_THEN `&2 pow 270 < &10 pow 12 * beal_edwards_n P pow 30`
  MP_TAC THENL
   [TRANS_TAC REAL_LTE_TRANS `&10 pow 12 * &204 pow 30` THEN CONJ_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Estimates in a nearly reduced frame. The small tolerance 999/1000         *)
(* simplifies the minimization in Beal/beal_edwards_descent.ml.              *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_short_pair = new_definition
 `beal_edwards_short_pair (P:beal_edwards_point) (Q:beal_edwards_point) <=>
        beal_edwards_det P Q pow 2 = &1 /\
        &36 / &100 <= beal_edwards_n P /\
        &999 / &1000 * beal_edwards_n P <= beal_edwards_n Q /\
        abs(beal_edwards_dot P Q) <= &1 / &2 * beal_edwards_n P`;;

let BEAL_EDWARDS_SHORT_PAIR_POS = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_short_pair P Q ==> &0 < beal_edwards_n P`,
  REWRITE_TAC[beal_edwards_short_pair] THEN REAL_ARITH_TAC);;

let BEAL_EDWARDS_SHORT_PAIR_GRAM_LE = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_short_pair P Q
        ==> beal_edwards_n P * beal_edwards_n Q <=
            &1 + (&1 / &2 * beal_edwards_n P) pow 2`,
  ASM_SMT_TAC[beal_edwards_short_pair; BEAL_EDWARDS_GRAM; REAL_LE_LADD;
    REAL_LE_SQUARE_ABS]);;

let BEAL_EDWARDS_SHORT_PAIR_HIGH = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_short_pair P Q ==> beal_edwards_n P <= &1156 / &1000`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_EDWARDS_SHORT_PAIR_GRAM_LE) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [beal_edwards_short_pair]) THEN
  MP_TAC(SPEC_ALL BEAL_EDWARDS_N_NONNEG) THEN
  SPEC_TAC(`beal_edwards_n Q`,`q:real`) THEN
  SPEC_TAC(`beal_edwards_n P`,`p:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:real`; `&999 / &1000 * p`; `q:real`] REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`&1156 / &1000`; `p:real`; `&1156 / &1000`; `p:real`]
    REAL_LT_MUL2) THEN
  ASM_SMT_TAC[]);;

let BEAL_EDWARDS_SHORT_PAIR_HIGH2 = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_short_pair P Q ==> beal_edwards_n Q <= &31 / &10`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_EDWARDS_SHORT_PAIR_GRAM_LE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_EDWARDS_SHORT_PAIR_HIGH) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [beal_edwards_short_pair]) THEN
  SPEC_TAC(`beal_edwards_n Q`,`q:real`) THEN
  SPEC_TAC(`beal_edwards_n P`,`p:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`q:real`; `&31 / &10`; `p:real`] REAL_LE_LMUL_EQ) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`p:real`; `p:real`; `&1156 / &1000`] REAL_LE_LMUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN ASM_REAL_ARITH_TAC);;

let BEAL_EDWARDS_SHORT_PAIR_BOUNDZ = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_short_pair P Q ==> abs(beal_edwards_z P) <= &768`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_EDWARDS_ANGULAR) THEN
  REWRITE_TAC[beal_edwards_angular] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(REAL_ARITH `(b:real) <= c ==> a <= b ==> a <= c`) THEN
  TRANS_TAC REAL_LE_TRANS `&320 * (&1156 / &1000) pow 6` THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC REAL_RAT_REDUCE_CONV] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[BEAL_EDWARDS_N_NONNEG] THEN
  ASM_MESON_TAC[BEAL_EDWARDS_SHORT_PAIR_HIGH]);;

let BEAL_EDWARDS_SHORT_PAIR_BOUNDY = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_short_pair P Q ==> abs(beal_edwards_y P) <= &90000`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_EDWARDS_ANGULAR) THEN
  REWRITE_TAC[beal_edwards_angular] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MATCH_MP_TAC(REAL_ARITH `(b:real) <= c ==> a <= b ==> a <= c`) THEN
  TRANS_TAC REAL_LE_TRANS `&20736 * (&1156 / &1000) pow 10` THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC REAL_RAT_REDUCE_CONV] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[BEAL_EDWARDS_N_NONNEG] THEN
  ASM_MESON_TAC[BEAL_EDWARDS_SHORT_PAIR_HIGH]);;

let BEAL_EDWARDS_ABS_DET = prove
 (`!d:real. d pow 2 = &1 ==> abs d = &1`,
  GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (REAL_RING
   `d pow 2 = &1 ==> d = &1 \/ d = -- &1`)) THEN
  REAL_ARITH_TAC);;

let BEAL_EDWARDS_BOUNDB_IDENT = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_n P * beal_edwards_polar_coeff1 P Q =
        beal_edwards_det P Q *
        beal_edwards_polar_coeff1 P (beal_edwards_quarter_turn P) +
        beal_edwards_dot P Q * beal_edwards_z P`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_n; beal_edwards_dot;
              beal_edwards_quarter_turn] THEN
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_SHORT_PAIR_BOUNDB = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_short_pair P Q
        ==> &2 * abs(beal_edwards_polar_coeff1 P Q) <=
            &600 + abs(beal_edwards_z P)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_EDWARDS_SHORT_PAIR_HIGH) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_EDWARDS_SHORT_PAIR_POS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_edwards_short_pair]) THEN
  SUBGOAL_THEN
   `beal_edwards_n P * abs(beal_edwards_polar_coeff1 P Q) <=
    &144 * beal_edwards_n P pow 6 +
    (&1 / &2 * beal_edwards_n P) * abs(beal_edwards_z P)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `beal_edwards_n P * abs(beal_edwards_polar_coeff1 P Q) =
      abs(beal_edwards_n P * beal_edwards_polar_coeff1 P Q)`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[BEAL_EDWARDS_BOUNDB_IDENT] THEN
    MATCH_MP_TAC(REAL_ARITH
     `abs a <= x /\ abs b <= y ==> abs(a + b) <= x + y`) THEN
    ASM_SMT_TAC[REAL_ABS_MUL; BEAL_EDWARDS_ABS_DET; REAL_LE_RMUL;
      BEAL_EDWARDS_ANGULAR; beal_edwards_angular; REAL_LE_SQUARE_ABS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_edwards_n P`; `beal_edwards_n P pow 5`; `(&1156 / &1000) pow 5`]
   REAL_LE_LMUL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&2 * abs(beal_edwards_polar_coeff1 P Q)`;
    `&600 + abs(beal_edwards_z P)`; `beal_edwards_n P`] REAL_LE_LMUL_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REAL_ARITH_TAC);;

let BEAL_EDWARDS_BOUNDC_IDENT = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_n P pow 2 * beal_edwards_polar_coeff2 P Q =
        beal_edwards_det P Q pow 2 *
        beal_edwards_polar_coeff2 P (beal_edwards_quarter_turn P) +
        &2 * beal_edwards_dot P Q * beal_edwards_n P *
        beal_edwards_polar_coeff1 P Q -
        beal_edwards_dot P Q pow 2 * beal_edwards_z P`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_n; beal_edwards_dot;
              beal_edwards_quarter_turn] THEN
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_SHORT_PAIR_BOUNDC = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_short_pair P Q
        ==> abs(beal_edwards_polar_coeff2 P Q) <=
            abs(beal_edwards_polar_coeff1 P Q) + &2 * abs(beal_edwards_z P)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_EDWARDS_SHORT_PAIR_POS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_edwards_short_pair]) THEN
  SUBGOAL_THEN
   `beal_edwards_n P pow 2 * abs(beal_edwards_polar_coeff2 P Q) <=
    abs(beal_edwards_polar_coeff2 P (beal_edwards_quarter_turn P)) +
    &2 * (&1 / &2 * beal_edwards_n P) * beal_edwards_n P *
    abs(beal_edwards_polar_coeff1 P Q) +
    (&1 / &2 * beal_edwards_n P) pow 2 * abs(beal_edwards_z P)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `beal_edwards_n P pow 2 * abs(beal_edwards_polar_coeff2 P Q) =
      abs(beal_edwards_n P pow 2 * beal_edwards_polar_coeff2 P Q)`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW; REAL_POW2_ABS]; ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_EDWARDS_BOUNDC_IDENT; REAL_MUL_LID] THEN
    MATCH_MP_TAC(REAL_ARITH
     `abs b <= y /\ abs c <= w ==> abs(a + b - c) <= abs a + y + w`) THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_POW;
      REAL_ARITH `&0 < x ==> abs x = x`] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL; REAL_LE_SQUARE_ABS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&36 / &100) pow 2 * abs(beal_edwards_z P) <=
    beal_edwards_n P pow 2 * abs(beal_edwards_z P)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`abs(beal_edwards_polar_coeff2 P Q)`;
    `abs(beal_edwards_polar_coeff1 P Q) + &2 * abs(beal_edwards_z P)`;
    `beal_edwards_n P pow 2`] REAL_LE_LMUL_EQ) THEN
  ASM_SMT_TAC[REAL_POW_LT; BEAL_EDWARDS_ANGULAR; beal_edwards_angular;
    REAL_LE_SQUARE_ABS]);;

let BEAL_EDWARDS_N_ADD = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_n (beal_edwards_add P Q) =
        beal_edwards_n P + beal_edwards_n Q + &2 * beal_edwards_dot P Q`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_add; beal_edwards_n;
              beal_edwards_dot] THEN
  REAL_ARITH_TAC);;

let BEAL_EDWARDS_SHORT_PAIR_SIZE_PLUS = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_short_pair P Q
        ==> beal_edwards_size Q <=
            &16 * beal_edwards_size (beal_edwards_add P Q)`,
  ASM_SMT_TAC[beal_edwards_short_pair; BEAL_EDWARDS_SIZE_COMPARE;
    BEAL_EDWARDS_N_ADD]);;

let BEAL_EDWARDS_N_SUB = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_n (beal_edwards_add (beal_edwards_dil (-- &1) P) Q) =
        beal_edwards_n P + beal_edwards_n Q - &2 * beal_edwards_dot P Q`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_add; beal_edwards_dil;
              beal_edwards_n; beal_edwards_dot] THEN
  REAL_ARITH_TAC);;

let BEAL_EDWARDS_SHORT_PAIR_SIZE_MINUS = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_short_pair P Q
        ==> beal_edwards_size Q <=
            &16 * beal_edwards_size
                    (beal_edwards_add (beal_edwards_dil (-- &1) P) Q)`,
  ASM_SMT_TAC[beal_edwards_short_pair; BEAL_EDWARDS_SIZE_COMPARE;
    BEAL_EDWARDS_N_SUB]);;

let BEAL_EDWARDS_DET_COMB = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point) (m:real) (n:real).
        beal_edwards_det
          (beal_edwards_add (beal_edwards_dil m P) (beal_edwards_dil n Q)) Q =
        m * beal_edwards_det P Q /\
        beal_edwards_det P
          (beal_edwards_add (beal_edwards_dil m P) (beal_edwards_dil n Q)) =
        n * beal_edwards_det P Q`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_SHORT_PAIR_BOX = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point) (m:real) (n:real).
        beal_edwards_short_pair P Q /\
        beal_edwards_size
          (beal_edwards_add (beal_edwards_dil m P) (beal_edwards_dil n Q)) <=
        &2 pow 270
        ==> abs m < &26 /\ abs n < &16`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o MATCH_MP BEAL_EDWARDS_N_HIGH)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_EDWARDS_SHORT_PAIR_HIGH) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_EDWARDS_SHORT_PAIR_HIGH2) THEN
  FIRST_X_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [beal_edwards_short_pair]) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`beal_edwards_add (beal_edwards_dil m P) (beal_edwards_dil n Q)`;
      `Q:beal_edwards_point`] BEAL_EDWARDS_DET_SQ_LE) THEN
    ASM_REWRITE_TAC[BEAL_EDWARDS_DET_COMB; REAL_POW_MUL; REAL_MUL_RID] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`beal_edwards_n
        (beal_edwards_add (beal_edwards_dil m P) (beal_edwards_dil n Q))`;
      `&204`; `beal_edwards_n Q`; `&31 / &10`] REAL_LE_MUL2) THEN
    ASM_REWRITE_TAC[BEAL_EDWARDS_N_NONNEG] THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `abs m < abs(&26) ==> abs m < &26`) THEN
    REWRITE_TAC[REAL_LT_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL
     [`P:beal_edwards_point`;
      `beal_edwards_add (beal_edwards_dil m P) (beal_edwards_dil n Q)`]
     BEAL_EDWARDS_DET_SQ_LE) THEN
    ASM_REWRITE_TAC[BEAL_EDWARDS_DET_COMB; REAL_POW_MUL; REAL_MUL_RID] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`beal_edwards_n P`; `&1156 / &1000`;
      `beal_edwards_n
        (beal_edwards_add (beal_edwards_dil m P) (beal_edwards_dil n Q))`;
      `&204`] REAL_LE_MUL2) THEN
    ASM_REWRITE_TAC[BEAL_EDWARDS_N_NONNEG] THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `abs n < abs(&16) ==> abs n < &16`) THEN
    REWRITE_TAC[REAL_LT_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC]);;
