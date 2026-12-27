(* ========================================================================= *)
(* The supplementary laws of quadratic reciprocity, from the Legendre        *)
(* symbols of Library/jacobi.ml: -1 is a square modulo an odd prime p iff    *)
(* p = 1 (mod 4), and 2 is iff p = +-1 (mod 8) (QUADRATIC_RESIDUE_MINUS1,    *)
(* QUADRATIC_RESIDUE_TWO). Also: odd squares are 1 modulo 8                  *)
(* (INT_ODD_SQUARE_MOD8), and if v^2 = a u^2 modulo q with u prime to q,     *)
(* then a is a square modulo q (SGA_QR_TRANSFER).                            *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 59 theorems of this file are kept.   *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/mazur3.ml";;

(* ------------------------------------------------------------------------- *)
(* Library/jacobi.ml (Jacobi symbols and quadratic reciprocity) is written   *)
(* for HOL Light's default settings: load it with num priority and type      *)
(* invention allowed, then restore the interface and the flag exactly.       *)
(* ------------------------------------------------------------------------- *)

let sjl_iface = !the_interface;;
let sjl_tie = !type_invention_error;;
type_invention_error := false;;
prioritize_num();;
needs "Library/jacobi.ml";;
the_interface := sjl_iface;;
type_invention_error := sjl_tie;;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_genocchi_iface = !the_interface;;
let ellport_genocchi_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The supplementary laws of quadratic reciprocity, from the Legendre        *)
(* symbols of Library/jacobi.ml.                                             *)
(* ------------------------------------------------------------------------- *)

(* The Legendre symbol of an integer modulo a prime (JACOBI_PRIME on Z).    *)

let SQR_INT_JACOBI_PRIME = prove
 (`!p a:int.
        prime p
        ==> int_jacobi(a,&p) =
            if &p divides a then &0
            else if ?x:int. (x pow 2 == a) (mod &p) then &1 else --(&1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `?r. a rem &p = &r` (X_CHOOSE_TAC `r:num`) THENL
   [EXISTS_TAC `num_of_int(a rem &p)` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&p divides (a:int) <=> p divides r)` SUBST1_TAC THENL
   [ASM_SMT_TAC[num_divides; INT_REM_EQ_0; INT_REM_REM];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM INT_JACOBI_REM] THEN
  ONCE_REWRITE_TAC[GSYM INT_CONG_RREM] THEN
  ASM_SIMP_TAC[INT_JACOBI_NUMS; INT_OF_NUM_POWER_RESIDUE; JACOBI_PRIME]);;

let QUADRATIC_RESIDUE_TWO = prove
 (`!p. prime p /\ ~(p = 2)
      ==> ((?x:int. (x pow 2 == &2) (mod &p)) <=>
           (p == 1) (mod 8) \/ (p == 7) (mod 8))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `&2:int`] SQR_INT_JACOBI_PRIME) THEN
  ASM_SIMP_TAC[INT_JACOBI_OF_2; INT_ABS_NUM; GSYM num_divides;
                  GSYM num_congruent; DIVIDES_PRIME_PRIME; PRIME_2] THEN
  ASM_SMT_TAC[]);;

let QUADRATIC_RESIDUE_MINUS1 = prove
 (`!p. prime p /\ ~(p = 2)
      ==> ((?x:int. (x pow 2 + &1 == &0) (mod &p)) <=> (p == 1) (mod 4))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&p divides --(&1):int) /\ ~(&2 divides &p:int)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_DIVIDES_RNEG; GSYM num_divides; DIVIDES_ONE;
      DIVIDES_PRIME_PRIME; PRIME_2] THEN ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGER_RULE
   `!x n:int. (x + &1 == &0) (mod n) <=> (x == --(&1)) (mod n)`] THEN
  ASM_SMT_TAC[SQR_INT_JACOBI_PRIME; INT_JACOBI_MINUS1; num_congruent]);;

(* Odd squares are 1 modulo 8.                                               *)

let INT_ODD_SQUARE_MOD8 = prove
 (`!x:int. ~(&2 divides x) ==> (x pow 2 == &1) (mod &8)`,
  ASM_SMT_TAC[SRA_INT_ODD_SQUARE; int_congruent]);;

(* ------------------------------------------------------------------------- *)
(* If v^2 = a u^2 modulo q with u prime to q, then a is a square modulo q.   *)
(* ------------------------------------------------------------------------- *)

let SGA_P3MOD8 = prove
 (`!p. (p == 3) (mod 8)
       ==> ~(p = 2) /\ ~(p = 0) /\ ~((p == 1) (mod 8)) /\
           ~((p == 7) (mod 8)) /\ ~((p == 1) (mod 4))`,
  GEN_TAC THEN REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN SUBGOAL_THEN `p MOD 4 = 3` MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(SPECL [`p:num`; `4`; `2`] MOD_MOD)] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    UNDISCH_TAC `p MOD 8 = 3` THEN ARITH_TAC]);;

let SGA_QR_TRANSFER = prove
 (`!q a u v:int.
        coprime(u,q) /\ (v pow 2 == a * u pow 2) (mod q)
        ==> ?x:int. (x pow 2 == a) (mod q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`u:int`; `&1:int`; `q:int`] INT_CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `w:int`) THEN
  EXISTS_TAC `v * w:int` THEN
  MAP_EVERY UNDISCH_TAC
   [`(v pow 2 == a * u pow 2) (mod (q:int))`;
    `(u * w == &1) (mod (q:int))`] THEN
  CONV_TAC INTEGER_RULE);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_genocchi_iface;;
type_invention_error := ellport_genocchi_tie;;
