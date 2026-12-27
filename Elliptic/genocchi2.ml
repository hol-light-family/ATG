(* ========================================================================= *)
(* Quadratic reciprocity for distinct odd primes p and q, in the form of the *)
(* solvability of x^2 = p (mod q) and x^2 = q (mod p)                        *)
(* (QUADRATIC_RECIPROCITY), from Library/jacobi.ml.                          *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 68 theorems of this file are kept.   *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/genocchi.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_genocchi2_iface = !the_interface;;
let ellport_genocchi2_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Quadratic reciprocity.                                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Quadratic reciprocity for distinct odd primes p and q, in the form of the *)
(* solvability of x^2 = p (mod q) and x^2 = q (mod p), from JACOBI_PRIME and *)
(* JACOBI_RECIPROCITY in Library/jacobi.ml.                                  *)
(* ------------------------------------------------------------------------- *)

let SRY_ODD_MOD4 = prove
 (`!n. ODD n ==> ((n == 3) (mod 4) <=> ODD((n - 1) DIV 2))`,
  GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST1_TAC o
    REWRITE_RULE[ODD_EXISTS; ADD1]) THEN
  REWRITE_TAC[ARITH_RULE `((2 * r + 1) - 1) DIV 2 = r`] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `s:num` SUBST1_TAC)
   (REWRITE_RULE[EVEN_EXISTS; ODD_EXISTS; ADD1]
     (SPEC `r:num` EVEN_OR_ODD)) THEN
  REWRITE_TAC[ARITH_RULE `2 * 2 * s + 1 = (s:num) * 4 + 1`;
    ARITH_RULE `2 * (2 * s + 1) + 1 = (s:num) * 4 + 3`; CONG; MOD_MULT_ADD;
    ODD_ADD; ODD_MULT; ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let SRY_SIGN = prove
 (`!A B a b.
        (if A then &1 else --(&1)):int =
        --(&1) pow (b * a) * (if B then &1 else --(&1))
        ==> ((A <=> B) <=> ~(ODD a /\ ODD b))`,
  ASM_SMT_TAC[INT_POW_NEG; INT_POW_ONE; EVEN_MULT]);;

let QUADRATIC_RECIPROCITY = prove
 (`!p q. prime p /\ prime q /\ ~(p = q) /\ ~(p = 2) /\ ~(q = 2)
        ==> (((?x:int. (x pow 2 == &p) (mod &q)) <=>
              (?x:int. (x pow 2 == &q) (mod &p))) <=>
             ~((p == 3) (mod 4) /\ (q == 3) (mod 4)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ODD p /\ ODD q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_POWER_RESIDUE; SRY_ODD_MOD4] THEN
  MATCH_MP_TAC SRY_SIGN THEN
  MP_TAC(SPECL [`q:num`; `p:num`] JACOBI_RECIPROCITY) THEN
  ASM_SIMP_TAC[JACOBI_PRIME; DIVIDES_PRIME_PRIME; DISTINCT_PRIME_COPRIME]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_genocchi2_iface;;
type_invention_error := ellport_genocchi2_tie;;
