(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,k), k >= 11: what a certificate         *)
(* proves. This file states the mathematical content of the check of a       *)
(* certificate as deductive lemmas about one form f, one exponent m and a    *)
(* hypothetical solution t, shaped so that a proof by inference instantiates *)
(* them with numerals and discharges only closed arithmetic.                 *)
(*                                                                           *)
(* THE CHECK FOR ONE FORM f AND ONE EXPONENT m, to refute a case f m t       *)
(* (z = disc f, T = |z|^m; the certificate data are the vectors p and the    *)
(* exponents of the powers of two L, U):                                     *)
(*  0. BEAL_MORDELL_CERT_NECESSARY, _CERT_CONTENT, _CERT_EXPONENT and        *)
(*     BEAL_MORDELL_CASE_BOX (Beal/beal_mordell_key.ml) dismiss the forms    *)
(*     and exponents that cannot occur.                                      *)
(*  1. Lines. BEAL_MORDELL_LINES gives a line r of t among (1,0), (0,1),     *)
(*     (1,1), (1,-1); BEAL_MORDELL_CERT_LINE refutes r unless                *)
(*     T == +-F(r) (mod 9), and unless 3 does not divide H(r) when 3 | z.    *)
(*     If 3 does not divide z, one chain (step 2 with k = 3) serves all      *)
(*     surviving lines; if 3 | z there is one chain per surviving line r,    *)
(*     and k = 1 may be used for a witness p with 3 | det(p,r)               *)
(*     (BEAL_MORDELL_LINE_DET_DVD), k = 3 otherwise.                         *)
(*  2. Witness. For a primitive p with |F(p)| <> T and a common divisor n    *)
(*     of T and F(p) that is coprime to H(p), n divides 3 k^m det(p,t)       *)
(*     (BEAL_MORDELL_CERT_DIVIDES); splitting n = g M and 3 k^m = g e with   *)
(*     M coprime to e gives M | det(p,t) (the witness lemmas of              *)
(*     Beal/beal_mordell_certificate_lemmas_b.ml), and det(p,t) <> 0         *)
(*     (BEAL_MORDELL_CERT_NONZERO). No gcd with the power 3 (k H)^m (of up   *)
(*     to 6471 bits) is needed.                                              *)
(*  3. Radial step. beal_mordell_radial f m L p M (a closed inequality)      *)
(*     gives L < H(t) (BEAL_MORDELL_CERT_RADIAL); for z < 0 the inequality   *)
(*     H(p) L < |z| M^2 suffices (BEAL_MORDELL_CERT_RADIAL_NEG).             *)
(*  4. Band step, from L < H(t) to U < H(t): for z >= 0 one witness with     *)
(*     beal_mordell_angular f m L U p M (BEAL_MORDELL_CERT_ANGULAR_POS);     *)
(*     for z < 0 three witnesses p, q, r with                                *)
(*     h(p,q) h(q,r) h(r,p) <= 0 (BEAL_MORDELL_CERT_ANGULAR_NEG).            *)
(*  5. End: a bound 2^64 <= L < H(t) contradicts BEAL_MORDELL_CERT_UPPER.    *)
(* In the certificate data 68,559 of the 74,735 chains end after step 3      *)
(* (L = 2^64 at once), the others have 1 to 6 bands.                         *)
(*                                                                           *)
(* Encoding. M is an integer divisor of det(p,t); the conditions are stated  *)
(* with T = |z|^m written out; p primitive is coprime(FST p,SND p); the      *)
(* residues modulo 9 are congruences. The sizes of the arithmetic and the    *)
(* cheaper sound reformulations are described in                             *)
(* Beal/beal_mordell_certificate.ml.                                         *)
(*                                                                           *)
(* Needs: Beal/beal_mordell_cubic.ml, Beal/beal_mordell_equations.ml,        *)
(* Beal/beal_mordell_bounds.ml, Beal/beal_mordell_congruence.ml,             *)
(* Beal/beal_mordell_key.ml.                                                 *)
(* Used in Beal/beal_mordell_certificate_lemmas_a.ml,                        *)
(* Beal/beal_mordell_certificate_lemmas_b.ml and                             *)
(* Beal/beal_mordell_certificate_tools_b.ml (the COMPUTATION).               *)
(* Priority: num; integers annotated.                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 17 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_mordell_cubic.ml";;
needs "Beal/beal_mordell_equations.ml";;
needs "Beal/beal_mordell_bounds.ml";;
needs "Beal/beal_mordell_congruence.ml";;
needs "Beal/beal_mordell_key.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The two closed inequalities of a certificate: the radial and the angular  *)
(* comparison, with a divisor M of det(p,t).                                 *)
(* ------------------------------------------------------------------------- *)

let beal_mordell_radial = new_definition
 `beal_mordell_radial (f:int#int#int#int#int) (m:num) (L:int)
                      (p:int#int) (M:int) <=>
        beal_mordell_score f p *
        (L pow 3 +
         (beal_mordell_disc f + abs(beal_mordell_disc f)) *
         (abs(beal_mordell_disc f) pow m) pow 2)
        < (abs(beal_mordell_disc f) * M pow 2) pow 3`;;

let beal_mordell_angular = new_definition
 `beal_mordell_angular (f:int#int#int#int#int) (m:num) (L:int) (U:int)
                       (p:int#int) (M:int) <=>
        &2 * (L pow 2 * U * beal_mordell_fval f p pow 2 +
              (abs(beal_mordell_disc f) pow m) pow 2 *
              beal_mordell_score f p)
        < (M * L * beal_mordell_hval f p) pow 2`;;

(* ------------------------------------------------------------------------- *)
(* Step 0: what a case implies about the form and the exponent.              *)
(* ------------------------------------------------------------------------- *)

(* The necessary conditions, without the content *)

let BEAL_MORDELL_CERT_NECESSARY = prove
 (`!a b c d B m t.
        beal_mordell_case (a,b,c,d,B) m t
        ==> &2 <= abs(beal_mordell_disc (a,b,c,d,B)) /\
            &3 * beal_mordell_hess_a (a,b,c,d,B) pow 2 <=
            &4 * abs(beal_mordell_disc (a,b,c,d,B)) /\
            &27 * a pow 4 <= &256 * abs(beal_mordell_disc (a,b,c,d,B)) /\
            5 <= m /\
            abs(beal_mordell_disc (a,b,c,d,B)) pow (2 * m + 1) <= &2 pow 167`,
  ASM_SMT_TAC[BEAL_MORDELL_CASE_ALT; beal_mordell_normal]);;

(* The content, as it is used: a common divisor of A, B, C is a unit *)

let BEAL_MORDELL_CERT_CONTENT = prove
 (`!a b c d B m t n.
        beal_mordell_case (a,b,c,d,B) m t /\
        n divides beal_mordell_hess_a (a,b,c,d,B) /\
        n divides B /\
        n divides beal_mordell_hess_c (a,b,c,d,B)
        ==> n divides &1`,
  ASM_SMT_TAC[BEAL_MORDELL_CONTENT; INT_DIVIDES_GCD]);;

(* The exponents of a form are bounded. With numerals y and j this turns one *)
(* closed fact 2^167 < y^(2j+1) into m < j for every discriminant of         *)
(* absolute value x >= y.                                                    *)

let BEAL_MORDELL_CERT_EXPONENT = prove
 (`!(x:int) (y:int) m j.
        &2 <= y /\ y <= x /\
        &2 pow 167 < y pow (2 * j + 1) /\
        x pow (2 * m + 1) <= &2 pow 167
        ==> m < j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:int) pow (2 * j + 1) <= x pow (2 * m + 1)` MP_TAC THENL
   [TRANS_TAC INT_LE_TRANS `(y:int) pow (2 * m + 1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC INT_POW_MONO THEN ASM_ARITH_TAC;
      MATCH_MP_TAC INT_POW_LE2 THEN ASM_INT_ARITH_TAC];
    ASM_INT_ARITH_TAC]);;

let BEAL_MORDELL_CERT_UPPER = prove
 (`!f m t. beal_mordell_case f m t
           ==> beal_mordell_hval f t <= &2 pow 64`,
  SIMP_TAC[BEAL_MORDELL_CASE_ALT]);;

(* ------------------------------------------------------------------------- *)
(* Step 1: the sieve modulo 9 and 3 for a line.                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERT_LINE = prove
 (`!f m t r.
        beal_mordell_case f m t /\ beal_mordell_line t r
        ==> ((abs(beal_mordell_disc f) pow m == beal_mordell_fval f r)
             (mod &9) \/
             (abs(beal_mordell_disc f) pow m == --(beal_mordell_fval f r))
             (mod &9)) /\
            (&3 divides beal_mordell_disc f
             ==> ~(&3 divides beal_mordell_hval f r))`,
  ASM_SMT_TAC[BEAL_MORDELL_LINE_MOD9; BEAL_MORDELL_CASE_ALT;
    BEAL_MORDELL_MOD3]);;

(* ------------------------------------------------------------------------- *)
(* Step 2: the lower bound for |det(p,t)| from a divisor certificate         *)
(* (without gcd, DIV or the power (k H)^m).                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_DET_SWAP = prove
 (`!p q. beal_mordell_det q p = --(beal_mordell_det p q)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_mordell_det] THEN INT_ARITH_TAC);;

let BEAL_MORDELL_CERT_NONZERO = prove
 (`!f m t p.
        beal_mordell_case f m t /\
        coprime(FST p,SND p) /\
        ~(abs(beal_mordell_fval f p) = abs(beal_mordell_disc f) pow m)
        ==> ~(beal_mordell_det p t = &0)`,
  ASM_SMT_TAC[BEAL_MORDELL_CASE_ALT; BEAL_MORDELL_COLLINEAR_DVD;
    BEAL_MORDELL_DET_SWAP; INT_DIVIDES_ANTISYM_ABS; INT_ABS_POW]);;

let BEAL_MORDELL_CERT_DIVIDES = prove
 (`!f m t p (k:int) (n:int).
        beal_mordell_case f m t /\
        &3 divides k * beal_mordell_det p t /\
        n divides abs(beal_mordell_disc f) pow m /\
        n divides beal_mordell_fval f p /\
        coprime(n,beal_mordell_hval f p)
        ==> n divides &3 * k pow m * beal_mordell_det p t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_MORDELL_DET_CONGRUENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_MORDELL_CASE_ALT];
    REWRITE_TAC[INT_POW_MUL] THEN DISCH_TAC THEN
    MATCH_MP_TAC INT_COPRIME_DIVPROD THEN
    EXISTS_TAC `beal_mordell_hval f p pow m` THEN
    ASM_SMT_TAC[INT_COPRIME_POW]]);;

(* ------------------------------------------------------------------------- *)
(* Steps 3 and 4: the archimedean tests.                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERT_ABS = prove
 (`!(M:int) (x:int).
        M divides x /\ ~(x = &0)
        ==> &(num_of_int(abs M)) <= abs x /\
            &(num_of_int(abs M)):int = abs M`,
  ASM_SMT_TAC[INT_DIVIDES_LE]);;

let BEAL_MORDELL_CERT_RADIAL = prove
 (`!f m t p (L:int) (M:int).
        beal_mordell_case f m t /\
        M divides beal_mordell_det p t /\ ~(beal_mordell_det p t = &0) /\
        beal_mordell_radial f m L p M
        ==> L < beal_mordell_hval f t`,
  ASM_SMT_TAC[beal_mordell_radial; BEAL_MORDELL_RADIAL; BEAL_MORDELL_CERT_ABS;
    BEAL_MORDELL_CASE_ALT; INT_POW2_ABS]);;

(* For negative discriminant the score is H(p)^3 and the radial inequality   *)
(* is the cube of a small one.                                               *)

let BEAL_MORDELL_CERT_RADIAL_NEG = prove
 (`!f m t p (L:int) (M:int).
        beal_mordell_case f m t /\
        beal_mordell_disc f < &0 /\
        M divides beal_mordell_det p t /\ ~(beal_mordell_det p t = &0) /\
        beal_mordell_hval f p * L < abs(beal_mordell_disc f) * M pow 2
        ==> L < beal_mordell_hval f t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_MORDELL_CERT_RADIAL THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `p:int#int`; `M:int`] THEN
  ASM_REWRITE_TAC[beal_mordell_radial; beal_mordell_score] THEN
  SUBGOAL_THEN `beal_mordell_disc f + abs(beal_mordell_disc f) = &0`
  SUBST1_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_MUL_LZERO; INT_ADD_RID; GSYM INT_POW_MUL] THEN
  MATCH_MP_TAC INT_POW_LT2_ODD THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let BEAL_MORDELL_CERT_FAR = prove
 (`!f m t p (L:int) (U:int) (M:int).
        beal_mordell_case f m t /\
        &0 <= L /\ L < beal_mordell_hval f t /\ beal_mordell_hval f t <= U /\
        M divides beal_mordell_det p t /\ ~(beal_mordell_det p t = &0) /\
        beal_mordell_angular f m L U p M
        ==> beal_mordell_far f t p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_mordell_angular] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_MORDELL_ANGULAR THEN
  MAP_EVERY EXISTS_TAC [`L:int`; `U:int`; `num_of_int(abs(M:int))`] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [BEAL_MORDELL_CASE_ALT]) THEN
  ASM_SIMP_TAC[BEAL_MORDELL_CERT_ABS] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW2_ABS] THEN
  REWRITE_TAC[INT_ABS_MUL; INT_ABS_ABS] THEN
  REWRITE_TAC[GSYM INT_ABS_MUL] THEN ASM_SIMP_TAC[INT_POW2_ABS]);;

(* Band step for discriminant >= 0: one witness *)

let BEAL_MORDELL_CERT_ANGULAR_POS = prove
 (`!f m t p (L:int) (U:int) (M:int).
        beal_mordell_case f m t /\
        &0 <= beal_mordell_disc f /\
        &0 <= L /\ L < beal_mordell_hval f t /\
        M divides beal_mordell_det p t /\ ~(beal_mordell_det p t = &0) /\
        beal_mordell_angular f m L U p M
        ==> U < beal_mordell_hval f t`,
  ASM_SMT_TAC[INT_NOT_LE; BEAL_MORDELL_CERT_FAR; BEAL_MORDELL_FAR_NEG]);;

(* Band step in general (used for discriminant < 0): three witnesses whose   *)
(* Hessian products have a non-positive product.                             *)

let BEAL_MORDELL_CERT_ANGULAR_NEG = prove
 (`!f m t p q r (L:int) (U:int) (M1:int) (M2:int) (M3:int).
        beal_mordell_case f m t /\
        &0 <= L /\ L < beal_mordell_hval f t /\
        M1 divides beal_mordell_det p t /\ ~(beal_mordell_det p t = &0) /\
        beal_mordell_angular f m L U p M1 /\
        M2 divides beal_mordell_det q t /\ ~(beal_mordell_det q t = &0) /\
        beal_mordell_angular f m L U q M2 /\
        M3 divides beal_mordell_det r t /\ ~(beal_mordell_det r t = &0) /\
        beal_mordell_angular f m L U r M3 /\
        beal_mordell_hdot f p q * beal_mordell_hdot f q r *
        beal_mordell_hdot f r p <= &0
        ==> U < beal_mordell_hval f t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_MORDELL_FAR_TRIPLE) THEN
  ASM_SMT_TAC[BEAL_MORDELL_CERT_FAR]);;
