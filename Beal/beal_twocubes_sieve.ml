(* ========================================================================= *)
(* Beal's conjecture, signature (3,3,k): the finite check of the             *)
(* split-modulus sieve, as mathematics.                                      *)
(*                                                                           *)
(* The check is stated in the form in which the rest of the proof uses it:   *)
(*                                                                           *)
(* - beal_twocubes_local n e A B: the congruences that the coordinates       *)
(*   (A,B) of a solution with exponent n and case e satisfy modulo every     *)
(*   integer p and for every w with w^2 + w + 1 = 0 (mod p): with            *)
(*   r = 1 + 2 w (the image of sqrt(-3)),                                    *)
(*      r^e ((A + B r)^n + (-1)^e (A - B r)^n) = -(3^(e (n-1)) t^n) (mod p)  *)
(*   for some t (a solution has t = 2 s: BEAL_TWOCUBES_RESIDUE in            *)
(*   Beal/beal_twocubes_finite.ml).                                          *)
(* - beal_twocubes_check n: no pair of integers A, B >= 0 with A <> B,       *)
(*   (A^2 + 3 B^2)^n <= 4^n 2^177, sparse coordinate (A if e = 0, B if       *)
(*   e = 1) of the form 3^(e (n-2)) n^i d^n with d > 0, satisfies            *)
(*   beal_twocubes_local n e A B. Here A, B <= L for the least number L      *)
(*   with 4^n 2^177 <= L^(2n), and every such pair fails the congruence      *)
(*   modulo one of the moduli p of the table below (with the listed w).      *)
(*                                                                           *)
(* Statements: BEAL_TWOCUBES_CHECK_5, BEAL_TWOCUBES_CHECK_7,                 *)
(* BEAL_TWOCUBES_CHECK_11_61 (the three computations, proved here by         *)
(* inference) and BEAL_TWOCUBES_VERIFIED (all primes 5 <= n < 64; from the   *)
(* three).                                                                   *)
(*                                                                           *)
(* The table of moduli (every p is a prime = 1 mod 3n and                    *)
(* w^2 + w + 1 = 0 mod p; it is the value beal_tcs_params below):            *)
(*                                                                           *)
(*    n   L       moduli (p,w)                                               *)
(*    5   425855  (31,5) (61,13) (151,32) (181,132) (211,14) (241,15)        *)
(*                (271,28) (331,31) (421,20) (541,129) (571,109) (601,24)    *)
(*                (631,43)                                                   *)
(*    7   12792   (43,6) (127,19) (211,14) (337,208) (379,51) (421,20)       *)
(*                (463,21)                                                   *)
(*    11  529     (67,37) (199,106) (331,31) (397,34) (463,21)               *)
(*    13  225     (79,55) (157,12) (313,214) (547,40) (859,598)              *)
(*    17  74      (103,56) (307,17) (409,53) (613,65)                        *)
(*    19  51      (229,134) (457,323) (571,109) (1483,38) (1597,222)         *)
(*    23  29      (139,96) (277,160) (691,437)                               *)
(*    29  17      (349,226) (523,60) (1567,1031)                             *)
(*    31  15      (373,88) (1117,120) (1303,95)                              *)
(*    37  11      (223,39) (1777,1147)                                       *)
(*    41  9       (739,418) (1231,126)                                       *)
(*    43  9       (1033,195) (1291,944)                                      *)
(*    47  8       (283,44) (1129,741)                                        *)
(*    53  7       (3181,440) (3499,156)                                      *)
(*    59  6       (709,481) (1063,719) (2833,1532)                           *)
(*    61  6       (367,83) (733,425) (1831,1158)                             *)
(*                                                                           *)
(* The proof.                                                                *)
(* Write M for the integer part of the n-th root of 4^n 2^177, a and b for   *)
(* the integer parts of the square roots of M and M / 3; then A <= a and     *)
(* B <= b (BEAL_TWOCUBES_SIEVE_BOUND). A row is a value m of the sparse      *)
(* coordinate (m <= a if e = 0, m <= b if e = 1); the statement of a row is  *)
(*      !k. k <= a ==> beal_twocubes_sieve_row0 n m k      (resp. row1)      *)
(* (k = m is the only pair that passes, resp. no pair passes); the rows      *)
(* give beal_twocubes_check n by BEAL_TWOCUBES_SIEVE_CHECK.                  *)
(* - Dead ratios. For a prime p = n h + 1 and x = c t^n (mod p) the power    *)
(*   x^h is 0 or c^h (Fermat: BEAL_TWOCUBES_SIEVE_FERMAT, _CHI). The         *)
(*   left-hand side is homogeneous of degree n in (A,B), so whether the      *)
(*   pair is excluded modulo p depends only on the ratio rho of the free     *)
(*   coordinate to the sparse one: beal_twocubes_sieve_dead0 n p w rho,      *)
(*   dead1 (BEAL_TWOCUBES_SIEVE_DEAD0, _DEAD1, from six or seven facts of    *)
(*   modular arithmetic on numerals). One table of ratios per (n,e,p)        *)
(*   serves all rows; a kill of the row m is the residue class               *)
(*   s = rho m (mod p) of a dead ratio (BEAL_TWOCUBES_SIEVE_ROWKILL0, 1).    *)
(* - The tree of a row. The candidates 0..a are split into residue classes   *)
(*   by one or two of the moduli (the levels); a class that is the class of  *)
(*   a kill of its modulus is dead as a whole; the members c + M j of the    *)
(*   surviving classes of the last level are tested one by one with the      *)
(*   other moduli. All lemmas about classes and members are theorems in a    *)
(*   free predicate variable Q on the candidates and are shared by all rows; *)
(*   the lemmas about the members of a class are also theorems in the        *)
(*   variable c (the class), so that the members are never added up. The     *)
(*   kills of a row are assumed as one conjunction of facts                  *)
(*   beal_twocubes_sieve_kill p s Q; a row costs about four inferences for   *)
(*   each member tested, two for each dead class, and one instantiation of   *)
(*   Q, followed by the proof of its kills from the tables of dead ratios.   *)
(* - Ordinary OCaml finds the kills (beal_tcs_pass1); HOL checks them        *)
(*   (beal_tcs_pass2). Residues of numerals are computed along their binary  *)
(*   digits; all operands are below 2^24.                                    *)
(*                                                                           *)
(* Sizes and times (measured; the box 0..a of every row contains the         *)
(* candidates of the statement, 14,829,626 in all):                          *)
(*    n = 5:  a = 425854, 53 rows (37 with e = 0, 16 with e = 1), levels     *)
(*            151 and 181: 983,248 members tested, 249,285 dead classes,     *)
(*            63,098 classes of the last level, 44,151 kills; 19 s.          *)
(*    n = 7:  a = 12791, 11 rows, levels 43 and 127: 11,387 members,         *)
(*            22,085 dead classes, 4,848 last classes, 4,605 kills; 2 s.     *)
(*    n = 11..61 (14 primes): 21 rows, no levels: 2,658 members, 1,484       *)
(*            kills; 3 s.                                                    *)
(*                                                                           *)
(* Encoding: the statement quantifies over all moduli p and roots w (the     *)
(* hypothesis beal_twocubes_local), so that it does not depend on the        *)
(* certificate; the diagonal A = B is excluded by hypothesis (it passes all  *)
(* congruences when e = 0; it is excluded deductively,                       *)
(* BEAL_TWOCUBES_OFF_DIAG); the size condition is put on                     *)
(* A^2 + 3 B^2 = 4 N(alpha) directly. The proof uses the primality of the    *)
(* moduli: the test is the power x^((p-1)/n).                                *)
(*                                                                           *)
(* Names: constants beal_twocubes_sieve_..., theorems                        *)
(* BEAL_TWOCUBES_SIEVE_..., OCaml values beal_tcs_....                       *)
(* Used in Beal/beal_twocubes_finite.ml (BEAL_TWOCUBES_IMPOSSIBLE).          *)
(* Priority: num (integer variables are annotated).                          *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_twocubes_sieve_tree.ml";;

prioritize_real();;
prioritize_num();;

let beal_twocubes_local = new_definition
 `beal_twocubes_local (n:num) (e:num) (A:int) (B:int) <=>
        !(p:int) (w:int).
            (w pow 2 + w + &1 == &0) (mod p)
            ==> ?t:int.
                  ((&1 + &2 * w) pow e *
                   ((A + B * (&1 + &2 * w)) pow n +
                    (-- &1) pow e * (A - B * (&1 + &2 * w)) pow n) ==
                   --(&3 pow (e * (n - 1)) * t pow n)) (mod p)`;;

let beal_twocubes_check = new_definition
 `beal_twocubes_check (n:num) <=>
        !e (A:int) (B:int).
            (e = 0 \/ e = 1) /\ &0 <= A /\ &0 <= B /\ ~(A = B) /\
            (A pow 2 + &3 * B pow 2) pow n <= &4 pow n * &2 pow 177 /\
            (?i d. 0 < d /\
                   (if e = 0 then A else B) =
                   &3 pow (e * (n - 2)) * (&n pow i * &d pow n)) /\
            beal_twocubes_local n e A B
            ==> F`;;

(* ------------------------------------------------------------------------- *)
(* The statements of a row, and the dead ratios.                             *)
(* ------------------------------------------------------------------------- *)

let beal_twocubes_sieve_row0 = new_definition
 `beal_twocubes_sieve_row0 (n:num) (m:num) (k:num) <=>
        beal_twocubes_local n 0 (&m) (&k) ==> k = m`;;

let beal_twocubes_sieve_row1 = new_definition
 `beal_twocubes_sieve_row1 (n:num) (m:num) (k:num) <=>
        ~beal_twocubes_local n 1 (&k) (&m)`;;

let beal_twocubes_sieve_dead0 = new_definition
 `beal_twocubes_sieve_dead0 (n:num) (p:num) (w:num) (rho:num) <=>
        !m k. ~(m MOD p = 0) /\ k MOD p = (rho * m) MOD p
              ==> ~(?t:int.
                      ((&m + &k * (&1 + &2 * &w)) pow n +
                       (&m - &k * (&1 + &2 * &w)) pow n ==
                       --(t pow n)) (mod &p))`;;

let beal_twocubes_sieve_dead1 = new_definition
 `beal_twocubes_sieve_dead1 (n:num) (p:num) (w:num) (rho:num) <=>
        !m k. ~(m MOD p = 0) /\ k MOD p = (rho * m) MOD p
              ==> ~(?t:int.
                      ((&1 + &2 * &w) *
                       ((&k + &m * (&1 + &2 * &w)) pow n +
                        -- &1 * (&k - &m * (&1 + &2 * &w)) pow n) ==
                       --(&3 pow (n - 1) * t pow n)) (mod &p))`;;

(* ------------------------------------------------------------------------- *)
(* The congruence test: n-th power residues modulo a prime p = n h + 1.      *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_SIEVE_MOD_CONG = prove
 (`!x y p. x MOD p = y ==> (&x:int == &y) (mod &p)`,
  ASM_SMT_TAC[num_congruent; CONG; MOD_MOD_REFL]);;

let BEAL_TWOCUBES_SIEVE_FERMAT = prove
 (`!p n h. prime p /\ n * h + 1 = p
           ==> !t:int. ((t pow n) pow h == &0) (mod &p) \/
                       ((t pow n) pow h == &1) (mod &p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:int`; `&p:int`] INT_CONG_NUM_EXISTS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
  SUBGOAL_THEN
   `(a EXP (n * h) == 0) (mod p) \/ (a EXP (n * h) == 1) (mod p)`
  MP_TAC THENL
   [ASM_SMT_TAC[FERMAT_LITTLE_PRIME; CONG_0_DIVIDES; DIVIDES_REXP;
     PRIME_COPRIME_EQ; COPRIME_SYM; PRIME_1];
    REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_POW; INT_POW_POW] THEN
    MATCH_MP_TAC MONO_OR THEN CONJ_TAC THEN
    MATCH_MP_TAC(INTEGER_RULE
     `(x:int == y) (mod p) ==> (y == z) (mod p) ==> (x == z) (mod p)`) THEN
    MATCH_MP_TAC INT_CONG_POW THEN
    ONCE_REWRITE_TAC[INTEGER_RULE
     `(x:int == y) (mod p) <=> (y == x) (mod p)`] THEN
    ASM_REWRITE_TAC[]]);;

let BEAL_TWOCUBES_SIEVE_CHI = prove
 (`!p n h. prime p /\ n * h + 1 = p /\ EVEN h
           ==> !m v z (t:int).
                  ~(m MOD p = 0) /\ (v EXP h) MOD p = z /\ 1 < z
                  ==> ~((&m pow n * &v == --(t pow n)) (mod &p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_TWOCUBES_SIEVE_FERMAT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h:num` o MATCH_MP INT_CONG_POW) THEN
  ASM_REWRITE_TAC[INT_POW_NEG; INT_POW_MUL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `((&m:int) pow n pow h == &1) (mod &p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_OF_NUM_POW; num_congruent; CONG_0_DIVIDES;
     DIVIDES_MOD; PRIME_DIVEXP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&v:int pow h == &z) (mod &p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_OF_NUM_POW; BEAL_TWOCUBES_SIEVE_MOD_CONG];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&z:int == &0) (mod &p) \/ (&z:int == &1) (mod &p)`
  MP_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o SPEC `t:int`) THENL
     [DISJ1_TAC; DISJ2_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`(&v:int pow h == &z) (mod &p)`;
      `((&m:int) pow n pow h == &1) (mod &p)`;
      `((&m:int) pow n pow h * &v pow h == t pow n pow h) (mod &p)`] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM num_congruent; CONG] THEN
  ASM_SMT_TAC[MOD_LT]);;

let BEAL_TWOCUBES_SIEVE_DEAD0 = prove
 (`!p n h w rho r t u1 u2 a1 a2 v z.
        prime p /\ n * h + 1 = p /\ EVEN h /\
        (1 + 2 * w) MOD p = r /\ (rho * r) MOD p = t /\ (1 + t) MOD p = u1 /\
        (u1 + u2) MOD p = 2 /\
        (u1 EXP n) MOD p = a1 /\ (u2 EXP n) MOD p = a2 /\
        (a1 + a2) MOD p = v /\ (v EXP h) MOD p = z /\ 1 < z
        ==> beal_twocubes_sieve_dead0 n p w rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_twocubes_sieve_dead0] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `x:int`) THEN
  MP_TAC(SPEC_ALL BEAL_TWOCUBES_SIEVE_CHI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`m:num`; `v:num`; `z:num`; `x:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
   `(a:int == b) (mod p) ==> (c == a) (mod p) ==> (c == b) (mod p)`)) THEN
  UNDISCH_TAC `k MOD p = (rho * m) MOD p` THEN
  REWRITE_TAC[GSYM CONG; num_congruent] THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o MATCH_MP BEAL_TWOCUBES_SIEVE_MOD_CONG)) THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL;
              GSYM INT_OF_NUM_POW] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(&m + &k * (&1 + &2 * &w):int == &m * &u1) (mod &p) /\
    (&m - &k * (&1 + &2 * &w):int == &m * &u2) (mod &p)`
   (CONJUNCTS_THEN(MP_TAC o SPEC `n:num` o MATCH_MP INT_CONG_POW))
  THENL
   [MAP_EVERY UNDISCH_TAC
     [`(&k:int == &rho * &m) (mod &p)`;
      `(&1 + &2 * &w:int == &r) (mod &p)`;
      `(&rho * &r:int == &t) (mod &p)`;
      `(&1 + &t:int == &u1) (mod &p)`;
      `(&u1 + &u2:int == &2) (mod &p)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[INT_POW_MUL] THEN
  MAP_EVERY UNDISCH_TAC
   [`(&u1:int pow n == &a1) (mod &p)`;
    `(&u2:int pow n == &a2) (mod &p)`;
    `(&a1 + &a2:int == &v) (mod &p)`] THEN
  CONV_TAC INTEGER_RULE);;

let BEAL_TWOCUBES_SIEVE_DEAD1 = prove
 (`!p n h w rho r r3 u1 u2 a1 a2 d v z.
        prime p /\ n * h + 1 = p /\ EVEN h /\
        (1 + 2 * w) MOD p = r /\ (3 * r) MOD p = r3 /\
        (rho + r) MOD p = u1 /\ (u2 + r) MOD p = rho /\
        (u1 EXP n) MOD p = a1 /\ (u2 EXP n) MOD p = a2 /\
        (d + a2) MOD p = a1 /\ (r3 * d) MOD p = v /\
        (v EXP h) MOD p = z /\ 1 < z
        ==> beal_twocubes_sieve_dead1 n p w rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_twocubes_sieve_dead1] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `x:int`) THEN
  MP_TAC(SPEC_ALL BEAL_TWOCUBES_SIEVE_CHI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`m:num`; `v:num`; `z:num`; `&3 * x:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(&3:int) pow n = &3 * &3 pow (n - 1)` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_POW];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_POW_MUL] THEN
  UNDISCH_TAC `k MOD p = (rho * m) MOD p` THEN
  REWRITE_TAC[GSYM CONG; num_congruent] THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o MATCH_MP BEAL_TWOCUBES_SIEVE_MOD_CONG)) THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL;
              GSYM INT_OF_NUM_POW] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(&k + &m * (&1 + &2 * &w):int == &m * &u1) (mod &p) /\
    (&k - &m * (&1 + &2 * &w):int == &m * &u2) (mod &p)`
   (CONJUNCTS_THEN(MP_TAC o SPEC `n:num` o MATCH_MP INT_CONG_POW))
  THENL
   [MAP_EVERY UNDISCH_TAC
     [`(&k:int == &rho * &m) (mod &p)`;
      `(&1 + &2 * &w:int == &r) (mod &p)`;
      `(&rho + &r:int == &u1) (mod &p)`;
      `(&u2 + &r:int == &rho) (mod &p)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[INT_POW_MUL] THEN
  MAP_EVERY UNDISCH_TAC
   [`(&u1:int pow n == &a1) (mod &p)`;
    `(&u2:int pow n == &a2) (mod &p)`;
    `(&d + &a2:int == &a1) (mod &p)`;
    `(&3 * &r:int == &r3) (mod &p)`;
    `(&r3 * &d:int == &v) (mod &p)`;
    `(&1 + &2 * &w:int == &r) (mod &p)`;
    `((&1 + &2 * &w) *
       ((&k + &m * (&1 + &2 * &w)) pow n +
        -- &1 * (&k - &m * (&1 + &2 * &w)) pow n):int ==
       --(&3 pow (n - 1) * x pow n))
      (mod &p)`] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* From a dead ratio to the kill of a residue class of a row.                *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_SIEVE_ROOT_CONG = prove
 (`!p w. (w EXP 2 + w + 1) MOD p = 0
         ==> ((&w:int) pow 2 + &w + &1 == &0) (mod &p)`,
  ASM_SMT_TAC[BEAL_TWOCUBES_SIEVE_MOD_CONG; INT_OF_NUM_POW]);;

let BEAL_TWOCUBES_SIEVE_ROWKILL0 = prove
 (`!n p w rho m mres s.
        (w EXP 2 + w + 1) MOD p = 0
        ==> beal_twocubes_sieve_dead0 n p w rho
        ==> ~(mres = 0)
        ==> (rho * mres) MOD p = s
        ==> m MOD p = mres
        ==> beal_twocubes_sieve_kill p s (beal_twocubes_sieve_row0 n m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP BEAL_TWOCUBES_SIEVE_ROOT_CONG) THEN
  REWRITE_TAC[beal_twocubes_sieve_dead0] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[beal_twocubes_sieve_kill; beal_twocubes_sieve_row0] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_twocubes_local] THEN
  DISCH_THEN(MP_TAC o SPECL [`&p:int`; `&w:int`]) THEN
  ASM_REWRITE_TAC[INT_POW; MULT_CLAUSES; INT_MUL_LID] THEN
  ASM_SMT_TAC[MOD_MULT_RMOD]);;

let BEAL_TWOCUBES_SIEVE_ROWKILL1 = prove
 (`!n p w rho m mres s.
        (w EXP 2 + w + 1) MOD p = 0
        ==> beal_twocubes_sieve_dead1 n p w rho
        ==> ~(mres = 0)
        ==> (rho * mres) MOD p = s
        ==> m MOD p = mres
        ==> beal_twocubes_sieve_kill p s (beal_twocubes_sieve_row1 n m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP BEAL_TWOCUBES_SIEVE_ROOT_CONG) THEN
  REWRITE_TAC[beal_twocubes_sieve_dead1] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[beal_twocubes_sieve_kill; beal_twocubes_sieve_row1] THEN
  ASM_SMT_TAC[beal_twocubes_local; MOD_MULT_RMOD]);;

let BEAL_TWOCUBES_SIEVE_DIAG = prove
 (`!n m x. x = m ==> beal_twocubes_sieve_row0 n m x`,
  SIMP_TAC[beal_twocubes_sieve_row0]);;

(* ------------------------------------------------------------------------- *)
(* From the rows to beal_twocubes_check n.                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_SIEVE_BOUND = prove
 (`!n M a b.
        4 EXP n * 2 EXP 177 < (M + 1) EXP n /\
        M < (a + 1) EXP 2 /\ M < 3 * (b + 1) EXP 2
        ==> !A B:int.
                &0 <= A /\ &0 <= B /\
                (A pow 2 + &3 * B pow 2) pow n <= &4 pow n * &2 pow 177
                ==> ?x y. A = &x /\ B = &y /\ x <= a /\ y <= b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `x:num`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `y:num`) MP_TAC)) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_ADD;
                  INT_OF_NUM_LE; INT_OF_NUM_EQ] THEN
  DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`x:num`; `y:num`] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `x EXP 2 + 3 * y EXP 2 < M + 1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`x EXP 2 + 3 * y EXP 2`; `M + 1`; `n:num`] EXP_MONO_LT) THEN
    MATCH_MP_TAC(TAUT `a ==> (a <=> b /\ c) ==> b`) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN REWRITE_TAC[ARITH_RULE `x <= a <=> x < a + 1`] THENL
   [MP_TAC(SPECL [`x:num`; `a + 1`; `2`] EXP_MONO_LT);
    MP_TAC(SPECL [`y:num`; `b + 1`; `2`] EXP_MONO_LT)] THEN
  MATCH_MP_TAC(TAUT `a ==> (a <=> b /\ c) ==> b`) THEN ASM_ARITH_TAC);;

let BEAL_TWOCUBES_SIEVE_INDEX = prove
 (`!n i d i0 d0 c a.
        2 <= n /\ 0 < d /\ ~(c = 0) /\ c * (n EXP i * d EXP n) <= a /\
        a < n EXP i0 /\ a < d0 EXP n
        ==> i < i0 /\ d < d0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `n EXP i <= c * (n EXP i * d EXP n) /\
                d EXP n <= c * (n EXP i * d EXP n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `x = 1 * (x * 1)`];
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `x = 1 * (1 * x)`]] THEN
    ASM_SMT_TAC[LE_MULT2; EXP_EQ_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `n EXP i < n EXP i0` MP_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[LT_EXP] THEN ASM_ARITH_TAC];
    MP_TAC(SPECL [`d:num`; `d0:num`; `n:num`] EXP_MONO_LT) THEN
    MATCH_MP_TAC(TAUT `a ==> (a <=> b /\ c) ==> b`) THEN ASM_ARITH_TAC]);;

let BEAL_TWOCUBES_SIEVE_CHECK = prove
 (`!n M a b i0 d0.
        2 <= n /\ 4 EXP n * 2 EXP 177 < (M + 1) EXP n /\
        M < (a + 1) EXP 2 /\ M < 3 * (b + 1) EXP 2 /\ b <= a /\
        a < n EXP i0 /\ a < d0 EXP n /\
        (!i. i < i0 ==> !d. d < d0 ==> 0 < d ==> n EXP i * d EXP n <= a
             ==> !k. k <= a
                     ==> beal_twocubes_sieve_row0 n (n EXP i * d EXP n) k) /\
        (!i. i < i0 ==> !d. d < d0 ==> 0 < d
             ==> 3 EXP (n - 2) * (n EXP i * d EXP n) <= b
             ==> !k. k <= a
                     ==> beal_twocubes_sieve_row1 n
                           (3 EXP (n - 2) * (n EXP i * d EXP n)) k)
        ==> beal_twocubes_check n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_twocubes_check] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_TWOCUBES_SIEVE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`A:int`; `B:int`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num` (X_CHOOSE_THEN `y:num`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC
      STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `d:num`
    STRIP_ASSUME_TAC) o check (is_exists o concl)) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (is_disj o concl)) THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_cond o lhand o concl)) THEN
    REWRITE_TAC[MULT_CLAUSES; INT_OF_NUM_POW;
                INT_OF_NUM_MUL; INT_OF_NUM_EQ; EXP] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`n:num`; `i:num`; `d:num`; `i0:num`; `d0:num`; `1`; `a:num`]
      BEAL_TWOCUBES_SIEVE_INDEX) THEN
    ASM_SMT_TAC[beal_twocubes_sieve_row0];
    FIRST_X_ASSUM(MP_TAC o check (is_cond o lhand o concl)) THEN
    REWRITE_TAC[MULT_CLAUSES; ARITH_EQ; INT_OF_NUM_POW;
                INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
    ASM_SMT_TAC[BEAL_TWOCUBES_SIEVE_INDEX; EXP_EQ_0;
      beal_twocubes_sieve_row1]]);;

(* ------------------------------------------------------------------------- *)
(* The context of a modulus (p,w) for an exponent n: the facts about p, the  *)
(* tables of dead ratios (ordinary OCaml), and the theorems made on demand.  *)
(* ------------------------------------------------------------------------- *)

type beal_tcs_mctx = {
  mn : int; mp : int; mw : int; mh : int; mr : int; mr3 : int;
  mmi : int;                         (* the index of p in the registry       *)
  mpre : thm array;                  (* e: _DEAD0, 1 with the facts on p     *)
  mrk : thm array;                   (* e: _ROWKILL0, 1 with the root        *)
  mdead : bool array array;          (* e, rho: is the ratio dead            *)
  mdeadth : thm array array;         (* e, rho: |- dead_e n p w rho          *)
  mrowkill : (int,thm) Hashtbl.t};;  (* e, m mod p, s: the kill, m free      *)

let beal_tcs_dead_table n e p w =
  let h = (p - 1) / n in
  let r = (1 + 2 * w) mod p in
  let r3 = (3 * r) mod p in
  Array.init p (fun rho ->
    let v =
      if e = 0 then
        let u1 = (1 + (rho * r) mod p) mod p in
        let u2 = (2 + p - u1) mod p in
        (beal_tcs_powmod u1 n p + beal_tcs_powmod u2 n p) mod p
      else
        let u1 = (rho + r) mod p in
        let u2 = (rho + p - r) mod p in
        let d = (beal_tcs_powmod u1 n p + p - beal_tcs_powmod u2 n p) mod p in
        (r3 * d) mod p in
    beal_tcs_powmod v h p > 1);;

let beal_tcs_var s = mk_var(s,`:num`);;

let beal_tcs_make_mctx =
  let memo : (int * int * int,beal_tcs_mctx) Hashtbl.t = Hashtbl.create 100 in
  let dead0_sp = beal_tcs_sp (REWRITE_RULE[IMP_CONJ] BEAL_TWOCUBES_SIEVE_DEAD0)
  and dead1_sp = beal_tcs_sp (REWRITE_RULE[IMP_CONJ] BEAL_TWOCUBES_SIEVE_DEAD1)
  and rowkill0_sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_ROWKILL0
  and rowkill1_sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_ROWKILL1 in
  let prime_c = `prime` and even_c = `EVEN` in
  fun n (p,w) ->
    try Hashtbl.find memo (n,p,w) with Not_found ->
    let h = (p - 1) / n in
    let r = (1 + 2 * w) mod p in
    let r3 = (3 * r) mod p in
    let mi = beal_tcs_modix p in
    let num = beal_tcs_num in
    let nt = num n and pt = num p and wt = num w and ht = num h in
    let red tm = EQT_ELIM(NUM_REDUCE_CONV tm) in
    let prime_th = EQT_ELIM(PRIME_CONV(mk_comb(prime_c,pt))) in
    let nh_th = red (mk_eq(mk_binop beal_tcs_add_tm
                      (mk_binop beal_tcs_mul_tm nt ht) (num 1),pt)) in
    let even_th = red (mk_comb(even_c,ht)) in
    let r_th = red (mk_eq(mk_binop beal_tcs_mod_tm
                  (mk_binop beal_tcs_add_tm (num 1)
                     (mk_binop beal_tcs_mul_tm (num 2) wt)) pt,num r)) in
    let r3_th = beal_tcs_modmul mi 3 r in
    let root_th = red (mk_eq(mk_binop beal_tcs_mod_tm
                    (mk_binop beal_tcs_add_tm
                       (mk_binop beal_tcs_exp_tm wt (num 2))
                       (mk_binop beal_tcs_add_tm wt (num 1))) pt,num 0)) in
    (* _DEAD0: p n h w rho r t u1 u2 a1 a2 v z *)
    let rhov = beal_tcs_var "rho" in
    let pre0 =
      MP (MP (MP (MP (beal_tcs_inst dead0_sp [pt; nt; ht; wt; rhov; num r])
                     prime_th) nh_th) even_th) r_th in
    (* _DEAD1: p n h w rho r r3 u1 u2 a1 a2 d v z *)
    let pre1 =
      MP (MP (MP (MP (MP (beal_tcs_inst dead1_sp
                           [pt; nt; ht; wt; rhov; num r; num r3])
                     prime_th) nh_th) even_th) r_th) r3_th in
    (* _ROWKILL0, _ROWKILL1: n p w rho m mres s *)
    let rk0 = MP (beal_tcs_inst rowkill0_sp [nt; pt; wt]) root_th
    and rk1 = MP (beal_tcs_inst rowkill1_sp [nt; pt; wt]) root_th in
    let mc =
     { mn = n; mp = p; mw = w; mh = h; mr = r; mr3 = r3; mmi = mi;
       mpre = [| pre0; pre1 |]; mrk = [| rk0; rk1 |];
       mdead = [| beal_tcs_dead_table n 0 p w; beal_tcs_dead_table n 1 p w |];
       mdeadth = [| Array.make p beal_tcs_dummy;
                    Array.make p beal_tcs_dummy |];
       mrowkill = Hashtbl.create 1000 } in
    (Hashtbl.add memo (n,p,w) mc; mc);;

(* |- beal_twocubes_sieve_dead0 n p w rho, resp. dead1, for a dead ratio *)

let beal_tcs_deadth mc e rho =
  let a = mc.mdeadth.(e) in
  if a.(rho) != beal_tcs_dummy then a.(rho) else
  let n = mc.mn and p = mc.mp and h = mc.mh and r = mc.mr and mi = mc.mmi in
  let num = beal_tcs_num and v = beal_tcs_var in
  let th =
    if e = 0 then
      let t = (rho * r) mod p in
      let u1 = (1 + t) mod p in
      let u2 = (2 + p - u1) mod p in
      let a1 = beal_tcs_powmod u1 n p and a2 = beal_tcs_powmod u2 n p in
      let vv = (a1 + a2) mod p in
      let z = beal_tcs_powmod vv h p in
      let th0 = INST [num rho,v "rho"; num t,v "t"; num u1,v "u1";
                      num u2,v "u2"; num a1,v "a1"; num a2,v "a2";
                      num vv,v "v"; num z,v "z"] mc.mpre.(0) in
      MP (MP (MP (MP (MP (MP (MP (MP th0
        (beal_tcs_modmul mi rho r)) (beal_tcs_modadd mi 1 t))
        (beal_tcs_modadd mi u1 u2)) (beal_tcs_pow mi n u1))
        (beal_tcs_pow mi n u2)) (beal_tcs_modadd mi a1 a2))
        (beal_tcs_pow mi h vv)) (beal_tcs_lt 1 z)
    else
      let u1 = (rho + r) mod p in
      let u2 = (rho + p - r) mod p in
      let a1 = beal_tcs_powmod u1 n p and a2 = beal_tcs_powmod u2 n p in
      let d = (a1 + p - a2) mod p in
      let vv = (mc.mr3 * d) mod p in
      let z = beal_tcs_powmod vv h p in
      let th0 = INST [num rho,v "rho"; num u1,v "u1"; num u2,v "u2";
                      num a1,v "a1"; num a2,v "a2"; num d,v "d";
                      num vv,v "v"; num z,v "z"] mc.mpre.(1) in
      MP (MP (MP (MP (MP (MP (MP (MP th0
        (beal_tcs_modadd mi rho r)) (beal_tcs_modadd mi u2 r))
        (beal_tcs_pow mi n u1)) (beal_tcs_pow mi n u2))
        (beal_tcs_modadd mi d a2)) (beal_tcs_modmul mi mc.mr3 d))
        (beal_tcs_pow mi h vv)) (beal_tcs_lt 1 z) in
  (a.(rho) <- th; th);;

(* |- m MOD p = mres ==> beal_twocubes_sieve_kill p s (row_e n m), m free *)

let beal_tcs_rowkill mc e mres s =
  let p = mc.mp in
  let key = (e * p + mres) * p + s in
  try Hashtbl.find mc.mrowkill key with Not_found ->
  let rho = (s * beal_tcs_powmod mres (p - 2) p) mod p in
  let num = beal_tcs_num and v = beal_tcs_var in
  let th0 = INST [num rho,v "rho"; num mres,v "mres"; num s,v "s"]
                 mc.mrk.(e) in
  let th = MP (MP (MP th0 (beal_tcs_deadth mc e rho)) (beal_tcs_neq mres 0))
              (beal_tcs_modmul mc.mmi rho mres) in
  (Hashtbl.add mc.mrowkill key th; th);;

(* ------------------------------------------------------------------------- *)
(* One row: a value m of the sparse coordinate, with e = 0 or 1. The kills   *)
(* of the row are the classes s = rho m of the dead ratios rho; for e = 0    *)
(* the candidate m is exempt. The theorem is                                 *)
(* |- !k. k <= K ==> beal_twocubes_sieve_row0 n m k   (resp. row1).          *)
(* ------------------------------------------------------------------------- *)

let beal_tcs_prove_row =
  let diag_sp = beal_tcs_sp BEAL_TWOCUBES_SIEVE_DIAG
  and row0_c = `beal_twocubes_sieve_row0`
  and row1_c = `beal_twocubes_sieve_row1`
  and mv = `m:num` in
  fun xc (mods : beal_tcs_mctx array) leaford e m ->
    let num = beal_tcs_num in
    let n = mods.(0).mn in
    let dead = Array.map (fun mc ->
      let p = mc.mp in
      (if m mod p = 0 then failwith "beal_tcs_prove_row: bad modulus");
      let minv = beal_tcs_powmod (m mod p) (p - 2) p in
      let d = mc.mdead.(e) in
      Array.init p (fun s -> d.((s * minv) mod p))) mods in
    let (th1,memtm) =
      beal_tcs_tree xc leaford dead (if e = 0 then m else (-1)) in
    let nf = !beal_tcs_nf in
    let rowtm = mk_comb(mk_comb((if e = 0 then row0_c else row1_c),num n),
                        num m) in
    let th2 = INST [rowtm,beal_tcs_qv] th1 in
    let minst = [num m,mv] in
    let mres = Array.map (fun mc -> beal_tcs_rest mc.mmi m) mods in
    let rf = Array.init nf (fun i ->
      let li = beal_tcs_fli.(i) in
      if li < 0 then
        let xtm = memtm i in
        MP (beal_tcs_inst diag_sp [num n; num m; xtm]) (NUM_REDUCE_CONV xtm)
      else
        let mc = mods.(li) in
        MP (INST minst (beal_tcs_rowkill mc e (m mod mc.mp) beal_tcs_fs.(i)))
           mres.(li)) in
    MP th2 (beal_tcs_conj rf);;

(* ------------------------------------------------------------------------- *)
(* The moduli, the bounds and the rows of an exponent, and the theorem       *)
(* beal_twocubes_check n.                                                    *)
(* ------------------------------------------------------------------------- *)

let beal_tcs_params = [
 5,[31,5; 61,13; 151,32; 181,132; 211,14; 241,15; 271,28; 331,31; 421,20;
    541,129; 571,109; 601,24; 631,43];
 7,[43,6; 127,19; 211,14; 337,208; 379,51; 421,20; 463,21];
 11,[67,37; 199,106; 331,31; 397,34; 463,21];
 13,[79,55; 157,12; 313,214; 547,40; 859,598];
 17,[103,56; 307,17; 409,53; 613,65];
 19,[229,134; 457,323; 571,109; 1483,38; 1597,222];
 23,[139,96; 277,160; 691,437];
 29,[349,226; 523,60; 1567,1031];
 31,[373,88; 1117,120; 1303,95];
 37,[223,39; 1777,1147];
 41,[739,418; 1231,126];
 43,[1033,195; 1291,944];
 47,[283,44; 1129,741];
 53,[3181,440; 3499,156];
 59,[709,481; 1063,719; 2833,1532];
 61,[367,83; 733,425; 1831,1158]];;

(* the levels of the tree and the order of the moduli for single members     *)
(* (indices into the list of moduli; chosen by counting the nodes of the     *)
(* trees in a simulation without proofs)                                     *)

let beal_tcs_config n =
  if n = 5 then ([2; 3],[1; 4; 5; 6; 7; 8; 9; 10; 11; 12; 0])
  else if n = 7 then ([0; 1],[2; 3; 4; 5; 6])
  else ([],0--(length(assoc n beal_tcs_params) - 1));;

(* M = the integer part of the n-th root of 4^n 2^177, and the integer parts *)
(* of the square roots of M and of M / 3                                     *)

let beal_tcs_bounds n =
  let bound = power_num (num 4) (num n) */ power_num (num 2) (num 177) in
  let rec bs lo hi =
    if hi - lo <= 1 then lo else
    let mid = (lo + hi) / 2 in
    if power_num (num mid) (num n) <=/ bound then bs mid hi else bs lo mid in
  let mm = bs 1 (1 lsl 40) in
  (mm,beal_tcs_isqrt mm,beal_tcs_isqrt (mm / 3));;

(* the numbers c * n^i * d^n <= bnd with d > 0, where c = 3^(e (n - 2)) *)

let beal_tcs_rows n e bnd =
  let c = if e = 0 then num_1 else power_num (num 3) (num (n - 2)) in
  let nn = num n in
  let l = ref [] in
  let i = ref 0 in
  while c */ power_num nn (num (!i)) <=/ num bnd do
    let d = ref 1 in
    while c */ power_num nn (num (!i)) */ power_num (num (!d)) nn <=/ num bnd
    do
      let m = Num.int_of_num
        (c */ power_num nn (num (!i)) */ power_num (num (!d)) nn) in
      (if not (mem m (!l)) then l := m :: (!l));
      d := !d + 1
    done;
    i := !i + 1
  done;
  sort (<) (!l);;

let beal_tcs_check =
  let check_c = `beal_twocubes_check` in
  fun n ->
    let t0 = Sys.time() in
    let l0 = !beal_tcs_count_leaf and d0 = !beal_tcs_count_dead
    and s0 = !beal_tcs_count_split and m0 = !beal_tcs_count_memb
    and f0 = !beal_tcs_count_fact and r0 = !beal_tcs_count_row in
    let pws = assoc n beal_tcs_params in
    let mods = Array.of_list (map (beal_tcs_make_mctx n) pws) in
    let (mm,a,b) = beal_tcs_bounds n in
    let (levels,leaford) = beal_tcs_config n in
    let xc = beal_tcs_make_xctx (map fst pws) a levels in
    let leaford = Array.of_list leaford in
    let ths0 = map (beal_tcs_prove_row xc mods leaford 0)
                   (beal_tcs_rows n 0 a) in
    let ths1 = map (beal_tcs_prove_row xc mods leaford 1)
                   (beal_tcs_rows n 1 b) in
    let rec least f i = if f i then i else least f (i + 1) in
    let i0 = least (fun i -> power_num (num n) (num i) >/ num a) 0
    and dd = least (fun d -> power_num (num d) (num n) >/ num a) 0 in
    let t1 = Sys.time() in
    let th = prove
     (mk_comb(check_c,beal_tcs_num n),
      MATCH_MP_TAC BEAL_TWOCUBES_SIEVE_CHECK THEN
      MAP_EVERY EXISTS_TAC
       [beal_tcs_num mm; beal_tcs_num a; beal_tcs_num b; beal_tcs_num i0;
        beal_tcs_num dd] THEN
      CONV_TAC(TOP_DEPTH_CONV EXPAND_CASES_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC (ths0 @ ths1)) in
    let t2 = Sys.time() in
    Printf.printf "beal_tcs_check %d: %d rows, %d members tested, "
      n (!beal_tcs_count_row - r0) (!beal_tcs_count_leaf - l0);
    Printf.printf "%d dead classes, %d split classes, %d last classes, "
      (!beal_tcs_count_dead - d0) (!beal_tcs_count_split - s0)
      (!beal_tcs_count_memb - m0);
    Printf.printf "%d facts, %.1f s (rows) + %.1f s\n%!"
      (!beal_tcs_count_fact - f0) (t1 -. t0) (t2 -. t1);
    th;;

(* ------------------------------------------------------------------------- *)
(* The computation, in three parts.                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_CHECK_5 = prove
 (`beal_twocubes_check 5`,
  ACCEPT_TAC(beal_tcs_check 5));;

let BEAL_TWOCUBES_CHECK_7 = prove
 (`beal_twocubes_check 7`,
  ACCEPT_TAC(beal_tcs_check 7));;

let BEAL_TWOCUBES_CHECK_11_61 = prove
 (`!n. prime n /\ 11 <= n /\ n < 64 ==> beal_twocubes_check n`,
  REWRITE_TAC[TAUT `a /\ b /\ c ==> d <=> c ==> a ==> b ==> d`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC
   (map beal_tcs_check
        [11; 13; 17; 19; 23; 29; 31; 37; 41; 43; 47; 53; 59; 61]));;

(* ------------------------------------------------------------------------- *)
(* All primes 5 <= n < 64.                                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_VERIFIED = prove
 (`!n. prime n /\ 5 <= n /\ n < 64 ==> beal_twocubes_check n`,
  GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `11 <= n` THENL
   [MATCH_MP_TAC BEAL_TWOCUBES_CHECK_11_61 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `n = 5 \/ n = 7` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`prime n`; `5 <= n`; `~(11 <= n)`] THEN
    REWRITE_TAC[NOT_LE] THEN SPEC_TAC(`n:num`,`n:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[BEAL_TWOCUBES_CHECK_5];
    ASM_REWRITE_TAC[BEAL_TWOCUBES_CHECK_7]]);;
