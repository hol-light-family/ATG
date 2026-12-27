(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the search of the syzygy (a         *)
(* computation), proved by inference.                                        *)
(*                                                                           *)
(* The statement proved here is BEAL_KLEIN_SIEVE_SYZYGY_ROWS of              *)
(* Beal/beal_klein_sieve.ml with its definitions unfolded:                   *)
(*                                                                           *)
(*   BEAL_KLEIN_SIEVE_SYZYGY_SEARCH                                          *)
(*   |- !q h. abs q <= &6 /\ abs h <= &124                                   *)
(*            ==> !t. -- &163840 <= t /\ t < &98304                          *)
(*                    ==> !j. &0 <= j /\                                     *)
(*                            j pow 2 = beal_klein_iinvdata_rhs q h t /\     *)
(*                            beal_klein_allowed q h t                       *)
(*                            ==> MEM (q,h,t,j) beal_klein_candidates \/     *)
(*                                MEM (q,h,t,j) beal_klein_exceptions        *)
(*                                                                           *)
(* The proof (for the method see the header of                               *)
(* Beal/beal_klein_sieve_tools.ml). A row is a pair (q,h); its statement is  *)
(*   !k. k < 277200 ==> beal_klein_sieve_syzq q h k      (t = k - 163840;    *)
(* the statement is void for k >= 262144). The numbers k are sorted into a   *)
(* tree of residue classes: levels with radices 4, 5, 3 (the three masks,    *)
(* which depend on t modulo 4, 5, 3), 4 (non-residues modulo 16), 7, 11      *)
(* (non-residues modulo 7, 11), so that a class of the last level is a       *)
(* residue class modulo 18480 with the 15 members c + 18480 j. A class of a  *)
(* level is dead when its residue is a kill of the row; the members of the   *)
(* classes of the last level that are not dead are killed one by one by the  *)
(* non-residues modulo the primes from 13 to 73; the few that are left       *)
(* (among them all those where the right-hand side is a square) are settled  *)
(* by exact arithmetic and the tables. The kills of a row come in slices:    *)
(* for a modulus p the                                                       *)
(* residues of q and h modulo p determine the dead classes of k modulo p;    *)
(* beal_klein_sieve_sln a b p Q says that Q holds on every class of k        *)
(* modulo p on which rhs(a,b,t) is not a square modulo p, and holds for      *)
(* the statement of every row with (q,h) = (a,b) modulo p                    *)
(* (BEAL_KLEIN_SIEVE_SLN, by BEAL_KLEIN_ISMAP_MODEQ_RHS); the single kills   *)
(* are projections of the slices, proved once for each (p,a,b,s) by          *)
(* arithmetic modulo p on numerals (the coefficients of the cubic in t for   *)
(* the slice and its value by Horner's rule, as terms evaluated by the       *)
(* tables; a chain over the squares modulo p).                               *)
(* Ordinary OCaml computes which classes are dead; HOL checks it.            *)
(*                                                                           *)
(* Sizes (measured): 3237 rows, of which 1367 are dead by the masks;         *)
(* 9,497,267 kills (612,767 dead classes, 8,884,500 members, of which        *)
(* 482,448 beyond the range); 2703 exact cases (the 2497 squares, which are  *)
(* the 2491 candidates and the 6 exceptions, 205 members that are not        *)
(* squares and one square beyond the range); 6807 slices and 64,248          *)
(* projections. Time of the search: about 22 s (the chain of the kills 10 s, *)
(* the lemmas of classes and members 4.5 s, the projections 3 s, the exact   *)
(* cases 2 s).                                                               *)
(*                                                                           *)
(* The range of k is extended to a multiple of 18480, the statement being    *)
(* void beyond 262144.                                                       *)
(*                                                                           *)
(* Names: constants beal_klein_sieve_..., theorems BEAL_KLEIN_SIEVE_...,     *)
(* OCaml values beal_ks1_... (and beal_ks_... in the tools file).            *)
(* Priority: num (integer quantities are annotated).                         *)
(* ========================================================================= *)
(* Pruned for this repository: 145 of the 146 phrases of this file are kept. *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_definitions.ml";;
needs "Beal/beal_klein_frame.ml";;
needs "Beal/beal_klein_params.ml";;
needs "Beal/beal_klein_linear.ml";;
needs "Beal/beal_klein_map.ml";;
needs "Beal/beal_klein_sieve_tools.ml";;

prioritize_real();;
prioritize_num();;


(* ------------------------------------------------------------------------- *)
(* The kills of this search: residue classes of k.                           *)
(* ------------------------------------------------------------------------- *)

let beal_klein_sieve_rc1 = new_definition
 `beal_klein_sieve_rc1 (p:num) (s:num) (k:num) <=> k MOD p = s`;;

let BEAL_KLEIN_SIEVE_CL1_FULL = prove
 (`!n r rr d u k.
        r * beal_klein_sieve_mm rr = n /\
        beal_klein_sieve_cl1 n (CONS r rr) (CONS d u) k
        ==> k = beal_klein_sieve_val1 (CONS r rr) (CONS d u)`,
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_CL1_VAL; BEAL_KLEIN_SIEVE_CL1_LT; beal_klein_sieve_mm; MOD_LT]);;

(* the three ways in which a class is settled *)

let BEAL_KLEIN_SIEVE_ALLZ1_CLS = prove
 (`!n p t r rr a mu d td s u Q.
        r * beal_klein_sieve_mm rr = p * t /\
        beal_klein_sieve_mm rr MOD p = mu /\
        (mu * d) MOD p = td /\ (a + td) MOD p = s /\
        beal_klein_sieve_val1 rr u MOD p = a /\
        beal_klein_sieve_kill (beal_klein_sieve_rc1 p s) Q
        ==> beal_klein_sieve_allz (beal_klein_sieve_cl1 n) Q
                                  (CONS r rr) (CONS d u)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_klein_sieve_kill; beal_klein_sieve_rc1;
              beal_klein_sieve_allz] THEN
  STRIP_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP BEAL_KLEIN_SIEVE_CL1_VAL) THEN
  ASM_SMT_TAC[beal_klein_sieve_mm; BEAL_KLEIN_SIEVE_VAL1_CONS; MOD_MOD; BEAL_KLEIN_SIEVE_RESID]);;

let BEAL_KLEIN_SIEVE_ALLZ1_MEM = prove
 (`!n p r rr a mu d td s u Q.
        r * beal_klein_sieve_mm rr = n /\
        beal_klein_sieve_mm rr MOD p = mu /\
        (mu * d) MOD p = td /\ (a + td) MOD p = s /\
        beal_klein_sieve_val1 rr u MOD p = a /\
        beal_klein_sieve_kill (beal_klein_sieve_rc1 p s) Q
        ==> beal_klein_sieve_allz (beal_klein_sieve_cl1 n) Q
                                  (CONS r rr) (CONS d u)`,
  ASM_SMT_TAC[beal_klein_sieve_kill; beal_klein_sieve_rc1; beal_klein_sieve_allz;
    BEAL_KLEIN_SIEVE_CL1_FULL; BEAL_KLEIN_SIEVE_VAL1_STEP]);;

let BEAL_KLEIN_SIEVE_ALLZ1_EX = prove
 (`!n r rr d u Q.
        r * beal_klein_sieve_mm rr = n /\
        Q (beal_klein_sieve_val1 (CONS r rr) (CONS d u))
        ==> beal_klein_sieve_allz (beal_klein_sieve_cl1 n) Q
                                  (CONS r rr) (CONS d u)`,
  ASM_SMT_TAC[beal_klein_sieve_allz; BEAL_KLEIN_SIEVE_CL1_FULL]);;

(* the steps of the chain *)

let BEAL_KLEIN_SIEVE_STEP1_CLS = prove
 (`!n p t r rr mu d td d' a s u Q.
        r * beal_klein_sieve_mm rr = p * t /\
        beal_klein_sieve_mm rr MOD p = mu
        ==> (mu * d) MOD p = td
        ==> SUC d = d'
        ==> (a + td) MOD p = s
        ==> beal_klein_sieve_val1 rr u MOD p = a
        ==> beal_klein_sieve_kill (beal_klein_sieve_rc1 p s) Q
        ==> (beal_klein_sieve_stz (beal_klein_sieve_cl1 n) Q
                                  (CONS r rr) (CONS d u) <=>
             beal_klein_sieve_stz (beal_klein_sieve_cl1 n) Q
                                  (CONS r rr) (CONS d' u))`,
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_STZ_STEP; BEAL_KLEIN_SIEVE_ALLZ1_CLS]);;

let BEAL_KLEIN_SIEVE_STEP1_MEM = prove
 (`!n p r rr mu d td d' a s u Q.
        r * beal_klein_sieve_mm rr = n /\
        beal_klein_sieve_mm rr MOD p = mu
        ==> (mu * d) MOD p = td
        ==> SUC d = d'
        ==> (a + td) MOD p = s
        ==> beal_klein_sieve_val1 rr u MOD p = a
        ==> beal_klein_sieve_kill (beal_klein_sieve_rc1 p s) Q
        ==> (beal_klein_sieve_stz (beal_klein_sieve_cl1 n) Q
                                  (CONS r rr) (CONS d u) <=>
             beal_klein_sieve_stz (beal_klein_sieve_cl1 n) Q
                                  (CONS r rr) (CONS d' u))`,
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_STZ_STEP; BEAL_KLEIN_SIEVE_ALLZ1_MEM]);;

let BEAL_KLEIN_SIEVE_STEP1_EX = prove
 (`!n r rr d d' u Q.
        r * beal_klein_sieve_mm rr = n
        ==> SUC d = d'
        ==> Q (beal_klein_sieve_val1 (CONS r rr) (CONS d u))
        ==> (beal_klein_sieve_stz (beal_klein_sieve_cl1 n) Q
                                  (CONS r rr) (CONS d u) <=>
             beal_klein_sieve_stz (beal_klein_sieve_cl1 n) Q
                                  (CONS r rr) (CONS d' u))`,
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_STZ_STEP; BEAL_KLEIN_SIEVE_ALLZ1_EX]);;

let BEAL_KLEIN_SIEVE_CARRY1 = prove
 (`!n r r' rr d d' u Q.
        ~(r = 0)
        ==> SUC d = d'
        ==> (beal_klein_sieve_stz (beal_klein_sieve_cl1 n) Q
               (CONS r (CONS r' rr)) (CONS r (CONS d u)) <=>
             beal_klein_sieve_stz (beal_klein_sieve_cl1 n) Q
               (CONS r' rr) (CONS d' u))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC BEAL_KLEIN_SIEVE_STZ_CARRY THEN GEN_TAC THEN
  MATCH_MP_TAC BEAL_KLEIN_SIEVE_CL1_REF THEN ASM_REWRITE_TAC[]);;

let BEAL_KLEIN_SIEVE_FINAL1 = prove
 (`!n r Q. ~(r = 0)
           ==> beal_klein_sieve_stz (beal_klein_sieve_cl1 n) Q [r] [r]
           ==> !k. k < n ==> Q k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`beal_klein_sieve_cl1 n`; `Q:num->bool`; `r:num`; `r:num`]
    BEAL_KLEIN_SIEVE_STZ_FINAL) THEN
  REWRITE_TAC[beal_klein_sieve_cl1] THEN ASM_SMT_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The statement at one k, non-squares, the slices of kills.                 *)
(* ------------------------------------------------------------------------- *)

let beal_klein_sieve_nsq = new_definition
 `beal_klein_sieve_nsq (p:num) (r:int) <=>
        !y:int. ~((y pow 2 == r) (mod &p))`;;

let beal_klein_sieve_syzq = new_definition
 `beal_klein_sieve_syzq (q:int) (h:int) (k:num) <=>
        k < 262144
        ==> !j. &0 <= j /\
                j pow 2 = beal_klein_iinvdata_rhs q h (&k - &163840) /\
                beal_klein_allowed q h (&k - &163840)
                ==> MEM (q,h,&k - &163840,j) beal_klein_candidates \/
                    MEM (q,h,&k - &163840,j) beal_klein_exceptions`;;

let beal_klein_sieve_sln = new_definition
 `beal_klein_sieve_sln (a:num) (b:num) (p:num) (Q:num->bool) <=>
        !s s'. ((&s:int) - &163840 == &s') (mod &p) /\
               beal_klein_sieve_nsq p
                 (beal_klein_iinvdata_rhs (&a) (&b) (&s'))
               ==> beal_klein_sieve_kill (beal_klein_sieve_rc1 p s) Q`;;

let beal_klein_sieve_slm = new_definition
 `beal_klein_sieve_slm (n:num) (kk:num) (mask:num) (a:num) (b:num)
                       (Q:num->bool) <=>
        !s s'. ((&s:int) - &163840 == &s') (mod &kk) /\
               ~beal_klein_mask_test n kk mask (&a) (&b) (&s')
               ==> beal_klein_sieve_kill (beal_klein_sieve_rc1 kk s) Q`;;

let BEAL_KLEIN_SIEVE_NSQ_CONG = prove
 (`!p x y. (x == y) (mod &p) /\ beal_klein_sieve_nsq p y
           ==> beal_klein_sieve_nsq p x`,
  REWRITE_TAC[beal_klein_sieve_nsq] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y':int`) THEN REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`(&p):int`,`n:int`) THEN CONV_TAC INTEGER_RULE);;

(* The masks depend on residues only.                                        *)

let BEAL_KLEIN_SIEVE_MASKCONG = prove
 (`!n k mask q h t q' h' t'.
        (q == q') (mod &n) /\ (h == h') (mod &n) /\ (t == t') (mod &k)
        ==> (beal_klein_mask_test n k mask q h t <=>
             beal_klein_mask_test n k mask q' h' t')`,
  ASM_SMT_TAC[INT_REM_EQ; beal_klein_mask_test; beal_klein_residue]);;

let BEAL_KLEIN_SIEVE_SLN = prove
 (`!p a b q h.
        (q == &a) (mod &p) /\ (h == &b) (mod &p)
        ==> beal_klein_sieve_sln a b p (beal_klein_sieve_syzq q h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_klein_sieve_sln; beal_klein_sieve_kill;
              beal_klein_sieve_rc1; beal_klein_sieve_syzq] THEN
  ASM_SMT_TAC[BEAL_KLEIN_ISMAP_MODEQ_RHS; BEAL_KLEIN_SIEVE_SHIFT_CONG;
    BEAL_KLEIN_SIEVE_MOD_CONG; beal_klein_sieve_nsq]);;

let BEAL_KLEIN_SIEVE_SLM = prove
 (`!n kk mask a b q h.
        (q == &a) (mod &n) /\ (h == &b) (mod &n) /\
        (!t. beal_klein_allowed q h t
             ==> beal_klein_mask_test n kk mask q h t)
        ==> beal_klein_sieve_slm n kk mask a b (beal_klein_sieve_syzq q h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_klein_sieve_slm; beal_klein_sieve_kill;
              beal_klein_sieve_rc1; beal_klein_sieve_syzq] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `j:int` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(&k:int) - &163840`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `kk:num`; `mask:num`; `q:int`; `h:int`;
                `(&k:int) - &163840`; `(&a):int`; `(&b):int`; `(&s'):int`]
    BEAL_KLEIN_SIEVE_MASKCONG) THEN
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_SHIFT_CONG; BEAL_KLEIN_SIEVE_MOD_CONG]);;

let BEAL_KLEIN_SIEVE_SLM4 = prove
 (`!a b q h.
        (q == &a) (mod &4) /\ (h == &b) (mod &4)
        ==> beal_klein_sieve_slm 4 4 beal_klein_mask4 a b
              (beal_klein_sieve_syzq q h)`,
  ASM_SIMP_TAC[BEAL_KLEIN_SIEVE_SLM; beal_klein_allowed]);;

let BEAL_KLEIN_SIEVE_SLM5 = prove
 (`!a b q h.
        (q == &a) (mod &5) /\ (h == &b) (mod &5)
        ==> beal_klein_sieve_slm 5 5 beal_klein_mask5 a b
              (beal_klein_sieve_syzq q h)`,
  ASM_SIMP_TAC[BEAL_KLEIN_SIEVE_SLM; beal_klein_allowed]);;

let BEAL_KLEIN_SIEVE_SLM9 = prove
 (`!a b q h.
        (q == &a) (mod &9) /\ (h == &b) (mod &9)
        ==> beal_klein_sieve_slm 9 3 beal_klein_mask9 a b
              (beal_klein_sieve_syzq q h)`,
  ASM_SIMP_TAC[BEAL_KLEIN_SIEVE_SLM; beal_klein_allowed]);;

(* projections of the slices *)

let BEAL_KLEIN_SIEVE_PROJN = prove
 (`!a b p Q s s' r.
        ((&s:int) - &163840 == &s') (mod &p)
        ==> (beal_klein_iinvdata_rhs (&a) (&b) (&s') == &r) (mod &p)
        ==> beal_klein_sieve_nsq p (&r)
        ==> beal_klein_sieve_sln a b p Q
        ==> beal_klein_sieve_kill (beal_klein_sieve_rc1 p s) Q`,
  ASM_SMT_TAC[beal_klein_sieve_sln; BEAL_KLEIN_SIEVE_NSQ_CONG]);;

let BEAL_KLEIN_SIEVE_PROJM = prove
 (`!n kk mask a b Q s s'.
        ((&s:int) - &163840 == &s') (mod &kk)
        ==> ~beal_klein_mask_test n kk mask (&a) (&b) (&s')
        ==> beal_klein_sieve_slm n kk mask a b Q
        ==> beal_klein_sieve_kill (beal_klein_sieve_rc1 kk s) Q`,
  ASM_SIMP_TAC[beal_klein_sieve_slm]);;


(* the cubic in t *)

let BEAL_KLEIN_SIEVE_CUBIC_INT = prove
 (`!n A0 B0 C0 A B C t nt u v w x r:int.
        (A0 == A) (mod n) /\ (B0 == B) (mod n) /\ (C0 == C) (mod n) /\
        (nt == --t) (mod n) /\
        (C + t == u) (mod n) /\ (u * nt == v) (mod n) /\
        (B + v == w) (mod n) /\ (w * t == x) (mod n) /\ (A + x == r) (mod n)
        ==> (A0 + (B0 - (C0 + t) * t) * t == r) (mod n)`,
  CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_SIEVE_CUBIC = prove
 (`!p a b A B C t nt u v w x r.
        ((&b:int) pow 7 + &938 * &b pow 5 * &a pow 3 +
         &9288 * &b pow 3 * &a pow 6 + &23328 * &b * &a pow 9 == &A)
        (mod &p) /\
        ((&21:int) * &b pow 4 * &a -
         (&612 * &b pow 2 * &a pow 4 + &3888 * &a pow 7) == &B) (mod &p) /\
        ((&66:int) * &b * &a pow 2 == &C) (mod &p)
        ==> (t + nt) MOD p = 0
        ==> (C + t) MOD p = u
        ==> (u * nt) MOD p = v
        ==> (B + v) MOD p = w
        ==> (w * t) MOD p = x
        ==> (A + x) MOD p = r
        ==> (beal_klein_iinvdata_rhs (&a) (&b) (&t) == &r) (mod &p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[beal_klein_iinvdata_rhs] THEN
  MATCH_MP_TAC BEAL_KLEIN_SIEVE_CUBIC_INT THEN
  MAP_EVERY EXISTS_TAC
   [`(&A):int`; `(&B):int`; `(&C):int`; `(&nt):int`; `(&u):int`;
    `(&v):int`; `(&w):int`; `(&x):int`] THEN
  ASM_SIMP_TAC[BEAL_KLEIN_SIEVE_CG_ADD0; BEAL_KLEIN_SIEVE_CG_MUL0;
               BEAL_KLEIN_SIEVE_NEGC]);;

(* the whole projection for a slice of non-squares *)

let BEAL_KLEIN_SIEVE_SLICE = prove
 (`!p a b A B C s t nt u v w x r Q.
        ((&b:int) pow 7 + &938 * &b pow 5 * &a pow 3 +
         &9288 * &b pow 3 * &a pow 6 + &23328 * &b * &a pow 9 == &A)
        (mod &p) /\
        ((&21:int) * &b pow 4 * &a -
         (&612 * &b pow 2 * &a pow 4 + &3888 * &a pow 7) == &B) (mod &p) /\
        ((&66:int) * &b * &a pow 2 == &C) (mod &p)
        ==> ((&s:int) - &163840 == &t) (mod &p)
        ==> (t + nt) MOD p = 0
        ==> (C + t) MOD p = u
        ==> (u * nt) MOD p = v
        ==> (B + v) MOD p = w
        ==> (w * t) MOD p = x
        ==> (A + x) MOD p = r
        ==> beal_klein_sieve_nsq p (&r)
        ==> beal_klein_sieve_sln a b p Q
        ==> beal_klein_sieve_kill (beal_klein_sieve_rc1 p s) Q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`a:num`; `b:num`; `p:num`; `Q:num->bool`; `s:num`; `t:num`;
                `r:num`] BEAL_KLEIN_SIEVE_PROJN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[BEAL_KLEIN_SIEVE_CUBIC]);;


(* non-squares modulo p, by a chain over the residues *)

let beal_klein_sieve_nsb = new_definition
 `beal_klein_sieve_nsb (p:num) (r:num) (n:num) <=>
        !c. c < n ==> ~((c * c) MOD p = r)`;;

let BEAL_KLEIN_SIEVE_NSB0 = prove
 (`!p r. beal_klein_sieve_nsb p r 0`,
  REWRITE_TAC[beal_klein_sieve_nsb; LT]);;

let BEAL_KLEIN_SIEVE_NSBS = prove
 (`!p r c v c1.
        beal_klein_sieve_nsb p r c ==> (c * c) MOD p = v ==> ~(v = r)
        ==> SUC c = c1 ==> beal_klein_sieve_nsb p r c1`,
  ASM_SMT_TAC[beal_klein_sieve_nsb; LT]);;

let BEAL_KLEIN_SIEVE_NSQ_FIN = prove
 (`!p r. ~(p = 0) ==> r < p ==> beal_klein_sieve_nsb p r p
         ==> beal_klein_sieve_nsq p (&r)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_klein_sieve_nsb; beal_klein_sieve_nsq] THEN
  DISCH_TAC THEN X_GEN_TAC `y:int` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`y:int`; `(&p):int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?c. (&c:int) = y rem &p` (X_CHOOSE_TAC `c:num`) THENL
   [ASM_MESON_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:num`) THEN REWRITE_TAC[NOT_IMP] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[GSYM INT_OF_NUM_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `(c * c == r) (mod p)` MP_TAC THENL
   [ASM_REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
    UNDISCH_TAC `((y:int) pow 2 == &r) (mod &p)` THEN
    REWRITE_TAC[GSYM INT_REM_EQ; INT_POW_2] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC INT_REM_DOWN_CONV THEN REFL_TAC;
    ASM_SIMP_TAC[CONG; MOD_LT]]);;

(* the coefficients of the cubic modulo p, in stages *)

let BEAL_KLEIN_SIEVE_COEF_SUM = prove
 (`!n X b7 p1 p2 p3 m1 m2 m3 s1 s2 A:int.
        (X == b7 + p1 + p2 + p3) (mod n) /\
        (p1 == m1) (mod n) /\ (p2 == m2) (mod n) /\ (p3 == m3) (mod n) /\
        (b7 + m1 == s1) (mod n) /\ (s1 + m2 == s2) (mod n) /\
        (s2 + m3 == A) (mod n)
        ==> (X == A) (mod n)`,
  CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_SIEVE_COEF_A = prove
 (`!n a b c1 c2 c3 k1 k2 k3 b5 b3 b7 m1 m2 m3 s1 s2 A:int.
        (c1 * a pow 3 == k1) (mod n) /\ (c2 * a pow 6 == k2) (mod n) /\
        (c3 * a pow 9 == k3) (mod n) /\
        (b pow 3 == b3) (mod n) /\ (b pow 5 == b5) (mod n) /\
        (b pow 7 == b7) (mod n) /\
        (k1 * b5 == m1) (mod n) /\ (k2 * b3 == m2) (mod n) /\
        (k3 * b == m3) (mod n) /\
        (b7 + m1 == s1) (mod n) /\ (s1 + m2 == s2) (mod n) /\
        (s2 + m3 == A) (mod n)
        ==> (b pow 7 + c1 * b pow 5 * a pow 3 + c2 * b pow 3 * a pow 6 +
             c3 * b * a pow 9 == A) (mod n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_KLEIN_SIEVE_COEF_SUM THEN
  MAP_EVERY EXISTS_TAC
   [`b7:int`; `k1 * b5:int`; `k2 * b3:int`; `k3 * b:int`; `m1:int`;
    `m2:int`; `m3:int`; `s1:int`; `s2:int`] THEN
  ASM_REWRITE_TAC[INT_ARITH `(b:int) pow 7 + c1 * b pow 5 * a pow 3 + c2 * b pow 3 * a pow 6 + c3 *
    b * a pow 9 = b pow 7 + (c1 * a pow 3) * b pow 5 + (c2 * a pow 6) * b pow 3 + (c3 * a pow 9) *
    b`] THEN
  ASM_SMT_TAC[INT_CONG_ADD; INT_CONG_MUL; INT_CONG_REFL]);;

let BEAL_KLEIN_SIEVE_COEF_B = prove
 (`!n a b c4 c5 c6 k4 k5 k6 b2 b4 m4 m5 s3 B:int.
        (c4 * a == k4) (mod n) /\ (c5 * a pow 4 == k5) (mod n) /\
        (c6 * a pow 7 == k6) (mod n) /\
        (b pow 2 == b2) (mod n) /\ (b pow 4 == b4) (mod n) /\
        (k4 * b4 == m4) (mod n) /\ (k5 * b2 == m5) (mod n) /\
        (m5 + k6 == s3) (mod n) /\ (B + s3 == m4) (mod n)
        ==> (c4 * b pow 4 * a - (c5 * b pow 2 * a pow 4 + c6 * a pow 7) == B)
            (mod n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(c4 * b pow 4 * a - (c5 * b pow 2 * a pow 4 + c6 * a pow 7):int ==
     k4 * b4 - (k5 * b2 + k6)) (mod n)`
  MP_TAC THENL
   [REWRITE_TAC[INT_ARITH
     `c4 * b pow 4 * a - (c5 * b pow 2 * a pow 4 + c6 * a pow 7):int =
      (c4 * a) * b pow 4 - ((c5 * a pow 4) * b pow 2 + c6 * a pow 7)`] THEN
    ASM_SMT_TAC[INT_CONG_SUB; INT_CONG_ADD; INT_CONG_MUL];
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE]);;

let BEAL_KLEIN_SIEVE_COEF_C = prove
 (`!n a b c7 k7 C:int.
        (c7 * a pow 2 == k7) (mod n) /\ (k7 * b == C) (mod n)
        ==> (c7 * b * a pow 2 == C) (mod n)`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`(a:int) pow 2`,`a2:int`) THEN GEN_TAC THEN
  CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_SIEVE_SLICE2 = prove
 (`!p a b k1 k2 k3 k4 k5 k6 k7 b2 b3 b4 b5 b7 m1 m2 m3 s1 s2 A m4 m5 s3 B C
    s t nt u v w x r Q.
        ((&938:int) * &a pow 3 == &k1) (mod &p) /\
        ((&9288:int) * &a pow 6 == &k2) (mod &p) /\
        ((&23328:int) * &a pow 9 == &k3) (mod &p) /\
        ((&21:int) * &a == &k4) (mod &p) /\
        ((&612:int) * &a pow 4 == &k5) (mod &p) /\
        ((&3888:int) * &a pow 7 == &k6) (mod &p) /\
        ((&66:int) * &a pow 2 == &k7) (mod &p)
        ==> ((&b:int) pow 2 == &b2) (mod &p) /\
            ((&b:int) pow 3 == &b3) (mod &p) /\
            ((&b:int) pow 4 == &b4) (mod &p) /\
            ((&b:int) pow 5 == &b5) (mod &p) /\
            ((&b:int) pow 7 == &b7) (mod &p)
        ==> (k1 * b5) MOD p = m1 ==> (k2 * b3) MOD p = m2
        ==> (k3 * b) MOD p = m3
        ==> (b7 + m1) MOD p = s1 ==> (s1 + m2) MOD p = s2
        ==> (s2 + m3) MOD p = A
        ==> (k4 * b4) MOD p = m4 ==> (k5 * b2) MOD p = m5
        ==> (m5 + k6) MOD p = s3 ==> (B + s3) MOD p = m4
        ==> (k7 * b) MOD p = C
        ==> beal_klein_sieve_sln a b p Q
        ==> ((&s:int) - &163840 == &t) (mod &p)
        ==> (t + nt) MOD p = 0
        ==> (C + t) MOD p = u
        ==> (u * nt) MOD p = v
        ==> (B + v) MOD p = w
        ==> (w * t) MOD p = x
        ==> (A + x) MOD p = r
        ==> beal_klein_sieve_nsq p (&r)
        ==> beal_klein_sieve_kill (beal_klein_sieve_rc1 p s) Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_KLEIN_SIEVE_SLICE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_KLEIN_SIEVE_COEF_A THEN
    MAP_EVERY EXISTS_TAC
     [`(&k1):int`; `(&k2):int`; `(&k3):int`; `(&b5):int`; `(&b3):int`;
      `(&b7):int`; `(&m1):int`; `(&m2):int`; `(&m3):int`; `(&s1):int`;
      `(&s2):int`] THEN
    ASM_SIMP_TAC[BEAL_KLEIN_SIEVE_CG_ADD0; BEAL_KLEIN_SIEVE_CG_MUL0];
    MATCH_MP_TAC BEAL_KLEIN_SIEVE_COEF_B THEN
    MAP_EVERY EXISTS_TAC
     [`(&k4):int`; `(&k5):int`; `(&k6):int`; `(&b2):int`; `(&b4):int`;
      `(&m4):int`; `(&m5):int`; `(&s3):int`] THEN
    ASM_SIMP_TAC[BEAL_KLEIN_SIEVE_CG_ADD0; BEAL_KLEIN_SIEVE_CG_MUL0];
    ASM_SMT_TAC[BEAL_KLEIN_SIEVE_COEF_C; BEAL_KLEIN_SIEVE_CG_MUL0]]);;

(* the classes of k by the residue of t = k - 163840 *)

let beal_klein_sieve_rc1s = new_definition
 `beal_klein_sieve_rc1s (p:num) (t:num) (k:num) <=>
        ((&k:int) - &163840 == &t) (mod &p)`;;

let BEAL_KLEIN_SIEVE_RC1S = prove
 (`!p s t (Q:num->bool).
        s < p /\ ((&s:int) - &163840 == &t) (mod &p)
        ==> (beal_klein_sieve_kill (beal_klein_sieve_rc1s p t) Q <=>
             beal_klein_sieve_kill (beal_klein_sieve_rc1 p s) Q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_klein_sieve_rc1s p t = beal_klein_sieve_rc1 p s`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM; beal_klein_sieve_rc1s; beal_klein_sieve_rc1] THEN
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_SHIFT_RES]);;

(* the kill of a class from the slice: the coefficients of the cubic in t    *)
(* and its value by Horner's rule, as terms evaluated by the tables          *)

let BEAL_KLEIN_SIEVE_SLICE3 = prove
 (`!p a b k1 k2 k3 k4 k5 k6 k7 b2 b3 b4 b5 b7 A B C t nt r Q.
        ((&938:int) * &a pow 3 == &k1) (mod &p) /\
        ((&9288:int) * &a pow 6 == &k2) (mod &p) /\
        ((&23328:int) * &a pow 9 == &k3) (mod &p) /\
        ((&21:int) * &a == &k4) (mod &p) /\
        ((&612:int) * &a pow 4 == &k5) (mod &p) /\
        ((&3888:int) * &a pow 7 == &k6) (mod &p) /\
        ((&66:int) * &a pow 2 == &k7) (mod &p)
        ==> ((&b:int) pow 2 == &b2) (mod &p) /\
            ((&b:int) pow 3 == &b3) (mod &p) /\
            ((&b:int) pow 4 == &b4) (mod &p) /\
            ((&b:int) pow 5 == &b5) (mod &p) /\
            ((&b:int) pow 7 == &b7) (mod &p)
        ==> beal_klein_sieve_addm p
             (beal_klein_sieve_addm p
               (beal_klein_sieve_addm p b7 (beal_klein_sieve_mulm p k1 b5))
               (beal_klein_sieve_mulm p k2 b3))
             (beal_klein_sieve_mulm p k3 b) = A /\
            beal_klein_sieve_addm p B
             (beal_klein_sieve_addm p (beal_klein_sieve_mulm p k5 b2) k6) =
            beal_klein_sieve_mulm p k4 b4 /\
            beal_klein_sieve_mulm p k7 b = C
        ==> beal_klein_sieve_sln a b p Q
        ==> beal_klein_sieve_addm p t nt = 0
        ==> beal_klein_sieve_addm p A
             (beal_klein_sieve_mulm p t
               (beal_klein_sieve_addm p B
                 (beal_klein_sieve_mulm p nt
                   (beal_klein_sieve_addm p C t)))) = r
        ==> beal_klein_sieve_nsq p (&r)
        ==> beal_klein_sieve_kill (beal_klein_sieve_rc1s p t) Q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[beal_klein_sieve_kill; beal_klein_sieve_rc1s] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_klein_sieve_kill (beal_klein_sieve_rc1 p (k MOD p)) Q`
  MP_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[beal_klein_sieve_kill; beal_klein_sieve_rc1]] THEN
  MP_TAC(SPECL
   [`p:num`; `a:num`; `b:num`; `k1:num`; `k2:num`; `k3:num`; `k4:num`;
    `k5:num`; `k6:num`; `k7:num`; `b2:num`; `b3:num`; `b4:num`; `b5:num`;
    `b7:num`;
    `beal_klein_sieve_mulm p k1 b5`; `beal_klein_sieve_mulm p k2 b3`;
    `beal_klein_sieve_mulm p k3 b`;
    `beal_klein_sieve_addm p b7 (beal_klein_sieve_mulm p k1 b5)`;
    `beal_klein_sieve_addm p
      (beal_klein_sieve_addm p b7 (beal_klein_sieve_mulm p k1 b5))
      (beal_klein_sieve_mulm p k2 b3)`;
    `A:num`;
    `beal_klein_sieve_mulm p k4 b4`; `beal_klein_sieve_mulm p k5 b2`;
    `beal_klein_sieve_addm p (beal_klein_sieve_mulm p k5 b2) k6`;
    `B:num`; `C:num`; `k MOD p`; `t:num`; `nt:num`;
    `beal_klein_sieve_addm p C t`;
    `beal_klein_sieve_mulm p (beal_klein_sieve_addm p C t) nt`;
    `beal_klein_sieve_addm p B
      (beal_klein_sieve_mulm p (beal_klein_sieve_addm p C t) nt)`;
    `beal_klein_sieve_mulm p
      (beal_klein_sieve_addm p B
        (beal_klein_sieve_mulm p (beal_klein_sieve_addm p C t) nt)) t`;
    `r:num`; `Q:num->bool`] BEAL_KLEIN_SIEVE_SLICE2) THEN
  ASM_SMT_TAC[beal_klein_sieve_mulm; beal_klein_sieve_addm; BEAL_KLEIN_SIEVE_SHIFT_MOD]);;

(* the masks: the bits of a numeral *)

let BEAL_KLEIN_SIEVE_MASKEV = prove
 (`!n kk mask a b s i.
        (a MOD n * n + b MOD n) * kk + s MOD kk = i
        ==> (beal_klein_mask_test n kk mask (&a) (&b) (&s) <=>
             ODD (mask DIV 2 EXP i))`,
  ASM_SIMP_TAC[beal_klein_mask_test; beal_klein_residue; INT_OF_NUM_REM; NUM_OF_INT_OF_NUM]);;

let BEAL_KLEIN_SIEVE_BIT_S0 = prove
 (`!n i i1. SUC i = i1
            ==> (ODD (NUMERAL (BIT0 n) DIV 2 EXP i1) <=>
                 ODD (NUMERAL n DIV 2 EXP i))`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [BIT0_THM] THEN
  ASM_SMT_TAC[EXP; MULT_2; DIV_MULT2]);;

let BEAL_KLEIN_SIEVE_BIT_S1 = prove
 (`!n i i1. SUC i = i1
            ==> (ODD (NUMERAL (BIT1 n) DIV 2 EXP i1) <=>
                 ODD (NUMERAL n DIV 2 EXP i))`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [BIT1_THM] THEN
  SPEC_TAC(`NUMERAL n`,`m:num`) THEN GEN_TAC THEN
  REWRITE_TAC[EXP; GSYM DIV_DIV] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let BEAL_KLEIN_SIEVE_BIT_Z0 = prove
 (`!n. ODD (NUMERAL (BIT0 n) DIV 2 EXP 0) <=> F`,
  ASM_SIMP_TAC[EXP; DIV_1; BIT0_THM; ODD_ADD]);;

let BEAL_KLEIN_SIEVE_BIT_Z1 = prove
 (`!n. ODD (NUMERAL (BIT1 n) DIV 2 EXP 0) <=> T`,
  GEN_TAC THEN REWRITE_TAC[EXP; DIV_1] THEN
  ASM_SIMP_TAC[BIT1_THM; ODD; ODD_ADD]);;

let BEAL_KLEIN_SIEVE_BIT_E = prove
 (`!i. ODD (NUMERAL _0 DIV 2 EXP i) <=> F`,
  ASM_SIMP_TAC[DIV_0; ODD]);;

(* the exact cases *)

let BEAL_KLEIN_SIEVE_QPOLY = prove
 (`!q h t a1 a2 a3 b1 b2 b3 c1.
        &938 * q pow 3 = a1 /\ &9288 * q pow 6 = a2 /\
        &23328 * q pow 9 = a3 /\ &21 * q = b1 /\ &612 * q pow 4 = b2 /\
        &3888 * q pow 7 = b3 /\ &66 * q pow 2 = c1
        ==> beal_klein_iinvdata_rhs q h t =
            (h pow 7 + a1 * h pow 5 + a2 * h pow 3 + a3 * h) +
            ((b1 * h pow 4 - (b2 * h pow 2 + b3)) - (c1 * h + t) * t) * t`,
  ASM_SMT_TAC[beal_klein_iinvdata_rhs]);;



let BEAL_KLEIN_SIEVE_EX_HIT = prove
 (`!q h k t a.
        (&k:int) - &163840 = t ==> &0 <= a
        ==> a pow 2 = beal_klein_iinvdata_rhs q h t
        ==> MEM (q,h,t,a) beal_klein_candidates \/
            MEM (q,h,t,a) beal_klein_exceptions
        ==> beal_klein_sieve_syzq q h k`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REPEAT DISCH_TAC THEN REWRITE_TAC[beal_klein_sieve_syzq] THEN
  DISCH_TAC THEN X_GEN_TAC `j:int` THEN STRIP_TAC THEN
  SUBGOAL_THEN `j:int = a` (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(SPECL [`2`; `j:int`; `a:int`] INT_POW_LT2) THEN
  ASM_SMT_TAC[INT_POW_LT2]);;

let BEAL_KLEIN_SIEVE_EX_OUT = prove
 (`!q h k. 262144 <= k ==> beal_klein_sieve_syzq q h k`,
  REWRITE_TAC[beal_klein_sieve_syzq; GSYM NOT_LT] THEN MESON_TAC[]);;

let BEAL_KLEIN_SIEVE_EX_NEG = prove
 (`!q h k t.
        (&k:int) - &163840 = t ==> beal_klein_iinvdata_rhs q h t < &0
        ==> beal_klein_sieve_syzq q h k`,
  ASM_SMT_TAC[beal_klein_sieve_syzq; INT_LE_POW_2]);;

let BEAL_KLEIN_SIEVE_EX_BETW = prove
 (`!q h k t a.
        (&k:int) - &163840 = t ==> &0 <= a
        ==> a pow 2 < beal_klein_iinvdata_rhs q h t
        ==> beal_klein_iinvdata_rhs q h t < (a + &1) pow 2
        ==> beal_klein_sieve_syzq q h k`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REPEAT DISCH_TAC THEN REWRITE_TAC[beal_klein_sieve_syzq] THEN
  DISCH_TAC THEN X_GEN_TAC `j:int` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`2`; `j:int`; `a:int`] INT_POW_LE2) THEN
  MP_TAC(SPECL [`2`; `a + &1:int`; `j:int`] INT_POW_LE2) THEN
  ASM_INT_ARITH_TAC);;

(* from the rows to the statement *)

let BEAL_KLEIN_SIEVE_SYZQ_FIN = prove
 (`(!i j. i < 13 /\ j < 249
          ==> !k. k < 277200
                  ==> beal_klein_sieve_syzq (&i - &6) (&j - &124) k)
   ==> !q h. abs q <= &6 /\ abs h <= &124
             ==> !t. -- &163840 <= t /\ t < &98304
                     ==> !j. &0 <= j /\
                             j pow 2 = beal_klein_iinvdata_rhs q h t /\
                             beal_klein_allowed q h t
                             ==> MEM (q,h,t,j) beal_klein_candidates \/
                                 MEM (q,h,t,j) beal_klein_exceptions`,
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`num_of_int(q + &6)`; `num_of_int(h + &124)`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `num_of_int(t + &163840)`) THEN
  ASM_SMT_TAC[beal_klein_sieve_syzq]);;

(* ------------------------------------------------------------------------- *)
(* The rows together.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_SIEVE_SYZQ_ROWS = prove
 (`beal_klein_sieve_upto
    (\i. beal_klein_sieve_upto
          (\j. !k. k < 277200
                   ==> beal_klein_sieve_syzq (&i - &6) (&j - &124) k) 249) 13
   ==> !i j. i < 13 /\ j < 249
             ==> !k. k < 277200
                     ==> beal_klein_sieve_syzq (&i - &6) (&j - &124) k`,
  REWRITE_TAC[beal_klein_sieve_upto] THEN MESON_TAC[]);;

(* ========================================================================= *)
(* The OCaml side.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The tree: levels 1 to 6 with their radices and the moduli of their kills; *)
(* level 7 has the 15 members of a class of level 6.                         *)
(* ------------------------------------------------------------------------- *)

let beal_ks1_rad = [|0; 4; 5; 3; 4; 7; 11; 15|];;
let beal_ks1_tst = [|0; 4; 5; 3; 16; 7; 11|];;
let beal_ks1_nlev = 6;;
let beal_ks1_mi = Array.make 8 1;;
for i = 1 to 7 do beal_ks1_mi.(i) <- beal_ks1_mi.(i - 1) * beal_ks1_rad.(i) done;;
let beal_ks1_n = beal_ks1_mi.(7);;
let beal_ks1_j = beal_ks1_rad.(7);;
let beal_ks1_off = 163840;;

(* the moduli of the kills of single members *)

let beal_ks1_leaf =
  [|13; 17; 19; 23; 29; 31; 37; 41; 43; 47; 53; 59; 61; 67; 71; 73|];;
let beal_ks1_nleaf = Array.length beal_ks1_leaf;;

let beal_ks_qv = `Q:num->bool`;;

(* the lists of radices [r_i; ...; r_1] *)

let beal_ks1_rr = Array.make 8 beal_ks_nil;;
for i = 1 to 7 do
  beal_ks1_rr.(i) <- mk_comb(beal_ks_consd beal_ks1_rad.(i),beal_ks1_rr.(i - 1))
done;;

let beal_ks1_cl = mk_comb(`beal_klein_sieve_cl1`,beal_ks_num beal_ks1_n);;
let beal_ks1_stz =
  list_mk_comb(`beal_klein_sieve_stz:((num)list->(num)list->num->bool)->(num->bool)->(num)list->(num)list->bool`,
               [beal_ks1_cl; beal_ks_qv]);;

(* the functions \u. stz cl Q rr_i (CONS d u): the state before the child d  *)
(* of the class u of level i - 1                                             *)

let beal_ks1_fns =
  Array.init 8 (fun i -> if i = 0 then [||] else
    Array.init (beal_ks1_rad.(i) + 1) (fun d ->
      mk_abs(beal_ks_uv,
        mk_comb(mk_comb(beal_ks1_stz,beal_ks1_rr.(i)),
                mk_comb(beal_ks_consd d,beal_ks_uv)))));;

(* |- mm rr_i = M_i *)

let beal_ks1_mmth = Array.init 7 (fun i ->
  (REWRITE_CONV[beal_klein_sieve_mm] THENC NUM_REDUCE_CONV)
    (mk_comb(`beal_klein_sieve_mm`,beal_ks1_rr.(i))));;

(* ------------------------------------------------------------------------- *)
(* The moduli of the kills, with the lemmas that are generic in the path u.  *)
(* ------------------------------------------------------------------------- *)

type beal_ks1_km = {
  kp : int;                              (* the modulus                      *)
  km : beal_ks_mod;
  kfnr : term array array;               (* i, a: \u. val1 rr_i u MOD p = a  *)
  kmu : int array;                       (* i: M_i mod p                     *)
  kmuth : thm array;                     (* i: |- mm rr_i MOD p = mu         *)
  kwk : term array;                      (* s: (\u. kill (rc1 p s) Q) []     *)
  kbk : thm array;                       (* s: |- kill (rc1 p s) Q = wk      *)
  kres0 : thm;                           (* |- (\u. val1 [] u MOD p = 0) []  *)
  kstep : thm array;                     (* i: the step lemma of level i     *)
  kresstep : thm array;                  (* i: the residue step to level i   *)
  kgres : thm array array array;         (* i, a, d: generic residue step    *)
  kgkill : thm array array array;        (* i, a, d: generic kill            *)
  kres : thm array array};;              (* i, c: residue of the class c     *)

let beal_ks1_val1_c = `beal_klein_sieve_val1`
and beal_ks1_kill_c = `beal_klein_sieve_kill:(num->bool)->(num->bool)->bool`
and beal_ks1_rc1_c = `beal_klein_sieve_rc1`;;

let beal_ks1_kms : (int,beal_ks1_km) Hashtbl.t = Hashtbl.create 100;;

let beal_ks1_km p =
  try Hashtbl.find beal_ks1_kms p with Not_found ->
  let num = beal_ks_num in
  let pt = num p in
  let fnr = Array.init 7 (fun i -> Array.init p (fun a ->
    mk_abs(beal_ks_uv,
      mk_eq(mk_binop beal_ks_mod_tm
              (mk_comb(mk_comb(beal_ks1_val1_c,beal_ks1_rr.(i)),beal_ks_uv)) pt,
            num a)))) in
  let mu = Array.init 7 (fun i -> beal_ks1_mi.(i) mod p) in
  let muth = Array.init 7 (fun i ->
    let th = NUM_MOD_CONV(mk_binop beal_ks_mod_tm
                            (mk_small_numeral beal_ks1_mi.(i)) pt) in
    CONV_RULE(LAND_CONV(LAND_CONV(K(SYM beal_ks1_mmth.(i))))) th) in
  let wk = Array.init p (fun s ->
    mk_comb(mk_abs(beal_ks_uv,
      mk_comb(mk_comb(beal_ks1_kill_c,
                      mk_comb(mk_comb(beal_ks1_rc1_c,pt),num s)),beal_ks_qv)),
      beal_ks_nil)) in
  let bk = Array.map (fun tm -> SYM(BETA_CONV tm)) wk in
  let res0 =
    let tm = mk_comb(fnr.(0).(0),beal_ks_nil) in
    EQT_ELIM((BETA_CONV THENC
              REWRITE_CONV[beal_klein_sieve_val1; MOD_0]) tm) in
  let k = { kp = p; km = beal_ks_mod p; kfnr = fnr; kmu = mu; kmuth = muth;
            kwk = wk; kbk = bk; kres0 = res0;
            kstep = Array.make 8 beal_ks_dummy;
            kresstep = Array.make 7 beal_ks_dummy;
            kgres = Array.init 7 (fun i -> if i = 0 then [||] else
                      Array.init p (fun a ->
                        Array.make beal_ks1_rad.(i) beal_ks_dummy));
            kgkill = Array.init 8 (fun i -> if i = 0 then [||] else
                      Array.init p (fun a ->
                        Array.make beal_ks1_rad.(i) beal_ks_dummy));
            kres = Array.init 7 (fun i ->
                      Array.make beal_ks1_mi.(i) beal_ks_dummy) } in
  (Hashtbl.add beal_ks1_kms p k; k);;

let beal_ks1_lvkm = Array.init 7 (fun i ->
  if i = 0 then beal_ks1_km 4 else beal_ks1_km beal_ks1_tst.(i));;
let beal_ks1_leafkm = Array.map beal_ks1_km beal_ks1_leaf;;

(* variables of the lemmas *)

let beal_ks_v_n = beal_ks_nvar "n" and beal_ks_v_p = beal_ks_nvar "p"
and beal_ks_v_t = beal_ks_nvar "t" and beal_ks_v_r = beal_ks_nvar "r"
and beal_ks_v_rr = `rr:(num)list` and beal_ks_v_mu = beal_ks_nvar "mu"
and beal_ks_v_d = beal_ks_nvar "d" and beal_ks_v_td = beal_ks_nvar "td"
and beal_ks_v_d' = beal_ks_nvar "d'" and beal_ks_v_a = beal_ks_nvar "a"
and beal_ks_v_s = beal_ks_nvar "s" and beal_ks_v_a' = beal_ks_nvar "a'"
and beal_ks_v_r' = beal_ks_nvar "r'";;

(* the step lemma of level i (the members if i = 7) for the modulus of k:    *)
(* |- (mu * d) MOD p = td ==> SUC d = d' ==> (a + td) MOD p = s              *)
(*    ==> val1 rr u MOD p = a ==> kill (rc1 p s) Q                           *)
(*    ==> (stz cl Q rr_i (CONS d u) <=> stz cl Q rr_i (CONS d' u))           *)

let beal_ks1_step =
  let cls = SPEC_ALL BEAL_KLEIN_SIEVE_STEP1_CLS
  and mem = SPEC_ALL BEAL_KLEIN_SIEVE_STEP1_MEM in
  fun (k:beal_ks1_km) i ->
    if k.kstep.(i) != beal_ks_dummy then k.kstep.(i) else
    let num = beal_ks_num in
    let p = k.kp in
    let th0 =
      if i <= beal_ks1_nlev then
        (let t = beal_ks1_mi.(i) / p in
         (if t * p <> beal_ks1_mi.(i) then failwith "beal_ks1_step: modulus");
         INST [mk_small_numeral beal_ks1_n,beal_ks_v_n; num p,beal_ks_v_p;
               mk_small_numeral t,beal_ks_v_t;
               num beal_ks1_rad.(i),beal_ks_v_r;
               beal_ks1_rr.(i - 1),beal_ks_v_rr;
               num k.kmu.(i - 1),beal_ks_v_mu] cls)
      else
        INST [mk_small_numeral beal_ks1_n,beal_ks_v_n; num p,beal_ks_v_p;
              num beal_ks1_rad.(i),beal_ks_v_r;
              beal_ks1_rr.(i - 1),beal_ks_v_rr;
              num k.kmu.(i - 1),beal_ks_v_mu] mem in
    let c1 = lhand(lhand(concl th0)) in
    let c1th = EQT_ELIM((REWRITE_CONV[beal_ks1_mmth.(i - 1)] THENC
                         NUM_REDUCE_CONV) c1) in
    let th = MP th0 (CONJ c1th k.kmuth.(i - 1)) in
    (k.kstep.(i) <- th; th);;

(* the generic kill of the child d (member d if i = 7) of a class u of level *)
(* i - 1 whose value is a modulo p:                                          *)
(*   fnr_(i-1),a u, wk_s |- fns_i,d u = fns_i,(d+1) u                        *)

let beal_ks1_gkill (k:beal_ks1_km) i a d =
  let g = k.kgkill.(i).(a) in
  if g.(d) != beal_ks_dummy then g.(d) else
  let num = beal_ks_num in
  let p = k.kp in
  let mu = k.kmu.(i - 1) in
  let td = (mu * d) mod p in
  let s = (a + td) mod p in
  let th0 = INST [num d,beal_ks_v_d; num td,beal_ks_v_td;
                  num (d + 1),beal_ks_v_d'; num a,beal_ks_v_a;
                  num s,beal_ks_v_s] (beal_ks1_step k i) in
  let th1 = MP (MP (MP th0 (beal_ks_mulf k.km mu d))
                   (beal_ks_suc d)) (beal_ks_addf k.km a td) in
  let wr = mk_comb(k.kfnr.(i - 1).(a),beal_ks_uv) in
  let th2 = MP th1 (EQ_MP (BETA wr) (ASSUME wr)) in
  let th3 = MP th2 (EQ_MP (SYM k.kbk.(s)) (ASSUME k.kwk.(s))) in
  let ws = mk_comb(beal_ks1_fns.(i).(d),beal_ks_uv)
  and ws' = mk_comb(beal_ks1_fns.(i).(d + 1),beal_ks_uv) in
  let th4 = TRANS (TRANS (BETA ws) th3) (SYM (BETA ws')) in
  (g.(d) <- th4; th4);;

(* the generic residue step: fnr_(i-1),a u |- fnr_i,a' (CONS d u) *)

let beal_ks1_resstep =
  let rs = SPEC_ALL BEAL_KLEIN_SIEVE_VAL1_STEP in
  fun (k:beal_ks1_km) i ->
    if k.kresstep.(i) != beal_ks_dummy then k.kresstep.(i) else
    let num = beal_ks_num in
    let th0 = INST [num k.kp,beal_ks_v_p; num beal_ks1_rad.(i),beal_ks_v_r;
                    beal_ks1_rr.(i - 1),beal_ks_v_rr;
                    num k.kmu.(i - 1),beal_ks_v_mu] rs in
    let th = MP th0 k.kmuth.(i - 1) in
    (k.kresstep.(i) <- th; th);;

let beal_ks1_gres (k:beal_ks1_km) i a d =
  let g = k.kgres.(i).(a) in
  if g.(d) != beal_ks_dummy then g.(d) else
  let num = beal_ks_num in
  let p = k.kp in
  let mu = k.kmu.(i - 1) in
  let td = (mu * d) mod p in
  let a' = (a + td) mod p in
  let th0 = INST [num d,beal_ks_v_d; num td,beal_ks_v_td;
                  num a,beal_ks_v_a; num a',beal_ks_v_a']
                 (beal_ks1_resstep k i) in
  let th1 = MP (MP th0 (beal_ks_mulf k.km mu d)) (beal_ks_addf k.km a td) in
  let wr = mk_comb(k.kfnr.(i - 1).(a),beal_ks_uv) in
  let th2 = MP th1 (EQ_MP (BETA wr) (ASSUME wr)) in
  let wr' = mk_comb(k.kfnr.(i).(a'),mk_comb(beal_ks_consd d,beal_ks_uv)) in
  let th3 = EQ_MP (SYM (BETA_CONV wr')) th2 in
  (g.(d) <- th3; th3);;

(* entering the child d of u and leaving it (generic in u), the start and    *)
(* the end of the chain, the generic lemma of an exempt member               *)

let beal_ks1_genter =
  let zero = SPEC_ALL BEAL_KLEIN_SIEVE_STZ_ZERO in
  let memo = Array.init 7 (fun i -> if i = 0 then [||] else
               Array.make beal_ks1_rad.(i) beal_ks_dummy) in
  fun i d ->
    if memo.(i).(d) != beal_ks_dummy then memo.(i).(d) else
    let num = beal_ks_num in
    let th0 = PINST [`:num`,`:A`; `:num`,`:R`]
       [beal_ks1_cl,`cl:(num)list->(num)list->num->bool`;
        num beal_ks1_rad.(i + 1),beal_ks_v_r; beal_ks1_rr.(i),beal_ks_v_rr;
        mk_comb(beal_ks_consd d,beal_ks_uv),beal_ks_uv] zero in
    let ws = mk_comb(beal_ks1_fns.(i).(d),beal_ks_uv)
    and ws' = mk_comb(beal_ks1_fns.(i + 1).(0),
                      mk_comb(beal_ks_consd d,beal_ks_uv)) in
    let th = TRANS (TRANS (BETA ws) (SYM th0)) (SYM (BETA_CONV ws')) in
    (memo.(i).(d) <- th; th);;

let beal_ks1_gcarry =
  let carry = SPEC_ALL BEAL_KLEIN_SIEVE_CARRY1 in
  let memo = Array.init 7 (fun i -> if i = 0 then [||] else
               Array.make beal_ks1_rad.(i) beal_ks_dummy) in
  fun i d ->
    if memo.(i).(d) != beal_ks_dummy then memo.(i).(d) else
    let num = beal_ks_num in
    let r = beal_ks1_rad.(i + 1) in
    let th0 = INST [mk_small_numeral beal_ks1_n,beal_ks_v_n; num r,beal_ks_v_r;
                    num beal_ks1_rad.(i),beal_ks_v_r';
                    beal_ks1_rr.(i - 1),beal_ks_v_rr;
                    num d,beal_ks_v_d; num (d + 1),beal_ks_v_d'] carry in
    let th1 = MP (MP th0 (EQF_ELIM(NUM_EQ_CONV(rand(lhand(concl th0))))))
                 (beal_ks_suc d) in
    let ws = mk_comb(beal_ks1_fns.(i + 1).(r),
                     mk_comb(beal_ks_consd d,beal_ks_uv))
    and ws' = mk_comb(beal_ks1_fns.(i).(d + 1),beal_ks_uv) in
    let th = TRANS (TRANS (BETA_CONV ws) th1) (SYM (BETA ws')) in
    (memo.(i).(d) <- th; th);;

let beal_ks1_start =
  let th0 = PINST [`:num`,`:A`; `:num`,`:R`]
     [beal_ks1_cl,`cl:(num)list->(num)list->num->bool`;
      beal_ks_num beal_ks1_rad.(1),beal_ks_v_r]
     (SPEC_ALL BEAL_KLEIN_SIEVE_STZ_START) in
  let ws = mk_comb(beal_ks1_fns.(1).(0),beal_ks_nil) in
  EQ_MP (SYM (BETA_CONV ws)) th0;;

let beal_ks1_final =
  let r = beal_ks1_rad.(1) in
  let th0 = INST [mk_small_numeral beal_ks1_n,beal_ks_v_n;
                  beal_ks_num r,beal_ks_v_r]
                 (SPEC_ALL BEAL_KLEIN_SIEVE_FINAL1) in
  let th1 = MP th0 (EQF_ELIM(NUM_EQ_CONV(rand(lhand(concl th0))))) in
  let ws = mk_comb(beal_ks1_fns.(1).(r),beal_ks_nil) in
  MP th1 (EQ_MP (BETA_CONV ws) (ASSUME ws));;

let beal_ks1_gex =
  let ex = SPEC_ALL BEAL_KLEIN_SIEVE_STEP1_EX in
  let memo = Array.make beal_ks1_j beal_ks_dummy in
  fun j ->
    if memo.(j) != beal_ks_dummy then memo.(j) else
    let num = beal_ks_num in
    let th0 = INST [mk_small_numeral beal_ks1_n,beal_ks_v_n;
                    num beal_ks1_j,beal_ks_v_r;
                    beal_ks1_rr.(6),beal_ks_v_rr;
                    num j,beal_ks_v_d; num (j + 1),beal_ks_v_d'] ex in
    let c1 = lhand(concl th0) in
    let c1th = EQT_ELIM((REWRITE_CONV[beal_ks1_mmth.(6)] THENC
                         NUM_REDUCE_CONV) c1) in
    let th1 = UNDISCH(MP (MP th0 c1th) (beal_ks_suc j)) in
    let ws = mk_comb(beal_ks1_fns.(7).(j),beal_ks_uv)
    and ws' = mk_comb(beal_ks1_fns.(7).(j + 1),beal_ks_uv) in
    let th = TRANS (TRANS (BETA ws) th1) (SYM (BETA ws')) in
    (memo.(j) <- th; th);;

(* ------------------------------------------------------------------------- *)
(* The classes: paths, and the lemmas of each class, made on demand as       *)
(* instances of the generic ones. The class c of level i has the parent      *)
(* c mod M_(i-1) and the digit c / M_(i-1).                                  *)
(* ------------------------------------------------------------------------- *)

let beal_ks1_path =
  Array.init 7 (fun i -> Array.make beal_ks1_mi.(i) beal_ks_nil);;
let beal_ks1_enter =
  Array.init 7 (fun i -> Array.make beal_ks1_mi.(i) beal_ks_dummy);;
let beal_ks1_carry =
  Array.init 7 (fun i -> Array.make beal_ks1_mi.(i) beal_ks_dummy);;
let beal_ks1_klem =
  Array.init 7 (fun i -> Array.make beal_ks1_mi.(i) beal_ks_dummy);;
let beal_ks1_mlem : thm array array = Array.make beal_ks1_nleaf [||];;

let beal_ks1_cnt_inst = ref 0 and beal_ks1_cnt_kill = ref 0
and beal_ks1_cnt_carry = ref 0 and beal_ks1_cnt_fact = ref 0
and beal_ks1_cnt_proj = ref 0 and beal_ks1_cnt_slice = ref 0
and beal_ks1_cnt_exact = ref 0;;

(* the lemma of entering a class; it fixes the term of its path *)

let beal_ks1_get_enter i c =
  let a = beal_ks1_enter.(i) in
  if a.(c) != beal_ks_dummy then a.(c) else
  let m = beal_ks1_mi.(i - 1) in
  let cp = c mod m and d = c / m in
  let th = INST [beal_ks1_path.(i - 1).(cp),beal_ks_uv] (beal_ks1_genter i d) in
  beal_ks1_path.(i).(c) <- rand(rand(concl th));
  a.(c) <- th; th;;

let beal_ks1_get_carry i c =
  let a = beal_ks1_carry.(i) in
  if a.(c) != beal_ks_dummy then a.(c) else
  let m = beal_ks1_mi.(i - 1) in
  let cp = c mod m and d = c / m in
  let th = INST [beal_ks1_path.(i - 1).(cp),beal_ks_uv] (beal_ks1_gcarry i d) in
  a.(c) <- th; th;;

(* |- fnr_i,a path_c: the value of the class modulo p *)

let rec beal_ks1_get_res (k:beal_ks1_km) i c =
  if i = 0 then k.kres0 else
  let a = k.kres.(i) in
  if a.(c) != beal_ks_dummy then a.(c) else
  let m = beal_ks1_mi.(i - 1) in
  let cp = c mod m and d = c / m in
  let g = beal_ks1_gres k i (cp mod k.kp) d in
  let th = INST [beal_ks1_path.(i - 1).(cp),beal_ks_uv] g in
  let th' = beal_ks_cut (beal_ks1_get_res k (i - 1) cp) th in
  beal_ks1_cnt_inst := !beal_ks1_cnt_inst + 1;
  a.(c) <- th'; th';;

(* wk_s |- fns_i,d path = fns_i,(d+1) path: the kill of the class c of level *)
(* i by the modulus of its level                                             *)

let beal_ks1_get_klem i c =
  let a = beal_ks1_klem.(i) in
  if a.(c) != beal_ks_dummy then a.(c) else
  let k = beal_ks1_lvkm.(i) in
  let m = beal_ks1_mi.(i - 1) in
  let cp = c mod m and d = c / m in
  let g = beal_ks1_gkill k i (cp mod k.kp) d in
  let th = INST [beal_ks1_path.(i - 1).(cp),beal_ks_uv] g in
  let th' = beal_ks_cut (beal_ks1_get_res k (i - 1) cp) th in
  beal_ks1_cnt_inst := !beal_ks1_cnt_inst + 1;
  a.(c) <- th'; th';;

(* the kill of the member j of the class c of level 6 by the modulus li *)

let beal_ks1_get_mlem li c j =
  (if Array.length beal_ks1_mlem.(li) = 0 then
     beal_ks1_mlem.(li) <- Array.make beal_ks1_n beal_ks_dummy);
  let a = beal_ks1_mlem.(li) in
  let ix = c * beal_ks1_j + j in
  if a.(ix) != beal_ks_dummy then a.(ix) else
  let k = beal_ks1_leafkm.(li) in
  let g = beal_ks1_gkill k 7 (c mod k.kp) j in
  let th = INST [beal_ks1_path.(6).(c),beal_ks_uv] g in
  let th' = beal_ks_cut (beal_ks1_get_res k 6 c) th in
  beal_ks1_cnt_inst := !beal_ks1_cnt_inst + 1;
  a.(ix) <- th'; th';;

(* the exempt members: Q (val1 rr_7 (CONS j path)) |- fns_7,j path = ...     *)

let beal_ks1_exlem =
  let memo : (int,thm) Hashtbl.t = Hashtbl.create 5000 in
  fun c j ->
    let ix = c * beal_ks1_j + j in
    try Hashtbl.find memo ix with Not_found ->
    let th = INST [beal_ks1_path.(6).(c),beal_ks_uv] (beal_ks1_gex j) in
    (Hashtbl.add memo ix th; th);;

(* ------------------------------------------------------------------------- *)
(* The search side, in ordinary OCaml: the masks, the right-hand side.       *)
(* ------------------------------------------------------------------------- *)

let beal_ks1_maskbits def n =
  let m = dest_numeral(rand(concl def)) in
  let two = Num.num_of_int 2 in
  Array.init n (fun i ->
    Num.mod_num (Num.quo_num m (Num.power_num two (Num.num_of_int i))) two =/
    Num.num_of_int 1);;

let beal_ks1_mask4 = beal_ks1_maskbits beal_klein_mask4 64
and beal_ks1_mask5 = beal_ks1_maskbits beal_klein_mask5 125
and beal_ks1_mask9 = beal_ks1_maskbits beal_klein_mask9 243;;

let beal_ks1_rhsmod q h t m =
  let e = beal_ks_emod in
  let qq = e q m and hh = e h m and tt = e t m in
  let q2 = qq * qq mod m in let q3 = q2 * qq mod m in
  let q4 = q3 * qq mod m in let q6 = q3 * q3 mod m in
  let q7 = q6 * qq mod m in let q9 = q6 * q3 mod m in
  let h2 = hh * hh mod m in let h3 = h2 * hh mod m in
  let h4 = h3 * hh mod m in let h5 = h4 * hh mod m in
  let h7 = h5 * h2 mod m in
  let a = (h7 + 938 mod m * h5 mod m * q3 + 9288 mod m * h3 mod m * q6 +
           23328 mod m * hh mod m * q9) mod m in
  let b = e (21 * h4 mod m * qq -
             (612 mod m * h2 mod m * q4 + 3888 mod m * q7)) m in
  let c = 66 * hh mod m * q2 mod m in
  e (a + e (b - (c + tt) * tt) m * tt) m;;

let beal_ks_isqrt x =
  let rec bs lo hi = if hi - lo <= 1 then lo else
    let mid = (lo + hi) / 2 in
    if mid * mid <= x then bs mid hi else bs lo mid in
  bs 0 (1 lsl 31);;

(* ------------------------------------------------------------------------- *)
(* Non-squares modulo p: |- nsq p (&r).                                      *)
(* ------------------------------------------------------------------------- *)

let beal_ks_nsqf =
  let pv = beal_ks_nvar "p" and rv = beal_ks_nvar "r" and cv = beal_ks_nvar "c"
  and vv = beal_ks_nvar "v" and c1v = beal_ks_nvar "c1" in
  let nsb0 = SPEC_ALL BEAL_KLEIN_SIEVE_NSB0
  and nsbs = SPEC_ALL BEAL_KLEIN_SIEVE_NSBS
  and fin = SPEC_ALL BEAL_KLEIN_SIEVE_NSQ_FIN in
  let memo : (int * int,thm) Hashtbl.t = Hashtbl.create 1000 in
  fun (m:beal_ks_mod) r ->
    try Hashtbl.find memo (m.mp,r) with Not_found ->
    let p = m.mp in
    let num = beal_ks_num in
    let pr = [m.mpt,pv; num r,rv] in
    let nsbs' = INST pr nsbs in
    let th = ref (INST pr nsb0) in
    for c = 0 to p - 1 do
      let v = (c * c) mod p in
      (if v = r then failwith "beal_ks_nsqf: a square");
      th := MP (MP (MP (MP (INST [num c,cv; num v,vv; num (c + 1),c1v] nsbs')
                           !th) (beal_ks_mulf m c c))
                   (EQF_ELIM(NUM_EQ_CONV(mk_eq(num v,num r)))))
               (beal_ks_suc c)
    done;
    let th0 = INST pr fin in
    let th1 = MP th0 (EQF_ELIM(NUM_EQ_CONV(rand(lhand(concl th0))))) in
    let th2 = MP th1 (beal_ks_ltp m r) in
    let res = MP th2 !th in
    (Hashtbl.add memo (m.mp,r) res; res);;

(* ------------------------------------------------------------------------- *)
(* The slices: for a modulus and the residues (a,b) of (q,h), the kills.     *)
(* ------------------------------------------------------------------------- *)

type beal_ks1_slice = {
  stm : term;                    (* the hypothesis sl Q                      *)
  sdead : bool array;            (* s: is the class s of k dead              *)
  sproj : thm array;             (* s: sl Q |- wk_s, made on demand          *)
  sinst : thm;                   (* (q == &a) /\ (h == &b) ==> sl (syzq q h) *)
  smk : int -> thm};;            (* makes the projection                     *)

let beal_ks1_proj (sl:beal_ks1_slice) s =
  let a = sl.sproj in
  if a.(s) != beal_ks_dummy then a.(s) else
  let th = sl.smk s in
  (a.(s) <- th; beal_ks1_cnt_proj := !beal_ks1_cnt_proj + 1; th);;

(* the residues of the coefficients that depend on a, and the powers of b *)

let beal_ks1_acoef =
  let tms = [`(&938:int) * a pow 3`; `(&9288:int) * a pow 6`;
             `(&23328:int) * a pow 9`; `(&21:int) * a`;
             `(&612:int) * a pow 4`; `(&3888:int) * a pow 7`;
             `(&66:int) * a pow 2`] in
  let av = beal_ks_iv "a" in
  let memo : (int * int,thm * int list) Hashtbl.t = Hashtbl.create 500 in
  fun (m:beal_ks_mod) a ->
    try Hashtbl.find memo (m.mp,a) with Not_found ->
    let rs = map (fun tm -> beal_ks_cong m (vsubst [beal_ks_ilit a,av] tm))
                 tms in
    let res = (end_itlist CONJ (map fst rs),map snd rs) in
    (Hashtbl.add memo (m.mp,a) res; res);;

let beal_ks1_bcoef =
  let tms = [`(b:int) pow 2`; `(b:int) pow 3`; `(b:int) pow 4`;
             `(b:int) pow 5`; `(b:int) pow 7`] in
  let bv = beal_ks_iv "b" in
  let memo : (int * int,thm * int list) Hashtbl.t = Hashtbl.create 500 in
  fun (m:beal_ks_mod) b ->
    try Hashtbl.find memo (m.mp,b) with Not_found ->
    let rs = map (fun tm -> beal_ks_cong m (vsubst [beal_ks_ilit b,bv] tm))
                 tms in
    let res = (end_itlist CONJ (map fst rs),map snd rs) in
    (Hashtbl.add memo (m.mp,b) res; res);;

(* |- (&s - &163840 == &t) (mod &p) *)

let beal_ks1_shiftf =
  let memo : (int * int,thm) Hashtbl.t = Hashtbl.create 2000 in
  fun (m:beal_ks_mod) s ->
    try Hashtbl.find memo (m.mp,s) with Not_found ->
    let th = beal_ks_offf m s beal_ks1_off in
    (Hashtbl.add memo (m.mp,s) th; th);;

(* |- kill (rc1s p t) Q = wk_s for the class s of the modulus of k, where t  *)
(* is the residue of s - 163840                                              *)

let beal_ks1_rceq =
  let lem = SPEC_ALL BEAL_KLEIN_SIEVE_RC1S in
  let pv = beal_ks_nvar "p" and sv = beal_ks_nvar "s"
  and tv = beal_ks_nvar "t" in
  let memo : (int,thm array) Hashtbl.t = Hashtbl.create 50 in
  fun (k:beal_ks1_km) s ->
    let p = k.kp in
    let tab =
      try Hashtbl.find memo p with Not_found ->
      (let t = Array.make p beal_ks_dummy in Hashtbl.add memo p t; t) in
    if tab.(s) != beal_ks_dummy then tab.(s) else
    let m = k.km in
    let th0 = INST [m.mpt,pv; beal_ks_num s,sv;
                    beal_ks_num (beal_ks_emod (s - beal_ks1_off) p),tv] lem in
    let th = TRANS (MP th0 (CONJ (beal_ks_ltp m s) (beal_ks1_shiftf m s)))
                   k.kbk.(s) in
    (tab.(s) <- th; th);;

(* the slice of the non-squares modulo p; its lemma is made when the first   *)
(* projection is asked for: the coefficients A, B, C of the cubic in t for   *)
(* the residues (a,b) of (q,h), then for each t the value by Horner's rule,  *)
(* both as terms evaluated by the tables                                     *)

let beal_ks1_slice_n =
  let sl3 = SPEC_ALL BEAL_KLEIN_SIEVE_SLICE3
  and sln = SPEC_ALL BEAL_KLEIN_SIEVE_SLN
  and sln_c = `beal_klein_sieve_sln` in
  let v = beal_ks_nvar in
  let pv = v "p" and av = v "a" and bv = v "b"
  and kvs = map v ["k1"; "k2"; "k3"; "k4"; "k5"; "k6"; "k7"]
  and bvs = map v ["b2"; "b3"; "b4"; "b5"; "b7"]
  and cav = v "A" and cbv = v "B" and ccv = v "C"
  and tv = v "t" and ntv = v "nt" and rv = v "r" in
  let memo : (int * int * int,beal_ks1_slice) Hashtbl.t = Hashtbl.create 20000 in
  fun (k:beal_ks1_km) a b ->
    let p = k.kp in
    try Hashtbl.find memo (p,a,b) with Not_found ->
    let m = k.km in
    let ev = beal_ks_evt p in
    let num = beal_ks_num in
    let stm = list_mk_comb(sln_c,[num a; num b; m.mpt; beal_ks_qv]) in
    let lemma = ref None in
    let get_lemma() =
      match !lemma with Some x -> x | None ->
      let (ath,ks) = beal_ks1_acoef m a and (bth,bs) = beal_ks1_bcoef m b in
      let k1 = el 0 ks and k2 = el 1 ks and k3 = el 2 ks and k4 = el 3 ks
      and k5 = el 4 ks and k6 = el 5 ks and k7 = el 6 ks in
      let b2 = el 0 bs and b3 = el 1 bs and b4 = el 2 bs and b5 = el 3 bs
      and b7 = el 4 bs in
      let ca = (b7 + k1 * b5 + k2 * b3 + k3 * b) mod p in
      let cb = beal_ks_emod (k4 * b4 - (k5 * b2 + k6)) p in
      let cc = k7 * b mod p in
      let th0 = INST ([m.mpt,pv; num a,av; num b,bv; num ca,cav; num cb,cbv;
                       num cc,ccv] @
                      map2 (fun x y -> (num x,y)) ks kvs @
                      map2 (fun x y -> (num x,y)) bs bvs) sl3 in
      let th1 = MP (MP th0 ath) bth in
      let eqs = conjuncts(lhand(concl th1)) in
      let evl tm = fst(beal_ks_evm ev tm) in
      let aeq = evl (lhs (el 0 eqs))
      and beq = TRANS (evl (lhs (el 1 eqs))) (SYM (evl (rhs (el 1 eqs))))
      and ceq = evl (lhs (el 2 eqs)) in
      let th2 = MP (MP th1 (CONJ aeq (CONJ beq ceq))) (ASSUME stm) in
      let x = (th2,ca,cb,cc) in
      (lemma := Some x; beal_ks1_cnt_slice := !beal_ks1_cnt_slice + 1; x) in
    let mk s =
      let (th2,ca,cb,cc) = get_lemma() in
      let t = beal_ks_emod (s - beal_ks1_off) p in
      let nt = (p - t) mod p in
      let r = (ca + t * ((cb + nt * ((cc + t) mod p)) mod p)) mod p in
      let th3 = MP (INST [num t,tv; num nt,ntv; num r,rv] th2)
                   (beal_ks_addmf ev t nt) in
      let xth = fst(beal_ks_evm ev (lhand(lhand(concl th3)))) in
      EQ_MP (beal_ks1_rceq k s) (MP (MP th3 xth) (beal_ks_nsqf m r)) in
    let sq = beal_ks_squares p in
    let sl =
     { stm = stm;
       sdead = Array.init p (fun s ->
         not sq.(beal_ks1_rhsmod a b (s - beal_ks1_off) p));
       sproj = Array.make p beal_ks_dummy;
       sinst = INST [m.mpt,pv; num a,av; num b,bv] sln;
       smk = mk } in
    (Hashtbl.add memo (p,a,b) sl; sl);;

(* the slices of the masks *)

(* |- ODD (NUMERAL bits DIV 2 EXP i) <=> b *)

let beal_ks_bitf =
  let nv = `n:num` and iv = beal_ks_nvar "i" and i1v = beal_ks_nvar "i1" in
  let s0 = SPEC_ALL BEAL_KLEIN_SIEVE_BIT_S0
  and s1 = SPEC_ALL BEAL_KLEIN_SIEVE_BIT_S1
  and z0 = SPEC_ALL BEAL_KLEIN_SIEVE_BIT_Z0
  and z1 = SPEC_ALL BEAL_KLEIN_SIEVE_BIT_Z1
  and e = SPEC_ALL BEAL_KLEIN_SIEVE_BIT_E in
  let rec bitf bits i =
    match bits with
      Const("_0",_) -> INST [beal_ks_num i,iv] e
    | Comb(Const("BIT0",_),rest) ->
        if i = 0 then INST [rest,nv] z0 else
        TRANS (MP (INST [rest,nv; beal_ks_num (i - 1),iv; beal_ks_num i,i1v] s0)
                  (beal_ks_suc (i - 1)))
              (bitf rest (i - 1))
    | Comb(Const("BIT1",_),rest) ->
        if i = 0 then INST [rest,nv] z1 else
        TRANS (MP (INST [rest,nv; beal_ks_num (i - 1),iv; beal_ks_num i,i1v] s1)
                  (beal_ks_suc (i - 1)))
              (bitf rest (i - 1))
    | _ -> failwith "beal_ks_bitf" in
  bitf;;

(* the three masks: the modulus of (q,h), the modulus of t, the definition,  *)
(* the bits, the theorem of the slice                                        *)

let beal_ks1_masks =
  [|(4,4,beal_klein_mask4,beal_ks1_mask4,BEAL_KLEIN_SIEVE_SLM4);
    (5,5,beal_klein_mask5,beal_ks1_mask5,BEAL_KLEIN_SIEVE_SLM5);
    (9,3,beal_klein_mask9,beal_ks1_mask9,BEAL_KLEIN_SIEVE_SLM9)|];;

let beal_ks1_slice_m =
  let v = beal_ks_nvar in
  let nv = v "n" and kkv = v "kk" and maskv = v "mask" and av = v "a"
  and bv = v "b" and sv = v "s" and s'v = v "s'" and iv = v "i" in
  let projm = SPEC_ALL BEAL_KLEIN_SIEVE_PROJM
  and maskev = SPEC_ALL BEAL_KLEIN_SIEVE_MASKEV in
  let memo : (int * int * int,beal_ks1_slice) Hashtbl.t = Hashtbl.create 200 in
  fun wh a b ->
    try Hashtbl.find memo (wh,a,b) with Not_found ->
    let (n,kk,mdef,mbits,slth) = beal_ks1_masks.(wh) in
    let num = beal_ks_num in
    let k = beal_ks1_km kk in
    let m = k.km in
    let mconst = lhand(concl mdef) in
    let bits = rand(rand(concl mdef)) in
    let th0 = INST [num n,nv; num kk,kkv; mconst,maskv; num a,av; num b,bv]
                   projm in
    let ev0 = INST [num n,nv; num kk,kkv; mconst,maskv; num a,av; num b,bv]
                   maskev in
    let stm = lhand(rand(rand(concl th0))) in
    let mk s =
      let t = beal_ks_emod (s - beal_ks1_off) kk in
      let i = (a * n + b) * kk + t in
      let ev1 = INST [num t,sv; num i,iv] ev0 in
      let ev2 = MP ev1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl ev1)))) in
      let ev3 = CONV_RULE(RAND_CONV(RAND_CONV(LAND_CONV(K mdef)))) ev2 in
      let ev4 = EQF_ELIM(TRANS ev3 (beal_ks_bitf bits i)) in
      let th1 = INST [num s,sv; num t,s'v] th0 in
      let th2 = MP (MP th1 (beal_ks1_shiftf m s)) ev4 in
      EQ_MP k.kbk.(s) (MP th2 (ASSUME stm)) in
    let sl =
     { stm = stm;
       sdead = Array.init kk (fun s ->
         not mbits.((a * n + b) * kk + beal_ks_emod (s - beal_ks1_off) kk));
       sproj = Array.make kk beal_ks_dummy;
       sinst = INST [num a,av; num b,bv] (SPEC_ALL slth);
       smk = mk } in
    (Hashtbl.add memo (wh,a,b) sl; sl);;

(* ------------------------------------------------------------------------- *)
(* The tables of candidates and exceptions:                                  *)
(* (q,h,t) -> j with |- MEM (q,h,t,j) candidates \/ MEM (q,h,t,j) exceptions *)
(* ------------------------------------------------------------------------- *)

let beal_ks_dest_quad tm =
  let q,r = dest_pair tm in let h,r = dest_pair r in
  let t,j = dest_pair r in
  let f x = Num.int_of_num(dest_intconst x) in
  (f q,f h,f t,f j);;

let beal_ks1_known : (int * int * int,int * thm) Hashtbl.t =
  Hashtbl.create 5000;;
let beal_ks1_rowknown : (int * int,int list) Hashtbl.t = Hashtbl.create 1000;;

let () =
  let memc = `MEM:int#int#int#int->(int#int#int#int)list->bool` in
  let ctab = beal_ks_memtable beal_klein_candidates
  and etab = beal_ks_memtable beal_klein_exceptions in
  let ccst = lhand(concl beal_klein_candidates)
  and ecst = lhand(concl beal_klein_exceptions) in
  let add (q,h,t,j) th =
    Hashtbl.add beal_ks1_known (q,h,t) (j,th);
    let old = try Hashtbl.find beal_ks1_rowknown (q,h) with Not_found -> [] in
    Hashtbl.replace beal_ks1_rowknown (q,h) (t :: old) in
  List.iter (fun (tm,th) ->
    add (beal_ks_dest_quad tm)
        (DISJ1 th (mk_comb(mk_comb(memc,tm),ecst)))) ctab;
  List.iter (fun (tm,th) ->
    add (beal_ks_dest_quad tm)
        (DISJ2 (mk_comb(mk_comb(memc,tm),ccst)) th)) etab;;

(* ------------------------------------------------------------------------- *)
(* The exact cases: |- syzq q h k for numerals.                              *)
(* ------------------------------------------------------------------------- *)

(* |- rhs q h t = (h pow 7 + a1 * h pow 5 + a2 * h pow 3 + a3 * h) +         *)
(*    ((b1 * h pow 4 - (b2 * h pow 2 + b3)) - (c1 * h + t) * t) * t          *)
(* for a literal q, with literal coefficients                                *)

let beal_ks1_qpoly =
  let memo : (int,thm) Hashtbl.t = Hashtbl.create 20 in
  let qv = `q:int` in
  let vs = map beal_ks_iv ["a1"; "a2"; "a3"; "b1"; "b2"; "b3"; "c1"] in
  let lem = SPEC_ALL BEAL_KLEIN_SIEVE_QPOLY in
  let tms = map lhand (conjuncts(lhand(concl lem))) in
  fun q ->
    try Hashtbl.find memo q with Not_found ->
    let qt = beal_ks_int q in
    let evs = map (fun tm -> beal_ks_ieval (vsubst [qt,qv] tm)) tms in
    let th0 = INST ((qt,qv) :: map2 (fun (_,v) x -> (beal_ks_int v,x)) evs vs)
                   lem in
    let th = MP th0 (end_itlist CONJ (map fst evs)) in
    (Hashtbl.add memo q th; th);;

(* |- rhs q h t = A + (B - (C + t) * t) * t for literals q, h, A, B, C *)

let beal_ks1_rowpoly =
  let memo : (int * int,thm) Hashtbl.t = Hashtbl.create 500 in
  let hv = `h:int` in
  let evc tm = fst(beal_ks_ieval tm) in
  fun q h ->
    try Hashtbl.find memo (q,h) with Not_found ->
    let th0 = INST [beal_ks_int h,hv] (beal_ks1_qpoly q) in
    let th1 = CONV_RULE(RAND_CONV
      (LAND_CONV evc THENC
       RAND_CONV(LAND_CONV
        (LAND_CONV evc THENC
         RAND_CONV(LAND_CONV(LAND_CONV evc)))))) th0 in
    (Hashtbl.add memo (q,h) th1; th1);;

let beal_ks1_exact =
  let qv = `q:int` and hv = `h:int` and kv = `k:num` and tv = `t:int`
  and av = `a:int` in
  let hit = SPEC_ALL BEAL_KLEIN_SIEVE_EX_HIT
  and out = SPEC_ALL BEAL_KLEIN_SIEVE_EX_OUT
  and neg = SPEC_ALL BEAL_KLEIN_SIEVE_EX_NEG
  and betw = SPEC_ALL BEAL_KLEIN_SIEVE_EX_BETW in
  let (iadd,isub,imul,isq) = beal_ks_iarith in
  let ile = `int_le` and ilt = `int_lt`
  and ipow = `int_pow` and iadd_c = `int_add`
  and le_tm = `(<=):num->num->bool` in
  let off_tm = `&163840:int` and zero = `&0:int` and one = `&1:int`
  and two = `2` and lim = `262144` in
  fun q h k ->
    let qt = beal_ks_int q and ht = beal_ks_int h in
    let kt = mk_small_numeral k in
    beal_ks1_cnt_exact := !beal_ks1_cnt_exact + 1;
    if k >= 262144 then
      MP (INST [qt,qv; ht,hv; kt,kv] out)
         (EQT_ELIM(NUM_LE_CONV(mk_binop le_tm lim kt)))
    else
    let t = k - beal_ks1_off in
    let tt = beal_ks_int t in
    let subth = isub k (mk_comb(beal_ks_ofnum_tm,kt)) beal_ks1_off off_tm in
    let th0 = INST [tt,tv] (beal_ks1_rowpoly q h) in
    let (evth,v) = beal_ks_ieval (rand(concl th0)) in
    let polyth = TRANS th0 evth in
    let rhs_tm = lhand(concl polyth) and vt = rand(concl polyth) in
    if v < 0 then
      let th1 = INST [qt,qv; ht,hv; kt,kv; tt,tv] neg in
      let lt = EQ_MP (SYM(AP_THM (AP_TERM ilt polyth) zero))
                     (EQT_ELIM(INT_LT_CONV(mk_binop ilt vt zero))) in
      MP (MP th1 subth) lt
    else
    let a = beal_ks_isqrt v in
    let at = beal_ks_int a in
    let pos = EQT_ELIM(INT_LE_CONV(mk_binop ile zero at)) in
    let sqth = isq at in
    if a * a = v then
      let (j,memth) =
        try Hashtbl.find beal_ks1_known (q,h,t)
        with Not_found -> failwith "beal_ks1_exact: an unknown square" in
      (if j <> a then failwith "beal_ks1_exact: root");
      let th1 = INST [qt,qv; ht,hv; kt,kv; tt,tv; at,av] hit in
      MP (MP (MP (MP th1 subth) pos) (TRANS sqth (SYM polyth))) memth
    else
      let th1 = INST [qt,qv; ht,hv; kt,kv; tt,tv; at,av] betw in
      let lo = EQ_MP (SYM(MK_COMB(AP_TERM ilt sqth,polyth)))
                     (EQT_ELIM(INT_LT_CONV(mk_binop ilt (rand(concl sqth)) vt))) in
      let a1t = beal_ks_int (a + 1) in
      let a1th = iadd a at 1 one in
      let sq1 = TRANS (AP_THM (AP_TERM ipow a1th) two) (isq a1t) in
      let hi = EQ_MP (SYM(MK_COMB(AP_TERM ilt polyth,sq1)))
                     (EQT_ELIM(INT_LT_CONV(mk_binop ilt vt (rand(concl sq1))))) in
      MP (MP (MP (MP th1 subth) pos) lo) hi;;

(* ------------------------------------------------------------------------- *)
(* The rows: q = i - 6, h = j - 124.                                         *)
(* ------------------------------------------------------------------------- *)

let beal_ks1_qterm = Array.init 13 (fun i ->
  mk_binop beal_ks_isub (beal_ks_ilit i) (beal_ks_ilit 6));;
let beal_ks1_hterm = Array.init 249 (fun j ->
  mk_binop beal_ks_isub (beal_ks_ilit j) (beal_ks_ilit 124));;
let beal_ks1_qeq = Array.map INT_SUB_CONV beal_ks1_qterm;;
let beal_ks1_heq = Array.map INT_SUB_CONV beal_ks1_hterm;;

(* |- (&i - &6 == &a) (mod &n) and |- (&j - &124 == &b) (mod &n) *)

let beal_ks1_qcong =
  let memo : (int * int,thm) Hashtbl.t = Hashtbl.create 1000 in
  fun n i -> try Hashtbl.find memo (n,i) with Not_found ->
    let th = beal_ks_offf (beal_ks_mod n) i 6 in
    (Hashtbl.add memo (n,i) th; th);;

let beal_ks1_hcong =
  let memo : (int * int,thm) Hashtbl.t = Hashtbl.create 10000 in
  fun n j -> try Hashtbl.find memo (n,j) with Not_found ->
    let th = beal_ks_offf (beal_ks_mod n) j 124 in
    (Hashtbl.add memo (n,j) th; th);;

(* the slices of a row: the three masks, the moduli 16, 7, 11 of the levels  *)
(* 4, 5, 6, then the moduli of the members; each with the modulus of (q,h)   *)

let beal_ks1_nslice = 6 + beal_ks1_nleaf;;

let beal_ks1_rowslices q h =
  let e = beal_ks_emod in
  Array.init beal_ks1_nslice (fun x ->
    if x < 3 then
      (let (n,_,_,_,_) = beal_ks1_masks.(x) in
       (beal_ks1_slice_m x (e q n) (e h n),n))
    else
      (let k = if x < 6 then beal_ks1_lvkm.(x + 1) else beal_ks1_leafkm.(x - 6) in
       (beal_ks1_slice_n k (e q k.kp) (e h k.kp),k.kp)));;

(* the path of a class of level 6 as a term *)

let beal_ks1_pathterm c =
  let rec go i c acc =
    if i > 6 then acc else
    let d = c mod beal_ks1_rad.(i) in
    go (i + 1) (c / beal_ks1_rad.(i)) (mk_comb(beal_ks_consd d,acc)) in
  go 1 c beal_ks_nil;;

(* |- val1 rr_7 [j; d6; ...; d1] = k *)

let beal_ks1_valth =
  let rv = beal_ks_nvar "r" and rrv = `rr:(num)list` and dv = beal_ks_nvar "d" in
  let vc = SPEC_ALL BEAL_KLEIN_SIEVE_VAL1_CONS in
  let v0 = (REWRITE_CONV[beal_klein_sieve_val1])
              (mk_comb(mk_comb(beal_ks1_val1_c,beal_ks_nil),beal_ks_nil)) in
  let mm_c = `beal_klein_sieve_mm` in
  let prod = Array.init 8 (fun i -> if i = 0 then [||] else
    Array.init beal_ks1_rad.(i) (fun d ->
      (LAND_CONV(K beal_ks1_mmth.(i - 1)) THENC NUM_MULT_CONV)
        (mk_binop beal_ks_mul_tm (mk_comb(mm_c,beal_ks1_rr.(i - 1)))
                  (beal_ks_num d)))) in
  let rec go i tm =
    if i = 0 then (v0,0) else
    let d = dest_small_numeral(rand(rator tm)) and u = rand tm in
    let (th1,c') = go (i - 1) u in
    let th0 = INST [beal_ks_num beal_ks1_rad.(i),rv; beal_ks1_rr.(i - 1),rrv;
                    beal_ks_num d,dv; u,beal_ks_uv] vc in
    let t = beal_ks1_mi.(i - 1) * d in
    let sum = MK_COMB(AP_TERM beal_ks_add_tm th1,prod.(i).(d)) in
    let addth = NUM_ADD_CONV(mk_binop beal_ks_add_tm (mk_small_numeral c')
                                      (mk_small_numeral t)) in
    (TRANS th0 (TRANS sum addth),c' + t) in
  fun tm -> fst(go 7 tm);;

(* the chain of a row *)

type beal_ks1_row = {
  rdead : bool array array;             (* slice: its dead classes           *)
  rsl : beal_ks1_slice array;           (* the slices                        *)
  rhyp : thm array;                     (* slice: H |- sl Q                  *)
  rfact : thm array array;              (* slice, s: H |- wk_s, on demand    *)
  rex : (int,thm) Hashtbl.t;            (* c * J + j: H |- Q (val ..)        *)
  mutable rextra : (int * term) list};; (* members met without a kill: k     *)
                                        (* and the assumed term Q (val ..)   *)

let beal_ks1_fact (row:beal_ks1_row) x s =
  let a = row.rfact.(x) in
  let f = a.(s) in
  if f != beal_ks_dummy then f else
  let f' = beal_ks_cut row.rhyp.(x) (beal_ks1_proj row.rsl.(x) s) in
  (a.(s) <- f'; beal_ks1_cnt_fact := !beal_ks1_cnt_fact + 1; f');;

let beal_ks1_members (row:beal_ks1_row) c st =
  let st = ref st in
  let m6 = beal_ks1_mi.(6) in
  let dead = row.rdead in
  for j = 0 to beal_ks1_j - 1 do
    let k = c + m6 * j in
    let li = ref 0 and fin = ref false in
    while not !fin do
      let l = !li in
      if l >= beal_ks1_nleaf then
        (let lem = beal_ks1_exlem c j in
         let fact =
           try Hashtbl.find row.rex (c * beal_ks1_j + j)
           with Not_found ->
             (let tm = hd(hyp lem) in
              row.rextra <- (k,tm) :: row.rextra; ASSUME tm) in
         st := beal_ks_kill fact lem !st; fin := true)
      else
        (let s = k mod beal_ks1_leaf.(l) in
         if dead.(6 + l).(s) then
           (st := beal_ks_kill (beal_ks1_fact row (6 + l) s)
                               (beal_ks1_get_mlem l c j) !st;
            fin := true)
         else li := l + 1)
    done
  done;
  beal_ks1_cnt_kill := !beal_ks1_cnt_kill + beal_ks1_j;
  !st;;

(* the class c of level i has been entered: its children *)

let rec beal_ks1_node (row:beal_ks1_row) i c st =
  if i = beal_ks1_nlev then beal_ks1_members row c st else
  let i' = i + 1 in
  let r = beal_ks1_rad.(i') and m = beal_ks1_mi.(i) and p = beal_ks1_tst.(i') in
  let dead = row.rdead.(i) in
  let st = ref st in
  for d = 0 to r - 1 do
    let c' = c + m * d in
    let s = c' mod p in
    if dead.(s) then
      (st := beal_ks_kill (beal_ks1_fact row i s) (beal_ks1_get_klem i' c') !st;
       beal_ks1_cnt_kill := !beal_ks1_cnt_kill + 1)
    else
      (let st1 = EQ_MP (beal_ks1_get_enter i' c') !st in
       let st2 = beal_ks1_node row i' c' st1 in
       st := EQ_MP (beal_ks1_get_carry i' c') st2;
       beal_ks1_cnt_carry := !beal_ks1_cnt_carry + 1)
  done;
  !st;;

(* |- !k. k < 277200 ==> syzq (&i - &6) (&j - &124) k *)

let beal_ks1_prove_row =
  let syzq_c = `beal_klein_sieve_syzq` in
  let qv = `q:int` and hv = `h:int` in
  let val7 = mk_comb(beal_ks1_val1_c,beal_ks1_rr.(7)) in
  fun i j ->
    let q = i - 6 and h = j - 124 in
    let qt = beal_ks1_qterm.(i) and ht = beal_ks1_hterm.(j) in
    let slices = beal_ks1_rowslices q h in
    let d4 = (fst slices.(0)).sdead and d5 = (fst slices.(1)).sdead
    and d3 = (fst slices.(2)).sdead in
    let empty = ref true in
    for c = 0 to 59 do
      if not (d4.(c mod 4) || d5.(c mod 5) || d3.(c mod 3)) then empty := false
    done;
    let nsl = if !empty then 3 else beal_ks1_nslice in
    let known = try Hashtbl.find beal_ks1_rowknown (q,h) with Not_found -> [] in
    let rowq = mk_comb(mk_comb(syzq_c,qt),ht) in
    (* the members known to be squares: their facts are part of H *)
    let exa = Array.of_list (map (fun t -> t + beal_ks1_off) known) in
    let extm = Array.map (fun k ->
      let c = k mod beal_ks1_mi.(6) and jj = k / beal_ks1_mi.(6) in
      mk_comb(val7,mk_comb(beal_ks_consd jj,beal_ks1_pathterm c))) exa in
    let tms = Array.append
      (Array.init nsl (fun x -> (fst slices.(x)).stm))
      (Array.map (fun t -> mk_comb(beal_ks_qv,t)) extm) in
    let n = Array.length tms in
    let htm = end_itlist (curry mk_conj) (Array.to_list tms) in
    let hths = beal_ks_conjuncts (ASSUME htm) n in
    let rex = Hashtbl.create 10 in
    Array.iteri (fun x k ->
      let c = k mod beal_ks1_mi.(6) and jj = k / beal_ks1_mi.(6) in
      Hashtbl.add rex (c * beal_ks1_j + jj) hths.(nsl + x)) exa;
    let row =
     { rdead = Array.init nsl (fun x -> (fst slices.(x)).sdead);
       rsl = Array.init nsl (fun x -> fst slices.(x));
       rhyp = Array.sub hths 0 nsl;
       rfact = Array.init nsl (fun x ->
          Array.make (Array.length (fst slices.(x)).sdead) beal_ks_dummy);
       rex = rex; rextra = [] } in
    let st = beal_ks1_node row 0 0 beal_ks1_start in
    let th = beal_ks_cut st beal_ks1_final in
    let th1 = INST [rowq,beal_ks_qv] (DISCH htm th) in
    (* the slices and the squares for this row *)
    let slth = Array.init nsl (fun x ->
      let (sl,nn) = slices.(x) in
      MP (INST [qt,qv; ht,hv] sl.sinst)
         (CONJ (beal_ks1_qcong nn i) (beal_ks1_hcong nn j))) in
    let exfact k vtm =
      let vth = beal_ks1_valth (rand vtm) in
      let eq = MK_COMB(MK_COMB(AP_TERM syzq_c beal_ks1_qeq.(i),
                               beal_ks1_heq.(j)),vth) in
      EQ_MP (SYM eq) (beal_ks1_exact q h k) in
    let exth = Array.mapi (fun x k -> exfact k extm.(x)) exa in
    let conj = end_itlist CONJ (Array.to_list (Array.append slth exth)) in
    let th2 = MP th1 conj in
    (* the other members met without a kill *)
    List.fold_left (fun th (k,tm) -> PROVE_HYP (exfact k (rand tm)) th)
                   th2 row.rextra;;

(* all rows, and the statement *)

let beal_ks1_search() =
  let t0 = Sys.time() in
  let rows = Array.init 13 (fun i ->
    let t1 = Sys.time() and k1 = !beal_ks1_cnt_kill in
    let r = Array.init 249 (fun j ->
      let th = beal_ks1_prove_row i j in
      if hyp th <> [] then failwith "beal_ks1_search: hypotheses" else th) in
    Printf.printf "beal_ks1: q = %d, 249 rows, %d kills, %.1f s\n%!"
      (i - 6) (!beal_ks1_cnt_kill - k1) (Sys.time() -. t1);
    r) in
  let iv = beal_ks_nvar "i" and jv = beal_ks_nvar "j" in
  let pat =
    `!k. k < 277200 ==> beal_klein_sieve_syzq (&i - &6) (&j - &124) k` in
  let inner i = mk_abs(jv,vsubst [beal_ks_num i,iv] pat) in
  let outer = mk_abs(iv,
    mk_comb(mk_comb(`beal_klein_sieve_upto`,mk_abs(jv,pat)),beal_ks_num 249)) in
  let th = beal_ks_upto outer 13 (fun i ->
    beal_ks_upto (inner i) 249 (fun j -> rows.(i).(j))) in
  let res = MATCH_MP BEAL_KLEIN_SIEVE_SYZQ_FIN
                     (MATCH_MP BEAL_KLEIN_SIEVE_SYZQ_ROWS th) in
  (if hyp res <> [] then failwith "beal_ks1_search: hypotheses");
  Printf.printf "beal_ks1: 3237 rows, %d kills, %d classes entered, "
    !beal_ks1_cnt_kill !beal_ks1_cnt_carry;
  Printf.printf "%d lemmas of classes and members, %d slices, "
    !beal_ks1_cnt_inst !beal_ks1_cnt_slice;
  Printf.printf "%d projections, %d facts of rows, %d exact cases, %.1f s\n%!"
    !beal_ks1_cnt_proj !beal_ks1_cnt_fact !beal_ks1_cnt_exact
    (Sys.time() -. t0);
  res;;

(* ------------------------------------------------------------------------- *)
(* The computation: the search of the syzygy.                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_SIEVE_SYZYGY_SEARCH = prove
 (`!q h. abs q <= &6 /\ abs h <= &124
         ==> !t. -- &163840 <= t /\ t < &98304
                 ==> !j. &0 <= j /\
                         j pow 2 = beal_klein_iinvdata_rhs q h t /\
                         beal_klein_allowed q h t
                         ==> MEM (q,h,t,j) beal_klein_candidates \/
                             MEM (q,h,t,j) beal_klein_exceptions`,
  ACCEPT_TAC(beal_ks1_search()));;

(* the tables of lemmas are not needed any more *)

let () =
  Array.iteri (fun i _ -> beal_ks1_mlem.(i) <- [||]) beal_ks1_mlem;
  Array.iteri (fun i a -> if i > 0 then
    (Array.fill beal_ks1_enter.(i) 0 (Array.length a) beal_ks_dummy;
     Array.fill beal_ks1_carry.(i) 0 (Array.length a) beal_ks_dummy;
     Array.fill beal_ks1_klem.(i) 0 (Array.length a) beal_ks_dummy;
     Array.fill beal_ks1_path.(i) 0 (Array.length a) beal_ks_nil))
    beal_ks1_path;
  Hashtbl.iter (fun _ (k:beal_ks1_km) ->
    Array.iteri (fun i a -> if i > 0 then
      Array.fill a 0 (Array.length a) beal_ks_dummy) k.kres)
    beal_ks1_kms;;
