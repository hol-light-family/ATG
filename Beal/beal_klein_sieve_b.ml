(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the search of the boxes (a          *)
(* computation), proved by inference.                                        *)
(*                                                                           *)
(* The statement proved here is BEAL_KLEIN_SIEVE_BOX_PLANES of               *)
(* Beal/beal_klein_sieve.ml with its definitions unfolded:                   *)
(*                                                                           *)
(*   BEAL_KLEIN_SIEVE_BOX_SEARCH                                             *)
(*   |- !A g d w.                                                            *)
(*         MEM (A,g,d) beal_klein_boxes /\ abs w <= &100                     *)
(*         ==> !x y. abs x <= &100 /\ abs y <= &100                          *)
(*                   ==> !u v z.                                             *)
(*                         beal_klein_solution u v z /\                      *)
(*                         beal_klein_ivec_content (x,y,w) divides d /\      *)
(*                         beal_klein_iform_q A (x,y,w) = &0 /\              *)
(*                         beal_klein_iform_h A (x,y,w) * d pow 2 =          *)
(*                         z * g pow 3 /\                                    *)
(*                         beal_klein_iform_t9 A (x,y,w) * d pow 6 =         *)
(*                         &9 * v * g pow 8                                  *)
(*                         ==> F                                             *)
(*                                                                           *)
(* The proof (for the method see the header of                               *)
(* Beal/beal_klein_sieve_tools.ml). A plane is a box (A,g,d) and a height    *)
(* w = j - 100; its statement is                                             *)
(*   !z. FST z < 210 /\ SND z < 210 ==> beal_klein_sieve_boxq A g d w z      *)
(* for the pairs z = (x + 100,y + 100) of natural numbers (the statement is  *)
(* void beyond 200). The pairs are sorted into a tree of classes whose       *)
(* levels refine x and y in turn: radices 5, 5 (classes of (x,y) modulo 5),  *)
(* 7, 7 (modulo 35), 6, 6 (single pairs). A class of the second or of the    *)
(* fourth level is dead when the quartic q of the box is not 0 modulo 5,     *)
(* modulo 7 on it, or when 5, 7 divides x, y and w (the content does not     *)
(* divide d); the pairs of the classes that are not dead are killed one by   *)
(* one in the same way modulo 11, 13, 17, 19, 23, 29, then by the content    *)
(* (2, 3, 4, 9 and the primes up to 97); what is left are the pairs beyond   *)
(* 200 and the points where q = 0 and the content divides d, which are       *)
(* settled by exact arithmetic (h = 0, t9 = 0, or the fourth root).          *)
(* The kills of a plane come in slices: beal_klein_sieve_slq A p c Q says    *)
(* that Q holds on every class of pairs modulo p where q A (.,.,c) is not 0  *)
(* modulo p, and holds for the statement of every plane with w = c modulo p  *)
(* (BEAL_KLEIN_SIEVE_SLQ, by BEAL_KLEIN_ISMAP_MODEQ_Q); the single kills     *)
(* are projections of the slices, proved once for each (box,p,c,a,b) by      *)
(* arithmetic modulo p on numerals (Horner in y, then in x).                 *)
(* Ordinary OCaml computes which classes are dead; HOL checks it.            *)
(*                                                                           *)
(* Sizes (measured): 4221 planes; 6,348,421 kills (85,213 and 844,776 dead   *)
(* classes modulo 5 and 35; 5,418,432 single pairs, of which 444,282 beyond  *)
(* 200); 284 exact cases (128 pairs beyond 200 and the 156 zeros of q: 66    *)
(* with h = 0, 20 with t9 = 0, 56 strictly between fourth powers, 12 with    *)
(* fourth root 0, 2 where the root and v have the common factor 3); 1601     *)
(* slices and 108,487 projections. Time of the search: about 13 s (the chain *)
(* of the kills 7.5 s, the projections 3 s, the lemmas of classes and pairs  *)
(* 1 s, the exact cases 1 s).                                                *)
(*                                                                           *)
(* The range of (x,y) is extended to 210 x 210, the statement being void     *)
(* beyond 200.                                                               *)
(*                                                                           *)
(* Names: constants beal_klein_sieve_..., theorems BEAL_KLEIN_SIEVE_...,     *)
(* OCaml values beal_ks2_... (and beal_ks_... in the tools file).            *)
(* Priority: num (integer quantities are annotated).                         *)
(* ========================================================================= *)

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
(* Classes of pairs of natural numbers: the levels of the tree refine the    *)
(* two coordinates in turn (the first level the first coordinate, x); the    *)
(* digits of the x-levels and of the y-levels of a path are                  *)
(* beal_klein_sieve_dx rr u and beal_klein_sieve_dy rr u.                    *)
(* ------------------------------------------------------------------------- *)

let beal_klein_sieve_dx = define
 `(beal_klein_sieve_dx [] (u:(num)list) = []) /\
  (beal_klein_sieve_dx (CONS (r:num) rr) u =
     if EVEN (LENGTH rr)
     then CONS (HD u) (beal_klein_sieve_dx rr (TL u))
     else beal_klein_sieve_dx rr (TL u))`;;

let beal_klein_sieve_dy = define
 `(beal_klein_sieve_dy [] (u:(num)list) = []) /\
  (beal_klein_sieve_dy (CONS (r:num) rr) u =
     if EVEN (LENGTH rr)
     then beal_klein_sieve_dy rr (TL u)
     else CONS (HD u) (beal_klein_sieve_dy rr (TL u)))`;;

let beal_klein_sieve_vx = new_definition
 `beal_klein_sieve_vx rr (u:(num)list) =
        beal_klein_sieve_val1 (beal_klein_sieve_dx rr rr)
                              (beal_klein_sieve_dx rr u)`;;

let beal_klein_sieve_vy = new_definition
 `beal_klein_sieve_vy rr (u:(num)list) =
        beal_klein_sieve_val1 (beal_klein_sieve_dy rr rr)
                              (beal_klein_sieve_dy rr u)`;;

let beal_klein_sieve_cl2 = new_definition
 `beal_klein_sieve_cl2 (n:num) (rr:(num)list) (u:(num)list) (z:num#num) <=>
        beal_klein_sieve_cl1 n (beal_klein_sieve_dx rr rr)
                             (beal_klein_sieve_dx rr u) (FST z) /\
        beal_klein_sieve_cl1 n (beal_klein_sieve_dy rr rr)
                             (beal_klein_sieve_dy rr u) (SND z)`;;

let beal_klein_sieve_rc2 = new_definition
 `beal_klein_sieve_rc2 (p:num) (a:num) (b:num) (z:num#num) <=>
        FST z MOD p = a /\ SND z MOD p = b`;;

let BEAL_KLEIN_SIEVE_DXY_X = prove
 (`!r rr d u.
        EVEN (LENGTH rr)
        ==> beal_klein_sieve_dx (CONS r rr) (CONS d u) =
            CONS d (beal_klein_sieve_dx rr u) /\
            beal_klein_sieve_dy (CONS r rr) (CONS d u) =
            beal_klein_sieve_dy rr u`,
  SIMP_TAC[beal_klein_sieve_dx; beal_klein_sieve_dy; HD; TL]);;

let BEAL_KLEIN_SIEVE_DXY_Y = prove
 (`!r rr d u.
        ~EVEN (LENGTH rr)
        ==> beal_klein_sieve_dx (CONS r rr) (CONS d u) =
            beal_klein_sieve_dx rr u /\
            beal_klein_sieve_dy (CONS r rr) (CONS d u) =
            CONS d (beal_klein_sieve_dy rr u)`,
  SIMP_TAC[beal_klein_sieve_dx; beal_klein_sieve_dy; HD; TL]);;

let BEAL_KLEIN_SIEVE_VX_STEP = prove
 (`!p r rr mu d td a a' u.
        EVEN (LENGTH rr)
        ==> beal_klein_sieve_mm (beal_klein_sieve_dx rr rr) MOD p = mu
        ==> (mu * d) MOD p = td
        ==> (a + td) MOD p = a'
        ==> beal_klein_sieve_vx rr u MOD p = a
        ==> beal_klein_sieve_vx (CONS r rr) (CONS d u) MOD p = a'`,
  ASM_SMT_TAC[beal_klein_sieve_vx; BEAL_KLEIN_SIEVE_DXY_X; BEAL_KLEIN_SIEVE_VAL1_STEP]);;

let BEAL_KLEIN_SIEVE_VY_STEP = prove
 (`!p r rr mu d td a a' u.
        ~EVEN (LENGTH rr)
        ==> beal_klein_sieve_mm (beal_klein_sieve_dy rr rr) MOD p = mu
        ==> (mu * d) MOD p = td
        ==> (a + td) MOD p = a'
        ==> beal_klein_sieve_vy rr u MOD p = a
        ==> beal_klein_sieve_vy (CONS r rr) (CONS d u) MOD p = a'`,
  ASM_SMT_TAC[beal_klein_sieve_vy; BEAL_KLEIN_SIEVE_DXY_Y; BEAL_KLEIN_SIEVE_VAL1_STEP]);;

let BEAL_KLEIN_SIEVE_VX_PASS = prove
 (`!r rr d u.
        ~EVEN (LENGTH rr)
        ==> beal_klein_sieve_vx (CONS r rr) (CONS d u) =
            beal_klein_sieve_vx rr u`,
  SIMP_TAC[beal_klein_sieve_vx; BEAL_KLEIN_SIEVE_DXY_Y]);;

let BEAL_KLEIN_SIEVE_VY_PASS = prove
 (`!r rr d u.
        EVEN (LENGTH rr)
        ==> beal_klein_sieve_vy (CONS r rr) (CONS d u) =
            beal_klein_sieve_vy rr u`,
  SIMP_TAC[beal_klein_sieve_vy; BEAL_KLEIN_SIEVE_DXY_X]);;

let BEAL_KLEIN_SIEVE_CL2_REF = prove
 (`!n r rr u z.
        ~(r = 0)
        ==> (beal_klein_sieve_cl2 n rr u z <=>
             ?e. e < r /\ beal_klein_sieve_cl2 n (CONS r rr) (CONS e u) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_klein_sieve_cl2] THEN
  ASM_CASES_TAC `EVEN (LENGTH(rr:(num)list))` THENL
   [ASM_SIMP_TAC[BEAL_KLEIN_SIEVE_DXY_X] THEN
    MP_TAC(SPECL [`n:num`; `r:num`; `beal_klein_sieve_dx rr rr`;
                  `beal_klein_sieve_dx rr u`; `FST(z:num#num)`]
      BEAL_KLEIN_SIEVE_CL1_REF);
    ASM_SIMP_TAC[BEAL_KLEIN_SIEVE_DXY_Y] THEN
    MP_TAC(SPECL [`n:num`; `r:num`; `beal_klein_sieve_dy rr rr`;
                  `beal_klein_sieve_dy rr u`; `SND(z:num#num)`]
      BEAL_KLEIN_SIEVE_CL1_REF)] THEN
  ASM_SMT_TAC[]);;

let BEAL_KLEIN_SIEVE_CARRY2 = prove
 (`!n r r' rr d d' u Q.
        ~(r = 0)
        ==> SUC d = d'
        ==> (beal_klein_sieve_stz (beal_klein_sieve_cl2 n) Q
               (CONS r (CONS r' rr)) (CONS r (CONS d u)) <=>
             beal_klein_sieve_stz (beal_klein_sieve_cl2 n) Q
               (CONS r' rr) (CONS d' u))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC BEAL_KLEIN_SIEVE_STZ_CARRY THEN GEN_TAC THEN
  MATCH_MP_TAC BEAL_KLEIN_SIEVE_CL2_REF THEN ASM_REWRITE_TAC[]);;

let BEAL_KLEIN_SIEVE_FINAL2 = prove
 (`!n r Q. ~(r = 0)
           ==> beal_klein_sieve_stz (beal_klein_sieve_cl2 n) Q [r] [r]
           ==> !z. FST z < n /\ SND z < n ==> Q z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`beal_klein_sieve_cl2 n`; `Q:num#num->bool`; `r:num`;
                 `r:num`] BEAL_KLEIN_SIEVE_STZ_FINAL) THEN
  REWRITE_TAC[beal_klein_sieve_cl2; beal_klein_sieve_dx; beal_klein_sieve_dy;
              beal_klein_sieve_cl1] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `z:num#num` THEN
  MP_TAC(SPECL [`n:num`; `r:num`; `[]:(num)list`; `[]:(num)list`;
                `z:num#num`] BEAL_KLEIN_SIEVE_CL2_REF) THEN
  ASM_REWRITE_TAC[beal_klein_sieve_cl2; beal_klein_sieve_dx;
                  beal_klein_sieve_dy; beal_klein_sieve_cl1]);;

(* the kill of a class of a y-level, of a single pair, an exempt pair *)

let BEAL_KLEIN_SIEVE_ALLZ2_CLS = prove
 (`!n p tx ty r rr mu d td ax ay sy u Q.
        ~EVEN (LENGTH rr) /\
        beal_klein_sieve_mm (beal_klein_sieve_dx rr rr) = p * tx /\
        r * beal_klein_sieve_mm (beal_klein_sieve_dy rr rr) = p * ty /\
        beal_klein_sieve_mm (beal_klein_sieve_dy rr rr) MOD p = mu /\
        (mu * d) MOD p = td /\ (ay + td) MOD p = sy /\
        beal_klein_sieve_vx rr u MOD p = ax /\
        beal_klein_sieve_vy rr u MOD p = ay /\
        beal_klein_sieve_kill (beal_klein_sieve_rc2 p ax sy) Q
        ==> beal_klein_sieve_allz (beal_klein_sieve_cl2 n) Q
                                  (CONS r rr) (CONS d u)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_klein_sieve_kill; beal_klein_sieve_rc2;
              beal_klein_sieve_allz; beal_klein_sieve_vx;
              beal_klein_sieve_vy] THEN
  STRIP_TAC THEN X_GEN_TAC `z:num#num` THEN
  ASM_SMT_TAC[beal_klein_sieve_cl2; BEAL_KLEIN_SIEVE_DXY_Y; BEAL_KLEIN_SIEVE_CL1_RES;
    beal_klein_sieve_mm; BEAL_KLEIN_SIEVE_VAL1_STEP]);;

let BEAL_KLEIN_SIEVE_CL2_ALL = prove
 (`!n r rr d u z.
        ~EVEN (LENGTH rr) /\
        beal_klein_sieve_mm (beal_klein_sieve_dx rr rr) = n /\
        r * beal_klein_sieve_mm (beal_klein_sieve_dy rr rr) = n /\
        beal_klein_sieve_cl2 n (CONS r rr) (CONS d u) z
        ==> z = (beal_klein_sieve_vx (CONS r rr) (CONS d u),
                 beal_klein_sieve_vy (CONS r rr) (CONS d u))`,
  ASM_SMT_TAC[beal_klein_sieve_cl2; beal_klein_sieve_vx; beal_klein_sieve_vy;
    BEAL_KLEIN_SIEVE_DXY_Y; BEAL_KLEIN_SIEVE_CL1_ALL; beal_klein_sieve_mm]);;

let BEAL_KLEIN_SIEVE_ALLZ2_MEM = prove
 (`!n p r rr mu d td ax ay sy u Q.
        ~EVEN (LENGTH rr) /\
        beal_klein_sieve_mm (beal_klein_sieve_dx rr rr) = n /\
        r * beal_klein_sieve_mm (beal_klein_sieve_dy rr rr) = n /\
        beal_klein_sieve_mm (beal_klein_sieve_dy rr rr) MOD p = mu /\
        (mu * d) MOD p = td /\ (ay + td) MOD p = sy /\
        beal_klein_sieve_vx rr u MOD p = ax /\
        beal_klein_sieve_vy rr u MOD p = ay /\
        beal_klein_sieve_kill (beal_klein_sieve_rc2 p ax sy) Q
        ==> beal_klein_sieve_allz (beal_klein_sieve_cl2 n) Q
                                  (CONS r rr) (CONS d u)`,
  ASM_SMT_TAC[beal_klein_sieve_allz; BEAL_KLEIN_SIEVE_CL2_ALL; beal_klein_sieve_kill;
    beal_klein_sieve_rc2; BEAL_KLEIN_SIEVE_VX_PASS; BEAL_KLEIN_SIEVE_VY_STEP]);;

let BEAL_KLEIN_SIEVE_ALLZ2_EX = prove
 (`!n r rr d u Q.
        ~EVEN (LENGTH rr) /\
        beal_klein_sieve_mm (beal_klein_sieve_dx rr rr) = n /\
        r * beal_klein_sieve_mm (beal_klein_sieve_dy rr rr) = n /\
        Q (beal_klein_sieve_vx (CONS r rr) (CONS d u),
           beal_klein_sieve_vy (CONS r rr) (CONS d u))
        ==> beal_klein_sieve_allz (beal_klein_sieve_cl2 n) Q
                                  (CONS r rr) (CONS d u)`,
  ASM_SMT_TAC[beal_klein_sieve_allz; BEAL_KLEIN_SIEVE_CL2_ALL]);;

(* the steps of the chain *)

let BEAL_KLEIN_SIEVE_STEP2_CLS = prove
 (`!n p tx ty r rr mu d td d' ax ay sy u Q.
        ~EVEN (LENGTH rr) /\
        beal_klein_sieve_mm (beal_klein_sieve_dx rr rr) = p * tx /\
        r * beal_klein_sieve_mm (beal_klein_sieve_dy rr rr) = p * ty /\
        beal_klein_sieve_mm (beal_klein_sieve_dy rr rr) MOD p = mu
        ==> (mu * d) MOD p = td
        ==> SUC d = d'
        ==> (ay + td) MOD p = sy
        ==> beal_klein_sieve_vx rr u MOD p = ax
        ==> beal_klein_sieve_vy rr u MOD p = ay
        ==> beal_klein_sieve_kill (beal_klein_sieve_rc2 p ax sy) Q
        ==> (beal_klein_sieve_stz (beal_klein_sieve_cl2 n) Q
                                  (CONS r rr) (CONS d u) <=>
             beal_klein_sieve_stz (beal_klein_sieve_cl2 n) Q
                                  (CONS r rr) (CONS d' u))`,
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_STZ_STEP; BEAL_KLEIN_SIEVE_ALLZ2_CLS]);;

let BEAL_KLEIN_SIEVE_STEP2_MEM = prove
 (`!n p r rr mu d td d' ax ay sy u Q.
        ~EVEN (LENGTH rr) /\
        beal_klein_sieve_mm (beal_klein_sieve_dx rr rr) = n /\
        r * beal_klein_sieve_mm (beal_klein_sieve_dy rr rr) = n /\
        beal_klein_sieve_mm (beal_klein_sieve_dy rr rr) MOD p = mu
        ==> (mu * d) MOD p = td
        ==> SUC d = d'
        ==> (ay + td) MOD p = sy
        ==> beal_klein_sieve_vx rr u MOD p = ax
        ==> beal_klein_sieve_vy rr u MOD p = ay
        ==> beal_klein_sieve_kill (beal_klein_sieve_rc2 p ax sy) Q
        ==> (beal_klein_sieve_stz (beal_klein_sieve_cl2 n) Q
                                  (CONS r rr) (CONS d u) <=>
             beal_klein_sieve_stz (beal_klein_sieve_cl2 n) Q
                                  (CONS r rr) (CONS d' u))`,
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_STZ_STEP; BEAL_KLEIN_SIEVE_ALLZ2_MEM]);;

let BEAL_KLEIN_SIEVE_STEP2_EX = prove
 (`!n r rr d d' u Q.
        ~EVEN (LENGTH rr) /\
        beal_klein_sieve_mm (beal_klein_sieve_dx rr rr) = n /\
        r * beal_klein_sieve_mm (beal_klein_sieve_dy rr rr) = n
        ==> SUC d = d'
        ==> Q (beal_klein_sieve_vx (CONS r rr) (CONS d u),
               beal_klein_sieve_vy (CONS r rr) (CONS d u))
        ==> (beal_klein_sieve_stz (beal_klein_sieve_cl2 n) Q
                                  (CONS r rr) (CONS d u) <=>
             beal_klein_sieve_stz (beal_klein_sieve_cl2 n) Q
                                  (CONS r rr) (CONS d' u))`,
  ASM_SIMP_TAC[BEAL_KLEIN_SIEVE_STZ_STEP; BEAL_KLEIN_SIEVE_ALLZ2_EX]);;

(* ------------------------------------------------------------------------- *)
(* The statement at one point of a plane, the slices of kills.               *)
(* The point (x,y) of the plane w is the pair (x + 100,y + 100) of natural   *)
(* numbers.                                                                  *)
(* ------------------------------------------------------------------------- *)

let beal_klein_sieve_boxq = new_definition
 `beal_klein_sieve_boxq (A:beal_klein_iform) (g:int) (d:int) (w:int)
                        (z:num#num) <=>
        FST z < 201 /\ SND z < 201
        ==> !u v zz.
                beal_klein_solution u v zz /\
                beal_klein_ivec_content (&(FST z) - &100,&(SND z) - &100,w)
                divides d /\
                beal_klein_iform_q A (&(FST z) - &100,&(SND z) - &100,w) =
                &0 /\
                beal_klein_iform_h A (&(FST z) - &100,&(SND z) - &100,w) *
                d pow 2 = zz * g pow 3 /\
                beal_klein_iform_t9 A (&(FST z) - &100,&(SND z) - &100,w) *
                d pow 6 = &9 * v * g pow 8
                ==> F`;;

let beal_klein_sieve_slq = new_definition
 `beal_klein_sieve_slq (A:beal_klein_iform) (p:num) (c:num)
                       (Q:num#num->bool) <=>
        !a b a' b'.
            ((&a:int) - &100 == &a') (mod &p) /\
            ((&b:int) - &100 == &b') (mod &p) /\
            ~((beal_klein_iform_q A (&a',&b',&c) == &0) (mod &p))
            ==> beal_klein_sieve_kill (beal_klein_sieve_rc2 p a b) Q`;;

let BEAL_KLEIN_SIEVE_IFORM_MODEQ_REFL = prove
 (`!n A. beal_klein_iform_modeq n A A`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_iform_modeq; INT_CONG_REFL]);;

let BEAL_KLEIN_SIEVE_SLQ = prove
 (`!A g d w p c.
        (w == &c) (mod &p)
        ==> beal_klein_sieve_slq A p c (beal_klein_sieve_boxq A g d w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_klein_sieve_slq; beal_klein_sieve_kill;
              beal_klein_sieve_rc2; beal_klein_sieve_boxq] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN X_GEN_TAC `z:num#num` THEN STRIP_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `~((beal_klein_iform_q A (&a',&b',&c) == &0) (mod &p))` THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (let tm = `&0:int` in fun th ->
    is_eq(concl th) && rand(concl th) = tm)) THEN
  ONCE_REWRITE_TAC[INTEGER_RULE
   `(x:int == y) (mod n) <=> (y == x) (mod n)`] THEN
  MATCH_MP_TAC BEAL_KLEIN_ISMAP_MODEQ_Q THEN
  ASM_REWRITE_TAC[BEAL_KLEIN_SIEVE_IFORM_MODEQ_REFL; beal_klein_ivec_modeq] THEN
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_SHIFT_CONG; BEAL_KLEIN_SIEVE_MOD_CONG]);;

(* the points whose content is divisible by l, in the planes w = 0 mod l *)

let BEAL_KLEIN_SIEVE_CONT = prove
 (`!A g d w l a0.
        100 MOD l = a0 /\ (w == &0) (mod &l) /\ ~(&l divides d)
        ==> beal_klein_sieve_kill (beal_klein_sieve_rc2 l a0 a0)
                                  (beal_klein_sieve_boxq A g d w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_klein_sieve_kill; beal_klein_sieve_rc2;
              beal_klein_sieve_boxq] THEN
  X_GEN_TAC `z:num#num` THEN STRIP_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `~((&l:int) divides d)` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
   `(c:int) divides d ==> l divides c ==> l divides d`)) THEN
  REWRITE_TAC[beal_klein_ivec_content; INT_DIVIDES_GCD] THEN
  SUBGOAL_THEN
   `!k. k MOD l = a0 ==> (&l:int) divides (&k - &100)`
   (fun th -> ASM_SIMP_TAC[th])
  THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:num`; `l:num`; `a0:num`] BEAL_KLEIN_SIEVE_MOD_CONG) THEN
    MP_TAC(SPECL [`100`; `l:num`; `a0:num`] BEAL_KLEIN_SIEVE_MOD_CONG) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`(&a0):int`,`a:int`) THEN SPEC_TAC(`(&100):int`,`h:int`) THEN
    SPEC_TAC(`(&k):int`,`x:int`) THEN SPEC_TAC(`(&l):int`,`n:int`) THEN
    CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `(w:int == &0) (mod &l)` THEN
    SPEC_TAC(`(&l):int`,`n:int`) THEN CONV_TAC INTEGER_RULE]);;

(* the classes of pairs by the residues of (x,y) = (x' - 100,y' - 100) *)

let beal_klein_sieve_rc2s = new_definition
 `beal_klein_sieve_rc2s (p:num) (a:num) (b:num) (z:num#num) <=>
        ((&(FST z):int) - &100 == &a) (mod &p) /\
        ((&(SND z):int) - &100 == &b) (mod &p)`;;

let BEAL_KLEIN_SIEVE_RC2S = prove
 (`!p a b a' b' (Q:num#num->bool).
        a < p /\ b < p /\
        ((&a:int) - &100 == &a') (mod &p) /\
        ((&b:int) - &100 == &b') (mod &p)
        ==> (beal_klein_sieve_kill (beal_klein_sieve_rc2s p a' b') Q <=>
             beal_klein_sieve_kill (beal_klein_sieve_rc2 p a b) Q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_klein_sieve_rc2s p a' b' = beal_klein_sieve_rc2 p a b`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[FUN_EQ_THM; beal_klein_sieve_rc2s; beal_klein_sieve_rc2;
    BEAL_KLEIN_SIEVE_SHIFT_RES]);;

(* the quartic modulo p by Horner in the second coordinate, then in the      *)
(* first: the kill of a class of pairs from the slice, in stages             *)

let BEAL_KLEIN_SIEVE_QSLICE5 = prove
 (`!p A xxxx xxxy xxxz xxyy xxyz xxzz xyyy xyyz xyzz xzzz yyyy yyyz yyzz
    yzzz zzzz k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15
    c t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 b' c3 c2 c1 c0 a' r Q.
        ~(p = 0) /\
        A = (xxxx,xxxy,xxxz,xxyy,xxyz,xxzz,xyyy,xyyz,xyzz,xzzz,
             yyyy,yyyz,yyzz,yzzz,zzzz) /\
        (xxxx == &k1) (mod &p) /\ (xxxy == &k2) (mod &p) /\
        (xxxz == &k3) (mod &p) /\ (xxyy == &k4) (mod &p) /\
        (xxyz == &k5) (mod &p) /\ (xxzz == &k6) (mod &p) /\
        (xyyy == &k7) (mod &p) /\ (xyyz == &k8) (mod &p) /\
        (xyzz == &k9) (mod &p) /\ (xzzz == &k10) (mod &p) /\
        (yyyy == &k11) (mod &p) /\ (yyyz == &k12) (mod &p) /\
        (yyzz == &k13) (mod &p) /\ (yzzz == &k14) (mod &p) /\
        (zzzz == &k15) (mod &p)
        ==> beal_klein_sieve_mulm p c k3 = t1 /\
            beal_klein_sieve_mulm p 2 (beal_klein_sieve_mulm p c k5) = t2 /\
            beal_klein_sieve_mulm p c (beal_klein_sieve_mulm p c k6) = t3 /\
            beal_klein_sieve_mulm p 3 (beal_klein_sieve_mulm p c k8) = t4 /\
            beal_klein_sieve_mulm p 3
             (beal_klein_sieve_mulm p c (beal_klein_sieve_mulm p c k9)) = t5 /\
            beal_klein_sieve_mulm p c
             (beal_klein_sieve_mulm p c (beal_klein_sieve_mulm p c k10)) =
            t6 /\
            beal_klein_sieve_mulm p 2 (beal_klein_sieve_mulm p c k12) = t7 /\
            beal_klein_sieve_mulm p 3
             (beal_klein_sieve_mulm p c (beal_klein_sieve_mulm p c k13)) =
            t8 /\
            beal_klein_sieve_mulm p 2
             (beal_klein_sieve_mulm p c
               (beal_klein_sieve_mulm p c (beal_klein_sieve_mulm p c k14))) =
            t9 /\
            beal_klein_sieve_mulm p c
             (beal_klein_sieve_mulm p c
               (beal_klein_sieve_mulm p c (beal_klein_sieve_mulm p c k15))) =
            t10
        ==> beal_klein_sieve_slq A p c Q
        ==> beal_klein_sieve_mulm p 2 (beal_klein_sieve_hs p b' t1 k2) = c3 /\
            beal_klein_sieve_mulm p 3
             (beal_klein_sieve_hs p b' t3 (beal_klein_sieve_hs p b' t2 k4)) =
            c2 /\
            beal_klein_sieve_mulm p 2
             (beal_klein_sieve_hs p b' t6
               (beal_klein_sieve_hs p b' t5
                 (beal_klein_sieve_hs p b' t4 k7))) = c1 /\
            beal_klein_sieve_hs p b' t10
             (beal_klein_sieve_hs p b' t9
               (beal_klein_sieve_hs p b' t8
                 (beal_klein_sieve_hs p b' t7 k11))) = c0
        ==> beal_klein_sieve_hs p a' c0
             (beal_klein_sieve_hs p a' c1
               (beal_klein_sieve_hs p a' c2
                 (beal_klein_sieve_hs p a' c3 k1))) = r
        ==> ~(r = 0)
        ==> beal_klein_sieve_kill (beal_klein_sieve_rc2s p a' b') Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  STRIP_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_klein_sieve_kill; beal_klein_sieve_rc2s] THEN
  X_GEN_TAC `z:num#num` THEN STRIP_TAC THEN
  UNDISCH_TAC `beal_klein_sieve_slq A p c Q` THEN
  REWRITE_TAC[beal_klein_sieve_slq] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`FST(z:num#num) MOD p`; `SND(z:num#num) MOD p`; `a':num`; `b':num`]) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[beal_klein_sieve_kill; beal_klein_sieve_rc2]] THEN
  SUBGOAL_THEN
   `!x x':num. ((&x:int) - &100 == &x') (mod &p)
               ==> ((&(x MOD p):int) - &100 == &x') (mod &p)`
   (fun th -> ASM_SIMP_TAC[th])
  THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(SPECL [`x:num`; `p:num`] CONG_MOD) THEN
    REWRITE_TAC[num_congruent] THEN
    SPEC_TAC(`(&(x MOD p)):int`,`y:int`) THEN
    SPEC_TAC(`(&x'):int`,`x':int`) THEN SPEC_TAC(`(&x):int`,`x:int`) THEN
    SPEC_TAC(`(&100):int`,`h:int`) THEN SPEC_TAC(`(&p):int`,`n:int`) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(beal_klein_iform_q A (&a',&b',&c) == &r) (mod &p)`
  MP_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!n a b c:int. (a == b) (mod n) /\ (b == c) (mod n)
                    ==> (a == c) (mod n)`) THEN
    EXISTS_TAC
     `beal_klein_iform_q
       (&k1,&k2,&k3,&k4,&k5,&k6,&k7,&k8,&k9,&k10,&k11,&k12,&k13,&k14,&k15)
       (&a',&b',&c)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_KLEIN_ISMAP_MODEQ_Q; beal_klein_iform_modeq; beal_klein_ivec_modeq;
       INT_CONG_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[beal_klein_iform_q; INT_OF_NUM_ADD; INT_OF_NUM_MUL; GSYM num_congruent; CONG] THEN
    MAP_EVERY EXPAND_TAC
     ["r"; "c0"; "c1"; "c2"; "c3"; "t1"; "t2"; "t3"; "t4"; "t5"; "t6";
      "t7"; "t8"; "t9"; "t10"] THEN
    REWRITE_TAC[beal_klein_sieve_mulm; beal_klein_sieve_hs] THEN
    CONV_TAC(BINOP_CONV MOD_DOWN_CONV) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_RING;
    ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `((&r:int) == &0) (mod &p)` MP_TAC THENL
   [ASM_SMT_TAC[INTEGER_RULE
     `!n x r z:int. (x == r) (mod n) /\ (x == z) (mod n)
                    ==> (r == z) (mod n)`];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM num_congruent; CONG; MOD_0] THEN
  ASM_SMT_TAC[beal_klein_sieve_hs; MOD_MOD_REFL]);;

(* the values of the two coordinates along the digits *)

let BEAL_KLEIN_SIEVE_VX_CONS = prove
 (`!r rr d u.
        EVEN (LENGTH rr)
        ==> beal_klein_sieve_vx (CONS r rr) (CONS d u) =
            beal_klein_sieve_vx rr u +
            beal_klein_sieve_mm (beal_klein_sieve_dx rr rr) * d`,
  SIMP_TAC[beal_klein_sieve_vx; BEAL_KLEIN_SIEVE_DXY_X;
           BEAL_KLEIN_SIEVE_VAL1_CONS]);;

let BEAL_KLEIN_SIEVE_VY_CONS = prove
 (`!r rr d u.
        ~EVEN (LENGTH rr)
        ==> beal_klein_sieve_vy (CONS r rr) (CONS d u) =
            beal_klein_sieve_vy rr u +
            beal_klein_sieve_mm (beal_klein_sieve_dy rr rr) * d`,
  SIMP_TAC[beal_klein_sieve_vy; BEAL_KLEIN_SIEVE_DXY_Y;
           BEAL_KLEIN_SIEVE_VAL1_CONS]);;

(* fourth powers *)

let BEAL_KLEIN_SIEVE_FOURTH_NEGATIVE = prove
 (`!x:int. x < &0 ==> !u. ~(u pow 4 = x)`,
  ASM_SMT_TAC[INT_LE_POW_2; INT_POW_POW]);;

let BEAL_KLEIN_SIEVE_FOURTH_BETW = prove
 (`!a x:int. &0 <= a /\ a pow 4 < x /\ x < (a + &1) pow 4
             ==> !u. ~(u pow 4 = x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(u:int) pow 4 = abs u pow 4` SUBST_ALL_TAC THENL
   [REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`4`; `abs u:int`; `a:int`] INT_POW_LE2) THEN
  MP_TAC(SPECL [`4`; `a + &1:int`; `abs u:int`] INT_POW_LE2) THEN
  ASM_INT_ARITH_TAC);;

let BEAL_KLEIN_SIEVE_FOURTH_EQ = prove
 (`!a u:int. &0 <= a /\ u pow 4 = a pow 4 ==> u = a \/ u = --a`,
  ASM_SMT_TAC[INT_POW_EQ_ABS]);;

(* a point: the conditions on h, on t9, the fourth root *)

let BEAL_KLEIN_SIEVE_PT_H = prove
 (`!A g d P.
        ~(g = &0) /\
        (beal_klein_iform_h A P * d pow 2 = &0 \/
         ~(g pow 3 divides beal_klein_iform_h A P * d pow 2))
        ==> !u v z. beal_klein_solution u v z /\
                    beal_klein_ivec_content P divides d /\
                    beal_klein_iform_q A P = &0 /\
                    beal_klein_iform_h A P * d pow 2 = z * g pow 3 /\
                    beal_klein_iform_t9 A P * d pow 6 = &9 * v * g pow 8
                    ==> F`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[beal_klein_solution] THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `z * g pow 3 = &0:int` MP_TAC THENL
     [ASM_MESON_TAC[]; ASM_REWRITE_TAC[INT_ENTIRE; INT_POW_EQ_0]];
    UNDISCH_TAC `~(g pow 3 divides beal_klein_iform_h A P * d pow 2)` THEN
    ASM_REWRITE_TAC[] THEN SPEC_TAC(`(g:int) pow 3`,`c:int`) THEN
    CONV_TAC INTEGER_RULE]);;

let BEAL_KLEIN_SIEVE_PT_T9 = prove
 (`!A g d P.
        ~(g = &0) /\
        (beal_klein_iform_t9 A P * d pow 6 = &0 \/
         ~((&9 * g pow 8) divides beal_klein_iform_t9 A P * d pow 6))
        ==> !u v z. beal_klein_solution u v z /\
                    beal_klein_ivec_content P divides d /\
                    beal_klein_iform_q A P = &0 /\
                    beal_klein_iform_h A P * d pow 2 = z * g pow 3 /\
                    beal_klein_iform_t9 A P * d pow 6 = &9 * v * g pow 8
                    ==> F`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[beal_klein_solution] THEN REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[INT_ENTIRE; INT_POW_EQ_0];
    UNDISCH_TAC
     `~((&9 * g pow 8) divides beal_klein_iform_t9 A P * d pow 6)` THEN
    ASM_REWRITE_TAC[] THEN SPEC_TAC(`(g:int) pow 8`,`c:int`) THEN
    SPEC_TAC(`(&9):int`,`n:int`) THEN CONV_TAC INTEGER_RULE]);;

let BEAL_KLEIN_SIEVE_PT_ROOT = prove
 (`!A g d P z0 v0.
        ~(g = &0) /\
        beal_klein_iform_h A P * d pow 2 = z0 * g pow 3 /\
        beal_klein_iform_t9 A P * d pow 6 = &9 * v0 * g pow 8 /\
        (!u. u pow 4 = z0 pow 7 - v0 pow 3 ==> u = &0 \/ ~coprime(u,v0))
        ==> !u v z. beal_klein_solution u v z /\
                    beal_klein_ivec_content P divides d /\
                    beal_klein_iform_q A P = &0 /\
                    beal_klein_iform_h A P * d pow 2 = z * g pow 3 /\
                    beal_klein_iform_t9 A P * d pow 6 = &9 * v * g pow 8
                    ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_klein_solution] THEN STRIP_TAC THEN
  SUBGOAL_THEN `z:int = z0 /\ v:int = v0` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(INT_RING `!c:int. ~(c = &0) /\ x * c = y * c ==> x = y`) THEN
      EXISTS_TAC `(g:int) pow 3` THEN
      ASM_SMT_TAC[INT_POW_EQ_0];
      MATCH_MP_TAC(INT_RING
       `!c:int. ~(c = &0) /\ &9 * x * c = &9 * y * c ==> x = y`) THEN
      EXISTS_TAC `(g:int) pow 8` THEN
      ASM_SMT_TAC[INT_POW_EQ_0]];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* the exact cases of a plane *)

let BEAL_KLEIN_SIEVE_EX2_OUT = prove
 (`!A g d w x' y'. 201 <= x' \/ 201 <= y'
                   ==> beal_klein_sieve_boxq A g d w (x',y')`,
  REWRITE_TAC[beal_klein_sieve_boxq; GSYM NOT_LT] THEN MESON_TAC[]);;

let BEAL_KLEIN_SIEVE_EX2_PT = prove
 (`!A g d w x' y' x y w0.
        (&x':int) - &100 = x /\ (&y':int) - &100 = y /\ w = w0 /\
        (!u v zz. beal_klein_solution u v zz /\
                  beal_klein_ivec_content (x,y,w0) divides d /\
                  beal_klein_iform_q A (x,y,w0) = &0 /\
                  beal_klein_iform_h A (x,y,w0) * d pow 2 = zz * g pow 3 /\
                  beal_klein_iform_t9 A (x,y,w0) * d pow 6 = &9 * v * g pow 8
                  ==> F)
        ==> beal_klein_sieve_boxq A g d w (x',y')`,
  ASM_SMT_TAC[IMP_CONJ; beal_klein_sieve_boxq]);;

let BEAL_KLEIN_SIEVE_PT_Q = prove
 (`!A g d P.
        ~(beal_klein_iform_q A P = &0)
        ==> !u v z. beal_klein_solution u v z /\
                    beal_klein_ivec_content P divides d /\
                    beal_klein_iform_q A P = &0 /\
                    beal_klein_iform_h A P * d pow 2 = z * g pow 3 /\
                    beal_klein_iform_t9 A P * d pow 6 = &9 * v * g pow 8
                    ==> F`,
  MESON_TAC[]);;

(* from the planes of a box to the statement *)

let BEAL_KLEIN_SIEVE_BOXFIN = prove
 (`!A g d.
        (!j. j < 201
             ==> !z. FST z < 210 /\ SND z < 210
                     ==> beal_klein_sieve_boxq A g d (&j - &100) z)
        ==> !w. abs w <= &100
                ==> !x y. abs x <= &100 /\ abs y <= &100
                          ==> !u v z.
                                beal_klein_solution u v z /\
                                beal_klein_ivec_content (x,y,w) divides d /\
                                beal_klein_iform_q A (x,y,w) = &0 /\
                                beal_klein_iform_h A (x,y,w) * d pow 2 =
                                z * g pow 3 /\
                                beal_klein_iform_t9 A (x,y,w) * d pow 6 =
                                &9 * v * g pow 8
                                ==> F`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int(w + &100)`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `(num_of_int(x + &100),num_of_int(y + &100))`) THEN
  ASM_SMT_TAC[beal_klein_sieve_boxq]);;

(* the fourth root: the four cases *)

let BEAL_KLEIN_SIEVE_ROOT_NEG = prove
 (`!z0 v0 x:int.
        z0 pow 7 - v0 pow 3 = x /\ x < &0
        ==> !u. u pow 4 = z0 pow 7 - v0 pow 3 ==> u = &0 \/ ~coprime(u,v0)`,
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_FOURTH_NEGATIVE]);;

let BEAL_KLEIN_SIEVE_ROOT_BETW = prove
 (`!z0 v0 x a:int.
        z0 pow 7 - v0 pow 3 = x /\ &0 <= a /\ a pow 4 < x /\
        x < (a + &1) pow 4
        ==> !u. u pow 4 = z0 pow 7 - v0 pow 3 ==> u = &0 \/ ~coprime(u,v0)`,
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_FOURTH_BETW]);;

let BEAL_KLEIN_SIEVE_ROOT_ZERO = prove
 (`!z0 v0:int.
        z0 pow 7 - v0 pow 3 = &0
        ==> !u. u pow 4 = z0 pow 7 - v0 pow 3 ==> u = &0 \/ ~coprime(u,v0)`,
  ASM_SMT_TAC[INT_POW_EQ_0]);;

let BEAL_KLEIN_SIEVE_ROOT_HIT = prove
 (`!z0 v0 a p a1 v1:int.
        z0 pow 7 - v0 pow 3 = a pow 4 /\ &0 <= a /\
        a = p * a1 /\ v0 = p * v1 /\ &1 < p
        ==> !u. u pow 4 = z0 pow 7 - v0 pow 3 ==> u = &0 \/ ~coprime(u,v0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `u:int` THEN DISCH_TAC THEN DISJ2_TAC THEN
  SUBGOAL_THEN `~((p:int) divides &1)` MP_TAC THENL
   [ASM_SMT_TAC[INT_DIVIDES_ONE];
    ALL_TAC] THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN
  MP_TAC(SPEC_ALL BEAL_KLEIN_SIEVE_FOURTH_EQ) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC INTEGER_RULE);;

(* from the planes of all boxes to the statement *)

let BEAL_KLEIN_SIEVE_BOXES_ALL = prove
 (`beal_klein_sieve_upto
    (\i. beal_klein_sieve_upto
          (\j. !z. FST z < 210 /\ SND z < 210
                   ==> beal_klein_sieve_boxq
                         (FST (EL i beal_klein_boxes))
                         (FST (SND (EL i beal_klein_boxes)))
                         (SND (SND (EL i beal_klein_boxes)))
                         (&j - &100) z) 201) 21
   ==> !A g d w.
          MEM (A,g,d) beal_klein_boxes /\ abs w <= &100
          ==> !x y. abs x <= &100 /\ abs y <= &100
                    ==> !u v z.
                          beal_klein_solution u v z /\
                          beal_klein_ivec_content (x,y,w) divides d /\
                          beal_klein_iform_q A (x,y,w) = &0 /\
                          beal_klein_iform_h A (x,y,w) * d pow 2 =
                          z * g pow 3 /\
                          beal_klein_iform_t9 A (x,y,w) * d pow 6 =
                          &9 * v * g pow 8
                          ==> F`,
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[beal_klein_sieve_upto]) THEN
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MEM_EXISTS_EL] THEN
  SUBGOAL_THEN `LENGTH beal_klein_boxes = 21` SUBST1_TAC THENL
   [REWRITE_TAC[beal_klein_boxes; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)
                             MP_TAC) THEN
  SPEC_TAC(`w:int`,`w:int`) THEN
  MATCH_MP_TAC BEAL_KLEIN_SIEVE_BOXFIN THEN
  ASM_SMT_TAC[]);;

(* ========================================================================= *)
(* The OCaml side.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The tree of a plane: the levels 1 to 6 refine x and y in turn, with the   *)
(* radices 5, 5, 7, 7, 6, 6; the classes of the levels 2 and 4 are killed    *)
(* modulo 5 and 7; the level 6 has the single pairs (x,y) < (210,210).       *)
(* ------------------------------------------------------------------------- *)

let beal_ks2_rad = [|0; 5; 5; 7; 7; 6; 6|];;
let beal_ks2_tst = [|0; 0; 5; 0; 7; 0; 0|];;
let beal_ks2_nlev = 5;;
let beal_ks2_isx i = i land 1 = 1;;
let beal_ks2_mi = Array.make 7 1
and beal_ks2_xm = Array.make 7 1
and beal_ks2_ym = Array.make 7 1;;
for i = 1 to 6 do
  let r = beal_ks2_rad.(i) in
  beal_ks2_mi.(i) <- beal_ks2_mi.(i - 1) * r;
  beal_ks2_xm.(i) <- beal_ks2_xm.(i - 1) * (if beal_ks2_isx i then r else 1);
  beal_ks2_ym.(i) <- beal_ks2_ym.(i - 1) * (if beal_ks2_isx i then 1 else r)
done;;
let beal_ks2_n = 210;;
let beal_ks2_j = beal_ks2_rad.(6);;
let beal_ks2_off = 100;;

(* the moduli of the kills of single pairs by the quartic, and the further   *)
(* moduli of the kills by the content                                        *)

let beal_ks2_leaf = [|11; 13; 17; 19; 23; 29|];;
let beal_ks2_nleaf = Array.length beal_ks2_leaf;;
let beal_ks2_cont =
  [|2; 3; 4; 9; 31; 37; 41; 43; 47; 53; 59; 61; 67; 71; 73; 79; 83; 89; 97|];;

(* the moduli of the slices of a plane: the levels 2 and 4, then the pairs *)

let beal_ks2_qmod = Array.append [|5; 7|] beal_ks2_leaf;;
let beal_ks2_nq = Array.length beal_ks2_qmod;;

(* the values (x,y) of the classes: the class c of level i has the parent    *)
(* c mod M_(i-1) and the digit c / M_(i-1)                                   *)

let beal_ks2_cx = Array.init 6 (fun i -> Array.make beal_ks2_mi.(i) 0)
and beal_ks2_cy = Array.init 6 (fun i -> Array.make beal_ks2_mi.(i) 0);;
for i = 1 to 5 do
  let m = beal_ks2_mi.(i - 1) in
  for c = 0 to beal_ks2_mi.(i) - 1 do
    let cp = c mod m and d = c / m in
    beal_ks2_cx.(i).(c) <- beal_ks2_cx.(i - 1).(cp) +
      (if beal_ks2_isx i then beal_ks2_xm.(i - 1) * d else 0);
    beal_ks2_cy.(i).(c) <- beal_ks2_cy.(i - 1).(cp) +
      (if beal_ks2_isx i then 0 else beal_ks2_ym.(i - 1) * d)
  done
done;;

let beal_ks2_qv = `Q:num#num->bool`;;

(* the lists of radices [r_i; ...; r_1] *)

let beal_ks2_rr = Array.make 7 beal_ks_nil;;
for i = 1 to 6 do
  beal_ks2_rr.(i) <- mk_comb(beal_ks_consd beal_ks2_rad.(i),beal_ks2_rr.(i - 1))
done;;

let beal_ks2_cl = mk_comb(`beal_klein_sieve_cl2`,beal_ks_num beal_ks2_n);;
let beal_ks2_stz =
  list_mk_comb(`beal_klein_sieve_stz:((num)list->(num)list->num#num->bool)->(num#num->bool)->(num)list->(num)list->bool`,
               [beal_ks2_cl; beal_ks2_qv]);;

(* the functions \u. stz cl Q rr_i (CONS d u) *)

let beal_ks2_fns =
  Array.init 7 (fun i -> if i = 0 then [||] else
    Array.init (beal_ks2_rad.(i) + 1) (fun d ->
      mk_abs(beal_ks_uv,
        mk_comb(mk_comb(beal_ks2_stz,beal_ks2_rr.(i)),
                mk_comb(beal_ks_consd d,beal_ks_uv)))));;

(* |- EVEN (LENGTH rr_i) or its negation, |- mm (dx rr_i rr_i) = X_i,        *)
(* |- mm (dy rr_i rr_i) = Y_i                                                *)

let beal_ks2_evconv =
  REWRITE_CONV[beal_klein_sieve_dx; beal_klein_sieve_dy; beal_klein_sieve_mm;
               LENGTH; HD; TL; EVEN] THENC
  NUM_REDUCE_CONV THENC REWRITE_CONV[];;

let beal_ks2_eventh =
  let even_tm = `EVEN` and len_tm = `LENGTH:(num)list->num` in
  Array.init 7 (fun i ->
    let th = beal_ks2_evconv
      (mk_comb(even_tm,mk_comb(len_tm,beal_ks2_rr.(i)))) in
    if i land 1 = 0 then EQT_ELIM th else EQF_ELIM th);;

let beal_ks2_xmth =
  let mm_c = `beal_klein_sieve_mm` and dx_c = `beal_klein_sieve_dx` in
  Array.init 7 (fun i ->
    beal_ks2_evconv
      (mk_comb(mm_c,list_mk_comb(dx_c,[beal_ks2_rr.(i); beal_ks2_rr.(i)]))));;

let beal_ks2_ymth =
  let mm_c = `beal_klein_sieve_mm` and dy_c = `beal_klein_sieve_dy` in
  Array.init 7 (fun i ->
    beal_ks2_evconv
      (mk_comb(mm_c,list_mk_comb(dy_c,[beal_ks2_rr.(i); beal_ks2_rr.(i)]))));;

(* ------------------------------------------------------------------------- *)
(* The moduli of the kills, with the lemmas that are generic in the path u.  *)
(* ------------------------------------------------------------------------- *)

type beal_ks2_km = {
  k2p : int;                             (* the modulus                      *)
  k2m : beal_ks_mod;
  k2f : term array array array;          (* xy, i, a: \u. v rr_i u MOD p = a *)
  k2mu : int array array;                (* xy, i: X_i mod p, Y_i mod p      *)
  k2muth : thm array array;              (* xy, i: |- mm (dxy ..) MOD p = mu *)
  k2wk : term array;                     (* a * p + b:                       *)
                                         (*   (\u. kill (rc2 p a b) Q) []    *)
  k2bk : thm array;                      (* |- kill (rc2 p a b) Q = wk       *)
  k2res0 : thm array;                    (* xy: |- (\u. v [] u MOD p = 0) [] *)
  k2step : thm array;                    (* i: the step lemma of level i     *)
  k2resstep : thm array array;           (* xy, i: the residue step          *)
  k2gres : thm array array array array;  (* xy, i, a, d: generic residue     *)
  k2gkill : thm array array;             (* i, (ax * p + ay) * r + d         *)
  k2res : thm array array array};;       (* xy, i, c: residue of the class c *)

let beal_ks2_vx_c = `beal_klein_sieve_vx` and beal_ks2_vy_c = `beal_klein_sieve_vy`
and beal_ks2_kill_c =
  `beal_klein_sieve_kill:(num#num->bool)->(num#num->bool)->bool`
and beal_ks2_rc2_c = `beal_klein_sieve_rc2`;;

let beal_ks2_kms : (int,beal_ks2_km) Hashtbl.t = Hashtbl.create 100;;

let beal_ks2_km p =
  try Hashtbl.find beal_ks2_kms p with Not_found ->
  let num = beal_ks_num in
  let pt = num p in
  let f = Array.init 2 (fun xy ->
    let vc = if xy = 0 then beal_ks2_vx_c else beal_ks2_vy_c in
    Array.init 7 (fun i -> Array.init p (fun a ->
      mk_abs(beal_ks_uv,
        mk_eq(mk_binop beal_ks_mod_tm
                (mk_comb(mk_comb(vc,beal_ks2_rr.(i)),beal_ks_uv)) pt,
              num a))))) in
  let mu = Array.init 2 (fun xy -> Array.init 7 (fun i ->
    (if xy = 0 then beal_ks2_xm else beal_ks2_ym).(i) mod p)) in
  let muth = Array.init 2 (fun xy -> Array.init 7 (fun i ->
    let v = (if xy = 0 then beal_ks2_xm else beal_ks2_ym).(i)
    and mth = (if xy = 0 then beal_ks2_xmth else beal_ks2_ymth).(i) in
    let th = NUM_MOD_CONV(mk_binop beal_ks_mod_tm (mk_small_numeral v) pt) in
    CONV_RULE(LAND_CONV(LAND_CONV(K(SYM mth)))) th)) in
  let res0 = Array.init 2 (fun xy ->
    let tm = mk_comb(f.(xy).(0).(0),beal_ks_nil) in
    EQT_ELIM((BETA_CONV THENC
              REWRITE_CONV[beal_klein_sieve_vx; beal_klein_sieve_vy;
                           beal_klein_sieve_dx; beal_klein_sieve_dy;
                           beal_klein_sieve_val1; MOD_0]) tm)) in
  let k = { k2p = p; k2m = beal_ks_mod p; k2f = f; k2mu = mu; k2muth = muth;
            k2wk = Array.make (p * p) beal_ks_nil;
            k2bk = Array.make (p * p) beal_ks_dummy;
            k2res0 = res0;
            k2step = Array.make 7 beal_ks_dummy;
            k2resstep = Array.init 2 (fun xy -> Array.make 7 beal_ks_dummy);
            k2gres = Array.init 2 (fun xy ->
                      Array.init 7 (fun i -> if i = 0 then [||] else
                        Array.init p (fun a ->
                          Array.make beal_ks2_rad.(i) beal_ks_dummy)));
            k2gkill = Array.make 7 [||];
            k2res = Array.init 2 (fun xy -> Array.init 6 (fun i ->
                      Array.make beal_ks2_mi.(i) beal_ks_dummy)) } in
  (Hashtbl.add beal_ks2_kms p k; k);;

(* the kill facts of a modulus, made on demand *)

let beal_ks2_wk (k:beal_ks2_km) s =
  let a = k.k2wk in
  if a.(s) != beal_ks_nil then a.(s) else
  let p = k.k2p in
  let tm = mk_comb(mk_abs(beal_ks_uv,
    mk_comb(mk_comb(beal_ks2_kill_c,
      mk_comb(mk_comb(mk_comb(beal_ks2_rc2_c,k.k2m.mpt),beal_ks_num (s / p)),
              beal_ks_num (s mod p))),beal_ks2_qv)),beal_ks_nil) in
  (a.(s) <- tm; k.k2bk.(s) <- SYM(BETA_CONV tm); tm);;

let beal_ks2_bk (k:beal_ks2_km) s =
  let _ = beal_ks2_wk k s in k.k2bk.(s);;

(* variables of the lemmas *)

let beal_ks2_v_n = beal_ks_nvar "n" and beal_ks2_v_p = beal_ks_nvar "p"
and beal_ks2_v_tx = beal_ks_nvar "tx" and beal_ks2_v_ty = beal_ks_nvar "ty"
and beal_ks2_v_r = beal_ks_nvar "r" and beal_ks2_v_rr = `rr:(num)list`
and beal_ks2_v_mu = beal_ks_nvar "mu" and beal_ks2_v_d = beal_ks_nvar "d"
and beal_ks2_v_td = beal_ks_nvar "td" and beal_ks2_v_d' = beal_ks_nvar "d'"
and beal_ks2_v_a = beal_ks_nvar "a" and beal_ks2_v_a' = beal_ks_nvar "a'"
and beal_ks2_v_ax = beal_ks_nvar "ax" and beal_ks2_v_ay = beal_ks_nvar "ay"
and beal_ks2_v_sy = beal_ks_nvar "sy" and beal_ks2_v_r' = beal_ks_nvar "r'";;

(* the step of the residue of x (xy = 0) or of y (xy = 1) to the level i:    *)
(* at a level of the same coordinate                                         *)
(*   |- (mu * d) MOD p = td ==> (a + td) MOD p = a'                          *)
(*      ==> v rr_(i-1) u MOD p = a ==> v rr_i (CONS d u) MOD p = a'          *)
(* and at a level of the other one |- v rr_i (CONS d u) = v rr_(i-1) u       *)

let beal_ks2_resstep =
  let xs = SPEC_ALL BEAL_KLEIN_SIEVE_VX_STEP
  and ys = SPEC_ALL BEAL_KLEIN_SIEVE_VY_STEP
  and xp = SPEC_ALL BEAL_KLEIN_SIEVE_VX_PASS
  and yp = SPEC_ALL BEAL_KLEIN_SIEVE_VY_PASS in
  fun (k:beal_ks2_km) xy i ->
    let a = k.k2resstep.(xy) in
    if a.(i) != beal_ks_dummy then a.(i) else
    let num = beal_ks_num in
    let same = ((xy = 0) = beal_ks2_isx i) in
    let th =
      if same then
        MP (MP (INST [num k.k2p,beal_ks2_v_p; num beal_ks2_rad.(i),beal_ks2_v_r;
                      beal_ks2_rr.(i - 1),beal_ks2_v_rr;
                      num k.k2mu.(xy).(i - 1),beal_ks2_v_mu]
                     (if xy = 0 then xs else ys))
               beal_ks2_eventh.(i - 1)) k.k2muth.(xy).(i - 1)
      else
        MP (INST [num beal_ks2_rad.(i),beal_ks2_v_r;
                  beal_ks2_rr.(i - 1),beal_ks2_v_rr]
                 (if xy = 0 then xp else yp))
           beal_ks2_eventh.(i - 1) in
    (a.(i) <- th; th);;

(* the generic residue step: f_(i-1),a u |- f_i,a' (CONS d u) *)

let beal_ks2_gres (k:beal_ks2_km) xy i a d =
  let g = k.k2gres.(xy).(i).(a) in
  if g.(d) != beal_ks_dummy then g.(d) else
  let num = beal_ks_num in
  let p = k.k2p in
  let f = k.k2f.(xy) in
  let wr = mk_comb(f.(i - 1).(a),beal_ks_uv) in
  let hth = EQ_MP (BETA wr) (ASSUME wr) in
  let same = ((xy = 0) = beal_ks2_isx i) in
  let (th2,a') =
    if same then
      (let mu = k.k2mu.(xy).(i - 1) in
       let td = (mu * d) mod p in
       let a' = (a + td) mod p in
       let th0 = INST [num d,beal_ks2_v_d; num td,beal_ks2_v_td;
                       num a,beal_ks2_v_a; num a',beal_ks2_v_a']
                      (beal_ks2_resstep k xy i) in
       (MP (MP (MP th0 (beal_ks_mulf k.k2m mu d)) (beal_ks_addf k.k2m a td))
           hth,a'))
    else
      (let th0 = INST [num d,beal_ks2_v_d] (beal_ks2_resstep k xy i) in
       (TRANS (AP_THM (AP_TERM beal_ks_mod_tm th0) k.k2m.mpt) hth,a)) in
  let wr' = mk_comb(f.(i).(a'),mk_comb(beal_ks_consd d,beal_ks_uv)) in
  let th3 = EQ_MP (SYM (BETA_CONV wr')) th2 in
  (g.(d) <- th3; th3);;

(* the step lemma of the level i (2 or 4: classes; 6: single pairs) for the  *)
(* modulus of k:                                                             *)
(* |- (mu * d) MOD p = td ==> SUC d = d' ==> (ay + td) MOD p = sy            *)
(*    ==> vx rr u MOD p = ax ==> vy rr u MOD p = ay                          *)
(*    ==> kill (rc2 p ax sy) Q                                               *)
(*    ==> (stz cl Q rr_i (CONS d u) <=> stz cl Q rr_i (CONS d' u))           *)

let beal_ks2_step =
  let cls = SPEC_ALL BEAL_KLEIN_SIEVE_STEP2_CLS
  and mem = SPEC_ALL BEAL_KLEIN_SIEVE_STEP2_MEM in
  fun (k:beal_ks2_km) i ->
    if k.k2step.(i) != beal_ks_dummy then k.k2step.(i) else
    let num = beal_ks_num in
    let p = k.k2p in
    let th0 =
      if i <= beal_ks2_nlev then
        (let xm = beal_ks2_xm.(i - 1)
         and ym = beal_ks2_rad.(i) * beal_ks2_ym.(i - 1) in
         (if xm mod p <> 0 || ym mod p <> 0 then
            failwith "beal_ks2_step: modulus");
         INST [num beal_ks2_n,beal_ks2_v_n; num p,beal_ks2_v_p;
               num (xm / p),beal_ks2_v_tx; num (ym / p),beal_ks2_v_ty;
               num beal_ks2_rad.(i),beal_ks2_v_r;
               beal_ks2_rr.(i - 1),beal_ks2_v_rr;
               num k.k2mu.(1).(i - 1),beal_ks2_v_mu] cls)
      else
        INST [num beal_ks2_n,beal_ks2_v_n; num p,beal_ks2_v_p;
              num beal_ks2_rad.(i),beal_ks2_v_r;
              beal_ks2_rr.(i - 1),beal_ks2_v_rr;
              num k.k2mu.(1).(i - 1),beal_ks2_v_mu] mem in
    let c1 = lhand(concl th0) in
    let c1th = EQT_ELIM((REWRITE_CONV[beal_ks2_xmth.(i - 1);
                                      beal_ks2_ymth.(i - 1); LENGTH] THENC
                         NUM_REDUCE_CONV THENC REWRITE_CONV[]) c1) in
    let th = MP th0 c1th in
    (k.k2step.(i) <- th; th);;

(* the generic kill of the child d of a class u of level i - 1 whose values  *)
(* are ax and ay modulo p:                                                   *)
(*   fx_(i-1),ax u, fy_(i-1),ay u, wk_(ax,sy) |- fns_i,d u = fns_i,(d+1) u   *)

let beal_ks2_gkill (k:beal_ks2_km) i ax ay d =
  let p = k.k2p in
  let r = beal_ks2_rad.(i) in
  (if Array.length k.k2gkill.(i) = 0 then
     k.k2gkill.(i) <- Array.make (p * p * r) beal_ks_dummy);
  let g = k.k2gkill.(i) in
  let ix = (ax * p + ay) * r + d in
  if g.(ix) != beal_ks_dummy then g.(ix) else
  let num = beal_ks_num in
  let mu = k.k2mu.(1).(i - 1) in
  let td = (mu * d) mod p in
  let sy = (ay + td) mod p in
  let th0 = INST [num d,beal_ks2_v_d; num td,beal_ks2_v_td;
                  num (d + 1),beal_ks2_v_d'; num ax,beal_ks2_v_ax;
                  num ay,beal_ks2_v_ay; num sy,beal_ks2_v_sy]
                 (beal_ks2_step k i) in
  let th1 = MP (MP (MP th0 (beal_ks_mulf k.k2m mu d))
                   (beal_ks_suc d)) (beal_ks_addf k.k2m ay td) in
  let wx = mk_comb(k.k2f.(0).(i - 1).(ax),beal_ks_uv)
  and wy = mk_comb(k.k2f.(1).(i - 1).(ay),beal_ks_uv) in
  let th2 = MP (MP th1 (EQ_MP (BETA wx) (ASSUME wx)))
               (EQ_MP (BETA wy) (ASSUME wy)) in
  let s = ax * p + sy in
  let th3 = MP th2 (EQ_MP (SYM (beal_ks2_bk k s)) (ASSUME (beal_ks2_wk k s))) in
  let ws = mk_comb(beal_ks2_fns.(i).(d),beal_ks_uv)
  and ws' = mk_comb(beal_ks2_fns.(i).(d + 1),beal_ks_uv) in
  let th4 = TRANS (TRANS (BETA ws) th3) (SYM (BETA ws')) in
  (g.(ix) <- th4; th4);;

(* entering the child d of u and leaving it (generic in u), the start and    *)
(* the end of the chain, the generic lemma of an exempt pair                 *)

let beal_ks2_genter =
  let zero = SPEC_ALL BEAL_KLEIN_SIEVE_STZ_ZERO in
  let memo = Array.init 6 (fun i -> if i = 0 then [||] else
               Array.make beal_ks2_rad.(i) beal_ks_dummy) in
  fun i d ->
    if memo.(i).(d) != beal_ks_dummy then memo.(i).(d) else
    let num = beal_ks_num in
    let th0 = PINST [`:num#num`,`:A`; `:num`,`:R`]
       [beal_ks2_cl,`cl:(num)list->(num)list->num#num->bool`;
        num beal_ks2_rad.(i + 1),beal_ks2_v_r; beal_ks2_rr.(i),beal_ks2_v_rr;
        mk_comb(beal_ks_consd d,beal_ks_uv),beal_ks_uv] zero in
    let ws = mk_comb(beal_ks2_fns.(i).(d),beal_ks_uv)
    and ws' = mk_comb(beal_ks2_fns.(i + 1).(0),
                      mk_comb(beal_ks_consd d,beal_ks_uv)) in
    let th = TRANS (TRANS (BETA ws) (SYM th0)) (SYM (BETA_CONV ws')) in
    (memo.(i).(d) <- th; th);;

let beal_ks2_gcarry =
  let carry = SPEC_ALL BEAL_KLEIN_SIEVE_CARRY2 in
  let memo = Array.init 6 (fun i -> if i = 0 then [||] else
               Array.make beal_ks2_rad.(i) beal_ks_dummy) in
  fun i d ->
    if memo.(i).(d) != beal_ks_dummy then memo.(i).(d) else
    let num = beal_ks_num in
    let r = beal_ks2_rad.(i + 1) in
    let th0 = INST [num beal_ks2_n,beal_ks2_v_n; num r,beal_ks2_v_r;
                    num beal_ks2_rad.(i),beal_ks2_v_r';
                    beal_ks2_rr.(i - 1),beal_ks2_v_rr;
                    num d,beal_ks2_v_d; num (d + 1),beal_ks2_v_d'] carry in
    let th1 = MP (MP th0 (EQF_ELIM(NUM_EQ_CONV(rand(lhand(concl th0))))))
                 (beal_ks_suc d) in
    let ws = mk_comb(beal_ks2_fns.(i + 1).(r),
                     mk_comb(beal_ks_consd d,beal_ks_uv))
    and ws' = mk_comb(beal_ks2_fns.(i).(d + 1),beal_ks_uv) in
    let th = TRANS (TRANS (BETA_CONV ws) th1) (SYM (BETA ws')) in
    (memo.(i).(d) <- th; th);;

let beal_ks2_start =
  let th0 = PINST [`:num#num`,`:A`; `:num`,`:R`]
     [beal_ks2_cl,`cl:(num)list->(num)list->num#num->bool`;
      beal_ks_num beal_ks2_rad.(1),beal_ks2_v_r]
     (SPEC_ALL BEAL_KLEIN_SIEVE_STZ_START) in
  let ws = mk_comb(beal_ks2_fns.(1).(0),beal_ks_nil) in
  EQ_MP (SYM (BETA_CONV ws)) th0;;

let beal_ks2_final =
  let r = beal_ks2_rad.(1) in
  let th0 = INST [beal_ks_num beal_ks2_n,beal_ks2_v_n;
                  beal_ks_num r,beal_ks2_v_r]
                 (SPEC_ALL BEAL_KLEIN_SIEVE_FINAL2) in
  let th1 = MP th0 (EQF_ELIM(NUM_EQ_CONV(rand(lhand(concl th0))))) in
  let ws = mk_comb(beal_ks2_fns.(1).(r),beal_ks_nil) in
  MP th1 (EQ_MP (BETA_CONV ws) (ASSUME ws));;

let beal_ks2_gex =
  let ex = SPEC_ALL BEAL_KLEIN_SIEVE_STEP2_EX in
  let memo = Array.make beal_ks2_j beal_ks_dummy in
  fun j ->
    if memo.(j) != beal_ks_dummy then memo.(j) else
    let num = beal_ks_num in
    let th0 = INST [num beal_ks2_n,beal_ks2_v_n;
                    num beal_ks2_j,beal_ks2_v_r;
                    beal_ks2_rr.(5),beal_ks2_v_rr;
                    num j,beal_ks2_v_d; num (j + 1),beal_ks2_v_d'] ex in
    let c1 = lhand(concl th0) in
    let c1th = EQT_ELIM((REWRITE_CONV[beal_ks2_xmth.(5); beal_ks2_ymth.(5);
                                      LENGTH] THENC
                         NUM_REDUCE_CONV THENC REWRITE_CONV[]) c1) in
    let th1 = UNDISCH(MP (MP th0 c1th) (beal_ks_suc j)) in
    let ws = mk_comb(beal_ks2_fns.(6).(j),beal_ks_uv)
    and ws' = mk_comb(beal_ks2_fns.(6).(j + 1),beal_ks_uv) in
    let th = TRANS (TRANS (BETA ws) th1) (SYM (BETA ws')) in
    (memo.(j) <- th; th);;

(* ------------------------------------------------------------------------- *)
(* The classes: paths, and the lemmas of each class, made on demand as       *)
(* instances of the generic ones.                                            *)
(* ------------------------------------------------------------------------- *)

let beal_ks2_path =
  Array.init 6 (fun i -> Array.make beal_ks2_mi.(i) beal_ks_nil);;
let beal_ks2_enter =
  Array.init 6 (fun i -> Array.make beal_ks2_mi.(i) beal_ks_dummy);;
let beal_ks2_carry =
  Array.init 6 (fun i -> Array.make beal_ks2_mi.(i) beal_ks_dummy);;
let beal_ks2_klem =
  Array.init 6 (fun i -> Array.make beal_ks2_mi.(i) beal_ks_dummy);;

let beal_ks2_cnt_inst = ref 0 and beal_ks2_cnt_kill = ref 0
and beal_ks2_cnt_carry = ref 0 and beal_ks2_cnt_fact = ref 0
and beal_ks2_cnt_proj = ref 0 and beal_ks2_cnt_slice = ref 0
and beal_ks2_cnt_stage = ref 0 and beal_ks2_cnt_exact = ref 0;;

let beal_ks2_get_enter i c =
  let a = beal_ks2_enter.(i) in
  if a.(c) != beal_ks_dummy then a.(c) else
  let m = beal_ks2_mi.(i - 1) in
  let cp = c mod m and d = c / m in
  let th = INST [beal_ks2_path.(i - 1).(cp),beal_ks_uv] (beal_ks2_genter i d) in
  beal_ks2_path.(i).(c) <- rand(rand(concl th));
  a.(c) <- th; th;;

let beal_ks2_get_carry i c =
  let a = beal_ks2_carry.(i) in
  if a.(c) != beal_ks_dummy then a.(c) else
  let m = beal_ks2_mi.(i - 1) in
  let cp = c mod m and d = c / m in
  let th = INST [beal_ks2_path.(i - 1).(cp),beal_ks_uv] (beal_ks2_gcarry i d) in
  a.(c) <- th; th;;

(* |- f_i,a path_c: the value of x or y of the class c of level i modulo p *)

let rec beal_ks2_get_res (k:beal_ks2_km) xy i c =
  if i = 0 then k.k2res0.(xy) else
  let a = k.k2res.(xy).(i) in
  if a.(c) != beal_ks_dummy then a.(c) else
  let m = beal_ks2_mi.(i - 1) in
  let cp = c mod m and d = c / m in
  let v = (if xy = 0 then beal_ks2_cx else beal_ks2_cy).(i - 1).(cp) in
  let g = beal_ks2_gres k xy i (v mod k.k2p) d in
  let th = INST [beal_ks2_path.(i - 1).(cp),beal_ks_uv] g in
  let th' = beal_ks_cut (beal_ks2_get_res k xy (i - 1) cp) th in
  beal_ks2_cnt_inst := !beal_ks2_cnt_inst + 1;
  a.(c) <- th'; th';;

(* the kill of the child d of the class cp of level i - 1 by the modulus of  *)
(* k: wk |- fns_i,d path = fns_i,(d+1) path                                  *)

let beal_ks2_inst_kill (k:beal_ks2_km) i cp d =
  let p = k.k2p in
  let g = beal_ks2_gkill k i (beal_ks2_cx.(i - 1).(cp) mod p)
                             (beal_ks2_cy.(i - 1).(cp) mod p) d in
  let th = INST [beal_ks2_path.(i - 1).(cp),beal_ks_uv] g in
  beal_ks2_cnt_inst := !beal_ks2_cnt_inst + 1;
  beal_ks_cut (beal_ks2_get_res k 1 (i - 1) cp)
              (beal_ks_cut (beal_ks2_get_res k 0 (i - 1) cp) th);;

let beal_ks2_lvkm = Array.init 7 (fun i ->
  if beal_ks2_tst.(i) = 0 then beal_ks2_km 5 else beal_ks2_km beal_ks2_tst.(i));;

let beal_ks2_get_klem i c =
  let a = beal_ks2_klem.(i) in
  if a.(c) != beal_ks_dummy then a.(c) else
  let m = beal_ks2_mi.(i - 1) in
  let th = beal_ks2_inst_kill beal_ks2_lvkm.(i) i (c mod m) (c / m) in
  a.(c) <- th; th;;

(* the moduli of the kills of single pairs: for the pair with the index      *)
(* c * 6 + d (c of level 5) the index of its class modulo p, and the lemma   *)

type beal_ks2_mm = {
  m2k : beal_ks2_km;
  m2ridx : int array;
  m2lem : thm array};;

let beal_ks2_mms : (int,beal_ks2_mm) Hashtbl.t = Hashtbl.create 100;;

let beal_ks2_mm p =
  try Hashtbl.find beal_ks2_mms p with Not_found ->
  let n5 = beal_ks2_mi.(5) in
  let ridx = Array.make (n5 * beal_ks2_j) 0 in
  for c = 0 to n5 - 1 do
    for d = 0 to beal_ks2_j - 1 do
      ridx.(c * beal_ks2_j + d) <-
        (beal_ks2_cx.(5).(c) mod p) * p +
        (beal_ks2_cy.(5).(c) + beal_ks2_ym.(5) * d) mod p
    done
  done;
  let mm = { m2k = beal_ks2_km p; m2ridx = ridx;
             m2lem = Array.make (n5 * beal_ks2_j) beal_ks_dummy } in
  (Hashtbl.add beal_ks2_mms p mm; mm);;

let beal_ks2_get_mlem (mm:beal_ks2_mm) c d =
  let a = mm.m2lem in
  let ix = c * beal_ks2_j + d in
  if a.(ix) != beal_ks_dummy then a.(ix) else
  let th = beal_ks2_inst_kill mm.m2k 6 c d in
  a.(ix) <- th; th;;

let beal_ks2_leafmm = Array.map beal_ks2_mm beal_ks2_leaf;;

(* the exempt pairs: Q (vx rr_6 (CONS d path),vy rr_6 (CONS d path))         *)
(*                   |- fns_6,d path = fns_6,(d+1) path                      *)

let beal_ks2_exlem =
  let memo : (int,thm) Hashtbl.t = Hashtbl.create 500 in
  fun c d ->
    let ix = c * beal_ks2_j + d in
    try Hashtbl.find memo ix with Not_found ->
    let th = INST [beal_ks2_path.(5).(c),beal_ks_uv] (beal_ks2_gex d) in
    (Hashtbl.add memo ix th; th);;

(* ------------------------------------------------------------------------- *)
(* The boxes: the box i is written FST (EL i beal_klein_boxes) (the form),   *)
(* FST (SND (EL i ..)) (g) and SND (SND (EL i ..)) (d) in all the terms.     *)
(* ------------------------------------------------------------------------- *)

type beal_ks2_box = {
  b2A : term; b2g : term; b2d : term;
  b2Aeq : thm; b2geq : thm; b2deq : thm;     (* |- FST (EL i ..) = literal   *)
  b2coef : term array;                       (* the 15 coefficients          *)
  b2cval : int array;
  b2gv : int; b2dv : int;
  b2q : term;                                (* boxq A g d                   *)
  b2gnz : thm};;                             (* |- ~(g = &0)                 *)

let beal_ks2_decide ths tm =
  EQT_ELIM((REWRITE_CONV ths THENC INT_REDUCE_CONV THENC REWRITE_CONV[]) tm);;

let beal_ks2_boxes =
  let cst = lhand(concl beal_klein_boxes) in
  let els = dest_list(rand(concl beal_klein_boxes)) in
  let iv = beal_ks_nvar "i" in
  let pel = `EL i beal_klein_boxes`
  and pa = `FST (EL i beal_klein_boxes)`
  and pg = `FST (SND (EL i beal_klein_boxes))`
  and pd = `SND (SND (EL i beal_klein_boxes))` in
  let suc = `SUC` and zero = `&0:int` and boxq_c = `beal_klein_sieve_boxq` in
  let rec strip t =
    if is_pair t then (let (a,b) = dest_pair t in a :: strip b) else [t] in
  Array.of_list (map (fun i ->
    let it = beal_ks_num i in
    let sucs = funpow i (fun t -> mk_comb(suc,t)) (beal_ks_num 0) in
    let eltm = vsubst [it,iv] pel in
    let th1 = AP_THM (AP_TERM (rator(rator eltm)) (SYM(NUM_REDUCE_CONV sucs)))
                     cst in
    let th2 = (RAND_CONV(K beal_klein_boxes) THENC REWRITE_CONV[EL; HD; TL])
                (rand(concl th1)) in
    let elth = TRANS th1 th2 in
    (if rand(concl elth) <> el i els then failwith "beal_ks2_boxes");
    let ta = vsubst [it,iv] pa and tg = vsubst [it,iv] pg
    and td = vsubst [it,iv] pd in
    let aeq = REWRITE_CONV[elth; FST; SND] ta
    and geq = REWRITE_CONV[elth; FST; SND] tg
    and deq = REWRITE_CONV[elth; FST; SND] td in
    let coef = Array.of_list (strip (rand(concl aeq))) in
    (if Array.length coef <> 15 then failwith "beal_ks2_boxes: form");
    { b2A = ta; b2g = tg; b2d = td; b2Aeq = aeq; b2geq = geq; b2deq = deq;
      b2coef = coef; b2cval = Array.map beal_ks_dest_int coef;
      b2gv = beal_ks_dest_int (rand(concl geq));
      b2dv = beal_ks_dest_int (rand(concl deq));
      b2q = list_mk_comb(boxq_c,[ta; tg; td]);
      b2gnz = beal_ks2_decide [geq] (mk_neg(mk_eq(tg,zero))) })
    (0--(length els - 1)));;

let beal_ks2_nbox = Array.length beal_ks2_boxes;;

(* the planes: w = &j - &100 *)

let beal_ks2_wterm = Array.init 201 (fun j ->
  mk_binop beal_ks_isub (beal_ks_ilit j) (beal_ks_ilit beal_ks2_off));;
let beal_ks2_weq = Array.map INT_SUB_CONV beal_ks2_wterm;;

(* |- (&x - &100 == &x') (mod &p) for x <= 200 *)

let beal_ks2_shift =
  let memo : (int,thm array) Hashtbl.t = Hashtbl.create 100 in
  fun (m:beal_ks_mod) x ->
    let a =
      try Hashtbl.find memo m.mp with Not_found ->
      (let a = Array.make 201 beal_ks_dummy in Hashtbl.add memo m.mp a; a) in
    if a.(x) != beal_ks_dummy then a.(x) else
    let th = beal_ks_offf m x beal_ks2_off in
    (a.(x) <- th; th);;

(* ------------------------------------------------------------------------- *)
(* The slices: for a box, a modulus p and the residue c of w, the kills of   *)
(* the classes (a,b) modulo p of (x + 100,y + 100) where the quartic is not  *)
(* 0 modulo p. The value of the quartic modulo p is a term in the functions  *)
(* beal_klein_sieve_mulm p and beal_klein_sieve_hs p, evaluated by the       *)
(* tables in three stages: the terms in c (for the slice), the coefficients  *)
(* of the powers of x (for each b), Horner in x (for each a).                *)
(* ------------------------------------------------------------------------- *)

type beal_ks2_slice = {
  s2tm : term;                   (* the hypothesis slq A p c Q               *)
  s2dead : bool array;           (* a * p + b: is the class dead             *)
  s2proj : thm array;            (* a * p + b: slq A p c Q |- wk, on demand  *)
  s2inst : thm;                  (* (w == &c) (mod &p)                       *)
                                 (* ==> slq A p c (boxq A g d w)             *)
  s2mk : int -> thm};;           (* makes the projection                     *)

let beal_ks2_proj (sl:beal_ks2_slice) s =
  let a = sl.s2proj in
  if a.(s) != beal_ks_dummy then a.(s) else
  let th = sl.s2mk s in
  (a.(s) <- th; beal_ks2_cnt_proj := !beal_ks2_cnt_proj + 1; th);;

let beal_ks2_slices : (int * int * int,beal_ks2_slice) Hashtbl.t =
  Hashtbl.create 5000;;

(* the lemma of a box and a modulus: BEAL_KLEIN_SIEVE_QSLICE5 with the form  *)
(* of the box and the residues of its coefficients                           *)

let beal_ks2_boxlem =
  let qs5 = SPEC_ALL BEAL_KLEIN_SIEVE_QSLICE5 in
  let v = beal_ks_nvar and iv = beal_ks_iv in
  let fav = `A:beal_klein_iform` and pv = v "p" in
  let cfv = map iv ["xxxx"; "xxxy"; "xxxz"; "xxyy"; "xxyz"; "xxzz"; "xyyy";
                    "xyyz"; "xyzz"; "xzzz"; "yyyy"; "yyyz"; "yyzz"; "yzzz";
                    "zzzz"]
  and kvs = map v ["k1"; "k2"; "k3"; "k4"; "k5"; "k6"; "k7"; "k8"; "k9";
                   "k10"; "k11"; "k12"; "k13"; "k14"; "k15"] in
  let memo : (int * int,thm) Hashtbl.t = Hashtbl.create 500 in
  fun bi p ->
    try Hashtbl.find memo (bi,p) with Not_found ->
    let bx = beal_ks2_boxes.(bi) in
    let m = beal_ks_mod p in
    let cft = Array.to_list bx.b2coef in
    let congs = map (beal_ks_cong m) cft in
    let th0 = INST ([m.mpt,pv; bx.b2A,fav] @
                    map2 (fun t x -> (t,x)) cft cfv @
                    map2 (fun (_,k) x -> (beal_ks_num k,x)) congs kvs) qs5 in
    let pnz = EQF_ELIM(NUM_EQ_CONV(mk_eq(m.mpt,beal_ks_num 0))) in
    let th = MP th0 (CONJ pnz (CONJ bx.b2Aeq
                       (end_itlist CONJ (map fst congs)))) in
    (Hashtbl.add memo (bi,p) th; th);;

(* |- kill (rc2s p a' b') Q = wk for the class a * p + b of the modulus of   *)
(* k, where a' and b' are the residues of a - 100 and b - 100                *)

let beal_ks2_rceq =
  let lem = SPEC_ALL BEAL_KLEIN_SIEVE_RC2S in
  let v = beal_ks_nvar in
  let pv = v "p" and av = v "a" and bv = v "b" and a'v = v "a'"
  and b'v = v "b'" in
  let memo : (int,thm array) Hashtbl.t = Hashtbl.create 20 in
  fun (k:beal_ks2_km) s ->
    let p = k.k2p in
    let tab =
      try Hashtbl.find memo p with Not_found ->
      (let t = Array.make (p * p) beal_ks_dummy in Hashtbl.add memo p t; t) in
    if tab.(s) != beal_ks_dummy then tab.(s) else
    let m = k.k2m in
    let num = beal_ks_num in
    let a = s / p and b = s mod p in
    let th0 = INST [m.mpt,pv; num a,av; num b,bv;
                    num (beal_ks_emod (a - beal_ks2_off) p),a'v;
                    num (beal_ks_emod (b - beal_ks2_off) p),b'v] lem in
    let th1 = MP th0 (CONJ (beal_ks_ltp m a) (CONJ (beal_ks_ltp m b)
                (CONJ (beal_ks2_shift m a) (beal_ks2_shift m b)))) in
    let th = TRANS th1 (beal_ks2_bk k s) in
    (tab.(s) <- th; th);;

let beal_ks2_slice =
  let slq = SPEC_ALL BEAL_KLEIN_SIEVE_SLQ
  and slq_c = `beal_klein_sieve_slq` in
  let v = beal_ks_nvar and iv = beal_ks_iv in
  let fav = `A:beal_klein_iform` and gv = iv "g" and dv = iv "d" in
  let pv = v "p" and cv = v "c" and b'v = v "b'" and a'v = v "a'"
  and rv = v "r" in
  let c3v = v "c3" and c2v = v "c2" and c1v = v "c1" and c0v = v "c0" in
  let tvs = map v ["t1"; "t2"; "t3"; "t4"; "t5"; "t6"; "t7"; "t8"; "t9";
                   "t10"] in
  let nz = Array.init 128 (fun r -> if r = 0 then beal_ks_dummy else
    EQF_ELIM(NUM_EQ_CONV(mk_eq(beal_ks_num r,beal_ks_num 0)))) in
  fun bi p c ->
    try Hashtbl.find beal_ks2_slices (bi,p,c) with Not_found ->
    let bx = beal_ks2_boxes.(bi) in
    let k = beal_ks2_km p in
    let m = k.k2m in
    let ev = beal_ks_evt p in
    let num = beal_ks_num in
    let e x = beal_ks_emod x p in
    let ml x y = (x * y) mod p and ad x y = (x + y) mod p in
    let cf = Array.map e bx.b2cval in
    let cc = ml c c in let ccc = ml cc c in let cccc = ml ccc c in
    (* the terms in c: t1 to t10 *)
    let ts =
      [|ml cf.(2) c; ml 2 (ml cf.(4) c); ml cf.(5) cc; ml 3 (ml cf.(7) c);
        ml 3 (ml cf.(8) cc); ml cf.(9) ccc; ml 2 (ml cf.(11) c);
        ml 3 (ml cf.(12) cc); ml 2 (ml cf.(13) ccc); ml cf.(14) cccc|] in
    let c4 = cf.(0) in
    (* for b' the residue of y: the coefficients c3, c2, c1, c0 *)
    let ycoef b' =
      let t i = ts.(i - 1) in
      let h x y = ad y (ml b' x) in
      (ml 2 (h cf.(1) (t 1)),
       ml 3 (h (h cf.(3) (t 2)) (t 3)),
       ml 2 (h (h (h cf.(6) (t 4)) (t 5)) (t 6)),
       h (h (h (h cf.(10) (t 7)) (t 8)) (t 9)) (t 10)) in
    let yc = Array.init p (fun b -> ycoef (e (b - beal_ks2_off))) in
    let quartic a b =
      let (c3,c2,c1,c0) = yc.(b) in
      let a' = e (a - beal_ks2_off) in
      ad (ml (ad (ml (ad (ml (ad (ml c4 a') c3) a') c2) a') c1) a') c0 in
    let dead = Array.init (p * p) (fun s -> quartic (s / p) (s mod p) <> 0) in
    (* the class of the multiples of p in the planes p | w: by the content *)
    (if c = 0 && bx.b2dv mod p <> 0 then
       (let a0 = beal_ks2_off mod p in dead.(a0 * p + a0) <- true));
    let stm = list_mk_comb(slq_c,[bx.b2A; m.mpt; num c; beal_ks2_qv]) in
    let lemma0 = ref beal_ks_dummy in
    let get0() =
      if !lemma0 != beal_ks_dummy then !lemma0 else
      let th0 = INST ((num c,cv) ::
                      map2 (fun x y -> (num x,y)) (Array.to_list ts) tvs)
                     (beal_ks2_boxlem bi p) in
      let evs = map (fun eq -> fst(beal_ks_evm ev (lhs eq)))
                    (conjuncts(lhand(concl th0))) in
      let th1 = MP (MP th0 (end_itlist CONJ evs)) (ASSUME stm) in
      (lemma0 := th1; beal_ks2_cnt_slice := !beal_ks2_cnt_slice + 1; th1) in
    let stage = Array.make p beal_ks_dummy in
    let get1 b =
      if stage.(b) != beal_ks_dummy then stage.(b) else
      let (c3,c2,c1,c0) = yc.(b) in
      let th0 = INST [num (e (b - beal_ks2_off)),b'v; num c3,c3v;
                      num c2,c2v; num c1,c1v; num c0,c0v] (get0()) in
      let evs = map (fun eq -> fst(beal_ks_evm ev (lhs eq)))
                    (conjuncts(lhand(concl th0))) in
      let th1 = MP th0 (end_itlist CONJ evs) in
      (stage.(b) <- th1; beal_ks2_cnt_stage := !beal_ks2_cnt_stage + 1; th1) in
    let mk s =
      let a = s / p and b = s mod p in
      let r = quartic a b in
      (if r = 0 then failwith "beal_ks2_slice: not a kill");
      let th0 = INST [num (e (a - beal_ks2_off)),a'v; num r,rv] (get1 b) in
      let xth = fst(beal_ks_evm ev (lhand(lhand(concl th0)))) in
      EQ_MP (beal_ks2_rceq k s) (MP (MP th0 xth) nz.(r)) in
    let sl =
     { s2tm = stm; s2dead = dead;
       s2proj = Array.make (p * p) beal_ks_dummy;
       s2inst = INST [bx.b2A,fav; bx.b2g,gv; bx.b2d,dv; m.mpt,pv; num c,cv]
                     slq;
       s2mk = mk } in
    (Hashtbl.add beal_ks2_slices (bi,p,c) sl; sl);;

(* the kill by the content: for the box bi and the modulus l (not dividing   *)
(* d), |- (w == &0) (mod &l) ==> kill (rc2 l a0 a0) (boxq A g d w)           *)

let beal_ks2_contlem =
  let cont = SPEC_ALL BEAL_KLEIN_SIEVE_CONT in
  let v = beal_ks_nvar and iv = beal_ks_iv in
  let fav = `A:beal_klein_iform` and gv = iv "g" and dv = iv "d"
  and lv = v "l" and a0v = v "a0" in
  let rem0 = GSYM INT_REM_EQ_0 in
  let memo : (int * int,thm) Hashtbl.t = Hashtbl.create 500 in
  fun bi l ->
    try Hashtbl.find memo (bi,l) with Not_found ->
    let bx = beal_ks2_boxes.(bi) in
    let m = beal_ks_mod l in
    let a0 = beal_ks2_off mod l in
    let th0 = INST [bx.b2A,fav; bx.b2g,gv; bx.b2d,dv; m.mpt,lv;
                    beal_ks_num a0,a0v] cont in
    let ants = conjuncts(lhand(concl th0)) in
    let nd = EQT_ELIM((REWRITE_CONV[bx.b2deq; rem0] THENC INT_REDUCE_CONV THENC
                       REWRITE_CONV[]) (el 2 ants)) in
    let wc = el 1 ants in
    let th1 = MP th0 (CONJ (beal_ks_resf m beal_ks2_off) (CONJ (ASSUME wc) nd)) in
    let th = DISCH wc th1 in
    (Hashtbl.add memo (bi,l) th; th);;

(* ------------------------------------------------------------------------- *)
(* The exact cases: |- boxq A g d w (x',y') for numerals.                    *)
(* ------------------------------------------------------------------------- *)

(* evaluation of a term built from the functions of the forms on literals:   *)
(* |- tm = literal (or a tuple of literals); the arguments are evaluated     *)
(* first and the applications are remembered until the next reset            *)

let (beal_ks2_ev,beal_ks2_ev_reset) =
  let defs =
    [beal_klein_ivec_add; beal_klein_ivec_scale; beal_klein_ivec_dot;
     beal_klein_ivec_cross; beal_klein_imat_ofsymm; beal_klein_imat_add;
     beal_klein_imat_transpose; beal_klein_imat_scale; beal_klein_imat_adj;
     beal_klein_imat_det; beal_klein_imat_dot; beal_klein_imat_mulvec;
     beal_klein_iform_q; beal_klein_iform_partial_x;
     beal_klein_iform_partial_y; beal_klein_iform_partial_z;
     beal_klein_iform_pair; beal_klein_iform_bigm; beal_klein_iform_h;
     beal_klein_iform_g3; beal_klein_iform_t9] in
  let tab : (string,term list * thm) Hashtbl.t = Hashtbl.create 50 in
  List.iter (fun th ->
    let th' = SPEC_ALL th in
    let f,args = strip_comb(lhs(concl th')) in
    Hashtbl.add tab (fst(dest_const f)) (args,th')) defs;
  let memo : (term,thm) Hashtbl.t = Hashtbl.create 500 in
  let rec mat pat arg acc =
    if is_var pat then (arg,pat) :: acc else
    match (pat,arg) with
      (Comb(Comb(Const(",",_),p1),p2),Comb(Comb(Const(",",_),a1),a2)) ->
        mat p1 a1 (mat p2 a2 acc)
    | _ -> failwith "beal_ks2_ev: pattern" in
  let (iadd,isub,imul,ineg) = beal_ks_narith in
  let rec ev tm =
    if is_intconst tm then REFL tm else
    match tm with
      Comb(Comb(Const(",",_) as c,a),b) -> MK_COMB(AP_TERM c (ev a),ev b)
    | Comb(Const("int_neg",_) as c,a) ->
        let th = AP_TERM c (ev a) in
        TRANS th (ineg(rand(rand(concl th))))
    | Comb(Comb(Const("int_add",_) as c,a),b) -> bin iadd c a b
    | Comb(Comb(Const("int_sub",_) as c,a),b) -> bin isub c a b
    | Comb(Comb(Const("int_mul",_) as c,a),b) -> bin imul c a b
    | _ ->
        let f,args = strip_comb tm in
        let (pats,def) =
          try Hashtbl.find tab (fst(dest_const f))
          with Failure _ | Not_found -> failwith "beal_ks2_ev: term" in
        let th1 = rev_itlist (fun a th -> MK_COMB(th,ev a)) args (REFL f) in
        let tm' = rand(concl th1) in
        let th2 =
          try Hashtbl.find memo tm' with Not_found ->
          (let _,args' = strip_comb tm' in
           let th = INST (itlist2 mat pats args' []) def in
           let th' = TRANS th (ev (rand(concl th))) in
           Hashtbl.add memo tm' th'; th') in
        TRANS th1 th2
  and bin op c a b =
    let tha = ev a and thb = ev b in
    TRANS (MK_COMB(AP_TERM c tha,thb)) (op (rand(concl tha)) (rand(concl thb))) in
  (ev,(fun () -> Hashtbl.reset memo));;

let beal_ks2_iroot4 x =
  let two = Num.num_of_int 2 and four = Num.num_of_int 4 in
  let rec up hi = if Num.power_num hi four <=/ x then up (hi */ two) else hi in
  let rec bs lo hi =
    if hi -/ lo <=/ Num.num_of_int 1 then lo else
    let mid = Num.quo_num (lo +/ hi) two in
    if Num.power_num mid four <=/ x then bs mid hi else bs lo mid in
  bs (Num.num_of_int 0) (up (Num.num_of_int 1));;

let beal_ks2_exact =
  let v = beal_ks_nvar and iv = beal_ks_iv in
  let fav = `A:beal_klein_iform` and gv = iv "g" and dv = iv "d"
  and wv = iv "w" and x'v = v "x'" and y'v = v "y'" and xv = iv "x"
  and yv = iv "y" and w0v = iv "w0" and pv = `P:beal_klein_ivec`
  and z0v = iv "z0" and v0v = iv "v0" and av = iv "a" and ppv = iv "p"
  and a1v = iv "a1" and v1v = iv "v1" in
  let out = SPEC_ALL BEAL_KLEIN_SIEVE_EX2_OUT
  and pt = SPEC_ALL BEAL_KLEIN_SIEVE_EX2_PT
  and pt_q = SPEC_ALL BEAL_KLEIN_SIEVE_PT_Q
  and pt_h = SPEC_ALL BEAL_KLEIN_SIEVE_PT_H
  and pt_t9 = SPEC_ALL BEAL_KLEIN_SIEVE_PT_T9
  and pt_root = SPEC_ALL BEAL_KLEIN_SIEVE_PT_ROOT
  and r_neg = SPEC_ALL BEAL_KLEIN_SIEVE_ROOT_NEG
  and r_betw = SPEC_ALL BEAL_KLEIN_SIEVE_ROOT_BETW
  and r_zero = SPEC_ALL BEAL_KLEIN_SIEVE_ROOT_ZERO
  and r_hit = SPEC_ALL BEAL_KLEIN_SIEVE_ROOT_HIT in
  let h_c = `beal_klein_iform_h` and t9_c = `beal_klein_iform_t9`
  and q_c = `beal_klein_iform_q` in
  let ni = Num.num_of_int in
  let zero = ni 0 in
  let rec gcd a b = if b =/ zero then a else gcd b (Num.mod_num a b) in
  let rec factor g p =
    if Num.mod_num g p =/ zero then p else factor g (p +/ ni 1) in
  fun bi j xp yp ->
    let bx = beal_ks2_boxes.(bi) in
    let base = [bx.b2A,fav; bx.b2g,gv; bx.b2d,dv] in
    let num = beal_ks_num in
    beal_ks2_cnt_exact := !beal_ks2_cnt_exact + 1;
    if xp > 200 || yp > 200 then
      (let th0 = INST (base @ [beal_ks2_wterm.(j),wv; num xp,x'v; num yp,y'v])
                      out in
       MP th0 (EQT_ELIM((NUM_REDUCE_CONV THENC REWRITE_CONV[])
                          (lhand(concl th0)))))
    else
    let xth = INT_SUB_CONV(mk_binop beal_ks_isub (beal_ks_ilit xp)
                                    (beal_ks_ilit beal_ks2_off))
    and yth = INT_SUB_CONV(mk_binop beal_ks_isub (beal_ks_ilit yp)
                                    (beal_ks_ilit beal_ks2_off))
    and wth = beal_ks2_weq.(j) in
    let xt = rand(concl xth) and yt = rand(concl yth)
    and wt = rand(concl wth) in
    let ptm = mk_pair(xt,mk_pair(yt,wt)) in
    beal_ks2_ev_reset();
    let value c =
      let th = TRANS (AP_THM (AP_TERM c bx.b2Aeq) ptm)
                     (beal_ks2_ev (mk_comb(mk_comb(c,rand(concl bx.b2Aeq)),
                                           ptm))) in
      (th,dest_intconst(rand(concl th))) in
    let pinst = base @ [ptm,pv] in
    let d = ni bx.b2dv and g = ni bx.b2gv in
    let pw x n = Num.power_num x (ni n) in
    let (hth,h) = value h_c in
    let body =
      if h =/ zero then
        (let th0 = INST pinst pt_h in
         let dj = rand(lhand(concl th0)) in
         MP th0 (CONJ bx.b2gnz
                  (DISJ1 (beal_ks2_decide [hth; bx.b2deq] (lhand dj))
                         (rand dj))))
      else
      let (tth,t) = value t9_c in
      if t =/ zero then
        (let th0 = INST pinst pt_t9 in
         let dj = rand(lhand(concl th0)) in
         MP th0 (CONJ bx.b2gnz
                  (DISJ1 (beal_ks2_decide [tth; bx.b2deq] (lhand dj))
                         (rand dj))))
      else
      let hn = h */ pw d 2 and hd = pw g 3
      and tn = t */ pw d 6 and td = ni 9 */ pw g 8 in
      if Num.mod_num (Num.abs_num hn) hd =/ zero &&
         Num.mod_num (Num.abs_num tn) td =/ zero then
        (let z0 = hn // hd and v0 = tn // td in
         let x = pw z0 7 -/ pw v0 3 in
         let zt = mk_intconst z0 and vt = mk_intconst v0 in
         let rinst = [zt,z0v; vt,v0v] in
         let dec th = MP th (beal_ks2_decide [] (lhand(concl th))) in
         let rootth =
           if x </ zero then
             dec (INST ((mk_intconst x,xv) :: rinst) r_neg)
           else if x =/ zero then dec (INST rinst r_zero)
           else
           let a = beal_ks2_iroot4 x in
           if pw a 4 =/ x then
             (let c = gcd a (Num.abs_num v0) in
              (if c <=/ ni 1 then failwith "beal_ks2_exact: a fourth power");
              let p = factor c (ni 2) in
              dec (INST ([mk_intconst a,av; mk_intconst p,ppv;
                          mk_intconst (a // p),a1v;
                          mk_intconst (v0 // p),v1v] @ rinst) r_hit))
           else
             dec (INST ([mk_intconst x,xv; mk_intconst a,av] @ rinst) r_betw) in
         let th0 = INST (pinst @ rinst) pt_root in
         let cs = conjuncts(lhand(concl th0)) in
         MP th0 (CONJ bx.b2gnz
                  (CONJ (beal_ks2_decide [hth; bx.b2deq; bx.b2geq] (el 1 cs))
                        (CONJ (beal_ks2_decide [tth; bx.b2deq; bx.b2geq]
                                               (el 2 cs)) rootth))))
      else
      let (qth,q) = value q_c in
      if q =/ zero then failwith "beal_ks2_exact: no rule" else
      let th0 = INST pinst pt_q in
      MP th0 (beal_ks2_decide [qth] (lhand(concl th0))) in
    let th0 = INST (base @ [beal_ks2_wterm.(j),wv; num xp,x'v; num yp,y'v;
                            xt,xv; yt,yv; wt,w0v]) pt in
    MP th0 (CONJ xth (CONJ yth (CONJ wth body)));;

(* |- vx rr_6 u = x and |- vy rr_6 u = y for the path u of a pair *)

let beal_ks2_valth =
  let vxc = SPEC_ALL BEAL_KLEIN_SIEVE_VX_CONS
  and vxp = SPEC_ALL BEAL_KLEIN_SIEVE_VX_PASS
  and vyc = SPEC_ALL BEAL_KLEIN_SIEVE_VY_CONS
  and vyp = SPEC_ALL BEAL_KLEIN_SIEVE_VY_PASS in
  let v0 = Array.init 2 (fun xy ->
    REWRITE_CONV[beal_klein_sieve_vx; beal_klein_sieve_vy;
                 beal_klein_sieve_dx; beal_klein_sieve_dy;
                 beal_klein_sieve_val1]
      (list_mk_comb((if xy = 0 then beal_ks2_vx_c else beal_ks2_vy_c),
                    [beal_ks_nil; beal_ks_nil]))) in
  let rec go xy i tm =
    if i = 0 then (v0.(xy),0) else
    let d = dest_small_numeral(rand(rator tm)) and u = rand tm in
    let (th1,c') = go xy (i - 1) u in
    let ins = [beal_ks_num beal_ks2_rad.(i),beal_ks2_v_r;
               beal_ks2_rr.(i - 1),beal_ks2_v_rr;
               beal_ks_num d,beal_ks2_v_d; u,beal_ks_uv] in
    if (xy = 0) = beal_ks2_isx i then
      (let th0 = MP (INST ins (if xy = 0 then vxc else vyc))
                    beal_ks2_eventh.(i - 1) in
       let mth = (if xy = 0 then beal_ks2_xmth else beal_ks2_ymth).(i - 1) in
       let t = (if xy = 0 then beal_ks2_xm else beal_ks2_ym).(i - 1) * d in
       let prod = (LAND_CONV(K mth) THENC NUM_MULT_CONV)
                    (rand(rand(concl th0))) in
       let sum = MK_COMB(AP_TERM beal_ks_add_tm th1,prod) in
       let addth = NUM_ADD_CONV(mk_binop beal_ks_add_tm (mk_small_numeral c')
                                         (mk_small_numeral t)) in
       (TRANS th0 (TRANS sum addth),c' + t))
    else
      (let th0 = MP (INST ins (if xy = 0 then vxp else vyp))
                    beal_ks2_eventh.(i - 1) in
       (TRANS th0 th1,c')) in
  fun xy tm -> fst(go xy 6 tm);;

(* ------------------------------------------------------------------------- *)
(* The planes: the chain of the plane w = j - 100 of the box bi.             *)
(* ------------------------------------------------------------------------- *)

type beal_ks2_row = {
  r2dead : bool array array;            (* slice: its dead classes           *)
  r2sl : beal_ks2_slice array;          (* the slices                        *)
  r2hyp : thm array;                    (* slice: H |- slq A p c Q           *)
  r2fact : thm array array;             (* slice, class: H |- wk, on demand  *)
  r2cont : (beal_ks2_mm * int * thm) list;
                                        (* the other kills by the content:   *)
                                        (* modulus, class, H |- wk           *)
  mutable r2extra : (int * int * term) list};;
                                        (* pairs met without a kill: x, y    *)
                                        (* and the assumed term Q (..)       *)

let beal_ks2_fact (row:beal_ks2_row) x s =
  let a = row.r2fact.(x) in
  let f = a.(s) in
  if f != beal_ks_dummy then f else
  let f' = beal_ks_cut row.r2hyp.(x) (beal_ks2_proj row.r2sl.(x) s) in
  (a.(s) <- f'; beal_ks2_cnt_fact := !beal_ks2_cnt_fact + 1; f');;

(* the six pairs of the class c of level 5 *)

let beal_ks2_members (row:beal_ks2_row) c st =
  let st = ref st in
  let dead = row.r2dead in
  for d = 0 to beal_ks2_j - 1 do
    let ix = c * beal_ks2_j + d in
    let li = ref 0 and fin = ref false in
    while not !fin do
      let l = !li in
      if l >= beal_ks2_nleaf then
        (let rec other cs =
           match cs with
             ((mm:beal_ks2_mm),s,fact) :: rest ->
               if mm.m2ridx.(ix) = s then
                 st := beal_ks_kill fact (beal_ks2_get_mlem mm c d) !st
               else other rest
           | [] ->
               let lem = beal_ks2_exlem c d in
               let tm = hd(hyp lem) in
               row.r2extra <-
                 (beal_ks2_cx.(5).(c),
                  beal_ks2_cy.(5).(c) + beal_ks2_ym.(5) * d,tm) ::
                 row.r2extra;
               st := beal_ks_kill (ASSUME tm) lem !st in
         other row.r2cont; fin := true)
      else
        (let mm = beal_ks2_leafmm.(l) in
         let s = mm.m2ridx.(ix) in
         if dead.(2 + l).(s) then
           (st := beal_ks_kill (beal_ks2_fact row (2 + l) s)
                               (beal_ks2_get_mlem mm c d) !st;
            fin := true)
         else li := l + 1)
    done
  done;
  beal_ks2_cnt_kill := !beal_ks2_cnt_kill + beal_ks2_j;
  !st;;

(* the classes of the levels 2 and 4: the index of the class modulo 5 or 7,  *)
(* and the slice of the level                                                *)

let beal_ks2_lvidx = Array.init 6 (fun i ->
  let p = beal_ks2_tst.(i) in
  if p = 0 then [||] else
  Array.init beal_ks2_mi.(i) (fun c ->
    (beal_ks2_cx.(i).(c) mod p) * p + beal_ks2_cy.(i).(c) mod p));;

let beal_ks2_lvslice = [|0; 0; 0; 0; 1; 0; 0|];;

(* the class c of level i has been entered: its children *)

let rec beal_ks2_node (row:beal_ks2_row) i c st =
  if i = beal_ks2_nlev then beal_ks2_members row c st else
  let i' = i + 1 in
  let r = beal_ks2_rad.(i') and m = beal_ks2_mi.(i) in
  let st = ref st in
  (if beal_ks2_tst.(i') = 0 then
     for d = 0 to r - 1 do
       let c' = c + m * d in
       let st1 = EQ_MP (beal_ks2_get_enter i' c') !st in
       let st2 = beal_ks2_node row i' c' st1 in
       st := EQ_MP (beal_ks2_get_carry i' c') st2
     done
   else
     (let x = beal_ks2_lvslice.(i') in
      let dead = row.r2dead.(x) and idx = beal_ks2_lvidx.(i') in
      for d = 0 to r - 1 do
        let c' = c + m * d in
        let s = idx.(c') in
        if dead.(s) then
          (st := beal_ks_kill (beal_ks2_fact row x s)
                              (beal_ks2_get_klem i' c') !st;
           beal_ks2_cnt_kill := !beal_ks2_cnt_kill + 1)
        else
          (let st1 = EQ_MP (beal_ks2_get_enter i' c') !st in
           let st2 = beal_ks2_node row i' c' st1 in
           st := EQ_MP (beal_ks2_get_carry i' c') st2)
      done));
  beal_ks2_cnt_carry := !beal_ks2_cnt_carry + 1;
  !st;;

(* |- !z. FST z < 210 /\ SND z < 210 ==> boxq A g d (&j - &100) z *)

let beal_ks2_prove_plane =
  let wv = beal_ks_iv "w" in
  fun bi j ->
    let w = j - beal_ks2_off in
    let bx = beal_ks2_boxes.(bi) in
    let nq = beal_ks2_nq in
    let sls = Array.init nq (fun x ->
      let p = beal_ks2_qmod.(x) in beal_ks2_slice bi p (beal_ks_emod w p)) in
    (* the kills by the content: the moduli of the slices that divide w (the *)
    (* class is among the dead classes of the slice), then the other moduli  *)
    let ok l = w mod l = 0 && bx.b2dv mod l <> 0 in
    let cq = filter (fun x -> ok beal_ks2_qmod.(x)) (0--(nq - 1))
    and co = filter ok (Array.to_list beal_ks2_cont) in
    let cls l = let a0 = beal_ks2_off mod l in a0 * l + a0 in
    let wkc l = beal_ks2_wk (beal_ks2_km l) (cls l) in
    let cmods = map (fun x -> beal_ks2_qmod.(x)) cq @ co in
    let tms = map (fun (sl:beal_ks2_slice) -> sl.s2tm) (Array.to_list sls) @
              map wkc cmods in
    let n = length tms in
    let htm = end_itlist (curry mk_conj) tms in
    let hths = beal_ks_conjuncts (ASSUME htm) n in
    let facts = Array.init nq (fun x ->
      Array.make (Array.length sls.(x).s2dead) beal_ks_dummy) in
    List.iteri (fun k x ->
      facts.(x).(cls beal_ks2_qmod.(x)) <- hths.(nq + k)) cq;
    let ncq = length cq in
    let cont = List.mapi (fun k l ->
      (beal_ks2_mm l,cls l,hths.(nq + ncq + k))) co in
    let row =
     { r2dead = Array.map (fun (sl:beal_ks2_slice) -> sl.s2dead) sls;
       r2sl = sls; r2hyp = Array.sub hths 0 nq; r2fact = facts;
       r2cont = cont; r2extra = [] } in
    let st = beal_ks2_node row 0 0 beal_ks2_start in
    let th = beal_ks_cut st beal_ks2_final in
    let wt = beal_ks2_wterm.(j) in
    let qt = mk_comb(bx.b2q,wt) in
    let th1 = INST [qt,beal_ks2_qv] (DISCH htm th) in
    (* the slices and the kills by the content for this plane *)
    let slth = map (fun x ->
      MP (INST [wt,wv] sls.(x).s2inst)
         (beal_ks2_shift (beal_ks_mod beal_ks2_qmod.(x)) j)) (0--(nq - 1)) in
    let ctms = snd(chop_list nq (conjuncts(lhand(concl th1)))) in
    let cths = map2 (fun l tm ->
      EQ_MP (SYM(BETA_CONV tm))
            (MP (INST [wt,wv] (beal_ks2_contlem bi l))
                (beal_ks2_shift (beal_ks_mod l) j))) cmods ctms in
    let th2 = MP th1 (end_itlist CONJ (slth @ cths)) in
    (* the pairs met without a kill *)
    List.fold_left (fun th (xp,yp,tm) ->
      let ptm = rand tm in
      let (vxt,vyt) = dest_pair ptm in
      let eq = AP_TERM qt
        (MK_COMB(AP_TERM (rator(rator ptm)) (beal_ks2_valth 0 (rand vxt)),
                 beal_ks2_valth 1 (rand vyt))) in
      PROVE_HYP (EQ_MP (SYM eq) (beal_ks2_exact bi j xp yp)) th)
      th2 row.r2extra;;

(* all planes of all boxes, and the statement *)

let beal_ks2_search() =
  let t0 = Sys.time() in
  let planes = Array.init beal_ks2_nbox (fun bi ->
    let t1 = Sys.time() and k1 = !beal_ks2_cnt_kill in
    let r = Array.init 201 (fun j ->
      let th = beal_ks2_prove_plane bi j in
      if hyp th <> [] then failwith "beal_ks2_search: hypotheses" else th) in
    Printf.printf "beal_ks2: box %d, 201 planes, %d kills, %.1f s\n%!"
      bi (!beal_ks2_cnt_kill - k1) (Sys.time() -. t1);
    r) in
  let outer = rand(rator(lhand(concl BEAL_KLEIN_SIEVE_BOXES_ALL))) in
  let th = beal_ks_upto outer beal_ks2_nbox (fun bi ->
    let inner = rand(rator(rand(concl(BETA_CONV
      (mk_comb(outer,beal_ks_num bi)))))) in
    beal_ks_upto inner 201 (fun j -> planes.(bi).(j))) in
  let res = MP BEAL_KLEIN_SIEVE_BOXES_ALL th in
  (if hyp res <> [] then failwith "beal_ks2_search: hypotheses");
  Printf.printf "beal_ks2: %d planes, %d kills, %d classes entered, "
    (beal_ks2_nbox * 201) !beal_ks2_cnt_kill !beal_ks2_cnt_carry;
  Printf.printf "%d lemmas of classes and pairs, %d slices, "
    !beal_ks2_cnt_inst !beal_ks2_cnt_slice;
  Printf.printf "%d lemmas of slices, %d projections, %d facts of planes, "
    !beal_ks2_cnt_stage !beal_ks2_cnt_proj !beal_ks2_cnt_fact;
  Printf.printf "%d exact cases, %.1f s\n%!"
    !beal_ks2_cnt_exact (Sys.time() -. t0);
  res;;

(* ------------------------------------------------------------------------- *)
(* The computation: the search of the boxes.                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_SIEVE_BOX_SEARCH = prove
 (`!A g d w.
        MEM (A,g,d) beal_klein_boxes /\ abs w <= &100
        ==> !x y. abs x <= &100 /\ abs y <= &100
                  ==> !u v z.
                        beal_klein_solution u v z /\
                        beal_klein_ivec_content (x,y,w) divides d /\
                        beal_klein_iform_q A (x,y,w) = &0 /\
                        beal_klein_iform_h A (x,y,w) * d pow 2 =
                        z * g pow 3 /\
                        beal_klein_iform_t9 A (x,y,w) * d pow 6 =
                        &9 * v * g pow 8
                        ==> F`,
  ACCEPT_TAC(beal_ks2_search()));;

(* the tables of lemmas are not needed any more *)

let () =
  Hashtbl.reset beal_ks2_slices;
  Hashtbl.iter (fun _ (mm:beal_ks2_mm) ->
    Array.fill mm.m2lem 0 (Array.length mm.m2lem) beal_ks_dummy)
    beal_ks2_mms;
  Array.iteri (fun i a -> if i > 0 then
    (Array.fill beal_ks2_enter.(i) 0 (Array.length a) beal_ks_dummy;
     Array.fill beal_ks2_carry.(i) 0 (Array.length a) beal_ks_dummy;
     Array.fill beal_ks2_klem.(i) 0 (Array.length a) beal_ks_dummy;
     Array.fill beal_ks2_path.(i) 0 (Array.length a) beal_ks_nil))
    beal_ks2_path;
  Hashtbl.iter (fun _ (k:beal_ks2_km) ->
    Array.iter (fun r -> Array.iteri (fun i a -> if i > 0 then
      Array.fill a 0 (Array.length a) beal_ks_dummy) r) k.k2res;
    Array.iteri (fun i _ -> k.k2gkill.(i) <- [||]) k.k2gkill)
    beal_ks2_kms;;
