(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,k), k >= 11: the congruence conditions  *)
(* on a solution t of F(t) = T = |z|^m (z the discriminant, H(t) invertible  *)
(* modulo z).                                                                *)
(*                                                                           *)
(* - BEAL_MORDELL_DET_CONGRUENCE: for a witness p and a common divisor n of  *)
(*   F(t) and F(p), n divides 3 (k H(p))^m det(p,t), where k is 1 when       *)
(*   3 divides det(p,t) and 3 otherwise (from the bracket identity: modulo   *)
(*   n the two vectors have the same direction, up to H(p) and 3).           *)
(* - BEAL_MORDELL_CONTENT: the Hessian coefficients A, B, C of a case have   *)
(*   no common divisor.                                                      *)
(* - beal_mordell_line t r: r represents t modulo 3 up to sign;              *)
(*   BEAL_MORDELL_LINES: one of (1,0), (0,1), (1,1), (1,-1) does;            *)
(*   BEAL_MORDELL_LINE_MOD9: then F(t) = +-F(r) modulo 9;                    *)
(*   BEAL_MORDELL_MOD3: and 3 does not divide H(r) when 3 divides z;         *)
(*   BEAL_MORDELL_LINE_DET_DVD: 3 | det(p,r) gives 3 | det(p,t).             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - BEAL_MORDELL_CONTENT: the gcd is the gcd of Library/integer.ml on       *)
(*   integers (non-negative).                                                *)
(*                                                                           *)
(* The proof by inference uses BEAL_MORDELL_DET_CONGRUENCE through           *)
(* BEAL_MORDELL_CERT_DIVIDES of Beal/beal_mordell_sound.ml.                  *)
(*                                                                           *)
(* Proofs.                                                                   *)
(* - BEAL_MORDELL_CONGRUENCE_POW_CANCEL (n | D (a - b) and n | b^m give      *)
(*   n | D a^m): a - b divides a^m - b^m is taken from INT_CONG_POW          *)
(*   (a == b modulo a - b).                                                  *)
(* - BEAL_MORDELL_DET_CONGRUENCE: the algebra (cancel the unit H(t)^m,       *)
(*   bracket identity, BEAL_MORDELL_CONGRUENCE_POW_CANCEL with               *)
(*   b = z (-4 D u)) is done once for integer variables in                   *)
(*   BEAL_MORDELL_CONGRUENCE_DET_LEMMA.                                      *)
(* - BEAL_MORDELL_CONTENT: gcd(gcd(A,B),C) divides 1 by INTEGER_RULE and     *)
(*   the gcd is non-negative.                                                *)
(* - BEAL_MORDELL_LINES: each coordinate is 0, 1 or -1 modulo 3              *)
(*   (BEAL_MORDELL_CONGRUENCE_MOD3_CASES), both 0 contradicts coprimality,   *)
(*   and the eight other pairs of residues are the eight disjuncts.          *)
(* - BEAL_MORDELL_LINE_MOD9: with t = s r + 3 q (BEAL_MORDELL_LINE_REPR),    *)
(*   the witness b s^2 + 3 c s + 3 d (coefficients of the transformed        *)
(*   cubic) at s = 1 and s = -1.                                             *)
(* - 3 does not divide 1 (BEAL_MORDELL_CONGRUENCE_NOT_3_DIVIDES_1) is        *)
(*   INT_DIVIDES_ONE with numeral arithmetic; (-1)^3 = -1 is linear          *)
(*   arithmetic.                                                             *)
(*                                                                           *)
(* Lemmas: BEAL_MORDELL_COLLINEAR_DVD (det(p,t) = 0 for primitive p gives    *)
(* F(p) | F(t), as integers), BEAL_MORDELL_CONGRUENCE_POW_CANCEL,            *)
(* _DET_LEMMA, _MOD3_CASES, _NOT_3_DIVIDES_1, _HVAL_COMBO                    *)
(* (H(r s + 3 q) = H(r) s^2 + 3 (...)), _NOT3.                               *)
(*                                                                           *)
(* Needs: Beal/beal_mordell_cubic.ml, Beal/beal_mordell_equations.ml.        *)
(* Priority: num; integers annotated.                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 21 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_mordell_cubic.ml";;
needs "Beal/beal_mordell_equations.ml";;

prioritize_real();;
prioritize_num();;

(* A Bezout relation x p1 + y p2 = 1 and det(p,t) = 0 give t = e p with      *)
(* e = x t1 + y t2, and F(e p) = e^3 F(p).                                   *)

let BEAL_MORDELL_COLLINEAR_DVD = prove
 (`!f p t.
        coprime(FST p,SND p) /\ beal_mordell_det p t = &0
        ==> beal_mordell_fval f p divides beal_mordell_fval f t`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`; `B:int`; `p1:int`; `p2:int`;
    `t1:int`; `t2:int`] THEN
  REWRITE_TAC[beal_mordell_det; beal_mordell_fval; int_coprime] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `y:int`)) ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?e:int. t1 = e * p1 /\ t2 = e * p2`
   (X_CHOOSE_THEN `e:int` (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC))
  THENL
   [EXISTS_TAC `x * t1 + y * t2:int` THEN
    CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING;
    REWRITE_TAC[int_divides] THEN EXISTS_TAC `(e:int) pow 3` THEN
    CONV_TAC INT_RING]);;

let BEAL_MORDELL_CONGRUENCE_POW_CANCEL = prove
 (`!m (D:int) n a b.
        n divides D * (a - b) /\ n divides b pow m
        ==> n divides D * a pow m`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`a - b:int`; `m:num`; `a:int`; `b:int`] INT_CONG_POW) THEN
  ANTS_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  SPEC_TAC(`(a:int) pow m`,`x:int`) THEN
  SPEC_TAC(`(b:int) pow m`,`y:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* The algebra of BEAL_MORDELL_DET_CONGRUENCE for integer variables: ft, fp, *)
(* gt, gp, ht, hp stand for F, G, H at t and p, z for the discriminant, D    *)
(* for det(p,t), and k D = 3 u.                                              *)

let BEAL_MORDELL_CONGRUENCE_DET_LEMMA = prove
 (`!m (n:int) k u D ft fp gt gp ht hp z.
        n divides ft /\ n divides fp /\ k * D = &3 * u /\
        n divides z pow m /\ coprime(ht,z) /\
        ft * gp - fp * gt = D * (&3 * hp * ht + &4 * z * D pow 2)
        ==> n divides &3 * (k * hp) pow m * D`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `coprime(n:int,ht pow m)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`m:num`; `ht:int`; `z:int`] INT_COPRIME_POW_IMP) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(n:int) divides z pow m` THEN
    SPEC_TAC(`(z:int) pow m`,`zz:int`) THEN
    SPEC_TAC(`(ht:int) pow m`,`hh:int`) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`m:num`; `&3 * D:int`; `n:int`; `k * hp * ht:int`;
    `z * (-- &4 * D * u):int`] BEAL_MORDELL_CONGRUENCE_POW_CANCEL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `(&3 * D) * (k * hp * ht - z * (-- &4 * D * u)):int =
        k * (ft * gp - fp * gt)`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `k * D:int = &3 * u` THEN
        CONV_TAC INT_RING;
        UNDISCH_TAC `(n:int) divides ft` THEN
        UNDISCH_TAC `(n:int) divides fp` THEN
        CONV_TAC INTEGER_RULE];
      REWRITE_TAC[INT_POW_MUL] THEN
      UNDISCH_TAC `(n:int) divides z pow m` THEN
      SPEC_TAC(`(z:int) pow m`,`zz:int`) THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  REWRITE_TAC[INT_POW_MUL] THEN
  UNDISCH_TAC `coprime(n:int,ht pow m)` THEN
  SPEC_TAC(`(ht:int) pow m`,`hh:int`) THEN
  SPEC_TAC(`(hp:int) pow m`,`hq:int`) THEN
  SPEC_TAC(`(k:int) pow m`,`kk:int`) THEN
  CONV_TAC INTEGER_RULE);;

let BEAL_MORDELL_DET_CONGRUENCE = prove
 (`!f m t p (n:int) (k:int).
        beal_mordell_case f m t /\
        n divides beal_mordell_fval f t /\
        n divides beal_mordell_fval f p /\
        &3 divides k * beal_mordell_det p t
        ==> n divides
            &3 * (k * beal_mordell_hval f p) pow m * beal_mordell_det p t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_MORDELL_CASE_ALT] THEN STRIP_TAC THEN
  UNDISCH_TAC `&3 divides k * beal_mordell_det p t` THEN
  GEN_REWRITE_TAC LAND_CONV [int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `u:int`) THEN
  MATCH_MP_TAC BEAL_MORDELL_CONGRUENCE_DET_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`u:int`; `beal_mordell_fval f t`; `beal_mordell_fval f p`;
    `beal_mordell_gval f t`; `beal_mordell_gval f p`;
    `beal_mordell_hval f t`; `beal_mordell_disc f`] THEN
  ASM_SMT_TAC[BEAL_MORDELL_BRACKET; INT_ABS_POW; INT_DIVIDES_RABS]);;

let BEAL_MORDELL_CONTENT = prove
 (`!a b c d B m t.
        beal_mordell_case (a,b,c,d,B) m t
        ==> gcd(gcd(beal_mordell_hess_a (a,b,c,d,B),B),
                beal_mordell_hess_c (a,b,c,d,B)) = &1`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`; `B:int`; `m:num`;
    `t1:int`; `t2:int`] THEN
  REWRITE_TAC[beal_mordell_case] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `coprime(beal_mordell_hval (a,b,c,d,B) (t1,t2),
            beal_mordell_disc (a,b,c,d,B))` THEN
  REWRITE_TAC[beal_mordell_hval; beal_mordell_hdot; beal_mordell_disc] THEN
  SPEC_TAC(`beal_mordell_hess_a (a,b,c,d,B)`,`A:int`) THEN
  SPEC_TAC(`beal_mordell_hess_c (a,b,c,d,B)`,`C:int`) THEN
  REPEAT GEN_TAC THEN
  SIMP_TAC[GSYM INT_DIVIDES_ONE_POS; INT_GCD_POS] THEN
  CONV_TAC INTEGER_RULE);;

(* r represents t modulo 3 up to sign *)

let beal_mordell_line = new_definition
 `beal_mordell_line (t1:int,t2:int) (r1:int,r2:int) <=>
        (&3 divides t1 - r1 /\ &3 divides t2 - r2) \/
        (&3 divides t1 + r1 /\ &3 divides t2 + r2)`;;

(* The residues modulo 3, and 3 is not a unit *)

let BEAL_MORDELL_CONGRUENCE_MOD3_CASES = prove
 (`!x:int. &3 divides x \/ &3 divides x - &1 \/ &3 divides x + &1`,
  GEN_TAC THEN REWRITE_TAC[int_divides] THEN
  MP_TAC(SPECL [`x:int`; `&3:int`] INT_DIVISION) THEN
  CONV_TAC INT_REDUCE_CONV THEN STRIP_TAC THEN
  SUBGOAL_THEN `x rem &3 = &0 \/ x rem &3 = &1 \/ x rem &3 = &2`
  STRIP_ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC;
    DISJ1_TAC THEN EXISTS_TAC `x div &3` THEN ASM_INT_ARITH_TAC;
    ASM_SMT_TAC[];
    DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC `x div &3 + &1` THEN
    ASM_INT_ARITH_TAC]);;

let BEAL_MORDELL_CONGRUENCE_NOT_3_DIVIDES_1 = prove
 (`~((&3:int) divides &1)`,
  REWRITE_TAC[INT_DIVIDES_ONE] THEN CONV_TAC INT_REDUCE_CONV);;

let BEAL_MORDELL_LINES = prove
 (`!f m t.
        beal_mordell_case f m t
        ==> beal_mordell_line t (&1,&0) \/ beal_mordell_line t (&0,&1) \/
            beal_mordell_line t (&1,&1) \/ beal_mordell_line t (&1,-- &1)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`t1:int`; `t2:int`] THEN
  REWRITE_TAC[beal_mordell_case; beal_mordell_line] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((&3:int) divides t1 /\ &3 divides t2)` MP_TAC THENL
   [DISCH_TAC THEN
    MP_TAC BEAL_MORDELL_CONGRUENCE_NOT_3_DIVIDES_1 THEN REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN UNDISCH_TAC `coprime(t1:int,t2)` THEN
    SPEC_TAC(`&3:int`,`n:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_MORDELL_CONGRUENCE_MOD3_CASES]);;

let BEAL_MORDELL_LINE_REPR = prove
 (`!t r. beal_mordell_line t r
         ==> ?s q. (s = &1 \/ s = -- &1) /\
                   t = beal_mordell_combo r q (s,&3)`,
  REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; beal_mordell_line;
              beal_mordell_combo; PAIR_EQ; int_divides] THEN
  MAP_EVERY X_GEN_TAC [`t1:int`; `t2:int`; `r1:int`; `r2:int`] THEN
  DISCH_THEN(DISJ_CASES_THEN (CONJUNCTS_THEN2
    (X_CHOOSE_TAC `x:int`) (X_CHOOSE_TAC `y:int`))) THENL
   [MAP_EVERY EXISTS_TAC [`&1:int`; `x:int`; `y:int`] THEN
    REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`-- &1:int`; `x:int`; `y:int`] THEN
    REWRITE_TAC[] THEN ASM_INT_ARITH_TAC]);;

let BEAL_MORDELL_LINE_DET_DVD = prove
 (`!t r p.
        beal_mordell_line t r /\ &3 divides beal_mordell_det p r
        ==> &3 divides beal_mordell_det p t`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_mordell_line; beal_mordell_det] THEN
  SPEC_TAC(`&3:int`,`n:int`) THEN CONV_TAC INTEGER_RULE);;

(* With t = s r + 3 q and g the cubic transformed by the columns r, q,       *)
(* F(t) = g(s,3) = F(r) s^3 + 9 (b s^2 + 3 c s + 3 d), with b, c, d the      *)
(* coefficients of g.                                                        *)

let BEAL_MORDELL_LINE_MOD9 = prove
 (`!f t r.
        beal_mordell_line t r
        ==> (beal_mordell_fval f t == beal_mordell_fval f r) (mod &9) \/
            (beal_mordell_fval f t == --(beal_mordell_fval f r)) (mod &9)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_MORDELL_LINE_REPR) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  REWRITE_TAC[GSYM BEAL_MORDELL_TRANS_F; beal_mordell_trans;
    beal_mordell_fval] THEN
  SPEC_TAC(`beal_mordell_fval f q`,`d':int`) THEN
  SPEC_TAC(`beal_mordell_det (beal_mordell_adj f q) r`,`c':int`) THEN
  SPEC_TAC(`beal_mordell_det (beal_mordell_adj f r) q`,`b':int`) THEN
  SPEC_TAC(`beal_mordell_fval f r`,`a':int`) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THENL
   [DISJ1_TAC THEN EXISTS_TAC `b' + &3 * c' + &3 * d':int` THEN
    INT_ARITH_TAC;
    DISJ2_TAC THEN EXISTS_TAC `b' - &3 * c' + &3 * d':int` THEN
    INT_ARITH_TAC]);;

(* The Hessian on a line: H(r s + 3 q) = H(r) s^2 + 3 (2 h(r,q) s + 3 H(q))  *)

let BEAL_MORDELL_CONGRUENCE_HVAL_COMBO = prove
 (`!f r q s.
        beal_mordell_hval f (beal_mordell_combo r q (s,&3)) =
        beal_mordell_hval f r * s pow 2 +
        &3 * (&2 * beal_mordell_hdot f r q * s + &3 * beal_mordell_hval f q)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  ASM_SMT_TAC[beal_mordell_hval; beal_mordell_combo; beal_mordell_hdot]);;

let BEAL_MORDELL_CONGRUENCE_NOT3 = prove
 (`!(h:int) z x y.
        coprime(h * x + &3 * y,z) /\ &3 divides z ==> ~(&3 divides h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC BEAL_MORDELL_CONGRUENCE_NOT_3_DIVIDES_1 THEN REWRITE_TAC[] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  SPEC_TAC(`&3:int`,`n:int`) THEN CONV_TAC INTEGER_RULE);;

let BEAL_MORDELL_MOD3 = prove
 (`!f m t r.
        beal_mordell_case f m t /\ beal_mordell_line t r /\
        &3 divides beal_mordell_disc f
        ==> ~(&3 divides beal_mordell_hval f r)`,
  ASM_SMT_TAC[BEAL_MORDELL_CASE_ALT; BEAL_MORDELL_LINE_REPR;
    BEAL_MORDELL_CONGRUENCE_NOT3;
    BEAL_MORDELL_CONGRUENCE_HVAL_COMBO]);;
