(* ========================================================================= *)
(* Fermat-Catalan from the abc conjecture.                                   *)
(*                                                                           *)
(* - ABC_APP_INV_SUM_41_42 (without abc): if 1/p + 1/q + 1/r < 1 for         *)
(*   positive integers p, q, r, then 1/p + 1/q + 1/r <= 41/42 (attained at   *)
(*   (2,3,7)).                                                               *)
(* - ABC_APP_FERMAT_CATALAN: x^p + y^q = z^r has only finitely many          *)
(*   solutions (x,y,z,p,q,r) with x, y >= 2 coprime and                      *)
(*   1/p + 1/q + 1/r < 1, all exponents at once.                             *)
(* Literature: A. Granville and T. J. Tucker, Notices AMS 49 (2002),         *)
(* section 3; H. Darmon and A. Granville, Bull. LMS 27 (1995).               *)
(*                                                                           *)
(* Proof: with e = 1/84 the abc constant C gives, for the largest term H     *)
(* of a coprime relation among x^p, y^q, z^r, the bound rad <= x y z <=      *)
(* H^(1/p + 1/q + 1/r) <= H^(41/42), so H < C H^(3485/3528) and              *)
(* H <= C^(3528/43) (ABC_APP_BOUND).                                         *)
(* - Auxiliary lemmas: ABC_APP_INV_MONO, ABC_APP_INV_CASES, ABC_APP_INV_PAIR *)
(*   (finite case analysis for the 41/42 bound), ABC_APP_FC_ROOT (x <=       *)
(*   N^(1/p) when x^p <= N), ABC_APP_FC_RAD3, ABC_APP_FC_LE_EXP,             *)
(*   ABC_APP_FC_EXP_BOUND, ABC_APP_FC_CORE and ABC_APP_FC_BOUND: the bound   *)
(*   for every relation x^p + y^q = z^r, y^q + z^r = x^p or                  *)
(*   x^p + z^r = y^q with coprime positive x, y (also used for the signed    *)
(*   equation of Extras/abc_app_curves.ml).                                  *)
(* - ABC_APP_FERMAT_CATALAN and ABC_APP_FC_BOUND are stated without the      *)
(*   antecedent abc_conjecture (it is the theorem ABC_RATIONAL_REDUCTION,    *)
(*   cited in ABC/abc_app_lib.ml).                                           *)
(* Priority: real (the statements compare real numbers).                     *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_app_lib.ml";;
needs "Extras/abc_app_restored.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The bound 41/42.                                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_INV_MONO = prove
 (`!m n:num. ~(m = 0) /\ m <= n ==> inv(&n) <= inv(&m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC);;

let ABC_APP_INV_CASES = prove
 (`!p:num. ~(p = 0)
           ==> inv(&p) = &1 \/ inv(&p) = &1 / &2 \/
               &0 <= inv(&p) /\ inv(&p) <= &1 / &3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p = 1 \/ p = 2 \/ 3 <= p` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    REPEAT DISJ2_TAC THEN REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN
    TRANS_TAC REAL_LE_TRANS `inv(&3)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABC_APP_INV_MONO THEN ASM_ARITH_TAC;
      CONV_TAC REAL_RAT_REDUCE_CONV]]);;

let ABC_APP_INV_PAIR = prove
 (`!p q:num. ~(p = 0) /\ ~(q = 0)
             ==> inv(&p) + inv(&q) <= &5 / &6 \/ &1 <= inv(&p) + inv(&q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p:num` ABC_APP_INV_CASES) THEN
  MP_TAC(SPEC `q:num` ABC_APP_INV_CASES) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let ABC_APP_INV_SUM_41_42 = prove
 (`!p q r. ~(p = 0) /\ ~(q = 0) /\ ~(r = 0) /\
          inv(&p) + inv(&q) + inv(&r) < &1
          ==> inv(&p) + inv(&q) + inv(&r) <= &41 / &42`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `!n:num. 7 <= n ==> &0 <= inv(&n) /\ inv(&n) <= &1 / &7`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN
    TRANS_TAC REAL_LE_TRANS `inv(&7)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABC_APP_INV_MONO THEN ASM_ARITH_TAC;
      CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  ASM_CASES_TAC `7 <= r` THENL
   [MP_TAC(SPECL [`p:num`; `q:num`] ABC_APP_INV_PAIR) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r:num`) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `inv(&p) + inv(&q) + inv(&r) < &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `7 <= q` THENL
   [MP_TAC(SPECL [`p:num`; `r:num`] ABC_APP_INV_PAIR) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `inv(&p) + inv(&q) + inv(&r) < &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `7 <= p` THENL
   [MP_TAC(SPECL [`q:num`; `r:num`] ABC_APP_INV_PAIR) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `inv(&p) + inv(&q) + inv(&r) < &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `inv(&p) + inv(&q) + inv(&r) < &1` THEN
  SUBGOAL_THEN
   `(p = 1 \/ p = 2 \/ p = 3 \/ p = 4 \/ p = 5 \/ p = 6) /\
    (q = 1 \/ q = 2 \/ q = 3 \/ q = 4 \/ q = 5 \/ q = 6) /\
    (r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6)`
  MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT(POP_ASSUM(K ALL_TAC)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(REAL_RAT_REDUCE_CONV THENC REWRITE_CONV[]));;

(* ------------------------------------------------------------------------- *)
(* Elementary bounds.                                                        *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_FC_ROOT = prove
 (`!x p N:num. ~(p = 0) /\ x EXP p <= N ==> &x <= &N rpow inv(&p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&x = (&x pow p) rpow inv(&p)` SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[GSYM RPOW_POW] THEN
    SIMP_TAC[RPOW_RPOW; REAL_POS] THEN
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_OF_NUM_EQ] THEN
    REWRITE_TAC[RPOW_POW; REAL_POW_1];
    MATCH_MP_TAC RPOW_LE2 THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_POS; REAL_OF_NUM_LE;
                    REAL_LE_INV_EQ]]);;

let ABC_APP_FC_RAD3 = prove
 (`!x y z p q r:num.
        ~(x = 0) /\ ~(y = 0) /\ ~(z = 0) /\
        ~(p = 0) /\ ~(q = 0) /\ ~(r = 0)
        ==> abc_radical(x EXP p * y EXP q * z EXP r) <= x * y * z`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS
   `abc_radical(x EXP p) * abc_radical(y EXP q * z EXP r)` THEN
  REWRITE_TAC[ABC_APP_RADICAL_MUL_LE] THEN
  TRANS_TAC LE_TRANS
   `abc_radical(x EXP p) * abc_radical(y EXP q) * abc_radical(z EXP r)` THEN
  REWRITE_TAC[LE_MULT_LCANCEL; ABC_APP_RADICAL_MUL_LE] THEN
  ASM_SIMP_TAC[ABC_APP_RADICAL_POW] THEN
  MATCH_MP_TAC LE_MULT2 THEN ASM_SIMP_TAC[ABC_APP_RADICAL_LE] THEN
  MATCH_MP_TAC LE_MULT2 THEN ASM_SIMP_TAC[ABC_APP_RADICAL_LE]);;

let ABC_APP_FC_LE_EXP = prove
 (`!x p:num. ~(x = 0) /\ ~(p = 0) ==> x <= x EXP p`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
  ASM_REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC);;

let ABC_APP_FC_EXP_BOUND = prove
 (`!x p M:num. 2 <= x /\ ~(p = 0) /\ x EXP p <= M ==> x <= M /\ p <= M`,
  REPEAT STRIP_TAC THENL
   [TRANS_TAC LE_TRANS `x EXP p` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ABC_APP_FC_LE_EXP THEN ASM_ARITH_TAC;
    TRANS_TAC LE_TRANS `2 EXP p` THEN CONJ_TAC THENL
     [MESON_TAC[LT_POW2_REFL; LT_IMP_LE];
      TRANS_TAC LE_TRANS `x EXP p` THEN ASM_REWRITE_TAC[EXP_MONO_LE]]]);;

(* ------------------------------------------------------------------------- *)
(* The abc bound for the largest term.                                       *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_FC_CORE = prove
 (`!C M:num.
        &0 < C /\ C rpow (&3528 / &43) <= &M /\
        (!a b c:num. 0 < a /\ 0 < b /\ a + b = c /\ coprime(a,b)
                     ==> &c < C * &(abc_radical(a * b * c)) rpow
                                  (&1 + &1 / &84))
        ==> !a b c x y z p q r:num.
              0 < a /\ 0 < b /\ a + b = c /\ coprime(a,b) /\
              ~(x = 0) /\ ~(y = 0) /\ ~(z = 0) /\
              ~(p = 0) /\ ~(q = 0) /\ ~(r = 0) /\
              inv(&p) + inv(&q) + inv(&r) < &1 /\
              a * b * c = x EXP p * y EXP q * z EXP r /\
              x EXP p <= c /\ y EXP q <= c /\ z EXP r <= c
              ==> c <= M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:num`; `b:num`; `c:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ASSUME `a * b * c = x EXP p * y EXP q * z EXP r`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= &c` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &c` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&(abc_radical(x EXP p * y EXP q * z EXP r)) <= &c rpow (&41 / &42)`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&x * &y * &z` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
      MATCH_MP_TAC ABC_APP_FC_RAD3 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&c rpow (inv(&p) + inv(&q) + inv(&r))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RPOW_ADD] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_POS; REAL_LE_MUL; ABC_APP_FC_ROOT] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_POS; ABC_APP_FC_ROOT];
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC ABC_APP_INV_SUM_41_42 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(abc_radical(x EXP p * y EXP q * z EXP r)) rpow (&1 + &1 / &84) <=
    &c rpow (&3485 / &3528)`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&c rpow (&41 / &42)) rpow (&1 + &1 / &84)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_LE2 THEN ASM_REWRITE_TAC[REAL_POS] THEN
      REAL_ARITH_TAC;
      ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_LE_REFL]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&c:real`; `C:real`; `&3485 / &3528`] ABC_APP_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN
    TRANS_TAC REAL_LTE_TRANS
     `C * &(abc_radical(x EXP p * y EXP q * z EXP r)) rpow
          (&1 + &1 / &84)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  TRANS_TAC REAL_LE_TRANS `C rpow (&3528 / &43)` THEN ASM_REWRITE_TAC[]);;

let ABC_APP_FC_BOUND = prove
 (`?M. !x y z p q r:num.
         0 < x /\ 0 < y /\ 0 < z /\
         ~(p = 0) /\ ~(q = 0) /\ ~(r = 0) /\
         inv(&p) + inv(&q) + inv(&r) < &1 /\ coprime(x,y) /\
         (x EXP p + y EXP q = z EXP r \/
          y EXP q + z EXP r = x EXP p \/
          x EXP p + z EXP r = y EXP q)
         ==> x EXP p <= M /\ y EXP q <= M /\ z EXP r <= M`,
  MP_TAC(SPEC `&1 / &84` ABC_APP_COPRIME) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  X_CHOOSE_TAC `M:num` (SPEC `C rpow (&3528 / &43)` REAL_ARCH_SIMPLE) THEN
  EXISTS_TAC `M:num` THEN
  MP_TAC(SPECL [`C:real`; `M:num`] ABC_APP_FC_CORE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `0 < x EXP p /\ 0 < y EXP q /\ 0 < z EXP r`
   STRIP_ASSUME_TAC THENL
    [ASM_REWRITE_TAC[LT_NZ; EXP_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `coprime(x EXP p,y EXP q)` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[COPRIME_LEXP; COPRIME_REXP]; ALL_TAC] THEN
   SUBGOAL_THEN `~(x = 0) /\ ~(y = 0) /\ ~(z = 0)` STRIP_ASSUME_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC]) THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`x EXP p`; `y EXP q`; `z EXP r`; `x:num`; `y:num`; `z:num`;
      `p:num`; `q:num`; `r:num`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`y EXP q`; `z EXP r`; `x EXP p`; `x:num`; `y:num`; `z:num`;
      `p:num`; `q:num`; `r:num`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `coprime(x EXP p,y EXP q)` THEN
        UNDISCH_TAC `y EXP q + z EXP r = x EXP p` THEN
        CONV_TAC NUMBER_RULE;
        REWRITE_TAC[MULT_AC];
        ASM_ARITH_TAC; ASM_ARITH_TAC; ASM_ARITH_TAC];
      ASM_ARITH_TAC];
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`x EXP p`; `z EXP r`; `y EXP q`; `x:num`; `y:num`; `z:num`;
      `p:num`; `q:num`; `r:num`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `coprime(x EXP p,y EXP q)` THEN
        UNDISCH_TAC `x EXP p + z EXP r = y EXP q` THEN
        CONV_TAC NUMBER_RULE;
        REWRITE_TAC[MULT_AC];
        ASM_ARITH_TAC; ASM_ARITH_TAC; ASM_ARITH_TAC];
      ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Fermat-Catalan.                                                           *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_FERMAT_CATALAN = prove
 (`FINITE {(x,y,z,p,q,r) | x,y,z,p,q,r |
          2 <= x /\ 2 <= y /\ coprime(x,y) /\
          ~(p = 0) /\ ~(q = 0) /\ ~(r = 0) /\
          inv(&p) + inv(&q) + inv(&r) < &1 /\
          x EXP p + y EXP q = z EXP r}`,
  X_CHOOSE_TAC `M:num` ABC_APP_FC_BOUND THEN
  MATCH_MP_TAC ABC_APP_FINITE_BOX6 THEN EXISTS_TAC `M:num` THEN
  REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC
   [`x0:num`; `y0:num`; `z0:num`; `p0:num`; `q0:num`; `r0:num`] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num` (X_CHOOSE_THEN `y:num`
   (X_CHOOSE_THEN `z:num` (X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `q:num`
   (X_CHOOSE_THEN `r:num` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC)))))))) THEN
  SUBGOAL_THEN `2 <= x EXP p /\ 2 <= y EXP q` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [TRANS_TAC LE_TRANS `x:num`; TRANS_TAC LE_TRANS `y:num`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ABC_APP_FC_LE_EXP THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= z` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 <= z <=> ~(z = 0) /\ ~(z = 1)`] THEN
    CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `x EXP p + y EXP q = z EXP r` THEN
    ASM_REWRITE_TAC[EXP_ZERO; EXP_ONE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`x:num`; `y:num`; `z:num`; `p:num`; `q:num`; `r:num`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`x:num`; `p:num`; `M:num`] ABC_APP_FC_EXP_BOUND) THEN
  MP_TAC(SPECL [`y:num`; `q:num`; `M:num`] ABC_APP_FC_EXP_BOUND) THEN
  MP_TAC(SPECL [`z:num`; `r:num`; `M:num`] ABC_APP_FC_EXP_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

prioritize_real();;
prioritize_num();;
