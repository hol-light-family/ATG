(* ========================================================================= *)
(* COMPUTATION support (no computation here; loads in seconds).              *)
(*                                                                           *)
(* Beal's conjecture, signature (3,4,k), k >= 11: lemmas for the proof by    *)
(* inference of the exclusion, part b: witness vectors and the archimedean   *)
(* inequalities of a chain.                                                  *)
(*                                                                           *)
(* - divisibility and coprimality of literals from products (..._DIV_MUL,    *)
(*   _COP_BEZ, _COP_VIA, _COP3, _COPD3);                                     *)
(* - values of F and H at a vector with shared squares (..._FVAL2, _HVAL2,   *)
(*   _HDOT), the power T = |disc|^m (..._TPOW, _IPOW, _POW_STEP);            *)
(* - a witness: a divisor M of det(p,t) from BEAL_MORDELL_CERT_DIVIDES with  *)
(*   the power of 3 split off (..._WIT_DIV and its cases _WIT_N3, _WIT_T3A,  *)
(*   _WIT_T3B, _WIT_T1A, _WIT_T1B), det(p,t) <> 0 from the primitivity of p  *)
(*   (..._NONZERO) or, without it, from F(p)/T not being a cube              *)
(*   (..._COLLINEAR, _NONZERO_CUBE, _NONCUBE_7, _9, _13, _19);               *)
(* - the radial and angular inequalities from bounds of the quantities:      *)
(*   by powers of two (..._RADFACT_POS_A, _RADNEG_A, _SCORE_POS_A,           *)
(*   _SCORE_NEG_A, _ANGFACT_A) and by mantissas times powers of two with     *)
(*   cube roots (..._SCORE_POS_MP, _MN, _SCORE_NEG_MP, _MN, _MRAD, _MRADNEG, *)
(*   _MANG); the smallest relative margin of the certificates is 8.4e-5, so  *)
(*   mantissas of 20 bits decide every test;                                 *)
(* - the steps of a chain (..._BAND_POS, _BAND_NEG, _SPREAD, _END).          *)
(*                                                                           *)
(* Needs: Beal/beal_mordell_certificate_lemmas_a.ml.                         *)
(* Used in Beal/beal_mordell_certificate_tools_*.ml (the prover).            *)
(* Priority: num; integers annotated.                                        *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_mordell_cubic.ml";;
needs "Beal/beal_mordell_equations.ml";;
needs "Beal/beal_mordell_key.ml";;
needs "Beal/beal_mordell_sound.ml";;
needs "Beal/beal_mordell_certificate_lemmas_a.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Divisibility and coprimality of literals from product identities.         *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_DIV_MUL = prove
 (`!n j w:int. n * j = w ==> n divides w`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC INTEGER_RULE);;

let BEAL_MORDELL_CERTIFICATE_COP_BEZ = prove
 (`!x y u v:int. x * u + y * v = &1 ==> coprime(x,y)`,
  REWRITE_TAC[int_coprime] THEN MESON_TAC[]);;

let BEAL_MORDELL_CERTIFICATE_COP_VIA = prove
 (`!D hv n tt m.
        coprime(&D:int,hv) /\ (&D:int) pow m = tt /\ n divides tt
        ==> coprime(n,hv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(n:int) divides tt` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`&D:int`; `hv:int`; `m:num`] INT_COPRIME_LPOW) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`(&D:int) pow m`,`w:int`) THEN CONV_TAC INTEGER_RULE);;

let BEAL_MORDELL_CERTIFICATE_COP3 = prove
 (`(!M q:int. M = &3 * q + &1 ==> coprime(M,&3)) /\
   (!M q:int. M = &3 * q + &2 ==> coprime(M,&3))`,
  REWRITE_TAC[int_coprime] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN SUBST1_TAC THENL
   [MAP_EVERY EXISTS_TAC [`&1:int`; `--q:int`];
    MAP_EVERY EXISTS_TAC [`&2:int`; `--(&2 * q + &1):int`]] THEN
  INT_ARITH_TAC);;

let BEAL_MORDELL_CERTIFICATE_COPD3 = prove
 (`!D dq dr. D = 3 * dq + dr /\ (dr = 1 \/ dr = 2)
             ==> coprime(&D:int,&3)`,
  ASM_SMT_TAC[INT_OF_NUM_MUL; BEAL_MORDELL_CERTIFICATE_COP3]);;

(* ------------------------------------------------------------------------- *)
(* The values of the form and of its Hessian at a vector, in Horner form.    *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_FVAL2 = prove
 (`!a b c d B x y b3 c3 x2 y2.
        &3 * b = b3 /\ &3 * c = c3 /\ x * x = x2 /\ y * y = y2
        ==> beal_mordell_fval (a,b,c,d,B) (x,y) =
            x2 * (a * x + b3 * y) + y2 * (c3 * x + d * y)`,
  ASM_SMT_TAC[beal_mordell_fval]);;

let BEAL_MORDELL_CERTIFICATE_HVAL2 = prove
 (`!a b c d B x y A C AB CB x2 y2 s2.
        b * b - a * c = A /\ c * c - b * d = C /\
        A - B = AB /\ C - B = CB /\
        x * x = x2 /\ y * y = y2 /\ (x + y) * (x + y) = s2
        ==> beal_mordell_hval (a,b,c,d,B) (x,y) =
            AB * x2 + B * s2 + CB * y2`,
  ASM_SMT_TAC[beal_mordell_hval; beal_mordell_hdot; beal_mordell_hess_a;
    beal_mordell_hess_c]);;

let BEAL_MORDELL_CERTIFICATE_HDOT = prove
 (`!a b c d B p1 p2 q1 q2 A C.
        b * b - a * c = A /\ c * c - b * d = C
        ==> beal_mordell_hdot (a,b,c,d,B) (p1,p2) (q1,q2) =
            (A * p1 + B * p2) * q1 + (B * p1 + C * p2) * q2`,
  ASM_SMT_TAC[beal_mordell_hdot; beal_mordell_hess_a; beal_mordell_hess_c]);;

let BEAL_MORDELL_CERTIFICATE_TPOW = prove
 (`!f D m tn.
        abs(beal_mordell_disc f) = &D /\ D EXP m = tn
        ==> abs(beal_mordell_disc f) pow m = &tn`,
  ASM_SMT_TAC[INT_OF_NUM_POW]);;

(* ------------------------------------------------------------------------- *)
(* A witness vector: a divisor of det(p,t), and det(p,t) <> 0.               *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_WIT_DIV = prove
 (`!f m t x y k n g M e fv hv tt.
        beal_mordell_case f m t /\
        beal_mordell_fval f (x,y) = fv /\ beal_mordell_hval f (x,y) = hv /\
        abs(beal_mordell_disc f) pow m = tt /\
        &3 divides k * beal_mordell_det (x,y) t /\
        n divides tt /\ n divides fv /\ coprime(n,hv) /\
        n = g * M /\ &3 * k pow m = g * e /\ coprime(M,e)
        ==> M divides beal_mordell_det (x,y) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(g:int = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_DIVIDES_ZERO; INT_POW_EQ_0;
     BEAL_MORDELL_CASE_ALT];
    ALL_TAC] THEN
  UNDISCH_TAC `n:int = g * M` THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`f:int#int#int#int#int`; `m:num`; `t:int#int`;
                `(x:int,y:int)`; `k:int`; `g * M:int`]
    BEAL_MORDELL_CERT_DIVIDES) THEN
  ASM_REWRITE_TAC[INT_MUL_ASSOC] THEN
  UNDISCH_TAC `coprime(M:int,e)` THEN UNDISCH_TAC `~(g:int = &0)` THEN
  SPEC_TAC(`beal_mordell_det (x,y) t`,`dd:int`) THEN
  CONV_TAC INTEGER_RULE);;

let BEAL_MORDELL_CERTIFICATE_NONZERO = prove
 (`!f m t x y fv tt.
        beal_mordell_case f m t /\
        beal_mordell_fval f (x,y) = fv /\
        abs(beal_mordell_disc f) pow m = tt /\
        coprime(x,y) /\ ~(abs fv = tt)
        ==> ~(beal_mordell_det (x,y) t = &0)`,
  ASM_SMT_TAC[BEAL_MORDELL_CERT_NONZERO]);;

(* Discriminant prime to 3: the divisor itself *)

let BEAL_MORDELL_CERTIFICATE_WIT_N3 = prove
 (`!f m t x y D n fv hv tt.
        beal_mordell_case f m t /\
        beal_mordell_fval f (x,y) = fv /\ beal_mordell_hval f (x,y) = hv /\
        abs(beal_mordell_disc f) = &D /\
        abs(beal_mordell_disc f) pow m = tt /\
        coprime(&D:int,&3) /\
        n divides tt /\ n divides fv /\ coprime(n,hv)
        ==> n divides beal_mordell_det (x,y) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_WIT_DIV THEN
  MAP_EVERY EXISTS_TAC
   [`f:int#int#int#int#int`; `m:num`; `&3:int`; `n:int`; `&1:int`;
    `(&3:int) pow (SUC m)`; `fv:int`; `hv:int`; `tt:int`] THEN
  ASM_REWRITE_TAC[INT_MUL_LID; INT_POW] THEN CONJ_TAC THENL
   [SPEC_TAC(`&3:int`,`q:int`) THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `coprime((&D:int) pow m,&3 * &3 pow m)` MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM(CONJUNCT2 INT_POW); INT_COPRIME_LPOW;
      INT_COPRIME_RPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:int) divides (&D:int) pow m` MP_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`(&D:int) pow m`,`w:int`) THEN
  SPEC_TAC(`&3 * (&3:int) pow m`,`e:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* Discriminant divisible by 3, no use of the line (k = 3) *)

let BEAL_MORDELL_CERTIFICATE_WIT_T3A = prove
 (`!f m t x y n g M i fv hv tt.
        beal_mordell_case f m t /\
        beal_mordell_fval f (x,y) = fv /\ beal_mordell_hval f (x,y) = hv /\
        abs(beal_mordell_disc f) pow m = tt /\
        n divides tt /\ n divides fv /\ coprime(n,hv) /\
        &3 pow i = g /\ g * M = n /\ m + 1 = i
        ==> M divides beal_mordell_det (x,y) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_WIT_DIV THEN
  MAP_EVERY EXISTS_TAC
   [`f:int#int#int#int#int`; `m:num`; `&3:int`; `n:int`; `g:int`;
    `&1:int`; `fv:int`; `hv:int`; `tt:int`] THEN
  ASM_REWRITE_TAC[INT_COPRIME_1; INT_MUL_RID] THEN
  UNDISCH_TAC `(&3:int) pow i = g` THEN UNDISCH_TAC `m + 1 = i` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM ADD1; INT_POW] THEN
  SPEC_TAC(`&3:int`,`q:int`) THEN CONV_TAC INTEGER_RULE);;

let BEAL_MORDELL_CERTIFICATE_WIT_T3B = prove
 (`!f m t x y n g M i fv hv tt.
        beal_mordell_case f m t /\
        beal_mordell_fval f (x,y) = fv /\ beal_mordell_hval f (x,y) = hv /\
        abs(beal_mordell_disc f) pow m = tt /\
        n divides tt /\ n divides fv /\ coprime(n,hv) /\
        &3 pow i = g /\ g * M = n /\ i <= m /\ coprime(M,&3)
        ==> M divides beal_mordell_det (x,y) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_WIT_DIV THEN
  MAP_EVERY EXISTS_TAC
   [`f:int#int#int#int#int`; `m:num`; `&3:int`; `n:int`; `g:int`;
    `(&3:int) pow (SUC(m - i))`; `fv:int`; `hv:int`; `tt:int`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SPEC_TAC(`&3:int`,`q:int`) THEN CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `(&3:int) pow i = g` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM(CONJUNCT2 INT_POW); GSYM INT_POW_ADD] THEN
    AP_TERM_TAC THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[INT_COPRIME_RPOW]]);;

(* Discriminant divisible by 3, the witness in line with r modulo 3 (k = 1) *)

let BEAL_MORDELL_CERTIFICATE_DET3 = prove
 (`!x y r1 r2 q:int.
        x * r2 - y * r1 = &3 * q
        ==> &3 divides beal_mordell_det (x,y) (r1,r2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_mordell_det] THEN
  DISCH_THEN SUBST1_TAC THEN
  SPEC_TAC(`&3:int`,`n:int`) THEN CONV_TAC INTEGER_RULE);;

let BEAL_MORDELL_CERTIFICATE_WIT_T1A = prove
 (`!f m t x y r n M fv hv tt.
        beal_mordell_case f m t /\ beal_mordell_line t r /\
        &3 divides beal_mordell_det (x,y) r /\
        beal_mordell_fval f (x,y) = fv /\ beal_mordell_hval f (x,y) = hv /\
        abs(beal_mordell_disc f) pow m = tt /\
        n divides tt /\ n divides fv /\ coprime(n,hv) /\
        &3 * M = n
        ==> M divides beal_mordell_det (x,y) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_WIT_DIV THEN
  MAP_EVERY EXISTS_TAC
   [`f:int#int#int#int#int`; `m:num`; `&1:int`; `n:int`; `&3:int`;
    `&1:int`; `fv:int`; `hv:int`; `tt:int`] THEN
  ASM_SIMP_TAC[INT_COPRIME_1; INT_MUL_LID; INT_POW_ONE;
    BEAL_MORDELL_LINE_DET_DVD]);;

let BEAL_MORDELL_CERTIFICATE_WIT_T1B = prove
 (`!f m t x y r n fv hv tt.
        beal_mordell_case f m t /\ beal_mordell_line t r /\
        &3 divides beal_mordell_det (x,y) r /\
        beal_mordell_fval f (x,y) = fv /\ beal_mordell_hval f (x,y) = hv /\
        abs(beal_mordell_disc f) pow m = tt /\
        n divides tt /\ n divides fv /\ coprime(n,hv) /\
        coprime(n,&3)
        ==> n divides beal_mordell_det (x,y) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_WIT_DIV THEN
  MAP_EVERY EXISTS_TAC
   [`f:int#int#int#int#int`; `m:num`; `&1:int`; `n:int`; `&1:int`;
    `&3:int`; `fv:int`; `hv:int`; `tt:int`] THEN
  ASM_SIMP_TAC[INT_MUL_LID; INT_POW_ONE; INT_MUL_RID;
    BEAL_MORDELL_LINE_DET_DVD]);;

(* ------------------------------------------------------------------------- *)
(* Inequalities between products from bounds of the factors.                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_PROD_LT = prove
 (`!s w x y r:int.
        s < x /\ &0 < w /\ w <= y /\ &0 < x /\ x * y <= r ==> s * w < r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x - s:int`; `w:int`] INT_LT_MUL) THEN
  MP_TAC(SPECL [`x:int`; `y - w:int`] INT_LE_MUL) THEN
  ASM_INT_ARITH_TAC);;

let BEAL_MORDELL_CERTIFICATE_PROD_LE = prove
 (`!s w x y r:int.
        s <= x /\ &0 <= w /\ w <= y /\ &0 <= x /\ x * y < r ==> s * w < r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x - s:int`; `w:int`] INT_LE_MUL) THEN
  MP_TAC(SPECL [`x:int`; `y - w:int`] INT_LE_MUL) THEN
  ASM_INT_ARITH_TAC);;

let BEAL_MORDELL_CERTIFICATE_POW2LE = prove
 (`!a b. a <= b ==> 2 EXP a <= 2 EXP b`,
  REWRITE_TAC[LE_EXP] THEN CONV_TAC NUM_REDUCE_CONV);;

let BEAL_MORDELL_CERTIFICATE_POW2_A = prove
 (`!l w. 3 * l + 1 <= w ==> 2 * (2 EXP l) EXP 3 <= 2 EXP w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 * (2 EXP l) EXP 3 = 2 EXP (l * 3 + 1)` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_ADD; EXP_MULT; EXP_1; MULT_AC];
    MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_POW2LE THEN ASM_ARITH_TAC]);;

let BEAL_MORDELL_CERTIFICATE_POW2_B = prove
 (`!dd ta w. dd + 2 * ta + 2 <= w
             ==> 4 * 2 EXP dd * (2 EXP ta) EXP 2 <= 2 EXP w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `4 * 2 EXP dd * (2 EXP ta) EXP 2 = 2 EXP (dd + ta * 2 + 2)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[EXP_ADD; EXP_MULT];
    MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_POW2LE THEN ASM_ARITH_TAC]);;

let BEAL_MORDELL_CERTIFICATE_POW2_C = prove
 (`!al w e1 ga.
        3 * al + w + 1 <= e1 + 6 * ga
        ==> 2 * (2 EXP al) EXP 3 * 2 EXP w <= 2 EXP e1 * (2 EXP ga) EXP 6`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `2 * (2 EXP al) EXP 3 * 2 EXP w = 2 EXP (al * 3 + w + 1) /\
    2 EXP e1 * (2 EXP ga) EXP 6 = 2 EXP (e1 + ga * 6)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[EXP_ADD; EXP_MULT; EXP_1; MULT_AC];
    MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_POW2LE THEN ASM_ARITH_TAC]);;

let BEAL_MORDELL_CERTIFICATE_POW2_D = prove
 (`!be w e2 ga.
        2 * be + w + 2 <= e2 + 6 * ga
        ==> 4 * (2 EXP be) EXP 2 * 2 EXP w <= 2 EXP e2 * (2 EXP ga) EXP 6`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `4 * (2 EXP be) EXP 2 * 2 EXP w = 2 EXP (be * 2 + w + 2) /\
    2 EXP e2 * (2 EXP ga) EXP 6 = 2 EXP (e2 + ga * 6)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[EXP_ADD; EXP_MULT];
    MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_POW2LE THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The radial inequality for positive discriminant from bounds of the        *)
(* quantities by powers of two.                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_RADIAL_CORE = prove
 (`!hv fv D tn mn (pa:int) pb pg pt pd p1 p2 py l3.
        hv < pa /\ abs fv < pb /\ pg <= mn /\ &0 <= tn /\ tn < pt /\
        &0 <= D /\ D < pd /\ p1 <= D pow 3 /\ p2 <= D pow 2 /\
        &0 < pa /\ &0 < pb /\ &0 < pg /\ &0 < l3 /\
        &2 * l3 <= py /\ &4 * pd * pt pow 2 <= py /\
        &2 * pa pow 3 * py <= p1 * pg pow 6 /\
        &4 * pb pow 2 * py <= p2 * pg pow 6
        ==> (hv pow 3 + (D + D) * fv pow 2) * (l3 + (D + D) * tn pow 2)
            < (D * mn pow 2) pow 3`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_PROD_LT THEN
  MAP_EVERY EXISTS_TAC
   [`(pa:int) pow 3 + (D + D) * pb pow 2`; `py:int`] THEN
  SUBGOAL_THEN `fv pow 2 <= (pb:int) pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_POW2_ABS; INT_POW_LE2];
    ALL_TAC] THEN
  SUBGOAL_THEN `tn pow 2 <= (pt:int) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_POW_LE2 THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `pg pow 6 <= (mn:int) pow 6` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_POW_LE2 THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (D:int) pow 3 /\ &0 <= D pow 2 /\ &0 <= (pg:int) pow 6 /\
                &0 <= (fv:int) pow 2 /\ &0 <= (tn:int) pow 2 /\
                &0 <= (pb:int) pow 2 /\ &0 <= (pt:int) pow 2 /\
                &0 < (pa:int) pow 3`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_POW_LE; INT_POW_LT; INT_LT_IMP_LE; INT_LE_POW_2];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INT_LTE_ADD2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC INT_POW_LT2_ODD THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC INT_LE_LMUL THEN ASM_INT_ARITH_TAC];
    MP_TAC(SPECL [`D + D:int`; `(tn:int) pow 2`] INT_LE_MUL) THEN
    ASM_INT_ARITH_TAC;
    MP_TAC(SPECL [`D + D:int`; `pd + pd:int`; `(tn:int) pow 2`;
                  `(pt:int) pow 2`] INT_LE_MUL2) THEN
    ASM_INT_ARITH_TAC;
    MP_TAC(SPECL [`D + D:int`; `(pb:int) pow 2`] INT_LE_MUL) THEN
    ASM_INT_ARITH_TAC;
    SUBGOAL_THEN `(D * (mn:int) pow 2) pow 3 = D pow 3 * mn pow 6`
    SUBST1_TAC THENL [CONV_TAC INT_RING; ALL_TAC] THEN
    MP_TAC(SPECL [`(p1:int)`; `(D:int) pow 3`; `(pg:int) pow 6`]
      INT_LE_RMUL) THEN
    MP_TAC(SPECL [`(p2:int)`; `(D:int) pow 2`; `(pg:int) pow 6`]
      INT_LE_RMUL) THEN
    ASM_SMT_TAC[INT_LE_LMUL]]);;

let BEAL_MORDELL_CERTIFICATE_RADFACT_POS_A = prove
 (`!f m x y fv hv D tn mn l w al be ga ta dd e1 e2.
        beal_mordell_fval f (x,y) = fv /\ beal_mordell_hval f (x,y) = hv /\
        beal_mordell_disc f = &D /\
        abs(beal_mordell_disc f) pow m = &tn /\
        hv < &2 pow al /\ abs fv < &2 pow be /\ 2 EXP ga <= mn /\
        tn < 2 EXP ta /\ D < 2 EXP dd /\
        2 EXP e1 <= D EXP 3 /\ 2 EXP e2 <= D EXP 2 /\
        3 * l + 1 <= w /\ dd + 2 * ta + 2 <= w /\
        3 * al + w + 1 <= e1 + 6 * ga /\ 2 * be + w + 2 <= e2 + 6 * ga
        ==> beal_mordell_radial f m (&2 pow l) (x,y) (&mn)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_mordell_radial; beal_mordell_score; INT_ABS_NUM] THEN
  MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_RADIAL_CORE THEN
  ASM_SMT_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_LE; INT_OF_NUM_LT;
    EXP_EQ_0; BEAL_MORDELL_CERTIFICATE_POW2_A;
    BEAL_MORDELL_CERTIFICATE_POW2_B; BEAL_MORDELL_CERTIFICATE_POW2_C;
    BEAL_MORDELL_CERTIFICATE_POW2_D]);;

(* ------------------------------------------------------------------------- *)
(* Upper bounds of the score of a witness.                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_SCORE_POS_A = prove
 (`!f x y fv hv D al be dd sg.
        beal_mordell_fval f (x,y) = fv /\ beal_mordell_hval f (x,y) = hv /\
        beal_mordell_disc f = &D /\
        hv < &2 pow al /\ abs fv < &2 pow be /\ D < 2 EXP dd /\
        3 * al + 1 <= sg /\ dd + 2 * be + 2 <= sg
        ==> beal_mordell_score f (x,y) < &2 pow sg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_mordell_score; INT_ABS_NUM] THEN
  SUBGOAL_THEN `hv pow 3 < ((&2:int) pow al) pow 3` MP_TAC THENL
   [MATCH_MP_TAC INT_POW_LT2_ODD THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&D + &D) * fv pow 2 <=
    (&2 * (&2:int) pow dd) * ((&2:int) pow be) pow 2`
  MP_TAC THENL
   [ASM_SMT_TAC[INT_LE_MUL2; INT_OF_NUM_POW; INT_POW2_ABS;
     INT_ABS_POW; INT_POW_LE2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * ((&2:int) pow al) pow 3 <= &2 pow sg /\
    &4 * (&2:int) pow dd * (&2 pow be) pow 2 <= &2 pow sg`
  MP_TAC THENL
   [ASM_SMT_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_LE;
     BEAL_MORDELL_CERTIFICATE_POW2_A; BEAL_MORDELL_CERTIFICATE_POW2_B];
    ALL_TAC] THEN
  INT_ARITH_TAC);;

let BEAL_MORDELL_CERTIFICATE_SCORE_NEG_A = prove
 (`!f x y hv D al sg.
        beal_mordell_hval f (x,y) = hv /\ beal_mordell_disc f = -- &D /\
        hv < &2 pow al /\ 3 * al <= sg
        ==> beal_mordell_score f (x,y) < &2 pow sg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_mordell_score; INT_ABS_NEG; INT_ABS_NUM;
                  INT_ADD_LINV; INT_MUL_LZERO; INT_ADD_RID] THEN
  TRANS_TAC INT_LTE_TRANS `((&2:int) pow al) pow 3` THEN
  ASM_SMT_TAC[INT_POW_LT2_ODD; INT_POW_POW; INT_POW_MONO]);;

let BEAL_MORDELL_CERTIFICATE_SCORE_POS_BP = prove
 (`!f x y fv hv D hb fb sb.
        beal_mordell_fval f (x,y) = fv /\ beal_mordell_hval f (x,y) = hv /\
        beal_mordell_disc f = &D /\
        hv <= &hb /\ abs fv <= &fb /\
        hb EXP 3 + 2 * D * fb EXP 2 = sb
        ==> beal_mordell_score f (x,y) <= &sb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[beal_mordell_score; INT_ABS_NUM; GSYM INT_OF_NUM_ADD;
    GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
  SUBGOAL_THEN `hv pow 3 <= (&hb:int) pow 3` MP_TAC THENL
   [ASM_SMT_TAC[INT_POW_LE2_ODD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&D + &D:int`; `(fv:int) pow 2`; `(&fb:int) pow 2`]
    INT_LE_LMUL) THEN
  ASM_SMT_TAC[INT_POW2_ABS; INT_POW_LE2]);;

let BEAL_MORDELL_CERTIFICATE_SCORE_POS_BN = prove
 (`!f x y fv hv D hn fb sb.
        beal_mordell_fval f (x,y) = fv /\ beal_mordell_hval f (x,y) = hv /\
        beal_mordell_disc f = &D /\
        hv <= -- &hn /\ abs fv <= &fb /\
        2 * D * fb EXP 2 - hn EXP 3 = sb
        ==> beal_mordell_score f (x,y) <= &sb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[beal_mordell_score; INT_ABS_NUM] THEN
  SUBGOAL_THEN `hv pow 3 <= --((&hn:int) pow 3)` MP_TAC THENL
   [SUBGOAL_THEN `--((&hn:int) pow 3) = (-- &hn) pow 3` SUBST1_TAC THENL
     [CONV_TAC INT_RING; ALL_TAC] THEN
    ASM_SMT_TAC[INT_POW_LE2_ODD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&D + &D:int`; `(fv:int) pow 2`; `(&fb:int) pow 2`]
    INT_LE_LMUL) THEN
  ASM_SMT_TAC[INT_POW2_ABS; INT_POW_LE2; INT_OF_NUM_MUL;
    INT_OF_NUM_POW]);;

let BEAL_MORDELL_CERTIFICATE_SCORE_NEG_BP = prove
 (`!f x y hv D hb sb.
        beal_mordell_hval f (x,y) = hv /\ beal_mordell_disc f = -- &D /\
        hv <= &hb /\ hb EXP 3 = sb
        ==> beal_mordell_score f (x,y) <= &sb`,
  ASM_SMT_TAC[beal_mordell_score; INT_ABS_NEG; INT_ABS_NUM; INT_ADD_LINV;
    INT_MUL_LZERO; INT_ADD_RID; INT_OF_NUM_POW; INT_POW_LE2_ODD]);;

let BEAL_MORDELL_CERTIFICATE_SCORE_NEG_BN = prove
 (`!f x y hv D.
        beal_mordell_hval f (x,y) = hv /\ beal_mordell_disc f = -- &D /\
        hv <= &0
        ==> beal_mordell_score f (x,y) <= &0`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[beal_mordell_score; INT_ABS_NEG; INT_ABS_NUM;
    INT_ADD_LINV; INT_MUL_LZERO; INT_ADD_RID; INT_POW_LE2_ODD]);;

(* ------------------------------------------------------------------------- *)
(* The radial inequality for negative discriminant.                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_RADNEG_A = prove
 (`!f x y hv D mn l al ga e0.
        beal_mordell_hval f (x,y) = hv /\ beal_mordell_disc f = -- &D /\
        hv < &2 pow al /\ 2 EXP ga <= mn /\ 2 EXP e0 <= D /\
        al + l <= e0 + 2 * ga
        ==> beal_mordell_hval f (x,y) * &2 pow l <
            abs(beal_mordell_disc f) * (&mn) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM] THEN
  TRANS_TAC INT_LTE_TRANS `(&2:int) pow al * &2 pow l` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[INT_LT_RMUL; INT_POW_LT];
    ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_LE] THEN
  TRANS_TAC LE_TRANS `2 EXP e0 * (2 EXP ga) EXP 2` THEN ASM_SMT_TAC[EXP_EXP;
    EXP_ADD; BEAL_MORDELL_CERTIFICATE_POW2LE; LE_MULT2; EXP_MONO_LE_IMP]);;

let BEAL_MORDELL_CERTIFICATE_RADNEG_B = prove
 (`!f x y hv D mn l hb mb.
        beal_mordell_hval f (x,y) = hv /\ beal_mordell_disc f = -- &D /\
        hv <= &hb /\ mb <= mn /\
        hb * 2 EXP l < D * mb EXP 2
        ==> beal_mordell_hval f (x,y) * &2 pow l <
            abs(beal_mordell_disc f) * (&mn) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM] THEN
  TRANS_TAC INT_LET_TRANS `(&hb:int) * &2 pow l` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[INT_LE_RMUL; INT_POW_LE];
    ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_LT] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (ARITH_RULE
   `a < b ==> b <= c ==> a < c`)) THEN
  ASM_SMT_TAC[LE_MULT2; EXP_MONO_LE_IMP]);;

(* ------------------------------------------------------------------------- *)
(* The angular inequality from bounds of the quantities.                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_ANG_RHS = prove
 (`!hv mn (L:int) ph pg.
        ph <= abs hv /\ pg <= mn /\ &0 < L /\ &0 <= ph /\ &0 <= pg
        ==> (pg * L * ph) pow 2 <= (mn * L * hv) pow 2`,
  ASM_SMT_TAC[INT_POW_MUL; INT_POW2_ABS; INT_POW_LE2; INT_LE_MUL;
    INT_LE_MUL2]);;

let BEAL_MORDELL_CERTIFICATE_ANG_CORE_A = prove
 (`!fv hv tn mn sv (L:int) U pb ph pt pg ps.
        abs fv < pb /\ ph <= abs hv /\ &0 <= tn /\ tn <= pt /\ pg <= mn /\
        sv <= ps /\
        &0 < L /\ &0 < U /\ &0 <= ph /\ &0 <= pg /\ &0 <= ps /\
        &4 * L pow 2 * U * pb pow 2 <= (pg * L * ph) pow 2 /\
        &4 * pt pow 2 * ps <= (pg * L * ph) pow 2
        ==> &2 * (L pow 2 * U * fv pow 2 + tn pow 2 * sv)
            < (mn * L * hv) pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_MORDELL_CERTIFICATE_ANG_RHS) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`(L:int) pow 2 * U`; `(fv:int) pow 2`; `(pb:int) pow 2`]
    INT_LT_LMUL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[INT_LT_MUL; INT_POW_LT; INT_POW2_ABS;
      INT_POW_LT2];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(tn:int) pow 2`; `sv:int`; `ps:int`] INT_LE_LMUL) THEN
  ASM_SIMP_TAC[INT_LE_POW_2] THEN
  MP_TAC(SPECL [`(tn:int) pow 2`; `(pt:int) pow 2`; `ps:int`]
    INT_LE_RMUL) THEN
  ASM_SMT_TAC[INT_POW_LE2]);;

let BEAL_MORDELL_CERTIFICATE_ANG_CORE_B = prove
 (`!fv hv tn mn sv (L:int) U fb hl tb mb sb.
        abs fv <= fb /\ hl <= abs hv /\ &0 <= tn /\ tn <= tb /\ mb <= mn /\
        sv <= sb /\
        &0 < L /\ &0 < U /\ &0 <= hl /\ &0 <= mb /\ &0 <= sb /\
        &2 * (L pow 2 * U * fb pow 2 + tb pow 2 * sb) < (mb * L * hl) pow 2
        ==> &2 * (L pow 2 * U * fv pow 2 + tn pow 2 * sv)
            < (mn * L * hv) pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`hv:int`; `mn:int`; `L:int`; `hl:int`; `mb:int`]
    BEAL_MORDELL_CERTIFICATE_ANG_RHS) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`(L:int) pow 2 * U`; `(fv:int) pow 2`; `(fb:int) pow 2`]
    INT_LE_LMUL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[INT_LE_MUL; INT_POW_LE; INT_POW_LE2; INT_POW2_ABS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(tn:int) pow 2`; `sv:int`; `sb:int`] INT_LE_LMUL) THEN
  ASM_SIMP_TAC[INT_LE_POW_2] THEN
  MP_TAC(SPECL [`(tn:int) pow 2`; `(tb:int) pow 2`; `sb:int`]
    INT_LE_RMUL) THEN
  ASM_SMT_TAC[INT_POW_LE2]);;

let BEAL_MORDELL_CERTIFICATE_POW2_E = prove
 (`!l u be ga et.
        u + 2 * be + 2 <= 2 * ga + 2 * et
        ==> 4 * (2 EXP l) EXP 2 * 2 EXP u * (2 EXP be) EXP 2 <=
            (2 EXP ga * 2 EXP l * 2 EXP et) EXP 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `4 * (2 EXP l) EXP 2 * 2 EXP u * (2 EXP be) EXP 2 =
    2 EXP (l * 2 + u + be * 2 + 2) /\
    (2 EXP ga * 2 EXP l * 2 EXP et) EXP 2 = 2 EXP ((ga + l + et) * 2)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[EXP_ADD; EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[MULT_AC];
    MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_POW2LE THEN ASM_ARITH_TAC]);;

let BEAL_MORDELL_CERTIFICATE_POW2_F = prove
 (`!l sg ta ga et.
        2 * ta + sg + 2 <= 2 * ga + 2 * l + 2 * et
        ==> 4 * (2 EXP ta) EXP 2 * 2 EXP sg <=
            (2 EXP ga * 2 EXP l * 2 EXP et) EXP 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `4 * (2 EXP ta) EXP 2 * 2 EXP sg = 2 EXP (ta * 2 + sg + 2) /\
    (2 EXP ga * 2 EXP l * 2 EXP et) EXP 2 = 2 EXP ((ga + l + et) * 2)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[EXP_ADD; EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[MULT_AC];
    MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_POW2LE THEN ASM_ARITH_TAC]);;

let BEAL_MORDELL_CERTIFICATE_ANGFACT_A = prove
 (`!f m x y fv hv tn mn l u sg be et ta ga.
        beal_mordell_score f (x,y) < &2 pow sg /\
        beal_mordell_fval f (x,y) = fv /\ beal_mordell_hval f (x,y) = hv /\
        abs(beal_mordell_disc f) pow m = &tn /\
        abs fv < &2 pow be /\ &2 pow et <= abs hv /\
        tn < 2 EXP ta /\ 2 EXP ga <= mn /\
        u + 2 * be + 2 <= 2 * ga + 2 * et /\
        2 * ta + sg + 2 <= 2 * ga + 2 * l + 2 * et
        ==> beal_mordell_angular f m (&2 pow l) (&2 pow u) (x,y) (&mn)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_mordell_angular] THEN
  MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_ANG_CORE_A THEN
  MAP_EVERY EXISTS_TAC
   [`(&2:int) pow be`; `(&2:int) pow et`; `(&2:int) pow ta`;
    `(&2:int) pow ga`; `(&2:int) pow sg`] THEN
  ASM_SIMP_TAC[INT_LT_IMP_LE; INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_LE;
    INT_OF_NUM_LT; EXP_LT_0; ARITH_EQ; LE_0; BEAL_MORDELL_CERTIFICATE_POW2_E;
      BEAL_MORDELL_CERTIFICATE_POW2_F]);;

let BEAL_MORDELL_CERTIFICATE_ANGFACT_B = prove
 (`!f m x y fv hv tn mn l u sb fb hl tb mb.
        beal_mordell_score f (x,y) <= &sb /\
        beal_mordell_fval f (x,y) = fv /\ beal_mordell_hval f (x,y) = hv /\
        abs(beal_mordell_disc f) pow m = &tn /\
        abs fv <= &fb /\ &hl <= abs hv /\ mb <= mn /\ tn <= tb /\
        2 * (2 EXP (2 * l + u) * fb EXP 2 + tb EXP 2 * sb) <
        (mb * 2 EXP l * hl) EXP 2
        ==> beal_mordell_angular f m (&2 pow l) (&2 pow u) (x,y) (&mn)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_mordell_angular] THEN
  MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_ANG_CORE_B THEN
  MAP_EVERY EXISTS_TAC
   [`&fb:int`; `&hl:int`; `&tb:int`; `&mb:int`; `&sb:int`] THEN
  ASM_SMT_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_OF_NUM_LT;
    EXP_LT_0; EXP_ADD; EXP_EXP]);;

(* ------------------------------------------------------------------------- *)
(* The steps of a chain.                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_BAND_POS = prove
 (`!f m t x y D M l u.
        beal_mordell_case f m t /\ beal_mordell_disc f = &D /\
        &2 pow l < beal_mordell_hval f t /\
        M divides beal_mordell_det (x,y) t /\
        ~(beal_mordell_det (x,y) t = &0) /\
        beal_mordell_angular f m (&2 pow l) (&2 pow u) (x,y) M
        ==> &2 pow u < beal_mordell_hval f t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_MORDELL_CERT_ANGULAR_POS THEN
  ASM_SMT_TAC[INT_POW_LE]);;

let BEAL_MORDELL_CERTIFICATE_BAND_NEG = prove
 (`!f m t p q r M1 M2 M3 l u.
        beal_mordell_case f m t /\
        &2 pow l < beal_mordell_hval f t /\
        M1 divides beal_mordell_det p t /\ ~(beal_mordell_det p t = &0) /\
        beal_mordell_angular f m (&2 pow l) (&2 pow u) p M1 /\
        M2 divides beal_mordell_det q t /\ ~(beal_mordell_det q t = &0) /\
        beal_mordell_angular f m (&2 pow l) (&2 pow u) q M2 /\
        M3 divides beal_mordell_det r t /\ ~(beal_mordell_det r t = &0) /\
        beal_mordell_angular f m (&2 pow l) (&2 pow u) r M3 /\
        beal_mordell_hdot f p q * beal_mordell_hdot f q r *
        beal_mordell_hdot f r p <= &0
        ==> &2 pow u < beal_mordell_hval f t`,
  ASM_SMT_TAC[BEAL_MORDELL_CERT_ANGULAR_NEG; INT_POW_LE]);;

let BEAL_MORDELL_CERTIFICATE_SPREAD = prove
 (`(!h1 h2 h3:int. h1 <= &0 /\ &0 <= h2 /\ &0 <= h3
                   ==> h1 * h2 * h3 <= &0) /\
   (!h1 h2 h3:int. &0 <= h1 /\ h2 <= &0 /\ &0 <= h3
                   ==> h1 * h2 * h3 <= &0) /\
   (!h1 h2 h3:int. &0 <= h1 /\ &0 <= h2 /\ h3 <= &0
                   ==> h1 * h2 * h3 <= &0) /\
   (!h1 h2 h3:int. h1 <= &0 /\ h2 <= &0 /\ h3 <= &0
                   ==> h1 * h2 * h3 <= &0)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`--h1:int`; `h2 * h3:int`] INT_LE_MUL) THEN
    MP_TAC(SPECL [`h2:int`; `h3:int`] INT_LE_MUL);
    MP_TAC(SPECL [`--h2:int`; `h1 * h3:int`] INT_LE_MUL) THEN
    MP_TAC(SPECL [`h1:int`; `h3:int`] INT_LE_MUL);
    MP_TAC(SPECL [`--h3:int`; `h1 * h2:int`] INT_LE_MUL) THEN
    MP_TAC(SPECL [`h1:int`; `h2:int`] INT_LE_MUL);
    MP_TAC(SPECL [`--h1:int`; `(--h2) * (--h3):int`] INT_LE_MUL) THEN
    MP_TAC(SPECL [`--h2:int`; `--h3:int`] INT_LE_MUL)] THEN
  ASM_INT_ARITH_TAC);;

let BEAL_MORDELL_CERTIFICATE_END = prove
 (`!f m t. beal_mordell_case f m t /\ &2 pow 64 < beal_mordell_hval f t
           ==> F`,
  ASM_SMT_TAC[BEAL_MORDELL_CERT_UPPER]);;

let BEAL_MORDELL_CERTIFICATE_DISC_NEG = prove
 (`!f D. beal_mordell_disc f = -- &D /\ 0 < D
         ==> beal_mordell_disc f < &0`,
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Bounds of literals by powers of two and by numerals.                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_LT_POW2 = prove
 (`(!n k. n < 2 EXP k ==> (&n:int) < &2 pow k) /\
   (!n k. --(&n:int) < &2 pow k)`,
  ASM_SMT_TAC[INT_OF_NUM_POW; EXP_LT_0]);;

let BEAL_MORDELL_CERTIFICATE_ABS_LT_POW2 = prove
 (`(!n k. n < 2 EXP k ==> abs(&n:int) < &2 pow k) /\
   (!n k. n < 2 EXP k ==> abs(--(&n):int) < &2 pow k)`,
  REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM; INT_OF_NUM_POW; INT_OF_NUM_LT]);;

let BEAL_MORDELL_CERTIFICATE_POW2_LE_ABS = prove
 (`(!n k. 2 EXP k <= n ==> (&2:int) pow k <= abs(&n)) /\
   (!n k. 2 EXP k <= n ==> (&2:int) pow k <= abs(--(&n)))`,
  REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM; INT_OF_NUM_POW; INT_OF_NUM_LE]);;

let BEAL_MORDELL_CERTIFICATE_ABS_LE = prove
 (`(!n b. n <= b ==> abs(&n:int) <= &b) /\
   (!n b. n <= b ==> abs(--(&n):int) <= &b)`,
  REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM; INT_OF_NUM_LE]);;

let BEAL_MORDELL_CERTIFICATE_LE_ABS = prove
 (`(!n b. b <= n ==> (&b:int) <= abs(&n)) /\
   (!n b. b <= n ==> (&b:int) <= abs(--(&n)))`,
  REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM; INT_OF_NUM_LE]);;

let BEAL_MORDELL_CERTIFICATE_MONO = prove
 (`(!c D e. c <= D /\ 2 EXP e <= c EXP 3 ==> 2 EXP e <= D EXP 3) /\
   (!c D e. c <= D /\ 2 EXP e <= c EXP 2 ==> 2 EXP e <= D EXP 2)`,
  ASM_SMT_TAC[LE_TRANS; EXP_MONO_LE_IMP]);;

(* ------------------------------------------------------------------------- *)
(* Further small lemmas for the prover.                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_NE_ABS = prove
 (`(!n w. ~(n = w) ==> ~(abs(&n:int) = &w)) /\
   (!n w. ~(n = w) ==> ~(abs(--(&n):int) = &w))`,
  REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM; INT_OF_NUM_EQ]);;

let BEAL_MORDELL_CERTIFICATE_SPREAD_SUBST = prove
 (`!a b c h1 h2 h3:int.
        a = h1 /\ b = h2 /\ c = h3 /\ h1 * h2 * h3 <= &0
        ==> a * b * c <= &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let BEAL_MORDELL_CERTIFICATE_IPOW = prove
 (`!D m tn. D EXP m = tn ==> (&D:int) pow m = &tn`,
  ASM_SMT_TAC[INT_OF_NUM_POW]);;

let BEAL_MORDELL_CERTIFICATE_POW_STEP = prove
 (`!D m m' tn tn'. D EXP m = tn /\ SUC m = m' /\ tn * D = tn'
                   ==> D EXP m' = tn'`,
  ASM_SMT_TAC[EXP]);;


(* ------------------------------------------------------------------------- *)
(* det(p,t) <> 0 without the primitivity of p: if p were collinear with the  *)
(* primitive t then p = l t and F(p) = l^3 F(t), so F(p) / F(t) would be a   *)
(* cube; a residue modulo 7, 9, 13 or 19 shows that it is not.               *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_COLLINEAR = prove
 (`!x y t1 t2:int.
        coprime(t1,t2) /\ x * t2 - y * t1 = &0
        ==> ?l. x = l * t1 /\ y = l * t2`,
  REWRITE_TAC[int_coprime] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `u:int` (X_CHOOSE_TAC `v:int`)) MP_TAC) THEN
  DISCH_TAC THEN EXISTS_TAC `x * u + y * v:int` THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING);;

let BEAL_MORDELL_CERTIFICATE_NONZERO_CUBE = prove
 (`!f m t x y fv tt q.
        beal_mordell_case f m t /\
        beal_mordell_fval f (x,y) = fv /\
        abs(beal_mordell_disc f) pow m = tt /\
        tt * q = fv /\ (!l. ~(q = l pow 3))
        ==> ~(beal_mordell_det (x,y) t = &0)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`; `B:int`; `m:num`; `t1:int`; `t2:int`;
    `x:int`; `y:int`; `fv:int`; `tt:int`; `q:int`] THEN
  REWRITE_TAC[beal_mordell_case; beal_mordell_det] THEN STRIP_TAC THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_MORDELL_CERTIFICATE_COLLINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int` (CONJUNCTS_THEN2 SUBST_ALL_TAC
    SUBST_ALL_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:int`) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(tt:int = &0)` MP_TAC THENL
   [ASM_SMT_TAC[INT_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `tt * q:int = l pow 3 * tt` MP_TAC THENL
   [ALL_TAC; CONV_TAC INT_RING] THEN
  ASM_SMT_TAC[beal_mordell_fval]);;

let BEAL_MORDELL_CERTIFICATE_NONCUBE_TAC n =
  let nt = mk_intconst (num n) in
  let kv = `k:int` and lv = `l:int` and zv = `z:int` in
  let ks = map (fun i -> mk_eq(kv,mk_intconst (num i))) (0--(n - 1)) in
  let cases = mk_imp(mk_conj(mk_binary "int_le" (`&0:int`,kv),
                             mk_binary "int_lt" (kv,nt)),
                     list_mk_disj ks) in
  let cth = INT_ARITH cases in
  let remf = mk_abs(zv,mk_binary "rem" (zv,nt)) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  X_GEN_TAC lv THEN
  DISCH_THEN(MP_TAC o AP_TERM remf) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[INT_REM_MUL_ADD] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  MP_TAC(SPECL [lv; nt] INT_DIVISION) THEN
  CONV_TAC INT_REDUCE_CONV THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SPEC_TAC(mk_binary "rem" (lv,nt),kv) THEN GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP cth) THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC INT_REDUCE_CONV;;

let BEAL_MORDELL_CERTIFICATE_NONCUBE_7 = prove
 (`!q q' r:int.
        q = &7 * q' + r /\ (r = &2 \/ r = &3 \/ r = &4 \/ r = &5)
        ==> !l. ~(q = l pow 3)`,
  BEAL_MORDELL_CERTIFICATE_NONCUBE_TAC 7);;

let BEAL_MORDELL_CERTIFICATE_NONCUBE_9 = prove
 (`!q q' r:int.
        q = &9 * q' + r /\
        (r = &2 \/ r = &3 \/ r = &4 \/ r = &5 \/ r = &6 \/ r = &7)
        ==> !l. ~(q = l pow 3)`,
  BEAL_MORDELL_CERTIFICATE_NONCUBE_TAC 9);;

let BEAL_MORDELL_CERTIFICATE_NONCUBE_13 = prove
 (`!q q' r:int.
        q = &13 * q' + r /\
        (r = &2 \/ r = &3 \/ r = &4 \/ r = &6 \/ r = &7 \/ r = &9 \/
         r = &10 \/ r = &11)
        ==> !l. ~(q = l pow 3)`,
  BEAL_MORDELL_CERTIFICATE_NONCUBE_TAC 13);;

let BEAL_MORDELL_CERTIFICATE_NONCUBE_19 = prove
 (`!q q' r:int.
        q = &19 * q' + r /\
        (r = &2 \/ r = &3 \/ r = &4 \/ r = &5 \/ r = &6 \/ r = &9 \/
         r = &10 \/ r = &13 \/ r = &14 \/ r = &15 \/ r = &16 \/ r = &17)
        ==> !l. ~(q = l pow 3)`,
  BEAL_MORDELL_CERTIFICATE_NONCUBE_TAC 19);;

(* ------------------------------------------------------------------------- *)
(* The archimedean inequalities from bounds with short mantissas: a bound    *)
(* is a numeral m * 2^e; the comparisons are between the mantissas.          *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CERTIFICATE_SCORE_POS_MP = prove
 (`!f x y fv hv D hm fm g sm hN fN.
        beal_mordell_fval f (x,y) = fv /\ beal_mordell_hval f (x,y) = hv /\
        beal_mordell_disc f = &D /\
        hv <= &hN /\ hm * 2 EXP (2 * g) = hN /\
        abs fv <= &fN /\ fm * 2 EXP (3 * g) = fN /\
        hm EXP 3 + 2 * D * fm EXP 2 = sm
        ==> beal_mordell_score f (x,y) <= &(sm * 2 EXP (6 * g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`f:int#int#int#int#int`; `x:int`; `y:int`; `fv:int`; `hv:int`; `D:num`;
    `hN:num`; `fN:num`; `hN EXP 3 + 2 * D * fN EXP 2`]
   BEAL_MORDELL_CERTIFICATE_SCORE_POS_BP) THEN
  ASM_SMT_TAC[MULT_EXP; EXP_EXP]);;

let BEAL_MORDELL_CERTIFICATE_SCORE_POS_MN = prove
 (`!f x y fv hv D hn fm g sm hN fN.
        beal_mordell_fval f (x,y) = fv /\ beal_mordell_hval f (x,y) = hv /\
        beal_mordell_disc f = &D /\
        hv <= -- &hN /\ hn * 2 EXP (2 * g) = hN /\
        abs fv <= &fN /\ fm * 2 EXP (3 * g) = fN /\
        2 * D * fm EXP 2 - hn EXP 3 = sm
        ==> beal_mordell_score f (x,y) <= &(sm * 2 EXP (6 * g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`f:int#int#int#int#int`; `x:int`; `y:int`; `fv:int`; `hv:int`; `D:num`;
    `hN:num`; `fN:num`; `2 * D * fN EXP 2 - hN EXP 3`]
   BEAL_MORDELL_CERTIFICATE_SCORE_POS_BN) THEN
  ASM_SMT_TAC[MULT_EXP; EXP_EXP; RIGHT_SUB_DISTRIB]);;

let BEAL_MORDELL_CERTIFICATE_SCORE_NEG_MP = prove
 (`!f x y hv D hm g sm hN.
        beal_mordell_hval f (x,y) = hv /\ beal_mordell_disc f = -- &D /\
        hv <= &hN /\ hm * 2 EXP (2 * g) = hN /\ hm EXP 3 = sm
        ==> beal_mordell_score f (x,y) <= &(sm * 2 EXP (6 * g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_SCORE_NEG_BP THEN
  ASM_SMT_TAC[MULT_EXP; EXP_EXP]);;

let BEAL_MORDELL_CERTIFICATE_SCORE_NEG_MN = prove
 (`!f x y hv D g.
        beal_mordell_hval f (x,y) = hv /\ beal_mordell_disc f = -- &D /\
        hv <= &0
        ==> beal_mordell_score f (x,y) <= &(0 * 2 EXP (6 * g))`,
  ASM_SMT_TAC[BEAL_MORDELL_CERTIFICATE_SCORE_NEG_BN]);;

let BEAL_MORDELL_CERTIFICATE_MRAD_CORE = prove
 (`!sv tn mn D (X:int) Y l3.
        sv <= X pow 3 /\ &0 <= X /\ &0 <= D /\ &0 < l3 /\
        l3 + (D + D) * tn pow 2 <= Y pow 3 /\ &0 <= Y /\
        X * Y < D * mn pow 2
        ==> sv * (l3 + (D + D) * tn pow 2) < (D * mn pow 2) pow 3`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_PROD_LE THEN
  MAP_EVERY EXISTS_TAC [`(X:int) pow 3`; `(Y:int) pow 3`] THEN
  ASM_SMT_TAC[INT_POW_LE; INT_LE_MUL; INT_LE_POW_2; INT_POW_MUL;
    INT_POW_LT2]);;

let BEAL_MORDELL_CERTIFICATE_MRAD = prove
 (`!f m x y D tn mn l sm s tm w l' g g' e mm sh.
        beal_mordell_score f (x,y) <= &(sm * 2 EXP (6 * g)) /\
        beal_mordell_disc f = &D /\
        abs(beal_mordell_disc f) pow m = &tn /\
        sm <= s EXP 3 /\
        tn <= tm * 2 EXP (3 * g') /\ l' + 2 * g' = l /\
        2 EXP (3 * l') + 2 * D * tm EXP 2 <= w EXP 3 /\
        mm * 2 EXP e <= mn /\ e + sh = g + g' /\
        (s * w) * 2 EXP (2 * sh) < D * mm EXP 2
        ==> beal_mordell_radial f m (&2 pow l) (x,y) (&mn)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_mordell_radial; INT_ABS_NUM] THEN
  MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_MRAD_CORE THEN
  MAP_EVERY EXISTS_TAC
   [`&(s * 2 EXP (2 * g)):int`; `&(w * 2 EXP (2 * g')):int`] THEN
  REWRITE_TAC[INT_POS; INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_ADD;
              INT_OF_NUM_LE; INT_OF_NUM_LT; EXP_LT_0; EXP_EQ_0; ARITH_EQ] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      INT_LE_TRANS)) THEN
    ASM_SMT_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_LE; MULT_EXP;
      EXP_EXP; LE_MULT_RCANCEL];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `l:num`)) THEN
    REWRITE_TAC[MULT_EXP; EXP_EXP; ARITH_RULE `(2 * g') * 3 = 6 * g' /\ (l' + 2
      * g') * 3 = 3 * l' + 6 * g'`] THEN
    TRANS_TAC LE_TRANS
     `(2 EXP (3 * l') + 2 * D * tm EXP 2) * 2 EXP (6 * g')` THEN
    ASM_REWRITE_TAC[LE_MULT_RCANCEL; RIGHT_ADD_DISTRIB; EXP_ADD;
      LE_ADD_LCANCEL; ARITH_RULE `D + D = 2 * D`; GSYM MULT_ASSOC;
      LE_MULT_LCANCEL] THEN REPEAT DISJ2_TAC THEN
    TRANS_TAC LE_TRANS `(tm * 2 EXP (3 * g')) EXP 2` THEN
    ASM_SMT_TAC[EXP_MONO_LE_IMP; MULT_EXP; EXP_EXP; LE_REFL];
    TRANS_TAC LTE_TRANS `D * (mm * 2 EXP e) EXP 2` THEN CONJ_TAC THENL
     [REWRITE_TAC[MULT_EXP; EXP_EXP] THEN
      SUBGOAL_THEN
       `(s * 2 EXP (2 * g)) * w * 2 EXP (2 * g') =
        ((s * w) * 2 EXP (2 * sh)) * 2 EXP (e * 2)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM MULT_ASSOC; GSYM EXP_ADD] THEN
        AP_TERM_TAC THEN
        GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN
        ASM_SMT_TAC[MULT_ASSOC; EXP_ADD];
        ASM_REWRITE_TAC[MULT_ASSOC; LT_MULT_RCANCEL; EXP_EQ_0; ARITH_EQ]];
      ASM_SMT_TAC[LE_MULT_LCANCEL; EXP_MONO_LE_IMP]]]);;

let BEAL_MORDELL_CERTIFICATE_MRADNEG = prove
 (`!f x y hv D mn l hm g1 hN mm e sh.
        beal_mordell_hval f (x,y) = hv /\ beal_mordell_disc f = -- &D /\
        hv <= &hN /\ hm * 2 EXP g1 = hN /\
        mm * 2 EXP e <= mn /\ g1 + l = 2 * e + sh /\
        hm * 2 EXP sh < D * mm EXP 2
        ==> beal_mordell_hval f (x,y) * &2 pow l <
            abs(beal_mordell_disc f) * (&mn) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`f:int#int#int#int#int`; `x:int`; `y:int`; `hv:int`; `D:num`; `mn:num`;
    `l:num`; `hN:num`; `mm * 2 EXP e`]
   BEAL_MORDELL_CERTIFICATE_RADNEG_B) THEN
  ASM_SMT_TAC[MULT_EXP; EXP_EXP; MULT_ASSOC; EXP_ADD; LT_MULT_RCANCEL;
    EXP_EQ_0]);;

let BEAL_MORDELL_CERTIFICATE_MANG = prove
 (`!f m x y fv hv tn mn l u sm g fm fN hl gh hN tm gt mm e.
        beal_mordell_score f (x,y) <= &(sm * 2 EXP (6 * g)) /\
        beal_mordell_fval f (x,y) = fv /\ beal_mordell_hval f (x,y) = hv /\
        abs(beal_mordell_disc f) pow m = &tn /\
        abs fv <= &fN /\ fm * 2 EXP (3 * g) = fN /\
        &hN <= abs hv /\ hl * 2 EXP gh = hN /\
        tn <= tm * 2 EXP gt /\ mm * 2 EXP e <= mn /\
        2 * (fm EXP 2 * 2 EXP (2 * l + u + 6 * g) +
             (tm EXP 2 * sm) * 2 EXP (2 * gt + 6 * g)) <
        (mm * hl) EXP 2 * 2 EXP (2 * (e + l + gh))
        ==> beal_mordell_angular f m (&2 pow l) (&2 pow u) (x,y) (&mn)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_MORDELL_CERTIFICATE_ANGFACT_B THEN
  MAP_EVERY EXISTS_TAC [`fv:int`; `hv:int`; `tn:num`; `sm * 2 EXP (6 * g)`;
    `fN:num`; `hN:num`; `tm * 2 EXP gt`; `mm * 2 EXP e`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rand(concl th)) &&
    type_of(rand(concl th)) = `:num`))) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (ARITH_RULE
   `a < b ==> a' = a /\ b = b' ==> a' < b'`)) THEN
  REWRITE_TAC[MULT_EXP; EXP_EXP; EXP_ADD; ARITH_RULE `(3 * g) * 2 = 6 * g`;
    ARITH_RULE `n * 2 = 2 * n`; LEFT_ADD_DISTRIB] THEN
  REWRITE_TAC[MULT_AC]);;
