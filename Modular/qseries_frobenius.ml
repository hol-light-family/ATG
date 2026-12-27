(* ========================================================================= *)
(* Series in the nome with integer coefficients: the congruence of           *)
(* Frobenius, the trace over the points (z + i) / p, and the discriminant.   *)
(*                                                                           *)
(* A function f is the sum of a series in the nome q = nome h z with integer *)
(* coefficients on the half-plane b < Im z if there are integers a(n) such   *)
(* that the a(n) q^n sum to f(z) there, as in                                *)
(* Multivariate/periodic_holomorphic.ml (INTEGER_QSERIES_ADD, _MUL, _POW).   *)
(*                                                                           *)
(* Main results:                                                             *)
(*   INTEGER_QSERIES_FROBENIUS: for a prime p and such a function f on a     *)
(*     half-plane b < Im z with b >= 0, the function f(p z) - f(z)^p is p    *)
(*     times the sum of a series with integer coefficients: in the ring of   *)
(*     the formal power series with integer coefficients, f(q^p) and f(q)^p  *)
(*     are congruent modulo p.                                               *)
(*   INTEGER_QSERIES_TRACE: for p other than 0 and a function f on the upper *)
(*     half-plane such that q^m f(z) is the sum of a series in q = nome (&1) *)
(*     z with integer coefficients (f has at most a pole of order m at       *)
(*     +i oo), q^m times the sum of the f((z + i) / p) over i < p is p times *)
(*     the sum of a series with integer coefficients (namely of the          *)
(*     coefficients of q^(p m) f at the indices divisible by p).             *)
(*   INTEGER_QSERIES_MODULAR_DISCRIMINANT: the discriminant Delta = q - ...  *)
(*     and the quotient q / Delta = 1 + ... are sums of series in q with     *)
(*     integer coefficients on the upper half-plane.                         *)
(*                                                                           *)
(* Method. The congruence: (x + y)^p = x^p + y^p + p W(x,y), where W is the  *)
(* sum of the binom(p,k) / p x^k y^(p - k) over 0 < k < p (QSFR_FRESHMAN),   *)
(* so that x^p - x is divisible by p for every integer x (QSFR_FERMAT, by    *)
(* induction from x to x + 1 and to x - 1). Write f = a(0) + q f1, where f1  *)
(* is the sum of the a(n + 1) q^n. Then                                      *)
(*                                                                           *)
(*   f(p z) - f(z)^p = a(0) - a(0)^p + q^p (f1(p z) - f1(z)^p)               *)
(*                     - p W(a(0),q f1),                                     *)
(*                                                                           *)
(* and W(a(0),q f1) is the sum of a series with integer coefficients. So the *)
(* coefficient of index n of f(p z) - f(z)^p is congruent modulo p to the    *)
(* coefficient of index n - p of f1(p z) - f1(z)^p if p <= n, and to 0       *)
(* otherwise: by induction on n, for all f at once, it is divisible by p     *)
(* (QSFR_COEFFICIENT).                                                       *)
(*                                                                           *)
(* The trace: the function g(w) = q(w)^(p m) f(w) is the sum of a series     *)
(* with integer coefficients e(n), and g((z + i) / p) = q(z)^m               *)
(* f((z + i) / p), since nome (&1) ((z + i) / p) pow p = nome (&1) z; the    *)
(* sum over i < p of g((z + i) / p) is the sum of the p e(p n) q^n           *)
(* (QSERIES_HECKE_ROW of Modular/hecke.ml).                                  *)
(*                                                                           *)
(* The discriminant: Delta = q E(q)^24 with Euler's function E, which has    *)
(* integer coefficients (EULER_FUNCTION_INTEGER_SERIES of Modular/eta.ml),   *)
(* and Delta / q = 1 + ... has no zeros, so that its inverse has integer     *)
(* coefficients (INTEGER_QSERIES_INV of Modular/fermat_cusps.ml).            *)
(*                                                                           *)
(* Further lemmas on series in the nome: the product with a power of the     *)
(* nome (QSFR_NOME_POW_MUL, with the coefficients; for integer coefficients  *)
(* QSFR_INTEGER_NOME_POW_MUL), finite sums (QSFR_VSUM) and the substitution  *)
(* of d z for z on a half-plane b < Im z with b >= 0 (QSFR_DILATION).        *)
(*                                                                           *)
(* Sources: H. Hasse, Neue Begruendung der komplexen Multiplikation I,       *)
(* J. reine angew. Math. 157 (1927), proof of Satz 11, where j(q^p) = j(q)^p *)
(* modulo p is the formal step of the congruence of Kronecker; S. Lang,      *)
(* Elliptic Functions, Chapter 5 (the modular equation); A. O. L. Atkin and  *)
(* J. Lehner, Hecke operators on Gamma_0(m), Math. Ann. 185 (1970), for the  *)
(* trace as the operator U_p; J.-P. Serre, A Course in Arithmetic, Chapter   *)
(* VII, for the product of the discriminant.                                 *)
(* ========================================================================= *)

needs "Modular/hecke.ml";;
needs "Modular/discriminant.ml";;
needs "Modular/eta.ml";;
needs "Modular/fermat_cusps.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The p-th power of a sum modulo a prime p, and Fermat's little theorem for *)
(* integers.                                                                 *)
(* ------------------------------------------------------------------------- *)

let QSFR_FRESHMAN = prove
 (`!p (x:complex) (y:complex).
        prime p
        ==> (x + y) pow p =
            x pow p + y pow p +
            Cx(&p) *
            vsum (1..p-1)
                 (\k. Cx(&(binom(p,k) DIV p)) * x pow k * y pow (p - k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SIMP_TAC[COMPLEX_BINOMIAL_THEOREM; VSUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES_RIGHT; LE_1] THEN
  REWRITE_TAC[binom; BINOM_REFL; SUB_REFL; SUB_0; complex_pow;
              COMPLEX_MUL_LID; COMPLEX_MUL_RID] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `s:complex = c * t ==> y + s + x = x + y + c * t`) THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `p:num`] DIVIDES_PRIME_BINOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
  ASM_SIMP_TAC[DIV_MULT; GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
  CONV_TAC COMPLEX_RING);;

let QSFR_FERMAT = prove
 (`!p x. prime p /\ integer x
         ==> ?y. integer y /\ x pow p - x = &p * y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u. integer u
        ==> ?w. integer w /\ (u + &1) pow p = u pow p + &1 + &p * w`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\k. Cx(&(binom(p,k) DIV p)) * Cx u pow k * Cx(&1) pow (p - k)`;
      `1..p-1`] INTEGER_VSUM_CX) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      EXISTS_TAC `&(binom(p,k) DIV p) * u pow k` THEN
      ASM_SIMP_TAC[INTEGER_CLOSED; CX_MUL; CX_POW; COMPLEX_POW_ONE;
                   COMPLEX_MUL_RID];
      ASM_SMT_TAC[QSFR_FRESHMAN; COMPLEX_POW_ONE; CX_ADD; CX_POW;
        CX_MUL; CX_INJ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (?y. integer y /\ &n pow p - &n = &p * y) /\
        (?y. integer y /\ (-- &n) pow p - (-- &n) = &p * y)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SMT_TAC[REAL_POW_ZERO; INTEGER_CLOSED];
      ALL_TAC] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `y1:real` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `y2:real` STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `&n:real`) THEN
      REWRITE_TAC[INTEGER_CLOSED] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `y1 + w:real` THEN ASM_SIMP_TAC[INTEGER_CLOSED] THEN
      ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `--(&n + &1):real`) THEN
      SIMP_TAC[INTEGER_CLOSED; REAL_ARITH `--(x + &1) + &1 = --x`] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `y2 - w:real` THEN ASM_SIMP_TAC[INTEGER_CLOSED] THEN
      ASM_REAL_ARITH_TAC];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_int]) THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Series in the nome: the product with a power of the nome, finite sums and *)
(* the substitution of d z for z.                                            *)
(* ------------------------------------------------------------------------- *)

let QSFR_NOME_POW_MUL = prove
 (`!h f a b k.
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !z. b < Im z
                ==> ((\n. (if n < k then Cx(&0) else a(n - k)) *
                          nome h z pow n) sums
                     nome h z pow k * f z) (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\n. (if n < k then Cx(&0) else a(n - k)) * nome h z pow n) =
    (\n. if n IN from k then a(n - k) * nome h z pow n else vec 0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_FROM; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  REWRITE_TAC[FROM_0; SERIES_RESTRICT] THEN
  MP_TAC(ISPECL
   [`k:num`; `\n. (a:num->complex)(n - k) * nome h z pow n`;
    `nome h z pow k * (f:complex->complex) z`; `0`] SUMS_REINDEX) THEN
  REWRITE_TAC[ADD_CLAUSES; ADD_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC `\n. nome h z pow k * (a:num->complex) n * nome h z pow n` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_ADD] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[]]);;

let QSFR_INTEGER_NOME_POW_MUL = prove
 (`!h f b k.
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0))
        ==> ?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums
                         nome h z pow k * f z) (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\n. if n < k then &0 else (a:num->real)(n - k)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`h:real`; `f:complex->complex`; `\n. Cx((a:num->real) n)`; `b:real`;
    `k:num`] QSFR_NOME_POW_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_SMT_TAC[FUN_EQ_THM]);;

let QSFR_VSUM = prove
 (`!h b (f:A->complex->complex) s.
        FINITE s /\
        (!i. i IN s
             ==> ?a. (!n. integer(a n)) /\
                     !z. b < Im z
                         ==> ((\n. Cx(a n) * nome h z pow n) sums f i z)
                             (from 0))
        ==> ?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums
                         vsum s (\i. f i z)) (from 0)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT; COMPLEX_VEC_0;
    INTEGER_QSERIES_CONST; INTEGER_CLOSED; INTEGER_QSERIES_ADD]);;

let QSFR_DILATION = prove
 (`!h f b d.
        ~(d = 0) /\ &0 <= b /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0))
        ==> ?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums
                         f(Cx(&d) * z)) (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `\n. if d divides n then (a:num->real)(n DIV d) else &0` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`h:real`; `f:complex->complex`; `\n. Cx((a:num->real) n)`; `b:real`;
    `d:num`] QSERIES_DILATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ANTS_TAC THENL
   [TRANS_TAC REAL_LTE_TRANS `Im z` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LE_RMUL];
    ASM_SMT_TAC[FUN_EQ_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The congruence of Frobenius. If f = a(0) + q f1 then                      *)
(*   f(p z) - f(z)^p = a(0) - a(0)^p + q^p (f1(p z) - f1(z)^p) - p W,        *)
(* where W is the sum of a series with integer coefficients; so the          *)
(* coefficients of f(p z) - f(z)^p are divisible by p, by induction on the   *)
(* index for all f at once.                                                  *)
(* ------------------------------------------------------------------------- *)

let QSFR_COEFFICIENT = prove
 (`!h b p.
        &0 < h /\ &0 <= b /\ prime p
        ==> !n f a g.
                (!k. integer(a k)) /\
                (!z. b < Im z
                     ==> ((\k. Cx(a k) * nome h z pow k) sums f z) (from 0)) /\
                (!z. b < Im z
                     ==> ((\k. Cx(g k) * nome h z pow k) sums
                          (f(Cx(&p) * z) - f z pow p)) (from 0))
                ==> ?x. integer x /\ g n = &p * x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fser") (LABEL_TAC "gser"))) THEN
  ABBREV_TAC `f1 = \z. ((f:complex->complex) z - Cx(a 0)) / nome h z` THEN
  SUBGOAL_THEN
   `!z. b < Im z
        ==> ((\k. Cx(a(k + 1)) * nome h z pow k) sums f1 z) (from 0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`h:real`; `\z. (f:complex->complex) z - Cx(a 0)`;
      `\k. if k = 0 then Cx(&0) else Cx(a k)`; `b:real`; `1`]
     QSERIES_DIV_NOME_POW) THEN
    REWRITE_TAC[ARITH_RULE `k < 1 <=> k = 0`; ADD_EQ_0; ARITH_EQ;
                COMPLEX_POW_1] THEN
    EXPAND_TAC "f1" THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "fser" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SERIES_SUB o C CONJ
     (ISPECL [`h:real`; `Cx(a 0)`; `z:complex`] QSERIES_CONST)) THEN
    ASM_SMT_TAC[SUMS_EQ; COMPLEX_MUL_LZERO;
      COMPLEX_SUB_RZERO; COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?g1. (!k. integer(g1 k)) /\
         !z. b < Im z
             ==> ((\k. Cx(g1 k) * nome h z pow k) sums
                  (f1(Cx(&p) * z) - f1 z pow p)) (from 0)`
  (X_CHOOSE_THEN `g1:num->real` STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC INTEGER_QSERIES_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC QSFR_DILATION THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INTEGER_QSERIES_POW THEN ASM_REWRITE_TAC[]] THEN
    EXISTS_TAC `\k. (a:num->real)(k + 1)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?w. (!k. integer(w k)) /\
        !z. b < Im z
            ==> ((\k. Cx(w k) * nome h z pow k) sums
                 vsum (1..p-1)
                      (\i. Cx(&(binom(p,i) DIV p)) * Cx(a 0) pow i *
                           (f z - Cx(a 0)) pow (p - i))) (from 0)`
  (X_CHOOSE_THEN `w:num->real` STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC QSFR_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_POW; GSYM CX_MUL] THEN
    MATCH_MP_TAC INTEGER_QSERIES_CMUL THEN
    ASM_SIMP_TAC[INTEGER_CLOSED] THEN
    MATCH_MP_TAC INTEGER_QSERIES_POW THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGER_QSERIES_SUB THEN CONJ_TAC THENL
     [EXISTS_TAC `a:num->real` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INTEGER_QSERIES_CONST THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "gser" MP_TAC THEN
  SUBGOAL_THEN
   `!z. f(Cx(&p) * z) - f z pow p =
        (Cx(a 0 - a 0 pow p) +
         nome h z pow p * (f1(Cx(&p) * z) - f1 z pow p)) -
        Cx(&p) *
        vsum (1..p-1)
             (\i. Cx(&(binom(p,i) DIV p)) * Cx(a 0) pow i *
                  (f z - Cx(a 0)) pow (p - i))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [X_GEN_TAC `z:complex` THEN
    MP_TAC(ISPECL
     [`p:num`; `Cx(a 0)`; `(f:complex->complex) z - Cx(a 0)`]
     QSFR_FRESHMAN) THEN
    ASM_REWRITE_TAC[COMPLEX_RING `x + (y - x):complex = y`] THEN
    DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "f1" THEN
    REWRITE_TAC[GSYM NOME_POW; COMPLEX_POW_DIV; CX_SUB; CX_POW] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(q = Cx(&0))
      ==> x - (c + u + d * w) =
          (a - c + q * ((x - a) / q - u / q)) - d * w`) THEN
    REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`h:real`;
    `\z. (Cx(a 0 - a 0 pow p) +
          nome h z pow p * (f1(Cx(&p) * z) - f1 z pow p)) -
         Cx(&p) *
         vsum (1..p-1)
              (\i. Cx(&(binom(p,i) DIV p)) * Cx(a 0) pow i *
                   ((f:complex->complex) z - Cx(a 0)) pow (p - i))`;
    `\k. Cx((g:num->real) k)`;
    `\k. ((if k = 0 then Cx(a 0 - a 0 pow p) else Cx(&0)) +
          (if k < p then Cx(&0) else Cx(g1(k - p)))) -
         Cx(&p) * Cx(w k)`;
    `b:real`; `b:real`] QSERIES_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_SUB_RDISTRIB; COMPLEX_ADD_RDISTRIB;
                GSYM COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC SERIES_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC SERIES_ADD THEN REWRITE_TAC[QSERIES_CONST] THEN
      MP_TAC(ISPECL
       [`h:real`; `\z. (f1:complex->complex)(Cx(&p) * z) - f1 z pow p`;
        `\k. Cx((g1:num->real) k)`; `b:real`; `p:num`]
       QSFR_NOME_POW_MUL) THEN
      ASM_SMT_TAC[];
      MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `n:num`) THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `(a:num->real) 0`] QSFR_FERMAT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:real` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `n < p:num` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `n = 0` THEN
    ASM_REWRITE_TAC[GSYM CX_ADD; GSYM CX_SUB; GSYM CX_MUL; CX_INJ] THEN
    DISCH_THEN SUBST1_TAC THENL
     [EXISTS_TAC `--y0 - (w:num->real) 0`;
      EXISTS_TAC `--((w:num->real) n)`] THEN
    ASM_SMT_TAC[INTEGER_CLOSED];
    SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "ih" (MP_TAC o SPEC `n - p:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`f1:complex->complex`; `\k. (a:num->real)(k + 1)`;
      `g1:num->real`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:real` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[GSYM CX_ADD; GSYM CX_SUB; GSYM CX_MUL; CX_INJ] THEN
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `x1 - (w:num->real) n` THEN
    ASM_SIMP_TAC[INTEGER_CLOSED] THEN REAL_ARITH_TAC]);;

let INTEGER_QSERIES_FROBENIUS = prove
 (`!h f b p.
        &0 < h /\ &0 <= b /\ prime p /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0))
        ==> ?c. (!n. integer(c n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(&p * c n) * nome h z pow n) sums
                         (f(Cx(&p) * z) - f z pow p)) (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `?g. (!n. integer(g n)) /\
        !z. b < Im z
            ==> ((\n. Cx(g n) * nome h z pow n) sums
                 (f(Cx(&p) * z) - f z pow p)) (from 0)`
  (X_CHOOSE_THEN `g:num->real` STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC INTEGER_QSERIES_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC QSFR_DILATION THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INTEGER_QSERIES_POW THEN ASM_REWRITE_TAC[]] THEN
    EXISTS_TAC `a:num->real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\n. (g:num->real) n / &p` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!n. integer((g:num->real) n / &p) /\ &p * g n / &p = g n`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(SPEC_ALL QSFR_COEFFICIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`n:num`; `f:complex->complex`; `a:num->real`; `g:num->real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_EQ;
    REAL_FIELD `~(p = &0) ==> (p * x) / p = x`]);;

(* ------------------------------------------------------------------------- *)
(* The trace over the points (z + i) / p, i < p. If q^m f(z) is the sum of   *)
(* the a(n) q^n then g(w) = q(w)^(p m) f(w) is the sum of a series with      *)
(* integer coefficients e(n), g((z + i) / p) = q(z)^m f((z + i) / p), and    *)
(* the sum over i < p of g((z + i) / p) is the sum of the p e(p n) q^n.      *)
(* ------------------------------------------------------------------------- *)

let INTEGER_QSERIES_TRACE = prove
 (`!p m f.
        ~(p = 0) /\
        (?a. (!n. integer(a n)) /\
             !z. &0 < Im z
                 ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                      nome (&1) z pow m * f z) (from 0))
        ==> ?c. (!n. integer(c n)) /\
                !z. &0 < Im z
                    ==> ((\n. Cx(&p * c n) * nome (&1) z pow n) sums
                         nome (&1) z pow m *
                         vsum (0..p-1) (\i. f((z + Cx(&i)) / Cx(&p))))
                        (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `(p - 1) * m` o MATCH_MP
   (REWRITE_RULE[RIGHT_IMP_FORALL_THM] QSFR_INTEGER_NOME_POW_MUL)) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\n. (e:num->real)(p * n)` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`1`; `p:num`;
    `\w. nome (&1) w pow ((p - 1) * m) *
         nome (&1) w pow m * (f:complex->complex) w`;
    `\n. Cx((e:num->real) n)`; `z:complex`] QSERIES_HECKE_ROW) THEN
  ASM_REWRITE_TAC[ARITH_EQ; IN_UPPER_HALFPLANE; MULT_CLAUSES;
                  COMPLEX_MUL_LID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[CX_MUL; COMPLEX_MUL_ASSOC]; ALL_TAC] THEN
  ASM_SIMP_TAC[NUMSEG_LT; GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM COMPLEX_POW_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `(p - 1) * m + m = p * m` SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[NOME_POW] THEN
  SUBGOAL_THEN `Cx(&p) * (z + Cx(&i)) / Cx(&p) = z + Cx(&i * &1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_MUL_RID] THEN UNDISCH_TAC `~(p = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
    CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC NOME_ADD_INTEGER_PERIOD THEN REWRITE_TAC[INTEGER_CLOSED]]);;

(* ------------------------------------------------------------------------- *)
(* The discriminant and its reciprocal: Delta = q E(q)^24 with Euler's       *)
(* function E, and q / Delta is the inverse of Delta / q = 1 + ...           *)
(* ------------------------------------------------------------------------- *)

let INTEGER_QSERIES_MODULAR_DISCRIMINANT = prove
 (`(?a. (!n. integer(a n)) /\ a 0 = &0 /\ a 1 = &1 /\
        !z. &0 < Im z
            ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                 modular_discriminant z) (from 0)) /\
   (?a. (!n. integer(a n)) /\ a 0 = &1 /\
        !z. &0 < Im z
            ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                 nome (&1) z / modular_discriminant z) (from 0))`,
  SUBGOAL_THEN
   `?a. (!n. integer(a n)) /\ a 0 = &0 /\ a 1 = &1 /\
        !z. &0 < Im z
            ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                 modular_discriminant z) (from 0)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `?a. (!n. integer(a n)) /\
          !z. &0 < Im z
              ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                   nome (&1) z pow 1 * euler_function(nome (&1) z) pow 24)
                  (from 0)`
    MP_TAC THENL
     [MATCH_MP_TAC QSFR_INTEGER_NOME_POW_MUL THEN
      MATCH_MP_TAC INTEGER_QSERIES_POW THEN
      ASM_SMT_TAC[EULER_FUNCTION_INTEGER_SERIES; NORM_NOME_LT_1];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:num->real` THEN
    SIMP_TAC[COMPLEX_POW_1; GSYM MODULAR_DISCRIMINANT_EULER_FUNCTION] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`&1`; `modular_discriminant`; `\n. Cx((a:num->real) n)`; `&0`]
     QCOEFFICIENT_UNIQUE) THEN
    ASM_SMT_TAC[QCOEFFICIENT_MODULAR_DISCRIMINANT_0;
      QCOEFFICIENT_MODULAR_DISCRIMINANT_1; CX_INJ];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[th] THEN X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC th) THEN
  MP_TAC(ISPECL
   [`&1`; `\z. modular_discriminant z / nome (&1) z`;
    `\n. (a:num->real)(n + 1)`; `&0`] INTEGER_QSERIES_INV) THEN
  ASM_REWRITE_TAC[REAL_LT_01; ADD_CLAUSES] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`&1`; `modular_discriminant`; `\n. Cx((a:num->real) n)`; `&0`; `1`]
       QSERIES_DIV_NOME_POW) THEN
      ASM_REWRITE_TAC[COMPLEX_POW_1; ARITH_RULE `n < 1 <=> n = 0`;
                      FORALL_UNWIND_THM2];
      REWRITE_TAC[COMPLEX_DIV_EQ_0; MODULAR_DISCRIMINANT_NONZERO; NOME_NZ]];
    ASM_SMT_TAC[COMPLEX_INV_DIV]]);;
