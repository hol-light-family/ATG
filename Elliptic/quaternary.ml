(* ========================================================================= *)
(* The Hasse-Minkowski theorem for diagonal quaternary forms over Q          *)
(* (HASSE_MINKOWSKI_QUATERNARY): a x^2 + b y^2 + c z^2 + d w^2 has a         *)
(* nontrivial integer zero iff a, b, c, d are not all of one sign and the    *)
(* form has, modulo every prime power, a zero that is primitive at the       *)
(* prime.                                                                    *)
(*                                                                           *)
(* Following Serre: locally the form splits as two ternary forms             *)
(* <a, b, -t_p> and <c, d, t_p> (QUATERNARY_LOCAL_SPLIT, after Hensel        *)
(* lifting, QFORM_LOCAL_PRECISION). Dirichlet's theorem on primes in         *)
(* arithmetic progressions (100/dirichlet.ml) and the Chinese remainder      *)
(* theorem give a global t in the square class of every t_p with only one    *)
(* further prime factor q (SQUARE_CLASS_APPROXIMATION). Local isotropy only  *)
(* depends on square classes (TERNARY_LOCAL_SQUARE_CLASS), unit forms at odd *)
(* primes are isotropic (TERNARY_LOCAL_UNITS), and Hilbert reciprocity       *)
(* handles q (TERNARY_LOCAL_RECIPROCITY), so the ternary theorem applies to  *)
(* both halves.                                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 33 of the 37 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/hilbert.ml";;

(* ------------------------------------------------------------------------- *)
(* 100/dirichlet.ml (Dirichlet's theorem on primes in arithmetic             *)
(* progressions) is written for HOL Light's default settings: load it with  *)
(* num priority and type invention allowed, then restore the interface and  *)
(* the flag exactly. It needs Library/agm.ml, which rebinds AGM and AGM_2    *)
(* (theorems of Multivariate/realanalysis.ml with different statements).     *)
(* ------------------------------------------------------------------------- *)

let sdi_iface = !the_interface;;
let sdi_tie = !type_invention_error;;

type_invention_error := false;;
prioritize_num();;
needs "100/dirichlet.ml";;
the_interface := sdi_iface;;
type_invention_error := sdi_tie;;

(* Forget that agm.ml was loaded: a later needs "Library/agm.ml" (as in      *)
(* 100/dirichlet.ml) then loads it again and gets the bindings it expects.   *)
loaded_files := filter (fun (b,_) -> b <> "agm.ml") !loaded_files;;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_quaternary_iface = !the_interface;;
let ellport_quaternary_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Hensel lifting of primitive zeros of diagonal forms.                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Hensel lifting of primitive zeros of diagonal quadratic forms. If p^(e+1) *)
(* divides none of 2 a_1, ..., 2 a_n and a_1 x_1^2 + ... + a_n x_n^2 is      *)
(* divisible by p^(2e+1) with the x_i not all divisible by p, then the form  *)
(* has such zeros modulo every power of p (QFORM_LOCAL_PRECISION), and in    *)
(* particular a ternary form does (TERNARY_LOCAL_PRECISION).                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* One lifting step. With x_j a unit, 2 a_j = p^d u for a unit u and d <= e, *)
(* and p^k dividing f(x) = p^k t with k >= 2e + 1, replacing x_j by          *)
(* x_j + p^(k-d) s, where u x_j s + t = p m, changes f(x) by                 *)
(* p^k u x_j s + a_j p^(2k-2d) s^2, so that p^(k+1) divides the new value    *)
(* since 2k - 2d >= k + 1, and the new x_j is still a unit.                  *)
(* ------------------------------------------------------------------------- *)

let SLP_STEP = prove
 (`!p n (a:num->int) e (y:num->int) j k.
        prime p /\
        (!i. 1 <= i /\ i <= n ==> ~(&p pow (e + 1) divides &2 * a i)) /\
        1 <= j /\ j <= n /\ ~(&p divides y j) /\ 2 * e + 1 <= k /\
        &p pow k divides isum(1..n) (\i. a i * y i pow 2)
        ==> ?z:num->int.
              ~(&p divides z j) /\
              &p pow (k + 1) divides isum(1..n) (\i. a i * z i pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&2 * (a:num->int) j = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `&2 * (a:num->int) j`] INT_PPOW_EXTRACT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:num`; `u:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `d:num <= e` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_DIVIDES_RMUL THEN MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN
    UNDISCH_TAC `e:num < d` THEN ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `&p pow k divides
    isum(1..n) (\i. (a:num->int) i * (y:num->int) i pow 2)` THEN
  DISCH_THEN(X_CHOOSE_TAC `t:int` o REWRITE_RULE[int_divides]) THEN
  SUBGOAL_THEN `coprime(u * (y:num->int) j,&p)` MP_TAC THENL
   [ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
    ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME_DIVPROD_EQ; INT_PRIME];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `s:int` o SPEC `--t:int` o
    MATCH_MP INT_CONG_SOLVE) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `m:int` o REWRITE_RULE[int_congruent]) THEN
  SUBGOAL_THEN `?w. (k:num) = d + d + 1 + w`
   (X_CHOOSE_THEN `w:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `k - (d + d + 1)` THEN
    MAP_EVERY UNDISCH_TAC [`2 * e + 1 <= k`; `d:num <= e`] THEN ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `\i. if i = j then (y:num->int) j + &p pow (d + 1 + w) * s
                  else y i` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `~(&p divides (y:num->int) j)` THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC INT_DIVIDES_ADD_REVL THEN
    EXISTS_TAC `&p pow (d + 1 + w) * (s:int)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_DIVIDES_RMUL THEN MATCH_MP_TAC INT_DIVIDES_RPOW THEN
    REWRITE_TAC[INT_DIVIDES_REFL] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum(1..n) (\i. (a:num->int) i *
                    (if i = j then (y:num->int) j + &p pow (d + 1 + w) * s
                     else y i) pow 2) =
    isum(1..n) (\i. a i * y i pow 2) +
    a j * ((y j + &p pow (d + 1 + w) * s) pow 2 - y j pow 2)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `isum(1..n) (\i. (a:num->int) i * (y:num->int) i pow 2 +
      (if i = j then a j * ((y j + &p pow (d + 1 + w) * s) pow 2 - y j pow 2)
      else &0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ_NUMSEG THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[ISUM_ADD_NUMSEG; ISUM_DELTA; IN_NUMSEG]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[int_divides] THEN
  EXISTS_TAC `m + (a:num->int) j * &p pow w * s pow 2` THEN
  REWRITE_TAC[INT_POW_ADD; INT_POW_1] THEN
  MAP_EVERY UNDISCH_TAC
   [`&2 * (a:num->int) j = &p pow d * u`;
    `(u * (y:num->int) j) * s - --t = &p * m`] THEN
  SPEC_TAC(`(&p:int) pow w`,`rr:int`) THEN
  SPEC_TAC(`(&p:int) pow d`,`qq:int`) THEN
  SPEC_TAC(`&p:int`,`pp:int`) THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* Induction on the precision, keeping the same unit coordinate.             *)
(* ------------------------------------------------------------------------- *)

let QFORM_LOCAL_PRECISION = prove
 (`!p n (a:num->int) e (x:num->int).
        prime p /\
        (!i. 1 <= i /\ i <= n ==> ~(&p pow (e + 1) divides &2 * a i)) /\
        ~(!i. 1 <= i /\ i <= n ==> &p divides x i) /\
        &p pow (2 * e + 1) divides isum(1..n) (\i. a i * x i pow 2)
        ==> !k. ?y:num->int.
                  ~(!i. 1 <= i /\ i <= n ==> &p divides y i) /\
                  &p pow k divides isum(1..n) (\i. a i * y i pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  SUBGOAL_THEN
   `!m. ?y:num->int.
        ~(&p divides y j) /\
        &p pow (2 * e + 1 + m) divides
        isum(1..n) (\i. (a:num->int) i * y i pow 2)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [EXISTS_TAC `x:num->int` THEN ASM_REWRITE_TAC[ADD_CLAUSES];
      FIRST_X_ASSUM(X_CHOOSE_THEN `y:num->int` STRIP_ASSUME_TAC) THEN
      REWRITE_TAC[ARITH_RULE `2 * e + 1 + SUC m = (2 * e + 1 + m) + 1`] THEN
      MATCH_MP_TAC SLP_STEP THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `y:num->int` STRIP_ASSUME_TAC o
    SPEC `k:num`) THEN
  EXISTS_TAC `y:num->int` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    MATCH_MP_TAC INT_DIVIDES_TRANS THEN
    EXISTS_TAC `(&p:int) pow (2 * e + 1 + k)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The ternary case.                                                         *)
(* ------------------------------------------------------------------------- *)

let SLP_ISUM_3 = prove
 (`!f. isum(1..3) f = f 1 + f 2 + f 3`,
  ASM_SMT_TAC[ISUM_CLAUSES_NUMSEG]);;

let TERNARY_LOCAL_PRECISION = prove
 (`!p a b c e x y z.
        prime p /\
        ~(&p pow (e + 1) divides &2 * a) /\
        ~(&p pow (e + 1) divides &2 * b) /\
        ~(&p pow (e + 1) divides &2 * c) /\
        ~(&p divides x /\ &p divides y /\ &p divides z) /\
        &p pow (2 * e + 1) divides (a * x pow 2 + b * y pow 2 + c * z pow 2)
        ==> !k. ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                        &p pow k divides
                        (a * x pow 2 + b * y pow 2 + c * z pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`p:num`; `3`; `\i. if i = 1 then a else if i = 2 then b else c:int`;
    `e:num`; `\i. if i = 1 then x else if i = 2 then y else z:int`]
   QFORM_LOCAL_PRECISION) THEN
  ASM_REWRITE_TAC[FORALL_3; SLP_ISUM_3; ARITH_EQ] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Local splitting of a quaternary form.                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A diagonal quaternary form a x^2 + b y^2 + c z^2 + d w^2 that is locally  *)
(* isotropic at p splits locally: for some t <> 0 the ternary forms          *)
(* <a, b, -t> and <c, d, t> are both locally isotropic at p (Serre, A Course *)
(* in Arithmetic, IV.3.2). Take M with p^M dividing none of 2a, ..., 2d, a   *)
(* primitive zero (x,y,z,w) modulo p^(4M+3) and s = a x^2 + b y^2. If        *)
(* p^(2M+1) does not divide s, then t = s: (x,y,1) is an exact zero of       *)
(* <a, b, -s>, and (z,w,1) is a zero of <c, d, s> modulo p^(4M+3), which     *)
(* lifts (TERNARY_LOCAL_PRECISION). Otherwise p^(2M+1) divides s and         *)
(* c z^2 + d w^2; then t = -c works if x and y are not both divisible by p,  *)
(* and t = a otherwise, with the exact zero (1,0,1) on one side.             *)
(* ------------------------------------------------------------------------- *)

let SQL_PPOW_DOUBLE = prove
 (`!p n t:int.
        prime p /\ ~(&p pow n divides t)
        ==> ~(&p pow (n + 1) divides &2 * t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `~(&p pow n divides (t:int))` THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  ASM_CASES_TAC `p = 2` THENL
   [UNDISCH_TAC `&p pow (n + 1) divides &2 * (t:int)` THEN
    ASM_SIMP_TAC[GSYM ADD1; INT_POW; INT_DIVIDES_LMUL2_EQ; INT_OF_NUM_EQ;
      ARITH_EQ];
    TRANS_TAC INT_DIVIDES_TRANS `(&p:int) pow (n + 1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ARITH_TAC;
      ASM_SMT_TAC[INT_COPRIME_DIVPROD; INT_COPRIME_LPOW; INT_PRIME_COPRIME_EQ;
        INT_PRIME; num_divides; DIVIDES_PRIME_PRIME; PRIME_2]]]);;

let SQL_COEFF_BOUND = prove
 (`!p a:int b:int c:int d:int.
        prime p /\ ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\ ~(d = &0)
        ==> ?M. !n. M <= n
                    ==> ~(&p pow n divides &2 * a) /\
                        ~(&p pow n divides &2 * b) /\
                        ~(&p pow n divides &2 * c) /\
                        ~(&p pow n divides &2 * d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `&2 * a * b * c * d:int`] SHC_POW_NOT_DIVIDES) THEN
  ASM_SIMP_TAC[PRIME_GE_2; INT_ENTIRE; INT_OF_NUM_EQ; ARITH_EQ] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:num` THEN
  DISCH_THEN(LABEL_TAC "M") THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!u:int. u divides a * b * c * d ==> ~(&p pow n divides &2 * u)`
   (fun th -> REPEAT CONJ_TAC THEN MATCH_MP_TAC th THEN
              CONV_TAC INTEGER_RULE) THEN
  ASM_SMT_TAC[INT_DIVIDES_TRANS; INT_DIVIDES_POW_LE_IMP; INT_DIVIDES_MUL_L]);;

let SQL_DIVIDES_TAIL = prove
 (`!n u v s t:int.
        n divides u + v /\ n divides u + v + s + t ==> n divides s + t`,
  CONV_TAC INTEGER_RULE);;

let SQL_DIVIDES_EQ_0 = prove
 (`!n u:int. u = &0 ==> n divides u`,
  SIMP_TAC[INT_DIVIDES_0]);;

let QUATERNARY_LOCAL_SPLIT = prove
 (`!p a b c d.
        prime p /\ ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\ ~(d = &0) /\
        (!k. ?x y z w. ~(&p divides x /\ &p divides y /\ &p divides z /\
                         &p divides w) /\
                       &p pow k divides
                       (a * x pow 2 + b * y pow 2 + c * z pow 2 +
                        d * w pow 2))
        ==> ?t. ~(t = &0) /\
                (!k. ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                             &p pow k divides
                             (a * x pow 2 + b * y pow 2 + --t * z pow 2)) /\
                (!k. ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                             &p pow k divides
                             (c * x pow 2 + d * y pow 2 + t * z pow 2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  MP_TAC(SPEC_ALL SQL_COEFF_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num` (LABEL_TAC "M")) THEN
  DISCH_THEN(MP_TAC o SPEC `4 * M + 3`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "prim") (LABEL_TAC "K")) THEN
  SUBGOAL_THEN `~(&p divides (&1:int))` ASSUME_TAC THENL
   [MATCH_MP_TAC SHO_PRIME_NDIV1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC
   `&p pow (2 * M + 1) divides (a:int) * x pow 2 + b * y pow 2`
  THENL
   [SUBGOAL_THEN
     `&p pow (2 * M + 1) divides (c:int) * z pow 2 + d * w pow 2`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SQL_DIVIDES_TAIL THEN
      MAP_EVERY EXISTS_TAC [`(a:int) * x pow 2`; `(b:int) * y pow 2`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_DIVIDES_TRANS THEN
      EXISTS_TAC `(&p:int) pow (4 * M + 3)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "M" (MP_TAC o SPEC `M + 1`) THEN
    ANTS_TAC THENL [ARITH_TAC; STRIP_TAC] THEN
    ASM_CASES_TAC `&p divides (x:int) /\ &p divides (y:int)` THENL
     [REMOVE_THEN "prim" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      EXISTS_TAC `a:int` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `k:num` THEN
        MAP_EVERY EXISTS_TAC [`&1:int`; `&0:int`; `&1:int`] THEN
        ASM_SMT_TAC[SQL_DIVIDES_EQ_0];
        MATCH_MP_TAC TERNARY_LOCAL_PRECISION THEN
        MAP_EVERY EXISTS_TAC [`M:num`; `z:int`; `w:int`; `&0:int`] THEN
        ASM_SMT_TAC[]];
      EXISTS_TAC `--c:int` THEN
      ASM_REWRITE_TAC[INT_NEG_EQ_0; INT_NEG_NEG] THEN CONJ_TAC THENL
       [MATCH_MP_TAC TERNARY_LOCAL_PRECISION THEN
        MAP_EVERY EXISTS_TAC [`M:num`; `x:int`; `y:int`; `&0:int`] THEN
        ASM_SMT_TAC[];
        X_GEN_TAC `k:num` THEN
        MAP_EVERY EXISTS_TAC [`&1:int`; `&0:int`; `&1:int`] THEN
        ASM_SMT_TAC[SQL_DIVIDES_EQ_0]]];
    EXISTS_TAC `(a:int) * x pow 2 + b * y pow 2` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[INT_DIVIDES_0];
      X_GEN_TAC `k:num` THEN
      MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `&1:int`] THEN
      ASM_SMT_TAC[SQL_DIVIDES_EQ_0];
      MATCH_MP_TAC TERNARY_LOCAL_PRECISION THEN
      MAP_EVERY EXISTS_TAC [`2 * M + 1`; `z:int`; `w:int`; `&1:int`] THEN
      ASM_SMT_TAC[SQL_PPOW_DOUBLE]]]);;

(* ------------------------------------------------------------------------- *)
(* Square classes and unit forms.                                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A number u = 1 modulo p (p odd) or modulo 8 (p = 2) is, modulo every      *)
(* power of p, the square of a number prime to p (Hensel: SQUARE_LIFT_ODD    *)
(* and SQUARE_LIFT_TWO).                                                     *)
(* ------------------------------------------------------------------------- *)

let SSK_UNIT_SQUARE = prove
 (`!p u:int.
        prime p /\ (u == &1) (mod (&p pow (if p = 2 then 3 else 1)))
        ==> !k. ?w:int. ~(&p divides w) /\ (w pow 2 == u) (mod (&p pow k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SHO_PRIME_NDIV1) THEN
  SUBGOAL_THEN `(u == &1) (mod (&p:int))` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:int == &1) (mod (&p pow (if p = 2 then 3 else 1)))` THEN
    COND_CASES_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `?w:int. (w pow 2 == u) (mod (&p pow (SUC k)))` MP_TAC THENL
   [UNDISCH_TAC `(u:int == &1) (mod (&p pow (if p = 2 then 3 else 1)))` THEN
    ASM_CASES_TAC `p = 2` THEN ASM_REWRITE_TAC[] THENL
     [CONV_TAC(LAND_CONV INT_REDUCE_CONV) THEN SIMP_TAC[SQUARE_LIFT_TWO];
      DISCH_THEN(K ALL_TAC) THEN MATCH_MP_TAC SQUARE_LIFT_ODD THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[INTEGER_RULE
       `(u:int == &1) (mod p)
        ==> (&1 pow 2 == u) (mod p) /\ (p divides u ==> p divides &1)`]];
    MATCH_MP_TAC MONO_EXISTS THEN REWRITE_TAC[INT_POW] THEN
    ASM_MESON_TAC[INTEGER_RULE
     `(w pow 2 == u) (mod (p * q)) /\ (u:int == &1) (mod p)
      ==> (w pow 2 == u) (mod q) /\ (p divides w ==> p divides &1)`]]);;

(* ------------------------------------------------------------------------- *)
(* If w^2 = u modulo p^k and p does not divide w, then (x,y,z) |->           *)
(* (w x,w y,z) takes primitive zeros of a x^2 + b y^2 + c z^2 modulo p^k     *)
(* to primitive zeros of a x^2 + b y^2 + c u z^2 modulo p^k.                 *)
(* ------------------------------------------------------------------------- *)

let SSK_SCALE_SQUARE = prove
 (`!p a b c u:int.
        prime p /\
        (!k. ?w:int. ~(&p divides w) /\ (w pow 2 == u) (mod (&p pow k))) /\
        (!k. ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                     &p pow k divides
                     (a * x pow 2 + b * y pow 2 + c * z pow 2))
        ==> !k. ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                        &p pow k divides
                        (a * x pow 2 + b * y pow 2 + (c * u) * z pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
    (X_CHOOSE_THEN `z:int` STRIP_ASSUME_TAC)) o SPEC `k:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `w:int` STRIP_ASSUME_TAC o SPEC `k:num`) THEN
  MAP_EVERY EXISTS_TAC [`w * x:int`; `w * y:int`; `z:int`] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ; INT_PRIME];
    MATCH_MP_TAC(INTEGER_RULE
     `!n w u a b c x1 y1 z1:int.
        (w pow 2 == u) (mod n) /\
        n divides (a * x1 pow 2 + b * y1 pow 2 + c * z1 pow 2)
        ==> n divides (a * (w * x1) pow 2 + b * (w * y1) pow 2 +
                       (c * u) * z1 pow 2)`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Square classes. Write t' r^2 = t u with u = 1 + p^e j (e = 3 for p = 2,   *)
(* e = 1 otherwise). Then u is a unit square modulo every power of p, so     *)
(* <a,b,t> isotropic at p gives <a,b,t u> = <a,b,t' r^2> isotropic at p,     *)
(* and SHC_LOCAL_TRANSFER with (x,y,z) |-> (x,y,r z) removes r^2.            *)
(* ------------------------------------------------------------------------- *)

let TERNARY_LOCAL_SQUARE_CLASS = prove
 (`!p a b t t' r.
        prime p /\ ~(a = &0) /\ ~(b = &0) /\ ~(t = &0) /\ ~(r = &0) /\
        (t' * r pow 2 == t) (mod (&p pow (if p = 2 then 3 else 1) * t)) /\
        (!k. ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                     &p pow k divides
                     (a * x pow 2 + b * y pow 2 + t * z pow 2))
        ==> !k. ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                        &p pow k divides
                        (a * x pow 2 + b * y pow 2 + t' * z pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `((t':int) * (r:int) pow 2 == t)
                (mod (&p pow (if p = 2 then 3 else 1) * t))` THEN
  REWRITE_TAC[int_congruent] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
  MP_TAC(SPECL [`p:num`; `&1 + &p pow (if p = 2 then 3 else 1) * d:int`]
    SSK_UNIT_SQUARE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_ACCEPT_TAC(INTEGER_RULE `!m d:int. (&1 + m * d == &1) (mod m)`);
    DISCH_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `t:int`;
                `&1 + &p pow (if p = 2 then 3 else 1) * d:int`]
    SSK_SCALE_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`p:num`;
      `\x:int y:int z:int.
         a * x pow 2 + b * y pow 2 +
         (t * (&1 + &p pow (if p = 2 then 3 else 1) * d)) * z pow 2`;
      `\x:int y:int z:int. a * x pow 2 + b * y pow 2 + t' * z pow 2`;
      `&1:int`; `&1:int`; `r:int`; `&1:int`] SHC_LOCAL_TRANSFER)) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [CONV_TAC INT_RING;
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    SPEC_TAC(`(&p:int) pow (if p = 2 then 3 else 1)`,`m:int`) THEN
    GEN_TAC THEN CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* Unit coefficients at an odd prime: TERNARY_LOCAL_HILBERT and              *)
(* HILBERT_SYMBOL_UNIT.                                                      *)
(* ------------------------------------------------------------------------- *)

let TERNARY_LOCAL_UNITS = prove
 (`!p a b c.
        prime p /\ ~(p = 2) /\
        ~(&p divides a) /\ ~(&p divides b) /\ ~(&p divides c)
        ==> !k. ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                        &p pow k divides
                        (a * x pow 2 + b * y pow 2 + c * z pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TERNARY_LOCAL_HILBERT) THEN
  ASM_SMT_TAC[INT_DIVIDES_0; HILBERT_SYMBOL_UNIT; INT_DIVIDES_RNEG;
    INT_PRIME_DIVPROD_EQ; INT_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* Integers with prescribed square classes.                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The Chinese remainder theorem for the classes inverse to a p modulo       *)
(* p^(e p), p in s, and Dirichlet's theorem for one of these classes.        *)
(* ------------------------------------------------------------------------- *)

let SDI_CRT_STEP = prove
 (`!u m n a:int.
        coprime(u,m) /\ coprime(m,n) /\ coprime(a,n)
        ==> ?w. coprime(w,n * m) /\ (w == u) (mod m) /\
                (a * w == &1) (mod n)`,
  INTEGER_TAC);;

let SDI_CONG_MUL_LEFT = prove
 (`!u v w m n:int.
        (u == v) (mod (n * m)) /\ (v == w) (mod m) ==> (u == w) (mod m)`,
  INTEGER_TAC);;

let SDI_CONG_INV_MUL = prove
 (`!u v a m n:int.
        (u == v) (mod (n * m)) /\ (a * v == &1) (mod n)
        ==> (a * u == &1) (mod n)`,
  INTEGER_TAC);;

let SDI_CRT = prove
 (`!(a:num->int) (e:num->num) s.
        FINITE s /\ (!p. p IN s ==> prime p) /\
        (!p. p IN s ==> coprime(a p,&p))
        ==> ?k:int. coprime(k,&(nproduct s (\p. p EXP e p))) /\
                    !x p. (x == k) (mod &(nproduct s (\p. p EXP e p))) /\
                          p IN s
                          ==> (a p * x == &1) (mod (&p pow e p))`,
  GEN_TAC THEN GEN_TAC THEN ONCE_REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[INT_COPRIME_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p0:num`; `s:num->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES; GSYM INT_OF_NUM_MUL;
               GSYM INT_OF_NUM_POW] THEN
  MP_TAC(ISPECL [`k:int`; `&(nproduct s (\p. p EXP e p)):int`;
                 `(&p0:int) pow e p0`; `(a:num->int) p0`] SDI_CRT_STEP) THEN
  ASM_SMT_TAC[INT_COPRIME_RPOW; num_coprime;
    COPRIME_NPRODUCT_EQ; COPRIME_LEXP; DISTINCT_PRIME_COPRIME;
    SDI_CONG_INV_MUL; SDI_CONG_MUL_LEFT]);;

let SDI_PRIME_CONG = prove
 (`!(a:num->int) (e:num->num) s.
        FINITE s /\ (!p. p IN s ==> prime p) /\
        (!p. p IN s ==> coprime(a p,&p))
        ==> ?q. prime q /\ ~(q IN s) /\
                !p. p IN s ==> (a p * &q == &1) (mod (&p pow e p))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `e:num->num` o MATCH_MP SDI_CRT) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ABBREV_TAC `M = nproduct s (\p. p EXP e p)` THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[NPRODUCT_EQ_0; EXP_EQ_0; PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `&M:int`] INT_CONG_NUM_EXISTS) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
  DISCH_THEN(X_CHOOSE_TAC `k0:num`) THEN
  MP_TAC(SPECL [`M:num`; `k0:num`] DIRICHLET) THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[num_coprime]] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!u v w:int. (u == v) (mod w) /\ coprime(v,w) ==> coprime(u,w)`) THEN
    EXISTS_TAC `k:int` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:num->bool` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] INFINITE_DIFF_FINITE)) THEN
  ASM_SMT_TAC[INFINITE_NONEMPTY; INT_CONG_TRANS; num_congruent]);;

(* ------------------------------------------------------------------------- *)
(* The main result. With tp p = p^m u (p not dividing u), N the product of  *)
(* the p^(m MOD 2) and N_p = N / p^(m MOD 2), take q prime outside s with    *)
(* sigma N_p u q == 1 modulo p^e for every p in s, t = sigma N q and         *)
(* r = p^(m DIV 2) u. (The bound variable sigma is renamed in the proof:    *)
(* Library/multiplicative.ml defines a constant sigma.)                      *)
(* ------------------------------------------------------------------------- *)

let SQUARE_CLASS_APPROXIMATION = prove
 (`!s (tp:num->int) sigma.
        FINITE s /\ 2 IN s /\ (!p. p IN s ==> prime p) /\
        (!p. p IN s ==> ~(tp p = &0)) /\ (sigma = &1 \/ sigma = --(&1))
        ==> ?t q. prime q /\ ~(q IN s) /\ &0 < sigma * t /\
                  (!l. prime l /\ ~(l IN s) /\ ~(l = q)
                       ==> ~(&l divides t)) /\
                  (!p. p IN s
                       ==> ?r. ~(r = &0) /\
                               (t * r pow 2 == tp p)
                               (mod (&p pow (if p = 2 then 3 else 1) *
                                     tp p)))`,
  MAP_EVERY X_GEN_TAC [`s:num->bool`; `tp:num->int`; `sg:int`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!p. p IN s ==> ?k b. (tp:num->int) p = &p pow k * b /\ ~(&p divides b)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_PPOW_EXTRACT THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num->num` (X_CHOOSE_THEN `u:num->int`
    (LABEL_TAC "mu")) o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  MP_TAC(ISPECL
   [`\p. sg * &(nproduct (s DELETE p) (\i. i EXP (m i MOD 2))) *
         (u:num->int) p`;
    `\p:num. if p = 2 then 3 else (1:num)`; `s:num->bool`]
   SDI_PRIME_CONG) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    REWRITE_TAC[INT_COPRIME_LMUL] THEN ASM_SMT_TAC[INT_COPRIME_LNEG;
      INT_COPRIME_1; num_coprime; COPRIME_NPRODUCT_EQ; FINITE_DELETE;
      COPRIME_LEXP; DISTINCT_PRIME_COPRIME; INT_COPRIME_SYM;
      INT_PRIME_COPRIME_EQ; INT_PRIME];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q")))) THEN
  MAP_EVERY EXISTS_TAC
   [`sg * &(nproduct s (\i. i EXP (m i MOD 2))) * &q:int`; `q:num`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[INT_OF_NUM_MUL; LT_MULT; NPRODUCT_EQ_0; EXP_EQ_0;
      PRIME_IMP_NZ];
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[INT_MUL_LNEG; INT_MUL_LID; INT_DIVIDES_RNEG; INT_OF_NUM_MUL;
      GSYM num_divides] THEN
    ASM_SMT_TAC[PRIME_DIVPROD_EQ; PRIME_COPRIME_EQ; COPRIME_NPRODUCT_EQ;
      COPRIME_REXP;
      DISTINCT_PRIME_COPRIME];
    ALL_TAC] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  REMOVE_THEN "q" (MP_TAC o SPEC `p:num`) THEN
  REMOVE_THEN "mu" (MP_TAC o SPEC `p:num`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_TAC `d:int` o REWRITE_RULE[int_congruent]) THEN
  ASM_SIMP_TAC[GSYM NPRODUCT_DELETE] THEN
  EXISTS_TAC `(&p:int) pow (m (p:num) DIV 2) * (u:num->int) p` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[INT_ENTIRE; INT_POW_EQ_0; PRIME_IMP_NZ; INT_DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&p:int) pow m p =
                &p pow (m p MOD 2) * (&p pow (m p DIV 2)) pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_POW_POW; GSYM INT_POW_ADD] THEN AP_TERM_TAC THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW; int_congruent] THEN
  EXISTS_TAC `d:int` THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  SPEC_TAC(`(&p:int) pow (if p = 2 then 3 else 1)`, `E:int`) THEN
  SPEC_TAC(`(&p:int) pow (m (p:num) MOD 2)`, `A0:int`) THEN
  SPEC_TAC(`(&p:int) pow (m (p:num) DIV 2)`, `A1:int`) THEN
  SPEC_TAC(`&(nproduct (s DELETE p) (\i. i EXP (m i MOD 2))):int`,
           `N1:int`) THEN
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The Hasse-Minkowski theorem for diagonal quaternary forms.                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A sign for the auxiliary coefficient t: if sg * t > 0, both <a,b,-t> and  *)
(* <c,d,t> are indefinite.                                                   *)
(* ------------------------------------------------------------------------- *)

let SH4_SIGN = prove
 (`!a:int b:int c:int d:int.
        ~(&0 < a /\ &0 < b /\ &0 < c /\ &0 < d) /\
        ~(a < &0 /\ b < &0 /\ c < &0 /\ d < &0)
        ==> ?sg:int.
              (sg = &1 \/ sg = --(&1)) /\
              !t:int. &0 < sg * t
                      ==> ~(&0 < a /\ &0 < b /\ &0 < --t) /\
                          ~(a < &0 /\ b < &0 /\ --t < &0) /\
                          ~(&0 < c /\ &0 < d /\ &0 < t) /\
                          ~(c < &0 /\ d < &0 /\ t < &0)`,
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Zeros (x,y,z) of <a,b,-t> and (u,v,w) of <c,d,t> give a zero of f.        *)
(* ------------------------------------------------------------------------- *)

let SH4_COMBINE = prove
 (`!a:int b:int c:int d:int t:int x:int y:int z:int u:int v:int w:int.
        ~(t = &0) /\
        ~(x = &0 /\ y = &0 /\ z = &0) /\
        a * x pow 2 + b * y pow 2 + --t * z pow 2 = &0 /\
        ~(u = &0 /\ v = &0 /\ w = &0) /\
        c * u pow 2 + d * v pow 2 + t * w pow 2 = &0
        ==> ?x y z w. ~(x = &0 /\ y = &0 /\ z = &0 /\ w = &0) /\
                      a * x pow 2 + b * y pow 2 + c * z pow 2 +
                      d * w pow 2 = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "e1") (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "e2"))))) THEN
  ASM_CASES_TAC `z:int = &0` THENL
   [MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `&0:int`; `&0:int`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `w:int = &0` THENL
   [MAP_EVERY EXISTS_TAC [`&0:int`; `&0:int`; `u:int`; `v:int`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x * w:int`; `y * w:int`; `u * z:int`; `v * z:int`]
  THEN CONJ_TAC THENL
   [ASM_SMT_TAC[INT_ENTIRE; INT_POW_EQ_0];
    REMOVE_THEN "e1" MP_TAC THEN REMOVE_THEN "e2" MP_TAC THEN
    CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* A ternary form <a,b,c> has a nontrivial integer zero if it is indefinite, *)
(* has the local zeros of <a,b,u_p> and c in the square class of u_p at the  *)
(* primes p of s (with 2 in s), and a, b, c are units at the other primes    *)
(* except q.                                                                 *)
(* ------------------------------------------------------------------------- *)

let SH4_CONG_NEG = INTEGER_RULE
 `!t r u m:int.
        (t * r pow 2 == u) (mod (m * u))
        ==> (--t * r pow 2 == --u) (mod (m * --u))`;;

let SH4_DIVIDES4 = INTEGER_RULE
 `!a b c d:int.
        a divides (a * b * c * d) /\ b divides (a * b * c * d) /\
        c divides (a * b * c * d) /\ d divides (a * b * c * d)`;;

let SH4_TERNARY = prove
 (`!a:int b:int c:int n:int q:num s:num->bool u:num->int.
        (!p. p IN s
             ==> prime p /\ ~(u p = &0) /\
                 (!k. ?x y z. ~(&p divides x /\ &p divides y /\
                                &p divides z) /\
                              &p pow k divides
                              (a * x pow 2 + b * y pow 2 + u p * z pow 2)) /\
                 ?r. ~(r = &0) /\
                     (c * r pow 2 == u p)
                     (mod (&p pow (if p = 2 then 3 else 1) * u p))) /\
        (!p. prime p /\ &p divides n ==> p IN s) /\
        (!p. prime p /\ ~(p IN s) /\ ~(p = q) ==> ~(&p divides c)) /\
        a divides n /\ b divides n /\
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\ prime q /\ 2 IN s /\
        ~(&0 < a /\ &0 < b /\ &0 < c) /\ ~(a < &0 /\ b < &0 /\ c < &0)
        ==> ?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                    a * x pow 2 + b * y pow 2 + c * z pow 2 = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s") (CONJUNCTS_THEN2
   (LABEL_TAC "n") (CONJUNCTS_THEN2 (LABEL_TAC "c") STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!p k. prime p /\ ~(p = q)
          ==> ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                      &p pow k divides
                      (a * x pow 2 + b * y pow 2 + c * z pow 2)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `(p:num) IN s` THENL
     [ASM_SMT_TAC[TERNARY_LOCAL_SQUARE_CLASS];
      SPEC_TAC(`k:num`,`k:num`) THEN MATCH_MP_TAC TERNARY_LOCAL_UNITS THEN
      ASM_MESON_TAC[INT_DIVIDES_TRANS]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HASSE_MINKOWSKI_TERNARY_FINITE] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `p:num = q` THENL
   [ASM_SIMP_TAC[TERNARY_LOCAL_RECIPROCITY];
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `k:num`]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Sufficiency.                                                              *)
(* ------------------------------------------------------------------------- *)

let SH4_SUFFICIENT = prove
 (`!a:int b:int c:int d:int.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\ ~(d = &0) /\
        ~(&0 < a /\ &0 < b /\ &0 < c /\ &0 < d) /\
        ~(a < &0 /\ b < &0 /\ c < &0 /\ d < &0) /\
        (!p k. prime p
               ==> ?x y z w. ~(&p divides x /\ &p divides y /\
                               &p divides z /\ &p divides w) /\
                             &p pow k divides
                             (a * x pow 2 + b * y pow 2 + c * z pow 2 +
                              d * w pow 2))
        ==> ?x y z w. ~(x = &0 /\ y = &0 /\ z = &0 /\ w = &0) /\
                      a * x pow 2 + b * y pow 2 + c * z pow 2 +
                      d * w pow 2 = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(GEN `p:num`
   (SPEC_ALL (REWRITE_RULE[IMP_CONJ] QUATERNARY_LOCAL_SPLIT))) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tp:num->int` (LABEL_TAC "tp") o
    ONCE_REWRITE_RULE[SKOLEM_THM] o
    ONCE_REWRITE_RULE[RIGHT_IMP_EXISTS_THM]) THEN
  MP_TAC(SPECL [`a * b * c * d:int`; `2`] STL_PRIMES_FINITE) THEN
  ASM_REWRITE_TAC[INT_ENTIRE; PRIME_2] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sp") (CONJUNCTS_THEN2 (LABEL_TAC "n")
     ASSUME_TAC)))) THEN
  MP_TAC(SPEC_ALL SH4_SIGN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:int`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sg"))) THEN
  MP_TAC(SPECL [`s:num->bool`; `tp:num->int`; `sg:int`]
    SQUARE_CLASS_APPROXIMATION) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int` (X_CHOOSE_THEN `q:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "r"))))))) THEN
  USE_THEN "sg" (MP_TAC o SPEC `t:int`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `~(t:int = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL SH4_DIVIDES4) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `--t:int`; `a * b * c * d:int`; `q:num`;
                `s:num->bool`; `\p. --((tp:num->int) p)`] SH4_TERNARY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[INT_DIVIDES_RNEG; SH4_CONG_NEG];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
   (X_CHOOSE_THEN `z:int` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`c:int`; `d:int`; `t:int`; `a * b * c * d:int`; `q:num`;
                `s:num->bool`; `tp:num->int`] SH4_TERNARY) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int`
   (X_CHOOSE_THEN `w:int` STRIP_ASSUME_TAC))) THEN
  ASM_SIMP_TAC[SH4_COMBINE]);;

(* ------------------------------------------------------------------------- *)
(* Necessity: a zero divided by the gcd of its entries is primitive at every *)
(* prime, and a definite form has no nontrivial zero.                        *)
(* ------------------------------------------------------------------------- *)

let SH4_GCD4_EXISTS = INTEGER_RULE
 `!u:int v:int w:int s:int.
     ?u' v' w' s'. u = gcd(gcd(u,v),gcd(w,s)) * u' /\
                   v = gcd(gcd(u,v),gcd(w,s)) * v' /\
                   w = gcd(gcd(u,v),gcd(w,s)) * w' /\
                   s = gcd(gcd(u,v),gcd(w,s)) * s'`;;

let SH4_GCD4_COPRIME = INTEGER_RULE
 `!u:int v:int w:int s:int u':int v':int w':int s':int q:int.
     ~(gcd(gcd(u,v),gcd(w,s)) = &0) /\
     u = gcd(gcd(u,v),gcd(w,s)) * u' /\
     v = gcd(gcd(u,v),gcd(w,s)) * v' /\
     w = gcd(gcd(u,v),gcd(w,s)) * w' /\
     s = gcd(gcd(u,v),gcd(w,s)) * s' /\
     q divides u' /\ q divides v' /\ q divides w' /\ q divides s'
     ==> q divides &1`;;

let SH4_PRIMITIVE_PART = prove
 (`!u:int v:int w:int s:int.
        ~(u = &0 /\ v = &0 /\ w = &0 /\ s = &0)
        ==> ?g u' v' w' s'.
              ~(g = &0) /\ u = g * u' /\ v = g * v' /\ w = g * w' /\
              s = g * s' /\
              !q. q divides u' /\ q divides v' /\ q divides w' /\
                  q divides s'
                  ==> q divides &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `gcd(gcd(u,v),gcd(w,s)):int` THEN
  ASM_SMT_TAC[SH4_GCD4_EXISTS; SH4_GCD4_COPRIME]);;

let SH4_PRIMITIVE = prove
 (`!a:int b:int c:int d:int x:int y:int z:int w:int.
        ~(x = &0 /\ y = &0 /\ z = &0 /\ w = &0) /\
        a * x pow 2 + b * y pow 2 + c * z pow 2 + d * w pow 2 = &0
        ==> ?x' y' z' w'.
              (!p. prime p
                   ==> ~(&p divides x' /\ &p divides y' /\ &p divides z' /\
                         &p divides w')) /\
              a * x' pow 2 + b * y' pow 2 + c * z' pow 2 +
              d * w' pow 2 = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP SH4_PRIMITIVE_PART)
                             ASSUME_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:int`; `u:int`; `v:int`; `r:int`; `s:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`u:int`; `v:int`; `r:int`; `s:int`] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[num_divides; DIVIDES_ONE; PRIME_1];
    MATCH_MP_TAC(INT_RING
     `!g:int. ~(g = &0) /\
              a * (g * u) pow 2 + b * (g * v) pow 2 + c * (g * r) pow 2 +
              d * (g * s) pow 2 = &0
              ==> a * u pow 2 + b * v pow 2 + c * r pow 2 +
                  d * s pow 2 = &0`) THEN
    EXISTS_TAC `g:int` THEN ASM_REWRITE_TAC[]]);;

let SH4_POS_TERM = prove
 (`!a:int x:int.
        &0 < a ==> &0 <= a * x pow 2 /\ (&0 < a * x pow 2 <=> ~(x = &0))`,
  ASM_SMT_TAC[INT_LT_MUL_EQ;
    INT_LT_POW_2]);;

let SH4_POSITIVE = prove
 (`!a:int b:int c:int d:int x:int y:int z:int w:int.
        &0 < a /\ &0 < b /\ &0 < c /\ &0 < d /\
        ~(x = &0 /\ y = &0 /\ z = &0 /\ w = &0)
        ==> &0 < a * x pow 2 + b * y pow 2 + c * z pow 2 + d * w pow 2`,
  ASM_SMT_TAC[SH4_POS_TERM]);;

let SH4_NECESSARY = prove
 (`!a:int b:int c:int d:int.
        (?x y z w. ~(x = &0 /\ y = &0 /\ z = &0 /\ w = &0) /\
                   a * x pow 2 + b * y pow 2 + c * z pow 2 +
                   d * w pow 2 = &0)
        ==> ~(&0 < a /\ &0 < b /\ &0 < c /\ &0 < d) /\
            ~(a < &0 /\ b < &0 /\ c < &0 /\ d < &0) /\
            (!p k. prime p
                   ==> ?x y z w. ~(&p divides x /\ &p divides y /\
                                   &p divides z /\ &p divides w) /\
                                 &p pow k divides
                                 (a * x pow 2 + b * y pow 2 + c * z pow 2 +
                                  d * w pow 2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
   (X_CHOOSE_THEN `z:int` (X_CHOOSE_THEN `w:int` STRIP_ASSUME_TAC)))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[SH4_POSITIVE];
    STRIP_TAC THEN
    MP_TAC(SPECL [`--a:int`; `--b:int`; `--c:int`; `--d:int`; `x:int`;
                  `y:int`; `z:int`; `w:int`] SH4_POSITIVE) THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[SH4_PRIMITIVE; INT_DIVIDES_0]]);;

(* ------------------------------------------------------------------------- *)
(* The Hasse-Minkowski theorem for diagonal quaternary forms.                *)
(* ------------------------------------------------------------------------- *)

let HASSE_MINKOWSKI_QUATERNARY = prove
 (`!a b c d.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\ ~(d = &0)
        ==> ((?x y z w. ~(x = &0 /\ y = &0 /\ z = &0 /\ w = &0) /\
                        a * x pow 2 + b * y pow 2 + c * z pow 2 +
                        d * w pow 2 = &0) <=>
             ~(&0 < a /\ &0 < b /\ &0 < c /\ &0 < d) /\
             ~(a < &0 /\ b < &0 /\ c < &0 /\ d < &0) /\
             (!p k. prime p
                    ==> ?x y z w. ~(&p divides x /\ &p divides y /\
                                    &p divides z /\ &p divides w) /\
                                  &p pow k divides
                                  (a * x pow 2 + b * y pow 2 + c * z pow 2 +
                                   d * w pow 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[SH4_NECESSARY];
    STRIP_TAC THEN MATCH_MP_TAC SH4_SUFFICIENT THEN ASM_REWRITE_TAC[]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_quaternary_iface;;
type_invention_error := ellport_quaternary_tie;;
