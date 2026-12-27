(* ========================================================================= *)
(* Isotropy of diagonal quadratic forms a_1 x_1^2 + ... + a_n x_n^2 with     *)
(* integer coefficients, over Q and at a prime, in any number of variables.  *)
(*                                                                           *)
(* The form is isotropic over Q if it has a nontrivial integer zero          *)
(* (qform_isotropic), and at a prime p if for every k it has a zero modulo   *)
(* p^k with the coordinates not all divisible by p (qform_local_isotropic).  *)
(* A form that is isotropic over Q has a zero whose coordinates have no      *)
(* common prime factor (QFORM_PRIMITIVE), so it is isotropic at every prime  *)
(* (QFORM_ISOTROPIC_IMP_LOCAL). Isotropy at p only depends on the square     *)
(* class at p of each coefficient (QFORM_LOCAL_SQUARE_CLASS).                *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 64 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/quaternary.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_hasseminkowski_iface = !the_interface;;
let ellport_hasseminkowski_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Isotropy of diagonal forms over Q and at a prime.                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Diagonal quadratic forms a_1 x_1^2 + ... + a_n x_n^2 with integer         *)
(* coefficients a:num->int: isotropic over Q (a nontrivial integer zero),    *)
(* and at a prime p (for every k a zero modulo p^k with the coordinates not  *)
(* all divisible by p).                                                      *)
(* ------------------------------------------------------------------------- *)

let qform_isotropic = new_definition
 `qform_isotropic n (a:num->int) <=>
        ?x:num->int. ~(!i. 1 <= i /\ i <= n ==> x i = &0) /\
                     isum(1..n) (\i. a i * x i pow 2) = &0`;;

let qform_local_isotropic = new_definition
 `qform_local_isotropic p n (a:num->int) <=>
        !k. ?x:num->int. ~(!i. 1 <= i /\ i <= n ==> &p divides x i) /\
                         &p pow k divides isum(1..n) (\i. a i * x i pow 2)`;;

(* ------------------------------------------------------------------------- *)
(* Four variables.                                                           *)
(* ------------------------------------------------------------------------- *)

let SQB_ISUM_4 = prove
 (`!f. isum(1..4) f = f 1 + f 2 + f 3 + f 4`,
  GEN_TAC THEN
  REWRITE_TAC[num_CONV `4`; num_CONV `3`; num_CONV `2`; ISUM_CLAUSES_NUMSEG;
              ISUM_SING_NUMSEG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[INT_ADD_ASSOC]);;

let QFORM_ISOTROPIC_4 = prove
 (`!a:num->int.
        qform_isotropic 4 a <=>
        ?x y z w. ~(x = &0 /\ y = &0 /\ z = &0 /\ w = &0) /\
                  a 1 * x pow 2 + a 2 * y pow 2 + a 3 * z pow 2 +
                  a 4 * w pow 2 = &0`,
  GEN_TAC THEN REWRITE_TAC[qform_isotropic; FORALL_4; SQB_ISUM_4] THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN
    DISCH_TAC THEN
    EXISTS_TAC
     `\i. if i = 1 then x else if i = 2 then y else if i = 3 then z
          else w:int` THEN
    ASM_REWRITE_TAC[ARITH_EQ]]);;

let QFORM_LOCAL_ISOTROPIC_4 = prove
 (`!p a:num->int.
        qform_local_isotropic p 4 a <=>
        !k. ?x y z w. ~(&p divides x /\ &p divides y /\ &p divides z /\
                        &p divides w) /\
                      &p pow k divides
                      (a 1 * x pow 2 + a 2 * y pow 2 + a 3 * z pow 2 +
                       a 4 * w pow 2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[qform_local_isotropic; FORALL_4; SQB_ISUM_4] THEN
  AP_TERM_TAC THEN ABS_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN
    DISCH_TAC THEN
    EXISTS_TAC
     `\i. if i = 1 then x else if i = 2 then y else if i = 3 then z
          else w:int` THEN
    ASM_REWRITE_TAC[ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Primitive zeros, and the easy direction.                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Dividing a zero by a common factor of its coordinates.                    *)
(* ------------------------------------------------------------------------- *)

let SQM_ZERO_DIVIDE = prove
 (`!n a:num->int x y d.
        ~(d = &0) /\
        (!i. 1 <= i /\ i <= n ==> x i = d * y i) /\
        isum(1..n) (\i. a i * x i pow 2) = &0
        ==> isum(1..n) (\i. a i * y i pow 2) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `d pow 2 * isum(1..n) (\i. (a:num->int) i * y i pow 2) =
    isum(1..n) (\i. a i * x i pow 2)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ_NUMSEG THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    CONV_TAC INT_RING;
    ASM_REWRITE_TAC[INT_ENTIRE; INT_POW_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* A zero with a nonzero coordinate j of least absolute value is primitive. *)
(* ------------------------------------------------------------------------- *)

let QFORM_PRIMITIVE = prove
 (`!n a:num->int.
        qform_isotropic n a
        ==> ?x:num->int.
              (!p. prime p ==> ~(!i. 1 <= i /\ i <= n ==> &p divides x i)) /\
              isum(1..n) (\i. a i * x i pow 2) = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qform_isotropic] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->int` (CONJUNCTS_THEN2
    (MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `\N. ?y:num->int. ~(y j = &0) /\ abs(y j) = &N /\
                    isum(1..n) (\i. a i * y i pow 2) = &0` num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `abs((x:num->int) j)` INT_OF_NUM_EXISTS) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `y:num->int` STRIP_ASSUME_TAC) (LABEL_TAC "min"))) THEN
  EXISTS_TAC `y:num->int` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[int_divides; RIGHT_IMP_EXISTS_THM;
                                   SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->int` (LABEL_TAC "z")) THEN
  SUBGOAL_THEN `(y:num->int) j = &p * z j` ASSUME_TAC THENL
   [USE_THEN "z" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((z:num->int) j = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `abs((z:num->int) j)` INT_OF_NUM_EXISTS) THEN
  REWRITE_TAC[INT_ABS_POS] THEN DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
  REMOVE_THEN "min" (MP_TAC o SPEC `M:num`) THEN REWRITE_TAC[NOT_IMP] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    UNDISCH_TAC `abs((y:num->int) j) = &N` THEN
    ASM_REWRITE_TAC[INT_ABS_MUL; INT_ABS_NUM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_LT] THEN
    MATCH_MP_TAC(ARITH_RULE
     `!M p. 2 * M <= p * M /\ ~(M = 0) ==> M < p * M`) THEN
    ASM_SMT_TAC[LE_MULT_RCANCEL; PRIME_GE_2];
    EXISTS_TAC `z:num->int` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SQM_ZERO_DIVIDE THEN
    MAP_EVERY EXISTS_TAC [`y:num->int`; `&p:int`] THEN
    ASM_SIMP_TAC[INT_OF_NUM_EQ; PRIME_IMP_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* The easy direction of the Hasse-Minkowski theorem, at the primes.         *)
(* ------------------------------------------------------------------------- *)

let QFORM_ISOTROPIC_IMP_LOCAL = prove
 (`!p n a:num->int.
        prime p /\ qform_isotropic n a ==> qform_local_isotropic p n a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:num->int` STRIP_ASSUME_TAC o
    MATCH_MP QFORM_PRIMITIVE)) THEN
  ASM_SMT_TAC[qform_local_isotropic; INT_DIVIDES_0]);;

(* ------------------------------------------------------------------------- *)
(* Square classes in any number of variables.                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Square classes in any number of variables.                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* If u' = u modulo p^e (e = 3 for p = 2, e = 1 otherwise) with u prime to   *)
(* p, then u' w^2 = u modulo every power of p for some w prime to p: with    *)
(* u' s = 1 modulo p^(k+e), u s = 1 modulo p^e is a unit square modulo p^k   *)
(* (SSK_UNIT_SQUARE).                                                        *)
(* ------------------------------------------------------------------------- *)

let SQ5_UNIT_RATIO = prove
 (`!p (u:int) (u':int).
        prime p /\ ~(&p divides u) /\
        (u' == u) (mod (&p pow (if p = 2 then 3 else 1)))
        ==> !k. ?w:int. ~(&p divides w) /\
                        (u' * w pow 2 == u) (mod (&p pow k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:num` THEN
  SUBGOAL_THEN `(&p:int) divides &p pow (if p = 2 then 3 else 1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_DIVIDES_POW_LE_IMP];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&p divides (u':int))` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGER_RULE
     `(uu':int == uu) (mod m) /\ q divides m /\ q divides uu'
      ==> q divides uu`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`u':int`; `&1:int`;
                `(&p:int) pow k * &p pow (if p = 2 then 3 else 1)`]
    INT_CONG_SOLVE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[INT_POW_ADD; INT_COPRIME_RPOW; INT_COPRIME_SYM;
     INT_PRIME_COPRIME_EQ; INT_PRIME];
    DISCH_THEN(X_CHOOSE_TAC `s:int`)] THEN
  MP_TAC(SPECL [`p:num`; `u * s:int`] SSK_UNIT_SQUARE) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[INTEGER_RULE
     `(u':int == u) (mod m) /\ (u' * s == &1) (mod (q * m))
      ==> (u * s == &1) (mod m)`];
    DISCH_THEN(X_CHOOSE_THEN `w:int` STRIP_ASSUME_TAC o SPEC `k:num`)] THEN
  EXISTS_TAC `w:int` THEN
  ASM_MESON_TAC[INTEGER_RULE
   `(w pow 2 == u * s:int) (mod q) /\ (u' * s == &1) (mod (q * m))
    ==> (u' * w pow 2 == u) (mod q)`]);;

(* ------------------------------------------------------------------------- *)
(* Changing one coefficient and one coordinate of a diagonal form.           *)
(* ------------------------------------------------------------------------- *)

let SQ5_ISUM_UPDATE = prove
 (`!n (a:num->int) (x:num->int) j (c:int) (y:int).
        1 <= j /\ j <= n
        ==> isum(1..n) (\i. (if i = j then c else a i) *
                            (if i = j then y else x i) pow 2) =
            isum(1..n) (\i. a i * x i pow 2) +
            (c * y pow 2 - a j * x j pow 2)`,
  REPEAT STRIP_TAC THEN TRANS_TAC EQ_TRANS `isum(1..n) (\i. (a:num->int) i *
    (x:num->int) i pow 2 + (if i = j then (c:int) * y pow 2 - a j * x j pow 2
    else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ_NUMSEG THEN ASM_SMT_TAC[];
    ASM_SIMP_TAC[ISUM_ADD_NUMSEG; ISUM_DELTA; IN_NUMSEG]]);;

(* ------------------------------------------------------------------------- *)
(* Local isotropy only depends on the square class of a coefficient. Write   *)
(* a_j = p^v u and c = p^v u' with u' = u modulo p^e; with u' w^2 = u modulo *)
(* p^k, replacing x_j by w x_j takes primitive zeros of the old form modulo  *)
(* p^k to primitive zeros of the new one.                                    *)
(* ------------------------------------------------------------------------- *)

let QFORM_LOCAL_SQUARE_CLASS = prove
 (`!p n (a:num->int) j c v.
        prime p /\ 1 <= j /\ j <= n /\ ~(a j = &0) /\
        &p pow v divides a j /\ ~(&p pow (v + 1) divides a j) /\
        (c == a j) (mod (&p pow (v + (if p = 2 then 3 else 1)))) /\
        qform_local_isotropic p n a
        ==> qform_local_isotropic p n (\i. if i = j then c else a i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `&p pow v divides (a:num->int) j` THEN
  DISCH_THEN(X_CHOOSE_TAC `u:int` o REWRITE_RULE[int_divides]) THEN
  SUBGOAL_THEN `~(&p divides (u:int))` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_POW_ADD; INT_POW_1; INTEGER_RULE
     `(q:int) divides w ==> m * q divides m * w`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?u':int. c = &p pow v * u' /\
             (u' == u) (mod (&p pow (if p = 2 then 3 else 1)))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(c == (a:num->int) j) (mod (&p pow (v + (if p = 2 then 3 else 1))))` THEN
    ASM_REWRITE_TAC[INT_POW_ADD; int_congruent] THEN
    DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
    EXISTS_TAC `u + &p pow (if p = 2 then 3 else 1) * d:int` THEN
    CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `d:int`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `qform_local_isotropic p n (a:num->int)` THEN
  REWRITE_TAC[qform_local_isotropic] THEN
  DISCH_TAC THEN X_GEN_TAC `k:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:num->int` STRIP_ASSUME_TAC o
    SPEC `k:num`) THEN
  MP_TAC(SPEC_ALL SQ5_UNIT_RATIO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `w:int` STRIP_ASSUME_TAC o SPEC `k:num`)] THEN
  EXISTS_TAC `\i. if i = j then w * (x:num->int) j else x i` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[INT_PRIME_DIVPROD_EQ; INT_PRIME];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `a:num->int`; `x:num->int`; `j:num`; `c:int`;
                 `w * (x:num->int) j`] SQ5_ISUM_UPDATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!m q s cc aa uu uu' ww zz:int.
      m divides s /\ (uu' * ww pow 2 == uu) (mod m) /\
      cc = q * uu' /\ aa = q * uu
      ==> m divides (s + (cc * (ww * zz) pow 2 - aa * zz pow 2))`) THEN
  MAP_EVERY EXISTS_TAC [`(&p:int) pow v`; `u:int`; `u':int`] THEN
  ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_hasseminkowski_iface;;
type_invention_error := ellport_hasseminkowski_tie;;
