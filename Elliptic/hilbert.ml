(* ========================================================================= *)
(* Hilbert symbols over Q and Hilbert's reciprocity law. The Hilbert symbol  *)
(* (a,b)_p is defined by local solvability: it is 1 if a x^2 + b y^2 = z^2   *)
(* has, modulo every power of p, a zero with x, y, z not all divisible by p, *)
(* and -1 otherwise. The explicit formulas at odd primes                     *)
(* (HILBERT_SYMBOL_ODD, with Legendre symbols) and at 2                      *)
(* (HILBERT_SYMBOL_TWO) give bilinearity (HILBERT_SYMBOL_MUL), and with      *)
(* quadratic reciprocity the product formula over all places                 *)
(* (HILBERT_RECIPROCITY).                                                    *)
(*                                                                           *)
(* For diagonal ternary forms, local isotropy at p is a Hilbert symbol       *)
(* condition (TERNARY_LOCAL_HILBERT), so any one place may be dropped from   *)
(* the Hasse-Minkowski theorem (TERNARY_LOCAL_RECIPROCITY,                   *)
(* TERNARY_REAL_RECIPROCITY, HASSE_MINKOWSKI_TERNARY_FINITE).                *)
(* ========================================================================= *)
(* Pruned for this repository: 114 of 117 theorems of this file are kept.    *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/genocchi2.ml";;
needs "Elliptic/legendre.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_hilbert_iface = !the_interface;;
let ellport_hilbert_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Hilbert symbol.                                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The Hilbert symbol (a,b)_p of nonzero integers at a prime p: &1 if the    *)
(* conic a x^2 + b y^2 = z^2 has a zero modulo every power of p with x, y, z *)
(* not all divisible by p (a nontrivial p-adic zero), and --(&1) otherwise.  *)
(* ------------------------------------------------------------------------- *)

let hilbert_symbol = new_definition
 `hilbert_symbol p (a:int) (b:int) =
        if !k. ?x y z:int.
                 ~(&p divides x /\ &p divides y /\ &p divides z) /\
                 &p pow k divides (a * x pow 2 + b * y pow 2 - z pow 2)
        then (&1:int) else --(&1)`;;

(* ------------------------------------------------------------------------- *)
(* Square roots modulo prime powers.                                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Square roots modulo the powers of an odd prime p for c prime to p         *)
(* (SQUARE_LIFT_ODD), and modulo the powers of 2 for c = 1 (mod 8)           *)
(* (SQUARE_LIFT_TWO), from QUADRATIC_RESIDUE_MODULO_ODD_POWER and            *)
(* QUADRATIC_RESIDUE_MODULO_POWER_2 (Library/primitive.ml) applied to a      *)
(* natural number congruent to c.                                            *)
(* ------------------------------------------------------------------------- *)

let SQUARE_LIFT_ODD = prove
 (`!p c k. prime p /\ ~(p = 2) /\ ~(&p divides c) /\
          (?w:int. (w pow 2 == c) (mod &p))
          ==> ?w:int. (w pow 2 == c) (mod (&p pow k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[INT_POW; INT_CONG_MOD_1] THEN
  MP_TAC(SPECL [`c:int`; `(&p:int) pow k`] INT_CONG_NUM_EXISTS) THEN
  ASM_SIMP_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN `(&n == c:int) (mod &p)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
     `(x:int == y) (mod n) ==> m divides n ==> (x == y) (mod m)`)) THEN
    ASM_SIMP_TAC[INT_DIVIDES_RPOW; INT_DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `n:num`; `k:num`]
    QUADRATIC_RESIDUE_MODULO_ODD_POWER) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_POWER_RESIDUE; GSYM INT_OF_NUM_POW] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ; num_divides] THEN
    ASM_MESON_TAC[INTEGER_RULE
     `!p n c:int. (n == c) (mod p) ==> (p divides n <=> p divides c)`];
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE)] THEN
  ANTS_TAC THENL
   [EXISTS_TAC `w:int` THEN
    MAP_EVERY UNDISCH_TAC
     [`(w pow 2 == c:int) (mod &p)`; `(&n == c:int) (mod &p)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:int` THEN
    UNDISCH_TAC `(&n == c:int) (mod (&p pow k))` THEN
    CONV_TAC INTEGER_RULE]);;

let SQUARE_LIFT_TWO = prove
 (`!c:int k. (c == &1) (mod &8) ==> ?w:int. (w pow 2 == c) (mod (&2 pow k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:int`; `(&2:int) pow (k + 3)`] INT_CONG_NUM_EXISTS) THEN
  REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
  SUBGOAL_THEN `(&2:int) pow (k + 3) = &2 pow k * &8` SUBST1_TAC THENL
   [REWRITE_TAC[INT_POW_ADD] THEN CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN `(n == 1) (mod 8)` ASSUME_TAC THENL
   [REWRITE_TAC[num_congruent] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!a b n c d:int. (n == c) (mod (a * b)) /\ (c == d) (mod b)
                      ==> (n == d) (mod b)`) THEN
    MAP_EVERY EXISTS_TAC [`(&2:int) pow k`; `c:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `k + 3`] QUADRATIC_RESIDUE_MODULO_POWER_2) THEN
  ASM_REWRITE_TAC[ARITH_RULE `3 <= k + 3`] THEN ANTS_TAC THENL
   [MP_TAC(SPECL [`n:num`; `1`; `8`; `2`] CONG_DIVIDES_MODULUS) THEN
    ASM_REWRITE_TAC[CONG_MOD_2; NUMBER_RULE `2 divides 8`; ARITH_EVEN;
      NOT_EVEN];
    REWRITE_TAC[INT_OF_NUM_POWER_RESIDUE; GSYM INT_OF_NUM_POW]] THEN
  SUBGOAL_THEN `(&2:int) pow (k + 3) = &2 pow k * &8` SUBST1_TAC THENL
   [REWRITE_TAC[INT_POW_ADD] THEN CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:int` THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!a b n c y:int. (n == c) (mod (a * b))
                    ==> (y == n) (mod (a * b)) ==> (y == c) (mod a)`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Symmetry, square factors, and transfer of local zeros.                    *)
(* ------------------------------------------------------------------------- *)

let SHC_POW_NOT_DIVIDES = prove
 (`!p c:int. 2 <= p /\ ~(c = &0) ==> ?M. ~(&p pow M divides c)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `num_of_int(abs c)` THEN
  ASM_SMT_TAC[INT_DIVIDES_LE; INT_OF_NUM_POW; LT_POW2_REFL; EXP_MONO_LE]);;

let SHC_REMOVE_POWER = prove
 (`!p M x:int y:int z:int.
        ~(&p pow M divides x /\ &p pow M divides y /\ &p pow M divides z)
        ==> ?mu x' y' z'.
              mu < M /\
              x = &p pow mu * x' /\ y = &p pow mu * y' /\
              z = &p pow mu * z' /\
              ~(&p divides x' /\ &p divides y' /\ &p divides z')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?n. ~(&p pow n divides x /\ &p pow n divides y /\
          &p pow n divides (z:int))`
  MP_TAC THENL [EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "min"))) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_DIVIDES_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:num) <= M` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "min" (MP_TAC o SPEC `n - 1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `x':int`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `y':int`) (X_CHOOSE_TAC `z':int`))) THEN
  MAP_EVERY EXISTS_TAC [`n - 1`; `x':int`; `y':int`; `z':int`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `x'':int`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `y'':int`) (X_CHOOSE_TAC `z'':int`))) THEN
  UNDISCH_TAC `~(&p pow n divides x /\ &p pow n divides y /\
                 &p pow n divides (z:int))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(&p:int) pow n = &p * &p pow (n - 1)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 INT_POW)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INTEGER_RULE `!u v w:int. u * v divides v * (u * w)`]);;

let SHC_ZERO_DIV = prove
 (`!p k mu (q:int->int->int->int) x:int y:int z:int.
        ~(p = 0) /\
        (!t x y z. q (t * x) (t * y) (t * z) = t pow 2 * q x y z) /\
        &p pow (k + 2 * mu) divides
        q (&p pow mu * x) (&p pow mu * y) (&p pow mu * z)
        ==> &p pow k divides q x y z`,
  ASM_SMT_TAC[INT_POW_POW; INT_POW_ADD; INT_DIVIDES_CMUL2; INT_POW_EQ_0]);;

let SHC_PRIMITIVE_ZERO = prove
 (`!p k M (q:int->int->int->int) x:int y:int z:int.
        ~(p = 0) /\
        (!t x y z. q (t * x) (t * y) (t * z) = t pow 2 * q x y z) /\
        ~(&p pow M divides x /\ &p pow M divides y /\ &p pow M divides z) /\
        &p pow (k + 2 * M) divides q x y z
        ==> ?x' y' z'. ~(&p divides x' /\ &p divides y' /\ &p divides z') /\
                       &p pow k divides q x' y' z'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP SHC_REMOVE_POWER) ASSUME_TAC))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC
   (CONJUNCTS_THEN2 SUBST_ALL_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC
    ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`x':int`; `y':int`; `z':int`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SHC_ZERO_DIV THEN EXISTS_TAC `mu:num` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRANS_TAC INT_DIVIDES_TRANS `(&p:int) pow (k + 2 * M)` THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_ARITH_TAC);;

let SHC_SCALE_PRIMITIVE = prove
 (`!p M u:int v:int w:int x:int y:int z:int.
        prime p /\ ~(&p pow M divides u * v * w) /\
        ~(&p divides x /\ &p divides y /\ &p divides z)
        ==> ~(&p pow M divides u * x /\ &p pow M divides v * y /\
              &p pow M divides w * z)`,
  ASM_SMT_TAC[INT_COPRIME_DIVPROD; INT_COPRIME_LPOW; INT_PRIME_COPRIME_EQ;
    INT_PRIME; INT_DIVIDES_RMUL]);;

let SHC_LOCAL_TRANSFER = prove
 (`!p (q1:int->int->int->int) (q2:int->int->int->int)
    u:int v:int w:int e:int.
        prime p /\ ~(u = &0) /\ ~(v = &0) /\ ~(w = &0) /\
        (!t x y z. q2 (t * x) (t * y) (t * z) = t pow 2 * q2 x y z) /\
        (!x y z. q2 (u * x) (v * y) (w * z) = e * q1 x y z)
        ==> (!k. ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                         &p pow k divides q1 x y z)
            ==> (!k. ?x y z. ~(&p divides x /\ &p divides y /\
                               &p divides z) /\
                             &p pow k divides q2 x y z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN X_GEN_TAC `k:num` THEN
  MP_TAC(SPECL [`p:num`; `u * v * w:int`] SHC_POW_NOT_DIVIDES) THEN
  ASM_SIMP_TAC[PRIME_GE_2; INT_ENTIRE] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k + 2 * M`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SHC_PRIMITIVE_ZERO THEN
  MAP_EVERY EXISTS_TAC [`M:num`; `u * x:int`; `v * y:int`; `w * z:int`] THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; SHC_SCALE_PRIMITIVE; INT_DIVIDES_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* Symmetry: swap x and y.                                                   *)
(* ------------------------------------------------------------------------- *)

let SHC_SYM_LEMMA = prove
 (`!p a:int b:int k.
        (?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                 &p pow k divides (a * x pow 2 + b * y pow 2 - z pow 2))
        ==> (?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                     &p pow k divides (b * x pow 2 + a * y pow 2 - z pow 2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`y:int`; `x:int`; `z:int`] THEN
  ASM_SMT_TAC[]);;

let HILBERT_SYMBOL_SYM = prove
 (`!p a b. hilbert_symbol p a b = hilbert_symbol p b a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hilbert_symbol] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `k:num` THEN
  MATCH_MP_TAC SHC_SYM_LEMMA THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Square factors: (x,y,z) -> (c x,y,z) and back (x,y,z) -> (x,c y,c z).     *)
(* ------------------------------------------------------------------------- *)

let HILBERT_SYMBOL_MUL_SQUARE = prove
 (`!p a b c:int.
        prime p /\ ~(c = &0)
        ==> hilbert_symbol p (c pow 2 * a) b = hilbert_symbol p a b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hilbert_symbol] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN EQ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`p:num`;
      `\x:int y:int z:int. (c pow 2 * a) * x pow 2 + b * y pow 2 - z pow 2`;
      `\x:int y:int z:int. a * x pow 2 + b * y pow 2 - z pow 2`;
      `c:int`; `&1:int`; `&1:int`; `&1:int`] SHC_LOCAL_TRANSFER));
    MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`p:num`;
      `\x:int y:int z:int. a * x pow 2 + b * y pow 2 - z pow 2`;
      `\x:int y:int z:int. (c pow 2 * a) * x pow 2 + b * y pow 2 - z pow 2`;
      `&1:int`; `c:int`; `c:int`; `(c:int) pow 2`] SHC_LOCAL_TRANSFER))] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Hilbert symbol at an odd prime.                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Legendre symbols: int_jacobi at a prime p is 1 or -1 on units, according  *)
(* as they are squares modulo p or not.                                      *)
(* ------------------------------------------------------------------------- *)

let SHO_JACOBI_SQUARE = prove
 (`!p u:int. prime p /\ ~(&p divides u)
             ==> int_jacobi(u,&p) =
                 if ?x:int. (x pow 2 == u) (mod &p) then &1 else --(&1)`,
  SIMP_TAC[SQR_INT_JACOBI_PRIME]);;

let SHO_JACOBI_POW2 = prove
 (`!p u:int. prime p /\ ~(&p divides u) ==> int_jacobi(u,&p) pow 2 = &1`,
  ASM_SMT_TAC[SHO_JACOBI_SQUARE]);;

(* ------------------------------------------------------------------------- *)
(* Units: the values a x^2 for 0 <= x <= (p - 1)/2 are distinct modulo p,    *)
(* and so are the values 1 - b y^2. That is p + 1 values in all, so          *)
(* a x^2 = 1 - b y^2 (mod p) for some x and y.                               *)
(* ------------------------------------------------------------------------- *)

let SHO_SQUARE_INJ = prove
 (`!p c:int x1 x2.
        prime p /\ ~(&p divides c) /\ 2 * x1 < p /\ 2 * x2 < p /\
        (c * &x1 pow 2 == c * &x2 pow 2) (mod &p)
        ==> x1 = x2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `int_prime(&p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `(&p:int) divides (c * (&x1 - &x2) * (&x1 + &x2))` MP_TAC
  THENL
   [UNDISCH_TAC `(c * &x1 pow 2 == c * &x2 pow 2) (mod (&p:int))` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_SMT_TAC[INT_PRIME_DIVPROD_EQ; INT_DIVIDES_LE]);;

let SHO_NUM_OF_INT_REM = prove
 (`!n x y:int.
        ~(n = &0)
        ==> (num_of_int(x rem n) = num_of_int(y rem n) <=> (x == y) (mod n))`,
  ASM_SMT_TAC[INT_REM_EQ]);;

let SHO_UNIT_REP = prove
 (`!p a b:int.
        prime p /\ ~(p = 2) /\ ~(&p divides a) /\ ~(&p divides b)
        ==> ?x y:int. (a * x pow 2 + b * y pow 2 == &1) (mod &p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?h. 2 * h + 1 = p` (X_CHOOSE_TAC `h:num`) THENL
   [ASM_MESON_TAC[PRIME_ODD; ODD_EXISTS; ADD1]; ALL_TAC] THEN
  SUBGOAL_THEN `~(&p:int = &0) /\ &0:int < &p` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z:num#num. num_of_int
       ((if FST z = 0 then a * &(SND z) pow 2 else &1 - b * &(SND z) pow 2)
        rem &p)`;
    `{e:num | e <= 1} CROSS {i:num | i <= h}`;
    `{j:num | j < p}`] SLX_PIGEONHOLE) THEN
  SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LE; FINITE_NUMSEG_LT; CARD_CROSS;
           CARD_NUMSEG_LE; CARD_NUMSEG_LT] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`e1:num`; `i1:num`; `e2:num`; `i2:num`] THEN
  ASM_SIMP_TAC[IN_CROSS; IN_ELIM_THM; PAIR_EQ; SHO_NUM_OF_INT_REM;
    ARITH_RULE `(e:num) <= 1 <=> e = 0 \/ e = 1`] THEN
  STRIP_TAC THEN
  (SUBGOAL_THEN `2 * i1 < p /\ 2 * i2 < p` STRIP_ASSUME_TAC THENL
    [ASM_SMT_TAC[];
     ALL_TAC]) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_EQ]) THEN
  ASM_MESON_TAC[SHO_SQUARE_INJ; INTEGER_RULE
   `((a * x pow 2 == &1 - b * y pow 2) (mod n)
     ==> (a * x pow 2 + b * y pow 2 == &1) (mod n)) /\
    ((&1 - b * y pow 2 == a * x pow 2) (mod n)
     ==> (a * x pow 2 + b * y pow 2 == &1) (mod n)) /\
    ((&1 - b * x pow 2 == &1 - b * y pow 2) (mod n)
     ==> (b * x pow 2 == b * y pow 2) (mod (n:int)))`]);;

let SHO_PRIME_NDIV1 = prove
 (`!p. prime p ==> ~((&p:int) divides &1)`,
  REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN MESON_TAC[PRIME_1]);;

let SHO_UNIT_LIFT = prove
 (`!q c d r s t:int.
        (t pow 2 == c * r pow 2 + d * s pow 2) (mod q)
        ==> q divides (c * r pow 2 + d * s pow 2 - t pow 2)`,
  INTEGER_TAC);;

let SHO_UNIT_PRIM = prove
 (`!q c d r s:int.
        (c * r pow 2 + d * s pow 2 == &1) (mod q) /\ q divides r /\
        q divides s
        ==> q divides &1`,
  INTEGER_TAC);;

let HILBERT_SYMBOL_UNIT = prove
 (`!p a b. prime p /\ ~(p = 2) /\ ~(&p divides a) /\ ~(&p divides b)
          ==> hilbert_symbol p a b = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL SHO_UNIT_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `y:int`)) THEN
  REWRITE_TAC[hilbert_symbol] THEN
  MATCH_MP_TAC(MESON[] `P ==> (if P then &1 else --(&1)) = (&1:int)`) THEN
  X_GEN_TAC `k:num` THEN
  MP_TAC(SPECL [`p:num`; `(a * x pow 2 + b * y pow 2):int`; `k:num`]
    SQUARE_LIFT_ODD) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[SHO_PRIME_NDIV1; INTEGER_RULE
     `(c:int == &1) (mod n)
      ==> (&1 pow 2 == c) (mod n) /\ (n divides c ==> n divides &1)`];
    DISCH_THEN(X_CHOOSE_TAC `z:int`)] THEN
  MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `z:int`] THEN
  ASM_SMT_TAC[SHO_UNIT_LIFT; SHO_PRIME_NDIV1; SHO_UNIT_PRIM]);;

(* ------------------------------------------------------------------------- *)
(* Exponents 0 and 1: (p u,v)_p = (v/p) and (p u,p v)_p = (-u v/p). A zero   *)
(* modulo p^2 gives the square root, and Hensel lifts it to a zero modulo    *)
(* every power of p.                                                         *)
(* ------------------------------------------------------------------------- *)

let SHO_HILBERT_COND = prove
 (`!p a b P.
        ((!k. ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                      &p pow k divides (a * x pow 2 + b * y pow 2 - z pow 2))
         <=> P)
        ==> hilbert_symbol p a b = if P then &1 else --(&1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[hilbert_symbol]);;

let SHO_HALF_MOD = prove
 (`!q c d r s t:int.
        (q pow 2) divides ((q * c) * r pow 2 + d * s pow 2 - t pow 2)
        ==> (t pow 2 == d * s pow 2) (mod q)`,
  INTEGER_TAC);;

let SHO_HALF_CANCEL = prove
 (`!q c d r s t:int.
        ~(q = &0) /\
        (q pow 2) divides ((q * c) * r pow 2 + d * s pow 2 - t pow 2) /\
        q divides s /\ q divides t
        ==> q divides (c * r pow 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `e:int`)
     (CONJUNCTS_THEN2 (X_CHOOSE_TAC `f:int`) (X_CHOOSE_TAC `g:int`)))) THEN
  EXISTS_TAC `(e - d * f pow 2 + g pow 2):int` THEN
  MAP_EVERY UNDISCH_TAC
   [`(q * c) * r pow 2 + d * s pow 2 - t pow 2 = q pow 2 * e:int`;
    `s:int = q * f`; `t:int = q * g`; `~(q:int = &0)`] THEN
  CONV_TAC INT_RING);;

let SHO_HALF_ZERO = prove
 (`!q c d e t:int.
        (t pow 2 == d) (mod q)
        ==> q divides ((e * c) * &0 pow 2 + d * &1 pow 2 - t pow 2)`,
  INTEGER_TAC);;

let SHO_DIV_SQUARE = prove
 (`!q d s t:int.
        (t pow 2 == d * s pow 2) (mod q) /\ q divides s ==> q divides t pow 2`,
  INTEGER_TAC);;

let SHO_HALF = prove
 (`!p u v. prime p /\ ~(p = 2) /\ ~(&p divides u) /\ ~(&p divides v)
           ==> hilbert_symbol p (&p * u) v = int_jacobi(v,&p)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SHO_JACOBI_SQUARE] THEN
  MATCH_MP_TAC SHO_HILBERT_COND THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[SHO_HALF_MOD; INT_PRIME_DIVPOW; SHO_DIV_SQUARE;
     SHO_HALF_CANCEL; INT_PRIME_DIVPROD_EQ; SGA_QR_TRANSFER; INT_COPRIME_SYM;
     INT_PRIME_COPRIME_EQ; INT_PRIME; PRIME_IMP_NZ];
    DISCH_TAC THEN X_GEN_TAC `k:num` THEN
    MP_TAC(SPECL [`p:num`; `v:int`; `k:num`] SQUARE_LIFT_ODD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `w:int`) THEN
    MAP_EVERY EXISTS_TAC [`&0:int`; `&1:int`; `w:int`] THEN
    ASM_SIMP_TAC[SHO_HALF_ZERO; SHO_PRIME_NDIV1]]);;

let SHO_BOTH_MOD = prove
 (`!q c d r s t:int.
        (q pow 2) divides ((q * c) * r pow 2 + (q * d) * s pow 2 - t pow 2)
        ==> q divides (t pow 2)`,
  INTEGER_TAC);;

let SHO_BOTH_CANCEL = prove
 (`!q c d r s t:int.
        ~(q = &0) /\
        (q pow 2) divides ((q * c) * r pow 2 + (q * d) * s pow 2 - t pow 2) /\
        q divides t
        ==> q divides (c * r pow 2 + d * s pow 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `e:int`) (X_CHOOSE_TAC `g:int`))) THEN
  EXISTS_TAC `(e + g pow 2):int` THEN
  MAP_EVERY UNDISCH_TAC
   [`(q * c) * r pow 2 + (q * d) * s pow 2 - t pow 2 = q pow 2 * e:int`;
    `t:int = q * g`; `~(q:int = &0)`] THEN
  CONV_TAC INT_RING);;

let SHO_BOTH_SQUARE = prove
 (`!q c d r s:int.
        q divides (c * r pow 2 + d * s pow 2)
        ==> ((d * s) pow 2 == --(c * d) * r pow 2) (mod q)`,
  INTEGER_TAC);;

let SHO_BOTH_ZERO = prove
 (`!q c d e t:int.
        (t pow 2 == --(c * d)) (mod q)
        ==> q divides ((e * c) * d pow 2 + (e * d) * t pow 2 - &0 pow 2)`,
  INTEGER_TAC);;

let SHO_BOTH = prove
 (`!p u v. prime p /\ ~(p = 2) /\ ~(&p divides u) /\ ~(&p divides v)
           ==> hilbert_symbol p (&p * u) (&p * v) =
               int_jacobi(--(u * v),&p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `int_prime(&p) /\ ~(&p:int = &0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_PRIME; INT_OF_NUM_EQ; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((&p:int) divides --(u * v))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_DIVIDES_RNEG; INT_PRIME_DIVPROD_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[SHO_JACOBI_SQUARE] THEN
  MATCH_MP_TAC SHO_HILBERT_COND THEN EQ_TAC THENL
   [ASM_SMT_TAC[INT_PRIME_DIVPOW; SHO_BOTH_MOD; SHO_BOTH_CANCEL;
     SGA_QR_TRANSFER; INT_COPRIME_SYM;
      INT_PRIME_COPRIME_EQ; SHO_BOTH_SQUARE];
    DISCH_TAC THEN X_GEN_TAC `k:num` THEN
    MP_TAC(SPECL [`p:num`; `--(u * v):int`; `k:num`] SQUARE_LIFT_ODD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `w:int`) THEN
    MAP_EVERY EXISTS_TAC [`v:int`; `w:int`; `&0:int`] THEN
    ASM_SIMP_TAC[SHO_BOTH_ZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The general case: square factors and the signs only see the exponents     *)
(* modulo 2.                                                                 *)
(* ------------------------------------------------------------------------- *)

let SHO_CORE = prove
 (`!p u v m n.
        prime p /\ ~(p = 2) /\ ~(&p divides u) /\ ~(&p divides v) /\
        m <= 1 /\ n <= 1
        ==> hilbert_symbol p (&p pow m * u) (&p pow n * v) =
            --(&1) pow (m * n * ((p - 1) DIV 2)) *
            int_jacobi(u,&p) pow n * int_jacobi(v,&p) pow m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `(m:num) <= 1 <=> m = 0 \/ m = 1`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[INT_POW; INT_POW_1; MULT_CLAUSES; INT_MUL_LID;
    INT_MUL_RID]
  THENL
   [ASM_SIMP_TAC[HILBERT_SYMBOL_UNIT];
    ONCE_REWRITE_TAC[HILBERT_SYMBOL_SYM] THEN ASM_SIMP_TAC[SHO_HALF];
    ASM_SIMP_TAC[SHO_HALF];
    ASM_SIMP_TAC[SHO_BOTH] THEN
    SUBGOAL_THEN `--(u * v) = --(&1) * u * v:int` SUBST1_TAC THENL
     [INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `int_jacobi(--(&1),&p) = --(&1) pow ((p - 1) DIV 2)`
     (fun th -> ASM_SIMP_TAC[INT_JACOBI_LMUL; th]) THEN
    SUBGOAL_THEN `ODD p /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_ODD; PRIME_IMP_NZ]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `int_jacobi(&p - &1,&p)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC INT_JACOBI_CONG THEN CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[INT_OF_NUM_SUB; LE_1; INT_JACOBI_NUMS; JACOBI_MINUS1]]]);;

let SHO_MUL_SQUARE_R = prove
 (`!p a b c:int.
        prime p /\ ~(c = &0)
        ==> hilbert_symbol p a (c pow 2 * b) = hilbert_symbol p a b`,
  ASM_SMT_TAC[HILBERT_SYMBOL_MUL_SQUARE; HILBERT_SYMBOL_SYM]);;

let SHO_POW_SPLIT = prove
 (`!x:int j k u. x pow (2 * j + k) * u = (x pow j) pow 2 * (x pow k * u)`,
  REWRITE_TAC[INT_POW_ADD; INT_POW_POW; INT_MUL_ASSOC; MULT_SYM]);;

let SHO_POW_PARITY = prove
 (`!e:int j k. e pow 2 = &1 ==> e pow (2 * j + k) = e pow k`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_POW_ADD; GSYM INT_POW_POW; INT_POW_ONE; INT_MUL_LID]);;

let SHO_EXP_PARITY = prove
 (`!m1 m0 n1 n0 h.
        (2 * m1 + m0) * (2 * n1 + n0) * h =
        2 * ((2 * m1 * n1 + m1 * n0 + m0 * n1) * h) + m0 * n0 * h`,
  ARITH_TAC);;

let HILBERT_SYMBOL_ODD = prove
 (`!p a b m n u v.
        prime p /\ ~(p = 2) /\ a = &p pow m * u /\ b = &p pow n * v /\
        ~(&p divides u) /\ ~(&p divides v)
        ==> hilbert_symbol p a b =
            --(&1) pow (m * n * ((p - 1) DIV 2)) *
            int_jacobi(u,&p) pow n * int_jacobi(v,&p) pow m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?m1 m0. m = 2 * m1 + m0 /\ m0 <= 1`
   (X_CHOOSE_THEN `m1:num` (X_CHOOSE_THEN `m0:num`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))
  THENL
   [MAP_EVERY EXISTS_TAC [`m DIV 2`; `m MOD 2`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?n1 n0. n = 2 * n1 + n0 /\ n0 <= 1`
   (X_CHOOSE_THEN `n1:num` (X_CHOOSE_THEN `n0:num`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))
  THENL
   [MAP_EVERY EXISTS_TAC [`n DIV 2`; `n MOD 2`] THEN ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `hilbert_symbol p (&p pow m0 * u) (&p pow n0 * v)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SHO_POW_SPLIT; HILBERT_SYMBOL_MUL_SQUARE; SHO_MUL_SQUARE_R;
     INT_POW_EQ_0; PRIME_IMP_NZ];
    ASM_SMT_TAC[SHO_CORE; SHO_EXP_PARITY; SHO_POW_PARITY; SHO_JACOBI_POW2]]);;

(* ------------------------------------------------------------------------- *)
(* The Hilbert symbol at 2: at most one even argument.                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Residues modulo 8.                                                        *)
(* ------------------------------------------------------------------------- *)

let SHT_REM8_BOUNDS = prove
 (`!x:int. &0 <= x rem &8 /\ x rem &8 < &8`,
  ASM_SMT_TAC[]);;

let SHT_REM8_REM = prove
 (`!x:int. x rem &2 = (x rem &8) rem &2 /\ x rem &4 = (x rem &8) rem &4`,
  GEN_TAC THEN
  MP_TAC(SPECL [`x:int`; `&2:int`; `&4:int`] (CONJUNCT1 INT_REM_REM_MUL)) THEN
  MP_TAC(SPECL [`x:int`; `&4:int`; `&2:int`] (CONJUNCT1 INT_REM_REM_MUL)) THEN
  CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[]);;

(* Decide a goal about x through the eight values of x rem &8.              *)

let SHT_REM8_ENUM_TAC =
  MP_TAC(SPEC `x:int` SHT_REM8_BOUNDS) THEN
  SPEC_TAC(`x rem &8`,`r:int`) THEN
  REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS; INT_OF_NUM_LT] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC INT_REDUCE_CONV;;

let SHT_REM8_ODD = prove
 (`!x:int. ~(&2 divides x) <=>
           x rem &8 = &1 \/ x rem &8 = &3 \/ x rem &8 = &5 \/ x rem &8 = &7`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  ONCE_REWRITE_TAC[CONJUNCT1(SPEC `x:int` SHT_REM8_REM)] THEN
  SHT_REM8_ENUM_TAC);;

let SHT_REM8_CONG = prove
 (`!x:int. ((x == &1) (mod &4) <=> x rem &8 = &1 \/ x rem &8 = &5) /\
           ((x == &1) (mod &8) <=> x rem &8 = &1) /\
           ((x == --(&1)) (mod &8) <=> x rem &8 = &7)`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
  ONCE_REWRITE_TAC[CONJUNCT2(SPEC `x:int` SHT_REM8_REM)] THEN
  SHT_REM8_ENUM_TAC);;

let SHT_SQ8_RANGE = prove
 (`!x:int. (x pow 2) rem &8 = &0 \/ (x pow 2) rem &8 = &1 \/
           (x pow 2) rem &8 = &4`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN SHT_REM8_ENUM_TAC);;

let SHT_SQ8_EVEN = prove
 (`!x:int. &2 divides x <=> ~((x pow 2) rem &8 = &1)`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  ONCE_REWRITE_TAC[CONJUNCT1(SPEC `x:int` SHT_REM8_REM)] THEN
  SHT_REM8_ENUM_TAC);;

(* ------------------------------------------------------------------------- *)
(* A zero modulo 8 with x or y odd and value 1 lifts to every power of 2.    *)
(* ------------------------------------------------------------------------- *)

let SHT_CONG_DIVIDES = prove
 (`!n:int s:int t:int w:int. (w == s + t) (mod n) ==> n divides (s + t - w)`,
  CONV_TAC INTEGER_RULE);;

let SHT_LIFT = prove
 (`!a:int b:int x0:int y0:int.
        ~(&2 divides x0 /\ &2 divides y0) /\
        (a * x0 pow 2 + b * y0 pow 2) rem &8 = &1
        ==> !k. ?x y z. ~(&2 divides x /\ &2 divides y /\ &2 divides z) /\
                        &2 pow k divides
                        (a * x pow 2 + b * y pow 2 - z pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:num` THEN
  MP_TAC(SPECL [`(a:int) * x0 pow 2 + b * y0 pow 2`; `k:num`]
    SQUARE_LIFT_TWO) THEN
  ASM_SMT_TAC[INT_REM_EQ; SHT_CONG_DIVIDES]);;

(* ------------------------------------------------------------------------- *)
(* Case analyses over residues: witnesses with value 1 modulo 8, and the     *)
(* absence of primitive zeros modulo 8. X, Y, Z stand for squares mod 8.     *)
(* ------------------------------------------------------------------------- *)

let SHT_WITNESS_TAC (a,b) =
  EXISTS_TAC a THEN EXISTS_TAC b THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV THEN NO_TAC;;

let SHT_WIT8_TAC ws =
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 2 (DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC INT_REDUCE_CONV THEN FIRST(map SHT_WITNESS_TAC ws);;

let SHT_MOD8_TAC =
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 2 (DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REPLICATE_TAC 3 (DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC INT_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* Both arguments odd.                                                       *)
(* ------------------------------------------------------------------------- *)

let SHT_UNITS_WIT8 = prove
 (`!U:int V:int.
        (U = &1 \/ U = &3 \/ U = &5 \/ U = &7)
        ==> (V = &1 \/ V = &3 \/ V = &5 \/ V = &7)
        ==> (U = &1 \/ U = &5) \/ (V = &1 \/ V = &5)
        ==> ?x y:int. ~(&2 divides x /\ &2 divides y) /\
                      (U * x pow 2 + V * y pow 2) rem &8 = &1`,
  SHT_WIT8_TAC [`&1:int`,`&0:int`; `&1:int`,`&2:int`;
                `&0:int`,`&1:int`; `&2:int`,`&1:int`]);;

let SHT_UNITS_MOD8 = prove
 (`!U:int V:int X:int Y:int Z:int.
        (U = &1 \/ U = &3 \/ U = &5 \/ U = &7)
        ==> (V = &1 \/ V = &3 \/ V = &5 \/ V = &7)
        ==> ~((U = &1 \/ U = &5) \/ (V = &1 \/ V = &5))
        ==> (X = &0 \/ X = &1 \/ X = &4)
        ==> (Y = &0 \/ Y = &1 \/ Y = &4)
        ==> (Z = &0 \/ Z = &1 \/ Z = &4)
        ==> (U * X + V * Y - Z) rem &8 = &0
        ==> ~(X = &1) /\ ~(Y = &1) /\ ~(Z = &1)`,
  SHT_MOD8_TAC);;

let SHT_UNITS_WIT = prove
 (`!u:int v:int.
        (u rem &8 = &1 \/ u rem &8 = &3 \/ u rem &8 = &5 \/ u rem &8 = &7) /\
        (v rem &8 = &1 \/ v rem &8 = &3 \/ v rem &8 = &5 \/ v rem &8 = &7) /\
        ((u rem &8 = &1 \/ u rem &8 = &5) \/ (v rem &8 = &1 \/ v rem &8 = &5))
        ==> ?x y. ~(&2 divides x /\ &2 divides y) /\
                  (u * x pow 2 + v * y pow 2) rem &8 = &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MP_TAC(SPECL [`u rem &8`; `v rem &8`] SHT_UNITS_WIT8) THEN
  CONV_TAC INT_REM_DOWN_CONV THEN DISCH_THEN ACCEPT_TAC);;

let SHT_UNITS_OBSTRUCT = prove
 (`!u:int v:int x:int y:int z:int.
        (u rem &8 = &1 \/ u rem &8 = &3 \/ u rem &8 = &5 \/ u rem &8 = &7) /\
        (v rem &8 = &1 \/ v rem &8 = &3 \/ v rem &8 = &5 \/ v rem &8 = &7) /\
        ~((u rem &8 = &1 \/ u rem &8 = &5) \/
          (v rem &8 = &1 \/ v rem &8 = &5)) /\
        &2 pow 3 divides (u * x pow 2 + v * y pow 2 - z pow 2)
        ==> &2 divides x /\ &2 divides y /\ &2 divides z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SHT_SQ8_EVEN; GSYM INT_REM_EQ_0] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`u rem &8`; `v rem &8`; `(x:int) pow 2 rem &8`;
                `(y:int) pow 2 rem &8`; `(z:int) pow 2 rem &8`]
    SHT_UNITS_MOD8) THEN
  ASM_REWRITE_TAC[SHT_SQ8_RANGE] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  ASM_REWRITE_TAC[]);;

let SHT_UNITS_CRIT = prove
 (`!u:int v:int.
        ~(&2 divides u) /\ ~(&2 divides v)
        ==> ((!k. ?x y z. ~(&2 divides x /\ &2 divides y /\ &2 divides z) /\
                          &2 pow k divides
                          (u * x pow 2 + v * y pow 2 - z pow 2)) <=>
             (u rem &8 = &1 \/ u rem &8 = &5) \/
             (v rem &8 = &1 \/ v rem &8 = &5))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SHT_REM8_ODD] THEN
  ASM_SMT_TAC[SHT_UNITS_OBSTRUCT; SHT_LIFT; SHT_UNITS_WIT]);;

let HILBERT_SYMBOL_TWO_UNITS = prove
 (`!u v. ~(&2 divides u) /\ ~(&2 divides v)
        ==> hilbert_symbol 2 u v =
            if (u == &1) (mod &4) \/ (v == &1) (mod &4) then &1 else --(&1)`,
  ASM_SIMP_TAC[hilbert_symbol; SHT_UNITS_CRIT; SHT_REM8_CONG]);;

(* ------------------------------------------------------------------------- *)
(* One argument twice an odd number.                                         *)
(* ------------------------------------------------------------------------- *)

let SHT_HALF_WIT8 = prove
 (`!U:int V:int.
        (U = &1 \/ U = &3 \/ U = &5 \/ U = &7)
        ==> (V = &1 \/ V = &3 \/ V = &5 \/ V = &7)
        ==> (((U = &1 \/ U = &5) \/ (V = &1 \/ V = &5)) <=>
             (V = &1 \/ V = &7))
        ==> ?x y:int. ~(&2 divides x /\ &2 divides y) /\
                      ((&2 * U) * x pow 2 + V * y pow 2) rem &8 = &1`,
  SHT_WIT8_TAC [`&0:int`,`&1:int`; `&1:int`,`&1:int`]);;

let SHT_HALF_MOD8 = prove
 (`!U:int V:int X:int Y:int Z:int.
        (U = &1 \/ U = &3 \/ U = &5 \/ U = &7)
        ==> (V = &1 \/ V = &3 \/ V = &5 \/ V = &7)
        ==> ~(((U = &1 \/ U = &5) \/ (V = &1 \/ V = &5)) <=>
              (V = &1 \/ V = &7))
        ==> (X = &0 \/ X = &1 \/ X = &4)
        ==> (Y = &0 \/ Y = &1 \/ Y = &4)
        ==> (Z = &0 \/ Z = &1 \/ Z = &4)
        ==> ((&2 * U) * X + V * Y - Z) rem &8 = &0
        ==> ~(X = &1) /\ ~(Y = &1) /\ ~(Z = &1)`,
  SHT_MOD8_TAC);;

let SHT_HALF_WIT = prove
 (`!u:int v:int.
        (u rem &8 = &1 \/ u rem &8 = &3 \/ u rem &8 = &5 \/ u rem &8 = &7) /\
        (v rem &8 = &1 \/ v rem &8 = &3 \/ v rem &8 = &5 \/ v rem &8 = &7) /\
        (((u rem &8 = &1 \/ u rem &8 = &5) \/
          (v rem &8 = &1 \/ v rem &8 = &5)) <=>
         (v rem &8 = &1 \/ v rem &8 = &7))
        ==> ?x y. ~(&2 divides x /\ &2 divides y) /\
                  ((&2 * u) * x pow 2 + v * y pow 2) rem &8 = &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MP_TAC(SPECL [`u rem &8`; `v rem &8`] SHT_HALF_WIT8) THEN
  CONV_TAC INT_REM_DOWN_CONV THEN DISCH_THEN ACCEPT_TAC);;

let SHT_HALF_OBSTRUCT = prove
 (`!u:int v:int x:int y:int z:int.
        (u rem &8 = &1 \/ u rem &8 = &3 \/ u rem &8 = &5 \/ u rem &8 = &7) /\
        (v rem &8 = &1 \/ v rem &8 = &3 \/ v rem &8 = &5 \/ v rem &8 = &7) /\
        ~(((u rem &8 = &1 \/ u rem &8 = &5) \/
           (v rem &8 = &1 \/ v rem &8 = &5)) <=>
          (v rem &8 = &1 \/ v rem &8 = &7)) /\
        &2 pow 3 divides ((&2 * u) * x pow 2 + v * y pow 2 - z pow 2)
        ==> &2 divides x /\ &2 divides y /\ &2 divides z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SHT_SQ8_EVEN; GSYM INT_REM_EQ_0] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`u rem &8`; `v rem &8`; `(x:int) pow 2 rem &8`;
                `(y:int) pow 2 rem &8`; `(z:int) pow 2 rem &8`]
    SHT_HALF_MOD8) THEN
  ASM_REWRITE_TAC[SHT_SQ8_RANGE] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  ASM_REWRITE_TAC[]);;

let SHT_HALF_CRIT = prove
 (`!u:int v:int.
        ~(&2 divides u) /\ ~(&2 divides v)
        ==> ((!k. ?x y z. ~(&2 divides x /\ &2 divides y /\ &2 divides z) /\
                          &2 pow k divides
                          ((&2 * u) * x pow 2 + v * y pow 2 - z pow 2)) <=>
             (((u rem &8 = &1 \/ u rem &8 = &5) \/
               (v rem &8 = &1 \/ v rem &8 = &5)) <=>
              (v rem &8 = &1 \/ v rem &8 = &7)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SHT_REM8_ODD] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN EQ_TAC THENL
   [ASM_SMT_TAC[SHT_HALF_OBSTRUCT];
    ASM_SMT_TAC[SHT_LIFT; SHT_HALF_WIT]]);;

let SHT_SIGN_IFF = prove
 (`!p q. (if p <=> q then &1 else --(&1)):int =
         (if p then &1 else --(&1)) * (if q then &1 else --(&1))`,
  ASM_SMT_TAC[]);;

let HILBERT_SYMBOL_TWO_HALF = prove
 (`!u v. ~(&2 divides u) /\ ~(&2 divides v)
        ==> hilbert_symbol 2 (&2 * u) v =
            (if (u == &1) (mod &4) \/ (v == &1) (mod &4) then &1 else --(&1)) *
            (if (v == &1) (mod &8) \/ (v == --(&1)) (mod &8)
             then &1 else --(&1))`,
  ASM_SIMP_TAC[hilbert_symbol; SHT_HALF_CRIT; SHT_REM8_CONG; SHT_SIGN_IFF]);;

(* ------------------------------------------------------------------------- *)
(* The Hilbert symbol at 2: both arguments even.                             *)
(* ------------------------------------------------------------------------- *)

let SH2_ODD8 = prove
 (`!u:int. ~(&2 divides u)
           ==> u rem &8 = &1 \/ u rem &8 = &3 \/ u rem &8 = &5 \/
               u rem &8 = &7`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  MP_TAC(SPECL [`u:int`; `&2:int`; `&4:int`] (CONJUNCT1 INT_REM_REM_MUL)) THEN
  ASM_SMT_TAC[]);;

let SH2_RESIDUE = prove
 (`!u v:int.
        ~(&2 divides u) /\ ~(&2 divides v)
        ==> (if (u == &1) (mod &4) \/ (v == &1) (mod &4)
             then (&1:int) else --(&1)) *
            (if (v == &1) (mod &8) \/ (v == --(&1)) (mod &8)
             then &1 else --(&1)) *
            (if (u == &1) (mod &8) \/ (u == --(&1)) (mod &8)
             then &1 else --(&1)) =
            (if (u + v == &0) (mod &8) \/ (u + v == &2) (mod &8)
             then (&1:int) else --(&1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
  MP_TAC(SPECL [`u:int`; `&4:int`; `&2:int`] (CONJUNCT1 INT_REM_REM_MUL)) THEN
  MP_TAC(SPECL [`v:int`; `&4:int`; `&2:int`] (CONJUNCT1 INT_REM_REM_MUL)) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_MUL_CONV) THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  SUBST1_TAC(SYM(SPECL [`u:int`; `v:int`; `&8:int`] INT_ADD_REM)) THEN
  DISCH_THEN(CONJUNCTS_THEN(MP_TAC o MATCH_MP SH2_ODD8)) THEN
  REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC INT_REDUCE_CONV);;

let SH2_ODD_EXISTS = prove
 (`!u:int. ~(&2 divides u) ==> ?s. u = &2 * s + &1`,
  ASM_SMT_TAC[INT_REM_2_DIVIDES]);;

let SH2_NOSOL = prove
 (`!u:int v:int x:int y:int z:int.
        ~(&2 divides u) /\ ~(&2 divides v) /\
        ~(&2 divides x /\ &2 divides y /\ &2 divides z) /\
        &2 pow 4 divides ((&2 * u) * x pow 2 + (&2 * v) * y pow 2 - z pow 2)
        ==> (u + v == &0) (mod &8) \/ (u + v == &2) (mod &8)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "prim") MP_TAC))) THEN
  REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `m:int`) THEN
  SUBGOAL_THEN `&2 divides (z:int)` MP_TAC THENL
   [MP_TAC(SPECL [`z:int`; `2`] INT_2_DIVIDES_POW) THEN
    REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `u * x pow 2 + v * y pow 2 - &8 * m:int` THEN
    FIRST_ASSUM(MP_TAC o check (is_eq o concl)) THEN INT_ARITH_TAC;
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:int` SUBST_ALL_TAC)] THEN
  SUBGOAL_THEN `~(&2 divides (x:int)) /\ ~(&2 divides (y:int))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 divides (u * x pow 2 + v * (y:int) pow 2)` MP_TAC THENL
     [REWRITE_TAC[int_divides] THEN EXISTS_TAC `w pow 2 + &4 * m:int` THEN
      FIRST_ASSUM(MP_TAC o check (is_eq o concl)) THEN INT_ARITH_TAC;
      ASM_REWRITE_TAC[INT_2_DIVIDES_ADD; INT_2_DIVIDES_MUL;
                      INT_2_DIVIDES_POW; ARITH_EQ]] THEN
    REMOVE_THEN "prim" MP_TAC THEN
    REWRITE_TAC[INTEGER_RULE `!w:int. &2 divides &2 * w`] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  MP_TAC(SPEC `x:int` SRA_INT_ODD_SQUARE) THEN
  MP_TAC(SPEC `y:int` SRA_INT_ODD_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN DISCH_THEN(X_CHOOSE_TAC `a:int`) THEN
  ASM_CASES_TAC `&2 divides (w:int)` THENL
   [DISJ1_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `c:int` SUBST_ALL_TAC o
      REWRITE_RULE[int_divides]) THEN
    REWRITE_TAC[int_congruent] THEN
    EXISTS_TAC `m - u * a - v * b + (c:int) pow 2`;
    DISJ2_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `c:int` o MATCH_MP SRA_INT_ODD_SQUARE) THEN
    REWRITE_TAC[int_congruent] THEN
    EXISTS_TAC `m - u * a - v * b + &2 * c:int`] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC INT_RING);;

let SH2_SOL_ZERO = prove
 (`!u:int v:int k.
        ~(&2 divides u) /\ (u + v == &0) (mod &8)
        ==> ?x y z:int.
              ~(&2 divides x /\ &2 divides y /\ &2 divides z) /\
              &2 pow k divides
              ((&2 * u) * x pow 2 + (&2 * v) * y pow 2 - z pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`--(u * v):int`; `k:num`] SQUARE_LIFT_TWO) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(X_CHOOSE_TAC `q:int` o MATCH_MP SRA_INT_ODD_SQUARE) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `d:int` o REWRITE_RULE[int_congruent]) THEN
    REWRITE_TAC[int_congruent] THEN EXISTS_TAC `q - d * u:int` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    DISCH_THEN(X_CHOOSE_TAC `w:int`)] THEN
  MAP_EVERY EXISTS_TAC [`w:int`; `u:int`; `&0:int`] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!n u v w:int.
        (w pow 2 == --(u * v)) (mod n)
        ==> n divides
            ((&2 * u) * w pow 2 + (&2 * v) * u pow 2 - &0 pow 2)`) THEN
  ASM_REWRITE_TAC[]);;

let SH2_SOL_TWO = prove
 (`!u:int v:int a:int b:int c:int k.
        ~(&2 divides a) /\ u * a pow 2 + v * b pow 2 = &2 * c /\
        (c == &1) (mod &8)
        ==> ?x y z:int.
              ~(&2 divides x /\ &2 divides y /\ &2 divides z) /\
              &2 pow k divides
              ((&2 * u) * x pow 2 + (&2 * v) * y pow 2 - z pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SQUARE_LIFT_TWO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `w:int`) THEN
  MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `&2 * w:int`] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!n u v a b c w:int.
        u * a pow 2 + v * b pow 2 = &2 * c /\ (w pow 2 == c) (mod n)
        ==> n divides
            ((&2 * u) * a pow 2 + (&2 * v) * b pow 2 - (&2 * w) pow 2)`) THEN
  EXISTS_TAC `c:int` THEN ASM_REWRITE_TAC[]);;

let SH2_SOLVABLE = prove
 (`!u v:int.
        ~(&2 divides u) /\ ~(&2 divides v)
        ==> ((!k. ?x y z:int.
                    ~(&2 divides x /\ &2 divides y /\ &2 divides z) /\
                    &2 pow k divides
                    ((&2 * u) * x pow 2 + (&2 * v) * y pow 2 - z pow 2)) <=>
             (u + v == &0) (mod &8) \/ (u + v == &2) (mod &8))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [ASM_SIMP_TAC[SH2_NOSOL];
    STRIP_TAC THEN X_GEN_TAC `k:num` THENL
     [MATCH_MP_TAC SH2_SOL_ZERO THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(X_CHOOSE_TAC `d:int` o REWRITE_RULE[int_congruent]) THEN
      MP_TAC(SPEC `u:int` SH2_ODD_EXISTS) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_TAC `s:int`) THEN
      MATCH_MP_TAC SH2_SOL_TWO THEN
      MAP_EVERY EXISTS_TAC
       [`&1 + &4 * d:int`; `&1:int`;
        `&1 + &8 * (d * (s + &1) + u * (d:int) pow 2)`] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[INT_2_DIVIDES_ADD; INT_2_DIVIDES_MUL;
          GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV;
        REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
        CONV_TAC INT_RING;
        ASM_SMT_TAC[int_congruent]]]]);;

let HILBERT_SYMBOL_TWO_BOTH = prove
 (`!u v. ~(&2 divides u) /\ ~(&2 divides v)
        ==> hilbert_symbol 2 (&2 * u) (&2 * v) =
            (if (u == &1) (mod &4) \/ (v == &1) (mod &4) then &1 else --(&1)) *
            (if (v == &1) (mod &8) \/ (v == --(&1)) (mod &8)
             then &1 else --(&1)) *
            (if (u == &1) (mod &8) \/ (u == --(&1)) (mod &8)
             then &1 else --(&1))`,
  ASM_SIMP_TAC[hilbert_symbol; SH2_SOLVABLE; SH2_RESIDUE]);;

(* ------------------------------------------------------------------------- *)
(* The general formula at 2, and bilinearity.                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The sign factors of the Hilbert symbol at 2 on odd integers:              *)
(* (if u = 1 or v = 1 (mod 4) then 1 else -1) is multiplicative in v, and so *)
(* is chi8(v) = (if v = 1 or -1 (mod 8) then 1 else -1). Both are checked    *)
(* on residues and transferred with rem.                                     *)
(* ------------------------------------------------------------------------- *)

let SBL_DIVIDES_REM = prove
 (`!a d n:int. d divides n ==> (d divides (a rem n) <=> d divides a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_REM_DIV] THEN
  SPEC_TAC(`a div n`,`q:int`) THEN CONV_TAC INTEGER_RULE);;

let SBL_DIVIDES_REM4 = prove
 (`!a:int. &2 divides (a rem &4) <=> &2 divides a`,
  ASM_SMT_TAC[SBL_DIVIDES_REM; INT_REM_EQ_0]);;

let SBL_DIVIDES_REM8 = prove
 (`!a:int. &2 divides (a rem &8) <=> &2 divides a`,
  ASM_SMT_TAC[SBL_DIVIDES_REM; INT_REM_EQ_0]);;

let SBL_E_ENUM = prove
 (`!r s t:int.
        &0 <= r /\ r < &4 /\ &0 <= s /\ s < &4 /\ &0 <= t /\ t < &4
        ==> ~(&2 divides r) /\ ~(&2 divides s) /\ ~(&2 divides t)
        ==> (if r rem &4 = &1 rem &4 \/ (s * t) rem &4 = &1 rem &4
             then &1 else --(&1):int) =
            (if r rem &4 = &1 rem &4 \/ s rem &4 = &1 rem &4
             then &1 else --(&1)) *
            (if r rem &4 = &1 rem &4 \/ t rem &4 = &1 rem &4
             then &1 else --(&1))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; GSYM INT_FORALL_POS;
              INT_OF_NUM_LT] THEN
  CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV);;

let SBL_CHI8_ENUM = prove
 (`!r s:int.
        &0 <= r /\ r < &8 /\ &0 <= s /\ s < &8
        ==> ~(&2 divides r) /\ ~(&2 divides s)
        ==> (if (r * s) rem &8 = &1 rem &8 \/
                (r * s) rem &8 = --(&1) rem &8
             then &1 else --(&1):int) =
            (if r rem &8 = &1 rem &8 \/ r rem &8 = --(&1) rem &8
             then &1 else --(&1)) *
            (if s rem &8 = &1 rem &8 \/ s rem &8 = --(&1) rem &8
             then &1 else --(&1))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; GSYM INT_FORALL_POS;
              INT_OF_NUM_LT] THEN
  CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV);;

let SBL_E_MUL = prove
 (`!u v w:int.
        ~(&2 divides u) /\ ~(&2 divides v) /\ ~(&2 divides w)
        ==> (if (u == &1) (mod &4) \/ (v * w == &1) (mod &4)
             then &1 else --(&1):int) =
            (if (u == &1) (mod &4) \/ (v == &1) (mod &4)
             then &1 else --(&1)) *
            (if (u == &1) (mod &4) \/ (w == &1) (mod &4)
             then &1 else --(&1))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`u rem &4`; `v rem &4`; `w rem &4`] SBL_E_ENUM) THEN
  SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_OF_NUM_EQ; INT_OF_NUM_LT; ARITH;
    INT_REM_REM; INT_MUL_REM; SBL_DIVIDES_REM4] THEN
  REWRITE_TAC[INT_REM_EQ]);;

let SBL_CHI8_MUL = prove
 (`!v w:int.
        ~(&2 divides v) /\ ~(&2 divides w)
        ==> (if (v * w == &1) (mod &8) \/ (v * w == --(&1)) (mod &8)
             then &1 else --(&1):int) =
            (if (v == &1) (mod &8) \/ (v == --(&1)) (mod &8)
             then &1 else --(&1)) *
            (if (w == &1) (mod &8) \/ (w == --(&1)) (mod &8)
             then &1 else --(&1))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`v rem &8`; `w rem &8`] SBL_CHI8_ENUM) THEN
  SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_OF_NUM_EQ; INT_OF_NUM_LT; ARITH;
    INT_REM_REM; INT_MUL_REM; SBL_DIVIDES_REM8] THEN
  REWRITE_TAC[INT_REM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The Hilbert symbol at 2 in general. HILBERT_SYMBOL_MUL_SQUARE removes    *)
(* factors 4 = 2^2, so only the exponents modulo 2 matter, as for the powers *)
(* of the signs. The four cases are HILBERT_SYMBOL_TWO_UNITS, _HALF (also    *)
(* for (0,1), by symmetry) and _BOTH.                                        *)
(* ------------------------------------------------------------------------- *)

let SBL_SIGN_POW = prove
 (`!P m. (if P then &1 else --(&1):int) pow m =
         (if P then &1 else --(&1)) pow (m MOD 2)`,
  ASM_SMT_TAC[INT_POW_ONE; INT_POW_NEG]);;

let SBL_REDUCE1 = prove
 (`!m u b. hilbert_symbol 2 (&2 pow m * u) b =
           hilbert_symbol 2 (&2 pow (m MOD 2) * u) b`,
  ASM_SMT_TAC[INT_POW_POW; INT_MUL_ASSOC; INT_POW_ADD;
    HILBERT_SYMBOL_MUL_SQUARE; PRIME_2; INT_POW_EQ_0]);;

let SBL_REDUCE = prove
 (`!m n u v. hilbert_symbol 2 (&2 pow m * u) (&2 pow n * v) =
             hilbert_symbol 2 (&2 pow (m MOD 2) * u) (&2 pow (n MOD 2) * v)`,
  ASM_SMT_TAC[SBL_REDUCE1; HILBERT_SYMBOL_SYM]);;

let SBL_TWO_HALF_R = prove
 (`!u v. ~(&2 divides u) /\ ~(&2 divides v)
         ==> hilbert_symbol 2 u (&2 * v) =
             (if (u == &1) (mod &4) \/ (v == &1) (mod &4)
              then &1 else --(&1)) *
             (if (u == &1) (mod &8) \/ (u == --(&1)) (mod &8)
              then &1 else --(&1))`,
  ASM_SMT_TAC[HILBERT_SYMBOL_SYM; HILBERT_SYMBOL_TWO_HALF]);;

let HILBERT_SYMBOL_TWO = prove
 (`!a b m n u v.
        a = &2 pow m * u /\ b = &2 pow n * v /\
        ~(&2 divides u) /\ ~(&2 divides v)
        ==> hilbert_symbol 2 a b =
            (if (u == &1) (mod &4) \/ (v == &1) (mod &4) then &1 else --(&1)) *
            (if (v == &1) (mod &8) \/ (v == --(&1)) (mod &8)
             then &1 else --(&1)) pow m *
            (if (u == &1) (mod &8) \/ (u == --(&1)) (mod &8)
             then &1 else --(&1)) pow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[SBL_REDUCE; SBL_SIGN_POW] THEN
  MP_TAC(ARITH_RULE `m MOD 2 = 0 \/ m MOD 2 = 1`) THEN
  MP_TAC(ARITH_RULE `n MOD 2 = 0 \/ n MOD 2 = 1`) THEN
  REPEAT(DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC)) THEN
  ASM_SIMP_TAC[INT_POW; INT_POW_1; INT_MUL_LID; INT_MUL_RID;
    HILBERT_SYMBOL_TWO_UNITS; HILBERT_SYMBOL_TWO_HALF; HILBERT_SYMBOL_TWO_BOTH;
    SBL_TWO_HALF_R]);;

(* ------------------------------------------------------------------------- *)
(* Bilinearity: write the arguments as p^m u with p not dividing u; the      *)
(* exponents add, and int_jacobi, the sign mod 4 and chi8 are multiplicative *)
(* on such u.                                                                *)
(* ------------------------------------------------------------------------- *)

let SBL_TWO_POW = prove
 (`!m n u v.
        ~(&2 divides u) /\ ~(&2 divides v)
        ==> hilbert_symbol 2 (&2 pow m * u) (&2 pow n * v) =
            (if (u == &1) (mod &4) \/ (v == &1) (mod &4) then &1 else --(&1)) *
            (if (v == &1) (mod &8) \/ (v == --(&1)) (mod &8)
             then &1 else --(&1)) pow m *
            (if (u == &1) (mod &8) \/ (u == --(&1)) (mod &8)
             then &1 else --(&1)) pow n`,
  ASM_SMT_TAC[HILBERT_SYMBOL_TWO]);;

let SBL_ODD_POW = prove
 (`!p m n u v.
        prime p /\ ~(p = 2) /\ ~(&p divides u) /\ ~(&p divides v)
        ==> hilbert_symbol p (&p pow m * u) (&p pow n * v) =
            --(&1) pow (m * n * ((p - 1) DIV 2)) *
            int_jacobi(u,&p) pow n * int_jacobi(v,&p) pow m`,
  ASM_SMT_TAC[HILBERT_SYMBOL_ODD]);;

let HILBERT_SYMBOL_MUL = prove
 (`!p a b c.
        prime p /\ ~(a = &0) /\ ~(b = &0) /\ ~(c = &0)
        ==> hilbert_symbol p a (b * c) =
            hilbert_symbol p a b * hilbert_symbol p a c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL INT_PPOW_EXTRACT) THEN
  MP_TAC(SPECL [`p:num`; `b:int`] INT_PPOW_EXTRACT) THEN
  MP_TAC(SPECL [`p:num`; `c:int`] INT_PPOW_EXTRACT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `w:int`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `v:int`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `u:int`] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `(&p pow n * v) * (&p pow k * w):int =
                &p pow (n + k) * (v * w)`
  SUBST1_TAC THENL [REWRITE_TAC[INT_POW_ADD; INT_MUL_AC]; ALL_TAC] THEN
  ASM_CASES_TAC `p:num = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[SBL_TWO_POW; SBL_E_MUL; SBL_CHI8_MUL; INT_POW_MUL;
      INT_POW_ADD; INT_MUL_AC; INT_PRIME_DIVPROD_EQ; INT_PRIME];
    ASM_SIMP_TAC[SBL_ODD_POW; INT_JACOBI_LMUL; LEFT_ADD_DISTRIB;
      RIGHT_ADD_DISTRIB; INT_POW_ADD; INT_POW_MUL; INT_MUL_AC;
        INT_PRIME_DIVPROD_EQ; INT_PRIME]]);;

(* ------------------------------------------------------------------------- *)
(* Hilbert's reciprocity law.                                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Induction over the factorizations of nonzero integers, and signs.         *)
(* ------------------------------------------------------------------------- *)

let SRC_INT_INDUCT = prove
 (`!P. P(--(&1)) /\ (!q. prime q ==> P(&q)) /\
       (!x y. ~(x = &0) /\ ~(y = &0) /\ P x /\ P y ==> P(x * y))
       ==> !x:int. ~(x = &0) ==> P x`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. ~(n = 0) ==> (P:int->bool)(&n)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_FACTOR_INDUCT; INT_OF_NUM_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `x:int` THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC)
   (SPEC `x:int` INT_IMAGE) THEN
  ASM_SMT_TAC[]);;

let SRC_MUL_LT0 = prove
 (`!b:int c:int. ~(b = &0) /\ ~(c = &0)
             ==> (b * c < &0 <=> ~(b < &0 <=> c < &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[INT_ARITH `b * c < &0 <=> &0 < --b * c:int`; INT_MUL_POS_LT] THEN
  ASM_INT_ARITH_TAC);;

let SRC_SIGN_MUL = prove
 (`!a:int b:int c:int.
        ~(b = &0) /\ ~(c = &0)
        ==> (if a < &0 /\ b * c < &0 then --(&1) else &1):int =
            (if a < &0 /\ b < &0 then --(&1) else &1) *
            (if a < &0 /\ c < &0 then --(&1) else &1)`,
  ASM_SMT_TAC[SRC_MUL_LT0]);;

(* ------------------------------------------------------------------------- *)
(* The product formula R(a,b) for all large enough s: primes outside 2ab     *)
(* contribute 1, R is multiplicative in each argument, and R(a,b) for        *)
(* every nonzero b follows from b = -1 and b prime.                          *)
(* ------------------------------------------------------------------------- *)

let SRC_REDUCE = prove
 (`!a b s t.
        (!p. p IN s ==> prime p) /\ t SUBSET s /\ 2 IN t /\
        (!p. prime p /\ ~(p IN t) ==> ~(&p divides a) /\ ~(&p divides b))
        ==> iproduct s (\p. hilbert_symbol p a b) =
            iproduct t (\p. hilbert_symbol p a b)`,
  ASM_SMT_TAC[IPRODUCT_SUPERSET; HILBERT_SYMBOL_UNIT]);;

let SRC_MUL_RIGHT = prove
 (`!a b c.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\
        (!s. FINITE s /\ (!p. p IN s ==> prime p) /\
             (!p. prime p /\ &p divides &2 * a * b ==> p IN s)
             ==> iproduct s (\p. hilbert_symbol p a b) *
                 (if a < &0 /\ b < &0 then --(&1) else &1) = &1) /\
        (!s. FINITE s /\ (!p. p IN s ==> prime p) /\
             (!p. prime p /\ &p divides &2 * a * c ==> p IN s)
             ==> iproduct s (\p. hilbert_symbol p a c) *
                 (if a < &0 /\ c < &0 then --(&1) else &1) = &1)
        ==> !s. FINITE s /\ (!p. p IN s ==> prime p) /\
                (!p. prime p /\ &p divides &2 * a * (b * c) ==> p IN s)
                ==> iproduct s (\p. hilbert_symbol p a (b * c)) *
                    (if a < &0 /\ b * c < &0 then --(&1) else &1) = &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  X_GEN_TAC `s:num->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `iproduct s (\p. hilbert_symbol p a (b * c)) =
    iproduct s (\p. hilbert_symbol p a b) *
    iproduct s (\p. hilbert_symbol p a c)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IPRODUCT_MUL; IPRODUCT_EQ; HILBERT_SYMBOL_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SRC_SIGN_MUL] THEN
  MATCH_MP_TAC(INT_RING
   `!x y z w:int. x * y = &1 /\ z * w = &1 ==> (x * z) * (y * w) = &1`) THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
  CONV_TAC INTEGER_RULE);;

let SRC_SYM = prove
 (`!a b.
        (!s. FINITE s /\ (!p. p IN s ==> prime p) /\
             (!p. prime p /\ &p divides &2 * a * b ==> p IN s)
             ==> iproduct s (\p. hilbert_symbol p a b) *
                 (if a < &0 /\ b < &0 then --(&1) else &1) = &1)
        ==> !s. FINITE s /\ (!p. p IN s ==> prime p) /\
                (!p. prime p /\ &p divides &2 * b * a ==> p IN s)
                ==> iproduct s (\p. hilbert_symbol p b a) *
                    (if b < &0 /\ a < &0 then --(&1) else &1) = &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `s:num->bool` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(\p. hilbert_symbol p b a) = (\p. hilbert_symbol p a b)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN MATCH_ACCEPT_TAC HILBERT_SYMBOL_SYM;
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let SRC_MUL_LEFT = prove
 (`!a b c.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\
        (!s. FINITE s /\ (!p. p IN s ==> prime p) /\
             (!p. prime p /\ &p divides &2 * a * c ==> p IN s)
             ==> iproduct s (\p. hilbert_symbol p a c) *
                 (if a < &0 /\ c < &0 then --(&1) else &1) = &1) /\
        (!s. FINITE s /\ (!p. p IN s ==> prime p) /\
             (!p. prime p /\ &p divides &2 * b * c ==> p IN s)
             ==> iproduct s (\p. hilbert_symbol p b c) *
                 (if b < &0 /\ c < &0 then --(&1) else &1) = &1)
        ==> !s. FINITE s /\ (!p. p IN s ==> prime p) /\
                (!p. prime p /\ &p divides &2 * (a * b) * c ==> p IN s)
                ==> iproduct s (\p. hilbert_symbol p (a * b) c) *
                    (if a * b < &0 /\ c < &0 then --(&1) else &1) = &1`,
  ASM_SMT_TAC[SRC_SYM; SRC_MUL_RIGHT]);;

let SRC_EXTEND = prove
 (`!a. ~(a = &0) /\
       (!s. FINITE s /\ (!p. p IN s ==> prime p) /\
            (!p. prime p /\ &p divides &2 * a * --(&1) ==> p IN s)
            ==> iproduct s (\p. hilbert_symbol p a (--(&1))) *
                (if a < &0 /\ --(&1:int) < &0 then --(&1) else &1) = &1) /\
       (!q. prime q
            ==> !s. FINITE s /\ (!p. p IN s ==> prime p) /\
                    (!p. prime p /\ &p divides &2 * a * &q ==> p IN s)
                    ==> iproduct s (\p. hilbert_symbol p a (&q)) *
                        (if a < &0 /\ (&q:int) < &0 then --(&1) else &1) =
                        &1)
       ==> !b. ~(b = &0)
               ==> !s. FINITE s /\ (!p. p IN s ==> prime p) /\
                       (!p. prime p /\ &p divides &2 * a * b ==> p IN s)
                       ==> iproduct s (\p. hilbert_symbol p a b) *
                           (if a < &0 /\ b < &0 then --(&1) else &1) = &1`,
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SRC_INT_INDUCT THEN
  ASM_SMT_TAC[SRC_MUL_RIGHT]);;

(* ------------------------------------------------------------------------- *)
(* Small facts for the base cases: divisibility of units and primes, and     *)
(* signs (-1)^((n-1)/2) in terms of n mod 4.                                 *)
(* ------------------------------------------------------------------------- *)

let SRC_NDIV_ONE = prove
 (`!p. prime p ==> ~(&p:int divides &1) /\ ~(&p:int divides --(&1))`,
  REWRITE_TAC[INT_DIVIDES_RNEG; GSYM num_divides; DIVIDES_ONE] THEN
  MESON_TAC[PRIME_1]);;

let SRC_NDIV_PRIME = prove
 (`!p q. prime p /\ prime q /\ ~(p = q) ==> ~(&p:int divides &q)`,
  SIMP_TAC[GSYM num_divides; DIVIDES_PRIME_PRIME]);;

let SRC_MOD4 = prove
 (`!n. ODD n ==> (EVEN((n - 1) DIV 2) <=> &n rem &4 = &1)`,
  GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST1_TAC o
    REWRITE_RULE[ODD_EXISTS; ADD1]) THEN
  REWRITE_TAC[ARITH_RULE `((2 * r + 1) - 1) DIV 2 = r`; INT_OF_NUM_REM;
    INT_OF_NUM_EQ] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `t:num` SUBST1_TAC)
   (REWRITE_RULE[EVEN_EXISTS; ODD_EXISTS; ADD1]
     (SPEC `r:num` EVEN_OR_ODD)) THEN
  REWRITE_TAC[ARITH_RULE `2 * 2 * t + 1 = (t:num) * 4 + 1`;
    ARITH_RULE `2 * (2 * t + 1) + 1 = (t:num) * 4 + 3`; MOD_MULT_ADD; EVEN_ADD;
    EVEN_MULT; ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let SRC_SIGN_ONE = prove
 (`!n. ODD n
       ==> --(&1:int) pow ((n - 1) DIV 2) =
           if &n rem &4 = &1 then &1 else --(&1)`,
  SIMP_TAC[INT_POW_NEG; INT_POW_ONE; SRC_MOD4]);;

let SRC_SIGN_PROD = prove
 (`!m n. ODD m /\ ODD n
         ==> --(&1:int) pow ((m - 1) DIV 2 * (n - 1) DIV 2) =
             if &m rem &4 = &1 \/ &n rem &4 = &1 then &1 else --(&1)`,
  SIMP_TAC[INT_POW_NEG; INT_POW_ONE; EVEN_MULT; SRC_MOD4]);;

(* ------------------------------------------------------------------------- *)
(* The base cases a, b in {-1, 2, odd primes}, up to symmetry: (-1,-1),      *)
(* (-1,2), (2,2), (-1,q), (2,q), (q,q) and (q,r) for distinct odd primes     *)
(* q and r (quadratic reciprocity).                                          *)
(* ------------------------------------------------------------------------- *)

let SRC_BASE_M1M1 = prove
 (`!a b. a = --(&1) /\ b = --(&1)
         ==> !s. FINITE s /\ (!p. p IN s ==> prime p) /\
                 (!p. prime p /\ &p divides &2 * a * b ==> p IN s)
                 ==> iproduct s (\p. hilbert_symbol p a b) *
                     (if a < &0 /\ b < &0 then --(&1) else &1) = &1`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  X_GEN_TAC `s:num->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`--(&1):int`; `--(&1):int`; `s:num->bool`; `{2}`]
    SRC_REDUCE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[PRIME_2; INT_DIVIDES_REFL; SRC_NDIV_ONE];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IPRODUCT_SING] THEN
  MP_TAC(SPECL [`--(&1):int`; `--(&1):int`; `0`; `0`; `--(&1):int`;
                `--(&1):int`] HILBERT_SYMBOL_TWO) THEN
  ASM_SMT_TAC[SRC_NDIV_ONE; PRIME_2;
    INT_REM_EQ]);;

let SRC_BASE_M12 = prove
 (`!a b. a = --(&1) /\ b = &2
         ==> !s. FINITE s /\ (!p. p IN s ==> prime p) /\
                 (!p. prime p /\ &p divides &2 * a * b ==> p IN s)
                 ==> iproduct s (\p. hilbert_symbol p a b) *
                     (if a < &0 /\ b < &0 then --(&1) else &1) = &1`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  X_GEN_TAC `s:num->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`--(&1):int`; `&2:int`; `s:num->bool`; `{2}`]
    SRC_REDUCE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[PRIME_2; INT_DIVIDES_RMUL; INT_DIVIDES_REFL; SRC_NDIV_PRIME];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IPRODUCT_SING] THEN
  MP_TAC(SPECL [`--(&1):int`; `&2:int`; `0`; `1`; `--(&1):int`;
                `&1:int`] HILBERT_SYMBOL_TWO) THEN
  ASM_SMT_TAC[SRC_NDIV_ONE;
    PRIME_2; INT_REM_EQ]);;

let SRC_BASE_22 = prove
 (`!a b. a = &2 /\ b = &2
         ==> !s. FINITE s /\ (!p. p IN s ==> prime p) /\
                 (!p. prime p /\ &p divides &2 * a * b ==> p IN s)
                 ==> iproduct s (\p. hilbert_symbol p a b) *
                     (if a < &0 /\ b < &0 then --(&1) else &1) = &1`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  X_GEN_TAC `s:num->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`&2:int`; `&2:int`; `s:num->bool`; `{2}`]
    SRC_REDUCE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[PRIME_2; INT_DIVIDES_RMUL; INT_DIVIDES_REFL; SRC_NDIV_PRIME];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IPRODUCT_SING] THEN
  MP_TAC(SPECL [`&2:int`; `&2:int`; `1`; `1`; `&1:int`;
                `&1:int`] HILBERT_SYMBOL_TWO) THEN
  ASM_SMT_TAC[SRC_NDIV_ONE;
    PRIME_2; INT_REM_EQ]);;

let SRC_BASE_M1P = prove
 (`!q a b. prime q /\ ~(q = 2) /\ a = --(&1) /\ b = &q
           ==> !s. FINITE s /\ (!p. p IN s ==> prime p) /\
                   (!p. prime p /\ &p divides &2 * a * b ==> p IN s)
                   ==> iproduct s (\p. hilbert_symbol p a b) *
                       (if a < &0 /\ b < &0 then --(&1) else &1) = &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN SUBST1_TAC))) THEN
  X_GEN_TAC `s:num->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ODD q /\ ~(&2:int divides &q)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_ODD; SRC_NDIV_PRIME; PRIME_2]; ALL_TAC] THEN
  MP_TAC(ISPECL [`--(&1):int`; `&q:int`; `s:num->bool`; `{2,q}`]
    SRC_REDUCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT; NOT_IN_EMPTY;
                    DE_MORGAN_THM] THEN
    ASM_MESON_TAC[PRIME_2; SRC_NDIV_ONE; SRC_NDIV_PRIME;
      INTEGER_RULE `!a b:int. &2 divides &2 * a * b /\ b divides &2 * a * b`];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[IPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY; INT_MUL_RID; HILBERT_SYMBOL_TWO_UNITS;
               SRC_NDIV_ONE; PRIME_2] THEN
  MP_TAC(SPECL [`q:num`; `--(&1):int`; `&q:int`; `0`; `1`; `--(&1):int`;
                `&1:int`] HILBERT_SYMBOL_ODD) THEN
  REWRITE_TAC[INT_POW; INT_POW_1; INT_MUL_LID; INT_MUL_RID] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SRC_NDIV_ONE]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[MULT_CLAUSES; INT_POW; INT_MUL_RID;
               INT_JACOBI_MINUS1; INT_ABS_NUM; INT_OF_NUM_LT;
               CONJUNCT1 LT] THEN
  ASM_SMT_TAC[INT_REM_EQ]);;

let SRC_BASE_2P = prove
 (`!q a b. prime q /\ ~(q = 2) /\ a = &2 /\ b = &q
           ==> !s. FINITE s /\ (!p. p IN s ==> prime p) /\
                   (!p. prime p /\ &p divides &2 * a * b ==> p IN s)
                   ==> iproduct s (\p. hilbert_symbol p a b) *
                       (if a < &0 /\ b < &0 then --(&1) else &1) = &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN SUBST1_TAC))) THEN
  X_GEN_TAC `s:num->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ODD q /\ ~(&2:int divides &q)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_ODD; SRC_NDIV_PRIME; PRIME_2]; ALL_TAC] THEN
  MP_TAC(ISPECL [`&2:int`; `&q:int`; `s:num->bool`; `{2,q}`]
    SRC_REDUCE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[PRIME_2; INT_DIVIDES_RMUL; INT_DIVIDES_REFL; SRC_NDIV_PRIME];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[IPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY; INT_MUL_RID] THEN
  MP_TAC(SPECL [`&2:int`; `&q:int`; `1`; `0`; `&1:int`;
                `&q:int`] HILBERT_SYMBOL_TWO) THEN
  REWRITE_TAC[INT_POW; INT_POW_1; INT_MUL_LID; INT_MUL_RID] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SRC_NDIV_ONE; PRIME_2]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`q:num`; `&2:int`; `&q:int`; `0`; `1`; `&2:int`;
                `&1:int`] HILBERT_SYMBOL_ODD) THEN
  REWRITE_TAC[INT_POW; INT_POW_1; INT_MUL_LID; INT_MUL_RID] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SRC_NDIV_ONE; SRC_NDIV_PRIME; PRIME_2];
                  ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[MULT_CLAUSES; INT_POW; INT_MUL_RID;
               INT_JACOBI_OF_2; INT_ABS_NUM; INT_OF_NUM_LT;
               CONJUNCT1 LT] THEN
  ASM_SMT_TAC[INT_REM_EQ]);;

let SRC_BASE_PP = prove
 (`!q a b. prime q /\ ~(q = 2) /\ a = &q /\ b = &q
           ==> !s. FINITE s /\ (!p. p IN s ==> prime p) /\
                   (!p. prime p /\ &p divides &2 * a * b ==> p IN s)
                   ==> iproduct s (\p. hilbert_symbol p a b) *
                       (if a < &0 /\ b < &0 then --(&1) else &1) = &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN SUBST1_TAC))) THEN
  X_GEN_TAC `s:num->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`&q:int`; `&q:int`; `s:num->bool`; `{2,q}`]
    SRC_REDUCE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT; DE_MORGAN_THM;
      SRC_NDIV_PRIME] THEN
    ASM_MESON_TAC[PRIME_2; INTEGER_RULE `!a b:int. &2 divides &2 * a * b /\ b
      divides &2 * a * b`];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[IPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY; INT_MUL_RID; HILBERT_SYMBOL_TWO_UNITS;
                 SRC_NDIV_PRIME; PRIME_2] THEN
  MP_TAC(SPECL [`q:num`; `&q:int`; `&q:int`; `1`; `1`; `&1:int`;
                `&1:int`] HILBERT_SYMBOL_ODD) THEN
  ASM_SMT_TAC[SRC_NDIV_ONE;
    INT_JACOBI_1; SRC_SIGN_ONE; INT_REM_EQ; PRIME_ODD]);;

let SRC_BASE_PQ = prove
 (`!q r a b. prime q /\ prime r /\ ~(q = 2) /\ ~(r = 2) /\ ~(q = r) /\
             a = &q /\ b = &r
             ==> !s. FINITE s /\ (!p. p IN s ==> prime p) /\
                     (!p. prime p /\ &p divides &2 * a * b ==> p IN s)
                     ==> iproduct s (\p. hilbert_symbol p a b) *
                         (if a < &0 /\ b < &0 then --(&1) else &1) = &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN SUBST1_TAC)))))) THEN
  X_GEN_TAC `s:num->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ODD q /\ ODD r /\ ~(&2:int divides &q) /\ ~(&2:int divides &r) /\
    ~(q = 0) /\ ~(r = 0) /\ coprime(q,r)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_ODD; SRC_NDIV_PRIME; PRIME_2; PRIME_IMP_NZ;
                  DISTINCT_PRIME_COPRIME];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&q:int`; `&r:int`; `s:num->bool`; `{2,q,r}`]
    SRC_REDUCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT; NOT_IN_EMPTY;
                    DE_MORGAN_THM] THEN
    ASM_MESON_TAC[PRIME_2; SRC_NDIV_PRIME; INTEGER_RULE
     `!a b:int. &2 divides &2 * a * b /\ a divides &2 * a * b /\
                b divides &2 * a * b`];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[IPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; INT_MUL_RID] THEN
  ASM_SIMP_TAC[HILBERT_SYMBOL_TWO_UNITS] THEN
  MAP_EVERY (fun l ->
    MP_TAC(SPECL l HILBERT_SYMBOL_ODD) THEN
    REWRITE_TAC[INT_POW; INT_POW_1; INT_MUL_LID; INT_MUL_RID] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[SRC_NDIV_ONE; SRC_NDIV_PRIME]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC)
   [[`q:num`; `&q:int`; `&r:int`; `1`; `0`; `&1:int`; `&r:int`];
    [`r:num`; `&q:int`; `&r:int`; `0`; `1`; `&q:int`; `&1:int`]] THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; INT_POW; INT_MUL_LID;
                  INT_MUL_RID; INT_JACOBI_NUMS; INT_OF_NUM_LT;
                  CONJUNCT1 LT] THEN
  ASM_SMT_TAC[JACOBI_RECIPROCITY; SRC_SIGN_PROD; JACOBI_CASES; JACOBI_EQ_0;
    INT_REM_EQ]);;

let SRC_BASE = prove
 (`!a b. (a = --(&1) \/ ?q. prime q /\ a = &q) /\
         (b = --(&1) \/ ?q. prime q /\ b = &q)
         ==> !s. FINITE s /\ (!p. p IN s ==> prime p) /\
                 (!p. prime p /\ &p divides &2 * a * b ==> p IN s)
                 ==> iproduct s (\p. hilbert_symbol p a b) *
                     (if a < &0 /\ b < &0 then --(&1) else &1) = &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC))
   (DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC)))
  THENL
   [MATCH_MP_TAC SRC_BASE_M1M1 THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[SRC_BASE_M12; SRC_BASE_M1P];
    ASM_SMT_TAC[SRC_SYM; SRC_BASE_M12; SRC_BASE_M1P];
    ASM_SMT_TAC[SRC_BASE_22; SRC_BASE_2P; SRC_SYM; SRC_BASE_PP;
      SRC_BASE_PQ]]);;

(* ------------------------------------------------------------------------- *)
(* Hilbert's reciprocity law.                                                *)
(* ------------------------------------------------------------------------- *)

let HILBERT_RECIPROCITY = prove
 (`!a b s.
        ~(a = &0) /\ ~(b = &0) /\ FINITE s /\ (!p. p IN s ==> prime p) /\
        (!p. prime p /\ &p divides &2 * a * b ==> p IN s)
        ==> iproduct s (\p. hilbert_symbol p a b) *
            (if a < &0 /\ b < &0 then --(&1) else &1) = &1`,
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN X_GEN_TAC `b:int` THEN
  ASM_CASES_TAC `b:int = &0` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (BINDER_CONV o BINDER_CONV) [IMP_CONJ] THEN
  GEN_REWRITE_TAC BINDER_CONV [RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC SRC_INT_INDUCT THEN REPEAT CONJ_TAC THENL
   [ALL_TAC; X_GEN_TAC `q:num` THEN DISCH_TAC; ASM_SMT_TAC[SRC_MUL_LEFT]] THEN
  UNDISCH_TAC `~(b:int = &0)` THEN SPEC_TAC(`b:int`,`b:int`) THEN
  MATCH_MP_TAC SRC_EXTEND THEN
  ASM_SMT_TAC[SRC_BASE; PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* Diagonal ternary forms and the product formula.                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* a x^2 + b y^2 + c z^2 and (-ac) X^2 + (-bc) Y^2 - Z^2: (x,y,z) goes to    *)
(* (x, y, cz) and (X,Y,Z) goes to (cX, cY, Z); each value is -c times the    *)
(* old one, and SHC_LOCAL_TRANSFER restores primitivity.                     *)
(* ------------------------------------------------------------------------- *)

let STL_HILBERT_SYMBOL_EQ_1 = prove
 (`!p a b:int.
        hilbert_symbol p a b = &1 <=>
        !k. ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                    &p pow k divides (a * x pow 2 + b * y pow 2 - z pow 2)`,
  ASM_SMT_TAC[hilbert_symbol]);;

let TERNARY_LOCAL_HILBERT = prove
 (`!p a b c.
        prime p /\ ~(a = &0) /\ ~(b = &0) /\ ~(c = &0)
        ==> ((!k. ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                          &p pow k divides
                          (a * x pow 2 + b * y pow 2 + c * z pow 2)) <=>
             hilbert_symbol p (--(a * c)) (--(b * c)) = &1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[STL_HILBERT_SYMBOL_EQ_1] THEN
  EQ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`p:num`;
      `\x:int y:int z:int. a * x pow 2 + b * y pow 2 + c * z pow 2`;
      `\x:int y:int z:int. --(a * c) * x pow 2 + --(b * c) * y pow 2 -
                           z pow 2`;
      `&1:int`; `&1:int`; `c:int`; `--c:int`] SHC_LOCAL_TRANSFER));
    MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`p:num`;
      `\x:int y:int z:int. --(a * c) * x pow 2 + --(b * c) * y pow 2 -
                           z pow 2`;
      `\x:int y:int z:int. a * x pow 2 + b * y pow 2 + c * z pow 2`;
      `c:int`; `c:int`; `&1:int`; `--c:int`] SHC_LOCAL_TRANSFER))] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Consequences of the product formula. The real factor of (-ac,-bc) is      *)
(* -1 iff a, b and c have the same sign.                                     *)
(* ------------------------------------------------------------------------- *)

let STL_SIGNS = prove
 (`!a b c:int.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0)
        ==> (--(a * c) < &0 /\ --(b * c) < &0 <=>
             &0 < a /\ &0 < b /\ &0 < c \/ a < &0 /\ b < &0 /\ c < &0)`,
  ASM_SMT_TAC[INT_MUL_POS_LT]);;

let STL_PRIMES_FINITE = prove
 (`!n:int q.
        ~(n = &0) /\ prime q
        ==> ?s. FINITE s /\ (!p. p IN s ==> prime p) /\
                (!p. prime p /\ &p divides n ==> p IN s) /\ q IN s`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `{p | prime p /\ p <= q + num_of_int(abs(n:int))}` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[FINITE_NUMSEG_LE];
    SIMP_TAC[];
    ASM_SMT_TAC[INT_DIVIDES_LE];
    ARITH_TAC]);;

let TERNARY_LOCAL_RECIPROCITY = prove
 (`!a b c q.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\ prime q /\
        ~(&0 < a /\ &0 < b /\ &0 < c) /\ ~(a < &0 /\ b < &0 /\ c < &0) /\
        (!p k. prime p /\ ~(p = q)
               ==> ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                           &p pow k divides
                           (a * x pow 2 + b * y pow 2 + c * z pow 2))
        ==> !k. ?x y z. ~(&q divides x /\ &q divides y /\ &q divides z) /\
                        &q pow k divides
                        (a * x pow 2 + b * y pow 2 + c * z pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. prime p /\ ~(p = q)
        ==> hilbert_symbol p (--(a * c)) (--(b * c)) = &1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TERNARY_LOCAL_HILBERT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TERNARY_LOCAL_HILBERT] THEN
  MP_TAC(SPECL [`&2 * --(a * c) * --(b * c):int`; `q:num`]
    STL_PRIMES_FINITE) THEN
  ASM_REWRITE_TAC[INT_ENTIRE; INT_NEG_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`--(a * c):int`; `--(b * c):int`; `s:num->bool`]
    HILBERT_RECIPROCITY) THEN
  ASM_REWRITE_TAC[INT_ENTIRE; INT_NEG_EQ_0] THEN
  MP_TAC(SPEC_ALL STL_SIGNS) THEN
  ASM_SMT_TAC[IPRODUCT_DELETE; IPRODUCT_EQ_1]);;

let TERNARY_REAL_RECIPROCITY = prove
 (`!a b c.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\
        (!p k. prime p
               ==> ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                           &p pow k divides
                           (a * x pow 2 + b * y pow 2 + c * z pow 2))
        ==> ~(&0 < a /\ &0 < b /\ &0 < c) /\ ~(a < &0 /\ b < &0 /\ c < &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. prime p ==> hilbert_symbol p (--(a * c)) (--(b * c)) = &1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TERNARY_LOCAL_HILBERT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&2 * --(a * c) * --(b * c):int`; `2`]
    STL_PRIMES_FINITE) THEN
  ASM_REWRITE_TAC[INT_ENTIRE; INT_NEG_EQ_0; INT_OF_NUM_EQ; ARITH_EQ;
                  PRIME_2] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`--(a * c):int`; `--(b * c):int`; `s:num->bool`]
    HILBERT_RECIPROCITY) THEN
  ASM_SIMP_TAC[INT_ENTIRE; INT_NEG_EQ_0; IPRODUCT_EQ_1; STL_SIGNS;
    INT_MUL_LID] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Real zeros when the signs are mixed, and Hasse-Minkowski without the      *)
(* real place.                                                               *)
(* ------------------------------------------------------------------------- *)

let STL_SQRT_PAIR = prove
 (`!u v:real.
        &0 < u /\ v < &0 \/ u < &0 /\ &0 < v
        ==> ~(sqrt v = &0) /\ u * sqrt v pow 2 + v * sqrt u pow 2 = &0`,
  ASM_SMT_TAC[REAL_SQRT_POW_2]);;

let STL_REAL_ZERO_REAL = prove
 (`!A B C:real.
        ~(A = &0) /\ ~(B = &0) /\ ~(C = &0) /\
        ~(&0 < A /\ &0 < B /\ &0 < C) /\ ~(A < &0 /\ B < &0 /\ C < &0)
        ==> ?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                    A * x pow 2 + B * y pow 2 + C * z pow 2 = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(&0 < A /\ B < &0 \/ A < &0 /\ &0 < B) \/
    (&0 < A /\ C < &0 \/ A < &0 /\ (&0:real) < C)`
  MP_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(DISJ_CASES_THEN (STRIP_ASSUME_TAC o MATCH_MP STL_SQRT_PAIR))
    THENL
     [MAP_EVERY EXISTS_TAC [`sqrt B`; `sqrt A`; `&0`];
      MAP_EVERY EXISTS_TAC [`sqrt C`; `&0`; `sqrt A`]] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let STL_REAL_ZERO = prove
 (`!a b c:int.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\
        ~(&0 < a /\ &0 < b /\ &0 < c) /\ ~(a < &0 /\ b < &0 /\ c < &0)
        ==> ?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                    real_of_int a * x pow 2 + real_of_int b * y pow 2 +
                    real_of_int c * z pow 2 = &0`,
  ASM_SMT_TAC[int_lt; int_of_num_th; STL_REAL_ZERO_REAL]);;

let HASSE_MINKOWSKI_TERNARY_FINITE = prove
 (`!a b c.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0)
        ==> ((?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                      a * x pow 2 + b * y pow 2 + c * z pow 2 = &0) <=>
             (!p k. prime p
                    ==> ?x y z. ~(&p divides x /\ &p divides y /\
                                  &p divides z) /\
                                &p pow k divides
                                (a * x pow 2 + b * y pow 2 + c * z pow 2)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HASSE_MINKOWSKI_TERNARY] THEN
  ASM_SMT_TAC[STL_REAL_ZERO; TERNARY_REAL_RECIPROCITY]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_hilbert_iface;;
type_invention_error := ellport_hilbert_tie;;
