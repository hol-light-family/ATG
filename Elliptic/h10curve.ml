(* ========================================================================= *)
(* The rank-one curve of the H10(Q) preprint.                                *)
(*                                                                           *)
(* The OpenAI preprint "Hilbert's tenth problem over the rational numbers"   *)
(* (2026) works with E: y^2 = x^3 - d^2 x over F = Q(sqrt 2), where          *)
(* d = 75 - 53 sqrt 2, and with its conjugate E'. Here F is sqrt2_field,     *)
(* whose elements are pairs (x,y) = x + y sqrt 2, with the conjugation       *)
(* sqrt2_conj and the real embedding sqrt2_emb.                              *)
(*                                                                           *)
(* General results for number fields: the 2-isogeny bound                    *)
(* 2^r |T| <= |D| |D'| from classes of the descent maps                      *)
(* (NF_ISOG2_RANK_BOUND_CLASSES), and points of infinite order from square   *)
(* classes (EC_ISOG2_ALPHA_NONTORSION).                                      *)
(*                                                                           *)
(* Q(sqrt 2): the units are +-(1 + sqrt 2)^n for integers n (SQRT2_UNITS),   *)
(* Z[sqrt 2] is a PID (SQRT2_INTEGERS_PID), and an element with even         *)
(* valuations is c y^2 with c in {1, -1, 1 + sqrt 2, -1 - sqrt 2}, or a      *)
(* square if it is totally positive (SQRT2_TOTALLY_POSITIVE_SQUARE).         *)
(*                                                                           *)
(* The curve:                                                                *)
(* - the descent map of E has 8 classes and that of the 2-isogenous curve    *)
(*   only squares (H10Q_ALPHA_CLASSES, H10Q_DUAL_ALPHA_SQUARE), and          *)
(*   (799 - 565 sqrt 2, -31800 + 22486 sqrt 2) has infinite order;           *)
(* - the preprint's Proposition 2.1: E(F) has rank one, and m E(F) = Z P for *)
(*   some m > 0 and some P of infinite order (H10Q_RANK_ONE_GENERATOR);      *)
(* - the discriminants of E and E' are units at the primes of F that are not *)
(*   over 2 or 7 (SWG_DISC_UNIT), and 7 is not a square modulo a prime       *)
(*   r = 1 (mod 8), r = 3 (mod 7) (SWF_SEVEN_NONRESIDUE).                    *)
(* ========================================================================= *)
(* Pruned for this repository: 119 of 147 theorems of this file are kept.    *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/h10examples.ml";;
needs "Elliptic/gauss.ml";;
needs "Elliptic/genocchi2.ml";;
needs "Elliptic/rankbound.ml";;
needs "Elliptic/formalgroup.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_h10curve_iface = !the_interface;;
let ellport_h10curve_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The field Q(sqrt 2).                                                      *)
(* ------------------------------------------------------------------------- *)

(* Pairs (x,y) stand for x + y sqrt 2.                                     *)

let sqrt2_field = new_definition
 `sqrt2_field = quadratic_ring rational_field (&0,&2)`;;

(* The conjugation x + y sqrt 2 |-> x - y sqrt 2.                            *)

let sqrt2_conj = define
 `sqrt2_conj (x:real,y:real) = (x,--y)`;;

(* The first real embedding; the second one is sqrt2_emb o sqrt2_conj.       *)

let sqrt2_emb = define
 `sqrt2_emb (x:real,y:real) = x + y * sqrt(&2)`;;

(* ------------------------------------------------------------------------- *)
(* Arithmetic of Q(sqrt 2): units and the Euclidean algorithm.               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Field basics.                                                             *)
(* ------------------------------------------------------------------------- *)

let SWA_NORM_NZ = prove
 (`!x y. rational x /\ rational y /\ ~(x = &0 /\ y = &0)
         ==> ~(x pow 2 - &2 * y pow 2 = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `y = &0` THENL
   [UNDISCH_TAC `~(x = &0 /\ y = &0)` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_RING;
    DISCH_TAC THEN MP_TAC(SPEC `x / y` FLT4_RATIONAL_SQUARE_NE_2) THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED] THEN
    UNDISCH_TAC `x pow 2 - &2 * y pow 2 = &0` THEN
    UNDISCH_TAC `~(y = &0)` THEN CONV_TAC REAL_FIELD]);;

let SQRT2_FIELD_CLAUSES = prove
 (`(!x y. (x,y) IN ring_carrier sqrt2_field <=> rational x /\ rational y) /\
  ring_0 sqrt2_field = (&0,&0) /\ ring_1 sqrt2_field = (&1,&0) /\
  (!x y. ring_neg sqrt2_field (x,y) = (--x,--y)) /\
  (!x1 y1 x2 y2.
     ring_add sqrt2_field (x1,y1) (x2,y2) = (x1 + x2,y1 + y2)) /\
  (!x1 y1 x2 y2.
     ring_sub sqrt2_field (x1,y1) (x2,y2) = (x1 - x2,y1 - y2)) /\
  (!x1 y1 x2 y2.
     ring_mul sqrt2_field (x1,y1) (x2,y2) =
     (x1 * x2 + &2 * y1 * y2,x1 * y2 + x2 * y1)) /\
  (!x y. rational x /\ rational y /\ ~(x = &0 /\ y = &0)
         ==> ring_inv sqrt2_field (x,y) =
             (x / (x pow 2 - &2 * y pow 2),
              --y / (x pow 2 - &2 * y pow 2))) /\
  (!n. ring_of_num sqrt2_field n = (&n,&0)) /\
  (!n. ring_of_int sqrt2_field n = (real_of_int n,&0))`,
  MP_TAC(SPEC `&2` SQO_CLAUSES) THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `&2`] QUADRATIC_RING_CLAUSES) THEN
  REWRITE_TAC[GSYM sqrt2_field; RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD;
              RATIONAL_NUM; RATIONAL_FIELD_OPS; REAL_MUL_LZERO;
              REAL_SUB_RZERO] THEN
  REPEAT(DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_RINV_UNIQUE THEN
  MP_TAC(SPEC_ALL SWA_NORM_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
   [RATIONAL_TAC;
    UNDISCH_TAC `~(x pow 2 - &2 * y pow 2 = &0)` THEN CONV_TAC REAL_FIELD]);;

let SQRT2_FIELD_NUMBER_FIELD = prove
 (`field sqrt2_field /\ number_field sqrt2_field /\
  ring_char sqrt2_field = 0`,
  ASM_SMT_TAC[QUADRATIC_RATIONAL_NUMBER_FIELD; int_of_num_th;
    SQUAREFREE_EXAMPLES; sqrt2_field;
    NUMBER_FIELD_IMP_FIELD; RING_CHAR_QUADRATIC_RING; IN_RATIONAL_FIELD;
      RATIONAL_NUM; RING_CHAR_RATIONAL_FIELD]);;

let SQRT2_INTEGERS = prove
 (`ring_carrier(ring_of_integers sqrt2_field) =
  {(a,b) | integer a /\ integer b}`,
  REWRITE_TAC[sqrt2_field; INTEGERS_DIOPHANTINE_ZSQRT2]);;

(* ------------------------------------------------------------------------- *)
(* Conjugation and the first real embedding.                                 *)
(* ------------------------------------------------------------------------- *)

let SQRT2_CONJ = prove
 (`ring_monomorphism(sqrt2_field,sqrt2_field) sqrt2_conj /\
  (!z. sqrt2_conj(sqrt2_conj z) = z) /\
  (!z. z IN ring_carrier sqrt2_field
       ==> sqrt2_conj z IN ring_carrier sqrt2_field) /\
  (!z. z IN ring_carrier(ring_of_integers sqrt2_field)
       ==> sqrt2_conj z IN ring_carrier(ring_of_integers sqrt2_field))`,
  REWRITE_TAC[RING_MONOMORPHISM_ALT; RING_HOMOMORPHISM; SQRT2_INTEGERS;
              SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; sqrt2_conj;
              SQRT2_FIELD_CLAUSES; IN_ELIM_PAIR_THM; PAIR_EQ; REAL_NEG_NEG;
              RATIONAL_NEG_EQ; INTEGER_NEG] THEN
  REAL_ARITH_TAC);;

let SWA_SQRT2_POW2 = prove
 (`sqrt(&2) pow 2 = &2`,
  SIMP_TAC[SQRT_POW_2; REAL_POS]);;

let SQRT2_EMB = prove
 (`(!z w. sqrt2_emb(ring_add sqrt2_field z w) = sqrt2_emb z + sqrt2_emb w) /\
  (!z w. sqrt2_emb(ring_sub sqrt2_field z w) = sqrt2_emb z - sqrt2_emb w) /\
  (!z w. sqrt2_emb(ring_mul sqrt2_field z w) = sqrt2_emb z * sqrt2_emb w) /\
  (!z. sqrt2_emb(ring_neg sqrt2_field z) = --(sqrt2_emb z)) /\
  (!z n. sqrt2_emb(ring_pow sqrt2_field z n) = sqrt2_emb z pow n) /\
  (!n. sqrt2_emb(ring_of_num sqrt2_field n) = &n) /\
  (!n. sqrt2_emb(ring_of_int sqrt2_field n) = real_of_int n) /\
  (!z. z IN ring_carrier sqrt2_field /\ ~(z = ring_0 sqrt2_field)
       ==> sqrt2_emb(ring_inv sqrt2_field z) = inv(sqrt2_emb z)) /\
  (!z. z IN ring_carrier sqrt2_field /\ sqrt2_emb z = &0
       ==> z = ring_0 sqrt2_field) /\
  (!z. sqrt2_emb(sqrt2_conj z) = FST z - SND z * sqrt(&2))`,
  SUBGOAL_THEN
   `!z w. sqrt2_emb(ring_mul sqrt2_field z w) = sqrt2_emb z * sqrt2_emb w`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; SQRT2_FIELD_CLAUSES; sqrt2_emb] THEN
    MP_TAC SWA_SQRT2_POW2 THEN CONV_TAC REAL_RING;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `sqrt2_emb(ring_1 sqrt2_field) = &1` ASSUME_TAC THENL
   [REWRITE_TAC[SQRT2_FIELD_CLAUSES; sqrt2_emb] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  TRY(REWRITE_TAC[FORALL_PAIR_THM; SQRT2_FIELD_CLAUSES; sqrt2_emb;
                  sqrt2_conj] THEN
      REAL_ARITH_TAC) THENL
   [GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow; real_pow];
    ASM_SMT_TAC[REAL_MUL_RINV_UNIQ; FIELD_MUL_RINV; SQRT2_FIELD_NUMBER_FIELD];
    REWRITE_TAC[FORALL_PAIR_THM; SQRT2_FIELD_CLAUSES; sqrt2_emb; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL SWA_NORM_NZ) THEN
    ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
    UNDISCH_TAC `x + y * sqrt (&2) = &0` THEN
    MP_TAC SWA_SQRT2_POW2 THEN CONV_TAC REAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* The units. A unit has norm +-1, and multiplying x + y sqrt 2 by u or by   *)
(* u^-1 = -1 + sqrt 2 lowers |y| (descent on |y|).                           *)
(* ------------------------------------------------------------------------- *)

let SWA_MUL_CANCEL = prove
 (`!r u v x:A.
        u IN ring_carrier r /\ v IN ring_carrier r /\ x IN ring_carrier r /\
        ring_mul r u v = ring_1 r
        ==> ring_mul r x u = ring_mul r u x /\
            ring_mul r (ring_neg r x) u = ring_neg r (ring_mul r u x) /\
            ring_mul r (ring_mul r v x) u = x /\
            ring_mul r (ring_neg r (ring_mul r v x)) u = ring_neg r x /\
            ring_mul r (ring_1 r) u = ring_mul r u (ring_1 r) /\
            ring_mul r (ring_neg r (ring_1 r)) u =
            ring_neg r (ring_mul r u (ring_1 r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN RING_TAC);;

let SWA_UNIT_FORMS_MUL1 = prove
 (`!r u v w:A.
        u IN ring_carrier r /\ v IN ring_carrier r /\
        ring_mul r u v = ring_1 r /\
        (?n. w = ring_pow r u n \/ w = ring_neg r (ring_pow r u n) \/
             w = ring_pow r v n \/ w = ring_neg r (ring_pow r v n))
        ==> ?n. ring_mul r w u = ring_pow r u n \/
                ring_mul r w u = ring_neg r (ring_pow r u n) \/
                ring_mul r w u = ring_pow r v n \/
                ring_mul r w u = ring_neg r (ring_pow r v n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n:num` MP_TAC)))) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THENL
   [EXISTS_TAC `SUC n`;
    EXISTS_TAC `SUC n`;
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `m:num` SUBST1_TAC)
     (SPEC `n:num` num_CASES) THENL [EXISTS_TAC `1`; EXISTS_TAC `m:num`];
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `m:num` SUBST1_TAC)
     (SPEC `n:num` num_CASES) THENL [EXISTS_TAC `1`; EXISTS_TAC `m:num`]] THEN
  REWRITE_TAC[ring_pow] THEN
  ASM_SIMP_TAC[SWA_MUL_CANCEL; RING_POW; RING_POW_1; RING_MUL_RID]);;

let SWA_UNIT_FORMS_MUL2 = prove
 (`!r u v w:A.
        u IN ring_carrier r /\ v IN ring_carrier r /\
        ring_mul r u v = ring_1 r /\
        (?n. w = ring_pow r u n \/ w = ring_neg r (ring_pow r u n) \/
             w = ring_pow r v n \/ w = ring_neg r (ring_pow r v n))
        ==> ?n. ring_mul r w v = ring_pow r u n \/
                ring_mul r w v = ring_neg r (ring_pow r u n) \/
                ring_mul r w v = ring_pow r v n \/
                ring_mul r w v = ring_neg r (ring_pow r v n)`,
  ASM_SMT_TAC[SWA_UNIT_FORMS_MUL1; RING_MUL_SYM]);;

let SWA_UNIT_STEP = prove
 (`!x y. integer y /\ ~(y = &0) /\
         (x pow 2 - &2 * y pow 2 = &1 \/ x pow 2 - &2 * y pow 2 = -- &1)
         ==> abs(x - y) < abs y \/ abs(x + y) < abs y`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `&1 <= y pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_SQUARE_ABS; REAL_ABS_INTEGER_LEMMA];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs y <= abs x /\ abs x < abs(&2 * y)` MP_TAC THENL
   [REWRITE_TAC[REAL_LE_SQUARE_ABS; REAL_LT_SQUARE_ABS] THEN
    ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let SWA_UNIT_BASE = prove
 (`!x. x pow 2 - &2 * &0 pow 2 = &1 \/ x pow 2 - &2 * &0 pow 2 = -- &1
       ==> ?n. (x,&0) = ring_pow sqrt2_field (&1,&1) n \/
               (x,&0) =
               ring_neg sqrt2_field (ring_pow sqrt2_field (&1,&1) n) \/
               (x,&0) = ring_pow sqrt2_field (-- &1,&1) n \/
               (x,&0) =
               ring_neg sqrt2_field (ring_pow sqrt2_field (-- &1,&1) n)`,
  GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `0` THEN
  REWRITE_TAC[ring_pow; SQRT2_FIELD_CLAUSES; PAIR_EQ; REAL_NEG_0] THEN
  SUBGOAL_THEN `x pow 2 = &1` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_POW_2];
    CONV_TAC REAL_RING]);;

let SWA_UV = prove
 (`(&1,&1) IN ring_carrier sqrt2_field /\
   (-- &1,&1) IN ring_carrier sqrt2_field /\
   ring_mul sqrt2_field (&1,&1) (-- &1,&1) = ring_1 sqrt2_field`,
  REWRITE_TAC[SQRT2_FIELD_CLAUSES; RATIONAL_NUM; RATIONAL_NEG_EQ; PAIR_EQ] THEN
  REAL_ARITH_TAC);;

let SWA_UNIT_DESCENT = prove
 (`!x y. integer x /\ integer y /\
         (x pow 2 - &2 * y pow 2 = &1 \/ x pow 2 - &2 * y pow 2 = -- &1)
         ==> ?n. (x,y) = ring_pow sqrt2_field (&1,&1) n \/
                 (x,y) =
                 ring_neg sqrt2_field (ring_pow sqrt2_field (&1,&1) n) \/
                 (x,y) = ring_pow sqrt2_field (-- &1,&1) n \/
                 (x,y) =
                 ring_neg sqrt2_field (ring_pow sqrt2_field (-- &1,&1) n)`,
  SUBGOAL_THEN
   `!N x y. integer x /\ integer y /\ abs y <= &N /\
            (x pow 2 - &2 * y pow 2 = &1 \/ x pow 2 - &2 * y pow 2 = -- &1)
            ==> ?n. (x,y) = ring_pow sqrt2_field (&1,&1) n \/
                    (x,y) =
                    ring_neg sqrt2_field (ring_pow sqrt2_field (&1,&1) n) \/
                    (x,y) = ring_pow sqrt2_field (-- &1,&1) n \/
                    (x,y) =
                    ring_neg sqrt2_field (ring_pow sqrt2_field (-- &1,&1) n)`
  ASSUME_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[integer]] THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (ASM_CASES_TAC `y = &0` THENL
    [ASM_SMT_TAC[SWA_UNIT_BASE];
     ALL_TAC])
  THENL [ASM_MESON_TAC[REAL_ARITH `abs y <= &0 ==> y = &0`]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL SWA_UNIT_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [SUBGOAL_THEN `(x,y) = ring_mul sqrt2_field (&2 * y - x,x - y) (&1,&1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[SQRT2_FIELD_CLAUSES; PAIR_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[SWA_UNIT_FORMS_MUL1; SWA_UV; INTEGER_CLOSED; REAL_LT_INTEGERS];
    SUBGOAL_THEN `(x,y) = ring_mul sqrt2_field (x + &2 * y,x + y) (-- &1,&1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[SQRT2_FIELD_CLAUSES; PAIR_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[SWA_UNIT_FORMS_MUL2; SWA_UV; INTEGER_CLOSED;
      REAL_LT_INTEGERS]]);;

let SWA_UNIT_NORM = prove
 (`!e. ring_unit (ring_of_integers sqrt2_field) e
       ==> ?x y. e = (x,y) /\ integer x /\ integer y /\
                 (x pow 2 - &2 * y pow 2 = &1 \/
                  x pow 2 - &2 * y pow 2 = -- &1)`,
  REWRITE_TAC[FORALL_PAIR_THM; ring_unit; SQRT2_INTEGERS; RING_OF_INTEGERS;
              IN_ELIM_PAIR_THM; EXISTS_PAIR_THM; SQRT2_FIELD_CLAUSES;
              PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`x:real`; `y:real`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`x pow 2 - &2 * y pow 2`; `a pow 2 - &2 * b pow 2`]
    INTEGER_ABS_MUL_EQ_1) THEN
  ASM_SIMP_TAC[INTEGER_CLOSED] THEN
  SUBGOAL_THEN `(x pow 2 - &2 * y pow 2) * (a pow 2 - &2 * b pow 2) = &1`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`x * a + &2 * y * b = &1`; `x * b + a * y = &0`] THEN
    CONV_TAC REAL_RING;
    REAL_ARITH_TAC]);;

let SWA_UNIT_FORMS = prove
 (`!n. ring_unit (ring_of_integers sqrt2_field)
         (ring_pow sqrt2_field (&1,&1) n) /\
       ring_unit (ring_of_integers sqrt2_field)
         (ring_neg sqrt2_field (ring_pow sqrt2_field (&1,&1) n)) /\
       ring_unit (ring_of_integers sqrt2_field)
         (ring_pow sqrt2_field (-- &1,&1) n) /\
       ring_unit (ring_of_integers sqrt2_field)
         (ring_neg sqrt2_field (ring_pow sqrt2_field (-- &1,&1) n))`,
  SUBGOAL_THEN
   `ring_unit (ring_of_integers sqrt2_field) (&1,&1) /\
    ring_unit (ring_of_integers sqrt2_field) (-- &1,&1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_unit; SQRT2_INTEGERS; RING_OF_INTEGERS;
                IN_ELIM_PAIR_THM; EXISTS_PAIR_THM; SQRT2_FIELD_CLAUSES;
                PAIR_EQ; INTEGER_CLOSED; INTEGER_NEG] THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`-- &1`; `&1`];
      MAP_EVERY EXISTS_TAC [`&1`; `&1`]] THEN
    REWRITE_TAC[INTEGER_CLOSED; INTEGER_NEG] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_UNIT_POW; RING_UNIT_NEG; RING_OF_INTEGERS]);;

let SQRT2_UNITS = prove
 (`!e. ring_unit (ring_of_integers sqrt2_field) e <=>
      ?n. e = ring_pow sqrt2_field (&1,&1) n \/
          e = ring_neg sqrt2_field (ring_pow sqrt2_field (&1,&1) n) \/
          e = ring_pow sqrt2_field (-- &1,&1) n \/
          e = ring_neg sqrt2_field (ring_pow sqrt2_field (-- &1,&1) n)`,
  ASM_SMT_TAC[SWA_UNIT_NORM; SWA_UNIT_DESCENT;
    SWA_UNIT_FORMS]);;

(* ------------------------------------------------------------------------- *)
(* The units modulo squares: the classes of 1, -1, u and -u.                 *)
(* ------------------------------------------------------------------------- *)

let SWA_CLASS_FORMS = prove
 (`!r u v:A m.
        u IN ring_carrier r /\ v IN ring_carrier r /\
        ring_mul r u v = ring_1 r
        ==> ring_pow r u (2 * m) =
            ring_mul r (ring_1 r) (ring_pow r (ring_pow r u m) 2) /\
            ring_neg r (ring_pow r u (2 * m)) =
            ring_mul r (ring_neg r (ring_1 r))
                       (ring_pow r (ring_pow r u m) 2) /\
            ring_pow r v (2 * m) =
            ring_mul r (ring_1 r) (ring_pow r (ring_pow r v m) 2) /\
            ring_neg r (ring_pow r v (2 * m)) =
            ring_mul r (ring_neg r (ring_1 r))
                       (ring_pow r (ring_pow r v m) 2) /\
            ring_pow r u (SUC(2 * m)) =
            ring_mul r u (ring_pow r (ring_pow r u m) 2) /\
            ring_neg r (ring_pow r u (SUC(2 * m))) =
            ring_mul r (ring_neg r u) (ring_pow r (ring_pow r u m) 2) /\
            ring_pow r v (SUC(2 * m)) =
            ring_mul r u (ring_pow r (ring_pow r v (SUC m)) 2) /\
            ring_neg r (ring_pow r v (SUC(2 * m))) =
            ring_mul r (ring_neg r u) (ring_pow r (ring_pow r v (SUC m)) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_POW;
    ARITH_RULE `m * 2 = 2 * m`; ARITH_RULE `2 * SUC m = SUC(SUC(2 * m))`;
    ring_pow] THEN
  MP_TAC(ISPECL [`r:A ring`; `u:A`; `2 * m`] RING_POW) THEN
  MP_TAC(ISPECL [`r:A ring`; `v:A`; `2 * m`] RING_POW) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_pow r u (2 * m):A`,`x:A`) THEN
  SPEC_TAC(`ring_pow r v (2 * m):A`,`y:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN RING_TAC);;

let SQRT2_UNIT_CLASSES = prove
 (`!e. ring_unit (ring_of_integers sqrt2_field) e
      ==> ?c w. c IN {(&1,&0),(-- &1,&0),(&1,&1),(-- &1,-- &1)} /\
                ring_unit (ring_of_integers sqrt2_field) w /\
                e = ring_mul sqrt2_field c (ring_pow sqrt2_field w 2)`,
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [SQRT2_UNITS] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` MP_TAC) THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (REWRITE_RULE[EVEN_EXISTS; ODD_EXISTS] (SPEC `n:num` EVEN_OR_ODD)) THEN
  SIMP_TAC[SWA_CLASS_FORMS; SWA_UV] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THENL
   [MAP_EVERY EXISTS_TAC
     [`ring_1 sqrt2_field`; `ring_pow sqrt2_field (&1,&1) m`];
    MAP_EVERY EXISTS_TAC
     [`ring_neg sqrt2_field (ring_1 sqrt2_field)`;
      `ring_pow sqrt2_field (&1,&1) m`];
    MAP_EVERY EXISTS_TAC
     [`ring_1 sqrt2_field`; `ring_pow sqrt2_field (-- &1,&1) m`];
    MAP_EVERY EXISTS_TAC
     [`ring_neg sqrt2_field (ring_1 sqrt2_field)`;
      `ring_pow sqrt2_field (-- &1,&1) m`];
    MAP_EVERY EXISTS_TAC
     [`(&1,&1):real#real`; `ring_pow sqrt2_field (&1,&1) m`];
    MAP_EVERY EXISTS_TAC
     [`ring_neg sqrt2_field (&1,&1)`; `ring_pow sqrt2_field (&1,&1) m`];
    MAP_EVERY EXISTS_TAC
     [`(&1,&1):real#real`; `ring_pow sqrt2_field (-- &1,&1) (SUC m)`];
    MAP_EVERY EXISTS_TAC
     [`ring_neg sqrt2_field (&1,&1)`;
      `ring_pow sqrt2_field (-- &1,&1) (SUC m)`]] THEN
  ASM_SIMP_TAC[SWA_UNIT_FORMS; SQRT2_FIELD_CLAUSES; IN_INSERT; REAL_NEG_0]);;

(* ------------------------------------------------------------------------- *)
(* Z[sqrt 2] is norm-Euclidean: rounding both coordinates of a / b leaves    *)
(* a remainder of norm at most half the norm of b.                           *)
(* ------------------------------------------------------------------------- *)

let SWA_ROUND = prove
 (`!c m. ~(m = &0) ==> ?q. integer q /\ abs(c - m * q) <= abs m / &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `c / m` INTEGER_ROUND) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `c - m * q = m * (c / m - q)` SUBST1_TAC THENL
   [UNDISCH_TAC `~(m = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH `x * y <= x * (&1 / &2) ==> x * y <= x / &2`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

let SWA_EUCLID = prove
 (`!a1 a2 b1 b2.
        integer a1 /\ integer a2 /\ integer b1 /\ integer b2 /\
        ~(b1 = &0 /\ b2 = &0)
        ==> ?q1 q2. integer q1 /\ integer q2 /\
                    abs((a1 - (b1 * q1 + &2 * b2 * q2)) pow 2 -
                        &2 * (a2 - (b1 * q2 + q1 * b2)) pow 2) <
                    abs(b1 pow 2 - &2 * b2 pow 2)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `m = b1 pow 2 - &2 * b2 pow 2` THEN
  SUBGOAL_THEN `~(m = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SWA_NORM_NZ; RATIONAL_CLOSED];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1 * b1 - &2 * a2 * b2`; `m:real`] SWA_ROUND) THEN
  MP_TAC(SPECL [`a2 * b1 - a1 * b2`; `m:real`] SWA_ROUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q2:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`q1:real`; `q2:real`] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `r1 = (a1 * b1 - &2 * a2 * b2) - m * q1` THEN
  ABBREV_TAC `r2 = (a2 * b1 - a1 * b2) - m * q2` THEN
  SUBGOAL_THEN
   `((a1 - (b1 * q1 + &2 * b2 * q2)) pow 2 -
     &2 * (a2 - (b1 * q2 + q1 * b2)) pow 2) * m =
    r1 pow 2 - &2 * r2 pow 2`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["r1"; "r2"; "m"] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `r1 pow 2 <= m pow 2 / &4 /\ r2 pow 2 <= m pow 2 / &4`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`2`; `abs r1`; `abs m / &2`] REAL_POW_LE2);
      MP_TAC(SPECL [`2`; `abs r2`; `abs m / &2`] REAL_POW_LE2)] THEN
    ASM_SMT_TAC[REAL_POW2_ABS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < abs m` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM REAL_ABS_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`abs((a1 - (b1 * q1 + &2 * b2 * q2)) pow 2 -
         &2 * (a2 - (b1 * q2 + q1 * b2)) pow 2)`;
    `abs m`; `abs m`] REAL_LT_RMUL_EQ) THEN
  ASM_SMT_TAC[REAL_LE_POW_2; REAL_LT_SQUARE]);;

let SWA_NUM_NORM = prove
 (`!x y. integer x /\ integer y
         ==> &(@k. &k = abs(x pow 2 - &2 * y pow 2)) =
             abs(x pow 2 - &2 * y pow 2)`,
  ASM_SMT_TAC[INTEGER_CLOSED; integer]);;

let SQRT2_INTEGERS_PID = prove
 (`PID(ring_of_integers sqrt2_field)`,
  MATCH_MP_TAC EUCLIDEAN_DOMAIN_IMP_PID THEN
  SIMP_TAC[INTEGRAL_DOMAIN_RING_OF_INTEGERS; SQRT2_FIELD_NUMBER_FIELD;
    euclidean_ring] THEN
  EXISTS_TAC `\z:real#real. @k. &k = abs(FST z pow 2 - &2 * SND z pow 2)` THEN
  REWRITE_TAC[SQRT2_INTEGERS; RING_OF_INTEGERS; FORALL_PAIR_THM;
              EXISTS_PAIR_THM; IN_ELIM_PAIR_THM; SQRT2_FIELD_CLAUSES;
              PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`; `b1:real`; `b2:real`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL SWA_EUCLID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:real` (X_CHOOSE_THEN `q2:real`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`q1:real`; `q2:real`; `a1 - (b1 * q1 + &2 * b2 * q2)`;
    `a2 - (b1 * q2 + q1 * b2)`] THEN
  ASM_SMT_TAC[SWA_NUM_NORM; INTEGER_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* Primes of Z[sqrt 2].                                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Integers in a prime of O.                                                 *)
(* ------------------------------------------------------------------------- *)

let SWP_INTEGERS_PAIR = prove
 (`!a b. (a,b) IN ring_carrier(ring_of_integers sqrt2_field) <=>
         integer a /\ integer b`,
  REWRITE_TAC[SQRT2_INTEGERS; IN_ELIM_PAIR_THM]);;

let SWP_PRIME_INT = prove
 (`!P. prime_ideal (ring_of_integers sqrt2_field) P /\
       ~(P = {ring_0 sqrt2_field})
       ==> prime(ring_char(nf_residue_field sqrt2_field P)) /\
           !m. (real_of_int m,&0) IN P <=>
               &(ring_char(nf_residue_field sqrt2_field P)) divides m`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`sqrt2_field`; `P:real#real->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[SQRT2_FIELD_NUMBER_FIELD] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[nf_residue_field] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers sqrt2_field`; `P:real#real->bool`;
                 `ring_char(quotient_ring (ring_of_integers sqrt2_field) P)`]
    RING_OF_INT_IN_PRIME_IDEAL) THEN
  ASM_SIMP_TAC[RING_OF_NUM_IN_PRIME_IDEAL; RING_OF_INTEGERS;
    SQRT2_FIELD_CLAUSES]);;

let SWP_IDEAL_SHIFT = prove
 (`!r j x y:A.
        ring_ideal r j /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_sub r x y IN j
        ==> (x IN j <=> y IN j)`,
  ASM_SMT_TAC[RING_COSET_EQ; RING_COSET_EQ_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* Residue fields where sqrt 2 = s.                                          *)
(* ------------------------------------------------------------------------- *)

let SQRT2_PRIME_RESIDUES = prove
 (`!P s. prime_ideal (ring_of_integers sqrt2_field) P /\
        ~(P = {ring_0 sqrt2_field}) /\
        (--(real_of_int s),&1) IN P
        ==> (!y. y IN ring_carrier(nf_residue_field sqrt2_field P)
                 ==> ?n. y = ring_of_int (nf_residue_field sqrt2_field P) n) /\
            CARD(ring_carrier(nf_residue_field sqrt2_field P)) =
            ring_char(nf_residue_field sqrt2_field P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SWP_PRIME_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(nf_residue_field sqrt2_field P)
        ==> ?n. y = ring_of_int (nf_residue_field sqrt2_field P) n`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real#real->bool` THEN
    ASM_SIMP_TAC[nf_residue_field; QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:real#real`
      (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
    SPEC_TAC(`z:real#real`,`z:real#real`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; SWP_INTEGERS_PAIR;
                INTEGER_AS_REAL_OF_INT] THEN
    MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `m:int` SUBST1_TAC)
                               (X_CHOOSE_THEN `n:int` SUBST1_TAC)) THEN
    EXISTS_TAC `m + n * s:int` THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
      RING_HOMOMORPHISM_RING_OF_INT (MATCH_MP RING_HOMOMORPHISM_RING_COSET
      th))]) THEN
    ASM_SIMP_TAC[RING_COSET_EQ; RING_OF_INT; SWP_INTEGERS_PAIR;
      INTEGER_REAL_OF_INT] THEN
    SUBGOAL_THEN
     `ring_sub (ring_of_integers sqrt2_field)
        (real_of_int m,real_of_int n)
        (ring_of_int (ring_of_integers sqrt2_field) (m + n * s)) =
      ring_mul (ring_of_integers sqrt2_field)
        (real_of_int n,&0) (--(real_of_int s),&1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS; SQRT2_FIELD_CLAUSES; PAIR_EQ;
                  int_add_th; int_mul_th] THEN
      CONJ_TAC THEN CONV_TAC REAL_RING;
      ASM_SMT_TAC[IN_RING_IDEAL_LMUL; SWP_INTEGERS_PAIR; INTEGER_REAL_OF_INT;
        INTEGER_CLOSED]];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ring_carrier(nf_residue_field sqrt2_field P) =
    {ring_of_int (nf_residue_field sqrt2_field P) n | n IN (:int)}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_GSPEC; RING_OF_INT; IN_ELIM_THM; IN_UNIV];
    MATCH_MP_TAC CARD_PRIME_SUBRING THEN ASM_MESON_TAC[PRIME_IMP_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* Only 2 ramifies.                                                          *)
(* ------------------------------------------------------------------------- *)

let SWP_DISCRIMINANT = prove
 (`number_field_discriminant sqrt2_field = &8`,
  MP_TAC(ISPECL [`sqrt2_field`; `(&0,&1):real#real`; `&2:int`]
    QUADRATIC_FIELD_DISCRIMINANT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SQRT2_FIELD_NUMBER_FIELD] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[sqrt2_field; SQO_EXTENSION_DEGREE; RATIONAL_NUM;
       QUADRATIC_RATIONAL_NONSQUARE; INT_ABS_NUM; NUM_OF_INT_OF_NUM;
       SQUAREFREE_EXAMPLES; int_of_num_th];
      ALL_TAC] THEN
    SIMP_TAC[SQRT2_FIELD_CLAUSES; RING_POW_2; RATIONAL_NUM] THEN
    ASM_SMT_TAC[SQUAREFREE_EXAMPLES];
    ASM_SMT_TAC[INT_REM_EQ]]);;

let SQRT2_UNRAMIFIED = prove
 (`!P. prime_ideal (ring_of_integers sqrt2_field) P /\
      ~(P = {ring_0 sqrt2_field}) /\
      ~(ring_char(nf_residue_field sqrt2_field P) = 2)
      ==> ramification_index (integer_ring,ring_of_integers sqrt2_field)
        (ring_of_int sqrt2_field) P = 1`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SWP_PRIME_INT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p = ring_char(nf_residue_field sqrt2_field P)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num sqrt2_field p IN P` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&p:int`) THEN
    REWRITE_TAC[int_of_num_th; INT_DIVIDES_REFL; SQRT2_FIELD_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`sqrt2_field`; `P:real#real->bool`; `p:num`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS_Q) THEN
  ASM_REWRITE_TAC[SQRT2_FIELD_NUMBER_FIELD] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(ARITH_RULE `~(1 < e) ==> 1 <= e ==> (e:num) = 1`) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`sqrt2_field`; `p:num`]
    NUMBER_FIELD_RAMIFIED_DISCRIMINANT) THEN
  ASM_REWRITE_TAC[SQRT2_FIELD_NUMBER_FIELD; SWP_DISCRIMINANT] THEN
  MATCH_MP_TAC(TAUT `a /\ ~b ==> ~(a <=> b)`) THEN CONJ_TAC THENL
   [EXISTS_TAC `P:real#real->bool` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM num_divides] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`3`; `p:num`; `2`] PRIME_DIVEXP) THEN
    ASM_SMT_TAC[DIVIDES_PRIME_PRIME; PRIME_2]]);;

(* ------------------------------------------------------------------------- *)
(* The prime above d = 75 - 53 sqrt 2.                                       *)
(* ------------------------------------------------------------------------- *)

let SWP_SEVEN = prove
 (`!a. integer a ==> ~(&7 * a = &75)`,
  ASM_SMT_TAC[INTEGER_AS_REAL_OF_INT]);;

let SWP_D_NOT_UNIT = prove
 (`~ring_unit (ring_of_integers sqrt2_field) (&75,-- &53)`,
  REWRITE_TAC[ring_unit; RING_OF_INTEGERS; EXISTS_PAIR_THM;
              SWP_INTEGERS_PAIR; SQRT2_FIELD_CLAUSES; PAIR_EQ] THEN
  ASM_SMT_TAC[SWP_SEVEN]);;

let SWP_D_CARRIER = prove
 (`(&75,-- &53) IN ring_carrier(ring_of_integers sqrt2_field) /\
   (&75,&53) IN ring_carrier(ring_of_integers sqrt2_field) /\
   (&75,-- &53) IN ring_carrier sqrt2_field /\
   (&75,&53) IN ring_carrier sqrt2_field /\
   ~((&75,-- &53) = ring_0 sqrt2_field) /\
   ~((&75,&53) = ring_0 sqrt2_field)`,
  ASM_SMT_TAC[SWP_INTEGERS_PAIR; SQRT2_FIELD_CLAUSES; INTEGER_CLOSED;
    RATIONAL_CLOSED]);;

let SWP_D_EXISTS = prove
 (`?P. prime_ideal (ring_of_integers sqrt2_field) P /\
       ~(P = {ring_0 sqrt2_field}) /\ (&75,-- &53) IN P`,
  ASM_SMT_TAC[NUMBER_FIELD_VALUATION_UNIT; SQRT2_FIELD_NUMBER_FIELD;
    SWP_D_NOT_UNIT; SWP_D_CARRIER; NUMBER_FIELD_VALUATION_PRIME_IDEAL;
    NUMBER_FIELD_VALUATION_RING_OF_INTEGERS]);;

let SWP_D_PRIME_FACTS = prove
 (`!P. prime_ideal (ring_of_integers sqrt2_field) P /\ (&75,-- &53) IN P
       ==> ~(P = {ring_0 sqrt2_field}) /\
           P SUBSET ring_carrier(ring_of_integers sqrt2_field) /\
           ring_char(nf_residue_field sqrt2_field P) = 7 /\
           (-- &3,&1) IN P /\
           !m n. (real_of_int m,real_of_int n) IN P <=>
                 &7 divides (m + &3 * n)`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN `~(P = {ring_0 sqrt2_field})` ASSUME_TAC THENL
   [ASM_SMT_TAC[SWP_D_CARRIER];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ring_char(nf_residue_field sqrt2_field P) = 7`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(real_of_int(&7),&0) IN P` MP_TAC THENL
     [SUBGOAL_THEN
       `(real_of_int(&7),&0) =
        ring_mul (ring_of_integers sqrt2_field) (&75,-- &53) (&75,&53)`
      SUBST1_TAC THENL
       [REWRITE_TAC[RING_OF_INTEGERS; SQRT2_FIELD_CLAUSES; int_of_num_th;
                    PAIR_EQ] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV;
        ASM_SIMP_TAC[IN_RING_IDEAL_RMUL; SWP_D_CARRIER]];
      SUBGOAL_THEN `prime 7` ASSUME_TAC THENL
       [CONV_TAC PRIME_CONV; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM num_divides; DIVIDES_PRIME_PRIME; SWP_PRIME_INT]];
    ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN `(-- &3,&1) IN P` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(-- &3,&1) =
      ring_mul (ring_of_integers sqrt2_field) (&75,-- &53) (-- &17,-- &12)`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS; SQRT2_FIELD_CLAUSES; PAIR_EQ] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      ASM_SIMP_TAC[IN_RING_IDEAL_RMUL; SWP_INTEGERS_PAIR; INTEGER_CLOSED]];
    ASM_SIMP_TAC[]] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers sqrt2_field`; `P:real#real->bool`;
                 `(real_of_int m,real_of_int n)`;
                 `(real_of_int(m + &3 * n),&0)`] SWP_IDEAL_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SWP_INTEGERS_PAIR; INTEGER_REAL_OF_INT;
                    INTEGER_CLOSED] THEN
    SUBGOAL_THEN
     `ring_sub (ring_of_integers sqrt2_field)
        (real_of_int m,real_of_int n) (real_of_int(m + &3 * n),&0) =
      ring_mul (ring_of_integers sqrt2_field) (real_of_int n,&0) (-- &3,&1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS; SQRT2_FIELD_CLAUSES; PAIR_EQ;
                  int_add_th; int_mul_th; int_of_num_th] THEN
      CONJ_TAC THEN CONV_TAC REAL_RING;
      ASM_SMT_TAC[IN_RING_IDEAL_LMUL; SWP_INTEGERS_PAIR; INTEGER_REAL_OF_INT;
        INTEGER_CLOSED]];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[SWP_PRIME_INT]]);;

let SQRT2_D_PRIME = prove
 (`(?P. prime_ideal (ring_of_integers sqrt2_field) P /\ (&75,-- &53) IN P) /\
  !P. prime_ideal (ring_of_integers sqrt2_field) P /\ (&75,-- &53) IN P
      ==> ~(P = {ring_0 sqrt2_field}) /\
          ring_char(nf_residue_field sqrt2_field P) = 7 /\
          (-- &3,&1) IN P /\
          dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I P
            (&75,-- &53) = &1 /\
          dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I P
            (&75,&53) = &0 /\
          !Q. prime_ideal (ring_of_integers sqrt2_field) Q /\
              (&75,-- &53) IN Q
              ==> Q = P`,
  CONJ_TAC THENL [MESON_TAC[SWP_D_EXISTS]; ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SWP_D_PRIME_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[CONJ_ASSOC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I P
      (&75,-- &53) +
      dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I P
        (&75,&53) = &1`
    MP_TAC THENL
     [ASM_SMT_TAC[NUMBER_FIELD_VALUATION_MUL; SQRT2_FIELD_NUMBER_FIELD;
       SWP_D_CARRIER; SQRT2_FIELD_CLAUSES; NF_RESIDUE_CHAR;
       SQRT2_UNRAMIFIED];
      ALL_TAC] THEN
    ASM_SMT_TAC[NUMBER_FIELD_VALUATION_PRIME_IDEAL;
      NUMBER_FIELD_VALUATION_RING_OF_INTEGERS; SQRT2_FIELD_NUMBER_FIELD;
      SWP_D_CARRIER];
    ALL_TAC] THEN
  X_GEN_TAC `Q:real#real->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM] THEN
  ASM_SMT_TAC[SWP_INTEGERS_PAIR; INTEGER_AS_REAL_OF_INT; SWP_D_PRIME_FACTS]);;

(* ------------------------------------------------------------------------- *)
(* Square classes of Q(sqrt 2).                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Elements with prescribed valuations when the ring of integers is a PID.   *)
(* ------------------------------------------------------------------------- *)

let SWB_PID_VALUATIONS_NUM = prove
 (`!k:A ring f:(A->bool)->num.
        number_field k /\ PID(ring_of_integers k) /\
        FINITE {P | prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0 k}) /\ ~(f P = 0)}
        ==> ?a. a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
                !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                    ==> dedekind_valuation (ring_of_integers k,k) I P a
                          = &(f P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `f:(A->bool)->num`]
    DEDEKIND_IDEAL_PRESCRIBED_VALUATIONS) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  ASM_SMT_TAC[PID; principal_ideal; IDEAL_GENERATED_EQ_0; RING_OF_INTEGERS;
    NUMBER_FIELD_VALUATION_RING_OF_INTEGERS]);;

let SWB_PID_VALUATIONS = prove
 (`!k:A ring e:(A->bool)->int.
        number_field k /\ PID(ring_of_integers k) /\
        FINITE {P | prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0 k}) /\ ~(e P = &0)}
        ==> ?y. y IN ring_carrier k /\ ~(y = ring_0 k) /\
                !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                    ==> dedekind_valuation (ring_of_integers k,k) I P y = e P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\P:A->bool. num_of_int(max (--(e P)) (&0))`]
    SWB_PID_VALUATIONS_NUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `\P:A->bool. num_of_int(max (e P) (&0))`]
    SWB_PID_VALUATIONS_NUM) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `(p /\ q) /\ (r ==> s ==> t) ==> (p ==> r) ==> (q ==> s) ==> t`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      FINITE_SUBSET)) THEN
    ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `y1:A` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `y2:A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `ring_div k y1 y2:A` THEN
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; RING_DIV; ring_div;
    INTEGRAL_DOMAIN_MUL_EQ_0; RING_INV; FIELD_IMP_INTEGRAL_DOMAIN;
    FIELD_INV_EQ_0; NUMBER_FIELD_VALUATION_DIV; RING_OF_INTEGERS_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Small general facts.                                                      *)
(* ------------------------------------------------------------------------- *)

let SWB_INT_HALF = prove
 (`!v:int. v = &2 * (v div &2) + v rem &2 /\
           (v rem &2 = &0 \/ v rem &2 = &1) /\
           (&2 divides v <=> v rem &2 = &0)`,
  ASM_SMT_TAC[INT_REM_EQ_0]);;

let SWB_RING_SQ = prove
 (`(!r:A ring a b c.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_mul r (ring_mul r a (ring_pow r b 2)) (ring_pow r c 2) =
            ring_mul r a (ring_pow r (ring_mul r b c) 2)) /\
   (!r:A ring a b c d.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_mul r (ring_mul r a (ring_pow r b 2))
                       (ring_mul r d (ring_pow r c 2)) =
            ring_mul r (ring_mul r a d) (ring_pow r (ring_mul r b c) 2))`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN RING_TAC);;

let SWB_NEG_TIMES_SQUARE = prove
 (`!a e. a < &0 ==> ~(&0 < a * e pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= --a * e pow 2` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The square classes.                                                       *)
(* ------------------------------------------------------------------------- *)

let SWB_CLASS_CARRIER = prove
 (`!c. c IN {(&1,&0),(-- &1,&0),(&1,&1),(-- &1,-- &1)}
       ==> c IN ring_carrier sqrt2_field`,
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SQRT2_FIELD_CLAUSES; RATIONAL_CLOSED]);;

let SWB_CLASSES_CORE = prove
 (`!x. x IN ring_carrier sqrt2_field /\ ~(x = ring_0 sqrt2_field) /\
      (!P. prime_ideal (ring_of_integers sqrt2_field) P /\
           ~(P = {ring_0 sqrt2_field}) /\ ~((&75,-- &53) IN P)
           ==> &2 divides dedekind_valuation
                 (ring_of_integers sqrt2_field,sqrt2_field) I P x)
      ==> ?c y. c IN {(&1,&0),(-- &1,&0),(&1,&1),(-- &1,-- &1)} /\
                y IN ring_carrier sqrt2_field /\ ~(y = ring_0 sqrt2_field) /\
                (x = ring_mul sqrt2_field c (ring_pow sqrt2_field y 2) \/
                 ~(!P. prime_ideal (ring_of_integers sqrt2_field) P /\
                       ~(P = {ring_0 sqrt2_field})
                       ==> &2 divides
                           dedekind_valuation
                             (ring_of_integers sqrt2_field,sqrt2_field) I P x)
                             /\
                 x = ring_mul sqrt2_field
                       (ring_mul sqrt2_field c (&75,-- &53))
                       (ring_pow sqrt2_field y 2))`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "even"))) THEN
  MP_TAC SQRT2_FIELD_NUMBER_FIELD THEN STRIP_TAC THEN
  MP_TAC SQRT2_INTEGERS_PID THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  STRIP_ASSUME_TAC SWP_D_CARRIER THEN
  MP_TAC SQRT2_D_PRIME THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `D:real#real->bool` STRIP_ASSUME_TAC)
    (MP_TAC o SPEC `D:real#real->bool`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`sqrt2_field`;
    `\P. dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I P
     (x:real#real) div &2`]
   SWB_PID_VALUATIONS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers sqrt2_field) P /\
           ~(P = {ring_0 sqrt2_field}) /\
           ~(dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I P
             (x:real#real) = &0)}` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_FINITE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[INT_DIV_ZERO];
    DISCH_THEN(X_CHOOSE_THEN `y0:real#real`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "y0v"))))] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers sqrt2_field) P /\
        ~(P = {ring_0 sqrt2_field}) /\ ~(P = D)
        ==> dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I P x
              rem &2 = &0 /\
            dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I P
              (&75,-- &53) = &0`
  (LABEL_TAC "off") THENL
   [ASM_SMT_TAC[INT_REM_EQ_0; SKM_VAL_NOTIN];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(SPEC
    `dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I D x`
      SWB_INT_HALF))) THEN
  DISCH_THEN(DISJ_CASES_THEN (LABEL_TAC "r")) THENL
   [SUBGOAL_THEN
     `?u. ring_unit (ring_of_integers sqrt2_field) u /\
          x = ring_mul sqrt2_field u (ring_pow sqrt2_field y0 2)`
    (X_CHOOSE_THEN `u:real#real` STRIP_ASSUME_TAC) THENL
     [MP_TAC(ISPECL [`sqrt2_field`; `x:real#real`;
                     `ring_pow sqrt2_field y0 2`]
        NUMBER_FIELD_VALUATION_EQ) THEN
      ASM_SMT_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
        NUMBER_FIELD_VALUATION_POW];
      ALL_TAC];
    SUBGOAL_THEN
     `?u. ring_unit (ring_of_integers sqrt2_field) u /\
          x = ring_mul sqrt2_field u
                (ring_mul sqrt2_field (&75,-- &53)
                   (ring_pow sqrt2_field y0 2))`
    (X_CHOOSE_THEN `u:real#real` STRIP_ASSUME_TAC) THENL
     [MP_TAC(ISPECL [`sqrt2_field`; `x:real#real`;
                     `ring_mul sqrt2_field (&75,-- &53)
                        (ring_pow sqrt2_field y0 2)`]
        NUMBER_FIELD_VALUATION_EQ) THEN
      ASM_SMT_TAC[RING_POW; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
        INTEGRAL_DOMAIN_POW_EQ_0; NUMBER_FIELD_VALUATION_MUL;
        NUMBER_FIELD_VALUATION_POW];
      ALL_TAC]] THEN
  ASM_SMT_TAC[SQRT2_UNIT_CLASSES; RING_OF_INTEGERS_UNIT_NONZERO;
    SWB_CLASS_CARRIER; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; INT_REM_EQ_0;
    SWB_RING_SQ]);;

let SQRT2_SQUARE_CLASSES_D = prove
 (`!x. x IN ring_carrier sqrt2_field /\ ~(x = ring_0 sqrt2_field) /\
      (!P. prime_ideal (ring_of_integers sqrt2_field) P /\
           ~(P = {ring_0 sqrt2_field}) /\ ~((&75,-- &53) IN P)
           ==> &2 divides dedekind_valuation
                 (ring_of_integers sqrt2_field,sqrt2_field) I P x)
      ==> ?c y. c IN {(&1,&0),(-- &1,&0),(&1,&1),(-- &1,-- &1),
                      (&75,-- &53),(-- &75,&53),(-- &31,&22),(&31,-- &22)} /\
                y IN ring_carrier sqrt2_field /\ ~(y = ring_0 sqrt2_field) /\
                x = ring_mul sqrt2_field c (ring_pow sqrt2_field y 2)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP SWB_CLASSES_CORE) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real#real` (X_CHOOSE_THEN `y:real#real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN STRIP_ASSUME_TAC)))))) THENL
   [MAP_EVERY EXISTS_TAC [`c:real#real`; `y:real#real`] THEN
    ASM_SMT_TAC[];
    MAP_EVERY EXISTS_TAC
     [`ring_mul sqrt2_field c (&75,-- &53)`; `y:real#real`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `c IN {(&1,&0),(-- &1,&0),(&1,&1),(-- &1,-- &1)}` THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[SQRT2_FIELD_CLAUSES; PAIR_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV]);;

let SQRT2_SQUARE_CLASSES_ALL = prove
 (`!x. x IN ring_carrier sqrt2_field /\ ~(x = ring_0 sqrt2_field) /\
      (!P. prime_ideal (ring_of_integers sqrt2_field) P /\
           ~(P = {ring_0 sqrt2_field})
           ==> &2 divides dedekind_valuation
                 (ring_of_integers sqrt2_field,sqrt2_field) I P x)
      ==> ?c y. c IN {(&1,&0),(-- &1,&0),(&1,&1),(-- &1,-- &1)} /\
                y IN ring_carrier sqrt2_field /\ ~(y = ring_0 sqrt2_field) /\
                x = ring_mul sqrt2_field c (ring_pow sqrt2_field y 2)`,
  ASM_SMT_TAC[SWB_CLASSES_CORE]);;

let SQRT2_TOTALLY_POSITIVE_SQUARE = prove
 (`!x. x IN ring_carrier sqrt2_field /\ ~(x = ring_0 sqrt2_field) /\
      (!P. prime_ideal (ring_of_integers sqrt2_field) P /\
           ~(P = {ring_0 sqrt2_field})
           ==> &2 divides dedekind_valuation
                 (ring_of_integers sqrt2_field,sqrt2_field) I P x) /\
      &0 < sqrt2_emb x /\ &0 < sqrt2_emb(sqrt2_conj x)
      ==> ?y. y IN ring_carrier sqrt2_field /\
              x = ring_pow sqrt2_field y 2`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC MP_TAC)))) THEN
  MP_TAC(SPEC_ALL SQRT2_SQUARE_CLASSES_ALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real#real` (X_CHOOSE_THEN `y:real#real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xeq")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SWB_CLASS_CARRIER) THEN
  SUBGOAL_THEN
   `sqrt2_conj x =
    ring_mul sqrt2_field (sqrt2_conj c)
      (ring_pow sqrt2_field (sqrt2_conj y) 2)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; SQRT2_CONJ;
     RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW; RING_POW];
    ALL_TAC] THEN
  REMOVE_THEN "xeq" SUBST1_TAC THEN
  REWRITE_TAC[el 2 (CONJUNCTS SQRT2_EMB); el 4 (CONJUNCTS SQRT2_EMB)] THEN
  REPEAT DISCH_TAC THEN EXISTS_TAC `y:real#real` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `c IN {(&1,&0),(-- &1,&0),(&1,&1),(-- &1,-- &1)}` THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [ASM_SMT_TAC[SQRT2_FIELD_CLAUSES; RING_MUL_LID; RING_POW];
    ASM_SMT_TAC[SWB_NEG_TIMES_SQUARE; sqrt2_emb];
    UNDISCH_TAC
     `&0 < sqrt2_emb(sqrt2_conj(&1,&1)) *
           sqrt2_emb(sqrt2_conj y) pow 2` THEN
    MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN
    MATCH_MP_TAC SWB_NEG_TIMES_SQUARE THEN
    REWRITE_TAC[sqrt2_emb; sqrt2_conj] THEN
    MP_TAC(SPECL [`&1`; `&2`] SQRT_MONO_LT) THEN
    REWRITE_TAC[SQRT_1] THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[SWB_NEG_TIMES_SQUARE; sqrt2_emb; SQRT_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The 2-isogeny rank bound over number fields, and torsion from             *)
(* square classes.                                                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Square classes in a field.                                                *)
(* ------------------------------------------------------------------------- *)

let SWC_SQ_TRANS = prove
 (`!k x y z w1 w2:A.
        field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        z IN ring_carrier k /\ ~(y = ring_0 k) /\
        w1 IN ring_carrier k /\ w2 IN ring_carrier k /\
        ring_mul k x y = ring_pow k w1 2 /\ ring_mul k y z = ring_pow k w2 2
        ==> ?w. w IN ring_carrier k /\ ring_mul k x z = ring_pow k w 2`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `ring_div k (ring_mul k w1 w2) y:A` THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; INV_RING_TAC]);;

let SWC_SQ_QUOT = prove
 (`!k x y w1 w2:A.
        field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        ~(y = ring_0 k) /\ w1 IN ring_carrier k /\ w2 IN ring_carrier k /\
        ring_mul k x y = ring_pow k w1 2 /\ y = ring_pow k w2 2
        ==> ?w. w IN ring_carrier k /\ x = ring_pow k w 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(w2:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POW_ZERO];
    ALL_TAC] THEN
  EXISTS_TAC `ring_div k w1 w2:A` THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  INV_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The halving set of rankpx.ml over an arbitrary field: two groups G, H     *)
(* with fd : H -> G, fd(fi y) = y^2, descent maps al, al' into the field     *)
(* and their class sets D, D'.                                               *)
(* ------------------------------------------------------------------------- *)

let SWC_GROUP_COVER = prove
 (`!(k:C ring) G (al:A->C) (f:B->A) s p t w.
        field k /\
        (!x. x IN group_carrier G
             ==> al x IN ring_carrier k /\ ~(al x = ring_0 k)) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> ?w. w IN ring_carrier k /\
                       ring_mul k (al(group_mul G x y))
                                  (ring_mul k (al x) (al y)) =
                       ring_pow k w 2) /\
        (!x. x IN group_carrier G ==> al(group_inv G x) = al x) /\
        (!x. x IN group_carrier G /\
             (?w. w IN ring_carrier k /\ al x = ring_pow k w 2)
             ==> ?q. q IN s /\ f q = x) /\
        p IN group_carrier G /\ t IN group_carrier G /\
        w IN ring_carrier k /\ ring_mul k (al p) (al t) = ring_pow k w 2
        ==> ?q. q IN s /\ f q IN group_carrier G /\
                p = group_mul G t (f q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "car")
   (CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2 (LABEL_TAC "inv")
   (CONJUNCTS_THEN2 (LABEL_TAC "img") STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `group_mul G (group_inv G t) (p:A) IN group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_INV; SWC_SQ_QUOT; RING_MUL; FIELD_MUL_EQ_0; RING_MUL_SYM;
    GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID]);;

(* Representatives: a set t0 of at most CARD D elements of G such that every *)
(* P for which al P times some d in D is a square is t * f q with t in t0.   *)

let SWC_HALF_COVER = prove
 (`!(k:C ring) G (al:A->C) (f:B->A) s D.
        field k /\
        (!x. x IN group_carrier G
             ==> al x IN ring_carrier k /\ ~(al x = ring_0 k)) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> ?w. w IN ring_carrier k /\
                       ring_mul k (al(group_mul G x y))
                                  (ring_mul k (al x) (al y)) =
                       ring_pow k w 2) /\
        (!x. x IN group_carrier G ==> al(group_inv G x) = al x) /\
        (!x. x IN group_carrier G /\
             (?w. w IN ring_carrier k /\ al x = ring_pow k w 2)
             ==> ?q. q IN s /\ f q = x) /\
        FINITE D /\
        (!d. d IN D ==> d IN ring_carrier k /\ ~(d = ring_0 k))
        ==> ?t0. FINITE t0 /\ CARD t0 <= CARD D /\
                 t0 SUBSET group_carrier G /\
                 !P d w. P IN group_carrier G /\ d IN D /\
                         w IN ring_carrier k /\
                         ring_mul k (al P) d = ring_pow k w 2
                         ==> ?t q. t IN t0 /\ q IN s /\
                                   f q IN group_carrier G /\
                                   P = group_mul G t (f q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`D:C->bool`;
    `\d (P:A). P IN group_carrier G /\
               ?w. w IN ring_carrier k /\
                   ring_mul k ((al:A->C) P) d = ring_pow k w 2`]
   SXR_CHOOSE_REPS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t0:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep")))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "rep" (MP_TAC o SPECL [`d:C`; `P:A`]) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `w':C`
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:C ring`; `(al:A->C) P`; `d:C`; `(al:A->C) t`;
                 `w:C`; `w':C`] SWC_SQ_TRANS) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:C ring`; `G:A group`; `al:A->C`; `f:B->A`; `s:B->bool`;
                 `P:A`; `t:A`; `v:C`] SWC_GROUP_COVER) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let SWC_HALF_G = prove
 (`!(k:C ring) G (al:A->C) (f:B->A) s D.
        field k /\
        (!x. x IN group_carrier G
             ==> al x IN ring_carrier k /\ ~(al x = ring_0 k)) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> ?w. w IN ring_carrier k /\
                       ring_mul k (al(group_mul G x y))
                                  (ring_mul k (al x) (al y)) =
                       ring_pow k w 2) /\
        (!x. x IN group_carrier G ==> al(group_inv G x) = al x) /\
        (!x. x IN group_carrier G /\
             (?w. w IN ring_carrier k /\ al x = ring_pow k w 2)
             ==> ?q. q IN s /\ f q = x) /\
        FINITE D /\
        (!d. d IN D ==> d IN ring_carrier k /\ ~(d = ring_0 k)) /\
        (!P. P IN group_carrier G
             ==> ?d w. d IN D /\ w IN ring_carrier k /\
                       ring_mul k (al P) d = ring_pow k w 2)
        ==> ?t0. FINITE t0 /\ CARD t0 <= CARD D /\
                 t0 SUBSET group_carrier G /\
                 !P. P IN group_carrier G
                     ==> ?t q. t IN t0 /\ q IN s /\ P = group_mul G t (f q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SWC_HALF_COVER) THEN ASM_SMT_TAC[]);;

let SWC_HALF_H = prove
 (`!(k:C ring) G H (fi:A->B) (fd:B->A) (al':B->C) D' c t'.
        field k /\
        group_homomorphism(H,G) fd /\
        (!y. y IN group_carrier G ==> fd(fi y) = group_mul G y y) /\
        (!x. x IN group_carrier H
             ==> al' x IN ring_carrier k /\ ~(al' x = ring_0 k)) /\
        (!x y. x IN group_carrier H /\ y IN group_carrier H
               ==> ?w. w IN ring_carrier k /\
                       ring_mul k (al'(group_mul H x y))
                                  (ring_mul k (al' x) (al' y)) =
                       ring_pow k w 2) /\
        (!x. x IN group_carrier H ==> al'(group_inv H x) = al' x) /\
        (!x. x IN group_carrier H /\
             (?w. w IN ring_carrier k /\ al' x = ring_pow k w 2)
             ==> ?r. r IN group_carrier G /\ fi r = x) /\
        t' IN group_carrier H /\ fd t' = group_id G /\ al' t' = c /\
        FINITE D' /\
        (!d. d IN D' ==> d IN ring_carrier k /\ ~(d = ring_0 k)) /\
        (!q. q IN group_carrier H
             ==> ?d w. d IN D' /\ w IN ring_carrier k /\
                       (ring_mul k (al' q) d = ring_pow k w 2 \/
                        ring_mul k (ring_mul k (al' q) d) c =
                        ring_pow k w 2))
        ==> ?s0. FINITE s0 /\ CARD s0 <= CARD D' /\
                 s0 SUBSET group_carrier H /\
                 !q. q IN group_carrier H
                     ==> ?s r. s IN s0 /\ r IN group_carrier G /\
                               fd q = group_mul G (fd s) (group_mul G r r)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dbl") (CONJUNCTS_THEN2 (LABEL_TAC "car")
   (CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2 (LABEL_TAC "inv")
   (CONJUNCTS_THEN2 (LABEL_TAC "img") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nz")
   (LABEL_TAC "cov"))))))))))))) THEN
  SUBGOAL_THEN `!s:B. s IN group_carrier H ==> (fd:B->A) s IN group_carrier G`
  (LABEL_TAC "fdin") THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:C ring`; `H:B group`; `al':B->C`; `fi:A->B`;
                 `group_carrier G:A->bool`; `D':C->bool`] SWC_HALF_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s0:B->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep")))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!q d w. q IN group_carrier H /\ d IN D' /\ w IN ring_carrier k /\
            ring_mul k ((al':B->C) q) d = ring_pow k w 2
            ==> ?s r. s IN s0 /\ r IN group_carrier G /\
                      (fd:B->A) q = group_mul G (fd s) (group_mul G r r)`
  (LABEL_TAC "key") THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `q:B` THEN DISCH_TAC THEN
  REMOVE_THEN "cov" (MP_TAC o SPEC `q:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:C` (X_CHOOSE_THEN `w:C`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      DISJ_CASES_TAC)))) THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(d:C) IN ring_carrier k /\ ~(d = ring_0 k) /\
    (al':B->C) q IN ring_carrier k /\ ~(al' q = ring_0 k) /\
    c IN ring_carrier k /\ ~(c = ring_0 k) /\
    (fd:B->A) q IN group_carrier G /\
    group_mul H q t' IN group_carrier H`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL];
    ALL_TAC] THEN
  REMOVE_THEN "mul" (MP_TAC o SPECL [`q:B`; `t':B`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:C ring`; `(al':B->C)(group_mul H q t')`;
                 `ring_mul k ((al':B->C) q) c`; `d:C`;
                 `w1:C`; `w:C`] SWC_SQ_TRANS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
    TRANS_TAC EQ_TRANS `ring_mul k (ring_mul k ((al':B->C) q) d) c` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    W(MATCH_MP_TAC o RING_RULE o snd) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_MUL; GROUP_MUL_RID]);;

let SWC_HALVING = prove
 (`!(k:C ring) G H (fi:A->B) (fd:B->A) (al:A->C) (al':B->C) D D' c t'.
        field k /\
        group_homomorphism(H,G) fd /\
        (!y. y IN group_carrier G ==> fd(fi y) = group_mul G y y) /\
        (!x. x IN group_carrier G
             ==> al x IN ring_carrier k /\ ~(al x = ring_0 k)) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> ?w. w IN ring_carrier k /\
                       ring_mul k (al(group_mul G x y))
                                  (ring_mul k (al x) (al y)) =
                       ring_pow k w 2) /\
        (!x. x IN group_carrier G ==> al(group_inv G x) = al x) /\
        (!x. x IN group_carrier G /\
             (?w. w IN ring_carrier k /\ al x = ring_pow k w 2)
             ==> ?q. q IN group_carrier H /\ fd q = x) /\
        (!x. x IN group_carrier H
             ==> al' x IN ring_carrier k /\ ~(al' x = ring_0 k)) /\
        (!x y. x IN group_carrier H /\ y IN group_carrier H
               ==> ?w. w IN ring_carrier k /\
                       ring_mul k (al'(group_mul H x y))
                                  (ring_mul k (al' x) (al' y)) =
                       ring_pow k w 2) /\
        (!x. x IN group_carrier H ==> al'(group_inv H x) = al' x) /\
        (!x. x IN group_carrier H /\
             (?w. w IN ring_carrier k /\ al' x = ring_pow k w 2)
             ==> ?r. r IN group_carrier G /\ fi r = x) /\
        t' IN group_carrier H /\ fd t' = group_id G /\ al' t' = c /\
        FINITE D /\ FINITE D' /\
        (!d. d IN D ==> d IN ring_carrier k /\ ~(d = ring_0 k)) /\
        (!d. d IN D' ==> d IN ring_carrier k /\ ~(d = ring_0 k)) /\
        (!P. P IN group_carrier G
             ==> ?d w. d IN D /\ w IN ring_carrier k /\
                       ring_mul k (al P) d = ring_pow k w 2) /\
        (!q. q IN group_carrier H
             ==> ?d w. d IN D' /\ w IN ring_carrier k /\
                       (ring_mul k (al' q) d = ring_pow k w 2 \/
                        ring_mul k (ring_mul k (al' q) d) c =
                        ring_pow k w 2))
        ==> ?S. FINITE S /\ CARD S <= CARD D * CARD D' /\
                S SUBSET group_carrier G /\
                !P. P IN group_carrier G
                    ==> ?s r. s IN S /\ r IN group_carrier G /\
                              P = group_mul G s (group_mul G r r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:C ring`; `G:A group`; `al:A->C`; `fd:B->A`;
                 `group_carrier H:B->bool`; `D:C->bool`] SWC_HALF_G) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL SWC_HALF_H) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!s:B. s IN group_carrier H ==> (fd:B->A) s IN group_carrier G`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (\z. group_mul G (FST z) ((fd:B->A)(SND z)))
                    ((t0:A->bool) CROSS (s0:B->bool))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE; FINITE_CROSS];
    TRANS_TAC LE_TRANS `CARD((t0:A->bool) CROSS (s0:B->bool))` THEN
    ASM_SIMP_TAC[CARD_IMAGE_LE; FINITE_CROSS; CARD_CROSS; LE_MULT2];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
    ASM_SMT_TAC[GROUP_MUL];
    REWRITE_TAC[RIGHT_EXISTS_AND_THM; EXISTS_IN_IMAGE; EXISTS_PAIR_THM;
                IN_CROSS] THEN
    ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Elliptic curve groups over a field and the 2-isogeny descent.             *)
(* ------------------------------------------------------------------------- *)

let SWC_EC_GROUP = prove
 (`!k a1 a2 a3 a4 a6:A.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ec_nonsingular(k,a1,a2,a3,a4,a6)
        ==> abelian_group(ec_group(k,a1,a2,a3,a4,a6)) /\
            group_carrier(ec_group(k,a1,a2,a3,a4,a6)) =
            ec_curve(k,a1,a2,a3,a4,a6) /\
            group_id(ec_group(k,a1,a2,a3,a4,a6)) = NONE /\
            group_inv(ec_group(k,a1,a2,a3,a4,a6)) =
            ec_neg(k,a1,a2,a3,a4,a6) /\
            group_mul(ec_group(k,a1,a2,a3,a4,a6)) =
            ec_add(k,a1,a2,a3,a4,a6) /\
            (!x. ec_curve(k,a1,a2,a3,a4,a6) x
                 ==> group_pow (ec_group(k,a1,a2,a3,a4,a6)) x 2 =
                     ec_add(k,a1,a2,a3,a4,a6) x x /\
                     group_pow (ec_group(k,a1,a2,a3,a4,a6)) x 4 =
                     ec_add(k,a1,a2,a3,a4,a6)
                      (ec_add(k,a1,a2,a3,a4,a6) x x)
                      (ec_add(k,a1,a2,a3,a4,a6) x x))`,
  ASM_SMT_TAC[EC_GROUP; EC_GROUP_NONSINGULAR; ABELIAN_EC_GROUP;
    SPA_GROUP_POW_4; GROUP_POW_2; IN]);;

let SWC_T2_FACTS = prove
 (`!k (a:A) b.
        a IN ring_carrier k /\ b IN ring_carrier k
        ==> ec_curve(k,ring_0 k,ring_neg k (ring_mul k (ring_of_num k 2) a),
                     ring_0 k,
                     ring_sub k (ring_pow k a 2)
                                (ring_mul k (ring_of_num k 4) b),
                     ring_0 k) (SOME(ring_0 k,ring_0 k)) /\
            ec_isog2_dual k (a,b) (SOME(ring_0 k,ring_0 k)) = NONE /\
            ec_isog2_alpha k
             (ring_neg k (ring_mul k (ring_of_num k 2) a),
              ring_sub k (ring_pow k a 2) (ring_mul k (ring_of_num k 4) b))
             (SOME(ring_0 k,ring_0 k)) =
            ring_sub k (ring_pow k a 2) (ring_mul k (ring_of_num k 4) b) /\
            ec_isog2_dual k (a,b) NONE = NONE /\
            ec_isog2 k (a,b) NONE = NONE`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_isog2_dual; o_THM; ec_isog2; ec_cov_point;
              ec_isog2_alpha; ec_curve; RING_0] THEN
  RING_TAC);;

let SWC_ISOG2_IMAGES = prove
 (`!k (a:A) b.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ ~(b = ring_0 k) /\
        ~(ring_sub k (ring_pow k a 2) (ring_mul k (ring_of_num k 4) b) =
          ring_0 k)
        ==> (!p. ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 k) p /\
                 (?w. w IN ring_carrier k /\
                      ec_isog2_alpha k (a,b) p = ring_pow k w 2)
                 ==> ?q. ec_curve
                          (k,ring_0 k,
                           ring_neg k (ring_mul k (ring_of_num k 2) a),
                           ring_0 k,
                           ring_sub k (ring_pow k a 2)
                                      (ring_mul k (ring_of_num k 4) b),
                           ring_0 k) q /\
                         ec_isog2_dual k (a,b) q = p) /\
            (!q. ec_curve(k,ring_0 k,
                          ring_neg k (ring_mul k (ring_of_num k 2) a),
                          ring_0 k,
                          ring_sub k (ring_pow k a 2)
                                     (ring_mul k (ring_of_num k 4) b),
                          ring_0 k) q /\
                 (?w. w IN ring_carrier k /\
                      ec_isog2_alpha k
                       (ring_neg k (ring_mul k (ring_of_num k 2) a),
                        ring_sub k (ring_pow k a 2)
                                   (ring_mul k (ring_of_num k 4) b)) q =
                      ring_pow k w 2)
                 ==> ?p. ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 k) p /\
                         ec_isog2 k (a,b) p = q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `NONE:(A#A)option` THEN
    REWRITE_TAC[ec_curve; ec_isog2_dual; o_THM; ec_isog2; ec_cov_point];
    ASM_SMT_TAC[EC_ISOG2_DUAL_IMAGE];
    ASM_SMT_TAC[ec_curve; ec_isog2];
    ASM_SMT_TAC[EC_ISOG2_IMAGE]]);;

let SWC_ISOG2_HALVING = prove
 (`!k (a:A) b D D'.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ ~(b = ring_0 k) /\
        ~(ring_sub k (ring_pow k a 2) (ring_mul k (ring_of_num k 4) b) =
          ring_0 k) /\
        FINITE D /\ FINITE D' /\
        (!d. d IN D ==> d IN ring_carrier k /\ ~(d = ring_0 k)) /\
        (!d. d IN D' ==> d IN ring_carrier k /\ ~(d = ring_0 k)) /\
        (!p. ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 k) p
             ==> ?d w. d IN D /\ w IN ring_carrier k /\
                       ring_mul k (ec_isog2_alpha k (a,b) p) d =
                       ring_pow k w 2) /\
        (!q. ec_curve(k,ring_0 k,ring_neg k (ring_mul k (ring_of_num k 2) a),
                      ring_0 k,
                      ring_sub k (ring_pow k a 2)
                                 (ring_mul k (ring_of_num k 4) b),
                      ring_0 k) q
             ==> ?d w. d IN D' /\ w IN ring_carrier k /\
                       (ring_mul k
                         (ec_isog2_alpha k
                           (ring_neg k (ring_mul k (ring_of_num k 2) a),
                            ring_sub k (ring_pow k a 2)
                                       (ring_mul k (ring_of_num k 4) b)) q)
                         d = ring_pow k w 2 \/
                        ring_mul k
                         (ring_mul k
                           (ec_isog2_alpha k
                             (ring_neg k (ring_mul k (ring_of_num k 2) a),
                              ring_sub k (ring_pow k a 2)
                                         (ring_mul k (ring_of_num k 4) b)) q)
                           d)
                         (ring_sub k (ring_pow k a 2)
                                     (ring_mul k (ring_of_num k 4) b)) =
                        ring_pow k w 2))
        ==> ?S. FINITE S /\ CARD S <= CARD D * CARD D' /\
                (!s. s IN S
                     ==> ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 k) s) /\
                (!x. ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 k) x
                     ==> ?s y. s IN S /\
                               ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 k) y /\
                               x = ec_add(k,ring_0 k,a,ring_0 k,b,ring_0 k) s
                                    (ec_add(k,ring_0 k,a,ring_0 k,b,ring_0 k)
                                      y y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_0 k IN ring_carrier k /\
    ring_neg k (ring_mul k (ring_of_num k 2) a) IN ring_carrier k /\
    ring_sub k (ring_pow k a 2) (ring_mul k (ring_of_num k 4) b) IN
    ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_0; RING_NEG; RING_MUL; RING_OF_NUM; RING_SUB;
                 RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`] EC_ISOG2_NONSINGULAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`] EC_ISOG2_DUAL_COEFFS) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`] EC_ISOG2_DUAL_HOMOMORPHISM) THEN
  MP_TAC(SPEC_ALL SWC_ISOG2_IMAGES) THEN
  MP_TAC(SPEC_ALL SWC_T2_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a' = ring_neg k (ring_mul k (ring_of_num k 2) a):A` THEN
  ABBREV_TAC
   `b' = ring_sub k (ring_pow k a 2) (ring_mul k (ring_of_num k 4) b):A` THEN
  STRIP_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `ring_0 k:A`] SWC_EC_GROUP) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ec_group(k,ring_0 k,a,ring_0 k,b,ring_0 k):((A#A)option)group`;
    `ec_group(k,ring_0 k,a',ring_0 k,b',ring_0 k):((A#A)option)group`;
    `ec_isog2 k (a:A,b)`; `ec_isog2_dual k (a:A,b)`;
    `ec_isog2_alpha k (a:A,b)`; `ec_isog2_alpha k (a':A,b')`;
    `D:A->bool`; `D':A->bool`; `b':A`;
    `SOME(ring_0 k:A,ring_0 k:A)`] SWC_HALVING) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SXR_ALPHA_NEG;
      ISPEC `ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 (k:A ring))` IN;
        SWC_EC_GROUP] THEN
    ASM_SMT_TAC[EC_ISOG2_DUAL_ISOG2; EC_ISOG2_ALPHA_NONZERO;
      EC_ISOG2_ALPHA_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SIMP_TAC[SUBSET; IN]);;

(* ------------------------------------------------------------------------- *)
(* The rank bound over number fields (Mordell-Weil).                         *)
(* ------------------------------------------------------------------------- *)

let SWC_EC_HALVING_BOUND = prove
 (`!k a1 a2 a3 a4 a6 (S:(A#A)option->bool) U.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ec_nonsingular(k,a1,a2,a3,a4,a6) /\
        finitely_generated_group(ec_group(k,a1,a2,a3,a4,a6)) /\
        FINITE S /\
        (!s. s IN S ==> ec_curve(k,a1,a2,a3,a4,a6) s) /\
        (!x. ec_curve(k,a1,a2,a3,a4,a6) x
             ==> ?s y. s IN S /\ ec_curve(k,a1,a2,a3,a4,a6) y /\
                       x = ec_add(k,a1,a2,a3,a4,a6) s
                            (ec_add(k,a1,a2,a3,a4,a6) y y)) /\
        FINITE U /\
        (!t. t IN U
             ==> ec_curve(k,a1,a2,a3,a4,a6) t /\
                 ec_add(k,a1,a2,a3,a4,a6) t t = NONE) /\
        (!x. ec_curve(k,a1,a2,a3,a4,a6) x /\
             ec_add(k,a1,a2,a3,a4,a6)
              (ec_add(k,a1,a2,a3,a4,a6) x x)
              (ec_add(k,a1,a2,a3,a4,a6) x x) = NONE
             ==> ec_add(k,a1,a2,a3,a4,a6) x x = NONE)
        ==> 2 EXP group_rank(ec_group(k,a1,a2,a3,a4,a6)) * CARD U <=
            CARD S /\
            !P r. group_independent (ec_group(k,a1,a2,a3,a4,a6)) P r
                  ==> 2 EXP r * CARD U <= CARD S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SWC_EC_GROUP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_RANK_HALVING_BOUND;
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_HALVING_INDEPENDENT THEN
    MAP_EVERY EXISTS_TAC
     [`ec_group(k,a1,a2,a3,a4,a6):((A#A)option)group`;
      `P:num->(A#A)option`]] THEN
  ASM_REWRITE_TAC[SUBSET;
    ISPEC `ec_curve(k,a1,a2,a3,a4,a6):(A#A)option->bool` IN] THEN
  ASM_MESON_TAC[]);;

let NF_ISOG2_RANK_BOUND_CLASSES = prove
 (`!(k:A ring) a b D D' T.
        number_field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(b = ring_0 k) /\
        ~(ring_sub k (ring_pow k a 2) (ring_mul k (ring_of_num k 4) b) =
          ring_0 k) /\
        FINITE D /\ FINITE D' /\ FINITE T /\
        (!d. d IN D ==> d IN ring_carrier k /\ ~(d = ring_0 k)) /\
        (!d. d IN D' ==> d IN ring_carrier k /\ ~(d = ring_0 k)) /\
        (!p. ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 k) p
             ==> ?d w. d IN D /\ w IN ring_carrier k /\
                       ring_mul k (ec_isog2_alpha k (a,b) p) d =
                       ring_pow k w 2) /\
        (!q. ec_curve(k,ring_0 k,ring_neg k (ring_mul k (ring_of_num k 2) a),
                      ring_0 k,
                      ring_sub k (ring_pow k a 2)
                                 (ring_mul k (ring_of_num k 4) b),
                      ring_0 k) q
             ==> ?d w. d IN D' /\ w IN ring_carrier k /\
                       (ring_mul k
                         (ec_isog2_alpha k
                           (ring_neg k (ring_mul k (ring_of_num k 2) a),
                            ring_sub k (ring_pow k a 2)
                                       (ring_mul k (ring_of_num k 4) b)) q)
                         d = ring_pow k w 2 \/
                        ring_mul k
                         (ring_mul k
                           (ec_isog2_alpha k
                             (ring_neg k (ring_mul k (ring_of_num k 2) a),
                              ring_sub k (ring_pow k a 2)
                                         (ring_mul k (ring_of_num k 4) b)) q)
                           d)
                         (ring_sub k (ring_pow k a 2)
                                     (ring_mul k (ring_of_num k 4) b)) =
                        ring_pow k w 2)) /\
        (!t. t IN T
             ==> ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 k) t /\
                 ec_add(k,ring_0 k,a,ring_0 k,b,ring_0 k) t t = NONE) /\
        (!x. ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 k) x /\
             ec_add(k,ring_0 k,a,ring_0 k,b,ring_0 k)
              (ec_add(k,ring_0 k,a,ring_0 k,b,ring_0 k) x x)
              (ec_add(k,ring_0 k,a,ring_0 k,b,ring_0 k) x x) = NONE
             ==> ec_add(k,ring_0 k,a,ring_0 k,b,ring_0 k) x x = NONE)
        ==> 2 EXP group_rank(ec_group(k,ring_0 k,a,ring_0 k,b,ring_0 k)) *
            CARD T <= CARD D * CARD D' /\
            !P r. group_independent
                    (ec_group(k,ring_0 k,a,ring_0 k,b,ring_0 k)) P r
                  ==> 2 EXP r * CARD T <= CARD D * CARD D'`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `a:A`; `b:A`; `D:A->bool`; `D':A->bool`;
    `U:(A#A)option->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_TWO_NONZERO) THEN
  MP_TAC(SPEC_ALL SWC_ISOG2_HALVING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:(A#A)option->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `ring_0 k:A`; `S:(A#A)option->bool`;
                 `U:(A#A)option->bool`] SWC_EC_HALVING_BOUND) THEN
  ASM_SMT_TAC[RING_0; EC_ISOG2_NONSINGULAR; MORDELL_WEIL_NUMBER_FIELD;
    NF_ISOG2_DISC_NONZERO]);;

(* ------------------------------------------------------------------------- *)
(* No point of order 4, and points of infinite order.                        *)
(* ------------------------------------------------------------------------- *)

let EC_ISOG2_ALPHA_NO_FOUR_TORSION = prove
 (`!(k:A ring) a b.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ ~(b = ring_0 k) /\
        ~(ring_sub k (ring_pow k a 2) (ring_mul k (ring_of_num k 4) b) =
          ring_0 k) /\
        (!t w. ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 k) t /\
               ~(t = NONE) /\
               ec_add(k,ring_0 k,a,ring_0 k,b,ring_0 k) t t = NONE /\
               w IN ring_carrier k
               ==> ~(ec_isog2_alpha k (a,b) t = ring_pow k w 2))
        ==> !x. ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 k) x /\
                ec_add(k,ring_0 k,a,ring_0 k,b,ring_0 k)
                 (ec_add(k,ring_0 k,a,ring_0 k,b,ring_0 k) x x)
                 (ec_add(k,ring_0 k,a,ring_0 k,b,ring_0 k) x x) = NONE
                ==> ec_add(k,ring_0 k,a,ring_0 k,b,ring_0 k) x x = NONE`,
  ASM_SMT_TAC[EC_CURVE_ADD; RING_0; EC_ISOG2_ALPHA_MUL; EC_ISOG2_ALPHA_NONZERO;
    SWC_SQ_QUOT; RING_MUL; FIELD_MUL_EQ_0; RING_POW_2]);;

let SWC_POW2_HALVE = prove
 (`!G x:A.
        x IN group_carrier G /\
        (!y. y IN group_carrier G /\ group_pow G y 4 = group_id G
             ==> group_pow G y 2 = group_id G)
        ==> !j. group_pow G x (2 EXP j) = group_id G
                ==> group_pow G x 2 = group_id G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "no4")) THEN
  SUBGOAL_THEN
   `!j. group_pow G (x:A) (2 EXP SUC j) = group_id G
        ==> group_pow G x 2 = group_id G`
  (LABEL_TAC "suc") THENL
   [INDUCT_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[];
      ASM_SMT_TAC[EXP; GROUP_POW_MUL; GROUP_POW]];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[GROUP_POW_1; GROUP_POW_ID];
    USE_THEN "suc" MATCH_ACCEPT_TAC]);;

let SWC_GROUP_ODD_SQUARE = prove
 (`!G (x:A) n.
        x IN group_carrier G /\
        (!y. y IN group_carrier G /\ group_pow G y 4 = group_id G
             ==> group_pow G y 2 = group_id G) /\
        ~(n = 0) /\ group_pow G x n = group_id G
        ==> ?t z. t IN group_carrier G /\ group_pow G t 2 = group_id G /\
                  z IN group_carrier G /\
                  group_mul G x t = group_pow G z 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "no4")
   STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC `n:num` EVEN_ODD_DECOMPOSITION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `m:num`
    (CONJUNCTS_THEN2 MP_TAC SUBST_ALL_TAC))) THEN
  REWRITE_TAC[ODD_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num` SUBST_ALL_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`group_pow G (x:A) (SUC(2 * h))`; `group_pow G (x:A) (SUC h)`] THEN
  ASM_SMT_TAC[GROUP_POW; SWC_POW2_HALVE; GROUP_POW_MUL; group_pow]);;

let SWC_EC_ODD_SQUARE = prove
 (`!k a1 a2 a3 a4 a6 (Q:(A#A)option) n.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ec_nonsingular(k,a1,a2,a3,a4,a6) /\
        (!x. ec_curve(k,a1,a2,a3,a4,a6) x /\
             ec_add(k,a1,a2,a3,a4,a6)
              (ec_add(k,a1,a2,a3,a4,a6) x x)
              (ec_add(k,a1,a2,a3,a4,a6) x x) = NONE
             ==> ec_add(k,a1,a2,a3,a4,a6) x x = NONE) /\
        ec_curve(k,a1,a2,a3,a4,a6) Q /\ ~(n = 0) /\
        group_pow (ec_group(k,a1,a2,a3,a4,a6)) Q n = NONE
        ==> ?t z. ec_curve(k,a1,a2,a3,a4,a6) t /\
                  ec_add(k,a1,a2,a3,a4,a6) t t = NONE /\
                  ec_curve(k,a1,a2,a3,a4,a6) z /\
                  ec_add(k,a1,a2,a3,a4,a6) Q t =
                  ec_add(k,a1,a2,a3,a4,a6) z z`,
  ASM_SMT_TAC[SWC_EC_GROUP; SWC_GROUP_ODD_SQUARE; IN]);;

let EC_ISOG2_ALPHA_NONTORSION = prove
 (`!(k:A ring) a b Q.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ ~(b = ring_0 k) /\
        ~(ring_sub k (ring_pow k a 2) (ring_mul k (ring_of_num k 4) b) =
          ring_0 k) /\
        (!x. ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 k) x /\
             ec_add(k,ring_0 k,a,ring_0 k,b,ring_0 k)
              (ec_add(k,ring_0 k,a,ring_0 k,b,ring_0 k) x x)
              (ec_add(k,ring_0 k,a,ring_0 k,b,ring_0 k) x x) = NONE
             ==> ec_add(k,ring_0 k,a,ring_0 k,b,ring_0 k) x x = NONE) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 k) Q /\
        (!t w. ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 k) t /\
               ec_add(k,ring_0 k,a,ring_0 k,b,ring_0 k) t t = NONE /\
               w IN ring_carrier k
               ==> ~(ring_mul k (ec_isog2_alpha k (a,b) Q)
                                (ec_isog2_alpha k (a,b) t) =
                     ring_pow k w 2))
        ==> !n. ~(n = 0)
                ==> ~(group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,ring_0 k))
                                Q n = NONE)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "no4") (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "sq"))))))))) THEN
  X_GEN_TAC `n:num` THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `ring_0 k:A`; `Q:(A#A)option`; `n:num`]
    SWC_EC_ODD_SQUARE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_0; EC_ISOG2_NONSINGULAR]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(A#A)option` (X_CHOOSE_THEN `z:(A#A)option`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_0 k,a,ring_0 k,b,ring_0 k)
     (ec_add(k,ring_0 k,a,ring_0 k,b,ring_0 (k:A ring)) z z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `z:(A#A)option`;
                 `z:(A#A)option`] EC_ISOG2_ALPHA_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `Q:(A#A)option`;
                 `t:(A#A)option`] EC_ISOG2_ALPHA_MUL) THEN
  ASM_SMT_TAC[EC_ISOG2_ALPHA_NONZERO; SWC_SQ_QUOT; RING_MUL; FIELD_MUL_EQ_0;
    RING_POW_2; RING_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The images of the descent maps for y^2 = x^3 - d^2 x.                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Arithmetic facts.                                                         *)
(* ------------------------------------------------------------------------- *)

let SWD_INT_PARITY = prove
 (`!a b c:int. &2 * a = b + &2 * c ==> &2 divides b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[int_divides] THEN
  EXISTS_TAC `a - c:int` THEN ASM_INT_ARITH_TAC);;

let SWD_SEVEN = prove
 (`!n:int. ~(&7 divides n pow 2 + &1)`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  SUBGOAL_THEN
   `!r:int. &0 <= r /\ r < &7 ==> ~((r pow 2 + &1) rem &7 = &0)`
  MP_TAC THENL
   [REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS; INT_OF_NUM_LT] THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC INT_REDUCE_CONV;
    DISCH_THEN(MP_TAC o SPEC `n rem &7`)] THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`n:int`; `&7:int`] INT_DIVISION) THEN INT_ARITH_TAC;
    CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]]);;

let SWD_REAL_POS = prove
 (`!a b c. ~(a = &0) /\ ~(b = &0) /\ c pow 2 = a * (a pow 2 + b pow 2)
           ==> &0 < a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `a:real`; `a pow 2 + b pow 2`] REAL_LE_RMUL_EQ) THEN
  ASM_SMT_TAC[REAL_LT_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* Valuations on y^2 = x (x^2 + t^2) over a number field.                    *)
(* ------------------------------------------------------------------------- *)

let SWD_ODD_VAL = prove
 (`!k:A ring P x y t.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\ y IN ring_carrier k /\
        t IN ring_carrier k /\ ~(t = ring_0 k) /\
        ring_pow k y 2 =
        ring_mul k x (ring_add k (ring_pow k x 2) (ring_pow k t 2))
        ==> ~(&2 divides dedekind_valuation (ring_of_integers k,k) I P x)
        ==> dedekind_valuation (ring_of_integers k,k) I P x =
            dedekind_valuation (ring_of_integers k,k) I P t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN(LABEL_TAC "odd") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC
   `ring_add k (ring_pow k x 2) (ring_pow k t 2) = ring_0 (k:A ring)`
  THENL
   [ASM_SMT_TAC[RING_ADD_EQ_0; NUMBER_FIELD_VALUATION_NEG;
      NUMBER_FIELD_VALUATION_POW; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(y:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_EQ_0;
     FIELD_IMP_INTEGRAL_DOMAIN; RING_ADD; RING_POW;
       FIELD_POW_EQ_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM
                `dedekind_valuation (ring_of_integers k,k) I (P:A->bool)`) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_POW; NUMBER_FIELD_VALUATION_MUL;
               RING_ADD; RING_POW] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_pow k x 2:A`;
                 `ring_pow k t 2:A`] NUMBER_FIELD_VALUATION_ADD_STRICT) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_pow k t 2:A`;
                 `ring_pow k x 2:A`] NUMBER_FIELD_VALUATION_ADD_STRICT) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_pow k t 2:A`; `ring_pow k x 2:A`]
    RING_ADD_SYM) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_POW; RING_POW; FIELD_POW_EQ_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "odd" MP_TAC THEN REWRITE_TAC[int_divides; NOT_EXISTS_THM] THEN
  ABBREV_TAC `v = dedekind_valuation (ring_of_integers k,k) I (P:A->bool)` THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `(v:A->int) y - v x` th) THEN
                       MP_TAC(SPEC `(v:A->int) y - v t` th)) THEN
  INT_ARITH_TAC);;

let SWD_CURVE_SCALE = prove
 (`!r t z:A.
        t IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_mul r (ring_mul r t z)
              (ring_add r (ring_pow r (ring_mul r t z) 2) (ring_pow r t 2)) =
            ring_mul r (ring_pow r t 3)
              (ring_mul r z (ring_add r (ring_pow r z 2) (ring_1 r)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SWD_RESIDUE_STEP = prove
 (`!k:A ring P x y t.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (!z. z IN ring_carrier(nf_residue_field k P)
             ==> ?n. z = ring_of_int (nf_residue_field k P) n) /\
        (!n. ~(&(ring_char(nf_residue_field k P)) divides n pow 2 + &1)) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\ y IN ring_carrier k /\
        t IN ring_carrier k /\ ~(t = ring_0 k) /\
        ring_pow k y 2 =
        ring_mul k x (ring_add k (ring_pow k x 2) (ring_pow k t 2)) /\
        dedekind_valuation (ring_of_integers k,k) I P x =
        dedekind_valuation (ring_of_integers k,k) I P t
        ==> &2 divides dedekind_valuation (ring_of_integers k,k) I P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `?z:A. z IN ring_carrier k /\ ~(z = ring_0 k) /\ ring_mul k t z = x /\
          dedekind_valuation (ring_of_integers k,k) I P z = &0`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_div k x (t:A)` THEN
    ASM_SMT_TAC[RING_DIV; FIELD_DIV_LMUL; NUMBER_FIELD_VALUATION_DIV;
      RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pint k P (z:A) /\ nf_pint k P (ring_pow k z 2) /\
    nf_pint k P (ring_1 k:A) /\
    nf_pint k P (ring_add k (ring_pow k z 2) (ring_1 k):A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[nf_pint; NFV_PINT_CLOSED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `z:A`] NF_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:int`) THEN
  SUBGOAL_THEN
   `~nf_pmult k P 1 (ring_add k (ring_pow k z 2) (ring_1 k):A)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[NF_RESIDUE_EQ_0; NF_RESIDUE_ADD; NF_RESIDUE_POW; NF_RESIDUE_1;
     RING_OF_INT_POW; RING_OF_INT_1; RING_OF_INT_ADD; RING_OF_INT_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`; `z:A`] SWD_CURVE_SCALE) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
     lhs(concl th) = `ring_pow k (y:A) 2`)) THEN
  ABBREV_TAC `w = ring_add k (ring_pow k z 2) (ring_1 k):A` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_ADD; RING_POW; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(y = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_EQ_0;
      FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; RING_POW; FIELD_POW_EQ_0;
        NF_PINT_UNIT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM
                `dedekind_valuation (ring_of_integers k,k) I (P:A->bool)` o
    check (fun th -> is_eq(concl th) &&
                     lhs(concl th) = `ring_pow k (y:A) 2`)) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_POW; NUMBER_FIELD_VALUATION_MUL;
               RING_MUL; RING_POW; FIELD_POW_EQ_0; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; NF_PINT_UNIT] THEN
  DISCH_TAC THEN MATCH_MP_TAC SWD_INT_PARITY THEN
  MAP_EVERY EXISTS_TAC [`dedekind_valuation (ring_of_integers k,k) I P (y:A)`;
                        `dedekind_valuation (ring_of_integers k,k) I P
                         (t:A)`] THEN
  ASM_INT_ARITH_TAC);;

let SWD_CURVE_FORM = prove
 (`!r b t x y:A.
        t IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        b = ring_pow r t 2 /\
        ring_add r (ring_pow r y 2)
          (ring_add r (ring_mul r (ring_0 r) (ring_mul r x y))
                      (ring_mul r (ring_0 r) y)) =
        ring_add r (ring_pow r x 3)
          (ring_add r (ring_mul r (ring_0 r) (ring_pow r x 2))
                      (ring_add r (ring_mul r b x) (ring_0 r)))
        ==> ring_pow r y 2 =
            ring_mul r x (ring_add r (ring_pow r x 2) (ring_pow r t 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Explicit elements of Q(sqrt 2): sqrt 2, d, t = 2d, -d^2 and 4 d^2.        *)
(* ------------------------------------------------------------------------- *)

let SWD_RING_POW_2 = prove
 (`!r x:A. ring_pow r x 2 = ring_mul r x (ring_mul r x (ring_1 r))`,
  REWRITE_TAC[TWO; ONE; ring_pow]);;

let SWD_POW_2 = prove
 (`!a b. ring_pow sqrt2_field (a,b) 2 = (a pow 2 + &2 * b pow 2,&2 * a * b)`,
  REWRITE_TAC[SWD_RING_POW_2; SQRT2_FIELD_CLAUSES; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THEN CONV_TAC REAL_RING);;

let SWD_CARRIER = prove
 (`(&0,&1) IN ring_carrier sqrt2_field /\
   ~((&0,&1) = ring_0 sqrt2_field) /\
   (&75,-- &53) IN ring_carrier sqrt2_field /\
   ~((&75,-- &53) = ring_0 sqrt2_field) /\
   (&75,-- &53) IN ring_carrier(ring_of_integers sqrt2_field) /\
   (&150,-- &106) IN ring_carrier sqrt2_field /\
   ~((&150,-- &106) = ring_0 sqrt2_field) /\
   (-- &11243,&7950) IN ring_carrier sqrt2_field /\
   ~((-- &11243,&7950) = ring_0 sqrt2_field) /\
   (&44972,-- &31800) IN ring_carrier sqrt2_field /\
   (&0,&0) IN ring_carrier(ring_of_integers sqrt2_field)`,
  REWRITE_TAC[SQRT2_FIELD_CLAUSES; SQRT2_INTEGERS; IN_ELIM_PAIR_THM;
              PAIR_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SIMP_TAC[RATIONAL_CLOSED; INTEGER_CLOSED]);;

let SWD_T_FACTOR = prove
 (`(&150,-- &106) =
   ring_mul sqrt2_field (ring_pow sqrt2_field (&0,&1) 2) (&75,-- &53)`,
  REWRITE_TAC[SWD_POW_2; SQRT2_FIELD_CLAUSES; PAIR_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let SWD_B2_SQUARE = prove
 (`(&44972,-- &31800) = ring_pow sqrt2_field (&150,-- &106) 2`,
  REWRITE_TAC[SWD_POW_2; PAIR_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let SWD_B1_SQUARE = prove
 (`(-- &11243,&7950) =
   ring_neg sqrt2_field (ring_pow sqrt2_field (&75,-- &53) 2)`,
  REWRITE_TAC[SWD_POW_2; SQRT2_FIELD_CLAUSES; PAIR_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Signs at the two real embeddings.                                         *)
(* ------------------------------------------------------------------------- *)

let SWD_EMB_POS = prove
 (`!x y t.
        x IN ring_carrier sqrt2_field /\ ~(x = ring_0 sqrt2_field) /\
        t IN ring_carrier sqrt2_field /\ ~(t = ring_0 sqrt2_field) /\
        ring_pow sqrt2_field y 2 =
        ring_mul sqrt2_field x
         (ring_add sqrt2_field (ring_pow sqrt2_field x 2)
            (ring_pow sqrt2_field t 2))
        ==> &0 < sqrt2_emb x`,
  ASM_SMT_TAC[SWD_REAL_POS; SQRT2_EMB]);;

let SWD_CONJ_HOM = prove
 (`ring_homomorphism(sqrt2_field,sqrt2_field) sqrt2_conj`,
  SMT_TAC[SQRT2_CONJ; ring_monomorphism]);;

let SWD_CONJ_CARRIER = prove
 (`!z. z IN ring_carrier sqrt2_field
       ==> sqrt2_conj z IN ring_carrier sqrt2_field`,
  MESON_TAC[SQRT2_CONJ]);;

let SWD_CONJ_EQ_0 = prove
 (`!z. sqrt2_conj z = ring_0 sqrt2_field <=> z = ring_0 sqrt2_field`,
  REWRITE_TAC[FORALL_PAIR_THM; sqrt2_conj; SQRT2_FIELD_CLAUSES; PAIR_EQ] THEN
  REAL_ARITH_TAC);;

let SWD_CONJ_CURVE = prove
 (`!x y t.
        x IN ring_carrier sqrt2_field /\ y IN ring_carrier sqrt2_field /\
        t IN ring_carrier sqrt2_field /\
        ring_pow sqrt2_field y 2 =
        ring_mul sqrt2_field x
         (ring_add sqrt2_field (ring_pow sqrt2_field x 2)
            (ring_pow sqrt2_field t 2))
        ==> ring_pow sqrt2_field (sqrt2_conj y) 2 =
            ring_mul sqrt2_field (sqrt2_conj x)
             (ring_add sqrt2_field (ring_pow sqrt2_field (sqrt2_conj x) 2)
                (ring_pow sqrt2_field (sqrt2_conj t) 2))`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_POW; SWD_CONJ_HOM; RING_HOMOMORPHISM_MUL;
    RING_HOMOMORPHISM_ADD; RING_ADD; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Even valuations of x for (x,y) on E2 with x <> 0.                         *)
(* ------------------------------------------------------------------------- *)

let SWD_DUAL_EVEN = prove
 (`!P x y.
        prime_ideal (ring_of_integers sqrt2_field) P /\
        ~(P = {ring_0 sqrt2_field}) /\
        x IN ring_carrier sqrt2_field /\ ~(x = ring_0 sqrt2_field) /\
        y IN ring_carrier sqrt2_field /\
        ring_pow sqrt2_field y 2 =
        ring_mul sqrt2_field x
         (ring_add sqrt2_field (ring_pow sqrt2_field x 2)
            (ring_pow sqrt2_field (&150,-- &106) 2))
        ==> &2 divides dedekind_valuation
              (ring_of_integers sqrt2_field,sqrt2_field) I P x`,
  REPEAT STRIP_TAC THEN
  MP_TAC SQRT2_FIELD_NUMBER_FIELD THEN STRIP_TAC THEN
  MP_TAC SWD_CARRIER THEN STRIP_TAC THEN
  ASM_CASES_TAC `&2 divides dedekind_valuation
                 (ring_of_integers sqrt2_field,sqrt2_field) I P x` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I P x =
    dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I P
      (&150,-- &106)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SWD_ODD_VAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I P
    (&150,-- &106) =
    &2 * dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I
      P (&0,&1) +
    dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I P
      (&75,-- &53)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SWD_T_FACTOR; NUMBER_FIELD_VALUATION_MUL;
     NUMBER_FIELD_VALUATION_POW; RING_POW; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `(&75,-- &53) IN P` THENL
   [MP_TAC(CONJUNCT2 SQRT2_D_PRIME) THEN
    DISCH_THEN(MP_TAC o SPEC `P:(real#real)->bool`) THEN
    ASM_SMT_TAC[SQRT2_PRIME_RESIDUES; int_of_num_th; SWD_RESIDUE_STEP;
      SWD_SEVEN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`sqrt2_field`; `P:(real#real)->bool`; `(&75,-- &53)`]
    SKM_VAL_NOTIN) THEN
  ASM_SMT_TAC[SWD_INT_PARITY]);;

(* ------------------------------------------------------------------------- *)
(* The two targets.                                                          *)
(* ------------------------------------------------------------------------- *)

let H10Q_ALPHA_CLASSES = prove
 (`!p. ec_curve(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
               (-- &11243,&7950),(&0,&0)) p
      ==> ?c w. c IN {(&1,&0),(-- &1,&0),(&1,&1),(-- &1,-- &1),
                      (&75,-- &53),(-- &75,&53),(-- &31,&22),(&31,-- &22)} /\
                w IN ring_carrier sqrt2_field /\
                ring_mul sqrt2_field
                 (ec_isog2_alpha sqrt2_field ((&0,&0),(-- &11243,&7950)) p)
                 c =
                ring_pow sqrt2_field w 2`,
  MP_TAC(ISPECL
   [`sqrt2_field`; `(&0,&0)`; `(-- &11243,&7950)`;
    `{P | (&75,-- &53) IN P}`;
    `{(&1,&0),(-- &1,&0),(&1,&1),(-- &1,-- &1),
      (&75,-- &53),(-- &75,&53),(-- &31,&22),(&31,-- &22)}`]
   NFWM_ALPHA_CLASSES) THEN
  REWRITE_TAC[IN_ELIM_THM; SQRT2_SQUARE_CLASSES_D;
              SQRT2_FIELD_NUMBER_FIELD; SWD_CARRIER] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[SQRT2_FIELD_NUMBER_FIELD; SWD_CARRIER; SWD_B1_SQUARE;
       NUMBER_FIELD_VALUATION_NEG; RING_POW; NUMBER_FIELD_VALUATION_POW;
       SKM_VAL_NOTIN];
      SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; SQRT2_FIELD_CLAUSES;
        RATIONAL_CLOSED]];
    ASM_SIMP_TAC[SQRT2_FIELD_CLAUSES]]);;

let H10Q_DUAL_ALPHA_SQUARE = prove
 (`!q. ec_curve(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
               (&44972,-- &31800),(&0,&0)) q
      ==> ?w. w IN ring_carrier sqrt2_field /\
              ec_isog2_alpha sqrt2_field ((&0,&0),(&44972,-- &31800)) q =
              ring_pow sqrt2_field w 2`,
  REWRITE_TAC[FORALL_OPTION_THM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ec_isog2_alpha; RING_1; RING_POW_ONE];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:real#real`; `y:real#real`] THEN
  REWRITE_TAC[ec_curve; ec_isog2_alpha] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`sqrt2_field`; `(&44972,-- &31800)`; `(&150,-- &106)`;
                 `x:real#real`; `y:real#real`] SWD_CURVE_FORM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SWD_CARRIER; SQRT2_FIELD_CLAUSES; SWD_B2_SQUARE];
    DISCH_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_SMT_TAC[SWD_CARRIER; SWD_B2_SQUARE];
    ALL_TAC] THEN
  MATCH_MP_TAC SQRT2_TOTALLY_POSITIVE_SQUARE THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[SWD_DUAL_EVEN];
    ASM_SIMP_TAC[SWD_EMB_POS; SWD_CARRIER];
    MATCH_MP_TAC SWD_EMB_POS THEN
    MAP_EVERY EXISTS_TAC [`sqrt2_conj y`; `sqrt2_conj(&150,-- &106)`] THEN
    ASM_SMT_TAC[SWD_CONJ_CARRIER; SWD_CONJ_EQ_0; SWD_CARRIER;
      SWD_CONJ_CURVE]]);;

(* ------------------------------------------------------------------------- *)
(* Torsion and rank one (Proposition 2.1 of the H10(Q) preprint).            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The 2-torsion of y^2 = x^3 - d^2 x over any field of characteristic not   *)
(* 2, and its instance over F.                                               *)
(* ------------------------------------------------------------------------- *)

let SWH_TWO_TORSION_GEN = prove
 (`!f:A ring d b.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\ d IN ring_carrier f /\
        b = ring_neg f (ring_mul f d d)
        ==> !t. ec_curve(f,ring_0 f,ring_0 f,ring_0 f,b,ring_0 f) t /\
                ec_add(f,ring_0 f,ring_0 f,ring_0 f,b,ring_0 f) t t = NONE <=>
                t IN {NONE,SOME(ring_0 f,ring_0 f),SOME(d,ring_0 f),
                      SOME(ring_neg f d,ring_0 f)}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve; EC_ADD_EQ_NONE;
              CONJUNCT1 ec_add; IN_INSERT; NOT_IN_EMPTY; option_DISTINCT;
              option_INJ; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier f` THENL
   [ALL_TAC; ASM_SMT_TAC[RING_0; RING_NEG]] THEN
  ASM_CASES_TAC `(y:A) IN ring_carrier f` THENL
   [ALL_TAC; ASM_SMT_TAC[RING_0]] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_add f y (ring_add f y (ring_add f (ring_mul f (ring_0 f) x)
      (ring_0 f))) = ring_mul f (ring_of_num f 2) (y:A)`
  SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_OF_NUM] THEN
  ASM_CASES_TAC `y:A = ring_0 f` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_add (f:A ring) (ring_pow f (ring_0 f) 2)
      (ring_add f (ring_mul f (ring_0 f) (ring_mul f x (ring_0 f)))
                  (ring_mul f (ring_0 f) (ring_0 f))) = ring_0 f /\
    ring_add f (ring_pow f x 3)
     (ring_add f (ring_mul f (ring_0 f) (ring_pow f x 2))
      (ring_add f (ring_mul f (ring_neg f (ring_mul f d d)) x) (ring_0 f))) =
    ring_mul f (x:A)
     (ring_mul f (ring_sub f x d) (ring_sub f x (ring_neg f d)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUB; RING_NEG; FIELD_MUL_EQ_0; RING_MUL;
    RING_SUB_EQ_0]);;

let SWH_SQRT2_FIELD = prove
 (`field sqrt2_field /\
   ~(ring_of_num sqrt2_field 2 = ring_0 sqrt2_field)`,
  REWRITE_TAC[SQRT2_FIELD_NUMBER_FIELD; SQRT2_FIELD_CLAUSES; PAIR_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let H10Q_TWO_TORSION = prove
 (`!t. ec_curve(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
               (-- &11243,&7950),(&0,&0)) t /\
      ec_add(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
             (-- &11243,&7950),(&0,&0)) t t = NONE <=>
      t IN {NONE,SOME((&0,&0),(&0,&0)),SOME((&75,-- &53),(&0,&0)),
            SOME((-- &75,&53),(&0,&0))}`,
  MP_TAC(ISPECL [`sqrt2_field`; `(&75,-- &53)`; `(-- &11243,&7950)`]
    SWH_TWO_TORSION_GEN) THEN
  REWRITE_TAC[SWH_SQRT2_FIELD; SQRT2_FIELD_CLAUSES; REAL_NEG_NEG] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[RATIONAL_CLOSED; PAIR_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Explicit arithmetic in F, and three criteria for non-squares: negative    *)
(* rational part, negative norm, norm 7.                                     *)
(* ------------------------------------------------------------------------- *)

let SWH_POW_CLAUSES = prove
 (`!z. ring_pow sqrt2_field z 2 = ring_mul sqrt2_field z z /\
       ring_pow sqrt2_field z 3 =
       ring_mul sqrt2_field z (ring_mul sqrt2_field z z)`,
  SUBGOAL_THEN `!z. ring_mul sqrt2_field z (ring_1 sqrt2_field) = z`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; SQRT2_FIELD_CLAUSES; PAIR_EQ] THEN
    REAL_ARITH_TAC;
    ASM_REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; ring_pow]]);;

let SWH_NUM_TAC =
  REWRITE_TAC[SQRT2_FIELD_CLAUSES; SWH_POW_CLAUSES; PAIR_EQ] THEN
  SIMP_TAC[RATIONAL_CLOSED] THEN CONV_TAC REAL_RAT_REDUCE_CONV;;

let SWH_SEVEN = prove
 (`!q. rational q ==> ~(q pow 2 = &7)`,
  MP_TAC(SPEC `&7:int` QUADRATIC_RATIONAL_NONSQUARE) THEN
  REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM; int_of_num_th] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ] THEN
  MATCH_MP_TAC PRIME_IMP_SQUAREFREE THEN CONV_TAC PRIME_CONV);;

let SWH_NONSQUARE = prove
 (`!x y w. w IN ring_carrier sqrt2_field /\
           (x < &0 \/ x pow 2 - &2 * y pow 2 < &0 \/
            x pow 2 - &2 * y pow 2 = &7)
           ==> ~((x,y) = ring_pow sqrt2_field w 2)`,
  REWRITE_TAC[FORALL_PAIR_THM; SQRT2_FIELD_CLAUSES; SWH_POW_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`; `u:real`; `v:real`] THEN
  REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(u * u + &2 * v * v) pow 2 - &2 * (u * v + u * v) pow 2 =
    (u * u - &2 * v * v) pow 2`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[SWH_SEVEN; RATIONAL_CLOSED; REAL_LE_SQUARE; REAL_LE_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* No point of order 4, and the point Q of infinite order.                   *)
(* ------------------------------------------------------------------------- *)

let SWH_ALPHA_VALUES = prove
 (`ec_isog2_alpha sqrt2_field ((&0,&0),(-- &11243,&7950)) NONE = (&1,&0) /\
   ec_isog2_alpha sqrt2_field ((&0,&0),(-- &11243,&7950))
    (SOME((&0,&0),(&0,&0))) = (-- &11243,&7950) /\
   ec_isog2_alpha sqrt2_field ((&0,&0),(-- &11243,&7950))
    (SOME((&75,-- &53),(&0,&0))) = (&75,-- &53) /\
   ec_isog2_alpha sqrt2_field ((&0,&0),(-- &11243,&7950))
    (SOME((-- &75,&53),(&0,&0))) = (-- &75,&53) /\
   ec_isog2_alpha sqrt2_field ((&0,&0),(-- &11243,&7950))
    (SOME((&799,-- &565),(-- &31800,&22486))) = (&799,-- &565)`,
  REWRITE_TAC[ec_isog2_alpha; SQRT2_FIELD_CLAUSES; PAIR_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let H10Q_NO_FOUR_TORSION = prove
 (`!x. ec_curve(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
               (-- &11243,&7950),(&0,&0)) x /\
      ec_add(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),(-- &11243,&7950),(&0,&0))
       (ec_add(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
               (-- &11243,&7950),(&0,&0)) x x)
       (ec_add(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
               (-- &11243,&7950),(&0,&0)) x x) = NONE
      ==> ec_add(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
                 (-- &11243,&7950),(&0,&0)) x x = NONE`,
  MP_TAC(ISPECL [`sqrt2_field`; `(&0,&0)`; `(-- &11243,&7950)`]
    EC_ISOG2_ALPHA_NO_FOUR_TORSION) THEN
  REWRITE_TAC[SWH_SQRT2_FIELD; CONJUNCT1(CONJUNCT2 SQRT2_FIELD_CLAUSES)] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(SWH_NUM_TAC THEN NO_TAC) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(SPEC_ALL H10Q_TWO_TORSION) THEN
  ASM_SMT_TAC[SWH_ALPHA_VALUES; SWH_NONSQUARE]);;

let SWH_Q_CURVE = prove
 (`ec_curve(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),(-- &11243,&7950),(&0,&0))
   (SOME((&799,-- &565),(-- &31800,&22486)))`,
  REWRITE_TAC[ec_curve] THEN SWH_NUM_TAC);;

let H10Q_NONTORSION_POINT = prove
 (`ec_curve(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),(-- &11243,&7950),(&0,&0))
   (SOME((&799,-- &565),(-- &31800,&22486))) /\
  !n. ~(n = 0)
      ==> ~(group_pow (ec_group(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
                                (-- &11243,&7950),(&0,&0)))
                      (SOME((&799,-- &565),(-- &31800,&22486))) n = NONE)`,
  REWRITE_TAC[SWH_Q_CURVE] THEN
  MP_TAC(ISPECL [`sqrt2_field`; `(&0,&0)`; `(-- &11243,&7950)`;
                 `SOME((&799,-- &565),(-- &31800,&22486))`]
    EC_ISOG2_ALPHA_NONTORSION) THEN
  REWRITE_TAC[SWH_SQRT2_FIELD; CONJUNCT1(CONJUNCT2 SQRT2_FIELD_CLAUSES)] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SWH_Q_CURVE; H10Q_NO_FOUR_TORSION] THEN
  REPEAT CONJ_TAC THEN TRY(SWH_NUM_TAC THEN NO_TAC) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL H10Q_TWO_TORSION) THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[SWH_ALPHA_VALUES; SQRT2_FIELD_CLAUSES] THEN
  ASM_SMT_TAC[SWH_NONSQUARE]);;

(* ------------------------------------------------------------------------- *)
(* The group E(F) and the rank.                                              *)
(* ------------------------------------------------------------------------- *)

let SWH_MUL_1 = prove
 (`!z. ring_mul sqrt2_field z (&1,&0) = z`,
  REWRITE_TAC[FORALL_PAIR_THM; SQRT2_FIELD_CLAUSES; PAIR_EQ] THEN
  REAL_ARITH_TAC);;

let SWH_GROUP = prove
 (`group_carrier(ec_group(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
                          (-- &11243,&7950),(&0,&0))) =
   ec_curve(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),(-- &11243,&7950),(&0,&0)) /\
   group_id(ec_group(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
                     (-- &11243,&7950),(&0,&0))) = NONE /\
   abelian_group(ec_group(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
                          (-- &11243,&7950),(&0,&0))) /\
   finitely_generated_group(ec_group(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
                                     (-- &11243,&7950),(&0,&0)))`,
  SUBGOAL_THEN
   `(&0,&0) IN ring_carrier sqrt2_field /\
    (-- &11243,&7950) IN ring_carrier sqrt2_field /\
    ~(ec_disc(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),(-- &11243,&7950),(&0,&0)) =
      ring_0 sqrt2_field)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN SWH_NUM_TAC;
    ASM_SMT_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular; SQRT2_FIELD_NUMBER_FIELD;
      EC_GROUP; ABELIAN_EC_GROUP; MORDELL_WEIL_NUMBER_FIELD]]);;

let SWH_E2_COEFFS = prove
 (`ring_neg sqrt2_field (ring_mul sqrt2_field (ring_of_num sqrt2_field 2)
     (&0,&0)) = (&0,&0) /\
   ring_sub sqrt2_field (ring_pow sqrt2_field (&0,&0) 2)
    (ring_mul sqrt2_field (ring_of_num sqrt2_field 4) (-- &11243,&7950)) =
   (&44972,-- &31800)`,
  SWH_NUM_TAC);;

let SWH_CARD_TAC =
  let pcard t = match t with
      Comb(Const("CARD",_),Comb(Comb(Const("INSERT",_),_),_)) -> true
    | _ -> false in
  REPEAT(W(fun (asl,w) ->
    let tm = find_term pcard w in
    let x = lhand(rand tm) and s = rand(rand tm) in
    MP_TAC(ISPECL [x; s] FLT3_CARD_INSERT) THEN ANTS_TAC THENL
     [REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY;
                  option_DISTINCT; option_INJ; PAIR_EQ] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC])) THEN
  REWRITE_TAC[CARD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV;;

let SWH_NO_INDEPENDENT_PAIR = prove
 (`!P. ~group_independent
          (ec_group(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
                    (-- &11243,&7950),(&0,&0))) P 2`,
  X_GEN_TAC `P:num->((real#real)#(real#real))option` THEN
  MP_TAC(REWRITE_RULE[CONJUNCT1(CONJUNCT2 SQRT2_FIELD_CLAUSES);
                      SWH_E2_COEFFS]
   (ISPECL
     [`sqrt2_field`; `(&0,&0)`; `(-- &11243,&7950)`;
      `{(&1,&0),(-- &1,&0),(&1,&1),(-- &1,-- &1),
        (&75,-- &53),(-- &75,&53),(-- &31,&22),(&31,-- &22)}`;
      `{(&1,&0)}`;
      `{NONE,SOME((&0,&0),(&0,&0)),SOME((&75,-- &53),(&0,&0)),
        SOME((-- &75,&53),(&0,&0))}`] NF_ISOG2_RANK_BOUND_CLASSES)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SQRT2_FIELD_NUMBER_FIELD; H10Q_NO_FOUR_TORSION;
                H10Q_TWO_TORSION; FINITE_INSERT; FINITE_EMPTY;
                FORALL_IN_INSERT; NOT_IN_EMPTY; IN_INSERT;
                H10Q_ALPHA_CLASSES] THEN
    REPEAT CONJ_TAC THEN TRY(SWH_NUM_TAC THEN NO_TAC) THEN
    ASM_SMT_TAC[H10Q_DUAL_ALPHA_SQUARE; SWH_MUL_1];
    DISCH_THEN(MP_TAC o SPECL
     [`P:num->((real#real)#(real#real))option`; `2`] o CONJUNCT2) THEN
    SWH_CARD_TAC THEN REWRITE_TAC[]]);;

let H10Q_RANK_ONE = prove
 (`group_rank(ec_group(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
                      (-- &11243,&7950),(&0,&0))) = 1`,
  ASM_SMT_TAC[GROUP_RANK_EQ_1; SWH_GROUP; SWH_NO_INDEPENDENT_PAIR; IN;
    H10Q_NONTORSION_POINT]);;

(* ------------------------------------------------------------------------- *)
(* A generator of m E(F): the subgroup m G of the cyclic group <Q> is cyclic *)
(* and contains m Q <> O.                                                    *)
(* ------------------------------------------------------------------------- *)

let SWH_RANK_ONE_GEN = prove
 (`!G (x:A).
        abelian_group G /\ finitely_generated_group G /\
        ~(?Q. group_independent G Q 2) /\
        x IN group_carrier G /\
        (!n. ~(n = 0) ==> ~(group_pow G x n = group_id G))
        ==> ?m P. 0 < m /\ P IN group_carrier G /\
                  (!n. ~(n = &0) ==> ~(group_zpow G P n = group_id G)) /\
                  IMAGE (\Q. group_pow G Q m) (group_carrier G) =
                  IMAGE (group_zpow G P) (:int)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`] GROUP_RANK_ONE_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!c. group_zpow G (x:A) c = group_id G <=> c = &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ZPOW_EQ_ID; GROUP_ELEMENT_ORDER_EQ_0; INT_DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`;
                 `IMAGE (\Q. group_pow G Q r) (group_carrier G):A->bool`;
                 `x:A`] SUBGROUP_OF_CYCLIC_GROUP_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_HOMOMORPHIC_IMAGE;
       ABELIAN_GROUP_HOMOMORPHISM_POWERING; CARRIER_SUBGROUP_OF];
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_BY_SING; SUBSET; FORALL_IN_IMAGE;
        IN_ELIM_THM; IN_UNIV]];
    DISCH_THEN(X_CHOOSE_TAC `k:num`)] THEN
  SUBGOAL_THEN `~(k = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `group_pow G (x:A) r IN IMAGE (\Q. group_pow G Q r) (group_carrier G)`
    MP_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[IN_ELIM_THM; INT_MUL_LZERO; GROUP_ZPOW_0]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`r:num`; `group_zpow G (x:A) (&k)`] THEN
  ASM_SIMP_TAC[LT_NZ; GROUP_ZPOW; GSYM GROUP_ZPOW_MUL; INT_ENTIRE;
    INT_OF_NUM_EQ; GSYM SIMPLE_IMAGE]);;

let H10Q_RANK_ONE_GENERATOR = prove
 (`group_rank(ec_group(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
                      (-- &11243,&7950),(&0,&0))) = 1 /\
  ?m P. 0 < m /\
        P IN group_carrier(ec_group(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
                                    (-- &11243,&7950),(&0,&0))) /\
        (!n. ~(n = &0)
             ==> ~(group_zpow (ec_group(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
                                        (-- &11243,&7950),(&0,&0))) P n =
                   NONE)) /\
        IMAGE (\Q. group_pow (ec_group(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
                                       (-- &11243,&7950),(&0,&0))) Q m)
              (group_carrier(ec_group(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
                                      (-- &11243,&7950),(&0,&0)))) =
        IMAGE (group_zpow (ec_group(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
                                    (-- &11243,&7950),(&0,&0))) P) (:int)`,
  REWRITE_TAC[H10Q_RANK_ONE] THEN
  MP_TAC(ISPECL [`ec_group(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
                           (-- &11243,&7950),(&0,&0))`;
                 `SOME((&799,-- &565),(-- &31800,&22486))`]
    SWH_RANK_ONE_GEN) THEN
  ASM_SIMP_TAC[SWH_GROUP; SWH_NO_INDEPENDENT_PAIR; IN;
    H10Q_NONTORSION_POINT]);;

(* ------------------------------------------------------------------------- *)
(* The primes r = 1 (mod 8), r = 3 (mod 7).                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Residue classes: r = 1 (mod 8) and r = 3 (mod 7), and 7 is not a square  *)
(* modulo such r (quadratic reciprocity: 3 is not a square modulo 7).       *)
(* ------------------------------------------------------------------------- *)

let SWF_SQUARES_MOD7 = prove
 (`!x:int. ~((x pow 2) rem &7 = &3)`,
  GEN_TAC THEN
  SUBGOAL_THEN `!y:int. &0 <= y /\ y < &7 ==> ~((y pow 2) rem &7 = &3)`
  MP_TAC THENL
   [REWRITE_TAC[INT_ARITH
     `!y:int. &0 <= y /\ y < &7 <=>
              y = &0 \/ y = &1 \/ y = &2 \/ y = &3 \/ y = &4 \/ y = &5 \/
              y = &6`] THEN
    ASM_SMT_TAC[];
    DISCH_THEN(MP_TAC o SPEC `(x:int) rem &7`) THEN
    ASM_SMT_TAC[INT_POW_REM]]);;

let SWF_CLASS_FACTS = prove
 (`!r. ((r == 1) (mod 8)
        ==> ~(r = 2) /\ (r == 1) (mod 4) /\ ~((r == 3) (mod 4))) /\
       ((r == 3) (mod 7) ==> ~(r = 7))`,
  GEN_TAC THEN REWRITE_TAC[CONG] THEN
  ONCE_REWRITE_TAC[GSYM(SPECL [`r:num`; `4`; `2`] MOD_MOD)] THEN
  ASM_SMT_TAC[]);;

let SWF_SEVEN_NONRESIDUE = prove
 (`!r. prime r /\ (r == 1) (mod 8) /\ (r == 3) (mod 7)
       ==> ~(?x:int. (x pow 2 == &7) (mod &r))`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`7`; `r:num`] QUADRATIC_RECIPROCITY) THEN
  ASM_SIMP_TAC[PRIME_CONV `prime 7`; ARITH_EQ; SWF_CLASS_FACTS] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `x:int` THEN
  UNDISCH_TAC `(r == 3) (mod 7)` THEN
  REWRITE_TAC[num_congruent; GSYM INT_REM_EQ] THEN
  ASM_SMT_TAC[SWF_SQUARES_MOD7]);;

(* ------------------------------------------------------------------------- *)
(* 7 is not a square in a field of such a characteristic r whose elements    *)
(* are all images of integers.                                               *)
(* ------------------------------------------------------------------------- *)

let SWF_SEVEN_NONSQUARE = prove
 (`!(f:A ring) r.
        ring_char f = r /\ prime r /\ (r == 1) (mod 8) /\ (r == 3) (mod 7) /\
        (!y. y IN ring_carrier f ==> ?n. y = ring_of_int f n)
        ==> !y. y IN ring_carrier f ==> ~(ring_pow f y 2 = ring_of_num f 7)`,
  ASM_SMT_TAC[RING_OF_INT_POW; RING_OF_INT_OF_NUM; RING_OF_INT_EQ;
    SWF_SEVEN_NONRESIDUE]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients and the discriminants of E and E' at the primes of F.    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Explicit facts about the coefficients and discriminants.                  *)
(* ------------------------------------------------------------------------- *)

let SWG_RING_0 = prove
 (`ring_0 sqrt2_field = (&0,&0)`,
  REWRITE_TAC[SQRT2_FIELD_CLAUSES]);;

let SWG_RING_POW_23 = prove
 (`!r x:A. ring_pow r x 2 = ring_mul r x (ring_mul r x (ring_1 r)) /\
           ring_pow r x 3 =
           ring_mul r x (ring_mul r x (ring_mul r x (ring_1 r)))`,
  REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; ring_pow]);;

let SWG_DISC = prove
 (`ec_disc(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),(-- &11243,&7950),(&0,&0)) =
   (&363819917498048,-- &257259530793600) /\
   ec_disc(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),(-- &11243,-- &7950),
           (&0,&0)) =
   (&363819917498048,&257259530793600)`,
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; SWG_RING_POW_23;
              SQRT2_FIELD_CLAUSES; PAIR_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let SWG_DISC_NONZERO = prove
 (`~(ec_disc(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),(-- &11243,&7950),
             (&0,&0)) = ring_0 sqrt2_field) /\
   ~(ec_disc(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),(-- &11243,-- &7950),
             (&0,&0)) = ring_0 sqrt2_field)`,
  REWRITE_TAC[SWG_DISC; SWG_RING_0; PAIR_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let SWG_CARRIER = prove
 (`(&0,&0) IN ring_carrier sqrt2_field /\
   (-- &11243,&7950) IN ring_carrier sqrt2_field /\
   (-- &11243,-- &7950) IN ring_carrier sqrt2_field`,
  SIMP_TAC[SQRT2_FIELD_CLAUSES; RATIONAL_CLOSED]);;

let SWG_INTEGERS = prove
 (`(&0,&0) IN ring_carrier(ring_of_integers sqrt2_field) /\
   (-- &11243,&7950) IN ring_carrier(ring_of_integers sqrt2_field) /\
   (-- &11243,-- &7950) IN ring_carrier(ring_of_integers sqrt2_field) /\
   (&363819917498048,-- &257259530793600) IN
   ring_carrier(ring_of_integers sqrt2_field) /\
   (&363819917498048,&257259530793600) IN
   ring_carrier(ring_of_integers sqrt2_field)`,
  ASM_SIMP_TAC[SQRT2_INTEGERS; IN_ELIM_PAIR_THM; INTEGER_CLOSED]);;

let SWG_PINT = prove
 (`!P. prime_ideal (ring_of_integers sqrt2_field) P /\
       ~(P = {ring_0 sqrt2_field})
       ==> nf_pint sqrt2_field P (&0,&0) /\
           nf_pint sqrt2_field P (-- &11243,&7950) /\
           nf_pint sqrt2_field P (-- &11243,-- &7950)`,
  ASM_SMT_TAC[NF_PINT_INTEGER; SQRT2_FIELD_NUMBER_FIELD; SWG_INTEGERS]);;

(* A P-unit test through a norm: if x y is a rational integer N prime to the *)
(* residue characteristic, neither x nor y lies in P.                        *)

let SWG_PMULT_NORM = prove
 (`!k:A ring P x y N.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier(ring_of_integers k) /\
        y IN ring_carrier(ring_of_integers k) /\
        ring_mul k x y = ring_of_num k N /\
        ~(ring_char(nf_residue_field k P) divides N)
        ==> ~nf_pmult k P 1 x /\ ~nf_pmult k P 1 y`,
  ASM_SMT_TAC[NF_PMULT_0; NF_PINT_INTEGER; NF_RESIDUE_CHAR; NF_PMULT_MUL;
    ADD_CLAUSES]);;

let SWG_PRIME_NDIVIDES = prove
 (`!p. prime p /\ ~(p = 2) /\ ~(p = 7) ==> ~(p divides 481890304)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBST1_TAC(SYM(NUM_REDUCE_CONV `2 EXP 12 * 7 EXP 6`)) THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; DIVIDES_PRIME_PRIME;
               PRIME_2; EQT_ELIM(PRIME_CONV `prime 7`)] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let SWG_DISC_UNIT = prove
 (`!P. prime_ideal (ring_of_integers sqrt2_field) P /\
       ~(P = {ring_0 sqrt2_field}) /\
       ~(ring_char(nf_residue_field sqrt2_field P) = 2) /\
       ~(ring_char(nf_residue_field sqrt2_field P) = 7)
       ==> ~nf_pmult sqrt2_field P 1
             (ec_disc(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
                      (-- &11243,&7950),(&0,&0))) /\
           ~nf_pmult sqrt2_field P 1
             (ec_disc(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),
                      (-- &11243,-- &7950),(&0,&0)))`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SWG_DISC] THEN
  MATCH_MP_TAC SWG_PMULT_NORM THEN ASM_SMT_TAC[SQRT2_FIELD_NUMBER_FIELD;
    SWG_INTEGERS; SQRT2_FIELD_CLAUSES; SWG_PRIME_NDIVIDES;
    NF_RESIDUE_CHAR]);;

let SWG_EC_MAP_EQ_NONE = prove
 (`!(h:A->B) p. ec_map h p = NONE <=> p = NONE`,
  ASM_SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; option_DISTINCT]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_h10curve_iface;;
type_invention_error := ellport_h10curve_tie;;
