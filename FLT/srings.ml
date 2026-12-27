(* ========================================================================= *)
(* Noncommutative rings with 1 as type "(A)sring".                           *)
(*                                                                           *)
(* Derived from Library/ringtheory.ml.                                       *)
(*                                                                           *)
(*              (c) Copyright, John Harrison 2019-2025                       *)
(*           (c) Copyright, Daniel J. Bernstein 2024-2025                    *)
(* ========================================================================= *)
(* Pruned for this repository: 101 of 835 theorems of this file are kept.    *)

(* ------------------------------------------------------------------------- *)
(* The relation to Library/ringtheory.ml.                                    *)
(*                                                                           *)
(* Ported (with ring replaced by sring): results of the sections on the ring *)
(* operations and their elementary properties, of_num/of_int, powers, sums,  *)
(* units, subrings and carrier membership. Then a section on centralizers    *)
(* and the center.                                                           *)
(*                                                                           *)
(* No analogue, because they need commutativity:                             *)
(*   RING_MUL_SYM RING_MUL_AC                                                *)
(* ------------------------------------------------------------------------- *)

needs "Library/ringtheory.ml";;

let sring_tybij_ETH = prove
 (`?s (z:A) w n a m.
        z IN s /\
        w IN s /\
        (!x. x IN s ==> n x IN s) /\
        (!x y. x IN s /\ y IN s ==> a x y IN s) /\
        (!x y. x IN s /\ y IN s ==> m x y IN s) /\
        (!x y. x IN s /\ y IN s ==> a x y = a y x) /\
        (!x y z. x IN s /\ y IN s /\ z IN s ==> a x (a y z) = a (a x y) z) /\
        (!x. x IN s ==> a z x = x) /\
        (!x. x IN s ==> a (n x) x = z) /\
        (!x y z. x IN s /\ y IN s /\ z IN s ==> m x (m y z) = m (m x y) z) /\
        (!x. x IN s ==> m w x = x) /\
        (!x. x IN s ==> m x w = x) /\
        (!x y z. x IN s /\ y IN s /\ z IN s
                 ==>  m x (a y z) = a (m x y) (m x z)) /\
        (!x y z. x IN s /\ y IN s /\ z IN s
                 ==>  m (a x y) z = a (m x z) (m y z))`,
  MAP_EVERY EXISTS_TAC
   [`{ARB:A}`; `ARB:A`; `ARB:A`; `(\x. ARB):A->A`;
    `(\x y. ARB):A->A->A`; `(\x y. ARB):A->A->A`] THEN
  REWRITE_TAC[IN_SING] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The basic type of srings, rings that need not be commutative.             *)
(* ------------------------------------------------------------------------- *)

let sring_tybij =
  new_type_definition "sring" ("sring","sring_operations")
   (GEN_REWRITE_RULE DEPTH_CONV [EXISTS_UNPAIR_THM] sring_tybij_ETH);;

(* ------------------------------------------------------------------------- *)
(* The sring operations, primitive plus subtraction as a derived operation.  *)
(* ------------------------------------------------------------------------- *)

let sring_carrier = new_definition
 `(sring_carrier:(A)sring->A->bool) =
    \r. FST(sring_operations r)`;;

let sring_0 = new_definition
 `(sring_0:(A)sring->A) =
    \r. FST(SND(sring_operations r))`;;

let sring_1 = new_definition
 `(sring_1:(A)sring->A) =
    \r. FST(SND(SND(sring_operations r)))`;;

let sring_neg = new_definition
 `(sring_neg:(A)sring->A->A) =
    \r. FST(SND(SND(SND(sring_operations r))))`;;

let sring_add = new_definition
 `(sring_add:(A)sring->A->A->A) =
    \r. FST(SND(SND(SND(SND(sring_operations r)))))`;;

let sring_mul = new_definition
 `(sring_mul:(A)sring->A->A->A) =
    \r. SND(SND(SND(SND(SND(sring_operations r)))))`;;

let sring_sub = new_definition
 `sring_sub (r:A sring) x y = sring_add r x (sring_neg r y)`;;

(* ------------------------------------------------------------------------- *)
(* Sring properties and other elementary consequences.                       *)
(* ------------------------------------------------------------------------- *)

let SRING_PROPERTIES = MATCH_MP
  (MESON[] `(!x. f((g:B->A) x) = x) /\ (!y. (P:A->bool) y <=> g(f y) = y) ==>
            !x. P(g x)`)
  sring_tybij;;

let SRING_0 = prove
 (`!r:A sring. sring_0 r IN sring_carrier r`,
  REWRITE_TAC[sring_carrier; sring_0] THEN SMT_TAC[SRING_PROPERTIES]);;

let SRING_1 = prove
 (`!r:A sring. sring_1 r IN sring_carrier r`,
  REWRITE_TAC[sring_carrier; sring_1] THEN SMT_TAC[SRING_PROPERTIES]);;

let SRING_NEG = prove
 (`!r x:A. x IN sring_carrier r ==> sring_neg r x IN sring_carrier r`,
  REWRITE_TAC[sring_neg; sring_carrier] THEN SMT_TAC[SRING_PROPERTIES]);;

let SRING_ADD = prove
 (`!r x y:A. x IN sring_carrier r /\ y IN sring_carrier r
             ==> sring_add r x y IN sring_carrier r`,
  REWRITE_TAC[sring_add; sring_carrier] THEN SMT_TAC[SRING_PROPERTIES]);;

let SRING_SUB = prove
 (`!r x y:A. x IN sring_carrier r /\ y IN sring_carrier r
             ==> sring_sub r x y IN sring_carrier r`,
  SIMP_TAC[sring_sub; SRING_ADD; SRING_NEG]);;

let SRING_MUL = prove
 (`!r x y:A. x IN sring_carrier r /\ y IN sring_carrier r
             ==> sring_mul r x y IN sring_carrier r`,
  REWRITE_TAC[sring_mul; sring_carrier] THEN SMT_TAC[SRING_PROPERTIES]);;

let SRING_ADD_SYM = prove
 (`!r x y:A. x IN sring_carrier r /\ y IN sring_carrier r
             ==> sring_add r x y = sring_add r y x`,
  ASM_SIMP_TAC[sring_add; sring_carrier; SRING_PROPERTIES]);;

let SRING_ADD_ASSOC = prove
 (`!r x y z:A.
        x IN sring_carrier r /\ y IN sring_carrier r /\ z IN sring_carrier r
        ==> sring_add r x (sring_add r y z) = sring_add r (sring_add r x y) z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sring_add; sring_carrier] THEN
  SMT_TAC[SRING_PROPERTIES]);;

let SRING_MUL_ASSOC = prove
 (`!r x y z:A.
        x IN sring_carrier r /\ y IN sring_carrier r /\ z IN sring_carrier r
        ==> sring_mul r x (sring_mul r y z) = sring_mul r (sring_mul r x y) z`,
  ASM_SIMP_TAC[sring_mul; sring_carrier; SRING_PROPERTIES]);;

let SRING_ADD_LDISTRIB = prove
 (`!r x y z:A.
        x IN sring_carrier r /\ y IN sring_carrier r /\ z IN sring_carrier r
        ==>  sring_mul r x (sring_add r y z) =
             sring_add r (sring_mul r x y) (sring_mul r x z)`,
  ASM_SIMP_TAC[sring_add; sring_mul; sring_carrier; SRING_PROPERTIES]);;
let SRING_ADD_RDISTRIB = prove
 (`!r x y z:A.
        x IN sring_carrier r /\ y IN sring_carrier r /\ z IN sring_carrier r
        ==> sring_mul r (sring_add r x y) z =
            sring_add r (sring_mul r x z) (sring_mul r y z)`,
  ASM_SIMP_TAC[sring_add; sring_mul; sring_carrier; SRING_PROPERTIES]);;

let SRING_ADD_LZERO = prove
 (`!r x:A. x IN sring_carrier r ==> sring_add r (sring_0 r) x = x`,
  ASM_SIMP_TAC[sring_add; sring_0; sring_carrier; SRING_PROPERTIES]);;

let SRING_ADD_RZERO = prove
 (`!r x:A. x IN sring_carrier r ==> sring_add r x (sring_0 r) = x`,
  MESON_TAC[SRING_ADD_SYM; SRING_0; SRING_ADD_LZERO]);;

let SRING_MUL_LID = prove
 (`!r x:A. x IN sring_carrier r ==> sring_mul r (sring_1 r) x = x`,
  ASM_SIMP_TAC[sring_mul; sring_1; sring_carrier; SRING_PROPERTIES]);;
let SRING_MUL_RID = prove
 (`!r x:A. x IN sring_carrier r ==> sring_mul r x (sring_1 r) = x`,
  ASM_SIMP_TAC[sring_mul; sring_1; sring_carrier; SRING_PROPERTIES]);;

let SRING_ADD_LNEG = prove
 (`!r x:A. x IN sring_carrier r ==> sring_add r (sring_neg r x) x = sring_0 r`,
  REWRITE_TAC[sring_add; sring_neg; sring_0; sring_carrier] THEN
  SMT_TAC[SRING_PROPERTIES]);;

let SRING_ADD_RNEG = prove
 (`!r x:A. x IN sring_carrier r ==> sring_add r x (sring_neg r x) = sring_0 r`,
  MESON_TAC[SRING_ADD_SYM; SRING_NEG; SRING_ADD_LNEG]);;

let SRING_ADD_AC = prove
 (`!r:A sring.
        (!x y. x IN sring_carrier r /\ y IN sring_carrier r
               ==> sring_add r x y = sring_add r y x) /\
        (!x y z. x IN sring_carrier r /\ y IN sring_carrier r /\
                 z IN sring_carrier r
                 ==> sring_add r (sring_add r x y) z =
                     sring_add r x (sring_add r y z)) /\
        (!x y z. x IN sring_carrier r /\ y IN sring_carrier r /\
                 z IN sring_carrier r
                 ==> sring_add r x (sring_add r y z) =
                     sring_add r y (sring_add r x z))`,
  MESON_TAC[SRING_ADD_SYM; SRING_ADD_ASSOC; SRING_ADD]);;

let SRING_ADD_LCANCEL = prove
 (`!r x y z:A.
        x IN sring_carrier r /\ y IN sring_carrier r /\ z IN sring_carrier r
        ==> (sring_add r x y = sring_add r x z <=> y = z)`,
  ASM_SMT_TAC[SRING_ADD_ASSOC; SRING_NEG; SRING_ADD_LNEG; SRING_ADD_LZERO]);;

let SRING_ADD_RCANCEL = prove
 (`!r x y z:A.
        x IN sring_carrier r /\ y IN sring_carrier r /\ z IN sring_carrier r
        ==> (sring_add r x z = sring_add r y z <=> x = y)`,
  MESON_TAC[SRING_ADD_SYM; SRING_ADD_LCANCEL]);;

let SRING_ADD_EQ_RIGHT = prove
 (`!r x y:A.
        x IN sring_carrier r /\ y IN sring_carrier r
        ==> (sring_add r x y = y <=> x = sring_0 r)`,
  MESON_TAC[SRING_ADD_RCANCEL; SRING_NEG; SRING_0; SRING_ADD_LZERO]);;

let SRING_ADD_EQ_LEFT = prove
 (`!r x y:A.
        x IN sring_carrier r /\ y IN sring_carrier r
        ==> (sring_add r x y = x <=> y = sring_0 r)`,
  MESON_TAC[SRING_ADD_EQ_RIGHT; SRING_ADD_SYM]);;

let SRING_LZERO_UNIQUE = prove
 (`!r x y:A.
        x IN sring_carrier r /\ y IN sring_carrier r /\ sring_add r x y = y
        ==> x = sring_0 r`,
  MESON_TAC[SRING_ADD_EQ_RIGHT]);;

let SRING_ADD_EQ_0 = prove
 (`!r x y:A.
        x IN sring_carrier r /\ y IN sring_carrier r
        ==> (sring_add r x y = sring_0 r <=> sring_neg r x = y)`,
  MESON_TAC[SRING_ADD_LCANCEL; SRING_NEG; SRING_0; SRING_ADD_RNEG]);;

let SRING_LNEG_UNIQUE = prove
 (`!r x y:A.
        x IN sring_carrier r /\ y IN sring_carrier r /\ sring_add r x
          y = sring_0 r
        ==> sring_neg r x = y`,
  MESON_TAC[SRING_ADD_EQ_0]);;

let SRING_NEG_NEG = prove
 (`!r x:A. x IN sring_carrier r ==> sring_neg r (sring_neg r x) = x`,
  ASM_MESON_TAC[SRING_LNEG_UNIQUE; SRING_NEG; SRING_ADD_LNEG]);;

let SRING_NEG_EQ = prove
 (`!r x y:A.
        x IN sring_carrier r /\ y IN sring_carrier r
        ==> (sring_neg r x = sring_neg r y <=> x = y)`,
  MESON_TAC[SRING_NEG_NEG]);;

let SRING_NEG_0 = prove
 (`!r:A sring. sring_neg r (sring_0 r) = sring_0 r`,
  MESON_TAC[SRING_LNEG_UNIQUE; SRING_0; SRING_ADD_RZERO]);;

let SRING_MUL_LZERO = prove
 (`!r x:A. x IN sring_carrier r ==> sring_mul r (sring_0 r) x = sring_0 r`,
  ASM_SMT_TAC[SRING_LZERO_UNIQUE; SRING_ADD_RDISTRIB; SRING_0; SRING_MUL;
    SRING_ADD_LZERO]);;
let SRING_MUL_RZERO = prove
 (`!r x:A. x IN sring_carrier r ==> sring_mul r x (sring_0 r) = sring_0 r`,
  ASM_SMT_TAC[SRING_LZERO_UNIQUE; SRING_ADD_LDISTRIB; SRING_0; SRING_MUL;
    SRING_ADD_LZERO]);;

let SRING_MUL_LNEG = prove
 (`!r x y:A.
        x IN sring_carrier r /\ y IN sring_carrier r
        ==> sring_mul r (sring_neg r x) y = sring_neg r (sring_mul r x y)`,
  ASM_SMT_TAC[SRING_LNEG_UNIQUE; SRING_ADD_RDISTRIB; SRING_NEG; SRING_MUL;
    SRING_ADD_RNEG; SRING_MUL_LZERO]);;
let SRING_MUL_RNEG = prove
 (`!r x y:A.
        x IN sring_carrier r /\ y IN sring_carrier r
        ==> sring_mul r x (sring_neg r y) = sring_neg r (sring_mul r x y)`,
  ASM_SMT_TAC[SRING_LNEG_UNIQUE; SRING_ADD_LDISTRIB; SRING_NEG; SRING_MUL;
    SRING_ADD_RNEG; SRING_MUL_RZERO]);;

let SRING_NEG_ADD = prove
 (`!r x y:A.
        x IN sring_carrier r /\ y IN sring_carrier r
        ==> sring_neg r (sring_add r x y) =
            sring_add r (sring_neg r x) (sring_neg r y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SRING_LNEG_UNIQUE THEN
  ASM_SMT_TAC[SRING_ADD; SRING_NEG; SRING_ADD_ASSOC; SRING_ADD_SYM;
    SRING_ADD_RNEG; SRING_ADD_RZERO]);;

let SRING_SUB_REFL = prove
 (`!r x:A. x IN sring_carrier r ==> sring_sub r x x = sring_0 r`,
  SIMP_TAC[sring_sub; SRING_ADD_RNEG]);;

let SRING_SUB_LZERO = prove
 (`!r x:A. x IN sring_carrier r ==> sring_sub r (sring_0 r) x = sring_neg r x`,
  MESON_TAC[sring_sub; SRING_0; SRING_NEG; SRING_ADD_LZERO]);;

let SRING_SUB_RZERO = prove
 (`!r x:A. x IN sring_carrier r ==> sring_sub r x (sring_0 r) = x`,
  MESON_TAC[sring_sub; SRING_NEG_0; SRING_ADD_RZERO]);;

let SRING_SUB_EQ_0 = prove
 (`!r x y:A.
        x IN sring_carrier r /\ y IN sring_carrier r
        ==> (sring_sub r x y = sring_0 r <=> x = y)`,
  SIMP_TAC[sring_sub; SRING_ADD_EQ_0; SRING_NEG; SRING_NEG_EQ]);;

let SRING_SUB_LDISTRIB = prove
 (`!r x y z:A.
        x IN sring_carrier r /\ y IN sring_carrier r /\ z IN sring_carrier r
        ==> sring_mul r x (sring_sub r y z) =
            sring_sub r (sring_mul r x y) (sring_mul r x z)`,
  SIMP_TAC[sring_sub; SRING_MUL_RNEG; SRING_ADD_LDISTRIB; SRING_NEG]);;
let SRING_SUB_RDISTRIB = prove
 (`!r x y z:A.
        x IN sring_carrier r /\ y IN sring_carrier r /\ z IN sring_carrier r
        ==> sring_mul r (sring_sub r x y) z =
            sring_sub r (sring_mul r x z) (sring_mul r y z)`,
  SIMP_TAC[sring_sub; SRING_MUL_LNEG; SRING_ADD_RDISTRIB; SRING_NEG]);;

let SRING_EQ_SUB_LADD = prove
 (`!r x y z:A.
        x IN sring_carrier r /\ y IN sring_carrier r /\ z IN sring_carrier r
        ==> (x = sring_sub r y z <=> sring_add r x z = y)`,
  ASM_SMT_TAC[sring_sub; SRING_ADD_ASSOC; SRING_NEG; SRING_ADD_LNEG;
    SRING_ADD_RNEG; SRING_ADD_RZERO]);;

let SRING_NEG_SUB = prove
 (`!r x y:A.
        x IN sring_carrier r /\ y IN sring_carrier r
        ==> sring_neg r (sring_sub r x y) = sring_sub r y x`,
  SIMP_TAC[sring_sub; SRING_NEG_ADD; SRING_NEG; SRING_NEG_NEG] THEN
  MESON_TAC[SRING_ADD_SYM; SRING_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Mapping natural numbers and integers into an sring in the obvious way.    *)
(* ------------------------------------------------------------------------- *)

let sring_of_num = new_recursive_definition num_RECURSION
 `sring_of_num (r:A sring) 0 = sring_0 r /\
  sring_of_num (r:A sring) (SUC n) = sring_add r (sring_of_num r n)
    (sring_1 r)`;;

let sring_of_int = new_definition
 `sring_of_int (r:A sring) n =
        if &0 <= n then sring_of_num r (num_of_int n)
        else sring_neg r (sring_of_num r (num_of_int(--n)))`;;

let SRING_OF_NUM = prove
 (`!(r:A sring) n. sring_of_num r n IN sring_carrier r`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[sring_of_num; SRING_0; SRING_1; SRING_ADD]);;

let SRING_OF_INT = prove
 (`!(r:A sring) n. sring_of_int r n IN sring_carrier r`,
  ASM_SMT_TAC[sring_of_int; SRING_NEG; SRING_OF_NUM]);;

let SRING_OF_INT_OF_NUM = prove
 (`!(r:A sring) n. sring_of_int r (&n) = sring_of_num r n`,
  REWRITE_TAC[sring_of_int; INT_POS; NUM_OF_INT_OF_NUM]);;

let SRING_OF_NUM_0 = prove
 (`!r:A sring. sring_of_num r 0 = sring_0 r`,
  REWRITE_TAC[sring_of_num]);;

let SRING_OF_NUM_1 = prove
 (`!r:A sring. sring_of_num r 1 = sring_1 r`,
  SIMP_TAC[num_CONV `1`; sring_of_num; SRING_ADD_LZERO; SRING_1]);;

let SRING_OF_NUM_ADD = prove
 (`!(r:A sring) m n.
      sring_of_num r (m + n) = sring_add r (sring_of_num r m)
        (sring_of_num r n)`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ADD_CLAUSES; sring_of_num; SRING_ADD_LZERO; SRING_OF_NUM] THEN
  ASM_SIMP_TAC[SRING_ADD_AC; SRING_OF_NUM; SRING_1]);;

let SRING_OF_INT_0 = prove
 (`!r:A sring. sring_of_int r (&0) = sring_0 r`,
  REWRITE_TAC[SRING_OF_INT_OF_NUM; SRING_OF_NUM_0]);;

let SRING_OF_INT_1 = prove
 (`!r:A sring. sring_of_int r (&1) = sring_1 r`,
  REWRITE_TAC[SRING_OF_INT_OF_NUM; SRING_OF_NUM_1]);;

let SRING_OF_INT_CASES = prove
 (`(!(r:A sring) n. sring_of_int r (&n) = sring_of_num r n) /\
   (!(r:A sring) n. sring_of_int r (-- &n) = sring_neg r (sring_of_num r n))`,
  ASM_SMT_TAC[sring_of_int; NUM_OF_INT_OF_NUM; sring_of_num; SRING_NEG_0]);;

let SRING_OF_INT_NEG = prove
 (`!(r:A sring) n. sring_of_int r (--n) = sring_neg r (sring_of_int r n)`,
  SIMP_TAC[FORALL_INT_CASES; SRING_OF_INT_CASES; INT_NEG_NEG;
           SRING_NEG_NEG; SRING_OF_NUM]);;

let SRING_OF_INT_ADD = prove
 (`!(r:A sring) m n.
      sring_of_int r (m + n) = sring_add r (sring_of_int r m)
        (sring_of_int r n)`,
  SUBGOAL_THEN
   `!(r:A sring) m n p.
        m + n = p ==>
      sring_of_int r p = sring_add r (sring_of_int r m) (sring_of_int r n)`
   (fun th -> MESON_TAC[th]) THEN
  GEN_TAC THEN REWRITE_TAC[FORALL_INT_CASES; SRING_OF_INT_CASES] THEN
  ONCE_REWRITE_TAC[INT_ARITH `--b + a:int = a + --b`] THEN
  REWRITE_TAC[GSYM INT_NEG_ADD; INT_NEG_EQ; INT_NEG_NEG] THEN
  REWRITE_TAC[INT_ARITH
   `(&a + &b:int = -- &c <=> &a:int = &0 /\ &b:int = &0 /\ &c:int = &0) /\
    (!m n p. m + --n:int = &p <=> m = n + &p) /\
    (!m n p. m + --n:int = -- &p <=> m + &p = n)`] THEN
  REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[SRING_OF_NUM_ADD; SRING_NEG_ADD; SRING_OF_NUM; SRING_NEG;
    sring_sub; SRING_EQ_SUB_LADD;
    SRING_ADD_AC]);;

(* ------------------------------------------------------------------------- *)
(* Natural number powers of an sring element.                                *)
(* ------------------------------------------------------------------------- *)

let sring_pow = new_recursive_definition num_RECURSION
 `sring_pow (r:A sring) x 0 = sring_1 r /\
  sring_pow r x (SUC n) = sring_mul r x (sring_pow r x n)`;;

let SRING_POW = prove
 (`!r (x:A) n. x IN sring_carrier r ==> sring_pow r x n IN sring_carrier r`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[sring_pow; SRING_1; SRING_MUL]);;

let SRING_POW_ADD = prove
 (`!r (x:A) m n.
        x IN sring_carrier r
        ==> sring_pow r x (m + n) =
            sring_mul r (sring_pow r x m) (sring_pow r x n)`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[sring_pow; ADD_CLAUSES; SRING_POW; SRING_MUL_LID] THEN
  ASM_SIMP_TAC[SRING_MUL_ASSOC; SRING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Sum in an sring. The instantiation required is a little ugly since all    *)
(* the ITSET/iterate stuff is really designed for total operators.           *)
(* ------------------------------------------------------------------------- *)

let sring_sum = new_definition
 `sring_sum r s (f:K->A) =
        iterate (\x y. if x IN sring_carrier r /\ y IN sring_carrier r
                       then sring_add r x y
                       else if x IN sring_carrier r then y
                       else if y IN sring_carrier r then x
                       else @z:A. ~(z IN sring_carrier r))
                {x | x IN s /\ f(x) IN sring_carrier r} f`;;

let NEUTRAL_SRING_ADD = prove
 (`!r:A sring.
        neutral (\x y. if x IN sring_carrier r /\ y IN sring_carrier r
                       then sring_add r x y
                       else if x IN sring_carrier r then y
                       else if y IN sring_carrier r then x
                       else @z. ~(z IN sring_carrier r)) = sring_0 r`,
  GEN_TAC THEN REWRITE_TAC[neutral] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  ASM_SMT_TAC[SRING_0; SRING_ADD_LZERO; SRING_ADD_RZERO]);;

let MONOIDAL_SRING_ADD = prove
 (`!r:A sring.
        monoidal (\x y. if x IN sring_carrier r /\ y IN sring_carrier r
                        then sring_add r x y
                        else if x IN sring_carrier r then y
                         else if y IN sring_carrier r then x
                        else @z. ~(z IN sring_carrier r))`,
  ASM_SMT_TAC[monoidal; NEUTRAL_SRING_ADD; SRING_0; SRING_ADD_LZERO; SRING_ADD;
    SRING_ADD_AC]);;

let SRING_SUM = prove
 (`!r s (f:K->A). sring_sum r s f IN sring_carrier r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sring_sum] THEN
  MATCH_MP_TAC
   (SIMP_RULE[NEUTRAL_SRING_ADD; SRING_0; SRING_ADD]
     (ISPEC `\x:B. x IN sring_carrier r`
     (MATCH_MP ITERATE_CLOSED (ISPEC `r:C sring` MONOIDAL_SRING_ADD)))) THEN
  SIMP_TAC[IN_ELIM_THM]);;

let SRING_SUM_RESTRICT = prove
 (`!s (f:K->A). sring_sum r {a | a IN s /\ f a IN sring_carrier r} f =
   sring_sum r s f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sring_sum] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC[]);;

let SRING_SUM_SUPPORT = prove
 (`!s (f:K->A).
        sring_sum r {a | a IN s /\ ~(f a = sring_0 r)} f = sring_sum r s f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sring_sum] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ITERATE_SUPPORT] THEN
  REWRITE_TAC[support; NEUTRAL_SRING_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC[]);;

let SRING_SUM_CLAUSES = prove
 (`(!r f:K->A. sring_sum r {} f = sring_0 r) /\
   (!r x (f:K->A) s.
          FINITE s
          ==> sring_sum r (x INSERT s) f =
              (if f(x) IN sring_carrier r ==> x IN s
               then sring_sum r s f else sring_add r (f x) (sring_sum r s f)))`,
  REWRITE_TAC[sring_sum; SET_RULE `{x | x IN {} /\ (P:A->bool) x} = {}`;
    INSERT_RESTRICT] THEN
  REPEAT STRIP_TAC THEN TRY COND_CASES_TAC THEN
  ASM_SIMP_TAC[ITERATE_CLAUSES; MONOIDAL_SRING_ADD;
               FINITE_RESTRICT] THEN
  ASM_REWRITE_TAC[NEUTRAL_SRING_ADD; GSYM sring_sum; IN_ELIM_THM; SRING_SUM]);;

let SRING_SUM_SING = prove
 (`!r (f:K->A) a.
        sring_sum r {a} f = if f a IN sring_carrier r then f a else sring_0 r`,
  SIMP_TAC[SRING_SUM_CLAUSES; FINITE_EMPTY; NOT_IN_EMPTY; COND_SWAP] THEN
  MESON_TAC[SRING_ADD_RZERO]);;

let SRING_SUM_CLOSED = prove
 (`!r P (f:K->A) s.
        P(sring_0 r) /\
        (!x y. x IN sring_carrier r /\ y IN sring_carrier r /\ P x /\ P y
               ==> P(sring_add r x y)) /\
        (!a. a IN s ==> P(f a))
        ==> P(sring_sum r s f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sring_sum] THEN
  MP_TAC(ISPECL
   [`\x:A. x IN sring_carrier r /\ P x`;
    `f:K->A`; `{a | a IN s /\ (f:K->A) a IN sring_carrier r}`]
   (MATCH_MP (REWRITE_RULE[RIGHT_IMP_FORALL_THM] ITERATE_CLOSED)
             (ISPEC `r:C sring` MONOIDAL_SRING_ADD))) THEN
  ASM_SIMP_TAC[NEUTRAL_SRING_ADD; SRING_0; SRING_ADD; IN_ELIM_THM]);;

let SRING_SUM_EQ_0 = prove
 (`!r (f:K->A) s.
        (!a. a IN s /\ f a IN sring_carrier r ==> f a = sring_0 r)
        ==> sring_sum r s f = sring_0 r`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM SRING_SUM_RESTRICT] THEN
  ONCE_REWRITE_TAC[GSYM SRING_SUM_SUPPORT] THEN
  MATCH_MP_TAC(SMT[SRING_SUM_CLAUSES]
   `(s:A->bool) = {} ==> sring_sum (r:B sring) s f = sring_0 r`) THEN
  ASM SET_TAC[]);;

let SRING_SUM_0 = prove
 (`!r s. sring_sum r s (\i:K. sring_0 r):A = sring_0 r`,
  SIMP_TAC[SRING_SUM_EQ_0]);;

let SRING_SUM_NEG = prove
 (`!r (f:K->A) s.
        FINITE s /\
        (!a. a IN s ==> f a IN sring_carrier r)
        ==> sring_sum r s (\x. sring_neg r (f x)) =
            sring_neg r (sring_sum r s f)`,
  REPLICATE_TAC 2 GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[SRING_SUM_CLAUSES; FORALL_IN_INSERT; SRING_NEG; SRING_NEG_ADD;
    SRING_SUM; SRING_NEG_0]);;

let SRING_SUM_ADD = prove
 (`!r (f:K->A) (g:K->A) s.
        FINITE s /\
        (!a. a IN s ==> f a IN sring_carrier r /\ g a IN sring_carrier r)
        ==> sring_sum r s (\x. sring_add r (f x) (g x)) =
            sring_add r (sring_sum r s f) (sring_sum r s g)`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[SRING_SUM_CLAUSES; FORALL_IN_INSERT; SRING_ADD; SRING_ADD_AC;
    SRING_SUM; SRING_ADD_LZERO; SRING_0]);;

let SRING_SUM_EQ = prove
 (`!r (f:K->A) g s.
        (!a. a IN s ==> f a = g a) ==> sring_sum r s f = sring_sum r s g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sring_sum] THEN
  SUBGOAL_THEN
   `{a | a IN s /\ (g:K->A) a IN sring_carrier r} =
    {a | a IN s /\ (f:K->A) a IN sring_carrier r}`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(MATCH_MP ITERATE_EQ (ISPEC `r:C sring` MONOIDAL_SRING_ADD)) THEN
  ASM SET_TAC[]);;

let SRING_SUM_DELTA = prove
 (`!r s (i:K) (a:A).
        sring_sum r s (\j. if j = i then a else sring_0 r) =
        if i IN s /\ a IN sring_carrier r then a else sring_0 r`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM SRING_SUM_SUPPORT] THEN
  ONCE_REWRITE_TAC[GSYM SRING_SUM_RESTRICT] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [COND_RAND] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [COND_RATOR] THEN
  REWRITE_TAC[SRING_0; NOT_IMP; TAUT `(if p then q else T) <=> p ==> q`] THEN
  ASM_CASES_TAC `(i:K) IN s` THEN ASM_SIMP_TAC[SRING_SUM_CLAUSES; SET_RULE
   `~(i IN s) ==> {j | (j IN s /\ j = i /\ P j) /\ (Q:A->bool) j} = {}`] THEN
  ASM_CASES_TAC `a:A = sring_0 r` THEN
  ASM_REWRITE_TAC[COND_ID; EMPTY_GSPEC; SRING_SUM_CLAUSES] THEN
  ASM_CASES_TAC `(a:A) IN sring_carrier r` THEN
  ASM_SIMP_TAC[TAUT `~((p /\ q) /\ ~q)`; EMPTY_GSPEC; SRING_SUM_CLAUSES;
    SET_RULE `i IN (s:A->bool) ==> {j | j IN s /\ j = i} = {i}`;
    SRING_SUM_SING]);;

let SRING_SUM_LMUL = prove
 (`!r (f:K->A) c s.
        c IN sring_carrier r /\
        FINITE s /\
        (!a. a IN s ==> f a IN sring_carrier r)
        ==> sring_sum r s (\x. sring_mul r c (f x)) =
            sring_mul r c (sring_sum r s f)`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[SRING_SUM_CLAUSES; FORALL_IN_INSERT; SRING_MUL;
               SRING_ADD_LDISTRIB; SRING_MUL_RZERO; SRING_SUM]);;

let SRING_SUM_RMUL = prove
 (`!r (f:K->A) c s.
        c IN sring_carrier r /\
        FINITE s /\
        (!a. a IN s ==> f a IN sring_carrier r)
        ==> sring_sum r s (\x. sring_mul r (f x) c) =
            sring_mul r (sring_sum r s f) c`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[SRING_SUM_CLAUSES; FORALL_IN_INSERT; SRING_MUL;
               SRING_ADD_RDISTRIB; SRING_MUL_LZERO; SRING_SUM]);;

let SRING_SUM_SWAP = prove
 (`!r (f:K->L->A) s t.
        FINITE s /\ FINITE t /\
        (!i j. i IN s /\ j IN t ==> f i j IN sring_carrier r)
        ==> sring_sum r s (\i. sring_sum r t (f i)) =
            sring_sum r t (\j. sring_sum r s (\i. f i j))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[FORALL_IN_INSERT; SRING_SUM_CLAUSES; SRING_SUM; SRING_SUM_0;
               GSYM SRING_SUM_ADD] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SRING_SUM_EQ THEN ASM_SIMP_TAC[]);;

let SRING_SUM_SUPERSET = prove
 (`!r (f:K->A) u v.
        u SUBSET v /\ (!x. x IN v /\ ~(x IN u) ==> f x = sring_0 r)
        ==> sring_sum r v f = sring_sum r u f`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM SRING_SUM_SUPPORT] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[]);;

let SRING_SUM_IMAGE = prove
 (`!r (f:K->L) (g:L->A) s.
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> sring_sum r (IMAGE f s) g = sring_sum r s (g o f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sring_sum] THEN
  W(MP_TAC o PART_MATCH (rand o rand)
   (MATCH_MP ITERATE_IMAGE(ISPEC `r:C sring` MONOIDAL_SRING_ADD)) o
    rand o snd) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[o_THM] THEN ASM SET_TAC[]);;

let th = prove
 (`!r (f:K->A) g s.
    (!a. a IN s ==> f a = g a) ==> sring_sum r s (\i. f i) = sring_sum r s g`,
  REWRITE_TAC[ETA_AX; SRING_SUM_EQ]) in
extend_basic_congs [SPEC_ALL th];;

(* ------------------------------------------------------------------------- *)
(* Units and their two-sided inverses.                                       *)
(* ------------------------------------------------------------------------- *)

let sring_unit = new_definition
 `sring_unit r (a:A) <=>
        a IN sring_carrier r /\
        ?x. x IN sring_carrier r /\
            sring_mul r a x = sring_1 r /\ sring_mul r x a = sring_1 r`;;
let sring_inv = new_definition
 `sring_inv r (a:A) =
        if sring_unit r a
        then @x. x IN sring_carrier r /\
                 sring_mul r a x = sring_1 r /\ sring_mul r x a = sring_1 r
        else sring_0 r`;;

let SRING_INV,SRING_MUL_RINV = (CONJ_PAIR o prove)
 (`(!r a:A. a IN sring_carrier r ==> (sring_inv r a) IN sring_carrier r) /\
   (!r a:A. sring_unit r a ==> sring_mul r a (sring_inv r a) = sring_1 r)`,
  REWRITE_TAC[AND_FORALL_THM] THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `sring_unit r (a:A)` THEN ASM_REWRITE_TAC[sring_inv] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[sring_unit] THEN
  ASM_CASES_TAC `(a:A) IN sring_carrier r` THEN ASM_REWRITE_TAC[SRING_0] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN SIMP_TAC[]);;

let SRING_CLAUSES = prove
 (`(!(r:A sring). sring_0 r IN sring_carrier r) /\
   (!(r:A sring). sring_1 r IN sring_carrier r) /\
   (!(r:A sring) n. sring_of_num r n IN sring_carrier r) /\
   (!(r:A sring) x. x IN sring_carrier r ==> sring_neg r x IN
    sring_carrier r) /\
   (!(r:A sring) x. x IN sring_carrier r ==> sring_inv r x IN
    sring_carrier r) /\
   (!(r:A sring) x y.
        x IN sring_carrier r /\ y IN sring_carrier r
        ==> sring_add r x y IN sring_carrier r) /\
   (!(r:A sring) x y.
        x IN sring_carrier r /\ y IN sring_carrier r
        ==> sring_sub r x y IN sring_carrier r) /\
   (!(r:A sring) x y.
        x IN sring_carrier r /\ y IN sring_carrier r
        ==> sring_mul r x y IN sring_carrier r) /\
   (!(r:A sring) x n. x IN sring_carrier r
                     ==> sring_pow r x n IN sring_carrier r)`,
  REWRITE_TAC[SRING_0; SRING_1; SRING_OF_NUM; SRING_NEG; SRING_INV;
              SRING_ADD; SRING_SUB; SRING_MUL; SRING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Subsrings. We treat them as *sets* which seems to be a common             *)
(* convention.                                                               *)
(* ------------------------------------------------------------------------- *)

parse_as_infix ("subsring_of",(12,"right"));;

let subsring_of = new_definition
  `(s:A->bool) subsring_of (r:A sring) <=>
        s SUBSET sring_carrier r /\
        sring_0 r IN s /\
        sring_1 r IN s /\
        (!x. x IN s ==> sring_neg r x IN s) /\
        (!x y. x IN s /\ y IN s ==> sring_add r x y IN s) /\
        (!x y. x IN s /\ y IN s ==> sring_mul r x y IN s)`;;

(* ------------------------------------------------------------------------- *)
(* Rule and tactic methods of proving carrier membership by backchaining.    *)
(* The tactic also tries expanding ABBREV_TAC-style definitions and using    *)
(* existing assumptions.                                                     *)
(* ------------------------------------------------------------------------- *)


let SRING_CARRIER_RULE =
  let rule_0 = PART_MATCH I SRING_0
  and rule_1 = PART_MATCH I SRING_1
  and rule_n = PART_MATCH I SRING_OF_NUM
  and rule_z = PART_MATCH I SRING_OF_INT
  and rule_neg = PART_MATCH rand SRING_NEG
  and rule_inv = PART_MATCH rand SRING_INV
  and rule_pow = PART_MATCH rand SRING_POW
  and rule_add = PART_MATCH rand SRING_ADD
  and rule_sub = PART_MATCH rand SRING_SUB
  and rule_mul = PART_MATCH rand SRING_MUL in
  fun asm ->
    let rule_nullary tm =
      try find (fun a -> concl a = tm) asm
      with Failure _ -> try
          rule_0 tm
      with Failure _ -> try
          rule_1 tm
      with Failure _ -> try
          rule_n tm
      with Failure _ ->
          rule_z tm
    and rule_unary tm =
      try rule_neg tm
      with Failure _ -> try
          rule_inv tm
      with Failure _ ->
          rule_pow tm
    and rule_binary tm =
      try rule_add tm
      with Failure _ -> try
          rule_sub tm
      with Failure _ ->
          rule_mul tm in
    let rec rule tm =
     try rule_nullary tm
     with Failure _ -> try
         let th = rule_unary tm in
         MP th (rule(lhand(concl th)))
     with Failure _ -> try
         let th = rule_binary tm in
         MP th (CONJ (rule(lhand(lhand(concl th))))
                     (rule(rand(lhand(concl th)))))
     with Failure _ ->
         ASSUME tm in
    fun tm ->
      match tm with
        Comb(Comb(Const("IN",_),t),Comb(Const("sring_carrier",_),r)) -> rule tm
    | _ -> failwith "SRING_CARRIER_RULE";;

let SRING_CARRIER_TAC =
  let tac_0 = MATCH_ACCEPT_TAC SRING_0
  and tac_1 = MATCH_ACCEPT_TAC SRING_1
  and tac_n = MATCH_ACCEPT_TAC SRING_OF_NUM
  and tac_z = MATCH_ACCEPT_TAC SRING_OF_INT
  and tac_neg = MATCH_MP_TAC SRING_NEG
  and tac_inv = MATCH_MP_TAC SRING_INV
  and tac_pow = MATCH_MP_TAC SRING_POW
  and tac_add = MATCH_MP_TAC SRING_ADD
  and tac_sub = MATCH_MP_TAC SRING_SUB
  and tac_mul = MATCH_MP_TAC SRING_MUL in
  let tac_nullary = tac_0 ORELSE tac_1 ORELSE tac_n ORELSE tac_z
  and tac_unary = tac_neg ORELSE tac_inv ORELSE tac_pow
  and tac_binary = tac_add ORELSE tac_sub ORELSE tac_mul in
  let base_tac =
    FIRST_ASSUM ACCEPT_TAC ORELSE
    tac_nullary ORELSE tac_unary ORELSE (tac_binary THEN CONJ_TAC)
  and checker =
   can (term_match [] `(x:A) IN sring_carrier r`) in
  W(fun (asl,w) -> if checker w then ALL_TAC else NO_TAC) THEN
  REPEAT(base_tac ORELSE
         (FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
          base_tac));;

(* ------------------------------------------------------------------------- *)
(* The infix status of the relation of isomorphism.                          *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("isomorphic_sring",(12, "right"));;

(* ------------------------------------------------------------------------- *)
(* Centralizers and the center.                                              *)
(* ------------------------------------------------------------------------- *)

let sring_centralizer = new_definition
 `sring_centralizer r (s:A->bool) =
        {x | x IN sring_carrier r /\
             !y. y IN s ==> sring_mul r x y = sring_mul r y x}`;;

let sring_center = new_definition
 `sring_center (r:A sring) = sring_centralizer r (sring_carrier r)`;;

let IN_SRING_CENTRALIZER = prove
 (`!r s x:A.
        x IN sring_centralizer r s <=>
        x IN sring_carrier r /\
        !y. y IN s ==> sring_mul r x y = sring_mul r y x`,
  REWRITE_TAC[sring_centralizer; IN_ELIM_THM]);;

let IN_SRING_CENTER = prove
 (`!r x:A.
        x IN sring_center r <=>
        x IN sring_carrier r /\
        !y. y IN sring_carrier r ==> sring_mul r x y = sring_mul r y x`,
  REWRITE_TAC[sring_center; IN_SRING_CENTRALIZER]);;

let SRING_CENTRALIZER_SUBSET_CARRIER = prove
 (`!r s:A->bool. sring_centralizer r s SUBSET sring_carrier r`,
  SIMP_TAC[SUBSET; IN_SRING_CENTRALIZER]);;

let SRING_CENTER_SUBSET_CARRIER = prove
 (`!r:A sring. sring_center r SUBSET sring_carrier r`,
  REWRITE_TAC[sring_center; SRING_CENTRALIZER_SUBSET_CARRIER]);;

let SUBSRING_SRING_CENTRALIZER = prove
 (`!r s:A->bool.
        s SUBSET sring_carrier r ==> (sring_centralizer r s) subsring_of r`,
  REWRITE_TAC[subsring_of; SRING_CENTRALIZER_SUBSET_CARRIER;
    IN_SRING_CENTRALIZER; SUBSET] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SRING_0; SRING_1; SRING_NEG; SRING_ADD; SRING_MUL;
    SRING_MUL_LZERO; SRING_MUL_RZERO; SRING_MUL_LID; SRING_MUL_RID;
    SRING_MUL_LNEG; SRING_MUL_RNEG; SRING_ADD_LDISTRIB; SRING_ADD_RDISTRIB;
    GSYM SRING_MUL_ASSOC] THEN ASM_SIMP_TAC[SRING_MUL_ASSOC]);;

let SUBSRING_SRING_CENTER = prove
 (`!r:A sring. (sring_center r) subsring_of r`,
  SIMP_TAC[sring_center; SUBSRING_SRING_CENTRALIZER; SUBSET_REFL]);;
