(* ========================================================================= *)
(* The depth calculus for radial probes (ch. 14 of the ERH paper) as an      *)
(* algebra model: an algebra over Z/q in which genuine signals are           *)
(* interpreted, with the predicate has x f (x has depth at least f) and its  *)
(* rules, all lower bounds for depth.                                        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Signals. The labels are a label set Es:E->bool (in the files that use  *)
(*    this one a set of idx, the carrier of a view); the ring of the signals *)
(*    is the constant rh_probes_signal_ring q Es =                           *)
(*    product_ring Es (\e. integer_mod_ring q), whose elements are the       *)
(*    functions E->int with values residues on Es, EXTENSIONAL on Es (Z/q    *)
(*    is integer_mod_ring q, the integers for q = 0).                        *)
(*  - A depth model is the data (r, iota, has) with the POLYMORPHIC          *)
(*    predicate                                                              *)
(*      rh_probes_depth q Es (r:A ring) iota has                             *)
(*    where r is a ring on any type A (a carrier set, so that different      *)
(*    models may live on one type), iota:(E->int)->A is the interpretation   *)
(*    and has:A->(real^2->real)->bool. Its conjuncts: nontrivial (ring_1 r   *)
(*    is not ring_0 r); the structure of an algebra over Z/q exists          *)
(*    (ring_of_num r q = ring_0 r: the algebra structure is then unique,     *)
(*    the action of c being multiplication by ring_of_int r c); iota is a    *)
(*    ring homomorphism from the signal ring (this makes it a homomorphism   *)
(*    of algebras over Z/q); then the rules zero, bottom, mono, sup, add,    *)
(*    smul, mul, pow, split in order, stated for elements of the carrier of  *)
(*    r (and for signals in the carrier of the signal ring in split). The    *)
(*    power x^(q^j) is ring_pow r x (q EXP j); the split witness y is in     *)
(*    the carrier.                                                           *)
(*  - A statement over all depth models is a theorem polymorphic in A, with  *)
(*    the variables r, iota, has.                                            *)
(*  - RH_PROBES_DEPTH_CHAR: for q prime the ring r has characteristic q.     *)
(*  - Finite sums are ring_sum over a FINITE set of any type.                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_pl_basic.ml";;
needs "Library/ringtheory.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The ring of signals and depth models.                                     *)
(* ------------------------------------------------------------------------- *)

let rh_probes_signal_ring = new_definition
 `rh_probes_signal_ring (q:num) (Es:E->bool) =
    product_ring Es (\e:E. integer_mod_ring q)`;;

let rh_probes_depth = new_definition
 `rh_probes_depth (q:num) (Es:E->bool) (r:A ring) (iota:(E->int)->A)
                  (has:A->(real^2->real)->bool) <=>
    ~(ring_1 r = ring_0 r) /\
    ring_of_num r q = ring_0 r /\
    ring_homomorphism (rh_probes_signal_ring q Es,r) iota /\
    (!f. has (ring_0 r) f) /\
    (!x. x IN ring_carrier r ==> has x (\P. &0)) /\
    (!x f g. x IN ring_carrier r /\ has x f /\ (!P. g P <= f P)
             ==> has x g) /\
    (!x f g. x IN ring_carrier r /\ has x f /\ has x g
             ==> has x (\P. max (f P) (g P))) /\
    (!x y f g. x IN ring_carrier r /\ y IN ring_carrier r /\
               has x f /\ has y g
               ==> has (ring_add r x y) (\P. min (f P) (g P))) /\
    (!x f c. x IN ring_carrier r /\ has x f /\
             c IN ring_carrier (integer_mod_ring q)
             ==> has (ring_mul r (ring_of_int r c) x) f) /\
    (!x y f g h. x IN ring_carrier r /\ y IN ring_carrier r /\
                 has x f /\ has y g /\ (!U V. h (U + V) <= f U + g V)
                 ==> has (ring_mul r x y) h) /\
    (!x f j. x IN ring_carrier r /\ has x f
             ==> has (ring_pow r x (q EXP j))
                     (\P. &q pow j * f (inv(&q pow j) % P))) /\
    (!x f (g:pl) (h:pl).
        x IN ring_carrier (rh_probes_signal_ring q Es) /\ has (iota x) f /\
        (!P. min (rh_pl_fun g P) (rh_pl_fun h P) <= &0)
        ==> ?y. y IN ring_carrier r /\
                has y (\P. f P + rh_pl_fun g P) /\
                has (ring_sub r (iota x) y) (\P. f P + rh_pl_fun h P))`;;

let RH_PROBES_DEPTH_CHAR = prove
 (`!q (Es:E->bool) (r:A ring) iota has.
        rh_probes_depth q Es r iota has /\ prime q ==> ring_char r = q`,
  ASM_SMT_TAC[rh_probes_depth; RING_OF_NUM_EQ_0; prime; RING_CHAR_EQ_1;
    TRIVIAL_RING_10]);;

(* ------------------------------------------------------------------------- *)
(* The rules as theorems.                                                    *)
(* ------------------------------------------------------------------------- *)

let RH_PROBES_DEPTH_HAS_MONO = prove
 (`!q (Es:E->bool) (r:A ring) iota has x f g.
        rh_probes_depth q Es r iota has /\ x IN ring_carrier r /\
        has x f /\ (!P. g P <= f P)
        ==> has x g`,
  ASM_SMT_TAC[rh_probes_depth]);;

let RH_PROBES_DEPTH_HAS_SUP = prove
 (`!q (Es:E->bool) (r:A ring) iota has x f g.
        rh_probes_depth q Es r iota has /\ x IN ring_carrier r /\
        has x f /\ has x g
        ==> has x (\P. max (f P) (g P))`,
  ASM_SMT_TAC[rh_probes_depth]);;

let RH_PROBES_DEPTH_HAS_NONNEG = prove
 (`!q (Es:E->bool) (r:A ring) iota has x f.
        rh_probes_depth q Es r iota has /\ x IN ring_carrier r /\ has x f
        ==> has x (\P. max (f P) (&0))`,
  ASM_SIMP_TAC[rh_probes_depth]);;

let RH_PROBES_DEPTH_HAS_ADD = prove
 (`!q (Es:E->bool) (r:A ring) iota has x y f g.
        rh_probes_depth q Es r iota has /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ has x f /\ has y g
        ==> has (ring_add r x y) (\P. min (f P) (g P))`,
  REWRITE_TAC[rh_probes_depth] THEN MESON_TAC[]);;

let RH_PROBES_DEPTH_HAS_ADD_SAME = prove
 (`!q (Es:E->bool) (r:A ring) iota has x y f.
        rh_probes_depth q Es r iota has /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ has x f /\ has y f
        ==> has (ring_add r x y) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `Es:E->bool`; `r:A ring`; `iota:(E->int)->A`;
                 `has:A->(real^2->real)->bool`; `x:A`; `y:A`;
                 `f:real^2->real`; `f:real^2->real`] RH_PROBES_DEPTH_HAS_ADD) THEN
  ASM_REWRITE_TAC[REAL_ARITH `min a a:real = a`; ETA_AX]);;

let RH_PROBES_DEPTH_HAS_SMUL = prove
 (`!q (Es:E->bool) (r:A ring) iota has x f c.
        rh_probes_depth q Es r iota has /\ x IN ring_carrier r /\ has x f /\
        c IN ring_carrier (integer_mod_ring q)
        ==> has (ring_mul r (ring_of_int r c) x) f`,
  ASM_SMT_TAC[rh_probes_depth]);;

let RH_PROBES_DEPTH_HAS_NEG = prove
 (`!q (Es:E->bool) (r:A ring) iota has x f.
        rh_probes_depth q Es r iota has /\ x IN ring_carrier r /\ has x f
        ==> has (ring_neg r x) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `Es:E->bool`; `r:A ring`; `iota:(E->int)->A`;
                 `has:A->(real^2->real)->bool`; `x:A`; `f:real^2->real`;
                 `(--(&1)) rem &q`] RH_PROBES_DEPTH_HAS_SMUL) THEN
  ASM_SMT_TAC[INTEGER_MOD_RING_CARRIER_REM; rh_probes_depth;
    RING_OF_INT_REM_CHAR_DIVIDES; RING_OF_NUM_EQ_0; RING_OF_INT_NEG;
    RING_OF_INT_1; RING_MUL_LNEG; RING_1; RING_MUL_LID]);;

let RH_PROBES_DEPTH_HAS_SUB = prove
 (`!q (Es:E->bool) (r:A ring) iota has x y f g.
        rh_probes_depth q Es r iota has /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ has x f /\ has y g
        ==> has (ring_sub r x y) (\P. min (f P) (g P))`,
  ASM_SMT_TAC[ring_sub; RH_PROBES_DEPTH_HAS_ADD; RING_NEG;
    RH_PROBES_DEPTH_HAS_NEG]);;

let RH_PROBES_DEPTH_HAS_SUB_SAME = prove
 (`!q (Es:E->bool) (r:A ring) iota has x y f.
        rh_probes_depth q Es r iota has /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ has x f /\ has y f
        ==> has (ring_sub r x y) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `Es:E->bool`; `r:A ring`; `iota:(E->int)->A`;
                 `has:A->(real^2->real)->bool`; `x:A`; `y:A`;
                 `f:real^2->real`; `f:real^2->real`] RH_PROBES_DEPTH_HAS_SUB) THEN
  ASM_REWRITE_TAC[REAL_ARITH `min a a:real = a`; ETA_AX]);;

let RH_PROBES_DEPTH_HAS_MUL = prove
 (`!q (Es:E->bool) (r:A ring) iota has x y f g h.
        rh_probes_depth q Es r iota has /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ has x f /\ has y g /\
        (!U V. h (U + V) <= f U + g V)
        ==> has (ring_mul r x y) h`,
  REWRITE_TAC[rh_probes_depth] THEN MESON_TAC[]);;

let RH_PROBES_DEPTH_HAS_POW = prove
 (`!q (Es:E->bool) (r:A ring) iota has x f j.
        rh_probes_depth q Es r iota has /\ x IN ring_carrier r /\ has x f
        ==> has (ring_pow r x (q EXP j))
                (\P. &q pow j * f (inv(&q pow j) % P))`,
  ASM_SMT_TAC[rh_probes_depth]);;

(* ------------------------------------------------------------------------- *)
(* Finite sums and finite covers.                                            *)
(* ------------------------------------------------------------------------- *)

let RH_PROBES_DEPTH_SUM = prove
 (`!q (Es:E->bool) (r:A ring) iota has (s:I->bool) x f.
        rh_probes_depth q Es r iota has /\ FINITE s /\
        (!a. a IN s ==> x a IN ring_carrier r /\ has (x a) f)
        ==> has (ring_sum r s x) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[rh_probes_depth]) THEN
    ASM_REWRITE_TAC[RING_SUM_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `t:I->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SMT_TAC[RING_SUM_CLAUSES;
    RH_PROBES_DEPTH_HAS_ADD_SAME; RING_SUM]);;

let RH_PROBES_DEPTH_COVER_FINSET = prove
 (`!q (Es:E->bool) (r:A ring) iota has (s:I->bool) x g f.
        rh_probes_depth q Es r iota has /\ x IN ring_carrier r /\
        FINITE s /\ (!a. a IN s ==> has x (g a)) /\
        (!P. &0 < f P ==> ?a. a IN s /\ f P <= g a P)
        ==> has x f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?h. has (x:A) h /\ (!P:real^2. &0 <= h P) /\
        (!a P. a IN (s:I->bool) ==> (g:I->real^2->real) a P <= h P)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `!a:I. a IN s ==> has (x:A) ((g:I->real^2->real) a)` THEN
    UNDISCH_TAC `FINITE(s:I->bool)` THEN SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [ASM_SMT_TAC[rh_probes_depth];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`b:I`; `t:I->bool`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SMT_TAC[RH_PROBES_DEPTH_HAS_SUP];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_PROBES_DEPTH_HAS_MONO]);;
