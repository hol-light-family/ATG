(* ========================================================================= *)
(* Legs: finitely generated modules of observations X -> K over the integers *)
(* of a price model, containing the constant 1; their monoid structure       *)
(* (juxtaposition = product of modules), pullback, generating families, and  *)
(* the tap leg.                                                              *)
(*                                                                           *)
(*   beal_cone_leg L X M               M is a leg for L on X                 *)
(*   beal_cone_leg_span L X S          the span of S over the integers of L  *)
(*   beal_cone_leg_zero L X            the zero leg (the constants)          *)
(*   beal_cone_leg_add L X M N         the sum (the product of the modules)  *)
(*   beal_cone_leg_comap L Y M g       the pullback of M along g, g : Y -> X *)
(*   beal_cone_leg_gen L X M J f       f, indexed by J, generates M          *)
(*   beal_cone_leg_tap L X v           the tap leg of v                      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A leg is a set M of functions idx -> A. Only the values on the          *)
(*   assignment set X matter, and M is saturated: it contains every function *)
(*   that agrees on X with one of its members. So equality of legs is        *)
(*   equality of sets, the order of legs is M SUBSET N (no constant), and    *)
(*   membership of a function given by a lambda term needs no restriction to *)
(*   X. The typing of the observations (values in the carrier on X),         *)
(*   saturation, the module laws, the constant one and finite generation are *)
(*   the conjuncts of beal_cone_leg.                                         *)
(* - Spans are defined inductively (beal_cone_leg_spans), saturation         *)
(*   included; the sum of two legs is the span of the pointwise products.    *)
(* - Index sets of generating families are sets J of any HOL type B.         *)
(* - Zero and sum are the constants beal_cone_leg_zero, beal_cone_leg_add,   *)
(*   with the monoid laws as theorems, for valid legs.                       *)
(* - The pullback is defined directly by its members                         *)
(*   (BEAL_CONE_LEG_MEM_COMAP).                                              *)
(* Inputs: Beal/beal_prelude.ml; Beal/beal_cone_price_model.ml.              *)
(* The bound n of the generating family in the last conjunct of              *)
(* beal_cone_leg and in BEAL_CONE_LEG_EXISTS_GEN is typed (n:num): the file  *)
(* has real priority, so an untyped n and the index i would be real numbers, *)
(* and the conjunct would not say that the leg is finitely generated.        *)
(* In a set abstraction {t | p} every variable free in both t and p is       *)
(* bound: where a parameter (L, v) occurs on both sides, the proofs write    *)
(* the bound variables out, {t | f,g | p}.                                   *)
(* Lemmas on spans, all with the prefix BEAL_CONE_LEG_SPANS_:                *)
(*   _SUBSET_SPAN, _SUBSET_SELF, _MONO, _AGREE   the span is a closure       *)
(*                    operator and respects agreement on X                   *)
(*   _TYPED           the span of typed observations is typed                *)
(*   _MUL             add (span S) (span S') = span of the products          *)
(*   _COMAP, _COMAP_GEN   the pullback of a span                             *)
(*   _ONE             the span of the constant one is the zero leg           *)
(*   _ADD_SYM         commutativity of add for typed sets                    *)
(*   _ENUM            a finite set as a family indexed by {i | i < n}        *)
(*   _FINITE_LEG      the span of a finite typed set containing one is a leg *)
(*   _LEG_FINITE      a leg is the span of a finite subset                   *)
(*   _LEG, _LEG_SUBSET    a leg is its own span; a span inside a leg         *)
(*   _LEG_CLAUSES, _LEG_TYPED, _LEG_CONGR, _LEG_SMUL, _LEG_ONE   the         *)
(*                    conjuncts of beal_cone_leg                             *)
(* BEAL_CONE_LEG_TAP stands below BEAL_CONE_LEG_GEN_TAP_RANGE, which its     *)
(* proof uses.                                                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 60 of the 66 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_price_model.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The type of a leg: a set of observations.                                 *)
new_type_abbrev("beal_leg",`:(idx->A)->bool`);;

(* ------------------------------------------------------------------------- *)
(* Spans over the integers of the price model, as functions on X.            *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_LEG_SPANS_RULES,BEAL_CONE_LEG_SPANS_INDUCT,
    BEAL_CONE_LEG_SPANS_CASES = new_inductive_definition
 `(!f g. f IN S /\ (!x. x IN X ==> g x = f x)
         ==> beal_cone_leg_spans
               (L:beal_pm)
               (X:idx->bool) (S:(idx->A)->bool) g) /\
  (!g. (!x. x IN X ==> g x = ring_0 (beal_cone_pm_ring L))
       ==> beal_cone_leg_spans L X S g) /\
  (!f g h. beal_cone_leg_spans L X S f /\ beal_cone_leg_spans L X S g /\
           (!x. x IN X ==> h x = ring_add (beal_cone_pm_ring L) (f x) (g x))
           ==> beal_cone_leg_spans L X S h) /\
  (!a f h. a IN beal_cone_pm_int L /\ beal_cone_leg_spans L X S f /\
           (!x. x IN X ==> h x = ring_mul (beal_cone_pm_ring L) a (f x))
           ==> beal_cone_leg_spans L X S h)`;;

let beal_cone_leg_span = new_definition
 `beal_cone_leg_span
    (L:beal_pm)
    (X:idx->bool) (S:(idx->A)->bool) = {g | beal_cone_leg_spans L X S g}`;;

let [BEAL_CONE_LEG_SPANS_BASE; BEAL_CONE_LEG_SPANS_ZERO;
     BEAL_CONE_LEG_SPANS_ADD; BEAL_CONE_LEG_SPANS_SMUL] =
  map GEN_ALL (CONJUNCTS(SPEC_ALL BEAL_CONE_LEG_SPANS_RULES));;

(* Spans are saturated *)
let BEAL_CONE_LEG_SPANS_CONGR = prove
 (`!(L:beal_pm) X S g h.
        beal_cone_leg_spans L X S g /\ (!x. x IN X ==> h x = g x)
        ==> beal_cone_leg_spans L X S h`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  ONCE_REWRITE_TAC[BEAL_CONE_LEG_SPANS_CASES] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Legs.                                                                     *)
(* ------------------------------------------------------------------------- *)

let beal_cone_leg = new_definition
 `beal_cone_leg
    (L:beal_pm)
    (X:idx->bool) (M:beal_leg) <=>
    (!f x. f IN M /\ x IN X ==> f x IN ring_carrier (beal_cone_pm_ring L)) /\
    (!f g. f IN M /\ (!x. x IN X ==> g x = f x) ==> g IN M) /\
    (!f g. f IN M /\ g IN M
           ==> (\x. ring_add (beal_cone_pm_ring L) (f x) (g x)) IN M) /\
    (!a f. a IN beal_cone_pm_int L /\ f IN M
           ==> (\x. ring_mul (beal_cone_pm_ring L) a (f x)) IN M) /\
    (\x. ring_1 (beal_cone_pm_ring L)) IN M /\
    (?(n:num) F. (!i. i < n ==> F i IN M) /\
           M = beal_cone_leg_span L X {F i | i < n})`;;

(* The zero leg: the module 1 of the constants in beal_cone_pm_int L *)
let beal_cone_leg_zero = new_definition
 `beal_cone_leg_zero
    (L:beal_pm)
    (X:idx->bool) =
    {f | ?c. c IN beal_cone_pm_int L /\ !x. x IN X ==> f x = c}`;;

(* The sum of legs: the product of the modules *)
let beal_cone_leg_add = new_definition
 `beal_cone_leg_add
    (L:beal_pm)
    (X:idx->bool) (M:beal_leg) (N:beal_leg) =
    beal_cone_leg_span L X
      {(\x. ring_mul (beal_cone_pm_ring L) (f x) (g x)) | f IN M /\ g IN N}`;;

(* The pullback of a leg *)
let beal_cone_leg_comap = new_definition
 `beal_cone_leg_comap
    (L:beal_pm)
    (Y:idx->bool) (M:beal_leg) (g:idx->idx) =
    {h | ?u. u IN M /\ !y. y IN Y ==> h y = u (g y)}`;;

let beal_cone_leg_gen = new_definition
 `beal_cone_leg_gen
    (L:beal_pm)
    (X:idx->bool) (M:beal_leg) (J:B->bool) (f:B->idx->A) <=>
    beal_cone_leg_span L X {f i | i IN J} = M`;;

let beal_cone_leg_tap = new_definition
 `beal_cone_leg_tap
    (L:beal_pm)
    (X:idx->bool) (v:idx->B) =
    {f | (!x. x IN X ==> f x IN beal_cone_pm_int L) /\
         (!x y. x IN X /\ y IN X /\ v x = v y ==> f x = f y)}`;;

(* ------------------------------------------------------------------------- *)
(* The calculus of spans and the conjuncts of beal_cone_leg (prefix          *)
(* BEAL_CONE_LEG_SPANS_).                                                    *)
(* ------------------------------------------------------------------------- *)

(* The span is a closure operator.                                           *)
let BEAL_CONE_LEG_SPANS_SUBSET_SPAN = prove
 (`!(L:beal_pm) X S S'.
        S SUBSET beal_cone_leg_span L X S'
        ==> beal_cone_leg_span L X S SUBSET beal_cone_leg_span L X S'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SUBSET; beal_cone_leg_span; IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_INDUCT THEN
  ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_CONGR; BEAL_CONE_LEG_SPANS_ZERO;
    BEAL_CONE_LEG_SPANS_ADD; BEAL_CONE_LEG_SPANS_SMUL]);;

let BEAL_CONE_LEG_SPANS_SUBSET_SELF = prove
 (`!(L:beal_pm) X S. S SUBSET beal_cone_leg_span L X S`,
  REWRITE_TAC[SUBSET; beal_cone_leg_span; IN_ELIM_THM] THEN
  ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_BASE]);;

let BEAL_CONE_LEG_SPANS_MONO = prove
 (`!(L:beal_pm) X S S'.
        S SUBSET S'
        ==> beal_cone_leg_span L X S SUBSET beal_cone_leg_span L X S'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_LEG_SPANS_SUBSET_SPAN THEN
  ASM_MESON_TAC[SUBSET_TRANS; BEAL_CONE_LEG_SPANS_SUBSET_SELF]);;

(* Generators that agree on X with generators of the other set (spans are    *)
(* saturated).                                                               *)
let BEAL_CONE_LEG_SPANS_AGREE = prove
 (`!(L:beal_pm) X S S'.
        (!f. f IN S ==> ?g. g IN S' /\ !x. x IN X ==> f x = g x)
        ==> beal_cone_leg_span L X S SUBSET beal_cone_leg_span L X S'`,
  ASM_SIMP_TAC[BEAL_CONE_LEG_SPANS_SUBSET_SPAN; SUBSET; beal_cone_leg_span;
    IN_ELIM_THM; BEAL_CONE_LEG_SPANS_BASE]);;

(* A leg is the span of itself (it is a span by its last conjunct; the proof *)
(* does not look at the index type of the generating family).                *)
let BEAL_CONE_LEG_SPANS_LEG = prove
 (`!(L:beal_pm) X M. beal_cone_leg L X M ==> beal_cone_leg_span L X M = M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_leg] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_SUBSET_SELF;
    BEAL_CONE_LEG_SPANS_SUBSET_SPAN]);;

(* The span of a subset of a leg lies in the leg *)
let BEAL_CONE_LEG_SPANS_LEG_SUBSET = prove
 (`!(L:beal_pm) X M S.
        beal_cone_leg L X M /\ S SUBSET M
        ==> beal_cone_leg_span L X S SUBSET M`,
  ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG; BEAL_CONE_LEG_SPANS_MONO]);;

(* The span of typed observations is typed *)
let BEAL_CONE_LEG_SPANS_TYPED = prove
 (`!(L:beal_pm) X S.
        (!f x. f IN S /\ x IN X
               ==> f x IN ring_carrier (beal_cone_pm_ring L))
        ==> !g x. g IN beal_cone_leg_span L X S /\ x IN X
                  ==> g x IN ring_carrier (beal_cone_pm_ring L)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_cone_leg_span; IN_ELIM_THM; IMP_CONJ;
              RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_INDUCT THEN
  ASM_SMT_TAC[BEAL_CONE_PM_MEM_INT; RING_0; RING_ADD; RING_MUL]);;

(* The sum of two spans (the product of the modules) is the span of the      *)
(* pointwise products of the generators. Only the typing of the generators   *)
(* is needed.                                                                *)
let BEAL_CONE_LEG_SPANS_MUL = prove
 (`!(L:beal_pm) X S S'.
        (!f x. f IN S /\ x IN X
               ==> f x IN ring_carrier (beal_cone_pm_ring L)) /\
        (!g x. g IN S' /\ x IN X
               ==> g x IN ring_carrier (beal_cone_pm_ring L))
        ==> beal_cone_leg_add L X (beal_cone_leg_span L X S)
                                  (beal_cone_leg_span L X S') =
            beal_cone_leg_span L X
              {(\x. ring_mul (beal_cone_pm_ring L) (f x) (g x)) |
               f IN S /\ g IN S'}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_cone_leg_add] THEN
  MP_TAC(GEN `a:A` (fst(EQ_IMP_RULE(SPEC_ALL BEAL_CONE_PM_MEM_INT)))) THEN
  DISCH_THEN(ASSUME_TAC o GEN `a:A` o MATCH_MP (TAUT
   `(p ==> q /\ r) ==> p ==> q`) o SPEC `a:A`) THEN
  ABBREV_TAC `k = beal_cone_pm_ring (L:beal_pm)` THEN
  ABBREV_TAC
   `P = {(\x:idx. ring_mul k ((f:idx->A) x) (g x)) | f IN S /\ g IN S'}` THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC BEAL_CONE_LEG_SPANS_MONO THEN EXPAND_TAC "P" THEN
    MP_TAC(SPEC_ALL BEAL_CONE_LEG_SPANS_SUBSET_SELF) THEN
    MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `S':(idx->A)->bool`]
      BEAL_CONE_LEG_SPANS_SUBSET_SELF) THEN
    SET_TAC[]] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_SUBSET_SPAN THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; beal_cone_leg_span; IN_ELIM_THM;
    IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  SUBGOAL_THEN
   `!f. beal_cone_leg_spans (L:beal_pm) X S f
        ==> (!x. x IN X ==> f x IN ring_carrier k) /\
            (!g0. g0 IN S'
                  ==> beal_cone_leg_spans L X P
                        (\x. ring_mul k (f x) ((g0:idx->A) x)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_LEG_SPANS_INDUCT THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`f0:idx->A`; `f:idx->A`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `g0:idx->A` THEN DISCH_TAC THEN
      MATCH_MP_TAC BEAL_CONE_LEG_SPANS_BASE THEN
      EXISTS_TAC `\x:idx. ring_mul k ((f0:idx->A) x) ((g0:idx->A) x)` THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "P" THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[RING_0; BEAL_CONE_LEG_SPANS_ZERO; RING_MUL_LZERO];
      ASM_SMT_TAC[RING_ADD; BEAL_CONE_LEG_SPANS_ADD; RING_ADD_RDISTRIB];
      ASM_SMT_TAC[RING_MUL; BEAL_CONE_LEG_SPANS_SMUL; RING_MUL_ASSOC]];
    ALL_TAC] THEN
  X_GEN_TAC `f:idx->A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:idx->A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. beal_cone_leg_spans (L:beal_pm) X S' g
        ==> (!x. x IN X ==> g x IN ring_carrier k) /\
            beal_cone_leg_spans L X P
              (\x. ring_mul k ((f:idx->A) x) (g x))`
   (fun th -> SIMP_TAC[th]) THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_INDUCT THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_CONGR];
    ASM_SMT_TAC[RING_0; BEAL_CONE_LEG_SPANS_ZERO; RING_MUL_RZERO];
    ASM_SMT_TAC[RING_ADD; BEAL_CONE_LEG_SPANS_ADD; RING_ADD_LDISTRIB];
    MAP_EVERY X_GEN_TAC [`a:A`; `g1:idx->A`; `h:idx->A`] THEN
    STRIP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_CONE_LEG_SPANS_SMUL THEN
    MAP_EVERY EXISTS_TAC
     [`a:A`; `\x:idx. ring_mul k ((f:idx->A) x) ((g1:idx->A) x)`] THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    RING_TAC THEN
    ASM_SIMP_TAC[]]);;

(* The pullback of a span is the span of the pullbacks of the generators.    *)
let BEAL_CONE_LEG_SPANS_COMAP = prove
 (`!(L:beal_pm) X Y S g.
        (!y. y IN Y ==> g y IN X)
        ==> beal_cone_leg_comap L Y (beal_cone_leg_span L X S) g =
            beal_cone_leg_span L Y {(\y. f (g y)) | f IN S}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; beal_cone_leg_comap; beal_cone_leg_span;
                IN_ELIM_THM; LEFT_IMP_EXISTS_THM; IMP_CONJ] THEN
    ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
    REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC BEAL_CONE_LEG_SPANS_INDUCT THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`f:idx->A`; `u:idx->A`] THEN STRIP_TAC THEN
      X_GEN_TAC `h:idx->A` THEN DISCH_TAC THEN
      MATCH_MP_TAC BEAL_CONE_LEG_SPANS_BASE THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_ZERO];
      MAP_EVERY X_GEN_TAC [`u1:idx->A`; `u2:idx->A`; `u:idx->A`] THEN
      STRIP_TAC THEN X_GEN_TAC `h:idx->A` THEN DISCH_TAC THEN
      MATCH_MP_TAC BEAL_CONE_LEG_SPANS_ADD THEN
      MAP_EVERY EXISTS_TAC
       [`\y:idx. (u1:idx->A) (g y)`; `\y:idx. (u2:idx->A) (g y)`] THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`a:A`; `u1:idx->A`; `u:idx->A`] THEN
      STRIP_TAC THEN X_GEN_TAC `h:idx->A` THEN DISCH_TAC THEN
      MATCH_MP_TAC BEAL_CONE_LEG_SPANS_SMUL THEN
      MAP_EVERY EXISTS_TAC [`a:A`; `\y:idx. (u1:idx->A) (g y)`] THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[SUBSET; beal_cone_leg_comap; beal_cone_leg_span;
                IN_ELIM_THM] THEN
    MATCH_MP_TAC BEAL_CONE_LEG_SPANS_INDUCT THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_BASE];
      X_GEN_TAC `h:idx->A` THEN DISCH_TAC THEN
      EXISTS_TAC `\x:idx. ring_0 (beal_cone_pm_ring (L:beal_pm))` THEN
      ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_ZERO];
      MAP_EVERY X_GEN_TAC [`h1:idx->A`; `h2:idx->A`; `h:idx->A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `u1:idx->A` STRIP_ASSUME_TAC) (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `u2:idx->A` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
      EXISTS_TAC
       `\x:idx. ring_add (beal_cone_pm_ring (L:beal_pm))
                         ((u1:idx->A) x) (u2 x)` THEN
      ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_ADD];
      MAP_EVERY X_GEN_TAC [`a:A`; `h1:idx->A`; `h:idx->A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `u1:idx->A` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
      EXISTS_TAC
       `\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm)) a
                         ((u1:idx->A) x)` THEN
      ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_SMUL]]]);;

(* The same for an indexed family of generators.                             *)
let BEAL_CONE_LEG_SPANS_COMAP_GEN = prove
 (`!(L:beal_pm) X Y (J:B->bool) f g.
        (!y. y IN Y ==> g y IN X)
        ==> beal_cone_leg_comap L Y
              (beal_cone_leg_span L X {f i | i IN J}) g =
            beal_cone_leg_span L Y {(\y. f i (g y)) | i IN J}`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_CONE_LEG_SPANS_COMAP] THEN
  AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

(* The conjuncts of beal_cone_leg, without the generating family.            *)
let BEAL_CONE_LEG_SPANS_LEG_CLAUSES = prove
 (`!(L:beal_pm) X M.
        beal_cone_leg L X M
        ==> (!f x. f IN M /\ x IN X
                   ==> f x IN ring_carrier (beal_cone_pm_ring L)) /\
            (!f g. f IN M /\ (!x. x IN X ==> g x = f x) ==> g IN M) /\
            (!f g. f IN M /\ g IN M
                   ==> (\x. ring_add (beal_cone_pm_ring L) (f x) (g x))
                       IN M) /\
            (!a f. a IN beal_cone_pm_int L /\ f IN M
                   ==> (\x. ring_mul (beal_cone_pm_ring L) a (f x)) IN M) /\
            (\x. ring_1 (beal_cone_pm_ring L)) IN M /\
            beal_cone_leg_span L X M = M`,
  ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG; beal_cone_leg]);;

(* The span of the constant one is the zero leg.                             *)
let BEAL_CONE_LEG_SPANS_ONE = prove
 (`!(L:beal_pm) X.
        beal_cone_price_model L
        ==> beal_cone_leg_span L X {(\x. ring_1 (beal_cone_pm_ring L))} =
            beal_cone_leg_zero L X`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
    MATCH_MP BEAL_CONE_PM_INT_SUBRING) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  REWRITE_TAC[SUBSET; beal_cone_leg_span; beal_cone_leg_zero;
              IN_ELIM_THM] THENL
   [MATCH_MP_TAC BEAL_CONE_LEG_SPANS_INDUCT THEN REWRITE_TAC[IN_SING] THEN
    REPEAT CONJ_TAC THEN ASM_SMT_TAC[];
    X_GEN_TAC `f:idx->A` THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC BEAL_CONE_LEG_SPANS_SMUL THEN
    MAP_EVERY EXISTS_TAC
     [`c:A`; `\x:idx. ring_1 (beal_cone_pm_ring (L:beal_pm))`] THEN
    ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_BASE; IN_SING; RING_MUL_RID]]);;

(* Commutativity needs the typing only.                                      *)
let BEAL_CONE_LEG_SPANS_ADD_SYM = prove
 (`!(L:beal_pm) X M N.
        (!f x. f IN M /\ x IN X
               ==> f x IN ring_carrier (beal_cone_pm_ring L)) /\
        (!g x. g IN N /\ x IN X
               ==> g x IN ring_carrier (beal_cone_pm_ring L))
        ==> beal_cone_leg_add L X M N = beal_cone_leg_add L X N M`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_leg_add] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_AGREE;
    RING_MUL_SYM]);;

(* The conjuncts of beal_cone_leg one by one, in the form that MATCH_MP_TAC  *)
(* takes.                                                                    *)
let BEAL_CONE_LEG_SPANS_LEG_TYPED = prove
 (`!(L:beal_pm) X M f x.
        beal_cone_leg L X M /\ f IN M /\ x IN X
        ==> f x IN ring_carrier (beal_cone_pm_ring L)`,
  ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG_CLAUSES]);;

let BEAL_CONE_LEG_SPANS_LEG_CONGR = prove
 (`!(L:beal_pm) X M f g.
        beal_cone_leg L X M /\ f IN M /\ (!x. x IN X ==> g x = f x)
        ==> g IN M`,
  ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG_CLAUSES]);;

let BEAL_CONE_LEG_SPANS_LEG_SMUL = prove
 (`!(L:beal_pm) X M a f.
        beal_cone_leg L X M /\ a IN beal_cone_pm_int L /\ f IN M
        ==> (\x. ring_mul (beal_cone_pm_ring L) a (f x)) IN M`,
  ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG_CLAUSES]);;

let BEAL_CONE_LEG_SPANS_LEG_ONE = prove
 (`!(L:beal_pm) X M.
        beal_cone_leg L X M ==> (\x. ring_1 (beal_cone_pm_ring L)) IN M`,
  ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG_CLAUSES]);;

(* A finite set is a family indexed by an initial segment of the naturals.   *)
let BEAL_CONE_LEG_SPANS_ENUM = prove
 (`!S:C->bool.
        FINITE S
        ==> ?(n:num) e. (!i. i < n ==> e i IN S) /\ S = {e i | i < n}`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:C->bool`; `CARD(S:C->bool)`] HAS_SIZE_INDEX) THEN
  ASM_SMT_TAC[HAS_SIZE]);;

(* The span of a finite set of observations that contains the constant one   *)
(* is a leg.                                                                 *)
let BEAL_CONE_LEG_SPANS_FINITE_LEG = prove
 (`!(L:beal_pm) X S.
        FINITE S /\
        (!f x. f IN S /\ x IN X
               ==> f x IN ring_carrier (beal_cone_pm_ring L)) /\
        (\x. ring_1 (beal_cone_pm_ring L)) IN beal_cone_leg_span L X S
        ==> beal_cone_leg L X (beal_cone_leg_span L X S)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[beal_cone_leg] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_LEG_SPANS_TYPED THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[beal_cone_leg_span; IN_ELIM_THM] THEN
    MATCH_ACCEPT_TAC BEAL_CONE_LEG_SPANS_CONGR;
    REWRITE_TAC[beal_cone_leg_span; IN_ELIM_THM] THEN
    ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_ADD];
    REWRITE_TAC[beal_cone_leg_span; IN_ELIM_THM] THEN
    ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_SMUL];
    FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CONE_LEG_SPANS_ENUM) THEN
    ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_SUBSET_SELF]]);;

(* A leg is the span of a finite subset.                                     *)
let BEAL_CONE_LEG_SPANS_LEG_FINITE = prove
 (`!(L:beal_pm) X M.
        beal_cone_leg L X M
        ==> ?S. FINITE S /\ S SUBSET M /\ beal_cone_leg_span L X S = M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_leg] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `e:num->idx->A`
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  EXISTS_TAC `{(e:num->idx->A) i | i < n}` THEN
  REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT];
    ASM_SMT_TAC[];
    FIRST_X_ASSUM(ACCEPT_TAC o SYM)]);;

(* ------------------------------------------------------------------------- *)
(* Zero, sum, pullback and the spans of finite families are legs.            *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_LEG_ZERO = prove
 (`!(L:beal_pm) X.
        beal_cone_price_model L ==> beal_cone_leg L X (beal_cone_leg_zero L X)`,
  ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_ONE; BEAL_CONE_LEG_SPANS_FINITE_LEG;
    FINITE_SING; RING_1; BEAL_CONE_LEG_SPANS_SUBSET_SELF]);;

let BEAL_CONE_LEG_ADD = prove
 (`!(L:beal_pm) X M N.
        beal_cone_price_model L /\ beal_cone_leg L X M /\ beal_cone_leg L X N
        ==> beal_cone_leg L X (beal_cone_leg_add L X M N)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:idx. ring_1 (beal_cone_pm_ring (L:beal_pm))) IN
    beal_cone_leg_add L X M N`
  MP_TAC THENL
   [REWRITE_TAC[beal_cone_leg_add; beal_cone_leg_span; IN_ELIM_THM] THEN
    ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_BASE; RING_MUL_LID; RING_1;
      BEAL_CONE_LEG_SPANS_LEG_ONE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `N:beal_leg`]
    BEAL_CONE_LEG_SPANS_LEG_FINITE) THEN
  MP_TAC(SPEC_ALL BEAL_CONE_LEG_SPANS_LEG_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:(idx->A)->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `S':(idx->A)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!f x. f IN S /\ x IN (X:idx->bool)
           ==> f x IN ring_carrier (beal_cone_pm_ring (L:beal_pm))) /\
    (!g x. g IN S' /\ x IN X
           ==> g x IN ring_carrier (beal_cone_pm_ring L))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG_TYPED];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_CONE_LEG_SPANS_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_SPANS_FINITE_LEG; FINITE_PRODUCT_DEPENDENT;
    IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC; RING_MUL]);;

let BEAL_CONE_LEG_COMAP = prove
 (`!(L:beal_pm)
    X Y M g.
        beal_cone_price_model L /\ beal_cone_leg L X M /\
        (!y. y IN Y ==> g y IN X)
        ==> beal_cone_leg L Y (beal_cone_leg_comap L Y M g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\y:idx. ring_1 (beal_cone_pm_ring (L:beal_pm))) IN
    beal_cone_leg_comap L Y M g`
  MP_TAC THENL
   [REWRITE_TAC[beal_cone_leg_comap; IN_ELIM_THM] THEN
    ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG_ONE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_CONE_LEG_SPANS_LEG_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:(idx->A)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL BEAL_CONE_LEG_SPANS_COMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_FINITE_LEG THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[SIMPLE_IMAGE] THEN ASM_SIMP_TAC[FINITE_IMAGE];
    ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG_TYPED]]);;

(* A finite family whose span contains 1 spans a leg *)
let BEAL_CONE_LEG_SPAN = prove
 (`!(L:beal_pm)
    X (J:B->bool) f.
        beal_cone_price_model L /\ FINITE J /\
        (!i x. i IN J /\ x IN X
               ==> f i x IN ring_carrier (beal_cone_pm_ring L)) /\
        (\x. ring_1 (beal_cone_pm_ring L)) IN
        beal_cone_leg_span L X {f i | i IN J}
        ==> beal_cone_leg L X (beal_cone_leg_span L X {f i | i IN J})`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_FINITE_LEG THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[SIMPLE_IMAGE] THEN ASM_SIMP_TAC[FINITE_IMAGE];
    ASM_SIMP_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC]]);;

(* BEAL_CONE_LEG_TAP (the tap leg is a leg) is proved in the section on the  *)
(* tap leg, below BEAL_CONE_LEG_GEN_TAP_RANGE, which its proof uses.         *)

(* ------------------------------------------------------------------------- *)
(* The monoid laws; the sum is monotone and the zero leg is the least leg.   *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_LEG_ADD_ASSOC = prove
 (`!(L:beal_pm)
    X M N P.
        beal_cone_price_model L /\ beal_cone_leg L X M /\
        beal_cone_leg L X N /\ beal_cone_leg L X P
        ==> beal_cone_leg_add L X (beal_cone_leg_add L X M N) P =
            beal_cone_leg_add L X M (beal_cone_leg_add L X N P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!f x. f IN M /\ x IN X
           ==> f x IN ring_carrier (beal_cone_pm_ring (L:beal_pm))) /\
    (!f x. f IN N /\ x IN X
           ==> f x IN ring_carrier (beal_cone_pm_ring L)) /\
    (!f x. f IN P /\ x IN X
           ==> f x IN ring_carrier (beal_cone_pm_ring L)) /\
    beal_cone_leg_span L X M = M /\ beal_cone_leg_span L X P = P`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG_TYPED; BEAL_CONE_LEG_SPANS_LEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_leg_add (L:beal_pm) X (beal_cone_leg_add L X M N) P =
    beal_cone_leg_add L X
      {(\x. ring_mul (beal_cone_pm_ring L) (f x) (g x)) | f IN M /\ g IN N}
      P /\
    beal_cone_leg_add L X M (beal_cone_leg_add L X N P) =
    beal_cone_leg_add L X M
      {(\x. ring_mul (beal_cone_pm_ring L) (f x) (g x)) | f IN N /\ g IN P}`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_MUL; beal_cone_leg_add; RING_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cone_leg_add] THEN
  ABBREV_TAC `k = beal_cone_pm_ring (L:beal_pm)` THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_AGREE THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  ASM_SMT_TAC[RING_MUL_ASSOC]);;

let BEAL_CONE_LEG_ADD_SYM = prove
 (`!(L:beal_pm) X M N.
        beal_cone_price_model L /\ beal_cone_leg L X M /\ beal_cone_leg L X N
        ==> beal_cone_leg_add L X M N = beal_cone_leg_add L X N M`,
  ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_ADD_SYM; BEAL_CONE_LEG_SPANS_LEG_TYPED]);;

let BEAL_CONE_LEG_ADD_LZERO = prove
 (`!(L:beal_pm) X M.
        beal_cone_price_model L /\ beal_cone_leg L X M
        ==> beal_cone_leg_add L X (beal_cone_leg_zero L X) M = M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
    MATCH_MP BEAL_CONE_PM_INT_SUBRING) THEN
  REWRITE_TAC[beal_cone_leg_add] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_SUBSET THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`c':idx->A`; `f:idx->A`] THEN
    REWRITE_TAC[beal_cone_leg_zero; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
    MAP_EVERY EXISTS_TAC
     [`L:beal_pm`; `X:idx->bool`;
      `\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm)) c ((f:idx->A) x)`] THEN
    ASM_SIMP_TAC[BEAL_CONE_LEG_SPANS_LEG_SMUL];
    REWRITE_TAC[SUBSET; beal_cone_leg_span; IN_ELIM_THM] THEN
    X_GEN_TAC `f:idx->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_CONE_LEG_SPANS_BASE THEN
    EXISTS_TAC
     `\x:idx. ring_mul (beal_cone_pm_ring (L:beal_pm))
                (ring_1 (beal_cone_pm_ring L)) ((f:idx->A) x)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC
       [`\x:idx. ring_1 (beal_cone_pm_ring (L:beal_pm))`; `f:idx->A`] THEN
      ASM_REWRITE_TAC[beal_cone_leg_zero; IN_ELIM_THM] THEN
      EXISTS_TAC `ring_1 (beal_cone_pm_ring (L:beal_pm))` THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[RING_MUL_LID; BEAL_CONE_LEG_SPANS_LEG_TYPED]]]);;

let BEAL_CONE_LEG_ADD_RZERO = prove
 (`!(L:beal_pm) X M.
        beal_cone_price_model L /\ beal_cone_leg L X M
        ==> beal_cone_leg_add L X M (beal_cone_leg_zero L X) = M`,
  ASM_MESON_TAC[BEAL_CONE_LEG_ADD_SYM; BEAL_CONE_LEG_ADD_LZERO;
    BEAL_CONE_LEG_ZERO]);;

let BEAL_CONE_LEG_ADD_MONO = prove
 (`!(L:beal_pm)
    X M M' N N'.
        M SUBSET M' /\ N SUBSET N'
        ==> beal_cone_leg_add L X M N SUBSET beal_cone_leg_add L X M' N'`,
  ASM_SMT_TAC[beal_cone_leg_add; BEAL_CONE_LEG_SPANS_MONO]);;

let BEAL_CONE_LEG_NONNEG = prove
 (`!(L:beal_pm) X M.
        beal_cone_price_model L /\ beal_cone_leg L X M
        ==> beal_cone_leg_zero L X SUBSET M`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; beal_cone_leg_zero; IN_ELIM_THM] THEN
  ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG_CONGR; BEAL_CONE_LEG_SPANS_LEG_SMUL;
    BEAL_CONE_LEG_SPANS_LEG_ONE; RING_MUL_RID; BEAL_CONE_PM_MEM_INT]);;

(* ------------------------------------------------------------------------- *)
(* Pullback.                                                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_LEG_MEM_COMAP = prove
 (`!(L:beal_pm)
    Y M g h.
        h IN beal_cone_leg_comap L Y M g <=>
        ?u. u IN M /\ !y. y IN Y ==> h y = u (g y)`,
  REWRITE_TAC[beal_cone_leg_comap; IN_ELIM_THM]);;

(* No hypothesis on empty carriers is needed *)
let BEAL_CONE_LEG_COMAP_ZERO = prove
 (`!(L:beal_pm) X Y g.
        (!y. y IN Y ==> g y IN X)
        ==> beal_cone_leg_comap L Y (beal_cone_leg_zero L X) g =
            beal_cone_leg_zero L Y`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; beal_cone_leg_comap; beal_cone_leg_zero;
              IN_ELIM_THM] THEN
  X_GEN_TAC `h:idx->A` THEN EQ_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(\x. c):idx->A` THEN ASM_SMT_TAC[]]);;

let BEAL_CONE_LEG_COMAP_ADD = prove
 (`!(L:beal_pm)
    X Y M N g.
        beal_cone_price_model L /\ beal_cone_leg L X M /\
        beal_cone_leg L X N /\ (!y. y IN Y ==> g y IN X)
        ==> beal_cone_leg_comap L Y (beal_cone_leg_add L X M N) g =
            beal_cone_leg_add L Y (beal_cone_leg_comap L Y M g)
                                  (beal_cone_leg_comap L Y N g)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_cone_leg_add;
    BEAL_CONE_LEG_SPANS_COMAP] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_AGREE THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THENL
   [X_GEN_TAC `u:idx->A` THEN DISCH_TAC THEN
    X_GEN_TAC `w:idx->A` THEN DISCH_TAC THEN
    EXISTS_TAC
     `\y:idx. ring_mul (beal_cone_pm_ring (L:beal_pm))
                ((u:idx->A) (g y)) ((w:idx->A) (g y))` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`\y:idx. (u:idx->A) (g y)`; `\y:idx. (w:idx->A) (g y)`] THEN
    REWRITE_TAC[beal_cone_leg_comap; IN_ELIM_THM] THEN
    CONJ_TAC THENL [EXISTS_TAC `u:idx->A`; EXISTS_TAC `w:idx->A`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:idx->A` THEN
    REWRITE_TAC[beal_cone_leg_comap; IN_ELIM_THM] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Generating families.                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_LEG_GEN_MEM = prove
 (`!(L:beal_pm)
    X M (J:B->bool) f i.
        beal_cone_leg_gen L X M J f /\ i IN J ==> f i IN M`,
  ASM_SMT_TAC[beal_cone_leg_gen; BEAL_CONE_LEG_SPANS_SUBSET_SELF]);;

let BEAL_CONE_LEG_GEN_LE = prove
 (`!(L:beal_pm)
    X M N (J:B->bool) f.
        beal_cone_leg_gen L X M J f /\ beal_cone_leg L X N /\
        (!i. i IN J ==> f i IN N)
        ==> M SUBSET N`,
  ASM_SMT_TAC[beal_cone_leg_gen; BEAL_CONE_LEG_SPANS_LEG_SUBSET]);;

let BEAL_CONE_LEG_GEN_UNIQUE = prove
 (`!(L:beal_pm)
    X M N (J:B->bool) f.
        beal_cone_leg_gen L X M J f /\ beal_cone_leg_gen L X N J f ==> M = N`,
  REWRITE_TAC[beal_cone_leg_gen] THEN MESON_TAC[]);;

let BEAL_CONE_LEG_EXISTS_GEN = prove
 (`!(L:beal_pm) X M.
        beal_cone_leg L X M
        ==> ?(n:num) f. beal_cone_leg_gen L X M {i | i < n} f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_leg; beal_cone_leg_gen; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let BEAL_CONE_LEG_GEN_ZERO = prove
 (`!(L:beal_pm) X.
        beal_cone_price_model L
        ==> beal_cone_leg_gen L X (beal_cone_leg_zero L X) {0}
              (\i:num x. ring_1 (beal_cone_pm_ring L))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_leg_gen] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o SPEC `X:idx->bool` o
    MATCH_MP BEAL_CONE_LEG_SPANS_ONE) THEN
  AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
  MESON_TAC[]);;

let BEAL_CONE_LEG_GEN_ADD = prove
 (`!(L:beal_pm)
    X M N (J:B->bool) (J':C->bool) f g.
        beal_cone_price_model L /\
        beal_cone_leg L X M /\ beal_cone_leg L X N /\
        beal_cone_leg_gen L X M J f /\ beal_cone_leg_gen L X N J' g
        ==> beal_cone_leg_gen L X (beal_cone_leg_add L X M N) (J CROSS J')
              (\p x. ring_mul (beal_cone_pm_ring L) (f (FST p) x)
                                                    (g (SND p) x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `{(f:B->idx->A) i | i IN J}`;
    `{(g:C->idx->A) j | j IN J'}`] BEAL_CONE_LEG_SPANS_MUL) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_cone_leg_gen]) THEN
  ASM_REWRITE_TAC[beal_cone_leg_gen] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG_TYPED; BEAL_CONE_LEG_SPANS_SUBSET_SELF];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC;
              FORALL_PAIR_THM; IN_CROSS] THEN
  CONJ_TAC THEN
  X_GEN_TAC `i:B` THEN DISCH_TAC THEN X_GEN_TAC `j:C` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THENL
   [MAP_EVERY EXISTS_TAC [`(f:B->idx->A) i`; `(g:C->idx->A) j`] THEN
    ASM_SMT_TAC[];
    EXISTS_TAC `(i:B),(j:C)` THEN ASM_REWRITE_TAC[IN_CROSS]]);;

let BEAL_CONE_LEG_GEN_COMAP = prove
 (`!(L:beal_pm)
    X Y M (J:B->bool) f g.
        beal_cone_price_model L /\ beal_cone_leg L X M /\
        beal_cone_leg_gen L X M J f /\ (!y. y IN Y ==> g y IN X)
        ==> beal_cone_leg_gen L Y (beal_cone_leg_comap L Y M g) J
              (\i y. f i (g y))`,
  ASM_SMT_TAC[beal_cone_leg_gen; BEAL_CONE_LEG_SPANS_COMAP_GEN]);;

(* ------------------------------------------------------------------------- *)
(* The tap leg.                                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_LEG_TAP_IND = prove
 (`!(L:beal_pm)
    X (v:idx->B) b.
        beal_cone_price_model L
        ==> (\x. if v x = b then ring_1 (beal_cone_pm_ring L)
                 else ring_0 (beal_cone_pm_ring L)) IN
            beal_cone_leg_tap L X v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
    MATCH_MP BEAL_CONE_PM_INT_SUBRING) THEN
  REWRITE_TAC[beal_cone_leg_tap; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let BEAL_CONE_LEG_MEM_TAP = prove
 (`!(L:beal_pm)
    X (v:idx->B) u.
        u IN beal_cone_leg_tap L X v <=>
        (!x. x IN X ==> u x IN beal_cone_pm_int L) /\
        (!x y. x IN X /\ y IN X /\ v x = v y ==> u x = u y)`,
  REWRITE_TAC[beal_cone_leg_tap; IN_ELIM_THM]);;

let BEAL_CONE_LEG_GEN_TAP_RANGE = prove
 (`!(L:beal_pm)
    X (v:idx->B).
        beal_cone_price_model L /\ FINITE X
        ==> beal_cone_leg_gen L X (beal_cone_leg_tap L X v) (IMAGE v X)
              (\b x. if v x = b then ring_1 (beal_cone_pm_ring L)
                     else ring_0 (beal_cone_pm_ring L))`,
  (* One inclusion by induction on spans; the other by induction on the    *)
  (* finite set of values of v, adding one indicator at a time (no         *)
  (* ring_sum is needed).                                                  *)
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_INT_SUBRING) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  REWRITE_TAC[beal_cone_leg_gen; beal_cone_leg_span] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    MATCH_MP_TAC BEAL_CONE_LEG_SPANS_INDUCT THEN
    REWRITE_TAC[beal_cone_leg_tap; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; beal_cone_leg_tap] THEN
  X_GEN_TAC `u:idx->A` THEN STRIP_TAC THEN
  ABBREV_TAC `k = beal_cone_pm_ring (L:beal_pm)` THEN
  ABBREV_TAC
   `S = {(\x:idx. if (v:idx->B) x = i then ring_1 k else ring_0 (k:A ring)) |
         i | i IN IMAGE v X}` THEN
  SUBGOAL_THEN
   `!J. FINITE J
        ==> J SUBSET IMAGE (v:idx->B) X
            ==> beal_cone_leg_spans (L:beal_pm) X S
                 (\x. if v x IN J then (u:idx->A) x else ring_0 k)`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_ZERO];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`b:B`; `J:B->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET; IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x0:idx` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    MATCH_MP_TAC BEAL_CONE_LEG_SPANS_ADD THEN
    MAP_EVERY EXISTS_TAC
     [`\x. if (v:idx->B) x IN J then (u:idx->A) x else ring_0 k`;
      `\x. ring_mul k ((u:idx->A) x0)
             (if (v:idx->B) x = b then ring_1 k else ring_0 k)`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_CONE_LEG_SPANS_SMUL THEN
      MAP_EVERY EXISTS_TAC
       [`(u:idx->A) x0`;
        `\x. if (v:idx->B) x = b then ring_1 k else ring_0 (k:A ring)`] THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC BEAL_CONE_LEG_SPANS_BASE THEN
      EXISTS_TAC
       `\x. if (v:idx->B) x = b then ring_1 k else ring_0 (k:A ring)` THEN
      REWRITE_TAC[] THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_MUL_RID; RING_ADD_LZERO; RING_MUL_RZERO;
      RING_ADD_RZERO];
    ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_IMAGE; BEAL_CONE_LEG_SPANS_CONGR;
    FUN_IN_IMAGE]);;

(* The tap leg is a leg *)
let BEAL_CONE_LEG_TAP = prove
 (`!(L:beal_pm)
    X (v:idx->B).
        beal_cone_price_model L /\ FINITE X
        ==> beal_cone_leg L X (beal_cone_leg_tap L X v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
    MATCH_MP BEAL_CONE_PM_INT_SUBRING) THEN
  MP_TAC(SPEC_ALL BEAL_CONE_LEG_GEN_TAP_RANGE) THEN
  ASM_REWRITE_TAC[beal_cone_leg_gen] THEN
  DISCH_THEN(fun th -> SUBST1_TAC(SYM th) THEN ASSUME_TAC th) THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_FINITE_LEG THEN
  ASM_REWRITE_TAC[BEAL_CONE_LEG_MEM_TAP] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[SIMPLE_IMAGE] THEN ASM_SIMP_TAC[FINITE_IMAGE];
    ASM_SMT_TAC[]]);;

(* Any index set containing the range *)
let BEAL_CONE_LEG_GEN_TAP = prove
 (`!(L:beal_pm)
    X (v:idx->B) J.
        beal_cone_price_model L /\ FINITE X /\ IMAGE v X SUBSET J
        ==> beal_cone_leg_gen L X (beal_cone_leg_tap L X v) J
              (\b x. if v x = b then ring_1 (beal_cone_pm_ring L)
                     else ring_0 (beal_cone_pm_ring L))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_LEG_GEN_TAP_RANGE) THEN
  ASM_REWRITE_TAC[beal_cone_leg_gen] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    ASM_SIMP_TAC[BEAL_CONE_LEG_SPANS_SUBSET_SPAN; SUBSET; FORALL_IN_GSPEC;
      BEAL_CONE_LEG_TAP_IND];
    ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_MONO]]);;

type_invention_error := false;;
