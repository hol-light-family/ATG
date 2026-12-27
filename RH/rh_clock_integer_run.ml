(* ========================================================================= *)
(* Running the integral clock circuit: splits over the cells controlled by   *)
(* their sum and by confinement conditions, the big-step semantics           *)
(* rh_clock_run of formulas on vectors, single job traces, and their         *)
(* transport along ring homomorphisms; runs preserve confinement.            *)
(*                                                                           *)
(* Encoding. The ring is k:R ring of Library/ringtheory.ml; the cells are a  *)
(* set c:C->bool and a vector is a function C->R, relevant on c. Formulas    *)
(* are those of RH/rh_clock_formula_expr.ml with letters of any type L.      *)
(*  - rh_clock_is_split k c hold x xs: the pieces xs i (i in c) are in the   *)
(*    carrier, sum to x (ring_sum over c) and satisfy hold i.                *)
(*  - rh_clock_run k c hold letters e x y is defined by                      *)
(*    new_inductive_definition (rh_clock_run_RULES, rh_clock_run_INDUCT,     *)
(*    rh_clock_run_CASES). The vectors produced by the rules are specified   *)
(*    on c only (outputs are vectors on c): diag gives                       *)
(*    y i = (if keep i then z else 0) times x i (ring_of_int), block gives   *)
(*    y i = (if i = dst then ys dst else 0) on c, add gives y + z on c; mul  *)
(*    runs its second factor and then its first. The block rule also asks    *)
(*    dst, src in c.                                                         *)
(*  - rh_clock_trace k c hold letters anchor e ends r, with the end cells a  *)
(*    set ends and r = ring_sum k ends z.                                    *)
(*  - The map theorems (RH_CLOCK_IS_SPLIT_MAP, RH_CLOCK_RUN_MAP,             *)
(*    RH_CLOCK_TRACE_MAP) assume FINITE c, a ring homomorphism, letter       *)
(*    values and input vectors in the carrier, and the confinement transfer  *)
(*    for carrier elements; RH_CLOCK_TRACE_MAP assumes ends SUBSET c.        *)
(*    RH_CLOCK_RUN_HELD_LEMMA states its closure hypotheses for cells in c.  *)
(*    RH_CLOCK_RUN_CARRIER: the outputs are in the carrier when the inputs   *)
(*    and letters are.                                                       *)
(*                                                                           *)
(* Priority: prioritize_num; ring elements and integers are typed.           *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_clock_formula_expr.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Splits over the cells.                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_clock_is_split = new_definition
 `rh_clock_is_split (k:R ring) (c:C->bool) (hold:C->R->bool) (x:R) (xs:C->R) <=>
        (!i. i IN c ==> xs i IN ring_carrier k) /\
        ring_sum k c xs = x /\
        (!i. i IN c ==> hold i (xs i))`;;

let RH_CLOCK_RUN_HOM_SUM = prove
 (`!(r:R ring) (r':S ring) f (s:C->bool) (h:C->R).
        ring_homomorphism(r,r') f /\ FINITE s /\
        (!i. i IN s ==> h i IN ring_carrier r)
        ==> f(ring_sum r s h) = ring_sum r' s (\i. f(h i))`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_SUM; o_DEF]);;

let RH_CLOCK_IS_SPLIT_MAP = prove
 (`!(k:R ring) (k':S ring) (c:C->bool) hold hold' x xs f.
        FINITE c /\ rh_clock_is_split k c hold x xs /\
        ring_homomorphism(k,k') f /\
        (!i u. i IN c /\ u IN ring_carrier k /\ hold i u ==> hold' i (f u))
        ==> rh_clock_is_split k' c hold' (f x) (\i. f (xs i))`,
  ASM_SMT_TAC[rh_clock_is_split; RING_HOMOMORPHISM_IN_CARRIER;
    RH_CLOCK_RUN_HOM_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Runs of a formula from an input vector to an output vector.               *)
(* ------------------------------------------------------------------------- *)

let rh_clock_run_RULES,rh_clock_run_INDUCT,rh_clock_run_CASES =
  new_inductive_definition
 `(!z keep (x:C->R) y.
      (!i. i IN c
           ==> y i = ring_mul k (ring_of_int k (if keep i then z else &0))
                              (x i))
      ==> rh_clock_run (k:R ring) (c:C->bool) (hold:C->R->bool)
                       (letters:L->R) (rh_clock_expr_diag z keep) x y) /\
  (!dst src l x ys y.
      dst IN c /\ src IN c /\
      rh_clock_is_split k c hold (ring_mul k (letters l) (x src)) ys /\
      (!i. i IN c ==> y i = if i = dst then ys dst else ring_0 k)
      ==> rh_clock_run k c hold letters (rh_clock_expr_block dst src l) x y) /\
  (!f1 f2 x y z w.
      rh_clock_run k c hold letters f1 x y /\
      rh_clock_run k c hold letters f2 x z /\
      (!i. i IN c ==> w i = ring_add k (y i) (z i))
      ==> rh_clock_run k c hold letters (rh_clock_expr_add f1 f2) x w) /\
  (!f1 f2 x y z.
      rh_clock_run k c hold letters f1 y z /\
      rh_clock_run k c hold letters f2 x y
      ==> rh_clock_run k c hold letters (rh_clock_expr_mul f1 f2) x z)`;;

let RH_CLOCK_RUN_CARRIER_LEMMA = prove
 (`!(k:R ring) (c:C->bool) hold (letters:L->R) e x y.
        rh_clock_run k c hold letters e x y
        ==> (!l. letters l IN ring_carrier k)
            ==> (!i. i IN c ==> x i IN ring_carrier k)
            ==> !i. i IN c ==> y i IN ring_carrier k`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC rh_clock_run_INDUCT THEN
  ASM_SMT_TAC[RING_MUL; RING_OF_INT; rh_clock_is_split; RING_0; RING_ADD]);;

let RH_CLOCK_RUN_CARRIER = prove
 (`!(k:R ring) (c:C->bool) hold (letters:L->R) e x y.
        rh_clock_run k c hold letters e x y /\
        (!l. letters l IN ring_carrier k) /\
        (!i. i IN c ==> x i IN ring_carrier k)
        ==> !i. i IN c ==> y i IN ring_carrier k`,
  SMT_TAC[RH_CLOCK_RUN_CARRIER_LEMMA]);;

let RH_CLOCK_RUN_DIAG_RULE = GEN_ALL(el 0 (CONJUNCTS(SPEC_ALL rh_clock_run_RULES)));;

let RH_CLOCK_RUN_BLOCK_RULE = GEN_ALL(el 1 (CONJUNCTS(SPEC_ALL rh_clock_run_RULES)));;

let RH_CLOCK_RUN_ADD_RULE = GEN_ALL(el 2 (CONJUNCTS(SPEC_ALL rh_clock_run_RULES)));;

let RH_CLOCK_RUN_MUL_RULE = GEN_ALL(el 3 (CONJUNCTS(SPEC_ALL rh_clock_run_RULES)));;

let RH_CLOCK_RUN_STRONG_INDUCT =
  derive_strong_induction(rh_clock_run_RULES,rh_clock_run_INDUCT);;

let RH_CLOCK_RUN_MAP_LEMMA = prove
 (`!(k:R ring) (k':S ring) (c:C->bool) hold hold' (letters:L->R) f.
        FINITE c /\ ring_homomorphism(k,k') f /\
        (!l. letters l IN ring_carrier k) /\
        (!i u. i IN c /\ u IN ring_carrier k /\ hold i u ==> hold' i (f u))
        ==> !e x y. rh_clock_run k c hold letters e x y
                    ==> (!i. i IN c ==> x i IN ring_carrier k)
                    ==> rh_clock_run k' c hold' (\l. f (letters l)) e
                                     (\i. f (x i)) (\i. f (y i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_CLOCK_RUN_STRONG_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [DISCH_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RH_CLOCK_RUN_DIAG_RULE THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_RING_OF_INT; RING_OF_INT];
    REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC RH_CLOCK_RUN_BLOCK_RULE THEN
    EXISTS_TAC `\i:C. (f:R->S) (ys i)` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RH_CLOCK_IS_SPLIT_MAP];
      ASM_SMT_TAC[RING_HOMOMORPHISM_0]];
    STRIP_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RH_CLOCK_RUN_ADD_RULE THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RH_CLOCK_RUN_CARRIER];
    STRIP_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RH_CLOCK_RUN_MUL_RULE THEN
    EXISTS_TAC `\i:C. (f:R->S) (y i)` THEN ASM_SMT_TAC[RH_CLOCK_RUN_CARRIER]]);;

let RH_CLOCK_RUN_MAP = prove
 (`!(k:R ring) (k':S ring) (c:C->bool) hold hold' (letters:L->R) e x y f.
        FINITE c /\ rh_clock_run k c hold letters e x y /\
        ring_homomorphism(k,k') f /\
        (!l. letters l IN ring_carrier k) /\
        (!i. i IN c ==> x i IN ring_carrier k) /\
        (!i u. i IN c /\ u IN ring_carrier k /\ hold i u ==> hold' i (f u))
        ==> rh_clock_run k' c hold' (\l. f (letters l)) e
                         (\i. f (x i)) (\i. f (y i))`,
  ASM_SMT_TAC[RH_CLOCK_RUN_MAP_LEMMA]);;

let RH_CLOCK_RUN_HELD_LEMMA = prove
 (`!(k:R ring) (c:C->bool) hold (letters:L->R) e x y.
        rh_clock_run k c hold letters e x y
        ==> (!i. i IN c ==> hold i (ring_0 k)) /\
            (!i u v. i IN c /\ hold i u /\ hold i v ==> hold i (ring_add k u v)) /\
            (!i n u. i IN c /\ hold i u
                     ==> hold i (ring_mul k (ring_of_int k n) u))
            ==> (!i. i IN c ==> hold i (x i))
            ==> !i. i IN c ==> hold i (y i)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC rh_clock_run_INDUCT THEN
  REPEAT CONJ_TAC THEN ASM_SMT_TAC[rh_clock_is_split]);;

(* ------------------------------------------------------------------------- *)
(* Single job traces: split the anchor, run, sum over the end cells.         *)
(* ------------------------------------------------------------------------- *)

let rh_clock_trace = new_definition
 `rh_clock_trace (k:R ring) (c:C->bool) (hold:C->R->bool) (letters:L->R)
                 (anchor:R) (e:(C,L)rh_clock_expr) (ends:C->bool) (r:R) <=>
        ?x z. rh_clock_is_split k c hold anchor x /\
              rh_clock_run k c hold letters e x z /\
              r = ring_sum k ends z`;;

let RH_CLOCK_TRACE_MAP = prove
 (`!(k:R ring) (k':S ring) (c:C->bool) hold hold' (letters:L->R) anchor e
    ends r f.
        FINITE c /\ ends SUBSET c /\
        rh_clock_trace k c hold letters anchor e ends r /\
        ring_homomorphism(k,k') f /\
        (!l. letters l IN ring_carrier k) /\
        (!i u. i IN c /\ u IN ring_carrier k /\ hold i u ==> hold' i (f u))
        ==> rh_clock_trace k' c hold' (\l. f (letters l)) (f anchor) e ends
                           (f r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_trace] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`\i:C. (f:R->S) (x i)`; `\i:C. (f:R->S) (z i)`] THEN
  SUBGOAL_THEN `!i:C. i IN c ==> x i IN ring_carrier (k:R ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_is_split]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_IS_SPLIT_MAP];
    MATCH_MP_TAC RH_CLOCK_RUN_MAP THEN
    MAP_EVERY EXISTS_TAC [`k:R ring`; `hold:C->R->bool`] THEN
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[RH_CLOCK_RUN_HOM_SUM; FINITE_SUBSET; RH_CLOCK_RUN_CARRIER]]);;
