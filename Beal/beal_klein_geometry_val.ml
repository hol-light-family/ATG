(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): reduction at a valuation of the     *)
(* reals.                                                                    *)
(*                                                                           *)
(* VALUATION SUBRINGS OF THE REALS. A valuation subring of the reals is a    *)
(* set V of reals with                                                       *)
(*      valuation_subring real_ring V        (ANT/valuation_ring.ml)         *)
(* (BEAL_KLEIN_GEO_VALUATION_SUBRING_REAL unfolds it: a subring of the reals *)
(* that contains x or 1/x for every x <> 0). The tree has no valuation with  *)
(* values in an ordered group for such a V, and none is needed: the          *)
(* statements of this development compare valuations with 1, or can be put   *)
(* in that form. With nu the valuation of V and size V v the largest         *)
(* valuation of the three entries of a vector v, the dictionary is:          *)
(*      nu x <= 1        is  x IN V                                          *)
(*      nu x < 1         is  beal_klein_geo_small V x  (x is in V and has no *)
(*                           inverse in V: the maximal ideal)                *)
(*      nu x = 1         is  beal_klein_geo_unit V x   (a unit of V)         *)
(*      size V v <= 1    is  beal_klein_geo_size_le V v (all entries in V)   *)
(*      size V v < 1     is  beal_klein_geo_size_lt V v (all entries small)  *)
(*      size V v = 1     is  beal_klein_geo_size_le V v and not              *)
(*                           beal_klein_geo_size_lt V v                      *)
(*      residue a = 0    is  beal_klein_geo_small V a; an equation in the    *)
(*                           residue field is a congruence: small V (a - b)  *)
(* The basic facts about the valuation (it is multiplicative and             *)
(* ultrametric, the nonunits are the maximal ideal) are stated in these      *)
(* terms: BEAL_KLEIN_GEO_SMALL_ALT, _UNIT_ALT, _SMALL_ADD, _SMALL_MUL,       *)
(* _SMALL_PRIME, _UNIT_MUL, _UNIT_INV. They are proved here directly from    *)
(* BEAL_KLEIN_GEO_VALUATION_SUBRING_REAL (the library facts                  *)
(* VALUATION_SUBRING_MAXIMAL_IDEAL, VALUATION_SUBRING_IMP_LOCAL of           *)
(* ANT/valuation_ring.ml are not needed).                                    *)
(*                                                                           *)
(* The theorems.                                                             *)
(* - BEAL_KLEIN_GEO_VALCAST: the integers are in V.                          *)
(* - BEAL_KLEIN_GEO_SIZE_SCALE_LE, _UNIT: the law                            *)
(*   size V (s x) = nu s * size V x, in the forms that compare with 1.       *)
(* - BEAL_KLEIN_GEO_SIZE_DATA_SCALE_LT, _SMALL: for nu s <= 1,               *)
(*   size V (data (s x)) <= nu s * size V (data x), in the same forms (data  *)
(*   is beal_klein_geo_data of Beal/beal_klein_geometry_fibre.ml).           *)
(* - BEAL_KLEIN_GEO_SIZE_ADD, BEAL_KLEIN_GEO_SIZE_DATA: the sum of two       *)
(*   vectors of size <= 1, and the data of one, have size <= 1.              *)
(* - BEAL_KLEIN_GEO_UNIT_COORDS: a vector of V^3, not zero modulo the        *)
(*   maximal ideal, at which K, h, T vanish modulo the maximal ideal, has    *)
(*   three unit coordinates.                                                 *)
(* - BEAL_KLEIN_GEO_LINE: when 7 is small, a common zero of K, h, T modulo   *)
(*   the maximal ideal has z = 4 x modulo the maximal ideal.                 *)
(* - BEAL_KLEIN_GEO_VAL_CUBIC (V contains the roots of monic cubics over V), *)
(*   BEAL_KLEIN_GEO_VAL_P (a cube root of 7 is in V),                        *)
(*   BEAL_KLEIN_GEO_RES_BEZOUT (along E = 0 the rescaled polynomials have no *)
(*   common zero modulo the maximal ideal).                                  *)
(*                                                                           *)
(* The proofs of BEAL_KLEIN_GEO_UNIT_COORDS, BEAL_KLEIN_GEO_LINE and         *)
(* BEAL_KLEIN_GEO_RES_BEZOUT compute modulo the maximal ideal with the tools *)
(* of this file: beal_klein_geometry_val_cong V a b (a, b in V and a - b     *)
(* small), which is compatible with the ring operations                      *)
(* (BEAL_KLEIN_GEOMETRY_VAL_CONG_CLAUSES), and the tactics                   *)
(* BEAL_KLEIN_GEOMETRY_VAL_IN_TAC (a polynomial expression in elements of V  *)
(* is in V), BEAL_KLEIN_GEOMETRY_VAL_SMALL_TAC (it is small if it becomes 0  *)
(* when the small subterms are replaced by 0) and                            *)
(* BEAL_KLEIN_GEOMETRY_VAL_REDUCE_THEN (reduction of a hypothesis). Other    *)
(* lemmas of general use: BEAL_KLEIN_GEOMETRY_VAL_IN_CLAUSES, _IN_NUM,       *)
(* _IN_NEG, _IN_ADD, _IN_SUB, _IN_MUL, _IN_POW, _IN_OR_INV, _IN_INTEGER,     *)
(* _SMALL_IN, _UNIT_IN, _SMALL_0, _UNIT_1, _NOT_SMALL_1, _UNIT_EQ,           *)
(* _UNIT_NOT_SMALL, _UNIT_MUL_IN, _UNIT_MUL_SMALL,                           *)
(* _SMALL_POW, _SMALL_NEG, _CONG_SMALL.                                      *)
(* Inputs: ANT/valuation_ring.ml, Beal/beal_klein_geometry_chart.ml,         *)
(* Beal/beal_klein_geometry_fibre.ml.                                        *)
(* Priority: real (int quantities are annotated).                            *)
(* ========================================================================= *)
(* Pruned for this repository: 50 of the 54 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "ANT/valuation_ring.ml";;
needs "Beal/beal_klein_theory.ml";;
needs "Beal/beal_klein_geometry_chart.ml";;
needs "Beal/beal_klein_geometry_fibre.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The dictionary.                                                           *)
(* ------------------------------------------------------------------------- *)

let beal_klein_geo_small = new_definition
 `beal_klein_geo_small (V:real->bool) (x:real) <=>
        x IN V /\ !y. y IN V ==> ~(x * y = &1)`;;

let beal_klein_geo_unit = new_definition
 `beal_klein_geo_unit (V:real->bool) (x:real) <=>
        x IN V /\ ?y. y IN V /\ x * y = &1`;;

let beal_klein_geo_size_le = new_definition
 `beal_klein_geo_size_le (V:real->bool) ((x,y,z):beal_klein_vec) <=>
        x IN V /\ y IN V /\ z IN V`;;

let beal_klein_geo_size_lt = new_definition
 `beal_klein_geo_size_lt (V:real->bool) ((x,y,z):beal_klein_vec) <=>
        beal_klein_geo_small V x /\ beal_klein_geo_small V y /\
          beal_klein_geo_small V z`;;

(* What a valuation subring of the reals is.                                 *)

let BEAL_KLEIN_GEO_VALUATION_SUBRING_REAL = prove
 (`!V. valuation_subring real_ring V <=>
       &0 IN V /\ &1 IN V /\
       (!x. x IN V ==> --x IN V) /\
       (!x y. x IN V /\ y IN V ==> x + y IN V) /\
       (!x y. x IN V /\ y IN V ==> x * y IN V) /\
       (!x. ~(x = &0) ==> x IN V \/ inv x IN V)`,
  REWRITE_TAC[valuation_subring; subring_of; FIELD_REAL_RING;
              REAL_FIELD_CLAUSES; SUBSET_UNIV; IN_UNIV; GSYM CONJ_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The basic facts about the valuation, in terms of V.                       *)
(* ------------------------------------------------------------------------- *)

(* Closure properties of a valuation subring of the reals, in the forms that *)
(* the proofs below use.                                                     *)

let BEAL_KLEIN_GEOMETRY_VAL_IN_CLAUSES = prove
 (`!V. valuation_subring real_ring V
       ==> &0 IN V /\ &1 IN V /\
           (!x. x IN V ==> --x IN V) /\
           (!x y. x IN V /\ y IN V ==> x + y IN V) /\
           (!x y. x IN V /\ y IN V ==> x - y IN V) /\
           (!x y. x IN V /\ y IN V ==> x * y IN V) /\
           (!x n. x IN V ==> x pow n IN V) /\
           (!n. &n IN V) /\
           (!x. ~(x = &0) ==> x IN V \/ inv x IN V)`,
  GEN_TAC THEN REWRITE_TAC[BEAL_KLEIN_GEO_VALUATION_SUBRING_REAL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[real_sub];
    GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    INDUCT_TAC THEN ASM_SIMP_TAC[real_pow];
    INDUCT_TAC THEN ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUC]]);;

let BEAL_KLEIN_GEOMETRY_VAL_IN_NUM = prove
 (`!V n. valuation_subring real_ring V ==> &n IN V`,
  MESON_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_CLAUSES]);;

let BEAL_KLEIN_GEOMETRY_VAL_IN_NEG = prove
 (`!V x. valuation_subring real_ring V /\ x IN V ==> --x IN V`,
  MESON_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_CLAUSES]);;

let BEAL_KLEIN_GEOMETRY_VAL_IN_ADD = prove
 (`!V x y. valuation_subring real_ring V /\ x IN V /\ y IN V
           ==> x + y IN V`,
  MESON_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_CLAUSES]);;

let BEAL_KLEIN_GEOMETRY_VAL_IN_SUB = prove
 (`!V x y. valuation_subring real_ring V /\ x IN V /\ y IN V
           ==> x - y IN V`,
  MESON_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_CLAUSES]);;

let BEAL_KLEIN_GEOMETRY_VAL_IN_MUL = prove
 (`!V x y. valuation_subring real_ring V /\ x IN V /\ y IN V
           ==> x * y IN V`,
  MESON_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_CLAUSES]);;

let BEAL_KLEIN_GEOMETRY_VAL_IN_POW = prove
 (`!V x n. valuation_subring real_ring V /\ x IN V ==> x pow n IN V`,
  MESON_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_CLAUSES]);;

let BEAL_KLEIN_GEOMETRY_VAL_IN_OR_INV = prove
 (`!V x. valuation_subring real_ring V /\ ~(x = &0)
         ==> x IN V \/ inv x IN V`,
  MESON_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_CLAUSES]);;

let BEAL_KLEIN_GEO_SMALL_ALT = prove
 (`!V x. valuation_subring real_ring V
         ==> (beal_klein_geo_small V x <=> x = &0 \/ ~(inv x IN V))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_klein_geo_small] THEN
  ASM_CASES_TAC `x = &0` THEN
  ASM_SIMP_TAC[REAL_MUL_LZERO; REAL_OF_NUM_EQ; ARITH;
               BEAL_KLEIN_GEOMETRY_VAL_IN_NUM] THEN
  ASM_SMT_TAC[REAL_MUL_RINV; BEAL_KLEIN_GEOMETRY_VAL_IN_OR_INV;
    REAL_MUL_RINV_UNIQ]);;

let BEAL_KLEIN_GEO_UNIT_ALT = prove
 (`!V x. valuation_subring real_ring V
         ==> (beal_klein_geo_unit V x <=> x IN V /\ ~(beal_klein_geo_small V
           x)) /\
             (beal_klein_geo_unit V x <=> ~(x = &0) /\ x IN V /\ inv x IN V)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_KLEIN_GEO_SMALL_ALT; beal_klein_geo_unit] THEN
  ASM_CASES_TAC `(x:real) IN V` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `x = &0` THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_OF_NUM_EQ; ARITH] THEN
  ASM_SMT_TAC[REAL_MUL_RINV_UNIQ; REAL_MUL_RINV]);;

(* Elementary consequences.                                                  *)

let BEAL_KLEIN_GEOMETRY_VAL_SMALL_IN = prove
 (`!V x. beal_klein_geo_small V x ==> x IN V`,
  SIMP_TAC[beal_klein_geo_small]);;

let BEAL_KLEIN_GEOMETRY_VAL_UNIT_IN = prove
 (`!V x. beal_klein_geo_unit V x ==> x IN V`,
  SIMP_TAC[beal_klein_geo_unit]);;

let BEAL_KLEIN_GEOMETRY_VAL_SMALL_0 = prove
 (`!V. valuation_subring real_ring V ==> beal_klein_geo_small V (&0)`,
  SIMP_TAC[BEAL_KLEIN_GEO_SMALL_ALT]);;

let BEAL_KLEIN_GEOMETRY_VAL_UNIT_1 = prove
 (`!V. valuation_subring real_ring V ==> beal_klein_geo_unit V (&1)`,
  ASM_SMT_TAC[beal_klein_geo_unit; BEAL_KLEIN_GEOMETRY_VAL_IN_NUM]);;

let BEAL_KLEIN_GEOMETRY_VAL_NOT_SMALL_1 = prove
 (`!V. valuation_subring real_ring V ==> ~(beal_klein_geo_small V (&1))`,
  ASM_SMT_TAC[beal_klein_geo_small]);;

let BEAL_KLEIN_GEOMETRY_VAL_UNIT_EQ = prove
 (`!V x. valuation_subring real_ring V
         ==> (beal_klein_geo_unit V x <=>
              x IN V /\ ~(beal_klein_geo_small V x))`,
  MESON_TAC[BEAL_KLEIN_GEO_UNIT_ALT]);;

let BEAL_KLEIN_GEOMETRY_VAL_UNIT_NOT_SMALL = prove
 (`!V x. valuation_subring real_ring V /\ beal_klein_geo_unit V x
         ==> ~(beal_klein_geo_small V x)`,
  MESON_TAC[BEAL_KLEIN_GEO_UNIT_ALT]);;

(* The small elements are an ideal of V ...                                  *)

let BEAL_KLEIN_GEO_SMALL_ADD = prove
 (`!V x y. valuation_subring real_ring V /\ beal_klein_geo_small V x /\
   beal_klein_geo_small V y
           ==> beal_klein_geo_small V (x + y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_klein_geo_small] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_ADD] THEN
  X_GEN_TAC `w:real` THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `x = &0` THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `y = &0` THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`V:real->bool`; `x * inv y`]
    BEAL_KLEIN_GEOMETRY_VAL_IN_OR_INV) THEN
  ASM_REWRITE_TAC[REAL_ENTIRE; REAL_INV_EQ_0; REAL_INV_MUL; REAL_INV_INV] THEN
  STRIP_TAC THENL
   [UNDISCH_TAC `!y':real. y' IN V ==> ~(y * y' = &1)` THEN
    DISCH_THEN(MP_TAC o SPEC `(x * inv y + &1) * w`) THEN
    ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_ADD;
                 BEAL_KLEIN_GEOMETRY_VAL_IN_MUL;
                 BEAL_KLEIN_GEOMETRY_VAL_IN_NUM] THEN
    UNDISCH_TAC `(x + y) * w = &1` THEN UNDISCH_TAC `~(y = &0)` THEN
    CONV_TAC REAL_FIELD;
    UNDISCH_TAC `!y:real. y IN V ==> ~(x * y = &1)` THEN
    DISCH_THEN(MP_TAC o SPEC `(&1 + inv x * y) * w`) THEN
    ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_ADD;
                 BEAL_KLEIN_GEOMETRY_VAL_IN_MUL;
                 BEAL_KLEIN_GEOMETRY_VAL_IN_NUM] THEN
    UNDISCH_TAC `(x + y) * w = &1` THEN UNDISCH_TAC `~(x = &0)` THEN
    CONV_TAC REAL_FIELD]);;

let BEAL_KLEIN_GEO_SMALL_MUL = prove
 (`!V x y. valuation_subring real_ring V /\ beal_klein_geo_small V x /\ y IN V
           ==> beal_klein_geo_small V (x * y)`,
  ASM_SMT_TAC[beal_klein_geo_small; BEAL_KLEIN_GEOMETRY_VAL_IN_MUL;
    REAL_MUL_ASSOC]);;

(* ... which is prime.                                                       *)

let BEAL_KLEIN_GEO_SMALL_PRIME = prove
 (`!V x y. valuation_subring real_ring V /\ x IN V /\ y IN V /\
           beal_klein_geo_small V (x * y)
           ==> beal_klein_geo_small V x \/ beal_klein_geo_small V y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_klein_geo_small] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[TAUT `p \/ q <=> ~p ==> q`; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':real` STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `y':real` THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x' * y':real`) THEN
  ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_MUL;
    REAL_ARITH `(x * y) * x' * y' = (x * x') * (y * y')`; REAL_MUL_LID]);;

let BEAL_KLEIN_GEO_UNIT_MUL = prove
 (`!V x y. valuation_subring real_ring V /\ beal_klein_geo_unit V x /\
   beal_klein_geo_unit V y
           ==> beal_klein_geo_unit V (x * y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_klein_geo_unit] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x':real` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y':real` STRIP_ASSUME_TAC)))) THEN
  ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_MUL] THEN
  EXISTS_TAC `x' * y':real` THEN
  ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_MUL;
    REAL_ARITH `(x * y) * x' * y' = (x * x') * (y * y')`; REAL_MUL_LID]);;

let BEAL_KLEIN_GEO_UNIT_INV = prove
 (`!V x. valuation_subring real_ring V /\ beal_klein_geo_unit V x
         ==> beal_klein_geo_unit V (inv x)`,
  ASM_SMT_TAC[BEAL_KLEIN_GEO_UNIT_ALT; REAL_INV_EQ_0; REAL_INV_INV]);;

(* Multiplication by a unit; powers and negatives of small elements.         *)

let BEAL_KLEIN_GEOMETRY_VAL_UNIT_MUL_IN = prove
 (`!V s x. valuation_subring real_ring V /\ beal_klein_geo_unit V s
           ==> (s * x IN V <=> x IN V)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[BEAL_KLEIN_GEO_UNIT_ALT] THEN STRIP_TAC THEN
  EQ_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_MUL] THEN
  SUBGOAL_THEN `x = inv s * (s * x)` SUBST1_TAC THENL
   [UNDISCH_TAC `~(s = &0)` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_MUL]]);;

let BEAL_KLEIN_GEOMETRY_VAL_UNIT_MUL_SMALL = prove
 (`!V s x. valuation_subring real_ring V /\ beal_klein_geo_unit V s
           ==> (beal_klein_geo_small V (s * x) <=> beal_klein_geo_small V x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[BEAL_KLEIN_GEO_UNIT_ALT] THEN STRIP_TAC THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `x = (s * x) * inv s` SUBST1_TAC THENL
     [UNDISCH_TAC `~(s = &0)` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC BEAL_KLEIN_GEO_SMALL_MUL THEN ASM_REWRITE_TAC[]];
    ASM_SMT_TAC[BEAL_KLEIN_GEO_SMALL_MUL]]);;

let BEAL_KLEIN_GEOMETRY_VAL_SMALL_POW = prove
 (`!V a n. valuation_subring real_ring V /\ a IN V /\
           beal_klein_geo_small V (a pow n)
           ==> beal_klein_geo_small V a`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[real_pow;
    BEAL_KLEIN_GEOMETRY_VAL_NOT_SMALL_1; BEAL_KLEIN_GEO_SMALL_PRIME;
    BEAL_KLEIN_GEOMETRY_VAL_IN_POW]);;

let BEAL_KLEIN_GEOMETRY_VAL_SMALL_NEG = prove
 (`!V a. valuation_subring real_ring V
         ==> (beal_klein_geo_small V (--a) <=> beal_klein_geo_small V a)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `a = --a * -- &1` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC];
    SUBGOAL_THEN `--a = a * -- &1` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC]] THEN
  ASM_SMT_TAC[BEAL_KLEIN_GEO_SMALL_MUL; BEAL_KLEIN_GEOMETRY_VAL_IN_NEG;
    BEAL_KLEIN_GEOMETRY_VAL_IN_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The integers are in V.                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_GEO_VALCAST = prove
 (`!V (n:int). valuation_subring real_ring V ==> real_of_int n IN V`,
  ASM_SMT_TAC[INT_IMAGE; int_neg_th; int_of_num_th;
    BEAL_KLEIN_GEOMETRY_VAL_IN_NEG; BEAL_KLEIN_GEOMETRY_VAL_IN_NUM]);;

let BEAL_KLEIN_GEOMETRY_VAL_IN_INTEGER = prove
 (`!V x. valuation_subring real_ring V /\ integer x ==> x IN V`,
  ASM_SMT_TAC[REAL_OF_INT_OF_REAL; BEAL_KLEIN_GEO_VALCAST]);;

(* ------------------------------------------------------------------------- *)
(* Tools. The residue field of V is replaced by congruences modulo the       *)
(* maximal ideal: beal_klein_geometry_val_cong V a b says that a and b are   *)
(* in V and a - b is small. It is compatible with the ring operations, so    *)
(* that a polynomial expression can be reduced modulo the maximal ideal by   *)
(* replacing subterms by congruent ones (small ones by 0):                   *)
(*   BEAL_KLEIN_GEOMETRY_VAL_IN_TAC      proves a goal p IN V;               *)
(*   BEAL_KLEIN_GEOMETRY_VAL_REDUCE_THEN ttac th   from th: small V p calls  *)
(*                                       ttac on small V p0, p0 the reduced  *)
(*                                       expression (not normalized);        *)
(*   BEAL_KLEIN_GEOMETRY_VAL_SMALL_TAC   proves a goal small V p when p0     *)
(*                                       normalizes to 0.                    *)
(* Here p is built from +, -, *, pow, negation, numerals and casts of        *)
(* integers; the other subterms (and any subterm that occurs in an           *)
(* assumption) are atoms, which must be in V by an assumption x IN V, small  *)
(* V x, unit V x or cong V x y; the assumptions small V x and cong V x y     *)
(* say what is replaced. The assumption valuation_subring real_ring V must   *)
(* be present.                                                               *)
(* ------------------------------------------------------------------------- *)

let beal_klein_geometry_val_cong = new_definition
 `beal_klein_geometry_val_cong (V:real->bool) (a:real) (b:real) <=>
        a IN V /\ b IN V /\ beal_klein_geo_small V (a - b)`;;

let BEAL_KLEIN_GEOMETRY_VAL_CONG_CLAUSES = prove
 (`!V. valuation_subring real_ring V
       ==> (!a. a IN V ==> beal_klein_geometry_val_cong V a a) /\
           (!a. beal_klein_geo_small V a
                ==> beal_klein_geometry_val_cong V a (&0)) /\
           (!a a'. beal_klein_geometry_val_cong V a a'
                   ==> beal_klein_geometry_val_cong V (--a) (--a')) /\
           (!a a' b b'.
                beal_klein_geometry_val_cong V a a' /\
                beal_klein_geometry_val_cong V b b'
                ==> beal_klein_geometry_val_cong V (a + b) (a' + b')) /\
           (!a a' b b'.
                beal_klein_geometry_val_cong V a a' /\
                beal_klein_geometry_val_cong V b b'
                ==> beal_klein_geometry_val_cong V (a - b) (a' - b')) /\
           (!a a' b b'.
                beal_klein_geometry_val_cong V a a' /\
                beal_klein_geometry_val_cong V b b'
                ==> beal_klein_geometry_val_cong V (a * b) (a' * b')) /\
           (!a a' n. beal_klein_geometry_val_cong V a a'
                     ==> beal_klein_geometry_val_cong V (a pow n) (a' pow n))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a a' b b'. beal_klein_geometry_val_cong V a a' /\
                beal_klein_geometry_val_cong V b b'
                ==> beal_klein_geometry_val_cong V (a * b) (a' * b')`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_klein_geometry_val_cong] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_MUL;
      REAL_ARITH `a * b - a' * b':real = (a - a') * b + (b - b') * a'`] THEN
    ASM_SMT_TAC[BEAL_KLEIN_GEO_SMALL_ADD; BEAL_KLEIN_GEO_SMALL_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_klein_geometry_val_cong] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_SUB_REFL; BEAL_KLEIN_GEOMETRY_VAL_SMALL_0];
    ASM_SIMP_TAC[REAL_SUB_RZERO; BEAL_KLEIN_GEOMETRY_VAL_IN_NUM;
      beal_klein_geo_small];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_NEG;
      REAL_ARITH `--a - --a':real = (a - a') * -- &1`] THEN
    ASM_SMT_TAC[BEAL_KLEIN_GEO_SMALL_MUL; BEAL_KLEIN_GEOMETRY_VAL_IN_NEG;
      BEAL_KLEIN_GEOMETRY_VAL_IN_NUM];
    ASM_SMT_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_ADD; BEAL_KLEIN_GEO_SMALL_ADD];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_SUB;
      REAL_ARITH `(a - b) - (a' - b'):real = (a - a') + (b - b') * -- &1`] THEN
    ASM_SMT_TAC[BEAL_KLEIN_GEO_SMALL_ADD; BEAL_KLEIN_GEO_SMALL_MUL;
      BEAL_KLEIN_GEOMETRY_VAL_IN_NEG; BEAL_KLEIN_GEOMETRY_VAL_IN_NUM];
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM;
      GSYM beal_klein_geometry_val_cong] THEN DISCH_TAC THEN
    INDUCT_TAC THEN REWRITE_TAC[real_pow] THENL
     [ASM_SMT_TAC[beal_klein_geometry_val_cong;
       BEAL_KLEIN_GEOMETRY_VAL_SMALL_0; BEAL_KLEIN_GEOMETRY_VAL_IN_NUM];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let BEAL_KLEIN_GEOMETRY_VAL_CONG_SMALL = prove
 (`!V a b. valuation_subring real_ring V /\
           beal_klein_geometry_val_cong V a b
           ==> (beal_klein_geo_small V a <=> beal_klein_geo_small V b)`,
  REWRITE_TAC[beal_klein_geometry_val_cong] THEN REPEAT STRIP_TAC THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `b:real = a + (a - b) * -- &1` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC];
    SUBGOAL_THEN `a:real = b + (a - b)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC]] THEN
  ASM_SMT_TAC[BEAL_KLEIN_GEO_SMALL_ADD; BEAL_KLEIN_GEO_SMALL_MUL;
    BEAL_KLEIN_GEOMETRY_VAL_IN_NEG; BEAL_KLEIN_GEOMETRY_VAL_IN_NUM]);;

let BEAL_KLEIN_GEOMETRY_VAL_CONG_IN = prove
 (`!V a b. beal_klein_geometry_val_cong V a b ==> a IN V /\ b IN V`,
  SIMP_TAC[beal_klein_geometry_val_cong]);;

(* From vth: valuation_subring real_ring V and theorems a IN V, the theorem  *)
(* tm IN V.                                                                  *)

let BEAL_KLEIN_GEOMETRY_VAL_IN_RULE =
  let pth = BEAL_KLEIN_GEOMETRY_VAL_IN_CLAUSES
  and ith = BEAL_KLEIN_GEO_VALCAST in
  fun vth ins ->
    let cl = CONJUNCTS(MATCH_MP pth vth) in
    let cneg = el 2 cl and cadd = el 3 cl and csub = el 4 cl
    and cmul = el 5 cl and cpow = el 6 cl and cnum = el 7 cl
    and cint = MATCH_MP ith vth in
    let rec inrule tm =
      try find (fun th -> aconv (rand(rator(concl th))) tm) ins
      with Failure _ ->
        match tm with
          Comb(Const("real_of_num",_),n) -> SPEC n cnum
        | Comb(Const("real_of_int",_),n) -> SPEC n cint
        | Comb(Const("real_neg",_),x) -> MATCH_MP cneg (inrule x)
        | Comb(Comb(Const("real_add",_),x),y) ->
              MATCH_MP cadd (CONJ (inrule x) (inrule y))
        | Comb(Comb(Const("real_sub",_),x),y) ->
              MATCH_MP csub (CONJ (inrule x) (inrule y))
        | Comb(Comb(Const("real_mul",_),x),y) ->
              MATCH_MP cmul (CONJ (inrule x) (inrule y))
        | Comb(Comb(Const("real_pow",_),x),n) ->
              SPEC n (MATCH_MP cpow (inrule x))
        | _ -> failwith "BEAL_KLEIN_GEOMETRY_VAL_IN_RULE" in
    inrule;;

(* With theorems cong V a a' in addition: the theorem cong V tm tm', where   *)
(* tm' is tm with every a replaced by a'.                                    *)

let BEAL_KLEIN_GEOMETRY_VAL_CONG_RULE =
  let pth = BEAL_KLEIN_GEOMETRY_VAL_CONG_CLAUSES in
  fun vth ins congs ->
    let inrule = BEAL_KLEIN_GEOMETRY_VAL_IN_RULE vth ins in
    let cl = CONJUNCTS(MATCH_MP pth vth) in
    let crefl = el 0 cl and cneg = el 2 cl and cadd = el 3 cl
    and csub = el 4 cl and cmul = el 5 cl and cpow = el 6 cl in
    let rec crule tm =
      try find (fun th -> aconv (rand(rator(concl th))) tm) congs
      with Failure _ ->
        match tm with
          Comb(Const("real_neg",_),x) -> MATCH_MP cneg (crule x)
        | Comb(Comb(Const("real_add",_),x),y) ->
              MATCH_MP cadd (CONJ (crule x) (crule y))
        | Comb(Comb(Const("real_sub",_),x),y) ->
              MATCH_MP csub (CONJ (crule x) (crule y))
        | Comb(Comb(Const("real_mul",_),x),y) ->
              MATCH_MP cmul (CONJ (crule x) (crule y))
        | Comb(Comb(Const("real_pow",_),x),n) ->
              SPEC n (MATCH_MP cpow (crule x))
        | _ -> MATCH_MP crefl (inrule tm) in
    crule;;

(* The facts about V among the assumptions of a goal.                        *)

let BEAL_KLEIN_GEOMETRY_VAL_FACTS =
  let vtm = `valuation_subring real_ring`
  and sth = BEAL_KLEIN_GEOMETRY_VAL_SMALL_IN
  and uth = BEAL_KLEIN_GEOMETRY_VAL_UNIT_IN
  and cth = BEAL_KLEIN_GEOMETRY_VAL_CONG_IN
  and pth = BEAL_KLEIN_GEOMETRY_VAL_CONG_CLAUSES in
  fun (asl:(string * thm) list) v ->
    let vth =
      snd(find (fun (_,th) -> aconv (concl th) (mk_comb(vtm,v))) asl) in
    let csmall = el 1 (CONJUNCTS(MATCH_MP pth vth)) in
    let ins = itlist (fun (_,th) acc ->
        match concl th with
          Comb(Comb(Const("IN",_),_),v') when aconv v' v -> th::acc
        | Comb(Comb(Const("beal_klein_geo_small",_),v'),_) when aconv v' v ->
              (MATCH_MP sth th)::acc
        | Comb(Comb(Const("beal_klein_geo_unit",_),v'),_) when aconv v' v ->
              (MATCH_MP uth th)::acc
        | Comb(Comb(Comb(Const("beal_klein_geometry_val_cong",_),v'),_),_)
          when aconv v' v ->
              let th' = MATCH_MP cth th in
              (CONJUNCT1 th')::(CONJUNCT2 th')::acc
        | _ -> acc) asl []
    and congs = itlist (fun (_,th) acc ->
        match concl th with
          Comb(Comb(Const("beal_klein_geo_small",_),v'),_) when aconv v' v ->
              (MATCH_MP csmall th)::acc
        | Comb(Comb(Comb(Const("beal_klein_geometry_val_cong",_),v'),_),_)
          when aconv v' v -> th::acc
        | _ -> acc) asl [] in
    vth,ins,congs;;

let (BEAL_KLEIN_GEOMETRY_VAL_IN_TAC:tactic) =
  fun (asl,w) ->
    let vth,ins,_ = BEAL_KLEIN_GEOMETRY_VAL_FACTS asl (rand w) in
    ACCEPT_TAC
     (BEAL_KLEIN_GEOMETRY_VAL_IN_RULE vth ins (rand(rator w))) (asl,w);;

let (BEAL_KLEIN_GEOMETRY_VAL_REDUCE_THEN:thm_tactic->thm_tactic) =
  let pth = BEAL_KLEIN_GEOMETRY_VAL_CONG_SMALL in
  fun ttac th (asl,w) ->
    let v = rand(rator(concl th)) and p = rand(concl th) in
    let vth,ins,congs = BEAL_KLEIN_GEOMETRY_VAL_FACTS asl v in
    let cth = BEAL_KLEIN_GEOMETRY_VAL_CONG_RULE vth ins congs p in
    ttac (EQ_MP (MATCH_MP pth (CONJ vth cth)) th) (asl,w);;

let (BEAL_KLEIN_GEOMETRY_VAL_SMALL_TAC:tactic) =
  let pth = BEAL_KLEIN_GEOMETRY_VAL_CONG_SMALL
  and zth = BEAL_KLEIN_GEOMETRY_VAL_SMALL_0 in
  fun (asl,w) ->
    let v = rand(rator w) and p = rand w in
    let vth,ins,congs = BEAL_KLEIN_GEOMETRY_VAL_FACTS asl v in
    let cth = BEAL_KLEIN_GEOMETRY_VAL_CONG_RULE vth ins congs p in
    let eth = MATCH_MP pth (CONJ vth cth) in
    let nth = REAL_POLY_CONV (rand(concl cth)) in
    if not(rand(concl nth) = `&0`)
    then failwith "BEAL_KLEIN_GEOMETRY_VAL_SMALL_TAC" else
    ACCEPT_TAC
     (EQ_MP (SYM eth)
            (EQ_MP (SYM(AP_TERM (rator w) nth)) (MATCH_MP zth vth))) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Sizes of vectors; reduction modulo the maximal ideal; roots of cubics.    *)
(* ------------------------------------------------------------------------- *)

(* The law size V (s v) = nu s * size V v, compared with 1.                  *)

let BEAL_KLEIN_GEO_SIZE_SCALE_LE = prove
 (`!V s v. valuation_subring real_ring V /\ s IN V /\ beal_klein_geo_size_le V
   v
           ==> beal_klein_geo_size_le V (beal_klein_vec_scale s v)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_geo_size_le; beal_klein_vec_scale;
              BEAL_KLEIN_GEO_VALUATION_SUBRING_REAL] THEN MESON_TAC[]);;

let BEAL_KLEIN_GEO_SIZE_SCALE_UNIT = prove
 (`!V s v. valuation_subring real_ring V /\ beal_klein_geo_unit V s
           ==> (beal_klein_geo_size_le V (beal_klein_vec_scale s v) <=>
             beal_klein_geo_size_le V v) /\
               (beal_klein_geo_size_lt V (beal_klein_vec_scale s v) <=>
                 beal_klein_geo_size_lt V v)`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; beal_klein_geo_size_lt; beal_klein_geo_size_le;
    beal_klein_vec_scale; BEAL_KLEIN_GEOMETRY_VAL_UNIT_MUL_IN;
    BEAL_KLEIN_GEOMETRY_VAL_UNIT_MUL_SMALL]);;

(* For nu s <= 1: size V (data (s x)) <= nu s * size V (data x), compared    *)
(* with 1.                                                                   *)

let BEAL_KLEIN_GEO_SIZE_DATA_SCALE_LT = prove
 (`!V s x. valuation_subring real_ring V /\ s IN V /\
           beal_klein_geo_size_lt V (beal_klein_geo_data x)
           ==> beal_klein_geo_size_lt V (beal_klein_geo_data
             (beal_klein_vec_scale s x))`,
  REWRITE_TAC[BEAL_KLEIN_GEO_DATA_SCALE; beal_klein_geo_data;
    beal_klein_geo_size_lt] THEN
  REPEAT STRIP_TAC THEN BEAL_KLEIN_GEOMETRY_VAL_SMALL_TAC);;

let BEAL_KLEIN_GEO_SIZE_DATA_SCALE_SMALL = prove
 (`!V s x. valuation_subring real_ring V /\ beal_klein_geo_small V s /\
           beal_klein_geo_size_le V (beal_klein_geo_data x)
           ==> beal_klein_geo_size_lt V (beal_klein_geo_data
             (beal_klein_vec_scale s x))`,
  REWRITE_TAC[BEAL_KLEIN_GEO_DATA_SCALE; beal_klein_geo_data;
    beal_klein_geo_size_lt; beal_klein_geo_size_le] THEN
  REPEAT STRIP_TAC THEN BEAL_KLEIN_GEOMETRY_VAL_SMALL_TAC);;

let BEAL_KLEIN_GEO_SIZE_ADD = prove
 (`!V x y. valuation_subring real_ring V /\ beal_klein_geo_size_le V x /\
   beal_klein_geo_size_le V y
           ==> beal_klein_geo_size_le V (beal_klein_vec_add x y)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_geo_size_le; beal_klein_vec_add;
              BEAL_KLEIN_GEO_VALUATION_SUBRING_REAL] THEN MESON_TAC[]);;

let BEAL_KLEIN_GEO_SIZE_DATA = prove
 (`!V x. valuation_subring real_ring V /\ beal_klein_geo_size_le V x
         ==> beal_klein_geo_size_le V (beal_klein_geo_data x)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_geo_data;
              beal_klein_geo_size_le] THEN
  REWRITE_TAC(BEAL_KLEIN_PHYS_DEFS @ BEAL_KLEIN_MAT_DEFS @
              BEAL_KLEIN_VEC_DEFS) THEN
  REPEAT STRIP_TAC THEN BEAL_KLEIN_GEOMETRY_VAL_IN_TAC);;

(* K and T are invariant under the cyclic permutation of the coordinates;    *)
(* if x is small and K, T are small at (x,y,z), then y or z is small since   *)
(* K = y^3 z modulo x, and then both are, since T = -z^14 modulo x, y and    *)
(* T = -y^14 modulo x, z.                                                    *)

let BEAL_KLEIN_GEOMETRY_VAL_DATA_CYCLIC = prove
 (`!x y z. beal_klein_phys_bigk (y,z,x) = beal_klein_phys_bigk (x,y,z) /\
           beal_klein_phys_bigt (y,z,x) = beal_klein_phys_bigt (x,y,z)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC(BEAL_KLEIN_PHYS_DEFS @ BEAL_KLEIN_MAT_DEFS @
              BEAL_KLEIN_VEC_DEFS) THEN
  CONJ_TAC THEN CONV_TAC REAL_RING);;

let BEAL_KLEIN_GEOMETRY_VAL_COORDS_LEMMA = prove
 (`!V x y z.
        valuation_subring real_ring V /\ x IN V /\ y IN V /\ z IN V /\
        beal_klein_geo_small V x /\
        beal_klein_geo_small V (beal_klein_phys_bigk (x,y,z)) /\
        beal_klein_geo_small V (beal_klein_phys_bigt (x,y,z))
        ==> beal_klein_geo_small V y /\ beal_klein_geo_small V z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC(BEAL_KLEIN_PHYS_DEFS @ BEAL_KLEIN_MAT_DEFS @
              BEAL_KLEIN_VEC_DEFS) THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (BEAL_KLEIN_GEOMETRY_VAL_REDUCE_THEN
     (ASSUME_TAC o CONV_RULE(RAND_CONV REAL_POLY_CONV))) MP_TAC) THEN
  MP_TAC(SPECL [`V:real->bool`; `y pow 3`; `z:real`]
    BEAL_KLEIN_GEO_SMALL_PRIME) THEN
  ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_POW] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [SUBGOAL_THEN `beal_klein_geo_small V y` ASSUME_TAC THENL
     [ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_VAL_SMALL_POW];
      ALL_TAC];
    ALL_TAC] THEN
  DISCH_THEN(BEAL_KLEIN_GEOMETRY_VAL_REDUCE_THEN
   (MP_TAC o CONV_RULE(RAND_CONV REAL_POLY_CONV))) THEN
  ASM_SMT_TAC[BEAL_KLEIN_GEOMETRY_VAL_SMALL_NEG;
    BEAL_KLEIN_GEOMETRY_VAL_SMALL_POW]);;

(* A vector of V^3, not zero modulo the maximal ideal, at which K, h, T      *)
(* vanish modulo the maximal ideal, has three unit coordinates.              *)

let BEAL_KLEIN_GEO_UNIT_COORDS = prove
 (`!V x y z.
        valuation_subring real_ring V /\
        beal_klein_geo_size_le V (x,y,z) /\ ~(beal_klein_geo_size_lt V
          (x,y,z)) /\
        beal_klein_geo_size_lt V (beal_klein_geo_data (x,y,z))
        ==> beal_klein_geo_unit V x /\ beal_klein_geo_unit V y /\
          beal_klein_geo_unit V z`,
  ASM_SMT_TAC[beal_klein_geo_data; beal_klein_geo_size_le;
    beal_klein_geo_size_lt; BEAL_KLEIN_GEOMETRY_VAL_UNIT_EQ;
    BEAL_KLEIN_GEOMETRY_VAL_COORDS_LEMMA;
      BEAL_KLEIN_GEOMETRY_VAL_DATA_CYCLIC]);;

(* When 7 is small, a common zero of K, h, T modulo the maximal ideal has    *)
(* z = 4 x modulo the maximal ideal.                                         *)

let BEAL_KLEIN_GEO_LINE = prove
 (`!V x y z.
        valuation_subring real_ring V /\ beal_klein_geo_small V (&7) /\
        beal_klein_geo_size_le V (x,y,z) /\ beal_klein_geo_size_lt V
          (beal_klein_geo_data (x,y,z))
        ==> beal_klein_geo_small V (z - &4 * x)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `beal_klein_geo_size_lt V (x,y,z)` THENL
   [POP_ASSUM MP_TAC THEN REWRITE_TAC[beal_klein_geo_size_lt] THEN
    STRIP_TAC THEN BEAL_KLEIN_GEOMETRY_VAL_SMALL_TAC;
    ALL_TAC] THEN
  (* The coordinates are units: i = 1/x, k = 1/z, and the chart              *)
  (* (1,b w^3,w) = i (x,y,z) with w = z/x, j = 1/w, b = (y/x)/w^3.           *)
  MP_TAC(SPEC_ALL BEAL_KLEIN_GEO_UNIT_COORDS) THEN
  ASM_REWRITE_TAC[beal_klein_geo_unit] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `i:real` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1)
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC)))) THEN
  UNDISCH_TAC `beal_klein_geo_size_lt V (beal_klein_geo_data (x,y,z))` THEN
  REWRITE_TAC[beal_klein_geo_size_lt; beal_klein_geo_data] THEN STRIP_TAC THEN
  ABBREV_TAC `w = i * z:real` THEN ABBREV_TAC `j = x * k:real` THEN
  ABBREV_TAC `b = i * y * j pow 3` THEN
  SUBGOAL_THEN `(w:real) IN V /\ (j:real) IN V /\ (b:real) IN V`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["b"; "j"; "w"] THEN
    REPEAT CONJ_TAC THEN BEAL_KLEIN_GEOMETRY_VAL_IN_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `w * j = &1` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["j"; "w"] THEN
    UNDISCH_TAC `x * i = &1` THEN UNDISCH_TAC `z * k = &1` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_klein_vec_scale i (x,y,z) = (&1,b * w pow 3,w)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_klein_vec_scale; PAIR_EQ] THEN
    EXPAND_TAC "b" THEN
    UNDISCH_TAC `x * i = &1` THEN UNDISCH_TAC `w * j = &1` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  (* K gives e = 1 + b + b^3 w^7 = 0, then h gives H b e = 0, modulo the     *)
  (* maximal ideal.                                                          *)
  SUBGOAL_THEN `beal_klein_geo_small V (&1 + b + b pow 3 * w pow 7)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `&1 + b + b pow 3 * w pow 7 =
      (i pow 4 * beal_klein_phys_bigk (x,y,z)) * j pow 3`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM BEAL_KLEIN_GEO_K_SCALE; BEAL_KLEIN_GEO_K_CHART] THEN
      UNDISCH_TAC `w * j = &1` THEN CONV_TAC REAL_RING;
      BEAL_KLEIN_GEOMETRY_VAL_SMALL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_klein_geo_small V
     (beal_klein_geo_bigh b (&1 + b + b pow 3 * w pow 7))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `beal_klein_geo_bigh b (&1 + b + b pow 3 * w pow 7) =
      --(b pow 2 * i pow 6 * beal_klein_phys_h (x,y,z)) * j`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM BEAL_KLEIN_GEO_H_SCALE; BEAL_KLEIN_GEO_H_CHART] THEN
      UNDISCH_TAC `w * j = &1` THEN CONV_TAC REAL_RING;
      BEAL_KLEIN_GEOMETRY_VAL_SMALL_TAC];
    ALL_TAC] THEN
  (* H b 0 = (b - 2)^3 modulo 7, so b = 2.                                   *)
  SUBGOAL_THEN `beal_klein_geo_small V (b - &2)` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_KLEIN_GEOMETRY_VAL_SMALL_POW THEN EXISTS_TAC `3` THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [BEAL_KLEIN_GEOMETRY_VAL_IN_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(b - &2) pow 3 =
      beal_klein_geo_bigh b (&1 + b + b pow 3 * w pow 7) -
      (&1 + b + b pow 3 * w pow 7) * (-- &2 * b pow 2 - &7 * b + &1) -
      b * (&1 + b + b pow 3 * w pow 7) pow 2 -
      &7 * (&2 * b pow 2 - b + &1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[beal_klein_geo_bigh] THEN CONV_TAC REAL_RING;
      BEAL_KLEIN_GEOMETRY_VAL_SMALL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_klein_geometry_val_cong V b (&2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_klein_geometry_val_cong;
                 BEAL_KLEIN_GEOMETRY_VAL_IN_NUM];
    ALL_TAC] THEN
  (* Then e = 3 + 8 w^7 = (w - 4)^7 modulo 7, so w = 4.                      *)
  UNDISCH_TAC `beal_klein_geo_small V (&1 + b + b pow 3 * w pow 7)` THEN
  DISCH_THEN(BEAL_KLEIN_GEOMETRY_VAL_REDUCE_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `beal_klein_geo_small V (w - &4)` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_KLEIN_GEOMETRY_VAL_SMALL_POW THEN EXISTS_TAC `7` THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [BEAL_KLEIN_GEOMETRY_VAL_IN_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(w - &4) pow 7 =
      (&1 + &2 + &2 pow 3 * w pow 7) +
      &7 * (-- &1 * w pow 7 - &4 * w pow 6 + &48 * w pow 5 - &320 * w pow 4 +
            &1280 * w pow 3 - &3072 * w pow 2 + &4096 * w - &2341)`
    SUBST1_TAC THENL
     [CONV_TAC REAL_RING; BEAL_KLEIN_GEOMETRY_VAL_SMALL_TAC];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_KLEIN_GEO_SMALL_MUL]);;

(* V contains the roots of monic cubics over V.                              *)

let BEAL_KLEIN_GEO_VAL_CUBIC = prove
 (`!V a b c r.
        valuation_subring real_ring V /\ a IN V /\ b IN V /\ c IN V /\
        beal_klein_geo_cubic a b c r IN V
        ==> r IN V`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(r:real) IN V` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(r = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN `inv r IN V` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_OR_INV]; ALL_TAC] THEN
  UNDISCH_TAC `~((r:real) IN V)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `r = beal_klein_geo_cubic a b c r * inv r pow 2 - a - b * inv r -
        c * inv r pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_klein_geo_cubic] THEN UNDISCH_TAC `~(r = &0)` THEN
    CONV_TAC REAL_FIELD;
    BEAL_KLEIN_GEOMETRY_VAL_IN_TAC]);;

let BEAL_KLEIN_GEO_VAL_P = prove
 (`!V P. valuation_subring real_ring V /\ P pow 3 = &7 ==> P IN V`,
  ASM_SMT_TAC[BEAL_KLEIN_GEO_VAL_CUBIC; beal_klein_geo_cubic;
    BEAL_KLEIN_GEOMETRY_VAL_IN_NUM; REAL_ADD_RID]);;

(* Along E = 0 the rescaled polynomials have no common zero modulo the       *)
(* maximal ideal.                                                            *)

let BEAL_KLEIN_GEO_RES_BEZOUT = prove
 (`!V P E r.
        valuation_subring real_ring V /\ P pow 3 = &7 /\
        beal_klein_geo_small V E /\ beal_klein_geo_small V
          (beal_klein_geo_hbar P r E) /\
        beal_klein_geo_small V (beal_klein_geo_sbar P r E)
        ==> F`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(P:real) IN V` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_KLEIN_GEO_VAL_P]; ALL_TAC] THEN
  SUBGOAL_THEN `(r:real) IN V` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_KLEIN_GEO_VAL_CUBIC THEN
    MAP_EVERY EXISTS_TAC
     [`&2 * P - &2 * E * P pow 2`; `P pow 2 - &15 * E + &7 * E pow 2 * P`;
      `&1 - &3 * E * P + &2 * E pow 2 * P pow 2`] THEN
    ASM_REWRITE_TAC[GSYM beal_klein_geo_hbar] THEN
    REPEAT CONJ_TAC THEN BEAL_KLEIN_GEOMETRY_VAL_IN_TAC;
    ALL_TAC] THEN
  (* Modulo the maximal ideal E = 0.                                         *)
  SUBGOAL_THEN
   `beal_klein_geo_small V (beal_klein_geo_hbar P r (&0)) /\
    beal_klein_geo_small V (beal_klein_geo_sbar P r (&0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `beal_klein_geo_small V (beal_klein_geo_hbar P r E)`;
      UNDISCH_TAC `beal_klein_geo_small V (beal_klein_geo_sbar P r E)`] THEN
    REWRITE_TAC[beal_klein_geo_hbar; beal_klein_geo_cubic;
                beal_klein_geo_sbar] THEN
    DISCH_THEN(BEAL_KLEIN_GEOMETRY_VAL_REDUCE_THEN MP_TAC) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_klein_geo_bezh P r IN V /\ beal_klein_geo_bezs P r IN V`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[beal_klein_geo_bezh; beal_klein_geo_bezs] THEN
    CONJ_TAC THEN BEAL_KLEIN_GEOMETRY_VAL_IN_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_KLEIN_GEOMETRY_VAL_NOT_SMALL_1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_KLEIN_GEO_BEZOUT_EXPLICIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  BEAL_KLEIN_GEOMETRY_VAL_SMALL_TAC);;
