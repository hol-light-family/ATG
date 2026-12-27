(* ========================================================================= *)
(* Translating a block of variables: a power series in the variables X + Y   *)
(* is sliced by its Y-degree, each slice being a monomial with coefficient   *)
(* a series in X; translating the Y variables of each slice and adding back  *)
(* up (coefficientwise) gives the shifted series, with the coefficient       *)
(* identity with binomial multipliers (RH_SLICES_HAS_SHIFT_COEFF_FORMULA).   *)
(*                                                                           *)
(* Encoding. Power series and polynomials are those of Library/ringtheory.ml *)
(* as in RH/rh_pressure_split.ml: over a ring k:K ring the series in the     *)
(* variables of type V are powser_ring k (:V); the polynomials in Y with     *)
(* series in X as coefficients are poly_ring (powser_ring k (:X)) (:Y)       *)
(* (functions (Y->num)->(X->num)->K); the coefficient of FF at m is FF m;    *)
(* the multi-index on X + Y with the parts d and e is                        *)
(* rh_series_blocks_sum_index (d,e); the renaming of the variables by INL    *)
(* is rh_mv_rename k INL; the translation of the variables of a polynomial   *)
(* and the monomials are tr_mv_polynomial_translate                          *)
(* (Tensor/tr_shared_mv_polynomial_hasse.ml) and tr_mv_polynomial_monomial   *)
(* (Tensor/tr_shared_mv_polynomial_coefficient.ml); the binomial coefficient *)
(* of multi-indices is tr_finsupp_choose, the sum of the multi-indices e     *)
(* and j is monomial_mul e j, the product over a multi-index j is the ring   *)
(* product over monomial_vars j.                                             *)
(*  - The embedding of the Y-polynomials into the series is rh_slices_embed  *)
(*    (rh_series_blocks_sum_equiv_right_symm of RH/rh_pressure_split.ml; a   *)
(*    polynomial is a series), the slice is rh_slices_slice                  *)
(*    (rh_series_blocks_sum_equiv_right, then a coefficient).                *)
(*  - Topology. K has the discrete topology (the only case that              *)
(*    RH/rh_pressure_bose_shift_cost.ml and                                  *)
(*    RH/rh_pressure_bose_substitute.ml need), so the sums of series         *)
(*    (coefficientwise) are encoded for discrete K: rh_slices_has_sum k f a  *)
(*    says that f (on finitely supported multi-indices) has finite support   *)
(*    and sum a. The shift predicate is rh_slices_has_shift k a FF GG: for   *)
(*    every finitely supported monomial m, the family of the m-coefficients  *)
(*    of the translated slices of FF has sum GG m.                           *)
(*  - Hypotheses. X need not be finite (rh_mv_rename k INL needs no          *)
(*    finiteness). Series and polynomial arguments are in the carriers and   *)
(*    the shifts a y are series. RH_SLICES_EMBED says that                   *)
(*    rh_slices_embed is a ring homomorphism. The series are called FF, GG   *)
(*    (F is a HOL constant).                                                 *)
(*                                                                           *)
(* Auxiliary. RH_SLICES_RIGHT_SYMM and RH_SLICES_SYMM_RIGHT                  *)
(* (rh_series_blocks_sum_equiv_right and its inverse; they stand in          *)
(* RH/rh_pressure_split.ml),                                                 *)
(* RH_SLICES_SLICE_MUL_RENAME (the slice of a product with a renamed         *)
(* series; with RH_SLICES_RENAME_IN) and RH_SLICES_POLY_AS_SUM (a polynomial *)
(* as the sum of its monomials; with the coefficient of a finite sum of      *)
(* series RH_SLICES_POWSER_SUM_COEFF).                                       *)
(*                                                                           *)
(* Priority: prioritize_num (monomials); ring elements are typed.            *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 18 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_shared_mv_polynomial_hasse.ml";;
needs "RH/rh_pressure_split.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Embedding Y-polynomials into series, and slices.                          *)
(* ------------------------------------------------------------------------- *)

let rh_slices_embed = new_definition
 `rh_slices_embed (p:(Y->num)->(X->num)->K) =
        rh_series_blocks_sum_equiv_right_symm p`;;

let rh_slices_slice = new_definition
 `rh_slices_slice (FF:((X+Y)->num)->K) (e:Y->num) =
        rh_series_blocks_sum_equiv_right FF e`;;

let RH_SLICES_EMBED = prove
 (`!k:K ring.
        ring_homomorphism(poly_ring (powser_ring k (:X)) (:Y),
                          powser_ring k (:X+Y))
                         (rh_slices_embed:((Y->num)->(X->num)->K)->
                                          ((X+Y)->num)->K)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!p:(Y->num)->(X->num)->K.
        p IN ring_carrier(poly_ring (powser_ring k (:X)) (:Y))
        ==> rh_slices_embed p IN ring_carrier(powser_ring k (:X+Y))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[rh_slices_embed] THEN
    MATCH_MP_TAC RH_PRESSURE_SPLIT_RIGHT_SYMM_CARRIER THEN
    UNDISCH_TAC `(p:(Y->num)->(X->num)->K) IN
                 ring_carrier(poly_ring (powser_ring k (:X)) (:Y))` THEN
    ASM_SIMP_TAC[POLY_RING; POWSER_RING; IN_ELIM_THM; RING_POLYNOMIAL_IMP_POWERSERIES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN REWRITE_TAC[POLY_RING;
    POWSER_RING] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_slices_embed; poly_0; poly_const;
      rh_series_blocks_sum_equiv_right_symm; POWSER_RING; COND_ID];
    ASM_SMT_TAC[rh_slices_embed; poly_1; RH_PRESSURE_SPLIT_RIGHT_CONST; POWSER_RING;
      RH_SLICES_SYMM_RIGHT];
    REWRITE_TAC[rh_slices_embed; poly_neg;
                rh_series_blocks_sum_equiv_right_symm; POWSER_RING];
    REWRITE_TAC[rh_slices_embed; poly_add;
                rh_series_blocks_sum_equiv_right_symm; POWSER_RING];
    MAP_EVERY X_GEN_TAC [`p:(Y->num)->(X->num)->K`; `q:(Y->num)->(X->num)->K`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `rh_slices_embed (p:(Y->num)->(X->num)->K) IN
        ring_carrier(powser_ring k (:X+Y)) /\
      rh_slices_embed (q:(Y->num)->(X->num)->K) IN
        ring_carrier(powser_ring k (:X+Y))`
    MP_TAC THENL
     [ASM_SIMP_TAC[POLY_RING];
      REWRITE_TAC[rh_slices_embed] THEN STRIP_TAC] THEN
    ASM_SMT_TAC[RH_PRESSURE_SPLIT_RIGHT_MUL; RH_SLICES_RIGHT_SYMM; RH_SLICES_SYMM_RIGHT]]);;

let RH_SLICES_COEFF_FLAT = prove
 (`!(FF:((X+Y)->num)->K) d e.
        FF (rh_series_blocks_sum_index (d,e)) = rh_slices_slice FF e d`,
  REWRITE_TAC[rh_slices_slice; RH_PRESSURE_SPLIT_RIGHT_COEFF]);;

let RH_SLICES_SLICE_EMBED = prove
 (`!(p:(Y->num)->(X->num)->K) e. rh_slices_slice (rh_slices_embed p) e = p e`,
  REWRITE_TAC[rh_slices_slice; rh_slices_embed; RH_SLICES_RIGHT_SYMM]);;

let RH_SLICES_EMBED_X = prove
 (`!(k:K ring) (y:Y).
        rh_slices_embed (poly_var (powser_ring k (:X)) y) =
        poly_var k (INR y:X+Y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_slices_embed; FUN_EQ_THM] THEN
  ONCE_REWRITE_TAC[RH_SERIES_BLOCKS_FORALL] THEN
  REWRITE_TAC[RH_PRESSURE_SPLIT_RIGHT_COEFF_SYMM] THEN
  MAP_EVERY X_GEN_TAC [`s:X->num`; `t:Y->num`] THEN
  REWRITE_TAC[poly_var] THEN
  SUBGOAL_THEN `monomial_var (INR y:X+Y) =
                rh_series_blocks_sum_index (monomial_1,monomial_var y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[monomial_var; RH_SERIES_BLOCKS_SUM_INDEX_SINGLE_RIGHT];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_SERIES_BLOCKS_SUM_INDEX_EQ; POWSER_RING; poly_1; poly_0; poly_const]);;

let RH_SLICES_EMBED_C = prove
 (`!(k:K ring) (p:(X->num)->K).
        p IN ring_carrier(powser_ring k (:X))
        ==> rh_slices_embed (poly_const (powser_ring k (:X)) p
                             :(Y->num)->(X->num)->K) =
            rh_mv_rename k (INL:X->X+Y) p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_slices_embed; FUN_EQ_THM] THEN
  ASM_SMT_TAC[RH_SERIES_BLOCKS_FORALL; RH_PRESSURE_SPLIT_RIGHT_COEFF_SYMM;
    RH_PRESSURE_SPLIT_RENAME_INL_COEFF; poly_const; POWSER_RING; poly_0]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary: slices of products with renamed series, polynomial sums.       *)
(* ------------------------------------------------------------------------- *)

let RH_SLICES_RENAME_IN = prove
 (`!(k:K ring) (Q:(X->num)->K).
        Q IN ring_carrier(powser_ring k (:X))
        ==> rh_mv_rename k (INL:X->X+Y) Q IN ring_carrier(powser_ring k (:X+Y)) /\
            rh_series_blocks_sum_equiv_right (rh_mv_rename k (INL:X->X+Y) Q) =
            poly_const (powser_ring k (:X)) Q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP RH_SLICES_EMBED_C th)]) THEN
  REWRITE_TAC[rh_slices_embed; RH_SLICES_RIGHT_SYMM] THEN
  REWRITE_TAC[GSYM rh_slices_embed] THEN
  MP_TAC(SPEC_ALL RH_SLICES_EMBED) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; POLY_RING; IN_ELIM_THM; SUBSET_UNIV;
    RING_POLYNOMIAL_CONST]);;

let RH_SLICES_SLICE_MUL_RENAME = prove
 (`!(k:K ring) (FF:((X+Y)->num)->K) Q e.
        FF IN ring_carrier(powser_ring k (:X+Y)) /\
        Q IN ring_carrier(powser_ring k (:X))
        ==> rh_slices_slice (poly_mul k FF (rh_mv_rename k (INL:X->X+Y) Q)) e =
            poly_mul k (rh_slices_slice FF e) Q`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_SLICES_RENAME_IN) THEN
  ASM_SIMP_TAC[rh_slices_slice; RH_PRESSURE_SPLIT_RIGHT_MUL] THEN
  MP_TAC(ISPECL [`k:K ring`; `FF:((X+Y)->num)->K`]
    RH_PRESSURE_SPLIT_RIGHT_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_mul (powser_ring k (:X))
      (rh_series_blocks_sum_equiv_right (FF:((X+Y)->num)->K))
      (poly_const (powser_ring k (:X)) (Q:(X->num)->K)) =
    poly_mul (powser_ring k (:X)) (poly_const (powser_ring k (:X)) Q)
      (rh_series_blocks_sum_equiv_right FF)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (powser_ring (k:K ring) (:X)) (:Y)`;
                   `rh_series_blocks_sum_equiv_right (FF:((X+Y)->num)->K)`;
                   `poly_const (powser_ring (k:K ring) (:X)) (Q:(X->num)->K):
                      (Y->num)->(X->num)->K`] RING_MUL_SYM) THEN
    ASM_REWRITE_TAC[POWSER_RING] THEN ASM_SMT_TAC[RING_POLYNOMIAL_IMP_POWERSERIES;
      RING_POLYNOMIAL_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (k:K ring) (:X)`; `Q:(X->num)->K`;
                 `rh_series_blocks_sum_equiv_right (FF:((X+Y)->num)->K)`]
    POWSER_MUL_CONST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC
     `rh_series_blocks_sum_equiv_right (FF:((X+Y)->num)->K) IN
      ring_carrier (powser_ring (powser_ring k (:X)) (:Y))` THEN
    SIMP_TAC[POWSER_RING; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `rh_series_blocks_sum_equiv_right (FF:((X+Y)->num)->K) e IN
    ring_carrier(powser_ring k (:X))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `rh_series_blocks_sum_equiv_right (FF:((X+Y)->num)->K) IN
      ring_carrier (powser_ring (powser_ring k (:X)) (:Y))` THEN
    ASM_SIMP_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_MUL_SYM; POWSER_RING]);;

let RH_SLICES_POWSER_SUM_COEFF = prove
 (`!(r:A ring) (vs:V->bool) (s:J->bool) x m.
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier(powser_ring r vs))
        ==> ring_sum (powser_ring r vs) s x m = ring_sum r s (\i. x i m)`,
  MATCH_ACCEPT_TAC RH_BOSE_POWSER_RING_SUM_COEFF);;

let RH_SLICES_POLY_AS_SUM = prove
 (`!(r:A ring) (p:(V->num)->A).
        p IN ring_carrier(poly_ring r (:V))
        ==> p = ring_sum (poly_ring r (:V)) {e | ~(p e = ring_0 r)}
                  (\e. tr_mv_polynomial_monomial r e (p e))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[GSYM RING_POLYNOMIAL]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ring_polynomial;
    ring_powerseries]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:V->num` THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_COEFF_SUM_APPLY o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; INFINITE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY; RING_SUM_DELTA; IN_ELIM_THM] THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Sums for discrete coefficients and the shift predicate.                   *)
(* ------------------------------------------------------------------------- *)

let rh_slices_has_sum = new_definition
 `rh_slices_has_sum (k:K ring) (f:(Y->num)->K) (a:K) <=>
        FINITE {e | FINITE(monomial_vars e) /\ ~(f e = ring_0 k)} /\
        ring_sum k {e | FINITE(monomial_vars e)} f = a`;;

let rh_slices_has_shift = new_definition
 `rh_slices_has_shift (k:K ring) (a:Y->(X->num)->K)
                      (FF:((X+Y)->num)->K) (GG:((X+Y)->num)->K) <=>
        !m. FINITE(monomial_vars m)
            ==> rh_slices_has_sum k
                  (\e. rh_slices_embed
                         (tr_mv_polynomial_translate (powser_ring k (:X)) a
                            (tr_mv_polynomial_monomial (powser_ring k (:X)) e
                               (rh_slices_slice FF e))) m)
                  (GG m)`;;

(* ------------------------------------------------------------------------- *)
(* The shift predicate: polynomials and the coefficient formula.             *)
(* ------------------------------------------------------------------------- *)

let RH_SLICES_HAS_SHIFT_OF_POLY = prove
 (`!(k:K ring) (a:Y->(X->num)->K) p.
        (!y. a y IN ring_carrier(powser_ring k (:X))) /\
        p IN ring_carrier(poly_ring (powser_ring k (:X)) (:Y))
        ==> rh_slices_has_shift k a (rh_slices_embed p)
              (rh_slices_embed
                 (tr_mv_polynomial_translate (powser_ring k (:X)) a p))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_slices_has_shift; rh_slices_has_sum; RH_SLICES_SLICE_EMBED] THEN
  ONCE_REWRITE_TAC[RH_SERIES_BLOCKS_FORALL] THEN
  MAP_EVERY X_GEN_TAC [`s:X->num`; `t:Y->num`] THEN DISCH_TAC THEN
  REWRITE_TAC[rh_slices_embed; RH_PRESSURE_SPLIT_RIGHT_COEFF_SYMM] THEN
  MP_TAC(ISPECL [`powser_ring (k:K ring) (:X)`; `(:Y)`;
                 `a:Y->(X->num)->K`] TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[GSYM RING_POLYNOMIAL; ring_polynomial;
    ring_powerseries]
    (ASSUME `(p:(Y->num)->(X->num)->K) IN
             ring_carrier(poly_ring (powser_ring k (:X)) (:Y))`)) THEN
  SUBGOAL_THEN
   `!e. p e = ring_0 (powser_ring (k:K ring) (:X))
        ==> tr_mv_polynomial_translate (powser_ring k (:X)) a
              (tr_mv_polynomial_monomial (powser_ring k (:X)) e
                 ((p:(Y->num)->(X->num)->K) e)) t s = ring_0 k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `tr_mv_polynomial_monomial (powser_ring (k:K ring) (:X)) (e:Y->num)
        (ring_0 (powser_ring k (:X))) =
      ring_0 (poly_ring (powser_ring k (:X)) (:Y))`
    SUBST1_TAC THENL
     [REWRITE_TAC[tr_mv_polynomial_monomial; POLY_RING; poly_0; poly_const; COND_ID];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[POLY_RING; poly_0; poly_const; COND_ID; POWSER_RING];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`;
                 `\e. tr_mv_polynomial_translate (powser_ring k (:X)) a
                        (tr_mv_polynomial_monomial (powser_ring k (:X)) e
                           ((p:(Y->num)->(X->num)->K) e)) t s`;
                 `{e | ~((p:(Y->num)->(X->num)->K) e =
                         ring_0 (powser_ring k (:X)))}`;
                 `{e:Y->num | FINITE(monomial_vars e)}`] RING_SUM_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[INFINITE];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN {e | ~((p:(Y->num)->(X->num)->K) e = ring_0 (powser_ring k (:X)))}
        ==> tr_mv_polynomial_monomial (powser_ring k (:X)) e (p e) IN
            ring_carrier(poly_ring (powser_ring k (:X)) (:Y))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; INFINITE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (k:K ring) (:X)`;
                 `p:(Y->num)->(X->num)->K`] RH_SLICES_POLY_AS_SUM) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV) [th]) THEN
  MP_TAC(ISPECL
   [`\e. tr_mv_polynomial_monomial (powser_ring (k:K ring) (:X)) e
           ((p:(Y->num)->(X->num)->K) e)`;
    `{e | ~((p:(Y->num)->(X->num)->K) e = ring_0 (powser_ring k (:X)))}`]
   (MATCH_MP (INST_TYPE [`:J`,`:K`] RING_HOMOMORPHISM_SUM) (ASSUME
     `ring_homomorphism
      (poly_ring (powser_ring k (:X)) (:Y),
       poly_ring (powser_ring k (:X)) (:Y))
      (tr_mv_polynomial_translate (powser_ring (k:K ring) (:X))
         (a:Y->(X->num)->K))`))) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier(poly_ring (powser_ring (k:K ring) (:X)) (:Y))
        ==> tr_mv_polynomial_translate (powser_ring k (:X))
              (a:Y->(X->num)->K) q IN
            ring_carrier(poly_ring (powser_ring k (:X)) (:Y))`
  (LABEL_TAC "trin") THENL
   [UNDISCH_TAC
     `ring_homomorphism
      (poly_ring (powser_ring k (:X)) (:Y),
       poly_ring (powser_ring k (:X)) (:Y))
      (tr_mv_polynomial_translate (powser_ring (k:K ring) (:X))
         (a:Y->(X->num)->K))` THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q m. q IN ring_carrier(poly_ring (powser_ring (k:K ring) (:X)) (:Y))
          ==> (q:(Y->num)->(X->num)->K) m IN ring_carrier(powser_ring k (:X))`
  (LABEL_TAC "coin") THENL
   [REWRITE_TAC[GSYM RING_POLYNOMIAL; ring_polynomial; ring_powerseries] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (k:K ring) (:X)`; `(:Y)`;
                 `{e | ~((p:(Y->num)->(X->num)->K) e =
                         ring_0 (powser_ring k (:X)))}`;
                 `tr_mv_polynomial_translate (powser_ring (k:K ring) (:X))
                    (a:Y->(X->num)->K) o
                  (\e. tr_mv_polynomial_monomial (powser_ring k (:X)) e
                         ((p:(Y->num)->(X->num)->K) e))`;
                 `t:Y->num`] TR_MV_POLYNOMIAL_COEFF_SUM_APPLY) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[o_THM];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `(:X)`;
                 `{e | ~((p:(Y->num)->(X->num)->K) e =
                         ring_0 (powser_ring k (:X)))}`;
                 `\e. (tr_mv_polynomial_translate (powser_ring (k:K ring) (:X))
                         (a:Y->(X->num)->K) o
                       (\e. tr_mv_polynomial_monomial (powser_ring k (:X)) e
                         ((p:(Y->num)->(X->num)->K) e))) e (t:Y->num)`;
                 `s:X->num`]
    RH_SLICES_POWSER_SUM_COEFF) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[o_THM];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_THM]);;

let RH_SLICES_HAS_SHIFT_COEFF_FORMULA = prove
 (`!(k:K ring) (a:Y->(X->num)->K) FF GG d e.
        (!y. a y IN ring_carrier(powser_ring k (:X))) /\
        FF IN ring_carrier(powser_ring k (:X+Y)) /\
        rh_slices_has_shift k a FF GG /\
        FINITE(monomial_vars d) /\ FINITE(monomial_vars e)
        ==> rh_slices_has_sum k
              (\j. ring_mul k
                     (poly_mul k FF
                        (rh_mv_rename k (INL:X->X+Y)
                           (ring_product (powser_ring k (:X)) (monomial_vars j)
                              (\y. ring_pow (powser_ring k (:X)) (a y) (j y))))
                        (rh_series_blocks_sum_index (d,monomial_mul e j)))
                     (ring_of_num k (tr_finsupp_choose (monomial_mul e j) e)))
              (GG (rh_series_blocks_sum_index (d,e)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `rh_series_blocks_sum_index (d:X->num,e:Y->num)` o
    REWRITE_RULE[rh_slices_has_shift]) THEN
  ASM_REWRITE_TAC[RH_SERIES_BLOCKS_FINITE_VARS; rh_slices_has_sum; rh_slices_embed;
    RH_PRESSURE_SPLIT_RIGHT_COEFF_SYMM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `FF:((X+Y)->num)->K`]
    RH_PRESSURE_SPLIT_RIGHT_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. rh_slices_slice (FF:((X+Y)->num)->K) n IN
        ring_carrier(powser_ring k (:X))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[rh_slices_slice] THEN
    UNDISCH_TAC
     `rh_series_blocks_sum_equiv_right (FF:((X+Y)->num)->K) IN
      ring_carrier (powser_ring (powser_ring k (:X)) (:Y))` THEN
    ASM_SIMP_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. FINITE(monomial_vars j)
        ==> ring_mul k
              (poly_mul k (FF:((X+Y)->num)->K)
                 (rh_mv_rename k (INL:X->X+Y)
                    (ring_product (powser_ring k (:X)) (monomial_vars j)
                       (\y. ring_pow (powser_ring k (:X))
                              ((a:Y->(X->num)->K) y) (j y))))
                 (rh_series_blocks_sum_index (d,monomial_mul e j)))
              (ring_of_num k (tr_finsupp_choose (monomial_mul e j) e)) =
            tr_mv_polynomial_translate (powser_ring k (:X)) a
              (tr_mv_polynomial_monomial (powser_ring k (:X)) (monomial_mul e j)
                 (rh_slices_slice FF (monomial_mul e j))) e d`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `j:Y->num` THEN DISCH_TAC THEN
    ABBREV_TAC `Q = ring_product (powser_ring (k:K ring) (:X)) (monomial_vars j)
                      (\y. ring_pow (powser_ring k (:X))
                             ((a:Y->(X->num)->K) y) (j y))` THEN
    SUBGOAL_THEN `(Q:(X->num)->K) IN ring_carrier(powser_ring k (:X))`
    ASSUME_TAC THENL [EXPAND_TAC "Q" THEN REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
    ASM_SIMP_TAC[RH_SLICES_COEFF_FLAT; RH_SLICES_SLICE_MUL_RENAME;
      TR_MV_POLYNOMIAL_COEFF_TRANSLATE_MONOMIAL; MONOMIAL_VARS_MUL; FINITE_UNION] THEN
    SUBGOAL_THEN `monomial_div (monomial_mul e j) (e:Y->num) = j` SUBST1_TAC THENL
     [REWRITE_TAC[monomial_div; monomial_mul; FUN_EQ_THM] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_OF_NUM; POWSER_RING_OF_NUM_MUL; RING_MUL] THEN
    REWRITE_TAC[POWSER_RING] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_OF_NUM; poly_mul; RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. FINITE(monomial_vars n) /\
        ~(n IN IMAGE (monomial_mul (e:Y->num)) {j | FINITE(monomial_vars j)})
        ==> tr_mv_polynomial_translate (powser_ring k (:X)) (a:Y->(X->num)->K)
              (tr_mv_polynomial_monomial (powser_ring k (:X)) n
                 (rh_slices_slice (FF:((X+Y)->num)->K) n)) e d = ring_0 k`
  (LABEL_TAC "van") THENL
   [X_GEN_TAC `n:Y->num` THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `?i. i IN monomial_vars e /\ (n:Y->num) i < e i`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `monomial_div (n:Y->num) e`) THEN
      REWRITE_TAC[DE_MORGAN_THM] THEN
      MATCH_MP_TAC(TAUT `(~p ==> r) /\ (~q ==> r) ==> ~p \/ ~q ==> r`) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[monomial_mul; monomial_div; FUN_EQ_THM; NOT_FORALL_THM; monomial_vars;
          IN_ELIM_THM] THEN
        MATCH_MP_TAC MONO_EXISTS THEN ARITH_TAC;
        MATCH_MP_TAC(TAUT `q ==> ~q ==> r`) THEN
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `monomial_vars (n:Y->num)` THEN
        ASM_REWRITE_TAC[SUBSET; monomial_vars; monomial_div; IN_ELIM_THM] THEN
        ARITH_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_COEFF_TRANSLATE_MONOMIAL] THEN
    ASM_SMT_TAC[tr_finsupp_choose; NPRODUCT_EQ_0; BINOM_LT; RING_OF_NUM_0; RING_MUL_LZERO;
      RING_PRODUCT; POWSER_RING; poly_0; poly_const];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y:Y->num. monomial_mul e x = monomial_mul e y ==> x = y`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[monomial_mul; FUN_EQ_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `ff = \n:Y->num. tr_mv_polynomial_translate (powser_ring k (:X))
                      (a:Y->(X->num)->K)
                      (tr_mv_polynomial_monomial (powser_ring k (:X)) n
                         (rh_slices_slice (FF:((X+Y)->num)->K) n)) e d` THEN
  SUBGOAL_THEN
   `!n. tr_mv_polynomial_translate (powser_ring k (:X)) (a:Y->(X->num)->K)
          (tr_mv_polynomial_monomial (powser_ring k (:X)) n
             (rh_slices_slice (FF:((X+Y)->num)->K) n)) e d = ff n`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [EXPAND_TAC "ff" THEN REWRITE_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{j | monomial_mul (e:Y->num) j IN
                     {n | FINITE(monomial_vars n) /\
                          ~((ff:(Y->num)->K) n = ring_0 (k:K ring))}}` THEN
    ASM_SMT_TAC[FINITE_IMAGE_INJ; MONOMIAL_VARS_MUL; FINITE_UNION];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_sum (k:K ring) {j | FINITE(monomial_vars j)} ((ff:(Y->num)->K) o
    monomial_mul (e:Y->num))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `monomial_mul (e:Y->num)`; `ff:(Y->num)->K`;
                 `{j:Y->num | FINITE(monomial_vars j)}`] RING_SUM_IMAGE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC EQ_TRANS `ring_sum (k:K ring) {n:Y->num | FINITE(monomial_vars n)} ff` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; MONOMIAL_VARS_MUL; FINITE_UNION];
    ASM_SIMP_TAC[]]);;
