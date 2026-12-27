(* ========================================================================= *)
(* Extracting a block of power-series variables with the right block         *)
(* outermost (rh_series_blocks_sum_equiv_right), useful for coefficients in  *)
(* fresh variables added to an existing system.                              *)
(*                                                                           *)
(* Encoding. Power series are those of Library/ringtheory.ml as in           *)
(* RH/rh_series_blocks.ml: over r:R ring in the variables of type V, the     *)
(* ring powser_ring r (:V) of functions from monomials V->num; the           *)
(* coefficient of f at m is f m, the constants are poly_const. The two       *)
(* blocks of variables are the types A and B (the right block is B). The     *)
(* renaming of the variables is rh_mv_rename of                              *)
(* RH/rh_pressure_bose_signal.ml.                                            *)
(*  - rh_series_blocks_sum_equiv_right is defined directly by its            *)
(*    coefficients: rh_series_blocks_sum_equiv_right f t s =                 *)
(*    f (rh_series_blocks_sum_index (s,t)), with the inverse                 *)
(*    rh_series_blocks_sum_equiv_right_symm (RH_SLICES_RIGHT_SYMM and        *)
(*    RH_SLICES_SYMM_RIGHT: the two are inverse to each other). The theorems *)
(*    RH_PRESSURE_SPLIT_RIGHT_... give the coefficients of the two maps and  *)
(*    say that they go between the carriers of powser_ring r (:A+B) and      *)
(*    powser_ring (powser_ring r (:A)) (:B), and that the first commutes     *)
(*    with the constants and with products.                                  *)
(*  - Rings are commutative rings. The rename lemma                          *)
(*    RH_PRESSURE_SPLIT_RENAME_INL_COEFF (the coefficients of a series in    *)
(*    the variables A renamed by INL) assumes the series in the carrier and  *)
(*    needs no finiteness of the variable types.                             *)
(*                                                                           *)
(* Priority: prioritize_num (monomials); ring elements are typed.            *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 24 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_series_blocks.ml";;
needs "RH/rh_pressure_bose_signal.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The right block outermost and its inverse.                                *)
(* ------------------------------------------------------------------------- *)

let rh_series_blocks_sum_equiv_right = new_definition
 `rh_series_blocks_sum_equiv_right (f:((A+B)->num)->R) =
        \t:B->num. \s:A->num. f(rh_series_blocks_sum_index (s,t))`;;

let rh_series_blocks_sum_equiv_right_symm = new_definition
 `rh_series_blocks_sum_equiv_right_symm (g:(B->num)->(A->num)->R) =
        \m:(A+B)->num. g (SND(rh_series_blocks_sum_index_inv m))
                         (FST(rh_series_blocks_sum_index_inv m))`;;

let RH_PRESSURE_SPLIT_RIGHT_EXT = prove
 (`!(f:(B->num)->(A->num)->R) g. (!t s. f t s = g t s) ==> f = g`,
  REWRITE_TAC[FUN_EQ_THM]);;

let RH_PRESSURE_SPLIT_RIGHT_COEFF = prove
 (`!(f:((A+B)->num)->R) s t.
        rh_series_blocks_sum_equiv_right f t s =
        f(rh_series_blocks_sum_index (s,t))`,
  REWRITE_TAC[rh_series_blocks_sum_equiv_right]);;

let RH_PRESSURE_SPLIT_RIGHT_COEFF_SYMM = prove
 (`!(g:(B->num)->(A->num)->R) s t.
        rh_series_blocks_sum_equiv_right_symm g
          (rh_series_blocks_sum_index (s,t)) = g t s`,
  REWRITE_TAC[rh_series_blocks_sum_equiv_right_symm;
              RH_SERIES_BLOCKS_SUM_INDEX_INV]);;

let RH_SLICES_RIGHT_SYMM = prove
 (`!(g:(Y->num)->(X->num)->K).
        rh_series_blocks_sum_equiv_right
          (rh_series_blocks_sum_equiv_right_symm g) = g`,
  GEN_TAC THEN MATCH_MP_TAC RH_PRESSURE_SPLIT_RIGHT_EXT THEN
  REWRITE_TAC[RH_PRESSURE_SPLIT_RIGHT_COEFF; RH_PRESSURE_SPLIT_RIGHT_COEFF_SYMM]);;

let RH_SLICES_SYMM_RIGHT = prove
 (`!(f:((X+Y)->num)->K).
        rh_series_blocks_sum_equiv_right_symm
          (rh_series_blocks_sum_equiv_right f) = f`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  ONCE_REWRITE_TAC[RH_SERIES_BLOCKS_FORALL] THEN
  REWRITE_TAC[RH_PRESSURE_SPLIT_RIGHT_COEFF; RH_PRESSURE_SPLIT_RIGHT_COEFF_SYMM]);;

let RH_PRESSURE_SPLIT_RIGHT_CARRIER = prove
 (`!(r:R ring) (f:((A+B)->num)->R).
        f IN ring_carrier(powser_ring r (:A+B))
        ==> rh_series_blocks_sum_equiv_right f IN
            ring_carrier(powser_ring (powser_ring r (:A)) (:B))`,
  ASM_SIMP_TAC[RH_SERIES_BLOCKS_POWSER_UNIV; ring_powerseries; POWSER_RING; POLY_0;
    INFINITE; rh_series_blocks_sum_equiv_right; RH_SERIES_BLOCKS_FINITE_VARS]);;

let RH_PRESSURE_SPLIT_RIGHT_SYMM_CARRIER = prove
 (`!(r:R ring) (g:(B->num)->(A->num)->R).
        g IN ring_carrier(powser_ring (powser_ring r (:A)) (:B))
        ==> rh_series_blocks_sum_equiv_right_symm g IN
            ring_carrier(powser_ring r (:A+B))`,
  REWRITE_TAC[RH_SERIES_BLOCKS_POWSER_UNIV; ring_powerseries; POWSER_RING;
              POLY_0; INFINITE] THEN
  ASM_SMT_TAC[RH_SERIES_BLOCKS_FORALL; RH_PRESSURE_SPLIT_RIGHT_COEFF_SYMM;
    RH_SERIES_BLOCKS_FINITE_VARS]);;

let RH_PRESSURE_SPLIT_RIGHT_TARGET_ZERO = prove
 (`!(r:R ring) (g:(B->num)->(A->num)->R) s t.
        g IN ring_carrier(powser_ring (powser_ring r (:A)) (:B)) /\
        ~(FINITE(monomial_vars s) /\ FINITE(monomial_vars t))
        ==> g t s = ring_0 r`,
  ASM_SMT_TAC[RH_SERIES_BLOCKS_POWSER_UNIV; ring_powerseries; POWSER_RING; POLY_0;
    INFINITE]);;

let RH_PRESSURE_SPLIT_RIGHT_CONST = prove
 (`!(r:R ring) c.
        rh_series_blocks_sum_equiv_right (poly_const r c:((A+B)->num)->R) =
        poly_const (powser_ring r (:A)) (poly_const r c:(A->num)->R)
        :(B->num)->(A->num)->R`,
  ASM_SMT_TAC[RH_PRESSURE_SPLIT_RIGHT_EXT; poly_const; POWSER_RING;
    rh_series_blocks_sum_equiv_right; RH_SERIES_BLOCKS_SUM_INDEX_ZERO; POLY_0]);;

let RH_PRESSURE_SPLIT_RIGHT_MUL = prove
 (`!(r:R ring) (f1:((A+B)->num)->R) f2.
        f1 IN ring_carrier(powser_ring r (:A+B)) /\
        f2 IN ring_carrier(powser_ring r (:A+B))
        ==> rh_series_blocks_sum_equiv_right (poly_mul r f1 f2) =
            poly_mul (powser_ring r (:A)) (rh_series_blocks_sum_equiv_right f1)
                                          (rh_series_blocks_sum_equiv_right f2)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP RH_PRESSURE_SPLIT_RIGHT_CARRIER
                                          (ASSUME t)))
   [`(f1:((A+B)->num)->R) IN ring_carrier(powser_ring r (:A+B))`;
    `(f2:((A+B)->num)->R) IN ring_carrier(powser_ring r (:A+B))`] THEN
  MATCH_MP_TAC RH_PRESSURE_SPLIT_RIGHT_EXT THEN
  MAP_EVERY X_GEN_TAC [`v:B->num`; `u:A->num`] THEN
  ASM_CASES_TAC `FINITE(monomial_vars(u:A->num)) /\
                 FINITE(monomial_vars(v:B->num))` THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_PRESSURE_SPLIT_RIGHT_COEFF; RH_SERIES_BLOCKS_SOURCE_ZERO;
      RH_SERIES_BLOCKS_POWSER_MUL; RH_PRESSURE_SPLIT_RIGHT_TARGET_ZERO]] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `poly_mul (powser_ring r (:A)) (rh_series_blocks_sum_equiv_right f1)
             (rh_series_blocks_sum_equiv_right f2) (v:B->num) =
    \n:A->num. ring_sum r {i1,i2 | monomial_mul i1 i2 = v}
      (\x:(B->num)#(B->num). ring_sum r {j1,j2 | monomial_mul j1 j2 = n}
         (\y:(A->num)#(A->num).
            ring_mul r ((f1:((A+B)->num)->R)
                           (rh_series_blocks_sum_index(FST y,FST x)))
                       ((f2:((A+B)->num)->R)
                           (rh_series_blocks_sum_index(SND y,SND x)))))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [poly_mul] THEN
    BETA_TAC THEN
    ASM_SIMP_TAC[POWSER_SUM; MONOMIAL_FINITE_DIVISORPAIRS; FORALL_IN_GSPEC; RING_MUL;
      POWSER_MONOMIAL_IN_CARRIER] THEN
    ABS_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[POWSER_RING; poly_mul] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC;
      RH_PRESSURE_SPLIT_RIGHT_COEFF];
    ALL_TAC] THEN
  BETA_TAC THEN REWRITE_TAC[RH_PRESSURE_SPLIT_RIGHT_COEFF] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `{i1,i2 | monomial_mul i1 i2 = (v:B->num)}`;
    `\x:(B->num)#(B->num). {j1,j2 | monomial_mul j1 j2 = (u:A->num)}`;
    `\(x:(B->num)#(B->num)) (y:(A->num)#(A->num)).
        ring_mul (r:R ring)
         ((f1:((A+B)->num)->R) (rh_series_blocks_sum_index(FST y,FST x)))
         ((f2:((A+B)->num)->R) (rh_series_blocks_sum_index(SND y,SND x)))`]
   RING_SUM_SUM_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[MONOMIAL_FINITE_DIVISORPAIRS; RING_MUL; POWSER_MONOMIAL_IN_CARRIER];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  REWRITE_TAC[poly_mul] THEN MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\(m1:(A+B)->num,m2:(A+B)->num).
     (SND(rh_series_blocks_sum_index_inv m1),
      SND(rh_series_blocks_sum_index_inv m2)),
     (FST(rh_series_blocks_sum_index_inv m1),
      FST(rh_series_blocks_sum_index_inv m2))` THEN
  EXISTS_TAC `\(x:(B->num)#(B->num),y:(A->num)#(A->num)).
     rh_series_blocks_sum_index(FST y,FST x),
     rh_series_blocks_sum_index(SND y,SND x)` THEN
  REWRITE_TAC[FORALL_IN_GSPEC; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  ASM_SMT_TAC[RH_SERIES_BLOCKS_SUM_INDEX_INV;
    RH_SERIES_BLOCKS_SUM_INDEX_ADD]);;

let RH_SERIES_BLOCKS_SUM_EQUIV_RIGHT_X_INR = prove
 (`!(r:R ring) (j:B).
        rh_series_blocks_sum_equiv_right (poly_var r (INR j:A+B)) =
        poly_var (powser_ring r (:A)) j:(B->num)->(A->num)->R`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RH_PRESSURE_SPLIT_RIGHT_EXT THEN
  MAP_EVERY X_GEN_TAC [`t:B->num`; `s:A->num`] THEN
  REWRITE_TAC[poly_var; POWSER_RING; rh_series_blocks_sum_equiv_right] THEN
  REWRITE_TAC[monomial_var; GSYM RH_SERIES_BLOCKS_SUM_INDEX_SINGLE_RIGHT] THEN
  REWRITE_TAC[RH_SERIES_BLOCKS_SUM_INDEX_EQ; GSYM monomial_var] THEN
  MAP_EVERY ASM_CASES_TAC [`s:A->num = monomial_1`; `t:B->num = monomial_var j`] THEN
  ASM_REWRITE_TAC[POLY_0; poly_1; poly_const]);;

(* ------------------------------------------------------------------------- *)
(* Renamed blocks.                                                           *)
(* ------------------------------------------------------------------------- *)

let RH_PRESSURE_SPLIT_PUSH_INL = prove
 (`!m:A->num. rh_mv_push (INL:A->A+B) m = rh_series_blocks_sum_index (m,monomial_1)`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_SUM_THM; rh_mv_push;
    rh_series_blocks_sum_index; sum_INJECTIVE; sum_DISTINCT; monomial_1;
    EMPTY_GSPEC; NSUM_CLAUSES] THEN
  X_GEN_TAC `a:A` THEN
  ASM_CASES_TAC `(m:A->num) a = 0` THENL
   [SUBGOAL_THEN `{x:A | x = a /\ ~(m x = 0)} = {}` SUBST1_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[NSUM_CLAUSES]];
    SUBGOAL_THEN `{x:A | x = a /\ ~(m x = 0)} = {a}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[NSUM_SING]]]);;

let RH_PRESSURE_SPLIT_RENAME_INL_COEFF = prove
 (`!(r:R ring) (a:(A->num)->R) s t.
        a IN ring_carrier(powser_ring r (:A))
        ==> rh_mv_rename r (INL:A->A+B) a (rh_series_blocks_sum_index (s,t)) =
            if t = monomial_1 then a s else ring_0 r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RH_SERIES_BLOCKS_POWSER_UNIV; ring_powerseries] THEN
  STRIP_TAC THEN REWRITE_TAC[rh_mv_rename; RH_PRESSURE_SPLIT_PUSH_INL;
                             RH_SERIES_BLOCKS_SUM_INDEX_EQ] THEN
  ASM_CASES_TAC `t:B->num = monomial_1` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `FINITE(monomial_vars(s:A->num))` THENL
     [SUBGOAL_THEN `{m:A->num | FINITE(monomial_vars m) /\ m = s} = {s}`
      SUBST1_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[RING_SUM_SING]];
      SUBGOAL_THEN `{m:A->num | FINITE(monomial_vars m) /\ m = s} = {}`
      SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[RING_SUM_CLAUSES; INFINITE]];
    REWRITE_TAC[EMPTY_GSPEC; RING_SUM_CLAUSES]]);;
