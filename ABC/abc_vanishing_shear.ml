(* ========================================================================= *)
(* A coefficient identity for a monomial substitution: multiplying each      *)
(* variable X i by a power X b ^ r(i) of one fixed variable moves each       *)
(* monomial injectively, so the coefficient of the moved monomial in the     *)
(* sheared polynomial is the original coefficient                            *)
(* (ABC_VANISHING_SHEAR_COEFF_MOVE_SEND). Used for the stability lemma       *)
(* (ABC/abc_vanishing_stability.ml: divisibility after a power               *)
(* substitution).                                                            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Polynomials as in ABC/abc_witt_weight.ml and                            *)
(*   Tensor/tr_shared_mv_polynomial_coefficient.ml: over a ring r with       *)
(*   variables of type V, f:(V->num)->A with ring_polynomial r f (that is f  *)
(*   in ring_carrier(poly_ring r (:V))); the coefficient of f at the         *)
(*   monomial m is f m.                                                      *)
(* - The exponents r(i) are rr:V->num (r is the ring). The weight of a       *)
(*   monomial m for these natural weights is the natural number              *)
(*   nsum (monomial_vars m) (\j. m j * rr j), and                            *)
(*   abc_vanishing_shear_move b rr m adds the weight of m to the exponent    *)
(*   of b.                                                                   *)
(* - abc_vanishing_shear_send r b rr is the substitution X i to              *)
(*   X b ^ r(i) X i, by poly_extend into poly_ring r (:V) with the           *)
(*   constants poly_const r. It is a ring homomorphism                       *)
(*   (ABC_VANISHING_SHEAR_SEND_HOMOMORPHISM) that fixes the constants        *)
(*   (ABC_VANISHING_SHEAR_SEND_C). Products and powers of polynomials are    *)
(*   poly_mul r and poly_pow r, as in ABC/abc_witt_weights_basic.ml.         *)
(* - ABC_VANISHING_SHEAR_COEFF_MOVE_SEND holds for every m (both sides       *)
(*   vanish when m has infinite support);                                    *)
(*   ABC_VANISHING_SHEAR_MOVE_INJECTIVE is stated for finite supports.       *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 15 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* How the substitution moves a monomial.                                    *)
(* ------------------------------------------------------------------------- *)

let abc_vanishing_shear_move = new_definition
 `abc_vanishing_shear_move (b:V) (rr:V->num) (m:V->num) =
        \i. if i = b then m i + nsum (monomial_vars m) (\j. m j * rr j)
            else m i`;;

let ABC_VANISHING_SHEAR_MOVE_WEIGHT = prove
 (`!(b:V) rr (m:V->num) k.
        FINITE k /\ b IN k /\ monomial_vars m SUBSET k
        ==> nsum k (\j. abc_vanishing_shear_move b rr m j * rr j) =
            nsum (monomial_vars m) (\j. m j * rr j) * (1 + rr b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_vanishing_shear_move] THEN
  ABBREV_TAC `W = nsum (monomial_vars m) (\j. (m:V->num) j * rr j)` THEN
  SUBGOAL_THEN
   `!j:V. (if j = b then (m:V->num) j + W else m j) * rr j =
          m j * rr j + (if j = b then W * rr b else 0)`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_ADD; NSUM_DELTA] THEN
  SUBGOAL_THEN `nsum k (\j. (m:V->num) j * rr j) = W` SUBST1_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC NSUM_SUPERSET THEN
    ASM_SIMP_TAC[monomial_vars; IN_ELIM_THM; MULT_CLAUSES];
    ARITH_TAC]);;

let ABC_VANISHING_SHEAR_MOVE_INJECTIVE = prove
 (`!(b:V) (rr:V->num) m n.
        FINITE(monomial_vars m) /\ FINITE(monomial_vars n) /\
        abc_vanishing_shear_move b rr m = abc_vanishing_shear_move b rr n
        ==> m = n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?k. FINITE(k:V->bool) /\ (b:V) IN k /\
        monomial_vars m SUBSET k /\ monomial_vars n SUBSET k`
   STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `(b:V) INSERT (monomial_vars m UNION monomial_vars n)` THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_UNION] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nsum (monomial_vars m) (\j. (m:V->num) j * rr j) =
    nsum (monomial_vars n) (\j. (n:V->num) j * rr j)`
   ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL ABC_VANISHING_SHEAR_MOVE_WEIGHT) THEN
    MP_TAC(ISPECL [`b:V`; `rr:V->num`; `n:V->num`; `k:V->bool`]
      ABC_VANISHING_SHEAR_MOVE_WEIGHT) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[EQ_MULT_RCANCEL];
    ALL_TAC] THEN
  ASM_SMT_TAC[FUN_EQ_THM; abc_vanishing_shear_move]);;

(* ------------------------------------------------------------------------- *)
(* The shear X i to X b ^ r(i) X i.                                          *)
(* ------------------------------------------------------------------------- *)

let abc_vanishing_shear_send = new_definition
 `abc_vanishing_shear_send (r:A ring) (b:V) (rr:V->num) =
        poly_extend (r,poly_ring r (:V)) (poly_const r)
          (\i. poly_mul r (poly_pow r (poly_var r b) (rr i)) (poly_var r i))`;;

let ABC_VANISHING_SHEAR_IND_POLY = prove
 (`!(r:A ring) (a:V->num).
        FINITE(monomial_vars a)
        ==> ring_polynomial r (\m. if m = a then ring_1 r else ring_0 r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_polynomial; ring_powerseries] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[INFINITE];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{a:V->num}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
    MESON_TAC[]]);;

let ABC_VANISHING_SHEAR_IND_POW = prove
 (`!(r:A ring) (a:V->num) k.
        FINITE(monomial_vars a)
        ==> poly_pow r (\m. if m = a then ring_1 r else ring_0 r) k =
            (\m. if m = (\v. k * a v) then ring_1 r else ring_0 r)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[POLY_POW; poly_1; poly_const; MULT_CLAUSES; monomial_1];
    ASM_SIMP_TAC[POLY_POW] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POWSER_INDICATOR_MUL_INDICATOR o
      lhand o snd) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `monomial_vars(a:V->num)` THEN
      ASM_REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM; MULT_EQ_0] THEN
      MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[monomial_mul; MULT_CLAUSES] THEN
    ASM_SMT_TAC[]]);;

let ABC_VANISHING_SHEAR_IND_PRODUCT = prove
 (`!(r:A ring) (g:B->V->num) s.
        FINITE s /\ (!i. i IN s ==> FINITE(monomial_vars(g i)))
        ==> ring_product (poly_ring r (:V)) s
              (\i. (\m. if m = g i then ring_1 r else ring_0 r)) =
            (\m. if m = (\v. nsum s (\i. g i v)) then ring_1 r else ring_0 r)`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES; POLY_RING_CLAUSES;
                poly_1; poly_const; monomial_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `s:B->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES] THEN
  SUBGOAL_THEN
   `(\m. if m = (g:B->V->num) a then ring_1 r else ring_0 (r:A ring)) IN
    ring_carrier(poly_ring r (:V))`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[GSYM RING_POLYNOMIAL; ABC_VANISHING_SHEAR_IND_POLY];
    ALL_TAC] THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POWSER_INDICATOR_MUL_INDICATOR o
    lhand o snd) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `UNIONS {monomial_vars((g:B->V->num) i) | i IN s}` THEN
    ASM_SIMP_TAC[FINITE_UNIONS; SIMPLE_IMAGE; FINITE_IMAGE;
                 FORALL_IN_IMAGE] THEN
    REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM; IN_UNIONS;
                EXISTS_IN_IMAGE] THEN
    X_GEN_TAC `v:V` THEN ASM_SIMP_TAC[NSUM_EQ_0_IFF] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[monomial_mul]);;

let ABC_VANISHING_SHEAR_SEND_PRODUCT = prove
 (`!(r:A ring) (b:V) (rr:V->num) (n:V->num).
        FINITE(monomial_vars n)
        ==> ring_product (poly_ring r (:V)) (monomial_vars n)
              (\i. ring_pow (poly_ring r (:V))
                     (poly_mul r (poly_pow r (poly_var r b) (rr i))
                                 (poly_var r i))
                     (n i)) =
            (\m. if m = abc_vanishing_shear_move b rr n then ring_1 r
                 else ring_0 r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i:V. ring_pow (poly_ring r (:V))
            (poly_mul r (poly_pow r (poly_var r b) (rr i)) (poly_var r i))
            ((n:V->num) i) =
          (\m. if m = (\v. n i * (rr i * monomial_var b v + monomial_var i v))
               then ring_1 r else ring_0 (r:A ring))`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN SIMP_TAC[POLY_RING_CLAUSES; poly_var;
      ABC_VANISHING_SHEAR_IND_POW; MONOMIAL_VARS_VAR; FINITE_SING;
      POWSER_INDICATOR_MUL_INDICATOR] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABC_VANISHING_SHEAR_IND_POW o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[MONOMIAL_VARS_MUL; FINITE_UNION; MONOMIAL_VARS_VAR;
                  FINITE_SING] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{b:V}` THEN
      REWRITE_TAC[FINITE_SING; monomial_vars; monomial_var; SUBSET;
                  IN_ELIM_THM; IN_SING; MULT_EQ_0] THEN
      MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[monomial_mul];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
   `\i v:V. (n:V->num) i * (rr i * monomial_var b v + monomial_var i v)`;
   `monomial_vars(n:V->num)`] ABC_VANISHING_SHEAR_IND_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:V` THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{b:V,i}` THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_SING; monomial_vars; monomial_var;
                SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(\v. nsum (monomial_vars n)
          (\i. (n:V->num) i * (rr i * monomial_var b v + monomial_var i v))) =
    abc_vanishing_shear_move b rr n`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM; abc_vanishing_shear_move] THEN X_GEN_TAC `v:V` THEN
  ASM_SIMP_TAC[LEFT_ADD_DISTRIB; NSUM_ADD] THEN
  SUBGOAL_THEN
   `!i:V. (n:V->num) i * monomial_var i v = if i = v then n v else 0`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[monomial_var];
    ALL_TAC] THEN
  REWRITE_TAC[NSUM_DELTA] THEN
  SUBGOAL_THEN `(if v IN monomial_vars n then (n:V->num) v else 0) = n v`
   SUBST1_TAC THENL
   [REWRITE_TAC[monomial_vars; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[monomial_var] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; NSUM_0; ADD_CLAUSES; ADD_SYM]);;

let ABC_VANISHING_SHEAR_X_IN = prove
 (`!(r:A ring) (b:V) rr i.
        poly_mul r (poly_pow r (poly_var r b) (rr i)) (poly_var r i) IN
        ring_carrier(poly_ring r (:V))`,
  SIMP_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_POW;
    RING_POLYNOMIAL_VAR]);;

let ABC_VANISHING_SHEAR_SEND_HOMOMORPHISM = prove
 (`!(r:A ring) (b:V) rr.
        ring_homomorphism (poly_ring r (:V),poly_ring r (:V))
                          (abc_vanishing_shear_send r b rr)`,
  ASM_SMT_TAC[abc_vanishing_shear_send; RING_HOMOMORPHISM_POLY_EXTEND;
    RING_HOMOMORPHISM_POLY_CONST; ABC_VANISHING_SHEAR_X_IN]);;

let ABC_VANISHING_SHEAR_SEND_C = prove
 (`!(r:A ring) (b:V) rr c.
        c IN ring_carrier r
        ==> abc_vanishing_shear_send r b rr (poly_const r c) =
            poly_const r c`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[abc_vanishing_shear_send;
    POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST]);;

let ABC_VANISHING_SHEAR_SEND_X = prove
 (`!(r:A ring) (b:V) rr i.
        abc_vanishing_shear_send r b rr (poly_var r i) =
        poly_mul r (poly_pow r (poly_var r b) (rr i)) (poly_var r i)`,
  ASM_SIMP_TAC[abc_vanishing_shear_send; POLY_EXTEND_VAR;
    RING_HOMOMORPHISM_POLY_CONST; ABC_VANISHING_SHEAR_X_IN]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient identity.                                                 *)
(* ------------------------------------------------------------------------- *)

let ABC_VANISHING_SHEAR_MOVE_EQ = prove
 (`!(b:V) rr m n.
        FINITE(monomial_vars n)
        ==> (abc_vanishing_shear_move b rr m = abc_vanishing_shear_move b rr n
             <=> m = n)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC ABC_VANISHING_SHEAR_MOVE_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC [`b:V`; `rr:V->num`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `(b:V) INSERT monomial_vars n` THEN
  ASM_REWRITE_TAC[FINITE_INSERT; SUBSET; IN_INSERT; monomial_vars;
    IN_ELIM_THM] THEN
  ASM_SMT_TAC[abc_vanishing_shear_move]);;

let ABC_VANISHING_SHEAR_COEFF_MOVE_SEND = prove
 (`!(r:A ring) (b:V) rr f m.
        ring_polynomial r f
        ==> abc_vanishing_shear_send r b rr f
              (abc_vanishing_shear_move b rr m) = f m`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ring_polynomial;
    ring_powerseries]) THEN
  SUBGOAL_THEN
   `!n:V->num. ~((f:(V->num)->A) n = ring_0 r) ==> FINITE(monomial_vars n)`
   ASSUME_TAC THENL [ASM_MESON_TAC[INFINITE]; ALL_TAC] THEN
  REWRITE_TAC[abc_vanishing_shear_send; poly_extend] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_COEFF_SUM_APPLY o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_PRODUCT; RING_POLYNOMIAL;
     RING_POLYNOMIAL_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) {n:V->num | ~((f:(V->num)->A) n = ring_0 r)}
      (\n. if n = m then (f:(V->num)->A) m else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:V->num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ABC_VANISHING_SHEAR_SEND_PRODUCT; POLY_RING_CLAUSES] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
       (ISPECL [`r:A ring`; `(:V)`] TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY) o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_POLYNOMIAL] THEN
      MATCH_MP_TAC ABC_VANISHING_SHEAR_IND_POLY THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `(b:V) INSERT monomial_vars n` THEN
      ASM_SIMP_TAC[FINITE_INSERT] THEN
      REWRITE_TAC[SUBSET; IN_INSERT; monomial_vars; IN_ELIM_THM;
                  abc_vanishing_shear_move] THEN
      MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[ABC_VANISHING_SHEAR_MOVE_EQ; RING_MUL_RID; RING_MUL_RZERO];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;
