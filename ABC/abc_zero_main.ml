(* ========================================================================= *)
(* Projection of points of high index (section 3 of the paper): iterate      *)
(* the descent of ABC/abc_zero_eliminate.ml from level s - 1 down to level   *)
(* 0 (ABC_ZERO_PROJECT); at level 0 the degree bound makes the polynomial a  *)
(* polynomial in the bases, which solves the projection problem              *)
(* (ABC_ZERO_PROJECTION); for one variable count the roots                   *)
(* (ABC_ZERO_BAD_BOUND, at most (8 A)^(2^s) bases).                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_zero_eliminate.ml and ABC/abc_zero_statement.ml:   *)
(*   ABC_ZERO_PROJECTION is the polymorphic theorem                          *)
(*   abc_zero_projection (:V) (:K). ABC_ZERO_BAD_BOUND states the bound for  *)
(*   the bad bases itself (no constant names it), polymorphic in the type    *)
(*   variable K of the fields (all rings k:K ring, so the threshold P0 is    *)
(*   uniform in them; for all large p is the existence of P0). It has one    *)
(*   variable: the index type is 1, and the base of the point z is           *)
(*   z one 0; the bad bases lie in a set S with FINITE S and                 *)
(*   S SUBSET ring_carrier k. The theorem is cited directly where it is      *)
(*   needed (ABC/abc_vanishing_target.ml).                                   *)
(* - ABC_ZERO_PROJECT (internal): the field is r:K ring, the polynomials in  *)
(*   the bases are those of poly_ring r (:V), the total degree is            *)
(*   poly_deg r, the evaluation is poly_evaluate; the points z of S have     *)
(*   their typing as a hypothesis.                                           *)
(* - Inherited from the Witt ring (ABC/abc_witt_vec.ml): ~(p = 2) in         *)
(*   ABC_ZERO_PROJECT (ABC_ZERO_PROJECTION and ABC_ZERO_BAD_BOUND choose     *)
(*   their own threshold).                                                   *)
(* - Internal lemmas: ABC_ZERO_MAIN_LE_JUMP_ITER, ABC_ZERO_MAIN_RISE_ONE     *)
(*   and ABC_ZERO_MAIN_RISE_ITER_ONE (with ABC_ZERO_MAIN_LE_RISE); the       *)
(*   bound for the number of the roots is POLY_ROOT_BOUND of                 *)
(*   Library/ringtheory.ml.                                                  *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_witt_determinant.ml";;
needs "ABC/abc_zero_eliminate.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Growth of abc_zero_jump and abc_zero_rise (internal lemmas).              *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_MAIN_LE_JUMP_ITER = prove
 (`!n a. a <= ITER n abc_zero_jump a`,
  INDUCT_TAC THEN ASM_SMT_TAC[ITER; ABC_ZERO_DOUBLE_LE_JUMP]);;

let ABC_ZERO_MAIN_LE_RISE = prove
 (`!b x. x <= abc_zero_rise b x`,
  ASM_SMT_TAC[ABC_ZERO_DOUBLE_ITERATE_LE_RISE;
    ABC_ZERO_MAIN_LE_JUMP_ITER]);;

(* ------------------------------------------------------------------------- *)
(* Iterating the descent.                                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_LE_RISE_ITER = prove
 (`!b n a. a <= ITER n (abc_zero_rise b) a`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[ITER; ABC_ZERO_MAIN_LE_RISE]);;

let ABC_ZERO_PROJECT = prove
 (`!p s (r:K ring) (S:(V->num->K)->bool) f k a.
        prime p /\ ~(p = 2) /\ perfect_field r /\ ring_char r = p /\
        FINITE(:V) /\ ~(s = 0) /\ k < s /\
        ITER k (abc_zero_rise (CARD(:V))) a < p /\
        (!z. z IN S ==> !j. z j IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        abc_zero_good p s r S (&a * &p pow k) (&p pow k) f
        ==> ?g. g IN ring_carrier(poly_ring r (:V)) /\ ~(g = poly_0 r) /\
                poly_deg r g <= ITER k (abc_zero_rise (CARD(:V))) a /\
                !z. z IN S ==> poly_evaluate r g (\i. z i 0) = ring_0 r`,
  MAP_EVERY X_GEN_TAC [`p:num`; `s:num`; `r:K ring`; `S:(V->num->K)->bool`]
    THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[ITER; real_pow; REAL_MUL_RID] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "abc_zero_good"
      with Failure _ -> false)) THEN
    REWRITE_TAC[abc_zero_good] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `s:num`; `r:K ring`; `&a:real`;
                   `f:(V#num->num)->K`] ABC_WITT_DEG_EXISTS_BASE) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:(V->num)->K` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `f:(V#num->num)->K`)) THEN
    EXISTS_TAC `g:(V->num)->K` THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV];
      ASM_SMT_TAC[poly_0; TR_MV_POLYNOMIAL_RENAME_CONST; RING_0];
      ASM_SMT_TAC[ABC_WITT_DEG_ONE_NAT_IFF];
      X_GEN_TAC `z:V->num->K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:K ring`; `abc_witt_wt p:V#num->real`; `&1`;
                     `abc_witt_shift p s r (z:V->num->K)
                        (tr_mv_polynomial_rename (r:K ring) (\i:V. i,0) g)`]
        ABC_WITT_LOW_CONSTANT_COEFF_EQ_ZERO) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_01]; ALL_TAC] THEN
      ASM_SIMP_TAC[ABC_WITT_CONSTANT_COEFF_SHIFT; abc_witt_waeval] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ABC_WITT_EXTEND_RENAME o
        lhand o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_I; ABC_WITT_W_SLOT_IN_CARRIER];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[poly_evaluate; o_DEF]];
    ALL_TAC] THEN
  ASM_SMT_TAC[ITER_ALT; ABC_ZERO_DESCEND; ABC_ZERO_LE_RISE_ITER]);;

(* ------------------------------------------------------------------------- *)
(* The single-variable degree recursion (internal lemmas).                   *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_MAIN_RISE_ONE = prove
 (`!a. 8 * abc_zero_rise 1 a <= (8 * a) EXP 2`,
  GEN_TAC THEN REWRITE_TAC[abc_zero_rise; abc_zero_jump; ITER_1; EXP_2] THEN
  MP_TAC(SPEC `a:num` LE_SQUARE_REFL) THEN ARITH_TAC);;

let ABC_ZERO_MAIN_RISE_ITER_ONE = prove
 (`!a k. 8 * ITER k (abc_zero_rise 1) a <= (8 * a) EXP (2 EXP k)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[ITER; EXP; LE_TRANS;
    ABC_ZERO_MAIN_RISE_ONE; EXP_EXP; EXP_MONO_LE]);;

(* ------------------------------------------------------------------------- *)
(* The projection lemma and the bound for bad bases.                         *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_PROJECTION = prove
 (`abc_zero_projection (:V) (:K)`,
  REWRITE_TAC[abc_zero_projection] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `ITER (s - 1) (abc_zero_rise (CARD(:V))) A + 3` THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `s:num`; `k:K ring`;
    `{z:V->num->K | (!i. z i IN ring_carrier(abc_witt_w p s k)) /\
                    abc_witt_low k (abc_witt_wt p) (&p pow (s - 1))
                      (abc_witt_shift p s k z f)}`;
    `f:(V#num->num)->K`; `s - 1`; `A:num`] ABC_ZERO_PROJECT) THEN
  ASM_SMT_TAC[abc_zero_good]);;

let ABC_ZERO_BAD_BOUND = prove
 (`!s A. ~(s = 0)
          ==> ?P0. !p. P0 <= p
                 ==> !(k:K ring) (f:(1#num->num)->K).
                       prime p /\ perfect_field k /\ ring_char k = p /\
                       f IN ring_carrier(abc_witt_wp k s) /\
                       ~(f = poly_0 k) /\
                       abc_witt_deg k (abc_witt_wt p) (&A * &p pow (s - 1)) f
                       ==> ?S. FINITE S /\ S SUBSET ring_carrier k /\
                               CARD S <= (8 * A) EXP (2 EXP s) /\
                               !z. (!i. z i IN
                                        ring_carrier(abc_witt_w p s k)) /\
                                   abc_witt_low k (abc_witt_wt p)
                                    (&p pow (s - 1)) (abc_witt_shift p s k z f)
                                   ==> z one 0 IN S`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(INST_TYPE [`:1`,`:V`] ABC_ZERO_PROJECTION) THEN
  REWRITE_TAC[abc_zero_projection] THEN
  DISCH_THEN(MP_TAC o SPECL [`s:num`; `A:num`]) THEN
  ASM_REWRITE_TAC[FINITE_1] THEN
  DISCH_THEN(X_CHOOSE_TAC `P0:num`) THEN EXISTS_TAC `P0 + 3` THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `P0 <= p /\ ~(p = 2)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `P0 + 3 <= p` THEN ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`k:K ring`; `f:(1#num->num)->K`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(1->num)->K` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:K ring`; `g:(1->num)->K`] POLY_ROOT_BOUND) THEN
  ASM_SIMP_TAC[POLY_RING_CLAUSES; FIELD_IMP_INTEGRAL_DOMAIN;
    PERFECT_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  EXISTS_TAC `{x | x IN ring_carrier k /\
                   poly_eval k (g:(1->num)->K) x = ring_0 k}` THEN
  ASM_SIMP_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[UNIV_1; CARD_SING; ABC_ZERO_MAIN_RISE_ITER_ONE; ITER;
      ABC_ZERO_MAIN_LE_RISE];
    X_GEN_TAC `z:1->num->K` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ABC_WITT_W_SLOT_IN_CARRIER];
      REWRITE_TAC[poly_eval] THEN
      SUBGOAL_THEN `(\v:1. (z:1->num->K) one 0) = (\i. z i 0)` SUBST1_TAC
      THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]]);;
