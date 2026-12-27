(* ========================================================================= *)
(* Comparing read costs. Doing a read first cannot lower the total cost of   *)
(* a second read; a valid (known) read does not change any later read cost;  *)
(* translating a signal by a known value of the same alphabet preserves its  *)
(* read cost (this last theorem, RH_COLD_PRICE_READ_COST_EQ_OF_SUB_VALID,    *)
(* stands at the end of RH/rh_read_free_cost.ml, behind the read-knowledge   *)
(* rules that its proof cites; its two group lemmas,                         *)
(* RH_READ_COST_COMPARISON_DIV_MUL and _INV_DIV, are here).                  *)
(*                                                                           *)
(*   RH_COLD_PRICE_READ_COST_LE_ADD_AFTER  a read first does not lower the   *)
(*                                         total cost of a second read       *)
(*   RH_COLD_PRICE_VALID_READ_COST_AFTER   a valid read does not change a    *)
(*                                         later read cost                   *)
(*   RH_READ_COST_COMPARISON_SHARES_CONGR, _READ_CONGR, _READ_COST_CONGR,    *)
(*   _VALID_CONGR        congruence for signals that agree on the carrier    *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_read_finite_read.ml).                      *)
(* - The finite read law is no hypothesis (the proofs cite conjuncts of it   *)
(*   as theorems of RH/rh_read_cost_bounds.ml, at the type A of the field    *)
(*   k); the index set is a finite nonempty set J:B->bool of any type with   *)
(*   finite site sets s i.                                                   *)
(* - The second signal is y:idx->idx with values in an idx group h; on the   *)
(*   view rh_view_read J g V x s it is \z. y (rh_shares_base z); the         *)
(*   difference of two signals is \e. group_div g (x e) (y e). Typing        *)
(*   hypotheses as in RH/rh_read_finite_read.ml.                             *)
(* - The lemma RH_READ_COST_COMPARISON_LE_OF_SUB_VALID stands in             *)
(*   RH/rh_read_free_cost.ml with the theorem it serves.                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_read_representation.ml";;
needs "RH/rh_read_cost_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_COLD_PRICE_READ_COST_LE_ADD_AFTER = prove
 (`!(k:A ring) P (g:idx group) (h:idx group) (V:(real^2)view)
    (x:idx->idx) (y:idx->idx) (J:B->bool) (s:B->real^2->bool) f.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        abelian_group h /\ FINITE (group_carrier h) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> y e IN group_carrier h) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_cold_price_read_cost k P h V y f <=
            rh_cold_price_read_cost k P g V x (rh_profile_mask J s) +
            rh_cold_price_read_cost k P h (rh_view_read J g V x s)
              (\z. y (rh_shares_base z)) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PROFILE_EXISTS_MASK) THEN
  DISCH_THEN(X_CHOOSE_THEN `K:num->bool` (X_CHOOSE_THEN `t:num->real^2->bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `g:idx group`; `h:idx group`; `V:(real^2)view`;
                 `x:idx->idx`; `y:idx->idx`; `J:B->bool`;
                 `s:B->real^2->bool`; `K:num->bool`; `t:num->real^2->bool`]
    RH_COLD_PRICE_READ_COST_SWAP) THEN
  ASM_SMT_TAC[RH_COLD_PRICE_READ_COST_NONNEG; RH_VIEW_READ_FINITE;
    RH_VIEW_READ_NONEMPTY; RH_VIEW_REL_READ; RH_LABEL_READ_SHARES_BASE_IN]);;

let RH_COLD_PRICE_VALID_READ_COST_AFTER = prove
 (`!(k:A ring) P (g:idx group) (h:idx group) (V:(real^2)view)
    (x:idx->idx) (y:idx->idx) (J:B->bool) (s:B->real^2->bool) f.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        abelian_group h /\ FINITE (group_carrier h) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> y e IN group_carrier h) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        rh_cold_price_valid k P g V x (rh_profile_mask J s)
        ==> rh_cold_price_read_cost k P h (rh_view_read J g V x s)
              (\z. y (rh_shares_base z)) f =
            rh_cold_price_read_cost k P h V y f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PROFILE_EXISTS_MASK) THEN
  DISCH_THEN(X_CHOOSE_THEN `K:num->bool` (X_CHOOSE_THEN `t:num->real^2->bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `g:idx group`; `h:idx group`; `V:(real^2)view`;
                 `x:idx->idx`; `y:idx->idx`; `J:B->bool`;
                 `s:B->real^2->bool`; `K:num->bool`; `t:num->real^2->bool`]
    RH_COLD_PRICE_READ_COST_SWAP) THEN
  ASM_SIMP_TAC[RH_COLD_PRICE_VALID_EQ_ZERO; RH_VIEW_READ_FINITE;
    RH_VIEW_READ_NONEMPTY; RH_COLD_PRICE_VALID_READ; REAL_ADD_LID;
    REAL_ADD_RID]);;

let RH_READ_COST_COMPARISON_SHARES_CONGR = prove
 (`!(J:B->bool) (g:idx group) E (x:idx->idx) y.
        (!e. e IN E ==> x e = y e) ==> rh_shares J g E x = rh_shares J g E y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_shares; EXTENSION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let RH_READ_COST_COMPARISON_READ_CONGR = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx) y s.
        (!e. e IN rh_view_carrier V ==> x e = y e)
        ==> rh_view_read J g V x s = rh_view_read J g V y s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_read] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RH_READ_COST_COMPARISON_SHARES_CONGR th]));;

let RH_READ_COST_COMPARISON_READ_COST_CONGR = prove
 (`!(k:A ring) (P:plane_price) (g:idx group)
    (V:(real^2)view) (x:idx->idx) y f.
        (!e. e IN rh_view_carrier V ==> x e = y e)
        ==> rh_cold_price_read_cost k P g V x f =
            rh_cold_price_read_cost k P g V y f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_cold_price_read_cost; rh_price_mask_cost] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RH_READ_COST_COMPARISON_READ_CONGR th]));;

let RH_READ_COST_COMPARISON_VALID_CONGR = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) y f.
        rh_cold_price_valid k P g V x f /\
        (!e. e IN rh_view_carrier V ==> x e = y e)
        ==> rh_cold_price_valid k P g V y f`,
  ASM_SMT_TAC[rh_cold_price_valid; RH_VIEW_KNOWS_COMAP_LE_CARRIER;
    RH_READ_COST_COMPARISON_READ_COST_CONGR]);;

let RH_READ_COST_COMPARISON_DIV_MUL = prove
 (`!(G:A group) a b.
        a IN group_carrier G /\ b IN group_carrier G
        ==> group_mul G (group_div G a b) b = a`,
  REWRITE_TAC[group_div] THEN GROUP_TAC);;

let RH_READ_COST_COMPARISON_INV_DIV = prove
 (`!(G:A group) a b.
        a IN group_carrier G /\ b IN group_carrier G
        ==> group_inv G (group_div G a b) = group_div G b a`,
  REWRITE_TAC[group_div] THEN GROUP_TAC);;
