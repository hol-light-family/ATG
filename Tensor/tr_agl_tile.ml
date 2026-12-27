(* ========================================================================= *)
(* Rare sets: a property p of the points of a finite set x is rare with      *)
(* parameter A if A times the number of points with p is at most the number  *)
(* of points (tr_rare x A p). Rarity is preserved by weakening               *)
(* (TR_RARE_MONO), by bijections (TR_RARE_EQUIV), by evaluation at a         *)
(* coordinate of a product (TR_RARE_EVAL), by finite unions, with A times    *)
(* the number of sets (TR_RARE_EXISTS, TR_RARE_OR), and the boundary layers  *)
(* of width t of the numbers below n are rare if A * 2 * t is at most n      *)
(* (TR_RARE_FIN_BOUNDARY).                                                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - tr_rare x A p is stated for a set x:X->bool and a property p:X->bool;   *)
(*   the numbers of points are CARD {y | y IN x /\ p y} and CARD x. The      *)
(*   theorems on a general set x assume FINITE x (the CARD of an infinite    *)
(*   set is unspecified). The numbers below n are {x | x < n}, the product   *)
(*   of a family Z of sets over the index set u is cartesian_product u Z, a  *)
(*   bijection is a map e with BIJ e y x, and in TR_RARE_EXISTS the finite   *)
(*   union is a bounded existential ?y. y IN yy /\ q y z over a finite set   *)
(*   yy.                                                                     *)
(* Used in ABC/abc_transport_box_boundary.ml.                                *)
(* Priority: num, the counts are natural numbers.                            *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 12 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Tensor/tr_agl_basic.ml";;
needs "Tensor/tr_shared_matrix_block_unitriangular.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let tr_rare = new_definition
 `tr_rare (x:X->bool) A (p:X->bool) <=>
        A * CARD {y | y IN x /\ p y} <= CARD x`;;

let TR_RARE_MONO = prove
 (`!(x:X->bool) A p q.
        FINITE x /\ tr_rare x A p /\ (!y. y IN x /\ q y ==> p y)
        ==> tr_rare x A q`,
  REWRITE_TAC[tr_rare] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS `A * CARD {y:X | y IN x /\ p y}` THEN
  ASM_SMT_TAC[LE_MULT_LCANCEL; CARD_SUBSET; FINITE_RESTRICT]);;

let TR_RARE_EQUIV = prove
 (`!(x:X->bool) (y:Y->bool) A p (e:Y->X).
        FINITE x /\ tr_rare x A p /\ BIJ e y x
        ==> tr_rare y A (\z. p (e z))`,
  REWRITE_TAC[tr_rare; BIJ; INJ; SURJ] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (e:Y->X) y = x /\
    IMAGE e {z | z IN y /\ (p:X->bool) (e z)} = {w | w IN x /\ p w}`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_IMAGE_INJ_EQ; CARD_IMAGE_INJ; FINITE_RESTRICT]);;

let TR_RARE_CARD_CARTESIAN_PRODUCT_SPLIT = prove
 (`!(u:Y->bool) (Z:Y->C->bool) y.
        FINITE u /\ (!i. i IN u ==> FINITE (Z i)) /\ y IN u
        ==> CARD (cartesian_product u Z) =
            CARD (Z y) * CARD (cartesian_product (u DELETE y) Z)`,
  ASM_SMT_TAC[CARD_CARTESIAN_PRODUCT; FINITE_DELETE; NPRODUCT_DELETE]);;

let TR_RARE_EVAL = prove
 (`!(u:Y->bool) (Z:Y->C->bool) y A (q:C->bool).
        FINITE u /\ (!i. i IN u ==> FINITE (Z i)) /\ y IN u /\
        tr_rare (Z y) A q
        ==> tr_rare (cartesian_product u Z) A (\f. q (f y))`,
  REWRITE_TAC[tr_rare] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{f | f IN cartesian_product u (Z:Y->C->bool) /\ (q:C->bool) (f y)} =
    cartesian_product u
      (\i. if i = y then {c | c IN Z y /\ q c} else Z i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    X_GEN_TAC `f:Y->C` THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [X_GEN_TAC `i:Y` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:Y->bool`;
    `\i. if i = y then {c | c IN (Z:Y->C->bool) y /\ (q:C->bool) c}
         else Z i`; `y:Y`] TR_RARE_CARD_CARTESIAN_PRODUCT_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_RESTRICT];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TR_RARE_CARD_CARTESIAN_PRODUCT_SPLIT] THEN
  SUBGOAL_THEN
   `cartesian_product (u DELETE y)
      (\i. if i = y then {c | c IN (Z:Y->C->bool) y /\ (q:C->bool) c}
           else Z i) =
    cartesian_product (u DELETE y) Z`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[CARTESIAN_PRODUCT_EQ];
    ASM_REWRITE_TAC[MULT_ASSOC; LE_MULT_RCANCEL]]);;

let TR_RARE_EXISTS = prove
 (`!(x:X->bool) (yy:Y->bool) A (q:Y->X->bool).
        FINITE x /\ FINITE yy /\
        (!y. y IN yy ==> tr_rare x (A * CARD yy) (q y))
        ==> tr_rare x A (\z. ?y. y IN yy /\ q y z)`,
  REWRITE_TAC[tr_rare] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `A = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES; LE_0] THEN
  ASM_CASES_TAC `yy:Y->bool = {}` THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY; EMPTY_GSPEC; CARD_CLAUSES;
                    MULT_CLAUSES; LE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{z:X | z IN x /\ ?y. y IN yy /\ (q:Y->X->bool) y z} =
    UNIONS {{z | z IN x /\ q y z} | y IN yy}`
  SUBST1_TAC THENL
   [REWRITE_TAC[UNIONS_GSPEC; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `A * CARD(yy:Y->bool) * (CARD(x:X->bool) DIV (A * CARD yy))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[LE_MULT_LCANCEL; CARD_UNIONS_LE; HAS_SIZE; FINITE_RESTRICT;
      LE_RDIV_EQ; MULT_EQ_0; CARD_EQ_0];
    REWRITE_TAC[MULT_ASSOC; DIV_MUL_LE]]);;

let TR_RARE_OR = prove
 (`!(x:X->bool) A p q.
        FINITE x /\ tr_rare x (A * 2) p /\ tr_rare x (A * 2) q
        ==> tr_rare x A (\z. p z \/ q z)`,
  REWRITE_TAC[tr_rare] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{z:X | z IN x /\ (p z \/ q z)} =
    {z | z IN x /\ p z} UNION {z | z IN x /\ q z}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `A * (CARD {z:X | z IN x /\ p z} + CARD {z | z IN x /\ q z})` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[LE_MULT_LCANCEL; CARD_UNION_LE; FINITE_RESTRICT];
    ASM_SMT_TAC[]]);;

let TR_RARE_FIN_LT = prove
 (`!A n t. A * t <= n ==> tr_rare {x:num | x < n} A (\x. x < t)`,
  REWRITE_TAC[tr_rare; CARD_NUMSEG_LT] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS `A * t` THEN ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN
  ASM_SMT_TAC[CARD_SUBSET; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

let TR_RARE_FIN_BOUNDARY = prove
 (`!A n t.
        (A * 2) * t <= n
        ==> tr_rare {x:num | x < n} A (\x. x < t \/ n <= x + t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`{x:num | x < n}`; `A:num`; `\x:num. x < t`;
                           `\x:num. n <= x + t`] TR_RARE_OR)) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[TR_RARE_FIN_LT; tr_rare; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  TRANS_TAC LE_TRANS `(A * 2) * t` THEN
  ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
  TRANS_TAC LE_TRANS `CARD {x:num | x < t}` THEN CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[CARD_NUMSEG_LT; LE_REFL]] THEN
  SUBGOAL_THEN `FINITE {y:num | y < n /\ n <= y + t}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `CARD (IMAGE (\x. n - 1 - x) {y:num | y < n /\ n <= y + t})` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[CARD_IMAGE_INJ];
    MATCH_MP_TAC CARD_SUBSET THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ARITH_TAC]);;
