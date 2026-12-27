(* ========================================================================= *)
(* The one-sided residue upper price built from a sufficiently hot sample    *)
(* (section 9 of the abc paper, before completion, with globally integral    *)
(* lifts). A residue tensor is cheap at cost c if some integral lift has     *)
(* sample price at most c; when entries with nonzero residue have absolute   *)
(* value 1 and entries with zero residue are small enough, two lifts of a    *)
(* nonzero residue tensor have prices within width times log 2, which gives  *)
(* the midpoint rule and the recovery on one focus tensor.                   *)
(*                                                                           *)
(*   ABC_COST_LIFT_EXISTS_RECOVERS        an upper price over the residue    *)
(*                                        field that recovers exists         *)
(*                                                                           *)
(* Encoding (that of ABC/abc_cost_upper_defs.ml,                             *)
(* Tensor/rh_price_product_formula.ml and Tensor/tr_arith_place_defs.ml).    *)
(* - The number field is k:A ring (number_field k), its ring of integers     *)
(*   is ring_of_integers k (the integers are elements of the carrier of k);  *)
(*   the residue field is f:B ring (field f) and the reduction is red:A->B   *)
(*   with ring_homomorphism (ring_of_integers k,f) red. The cold price is H  *)
(*   with rh_cold_price k H.                                                 *)
(* - The finite place is q IN tr_arith_fin_place k; the sample is the pair   *)
(*   av, pr (its absolute value and its price) with                          *)
(*   rh_cold_price_sample k H k (\x. x) t q av pr.                           *)
(* - That red is surjective is surjectivity onto ring_carrier f.             *)
(* - The two hypotheses on the absolute value (1 at nonzero residue, small   *)
(*   at zero residue) quantify over x IN ring_carrier (ring_of_integers k);  *)
(*   the logarithm with bottom is rh_log_bot, and the logarithm of n (n may  *)
(*   be 0) is lib_rlog(&n).                                                  *)
(* - The focus tensor is TT, integral on the format of L; that it is not     *)
(*   zero is ?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k), that     *)
(*   its residue is not zero likewise with red; the hypothesis that the      *)
(*   cold price is at most the sample price plus 1 is                        *)
(*   rh_bot_le (H L TT) (rh_bot_add (pr L TT) (SOME(&1))).                   *)
(* - The conclusion is ?cheap. abc_cost_upper_price f cheap /\               *)
(*   abc_cost_upper_price_recovers f cheap w n k H red L TT.                 *)
(* - Only ABC_COST_LIFT_EXISTS_RECOVERS is used outside this file. Lemmas:   *)
(*   ABC_COST_UPPER_LIFT_UPPER_PRICE (the cheap predicate is an upper        *)
(*   price), ABC_COST_UPPER_LIFT_VAL_LIFT_LE (the prices of                  *)
(*   two lifts) and ABC_COST_UPPER_LIFT_HAS_MID (the midpoint rule). The     *)
(*   cheap predicate: some integral lift U on the format reduces to the      *)
(*   tensor and has sample price at most c.                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_upper_defs.ml";;
needs "ABC/abc_cost_upper_cold.ml";;
needs "Tensor/rh_price_joint_convex.ml";;
needs "Tensor/tr_arith_place_value.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_COST_UPPER_LIFT_OI = prove
 (`!(k:A ring).
        ring_0 k IN ring_carrier (ring_of_integers k) /\
        ring_1 k IN ring_carrier (ring_of_integers k) /\
        (!x y. x IN ring_carrier (ring_of_integers k) /\
               y IN ring_carrier (ring_of_integers k)
               ==> ring_mul k x y IN ring_carrier (ring_of_integers k)) /\
        (!x y. x IN ring_carrier (ring_of_integers k) /\
               y IN ring_carrier (ring_of_integers k)
               ==> ring_sub k x y IN ring_carrier (ring_of_integers k)) /\
        (!x y. x IN ring_carrier (ring_of_integers k) /\
               y IN ring_carrier (ring_of_integers k)
               ==> ring_add k x y IN ring_carrier (ring_of_integers k)) /\
        (!(s:C->bool) (g:C->A).
               (!i. i IN s ==> g i IN ring_carrier (ring_of_integers k))
               ==> ring_product k s g IN ring_carrier (ring_of_integers k)) /\
        (!(s:C->bool) (g:C->A).
               (!i. i IN s ==> g i IN ring_carrier (ring_of_integers k))
               ==> ring_sum k s g IN ring_carrier (ring_of_integers k))`,
  ASM_SMT_TAC[RING_0; RING_OF_INTEGERS; RING_1; RING_MUL; RING_SUB; RING_ADD;
    RING_PRODUCT_RING_OF_INTEGERS; RING_PRODUCT; RING_SUM_RING_OF_INTEGERS; RING_SUM]);;

let ABC_COST_UPPER_LIFT_RED = prove
 (`!(k:A ring) (f:B ring) red.
        ring_homomorphism (ring_of_integers k,f) red
        ==> red (ring_0 k) = ring_0 f /\
            red (ring_1 k) = ring_1 f /\
            (!x y. x IN ring_carrier (ring_of_integers k) /\
                   y IN ring_carrier (ring_of_integers k)
                   ==> red (ring_mul k x y) = ring_mul f (red x) (red y)) /\
            (!x y. x IN ring_carrier (ring_of_integers k) /\
                   y IN ring_carrier (ring_of_integers k)
                   ==> red (ring_sub k x y) = ring_sub f (red x) (red y)) /\
            (!(s:C->bool) (g:C->A).
                   FINITE s /\
                   (!i. i IN s ==> g i IN ring_carrier (ring_of_integers k))
                   ==> red (ring_product k s g) =
                       ring_product f s (\i. red (g i))) /\
            (!(s:C->bool) (g:C->A).
                   FINITE s /\
                   (!i. i IN s ==> g i IN ring_carrier (ring_of_integers k))
                   ==> red (ring_sum k s g) = ring_sum f s (\i. red (g i))) /\
            (!x. x IN ring_carrier (ring_of_integers k)
                 ==> red x IN ring_carrier f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ASM_SMT_TAC[RING_HOMOMORPHISM_PRODUCT; RING_PRODUCT_RING_OF_INTEGERS; o_DEF];
    ASM_SMT_TAC[RING_HOMOMORPHISM_SUM; RING_SUM_RING_OF_INTEGERS; o_DEF];
    UNDISCH_TAC `ring_homomorphism (ring_of_integers (k:A ring),(f:B ring)) red` THEN
    REWRITE_TAC[ring_homomorphism] THEN SET_TAC[]]);;

let ABC_COST_UPPER_LIFT_OI_SUBSET = prove
 (`!(k:A ring) x. x IN ring_carrier (ring_of_integers k)
                  ==> x IN ring_carrier k`,
  MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]);;

let ABC_COST_UPPER_LIFT_UPPER_PRICE = prove
 (`!(k:A ring) (f:B ring) (av:A->real) (pr:plane_price)
    (red:A->B).
        field f /\ rh_plane_price k av pr /\
        ring_homomorphism (ring_of_integers k,f) red /\
        (!y. y IN ring_carrier f
             ==> ?x. x IN ring_carrier (ring_of_integers k) /\ red x = y)
        ==> abc_cost_upper_price f
              (\M Z c. ?U. (!y. y IN tr_tensor_layout_fmt M
                                ==> U y IN ring_carrier (ring_of_integers k)) /\
                           (!y. y IN tr_tensor_layout_fmt M ==> red (U y) = Z y) /\
                           rh_bot_le (pr M U) (SOME c))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_plane_price]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_price]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_flex_price]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_UPPER_LIFT_RED) THEN
  MP_TAC(SPEC_ALL ABC_COST_UPPER_LIFT_OI) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `ch:B->A` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  ASM_REWRITE_TAC[abc_cost_upper_price] THEN
  REPEAT CONJ_TAC) THENL
 [(REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `U:idx->A` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  EXISTS_TAC `U:idx->A` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC RH_BOT_LE_TRANS `SOME (b:real)` THEN
  ASM_REWRITE_TAC[RH_BOT_LE]);
  (REPEAT GEN_TAC THEN EXISTS_TAC `\x:idx. ring_0 (k:A ring)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(pr:plane_price) L (\x:idx. ring_0 (k:A ring)) = NONE`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_0]; REWRITE_TAC[RH_BOT_LE]]);
  (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `U1:idx->A` STRIP_ASSUME_TAC)
                    (X_CHOOSE_THEN `U2:idx->A` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `tr_tensor_tmul (k:A ring) U1 U2` THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_TMUL_APPLY] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND];
    ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND];
    ASM_SMT_TAC[ABC_COST_UPPER_LIFT_OI_SUBSET; RH_BOT_ADD;
      RH_BOT_LE_ADD2]]);
  ((REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `U1:idx->A` STRIP_ASSUME_TAC) MP_TAC)) THEN
  REWRITE_TAC[tr_tensor_layout_res; tr_tensor_layout_pure] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:idx->B` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s:real^2->bool` (X_CHOOSE_THEN `c:B`
      (X_CHOOSE_THEN `gi:real^2->idx->B` STRIP_ASSUME_TAC)))
    ASSUME_TAC)) THEN
  ABBREV_TAC
   `g' = \x:idx. ring_mul (k:A ring) ((ch:B->A) c)
                  (ring_product k (s:real^2->bool) (\i. ch ((gi:real^2->idx->B) i x)))` THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt
               (tr_tensor_layout_prod (L:(real^2)layout) M)
        ==> (g':idx->A) x IN ring_carrier (ring_of_integers k) /\
            (red:A->B) (g' x) = (g:idx->B) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:idx` THEN DISCH_TAC THEN EXPAND_TAC "g'" THEN
    SUBGOAL_THEN
     `!i. i IN (s:real^2->bool)
          ==> (ch:B->A) ((gi:real^2->idx->B) i x) IN
              ring_carrier (ring_of_integers (k:A ring)) /\
              (red:A->B) (ch (gi i x)) = gi i x`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABC_COST_UPPER_LIFT_OI; ABC_COST_UPPER_LIFT_RED] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC]) THEN
(EXISTS_TAC
   `\y. ring_sum (k:A ring) (tr_tensor_layout_fmt (L:(real^2)layout))
          (\x. ring_mul k ((U1:idx->A) x) ((g':idx->A) (ixpair x y)))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x y. x IN tr_tensor_layout_fmt (L:(real^2)layout) /\
          y IN tr_tensor_layout_fmt (M:(real^2)layout)
          ==> ixpair x y IN tr_tensor_layout_fmt (tr_tensor_layout_prod L M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_COST_UPPER_LIFT_OI];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`tr_tensor_layout_fmt (L:(real^2)layout)`;
                   `\x. ring_mul (k:A ring) ((U1:idx->A) x) ((g':idx->A) (ixpair x y))`]
      (el 5 (CONJUNCTS (MATCH_MP ABC_COST_UPPER_LIFT_RED
        (ASSUME `ring_homomorphism (ring_of_integers (k:A ring),(f:B ring)) red`))))) THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RING_SUM_EQ];
    (TRANS_TAC RH_BOT_LE_TRANS `(pr:plane_price) L U1` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `g':idx->A` THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_COST_UPPER_LIFT_OI_SUBSET];
    REWRITE_TAC[tr_tensor_layout_pure] THEN
    MAP_EVERY EXISTS_TAC
     [`s:real^2->bool`; `(ch:B->A) c`; `\i x. (ch:B->A) ((gi:real^2->idx->B) i x)`] THEN
    ASM_SMT_TAC[ABC_COST_UPPER_LIFT_OI_SUBSET; tr_tensor_layout_at];
    ASM_SMT_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INTEGERS]])]));
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `UU:idx->idx->A` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC `\x. ring_sum (k:A ring) (J:idx->bool) (\i. (UU:idx->idx->A) i x)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_COST_UPPER_LIFT_OI];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ABC_COST_UPPER_LIFT_RED] THEN ASM_SMT_TAC[RING_SUM_EQ];
    MP_TAC(ISPECL [`k:A ring`; `tr_tensor_flat_width`; `av:A->real`;
                   `pr:plane_price`; `J:idx->bool`;
                   `s:real^2->bool`; `L:(real^2)layout`; `UU:idx->idx->A`;
                   `SOME(b:real)`] RH_PRICE_VAL_SUM_LE) THEN
    ASM_SIMP_TAC[RH_BOT_ADD; ABC_COST_UPPER_LIFT_OI_SUBSET]]);
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `UU:idx->idx->A` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC `tr_tensor_tpi (k:A ring) (J:idx->bool) (UU:idx->idx->A)` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI] THEN
  SUBGOAL_THEN
   `!y i. y IN ixpi J (\i. tr_tensor_layout_fmt ((D:idx->(real^2)layout) i)) /\ i IN J
          ==> (UU:idx->idx->A) i (ixapp J y i) IN ring_carrier (ring_of_integers (k:A ring)) /\
              (red:A->B) (UU i (ixapp J y i)) = (TT:idx->idx->B) i (ixapp J y i)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_tpi; ABC_COST_UPPER_LIFT_OI];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_tpi] THEN
    MP_TAC(ISPECL [`J:idx->bool`; `\i. (UU:idx->idx->A) i (ixapp J y i)`]
      (el 4 (CONJUNCTS (MATCH_MP ABC_COST_UPPER_LIFT_RED
        (ASSUME `ring_homomorphism (ring_of_integers (k:A ring),(f:B ring)) red`))))) THEN
    ASM_SMT_TAC[RING_PRODUCT_EQ];
    MP_TAC(ISPECL [`k:A ring`; `av:A->real`; `pr:plane_price`; `J:idx->bool`;
                   `D:idx->(real^2)layout`; `UU:idx->idx->A`]
      RH_FLEX_PRICE_VAL_TPI) THEN
    ASM_SIMP_TAC[ABC_COST_UPPER_LIFT_OI_SUBSET; ABC_COST_UPPER_COLD_BOT_SUM_LE_LEMMA]]);
  (REPEAT GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `tr_tensor_wire (k:A ring)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_wire];
    ASM_SMT_TAC[tr_tensor_wire];
    ASM_SIMP_TAC[ABC_COST_PRICE_VAL_WIRE_LE]])]);;

let ABC_COST_UPPER_LIFT_PRICE_CONGR = prove
 (`!(k:A ring) v (P:flex_price) L TT U.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = U x)
        ==> P L TT = P L U`,
  MESON_TAC[RH_FLEX_PRICE_CONGR]);;

let ABC_COST_UPPER_LIFT_SUB_ADD = prove
 (`!(r:A ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_add r (ring_sub r x y) y = x`,
  MESON_TAC[RING_RULE `ring_add r (ring_sub r x y) y:A = x`]);;

let ABC_COST_UPPER_LIFT_RLOG_LE = prove
 (`!m n. m <= n ==> &0 <= lib_rlog(&m) /\ lib_rlog(&m) <= lib_rlog(&n)`,
  ASM_SMT_TAC[LIB_RLOG_NUM; LOG_POS; LIB_RLOG_MONO_LE]);;

let ABC_COST_UPPER_LIFT_VAL_LIFT_LE = prove
 (`!(k:A ring) (f:B ring) (av:A->real) (pr:plane_price)
    (red:A->B) (w:real) (n:num) (L:(real^2)layout) (TT:idx->A) (U:idx->A) (c:real)
    (s:real^2->bool).
        rh_plane_price k av pr /\
        ring_homomorphism (ring_of_integers k,f) red /\
        (!x. x IN ring_carrier (ring_of_integers k) /\ ~(red x = ring_0 f)
             ==> av x = &1) /\
        (!x. x IN ring_carrier (ring_of_integers k) /\ red x = ring_0 f
             ==> rh_bot_le (rh_log_bot (av x)) (SOME(--(w * lib_rlog(&n))))) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier (ring_of_integers k)) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> U x IN ring_carrier (ring_of_integers k)) /\
        (!x. x IN tr_tensor_layout_fmt L ==> red (U x) = red (TT x)) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(red (TT x) = ring_0 f)) /\
        rh_bot_le (pr L U) (SOME c) /\
        FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        tr_tensor_flat_width s <= w /\ CARD (tr_tensor_layout_fmt L) <= n
        ==> rh_bot_le (pr L TT) (SOME(c + tr_tensor_flat_width s * log(&2)))`,
  (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "unit") (CONJUNCTS_THEN2 (LABEL_TAC "small")
      STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [rh_plane_price]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_price]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_UPPER_LIFT_RED) THEN
  MP_TAC(SPEC_ALL ABC_COST_UPPER_LIFT_OI) THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_bot_le (SOME(&0)) ((pr:plane_price) L U)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `av:A->real`; `pr:plane_price`;
                   `L:(real^2)layout`; `U:idx->A`; `x:idx`]
      RH_FLEX_PRICE_ENTRY_LE_VAL) THEN
    ASM_SIMP_TAC[ABC_COST_UPPER_LIFT_OI_SUBSET; rh_log_bot; REAL_OF_NUM_EQ; ARITH; REAL_ABS_NUM;
      LOG_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bot_le ((pr:plane_price) L
                 (\x. ring_sub (k:A ring) ((TT:idx->A) x) ((U:idx->A) x)))
              (SOME(&0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `tr_tensor_flat_width`; `av:A->real`; `pr:plane_price`;
                   `s:real^2->bool`; `L:(real^2)layout`;
                   `\x. ring_sub (k:A ring) ((TT:idx->A) x) ((U:idx->A) x)`;
                   `SOME(--(w * lib_rlog(&n)))`] RH_PRICE_VAL_LE_OF_ENTRY_LE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[ABC_COST_UPPER_LIFT_OI_SUBSET; RING_SUB_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[RH_BOT_ADD] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC RH_BOT_LE_TRANS THEN
      EXISTS_TAC (rand(concl th)) THEN CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]) THEN
    REWRITE_TAC[RH_BOT_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> --b + a <= &0`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[ABC_COST_UPPER_LIFT_RLOG_LE];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `tr_tensor_flat_width`; `av:A->real`; `pr:plane_price`;
                 `s:real^2->bool`; `L:(real^2)layout`;
                 `\x. ring_sub (k:A ring) ((TT:idx->A) x) ((U:idx->A) x)`;
                 `U:idx->A`] RH_PRICE_VAL_ADD_LE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ABC_COST_UPPER_LIFT_OI_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(pr:plane_price) L
      (\x. ring_add (k:A ring) (ring_sub k ((TT:idx->A) x) ((U:idx->A) x)) (U x)) =
    pr L TT`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ABC_COST_UPPER_LIFT_PRICE_CONGR THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `av:A->real`] THEN
    ASM_SIMP_TAC[ABC_COST_UPPER_LIFT_OI_SUBSET; ABC_COST_UPPER_LIFT_SUB_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bot_max ((pr:plane_price) L
                  (\x. ring_sub (k:A ring) ((TT:idx->A) x) ((U:idx->A) x)))
               (pr L U) = pr L U`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[rh_bot_max; RH_BOT_LE_TRANS];
    ALL_TAC] THEN
  DISCH_TAC THEN TRANS_TAC RH_BOT_LE_TRANS `rh_bot_add ((pr:plane_price) L
    U) (SOME(tr_tensor_flat_width s * log(&2)))` THEN
  ASM_REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2 RH_BOT_ADD))] THEN
  MATCH_MP_TAC RH_BOT_LE_ADD2 THEN ASM_REWRITE_TAC[RH_BOT_LE_REFL]));;

let ABC_COST_UPPER_LIFT_HAS_MID = prove
 (`!(k:A ring) (f:B ring) (av:A->real) (pr:plane_price)
    (red:A->B) (w:real) (n:num).
        rh_plane_price k av pr /\
        ring_homomorphism (ring_of_integers k,f) red /\
        (!x. x IN ring_carrier (ring_of_integers k) /\ ~(red x = ring_0 f)
             ==> av x = &1) /\
        (!x. x IN ring_carrier (ring_of_integers k) /\ red x = ring_0 f
             ==> rh_bot_le (rh_log_bot (av x)) (SOME(--(w * lib_rlog(&n)))))
        ==> abc_cost_upper_price_has_mid f
              (\M Z c. ?U. (!y. y IN tr_tensor_layout_fmt M
                                ==> U y IN ring_carrier (ring_of_integers k)) /\
                           (!y. y IN tr_tensor_layout_fmt M ==> red (U y) = Z y) /\
                           rh_bot_le (pr M U) (SOME c)) w n`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[abc_cost_upper_price_has_mid] THEN
  MAP_EVERY X_GEN_TAC [`L:(real^2)layout`; `pa:real^2->real^2`; `pb:real^2->real^2`;
                       `Z:idx->B`; `u:real`; `v:real`; `s:real^2->bool`] THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `T1:idx->A` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `V:idx->A` STRIP_ASSUME_TAC)
       STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE o
              GEN_REWRITE_RULE I [rh_plane_price]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_UPPER_LIFT_RED) THEN
  MP_TAC(SPEC_ALL ABC_COST_UPPER_LIFT_OI) THEN STRIP_TAC THEN
  ASM_CASES_TAC `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout) ==> (Z:idx->B) x = ring_0 f` THENL
   [EXISTS_TAC `\x:idx. ring_0 (k:A ring)` THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_FLEX_PRICE_VAL_ZERO th]) THEN
    REWRITE_TAC[RH_BOT_LE];
    ALL_TAC]) THEN
  (FIRST_X_ASSUM(X_CHOOSE_THEN `x0:idx` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  EXISTS_TAC `T1:idx->A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `av:A->real`; `pr:plane_price`; `red:A->B`;
                 `w:real`; `n:num`; `tr_tensor_layout_map (L:(real^2)layout) (pb:real^2->real^2)`;
                 `T1:idx->A`; `V:idx->A`; `v:real`; `s:real^2->bool`]
    ABC_COST_UPPER_LIFT_VAL_LIFT_LE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_MAP];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!p:real^2->real^2.
      (pr:plane_price) (tr_tensor_layout_map L p) T1 =
      SOME(rh_flex_price_real pr (tr_tensor_layout_map L p) T1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_REAL; TR_TENSOR_LAYOUT_REL_MAP; ABC_COST_UPPER_LIFT_OI_SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; RH_BOT_LE]) THEN
                          REWRITE_TAC[th; RH_BOT_LE]) THEN
  MP_TAC(ISPECL [`k:A ring`; `av:A->real`; `pr:plane_price`;
                 `L:(real^2)layout`; `T1:idx->A`] RH_PRICE_CONVEX_ON_REAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ABC_COST_UPPER_LIFT_OI_SUBSET]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`pa:real^2->real^2`; `pb:real^2->real^2`;
                             `inv(&2)`; `inv(&2)`]) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN TRANS_TAC REAL_LE_TRANS `inv(&2) * rh_flex_price_real
    (pr:plane_price) (tr_tensor_layout_map (L:(real^2)layout)
    (pa:real^2->real^2)) T1 + inv(&2) * rh_flex_price_real pr (tr_tensor_layout_map L
    (pb:real^2->real^2)) T1` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REAL_ARITH_TAC]));;

let ABC_COST_UPPER_LIFT_PLANE_AV_LE_ONE = prove
 (`!(k:A ring) av (pr:plane_price) x.
        rh_plane_price k av pr /\ x IN ring_carrier (ring_of_integers k)
        ==> av x <= &1`,
  ASM_SMT_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INTEGERS; rh_flex_price; RH_PRICE_FLEX_PRICE;
    rh_plane_price]);;

let ABC_COST_UPPER_LIFT_WIRE = prove
 (`!(k:A ring) (f:B ring) red p.
        ring_homomorphism (ring_of_integers k,f) red
        ==> tr_tensor_wire k p IN ring_carrier (ring_of_integers k) /\
            red (tr_tensor_wire k p) = tr_tensor_wire f p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_UPPER_LIFT_RED) THEN
  ASM_SMT_TAC[ABC_COST_UPPER_LIFT_OI; tr_tensor_wire]);;

let ABC_COST_LIFT_EXISTS_RECOVERS = prove
 (`!(k:A ring) (f:B ring) (H:plane_price)
    (t:real) (q:A->bool) (av:A->real)
    (pr:plane_price) (red:A->B) (w:real) (n:num)
    (L:(real^2)layout) (TT:idx->A).
        number_field k /\ field f /\ rh_cold_price k H /\
        q IN tr_arith_fin_place k /\
        rh_cold_price_sample k H k (\x. x) t q av pr /\
        ring_homomorphism (ring_of_integers k,f) red /\
        (!y. y IN ring_carrier f
             ==> ?x. x IN ring_carrier (ring_of_integers k) /\ red x = y) /\
        (!x. x IN ring_carrier (ring_of_integers k) /\ ~(red x = ring_0 f)
             ==> av x = &1) /\
        (!x. x IN ring_carrier (ring_of_integers k) /\ red x = ring_0 f
             ==> rh_bot_le (rh_log_bot (av x))
                           (SOME(--(w * lib_rlog(&n))))) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier (ring_of_integers k)) /\
        ((?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k))
         ==> ?x. x IN tr_tensor_layout_fmt L /\ ~(red (TT x) = ring_0 f)) /\
        rh_bot_le (H L TT) (rh_bot_add (pr L TT) (SOME(&1)))
        ==> ?cheap. abc_cost_upper_price f cheap /\
                    abc_cost_upper_price_recovers f cheap w n k H red L TT`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_cold_price_sample]) THEN
  EXISTS_TAC
   `\M Z c. ?U. (!y. y IN tr_tensor_layout_fmt M
                     ==> U y IN ring_carrier (ring_of_integers (k:A ring))) /\
                (!y. y IN tr_tensor_layout_fmt M ==> (red:A->B) (U y) = Z y) /\
                rh_bot_le ((pr:plane_price) M U)
                          (SOME c)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_COST_UPPER_LIFT_UPPER_PRICE];
    ALL_TAC] THEN
  REWRITE_TAC[abc_cost_upper_price_recovers] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_COST_UPPER_LIFT_HAS_MID THEN
    EXISTS_TAC `av:A->real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    STRIP_TAC THEN EXISTS_TAC `U:idx->A` THEN ASM_SMT_TAC[RH_BOT_LE_TRANS;
      ABC_COST_UPPER_LIFT_OI_SUBSET; ABC_COST_UPPER_LIFT_PLANE_AV_LE_ONE];
    ALL_TAC]) THEN
  (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `V:idx->A` STRIP_ASSUME_TAC)
       STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_UPPER_LIFT_RED) THEN
  MP_TAC(SPEC_ALL ABC_COST_UPPER_LIFT_OI) THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE o
              GEN_REWRITE_RULE I [rh_plane_price]) THEN
  ASM_CASES_TAC
   `?x. x IN tr_tensor_layout_fmt (L:(real^2)layout) /\ ~((TT:idx->A) x = ring_0 k)`
  THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_BOT_ADD; RH_BOT_LE; RH_FLEX_PRICE_VAL_EQ_BOT; RH_COLD_PRICE_PRICE;
      ABC_COST_UPPER_LIFT_OI_SUBSET]]) THEN
  (SUBGOAL_THEN
   `?x. x IN tr_tensor_layout_fmt (L:(real^2)layout) /\
        ~((red:A->B) ((TT:idx->A) x) = ring_0 f)`
  (X_CHOOSE_THEN `x1:idx` STRIP_ASSUME_TAC) THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (tr_tensor_layout_fmt (L:(real^2)layout))` ASSUME_TAC THENL
   [REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_layout_fmt
      (tr_tensor_layout_prod (L:(real^2)layout) (tr_tensor_layout_wire pa pb Y)) =
    ixprod (tr_tensor_layout_fmt L) (ixprod Y Y)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_WIRE]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                          ASSUME_TAC th) THEN
  SUBGOAL_THEN
   `!p. tr_tensor_wire (k:A ring) p IN ring_carrier (ring_of_integers k) /\
        (red:A->B) (tr_tensor_wire k p) = tr_tensor_wire f p`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC ABC_COST_UPPER_LIFT_WIRE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ixprod (tr_tensor_layout_fmt (L:(real^2)layout)) (ixprod Y Y)
        ==> tr_tensor_tmul (k:A ring) TT (tr_tensor_wire k) z IN
            ring_carrier (ring_of_integers k) /\
            (red:A->B) (tr_tensor_tmul k TT (tr_tensor_wire k) z) =
            tr_tensor_tmul f (\x. red (TT x)) (tr_tensor_wire f) z`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; TR_TENSOR_TMUL_APPLY];
    ALL_TAC] THEN
  MP_TAC(ASSUME `~(Y:idx->bool = {})`) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `y0:idx`)) THEN
  (MP_TAC(INST
   [`tr_tensor_layout_prod (L:(real^2)layout)
       (tr_tensor_layout_wire (pa:real^2) pb Y)`,`L:(real^2)layout`;
    `tr_tensor_tmul (k:A ring) TT (tr_tensor_wire k)`,`TT:idx->A`;
    `V:idx->A`,`U:idx->A`] (SPEC_ALL ABC_COST_UPPER_LIFT_VAL_LIFT_LE)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(ASM_SIMP_TAC[] THEN NO_TAC) THENL
     [(EXISTS_TAC `ixpair x1 (ixpair y0 y0)` THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_TMUL_APPLY; tr_tensor_wire;
               TR_BASIC_IXPAIR; RING_MUL_RID]);
      (MP_TAC(ISPECL [`L:(real^2)layout`; `tr_tensor_layout_wire (pa:real^2) pb Y`]
    TR_TENSOR_LAYOUT_SUPP_PROD) THEN
  MP_TAC(ISPECL [`tr_tensor_layout_atom (pa:real^2) Y`;
                 `tr_tensor_layout_atom (pb:real^2) Y`] TR_TENSOR_LAYOUT_SUPP_PROD) THEN
  MP_TAC(ISPECL [`pa:real^2`; `Y:idx->bool`] TR_TENSOR_LAYOUT_SUPP_ATOM) THEN
  MP_TAC(ISPECL [`pb:real^2`; `Y:idx->bool`] TR_TENSOR_LAYOUT_SUPP_ATOM) THEN
  ASM_REWRITE_TAC[GSYM tr_tensor_layout_wire] THEN
  MAP_EVERY UNDISCH_TAC
   [`tr_tensor_layout_supp (L:(real^2)layout) SUBSET s`;
    `(pa:real^2) IN s`; `(pb:real^2) IN s`] THEN
  SET_TAC[]);
      (ASM_SIMP_TAC[TR_BASIC_CARD_IXPROD; TR_BASIC_FINITE_IXPROD; GSYM EXP_2])];
    (DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `av:A->real`; `pr:plane_price`; `L:(real^2)layout`;
                 `tr_tensor_layout_wire (pa:real^2) pb Y`; `TT:idx->A`;
                 `tr_tensor_wire (k:A ring)`] RH_FLEX_PRICE_VAL_TMUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_COST_UPPER_LIFT_OI_SUBSET];
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
  MP_TAC(ISPECL [`k:A ring`; `av:A->real`; `pr:plane_price`;
                 `pa:real^2`; `pb:real^2`; `Y:idx->bool`] ABC_COST_PRICE_VAL_WIRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  MP_TAC(ISPECL [`k:A ring`; `av:A->real`; `pr:plane_price`; `L:(real^2)layout`;
                 `TT:idx->A`] RH_FLEX_PRICE_VAL_EQ_REAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_COST_UPPER_LIFT_OI_SUBSET];
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; RH_BOT_ADD; RH_BOT_LE]))] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(repeat rator (concl th))) = "rh_bot_le" &&
        free_in `H:plane_price` (concl th)
    with Failure _ -> false)) THEN
  SPEC_TAC(`(H:plane_price) L TT`, `h:real option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_ADD; RH_BOT_LE] THEN
  GEN_TAC THEN DISCH_TAC THEN ASM_REAL_ARITH_TAC)]));;
