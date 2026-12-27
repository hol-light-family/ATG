(* ------------------------------------------------------------------------- *)
(* Finishing the patch argument: clip exponents (keep the terms of an        *)
(* accurate approximation in an exponent window; the residual splits into    *)
(* two corrections at the edges of the window,                               *)
(* TR_TENSOR_DIAGONAL_PATCH_CLIP), write the corrections exactly by wide     *)
(* pieces (TR_TENSOR_DIAGONAL_PATCH_EDGE_EXPANSION), so that a straightened  *)
(* polygon is an exact sum of few pieces within the width budgets            *)
(* (TR_TENSOR_DIAGONAL_PATCH_POLYGON_APPROX_EXACT_EXPANSION); finally extend *)
(* from the bounded message alphabet by zero, masking the weights of states  *)
(* with oversized leg messages (tr_tensor_diagonal_patch_mask,               *)
(* TR_TENSOR_DIAGONAL_PATCH_PARTITION_MASK). This proves that the crossing   *)
(* rule implies the patch rule:                                              *)
(* TR_TENSOR_DIAGONAL_CROSSING_IMPLIES_PATCH_ASSEMBLY_STEP states the        *)
(* implication itself, tr_tensor_diagonal_crossing_rule ==>                  *)
(* tr_tensor_diagonal_patch_rule; no proposition names it.                   *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_patch_spec.ml,         *)
(* Tensor/tr_tensor_diagonal_patch_straighten.ml,                            *)
(* Tensor/tr_tensor_diagonal_patch_decoder.ml and                            *)
(* Tensor/tr_tensor_diagonal_patch_local.ml):                                *)
(* - Sums over finite families are sums over finite index sets Ix of any     *)
(*   type, with CARD Ix for the number of indices; the indices i with e i    *)
(*   in the window are the subset of Ix of those i. A family of r members    *)
(*   is a function on the numbers below r.                                   *)
(* - Pieces are records (num)tr_tensor_diagonal_patch_piece with the         *)
(*   validity tr_tensor_diagonal_patch_piece s t; the pieces produced here   *)
(*   have states in num, as those of TR_TENSOR_DIAGONAL_PATCH_THIN_EXPAND.   *)
(*   Functions on the boundary inputs are functions on num->num#num, and     *)
(*   their properties are stated on the members of                           *)
(*   tr_tensor_diagonal_patch_bdy w s.                                       *)
(* - TR_TENSOR_DIAGONAL_PATCH_POLYGON_APPROX_EXACT_EXPANSION: the index set  *)
(*   of the pieces is a finite set of numbers; the polygon validity          *)
(*   (tr_tensor_diagonal_patch_polygon N w s P) is explicit; polygons of     *)
(*   any state type.                                                         *)
(* - Masking: the legs are a function leg on the numbers below s, and the    *)
(*   constants take s explicitly                                             *)
(*   (tr_tensor_diagonal_patch_keeps w s r leg v a, _mask w s r leg v,       *)
(*   _legal w s x, _piece_masked w s t). The mask keeps the state set and    *)
(*   messages and zeroes the weight of the states that do not keep the leg   *)
(*   messages small. Under the small rules at w the masked weights are the   *)
(*   original ones on the states only, not as functions on the state type,   *)
(*   so TR_TENSOR_DIAGONAL_PATCH_MASK_ID is stated in the form in which it   *)
(*   is used: the masked partition function is the original one.             *)
(*   TR_TENSOR_DIAGONAL_PATCH_PARTITION_MASK has the hypotheses FINITE V     *)
(*   and legs in the darts of V. TR_TENSOR_DIAGONAL_PATCH_TO_BDY gives a     *)
(*   boundary input agreeing with x below s (boundary inputs are             *)
(*   EXTENSIONAL).                                                           *)
(* - The masked piece is valid, TR_TENSOR_DIAGONAL_PATCH_PIECE_MASKED, and   *)
(*   its value is the masked value,                                          *)
(*   TR_TENSOR_DIAGONAL_PATCH_PIECE_EVAL_MASKED.                             *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 24 of the 25 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_patch_spec.ml";;
needs "Tensor/tr_tensor_diagonal_patch_initial.ml";;
needs "Tensor/tr_tensor_diagonal_patch_straighten.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Clipping exponents.                                                       *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_PATCH_CLIP = prove
 (`!(Ix:I->bool) (x:int) (e:I->int) (f:I->real) b w l h m.
     FINITE Ix /\ abs x <= &2 pow b /\
     (!i. i IN Ix ==> tr_tensor_diagonal_patch_above (e i) (f i)) /\
     (!i. i IN Ix ==> tr_tensor_diagonal_patch_below (e i + &b) (f i)) /\
     CARD Ix <= 2 EXP w /\ b + w + 2 <= m /\
     tr_tensor_diagonal_patch_almost (l + h) (real_of_int x) (sum Ix f)
     ==> ?y z:int.
           abs y <= &2 pow m /\ abs z <= &2 pow m /\
           real_of_int x =
           sum {i | i IN Ix /\ --(&l) <= e i /\ e i <= &h} f +
           (&2 zpow (--(&l)) * real_of_int y + &2 zpow (&h) * real_of_int z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `mid = sum {i | i IN Ix /\ --(&l) <= (e:I->int) i /\ e i <= &h} (f:I->real)` THEN
  ABBREV_TAC `lw = sum (Ix:I->bool) (\i. if (e:I->int) i < --(&l) then (f:I->real) i else &0)` THEN
  ABBREV_TAC `hg = sum (Ix:I->bool) (\i. if &h < (e:I->int) i then (f:I->real) i else &0)` THEN
  SUBGOAL_THEN `sum (Ix:I->bool) (f:I->real) = mid + lw + hg` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["mid"; "lw"; "hg"] THEN
    SIMP_TAC[SUM_RESTRICT_SET; GSYM SUM_ADD; ASSUME `FINITE (Ix:I->bool)`] THEN
    ASM_SMT_TAC[SUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_patch_above (--(&l)) mid` ASSUME_TAC THENL
   [EXPAND_TAC "mid" THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_ABOVE_SUM THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_ABOVE_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_patch_below (&w + (&h + &b)) mid` ASSUME_TAC THENL
   [EXPAND_TAC "mid" THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_BELOW_SUM THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_BELOW_MONO;
      CARD_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_patch_above (&h) hg` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_ABOVE_SUM; TR_TENSOR_DIAGONAL_PATCH_ABOVE_ZERO;
      TR_TENSOR_DIAGONAL_PATCH_ABOVE_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_patch_below (&w + (--(&l) + &b)) lw` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_BELOW_SUM; TR_TENSOR_DIAGONAL_PATCH_BELOW_ZERO;
      TR_TENSOR_DIAGONAL_PATCH_BELOW_MONO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=) `tr_tensor_diagonal_patch_almost`)) (concl th))) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_patch_almost] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `hi = (u:real) + hg` THEN
  ABBREV_TAC `lo = real_of_int x - mid - hi` THEN
  SUBGOAL_THEN `tr_tensor_diagonal_patch_above (&h) hi` ASSUME_TAC THENL
   [EXPAND_TAC "hi" THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_ABOVE_ADD THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_ABOVE_MONO THEN
    EXISTS_TAC `&(l + h):int` THEN ASM_REWRITE_TAC[INT_OF_NUM_LE] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_patch_above (--(&l)) lo` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_ABOVE_SUB; TR_TENSOR_DIAGONAL_PATCH_ABOVE_MONO;
      TR_TENSOR_DIAGONAL_PATCH_ABOVE_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_patch_below ((&w + (--(&l) + &b)) + &1) lo` ASSUME_TAC THENL
   [SUBGOAL_THEN `lo = (real_of_int x - (mid + lw + hg) - u) + lw` SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["lo"; "hi"] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_BELOW_ADD; TR_TENSOR_DIAGONAL_PATCH_BELOW_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_patch_below (((&w + (&h + &b)) + &1) + &1) hi` ASSUME_TAC THENL
   [SUBGOAL_THEN `hi = (real_of_int x - mid) - lo` SUBST1_TAC THENL
     [EXPAND_TAC "lo" THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_BELOW_SUB; TR_TENSOR_DIAGONAL_PATCH_BELOW_MONO;
      TR_TENSOR_DIAGONAL_PATCH_BELOW_INT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`--(&l):int`; `lo:real`; `m:num`] TR_TENSOR_DIAGONAL_PATCH_STRIP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_BELOW_MONO];
    DISCH_THEN(X_CHOOSE_THEN `y:int` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPECL [`&h:int`; `hi:real`; `m:num`] TR_TENSOR_DIAGONAL_PATCH_STRIP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_BELOW_MONO];
    DISCH_THEN(X_CHOOSE_THEN `z:int` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `y:int` THEN EXISTS_TAC `z:int` THEN ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_PATCH_EDGE_EXPANSION = prove
 (`!K M L H w s (tau:(num->num#num)->int) (e:int).
     0 < s /\ s <= 4 * K /\
     (!x. x IN tr_tensor_diagonal_patch_bdy w s ==> abs (tau x) <= &2 pow (M * w)) /\
     (e = --(&(L * w)) \/ e = &(H * w))
     ==> ?t:num->(num)tr_tensor_diagonal_patch_piece.
           (!i. i < M * w + 1
                ==> tr_tensor_diagonal_patch_piece s (t i) /\
                    tr_tensor_diagonal_patch_piece_bounds (t i) K M L H w) /\
           !x. x IN tr_tensor_diagonal_patch_bdy w s
               ==> &2 zpow e * real_of_int (tau x) =
                   sum {i | i < M * w + 1} (\i. tr_tensor_diagonal_patch_piece_term s (t i) x)`,
  MAP_EVERY X_GEN_TAC [`K:num`; `M:num`; `L:num`; `H:num`; `w:num`; `s:num`;
                       `tf:(num->num#num)->int`; `e:int`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `3 * (2 * w * s) + 2 * w <= 1000 * (K + 1) * w` ASSUME_TAC THENL
   [SUBGOAL_THEN `w * s <= w * 4 * K` MP_TAC THENL
     [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`w:num`; `s:num`; `tf:(num->num#num)->int`; `2 * w * s`; `e:int`; `M * w`]
    TR_TENSOR_DIAGONAL_PATCH_THIN_EXPAND) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_THIN_WIDE] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_patch_piece_bounds; INT_OF_NUM_MUL;
    TR_TENSOR_DIAGONAL_LOCAL_RULE_SMALL_MONO; tr_tensor_diagonal_patch_piece_small]);;

let TR_TENSOR_DIAGONAL_PATCH_FINISH_DIV3 = prove
 (`!i. ((3 * i) DIV 3 = i /\ (3 * i) MOD 3 = 0) /\
       ((3 * i + 1) DIV 3 = i /\ (3 * i + 1) MOD 3 = 1) /\
       ((3 * i + 2) DIV 3 = i /\ (3 * i + 2) MOD 3 = 2)`,
  GEN_TAC THEN REPEAT((MATCH_MP_TAC DIVMOD_UNIQ THEN ARITH_TAC) ORELSE CONJ_TAC));;

let TR_TENSOR_DIAGONAL_PATCH_FINISH_MOD3_NE = prove
 (`!x y. ~(3 * x = 3 * y + 1) /\ ~(3 * x = 3 * y + 2) /\ ~(3 * x + 1 = 3 * y + 2)`,
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `\n. n MOD 3`) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_FINISH_DIV3] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_PATCH_FINISH_COMBINE3 = prove
 (`!(R:num->bool) (A:num->bool) (B:num->bool) (t:num->X) (a:num->X) (b:num->X).
     FINITE R /\ FINITE A /\ FINITE B
     ==> ?(Ix:num->bool) (u:num->X).
           FINITE Ix /\ CARD Ix <= CARD R + CARD A + CARD B /\
           (!n. n IN Ix ==> (?i. i IN R /\ u n = t i) \/ (?i. i IN A /\ u n = a i) \/
                            (?i. i IN B /\ u n = b i)) /\
           (!g:X->real. sum Ix (\n. g (u n)) =
                        sum R (\i. g (t i)) + sum A (\i. g (a i)) + sum B (\i. g (b i)))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (\i. 3 * i) R UNION IMAGE (\i. 3 * i + 1) A UNION IMAGE (\i. 3 * i + 2) B` THEN
  EXISTS_TAC `\n. if n MOD 3 = 0 then (t:num->X) (n DIV 3)
                  else if n MOD 3 = 1 then (a:num->X) (n DIV 3) else (b:num->X) (n DIV 3)` THEN
  SUBGOAL_THEN
   `DISJOINT (IMAGE (\i. 3 * i) R) (IMAGE (\i. 3 * i + 1) A UNION IMAGE (\i. 3 * i + 2) B) /\
    DISJOINT (IMAGE (\i. 3 * i + 1) A) (IMAGE (\i. 3 * i + 2) B)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_UNION; IN_IMAGE; NOT_IN_EMPTY] THEN
    MESON_TAC[TR_TENSOR_DIAGONAL_PATCH_FINISH_MOD3_NE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE];
    ASM_SMT_TAC[CARD_UNION_LE; FINITE_IMAGE; FINITE_UNION; CARD_IMAGE_LE];
    ASM_SMT_TAC[IN_IMAGE];
    ASM_SIMP_TAC[SUM_UNION; FINITE_UNION; FINITE_IMAGE; SUM_IMAGE; EQ_ADD_RCANCEL; EQ_MULT_LCANCEL;
      ARITH_EQ; o_DEF; TR_TENSOR_DIAGONAL_PATCH_FINISH_DIV3]]);;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_APPROX_EXACT_EXPANSION = prove
 (`!N K M L H w s (P:(A)tr_tensor_diagonal_patch_polygon).
     tr_tensor_diagonal_patch_polygon N w s P /\
     tr_tensor_diagonal_patch_polygon_approx N w s P ((L + H) * w) w /\
     tr_tensor_diagonal_patch_polygon_small N w s P K /\
     0 < s /\ s <= 4 * K /\ 12000 * K * w + w + 2 <= M * w
     ==> ?(Ix:num->bool) (u:num->(num)tr_tensor_diagonal_patch_piece).
           FINITE Ix /\ CARD Ix <= 2 EXP w + 2 * (M * w + 1) /\
           (!i. i IN Ix ==> tr_tensor_diagonal_patch_piece s (u i) /\
                            tr_tensor_diagonal_patch_piece_bounds (u i) K M L H w) /\
           !x. x IN tr_tensor_diagonal_patch_bdy w s
               ==> real_of_int (tr_tensor_diagonal_patch_polygon_eval N P x) =
                   sum Ix (\i. tr_tensor_diagonal_patch_piece_term s (u i) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `tr_tensor_diagonal_patch_polygon_approx N w s (P:(A)tr_tensor_diagonal_patch_polygon)
                 ((L + H) * w) w` THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[tr_tensor_diagonal_patch_polygon_approx; RIGHT_ADD_DISTRIB]) THEN
  DISCH_THEN(X_CHOOSE_THEN `I0:num->bool`
    (X_CHOOSE_THEN `t:num->(num)tr_tensor_diagonal_patch_piece` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!x. x IN tr_tensor_diagonal_patch_bdy w s
                    ==> abs (tr_tensor_diagonal_patch_polygon_eval N (P:(A)tr_tensor_diagonal_patch_polygon) x)
                        <= &2 pow (12000 * K * w)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN TRANS_TAC INT_LE_TRANS `(&2:int) pow ((2 * K) * w)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_POLYGON_SMALL_EVAL_BOUND];
      MATCH_MP_TAC INT_POW_MONO THEN CONV_TAC INT_REDUCE_CONV THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN I0 ==> tr_tensor_diagonal_patch_piece_n
                                  ((t:num->(num)tr_tensor_diagonal_patch_piece) i) <= 12 * K`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_patch_piece];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i IN I0 /\ x IN tr_tensor_diagonal_patch_bdy w s
          ==> tr_tensor_diagonal_patch_below
                (tr_tensor_diagonal_patch_piece_e ((t:num->(num)tr_tensor_diagonal_patch_piece) i) +
                 &(12000 * K * w))
                (tr_tensor_diagonal_patch_piece_term s (t i) x)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_piece_term] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_BELOW_MUL THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_BELOW_POW] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_BELOW_INT THEN
    REWRITE_TAC[tr_tensor_diagonal_patch_piece_eval] THEN
    TRANS_TAC INT_LE_TRANS `(&2:int) pow ((1000 * w) * CARD {v:num | v <
      tr_tensor_diagonal_patch_piece_n ((t:num->(num)tr_tensor_diagonal_patch_piece) i)})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_ABS_PARTITION_LE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT2 o C MATCH_MP (ASSUME `(i:num) IN I0`)) THEN
      REWRITE_TAC[tr_tensor_diagonal_patch_piece_small];
      MATCH_MP_TAC INT_POW_MONO THEN REWRITE_TAC[CARD_NUMSEG_LT] THEN
      CONV_TAC INT_REDUCE_CONV THEN
      TRANS_TAC LE_TRANS `(1000 * w) * 12 * K` THEN CONJ_TAC THENL
       [REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN ASM_SIMP_TAC[]; ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_diagonal_patch_bdy w s
        ==> ?y z:int. abs y <= &2 pow (M * w) /\ abs z <= &2 pow (M * w) /\
              real_of_int (tr_tensor_diagonal_patch_polygon_eval N (P:(A)tr_tensor_diagonal_patch_polygon) x) =
              sum {i | i IN I0 /\
                       --(&(L * w)) <= tr_tensor_diagonal_patch_piece_e
                                         ((t:num->(num)tr_tensor_diagonal_patch_piece) i) /\
                       tr_tensor_diagonal_patch_piece_e (t i) <= &(H * w)}
                  (\i. tr_tensor_diagonal_patch_piece_term s (t i) x) +
              (&2 zpow (--(&(L * w))) * real_of_int y + &2 zpow (&(H * w)) * real_of_int z)`
  MP_TAC THENL
   [X_GEN_TAC `x:num->num#num` THEN DISCH_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`I0:num->bool`;
       `tr_tensor_diagonal_patch_polygon_eval N (P:(A)tr_tensor_diagonal_patch_polygon) x`;
       `\i. tr_tensor_diagonal_patch_piece_e ((t:num->(num)tr_tensor_diagonal_patch_piece) i)`;
       `\i. tr_tensor_diagonal_patch_piece_term s ((t:num->(num)tr_tensor_diagonal_patch_piece) i) x`;
       `12000 * K * w`; `w:num`; `L * w`; `H * w`; `M * w`] TR_TENSOR_DIAGONAL_PATCH_CLIP)) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_patch_above; tr_tensor_diagonal_patch_piece_term];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `y:(num->num#num)->int`
    (X_CHOOSE_THEN `z:(num->num#num)->int` ASSUME_TAC)) THEN
  MP_TAC(SPECL [`K:num`; `M:num`; `L:num`; `H:num`; `w:num`; `s:num`;
                `y:(num->num#num)->int`; `--(&(L * w)):int`]
    TR_TENSOR_DIAGONAL_PATCH_EDGE_EXPANSION) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->(num)tr_tensor_diagonal_patch_piece` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`K:num`; `M:num`; `L:num`; `H:num`; `w:num`; `s:num`;
                `z:(num->num#num)->int`; `&(H * w):int`]
    TR_TENSOR_DIAGONAL_PATCH_EDGE_EXPANSION) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->(num)tr_tensor_diagonal_patch_piece` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `CARD {i | i IN I0 /\
              --(&(L * w)) <= tr_tensor_diagonal_patch_piece_e
                                ((t:num->(num)tr_tensor_diagonal_patch_piece) i) /\
              tr_tensor_diagonal_patch_piece_e (t i) <= &(H * w)} <= 2 EXP w` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `CARD (I0:num->bool)` THEN ASM_SMT_TAC[CARD_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{i | i IN I0 /\
          --(&(L * w)) <= tr_tensor_diagonal_patch_piece_e
                            ((t:num->(num)tr_tensor_diagonal_patch_piece) i) /\
          tr_tensor_diagonal_patch_piece_e (t i) <= &(H * w)}`;
    `{i:num | i < M * w + 1}`; `{i:num | i < M * w + 1}`;
    `t:num->(num)tr_tensor_diagonal_patch_piece`;
    `a:num->(num)tr_tensor_diagonal_patch_piece`;
    `b:num->(num)tr_tensor_diagonal_patch_piece`] TR_TENSOR_DIAGONAL_PATCH_FINISH_COMBINE3) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT; ASSUME `FINITE (I0:num->bool)`]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Ix:num->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:num->(num)tr_tensor_diagonal_patch_piece` THEN
  REWRITE_TAC[CARD_NUMSEG_LT] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_patch_piece_small;
    tr_tensor_diagonal_patch_piece_bounds; INT_OF_NUM_MUL;
    TR_TENSOR_DIAGONAL_LOCAL_RULE_SMALL_MONO]);;

(* ------------------------------------------------------------------------- *)
(* Masking oversized leg messages.                                           *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_keeps = new_definition
 `tr_tensor_diagonal_patch_keeps w s (r:A->(S)tr_tensor_diagonal_local_rule) (leg:num->A#num) v a <=>
    !p. (?i. i < s /\ leg i = (v,p))
        ==> tr_tensor_diagonal_patch_fits w (tr_tensor_diagonal_local_rule_msg (r v) a p)`;;

let tr_tensor_diagonal_patch_mask = new_definition
 `tr_tensor_diagonal_patch_mask w s (r:A->(S)tr_tensor_diagonal_local_rule) (leg:num->A#num) v =
    tr_tensor_diagonal_mk_local_rule (tr_tensor_diagonal_local_rule_state (r v))
      (tr_tensor_diagonal_local_rule_msg (r v))
      (\a. if tr_tensor_diagonal_patch_keeps w s r leg v a
           then tr_tensor_diagonal_local_rule_wt (r v) a else &0)`;;

let TR_TENSOR_DIAGONAL_PATCH_FINISH_MASK_PARTS = prove
 (`!w s (r:A->(S)tr_tensor_diagonal_local_rule) (leg:num->A#num) v.
     tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_patch_mask w s r leg v) =
     tr_tensor_diagonal_local_rule_state (r v) /\
     tr_tensor_diagonal_local_rule_msg (tr_tensor_diagonal_patch_mask w s r leg v) =
     tr_tensor_diagonal_local_rule_msg (r v) /\
     (!a. tr_tensor_diagonal_local_rule_wt (tr_tensor_diagonal_patch_mask w s r leg v) a =
          if tr_tensor_diagonal_patch_keeps w s r leg v a
          then tr_tensor_diagonal_local_rule_wt (r v) a else &0)`,
  REWRITE_TAC[tr_tensor_diagonal_patch_mask; tr_tensor_diagonal_local_rule_state;
              tr_tensor_diagonal_local_rule_msg; tr_tensor_diagonal_local_rule_wt]);;

let TR_TENSOR_DIAGONAL_PATCH_MASK_SMALL = prove
 (`!w s (r:A->(S)tr_tensor_diagonal_local_rule) (leg:num->A#num) v d.
     tr_tensor_diagonal_local_rule_small (r v) d
     ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_patch_mask w s r leg v) d`,
  ASM_SMT_TAC[tr_tensor_diagonal_local_rule_small; TR_TENSOR_DIAGONAL_PATCH_FINISH_MASK_PARTS]);;

let TR_TENSOR_DIAGONAL_PATCH_FINISH_MASK_STATES = prove
 (`!w s (V:A->bool) (r:A->(S)tr_tensor_diagonal_local_rule) (leg:num->A#num).
     tr_tensor_diagonal_local_rule_states V (tr_tensor_diagonal_patch_mask w s r leg) =
     tr_tensor_diagonal_local_rule_states V r /\
     tr_tensor_diagonal_local_rule_messages (tr_tensor_diagonal_patch_mask w s r leg) =
     tr_tensor_diagonal_local_rule_messages r`,
  REWRITE_TAC[tr_tensor_diagonal_local_rule_states; FUN_EQ_THM;
              tr_tensor_diagonal_local_rule_messages; TR_TENSOR_DIAGONAL_PATCH_FINISH_MASK_PARTS]);;

let TR_TENSOR_DIAGONAL_PATCH_FINISH_KEEPS = prove
 (`!w s (V:A->bool) (r:A->(S)tr_tensor_diagonal_local_rule) (leg:num->A#num) v a.
     (!i. i < s ==> leg i IN tr_tensor_diagonal_dart V) /\
     v IN V /\ tr_tensor_diagonal_local_rule_small (r v) w /\
     a IN tr_tensor_diagonal_local_rule_state (r v)
     ==> tr_tensor_diagonal_patch_keeps w s r leg v a`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_keeps; tr_tensor_diagonal_patch_fits;
              tr_tensor_diagonal_local_rule_small] THEN
  STRIP_TAC THEN X_GEN_TAC `p:num` THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_dart; tr_tensor_diagonal_port; IN_CROSS; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_PATCH_MASK_ID = prove
 (`!w s (V:A->bool) G (r:A->(S)tr_tensor_diagonal_local_rule) (leg:num->A#num) x.
     (!v. v IN V ==> tr_tensor_diagonal_local_rule_small (r v) w) /\
     (!i. i < s ==> leg i IN tr_tensor_diagonal_dart V)
     ==> tr_tensor_diagonal_map_partition V G (tr_tensor_diagonal_patch_mask w s r leg)
           {i:num | i < s} leg x =
         tr_tensor_diagonal_map_partition V G r {i:num | i < s} leg x`,
  ASM_SMT_TAC[tr_tensor_diagonal_map_partition; TR_TENSOR_DIAGONAL_PATCH_FINISH_MASK_STATES;
    ISUM_EQ; tr_tensor_diagonal_local_rule_states; IN_CARTESIAN_PRODUCT; IPRODUCT_EQ;
    TR_TENSOR_DIAGONAL_PATCH_FINISH_MASK_PARTS; TR_TENSOR_DIAGONAL_PATCH_FINISH_KEEPS]);;

let tr_tensor_diagonal_patch_legal = new_definition
 `tr_tensor_diagonal_patch_legal w s (x:num->num#num) <=>
    !i. i < s ==> tr_tensor_diagonal_patch_fits w (x i)`;;

let TR_TENSOR_DIAGONAL_PATCH_TO_BDY = prove
 (`!w s (x:num->num#num).
     tr_tensor_diagonal_patch_legal w s x
     ==> ?y. y IN tr_tensor_diagonal_patch_bdy w s /\
             !i. i < s ==> x i = tr_tensor_diagonal_patch_encode y i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_legal; tr_tensor_diagonal_patch_fits] THEN
  DISCH_TAC THEN EXISTS_TAC `\i. if i < s then (x:num->num#num) i else ARB` THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_patch_bdy; IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM;
    tr_tensor_diagonal_patch_encode; tr_tensor_diagonal_patch_send; tr_tensor_diagonal_patch_msg;
    IN_CROSS_FST_SND; tr_tensor_diagonal_crossing_label]);;

let TR_TENSOR_DIAGONAL_PATCH_PARTITION_MASK = prove
 (`!w s (V:A->bool) G (r:A->(S)tr_tensor_diagonal_local_rule) (leg:num->A#num) x.
     FINITE V /\ (!i. i < s ==> leg i IN tr_tensor_diagonal_dart V)
     ==> tr_tensor_diagonal_map_partition V G (tr_tensor_diagonal_patch_mask w s r leg)
           {i:num | i < s} leg x =
         if tr_tensor_diagonal_patch_legal w s x
         then tr_tensor_diagonal_map_partition V G r {i:num | i < s} leg x else &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_map_partition; TR_TENSOR_DIAGONAL_PATCH_FINISH_MASK_STATES] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `st:A->S` THEN
    REWRITE_TAC[tr_tensor_diagonal_local_rule_states; IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC IPRODUCT_EQ THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_FINISH_MASK_PARTS;
      tr_tensor_diagonal_patch_keeps; tr_tensor_diagonal_map_matched;
        tr_tensor_diagonal_local_rule_messages; tr_tensor_diagonal_patch_legal];
    ASM_SMT_TAC[ISUM_EQ_0; tr_tensor_diagonal_patch_legal; tr_tensor_diagonal_dart;
      IN_CROSS_FST_SND; IPRODUCT_EQ_0;
      TR_TENSOR_DIAGONAL_PATCH_FINISH_MASK_PARTS; tr_tensor_diagonal_patch_keeps;
      tr_tensor_diagonal_map_matched; tr_tensor_diagonal_local_rule_messages]]);;

let tr_tensor_diagonal_patch_piece_masked = new_definition
 `tr_tensor_diagonal_patch_piece_masked w s (t:(S)tr_tensor_diagonal_patch_piece) =
    tr_tensor_diagonal_patch_mk_piece (tr_tensor_diagonal_patch_piece_n t)
      (tr_tensor_diagonal_patch_piece_G t)
      (tr_tensor_diagonal_patch_mask w s (tr_tensor_diagonal_patch_piece_rule t)
         (tr_tensor_diagonal_patch_piece_leg t))
      (tr_tensor_diagonal_patch_piece_leg t) (tr_tensor_diagonal_patch_piece_e t)`;;

let TR_TENSOR_DIAGONAL_PATCH_PIECE_MASKED = prove
 (`!w s (t:(S)tr_tensor_diagonal_patch_piece).
     tr_tensor_diagonal_patch_piece s t
     ==> tr_tensor_diagonal_patch_piece s (tr_tensor_diagonal_patch_piece_masked w s t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_piece; tr_tensor_diagonal_patch_piece_masked;
              tr_tensor_diagonal_patch_piece_n; tr_tensor_diagonal_patch_piece_G;
              tr_tensor_diagonal_patch_piece_rule; tr_tensor_diagonal_patch_piece_leg;
              tr_tensor_diagonal_local_rule; TR_TENSOR_DIAGONAL_PATCH_FINISH_MASK_PARTS] THEN
  SIMP_TAC[]);;

let TR_TENSOR_DIAGONAL_PATCH_PIECE_EVAL_MASKED = prove
 (`!w s (t:(S)tr_tensor_diagonal_patch_piece) x.
     tr_tensor_diagonal_patch_piece s t
     ==> tr_tensor_diagonal_patch_piece_eval s (tr_tensor_diagonal_patch_piece_masked w s t) x =
         if tr_tensor_diagonal_patch_legal w s x
         then tr_tensor_diagonal_patch_piece_eval s t x else &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_piece] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_piece_eval; tr_tensor_diagonal_patch_piece_masked;
              tr_tensor_diagonal_patch_piece_n; tr_tensor_diagonal_patch_piece_G;
              tr_tensor_diagonal_patch_piece_rule; tr_tensor_diagonal_patch_piece_leg] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_PARTITION_MASK THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_PATCH_PIECE_BOUNDS_MASKED = prove
 (`!w s (t:(S)tr_tensor_diagonal_patch_piece) K M L H.
     tr_tensor_diagonal_patch_piece_bounds t K M L H w
     ==> tr_tensor_diagonal_patch_piece_bounds (tr_tensor_diagonal_patch_piece_masked w s t)
           K M L H w`,
  ASM_SMT_TAC[tr_tensor_diagonal_patch_piece_bounds; tr_tensor_diagonal_patch_piece_masked;
    tr_tensor_diagonal_patch_piece_n; tr_tensor_diagonal_patch_piece_rule;
    tr_tensor_diagonal_patch_piece_e; TR_TENSOR_DIAGONAL_PATCH_MASK_SMALL]);;

(* ------------------------------------------------------------------------- *)
(* The patch rule from the crossing rule.                                    *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_PATCH_FINISH_MASKED_E = prove
 (`!w s (t:(S)tr_tensor_diagonal_patch_piece).
     tr_tensor_diagonal_patch_piece_e (tr_tensor_diagonal_patch_piece_masked w s t) =
     tr_tensor_diagonal_patch_piece_e t`,
  REWRITE_TAC[tr_tensor_diagonal_patch_piece_masked; tr_tensor_diagonal_patch_piece_e]);;

let TR_TENSOR_DIAGONAL_PATCH_FINISH_PARTITION_CONG = prove
 (`!(V:A->bool) G (r:A->(S)tr_tensor_diagonal_local_rule) (Ix:I->bool) leg x x'.
     (!i. i IN Ix ==> x i = x' i)
     ==> tr_tensor_diagonal_map_partition V G r Ix leg x =
         tr_tensor_diagonal_map_partition V G r Ix leg x'`,
  ASM_SIMP_TAC[tr_tensor_diagonal_map_partition; tr_tensor_diagonal_map_matched]);;

let TR_TENSOR_DIAGONAL_PATCH_FINISH_REINDEX = prove
 (`!(Ix:num->bool). FINITE Ix
     ==> ?f. (!i. i < CARD Ix ==> f i IN Ix) /\
             (!g:num->real. sum Ix g = sum {i | i < CARD Ix} (\i. g (f i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Ix:num->bool`; `CARD (Ix:num->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE; EXISTS_UNIQUE_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:num->num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:num->real` THEN
  SUBGOAL_THEN `Ix = IMAGE (f:num->num) {i | i < CARD (Ix:num->bool)}` MP_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[SUM_IMAGE; o_DEF]);;

let TR_TENSOR_DIAGONAL_CROSSING_IMPLIES_PATCH_ASSEMBLY_STEP = prove
 (`tr_tensor_diagonal_crossing_rule ==> tr_tensor_diagonal_patch_rule`,
  REWRITE_TAC[tr_tensor_diagonal_patch_rule] THEN
  DISCH_TAC THEN X_GEN_TAC `K:num` THEN EXISTS_TAC `12000 * K + 3` THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`4 * K`; `K:num`; `L + H`]
    (INST_TYPE [`:num`,`:Y`] TR_TENSOR_DIAGONAL_PATCH_POLYGON_STRAIGHTEN)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `W1:num`) THEN
  MP_TAC(SPECL [`2 * (12000 * K + 3)`; `2`; `1`] TR_TENSOR_DIAGONAL_PATCH_EVENTUALLY_EXP) THEN
  REWRITE_TAC[ARITH_RULE `0 < 1`; DIV_1] THEN DISCH_THEN(X_CHOOSE_TAC `W2:num`) THEN
  EXISTS_TAC `W1 + W2 + 1` THEN X_GEN_TAC `w:num` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_can_expand] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`V:num->bool`; `K:num`; `s:num`; `leg:num->num#num`]
    TR_TENSOR_DIAGONAL_PATCH_LEG_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `12000 * K * w + w + 2 <= (12000 * K + 3) * w` ASSUME_TAC THENL
   [UNDISCH_TAC `W1 + W2 + 1 <= w` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`K:num`; `w:num`; `s:num`; `V:num->bool`; `G:num#num->num#num`;
                 `r:num->(num)tr_tensor_diagonal_local_rule`; `leg:num->num#num`]
    TR_TENSOR_DIAGONAL_PATCH_INITIAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(num)tr_tensor_diagonal_patch_polygon` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_patch_polygon_approx (4 * K) w s
                  (P:(num)tr_tensor_diagonal_patch_polygon) ((L + H) * w) w` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`4 * K`; `K:num`; `12000 * K + 3`; `L:num`; `H:num`; `w:num`; `s:num`;
                 `P:(num)tr_tensor_diagonal_patch_polygon`]
    TR_TENSOR_DIAGONAL_PATCH_POLYGON_APPROX_EXACT_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ix:num->bool`
    (X_CHOOSE_THEN `u:num->(num)tr_tensor_diagonal_patch_piece` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PATCH_FINISH_REINDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `f:num->num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `CARD (Ix:num->bool)` THEN
  EXISTS_TAC `\i. tr_tensor_diagonal_patch_piece_masked w s
                    ((u:num->(num)tr_tensor_diagonal_patch_piece) ((f:num->num) i))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [TRANS_TAC LE_TRANS `2 EXP w + 2 EXP w` THEN ASM_SMT_TAC[EXP_ADD; MULT_2; LE_MULT_RCANCEL];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_PIECE_MASKED;
      TR_TENSOR_DIAGONAL_PATCH_PIECE_BOUNDS_MASKED];
    X_GEN_TAC `x:num->num#num` THEN
    ASM_CASES_TAC `tr_tensor_diagonal_patch_legal w s (x:num->num#num)` THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_PATCH_TO_BDY) THEN
      DISCH_THEN(X_CHOOSE_THEN `y:num->num#num` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `tr_tensor_diagonal_map_partition (V:num->bool) (G:num#num->num#num)
          (r:num->(num)tr_tensor_diagonal_local_rule) {i:num | i < s} (leg:num->num#num) x =
        tr_tensor_diagonal_patch_polygon_eval (4 * K) (P:(num)tr_tensor_diagonal_patch_polygon) y`
        SUBST1_TAC THENL
       [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_FINISH_PARTITION_CONG];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_PIECE_EVAL_MASKED;
        TR_TENSOR_DIAGONAL_PATCH_FINISH_MASKED_E;
                   tr_tensor_diagonal_patch_piece_term] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_piece_eval] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_FINISH_PARTITION_CONG THEN ASM_SIMP_TAC[IN_ELIM_THM];
      SUBGOAL_THEN `tr_tensor_diagonal_map_partition (V:num->bool) (G:num#num->num#num)
          (r:num->(num)tr_tensor_diagonal_local_rule) {i:num | i < s} (leg:num->num#num) x = &0`
        SUBST1_TAC THENL
       [MP_TAC(ISPECL [`w:num`; `s:num`; `V:num->bool`; `G:num#num->num#num`;
                       `r:num->(num)tr_tensor_diagonal_local_rule`; `leg:num->num#num`;
                       `x:num->num#num`] TR_TENSOR_DIAGONAL_PATCH_PARTITION_MASK) THEN
        MP_TAC(ISPECL [`w:num`; `s:num`; `V:num->bool`; `G:num#num->num#num`;
                       `r:num->(num)tr_tensor_diagonal_local_rule`; `leg:num->num#num`;
                       `x:num->num#num`] TR_TENSOR_DIAGONAL_PATCH_MASK_ID) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[int_of_num_th] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC SUM_EQ_0 THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_PIECE_EVAL_MASKED]]]);;
