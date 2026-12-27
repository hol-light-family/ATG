(* ------------------------------------------------------------------------- *)
(* Bit-complexity requirements on a soup (local formats: sparse charge       *)
(* emissions per row with derivable destinations and amounts, recognizers    *)
(* for the row, key and coordinate codecs), the Phase B specification        *)
(* (tr_tensor_diagonal_phase_b), and the elementary calculus of emissions    *)
(* and supports.                                                             *)
(*                                                                           *)
(* Encoding (as in Tensor/tr_tensor_diagonal_dsl.ml):                        *)
(* - Emissions with the destinations dst and the amounts amount are the      *)
(*   predicate tr_tensor_diagonal_codec_emissions c w U S k q Ix dst amount  *)
(*   on the slot set Ix; it requires destinations in                         *)
(*   tr_tensor_diagonal_codec_dom c, and the bound of the amounts and the    *)
(*   equation for q on the carrier U (the equation is equality of charge     *)
(*   vectors, so charges are supported in the codec domain).                 *)
(*   tr_tensor_diagonal_codec_emits quantifies over slot sets of numbers     *)
(*   (any finite slot set is equivalent to one).                             *)
(* - tr_tensor_diagonal_load q is the cardinality of the support over the    *)
(*   whole type; the theorems on it assume finiteness of supports or         *)
(*   support in a finite set.                                                *)
(* - The local description of a soup is the predicate                        *)
(*   tr_tensor_diagonal_soup_fast_data s A w k rowc key coord on explicit    *)
(*   codecs whose domains are the row, key and coordinate sets of A          *)
(*   (polymorphic bit types); tr_tensor_diagonal_soup_fast (the existence    *)
(*   of such codecs) uses codecs with num bits (rename bits with             *)
(*   tr_tensor_diagonal_codec_rebit, Tensor/tr_tensor_diagonal_dsl.ml).      *)
(* - tr_tensor_diagonal_phase_b quantifies over soups with rows,             *)
(*   coordinates and keys in num (a proposition cannot quantify over         *)
(*   types; any soup transports to num by injections of its finite sets).    *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 60 of the 69 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/isum.ml";;
needs "Tensor/tr_tensor_diagonal_dsl.ml";;
needs "Tensor/tr_tensor_diagonal_near.ml";;
needs "Tensor/tr_tensor_diagonal_soup.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Point masses and supports.                                                *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_post_at = new_definition
 `tr_tensor_diagonal_post_at (c:C) (z:int) = \x. if x = c then z else &0`;;

let TR_TENSOR_DIAGONAL_POST_AT_APPLY = prove
 (`!(a:C) b z. tr_tensor_diagonal_post_at a z b = if b = a then z else &0`,
  REWRITE_TAC[tr_tensor_diagonal_post_at]);;

let TR_TENSOR_DIAGONAL_POST_AT_ZERO = prove
 (`!a:C. tr_tensor_diagonal_post_at a (&0) = (\x. &0)`,
  REWRITE_TAC[tr_tensor_diagonal_post_at; FUN_EQ_THM; COND_ID]);;

let tr_tensor_diagonal_load = new_definition
 `tr_tensor_diagonal_load (q:C->int) = CARD {a | ~(q a = &0)}`;;

(* ------------------------------------------------------------------------- *)
(* Emissions.                                                                *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_codec_emissions = new_definition
 `tr_tensor_diagonal_codec_emissions (c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k
                     (q:X->C->int) (Ix:I->bool) (dst:I->X->C) (amount:I->X->int) <=>
    FINITE Ix /\
    (!i. i IN Ix ==> tr_tensor_diagonal_codec_easy c w U S k (dst i) /\
                     (!s. s IN U ==> dst i s IN tr_tensor_diagonal_codec_dom c) /\
                     tr_tensor_diagonal_digits w U S k (amount i)) /\
    (!i s. i IN Ix /\ s IN U ==> abs (amount i s) <= &2 pow k) /\
    (!s. s IN U ==> q s = (\b. isum Ix (\i. tr_tensor_diagonal_post_at (dst i s) (amount i s) b)))`;;

let tr_tensor_diagonal_codec_emits = new_definition
 `tr_tensor_diagonal_codec_emits (c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k
                 (q:X->C->int) <=>
    ?(Ix:num->bool) dst amount.
      CARD Ix <= k /\ tr_tensor_diagonal_codec_emissions c w U S k q Ix dst amount`;;

let tr_tensor_diagonal_soup_input_codec = new_definition
 `tr_tensor_diagonal_soup_input_codec s =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_word {i:num | i < tr_tensor_diagonal_scale_L s}) tr_tensor_diagonal_codec_bool`;;

(* ------------------------------------------------------------------------- *)
(* Local descriptions of soups.                                              *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_soup_fast_data = new_definition
 `tr_tensor_diagonal_soup_fast_data s (A:diagonal_soup) w k
                    (rowc:(R->bool)#(B1->bool)#(R->B1->bool))
                    (key:(K->bool)#(B2->bool)#(K->B2->bool))
                    (coord:(C->bool)#(B3->bool)#(C->B3->bool)) <=>
    tr_tensor_diagonal_codec rowc /\ tr_tensor_diagonal_codec_dom rowc = tr_tensor_diagonal_soup_Row A /\
    tr_tensor_diagonal_codec key /\ tr_tensor_diagonal_codec_dom key = tr_tensor_diagonal_soup_Key A /\
    tr_tensor_diagonal_codec coord /\ tr_tensor_diagonal_codec_dom coord = tr_tensor_diagonal_soup_Coord A /\
    tr_tensor_diagonal_codec_fast rowc w k /\ tr_tensor_diagonal_codec_fast key w k /\ tr_tensor_diagonal_codec_fast coord w k /\
    tr_tensor_diagonal_codec_easy key w (tr_tensor_diagonal_soup_Row A) (tr_tensor_diagonal_codec_src rowc) k (tr_tensor_diagonal_soup_key A) /\
    tr_tensor_diagonal_bit w (tr_tensor_diagonal_soup_Coord A) (tr_tensor_diagonal_codec_src coord) k (tr_tensor_diagonal_soup_threshold A) /\
    tr_tensor_diagonal_digits w (tr_tensor_diagonal_soup_Row A) (tr_tensor_diagonal_codec_src rowc) k (tr_tensor_diagonal_soup_weight A) /\
    (!r. r IN tr_tensor_diagonal_soup_Row A ==> abs (tr_tensor_diagonal_soup_exp A r) <= &2 pow k) /\
    tr_tensor_diagonal_digits w (tr_tensor_diagonal_soup_Row A) (tr_tensor_diagonal_codec_src rowc) k (tr_tensor_diagonal_soup_exp A) /\
    tr_tensor_diagonal_codec_emits coord w (tr_tensor_diagonal_soup_Row A) (tr_tensor_diagonal_codec_src rowc) k (tr_tensor_diagonal_soup_charge A) /\
    tr_tensor_diagonal_codec_emits coord w (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s))
      (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_soup_input_codec s)) k
      (\p. tr_tensor_diagonal_soup_ext_charge A (FST p) (SND p))`;;

let tr_tensor_diagonal_soup_fast = new_definition
 `tr_tensor_diagonal_soup_fast s (A:diagonal_soup) w k <=>
    ?(rowc:(R->bool)#(num->bool)#(R->num->bool))
     (key:(K->bool)#(num->bool)#(K->num->bool))
     (coord:(C->bool)#(num->bool)#(C->num->bool)).
      tr_tensor_diagonal_soup_fast_data s A w k rowc key coord`;;

let tr_tensor_diagonal_soup_fast_a = new_definition
 `tr_tensor_diagonal_soup_fast_a s (A:diagonal_soup) <=>
    tr_tensor_diagonal_soup_fast s A (tr_tensor_diagonal_scale_B s 1000) (tr_tensor_diagonal_scale_B s (10 EXP 200))`;;

let tr_tensor_diagonal_soup_fast_b = new_definition
 `tr_tensor_diagonal_soup_fast_b s (A:diagonal_soup) <=>
    tr_tensor_diagonal_soup_fast s A (tr_tensor_diagonal_scale_B s 30000) (tr_tensor_diagonal_scale_B s (10 EXP 600))`;;

let tr_tensor_diagonal_phase_b = new_definition
 `tr_tensor_diagonal_phase_b <=>
    ?T0. !s. tr_tensor_diagonal_scale s /\ T0 <= tr_tensor_diagonal_scale_T s
         ==> !A:(num,num,num)tr_tensor_diagonal_soup.
               tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_soup_small_a s A /\ tr_tensor_diagonal_soup_fast_a s A
               ==> ?B:(num,num,num)tr_tensor_diagonal_soup.
                     tr_tensor_diagonal_soup B /\ tr_tensor_diagonal_soup_small_b s B /\ tr_tensor_diagonal_soup_fast_b s B /\
                     !x. tr_tensor_diagonal_near (&1 / &4) (tr_tensor_diagonal_soup_val s A x) (tr_tensor_diagonal_soup_val s B x)`;;

(* ------------------------------------------------------------------------- *)
(* Emission calculus.                                                        *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_EMITS = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q (Ix:num->bool)
    dst amount.
     tr_tensor_diagonal_codec_emissions c w U S k q Ix dst amount /\ CARD Ix <= k
     ==> tr_tensor_diagonal_codec_emits c w U S k q`,
  REWRITE_TAC[tr_tensor_diagonal_codec_emits] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_APPLY = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q (Ix:I->bool)
    dst amount s b.
     tr_tensor_diagonal_codec_emissions c w U S k q Ix dst amount /\ s IN U
     ==> q s b = isum Ix (\i. if b = dst i s then amount i s else &0)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_codec_emissions; tr_tensor_diagonal_post_at]);;

let TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_HIT = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q (Ix:I->bool)
    dst amount s a.
     tr_tensor_diagonal_codec_emissions c w U S k q Ix dst amount /\ s IN U /\ ~(q s a = &0)
     ==> ?i. i IN Ix /\ a = dst i s`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_APPLY; ISUM_EQ_0]);;

let TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_MONO = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k k' q (Ix:I->bool)
    dst amount.
     tr_tensor_diagonal_codec_emissions c w U S k q Ix dst amount /\ k <= k'
     ==> tr_tensor_diagonal_codec_emissions c w U S k' q Ix dst amount`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec_emissions; TR_TENSOR_DIAGONAL_CODEC_EASY_MONO;
    TR_TENSOR_DIAGONAL_DIGITS_MONO; INT_POW_MONO]);;

let TR_TENSOR_DIAGONAL_SFAST_EMISSIONS_TRANSFER = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w w' (U:X->bool) S S' k k' q (Ix:I->bool)
    dst amount.
     tr_tensor_diagonal_codec_emissions c w U S k q Ix dst amount /\
     (!x. tr_tensor_diagonal_codec_easy c w U S k x ==> tr_tensor_diagonal_codec_easy c w' U S' k' x) /\
     (!z. tr_tensor_diagonal_digits w U S k z ==> tr_tensor_diagonal_digits w' U S' k' z) /\
     k <= k'
     ==> tr_tensor_diagonal_codec_emissions c w' U S' k' q Ix dst amount`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec_emissions; INT_POW_MONO]);;

let TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_ADD = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q q' (Ix:I->bool)
    (Jx:J->bool) dst amount dst' amount'.
     tr_tensor_diagonal_codec_emissions c w U S k q Ix dst amount /\
     tr_tensor_diagonal_codec_emissions c w U S k q' Jx dst' amount'
     ==> tr_tensor_diagonal_codec_emissions c w U S k (\s b. q s b + q' s b)
           (IMAGE INL Ix UNION IMAGE INR Jx)
           (tr_tensor_diagonal_sum_elim dst dst') (tr_tensor_diagonal_sum_elim amount amount')`,
  REWRITE_TAC[tr_tensor_diagonal_codec_emissions] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FORALL_IN_UNION; FORALL_IN_IMAGE;
               tr_tensor_diagonal_sum_elim; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  X_GEN_TAC `s:X` THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `b:C` THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_UNION o rand o snd) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN ANTS_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    MESON_TAC[sum_DISTINCT];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[ISUM_IMAGE; sum_INJECTIVE; o_DEF; tr_tensor_diagonal_sum_elim]);;

let TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_REINDEX = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q (Ix:I->bool)
    (Jx:J->bool) e e' dst amount.
     tr_tensor_diagonal_codec_emissions c w U S k q Ix dst amount /\ tr_tensor_diagonal_equiv Jx Ix e e'
     ==> tr_tensor_diagonal_codec_emissions c w U S k q Jx (\j. dst (e j)) (\j. amount (e j))`,
  REWRITE_TAC[tr_tensor_diagonal_codec_emissions; tr_tensor_diagonal_equiv] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (Jx:J->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `IMAGE (e':I->J) Ix` THEN
    ASM_SMT_TAC[FINITE_IMAGE; IN_IMAGE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    X_GEN_TAC `s:X` THEN DISCH_TAC THEN ASM_SIMP_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `b:C` THEN
    SUBGOAL_THEN `(Ix:I->bool) = IMAGE (e:J->I) Jx` SUBST1_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
    ASM_SMT_TAC[ISUM_IMAGE; o_DEF]]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_CONGR = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q q'.
     tr_tensor_diagonal_codec_emits c w U S k q /\ (!s b. s IN U ==> q s b = q' s b)
     ==> tr_tensor_diagonal_codec_emits c w U S k q'`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec_emits; tr_tensor_diagonal_codec_emissions]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_MONO = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k k' q.
     tr_tensor_diagonal_codec_emits c w U S k q /\ k <= k' ==> tr_tensor_diagonal_codec_emits c w U S k' q`,
  REWRITE_TAC[tr_tensor_diagonal_codec_emits] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`Ix:num->bool`; `dst:num->X->C`; `amount:num->X->int`] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_MONO]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_WIDEN = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w w' (U:X->bool) S k q.
     tr_tensor_diagonal_codec_emits c w U S k q /\ w <= w' ==> tr_tensor_diagonal_codec_emits c w' U S k q`,
  REWRITE_TAC[tr_tensor_diagonal_codec_emits] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`Ix:num->bool`; `dst:num->X->C`; `amount:num->X->int`] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SFAST_EMISSIONS_TRANSFER; TR_TENSOR_DIAGONAL_CODEC_EASY_WIDEN;
    TR_TENSOR_DIAGONAL_DIGITS_WIDEN]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_AFTER = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S S' t k q.
     tr_tensor_diagonal_codec_emits c w U S k q /\ tr_tensor_diagonal_makes w U S' t S
     ==> tr_tensor_diagonal_codec_emits c w U S' (t + k) q`,
  REWRITE_TAC[tr_tensor_diagonal_codec_emits] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`Ix:num->bool`; `dst:num->X->C`; `amount:num->X->int`] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SFAST_EMISSIONS_TRANSFER; TR_TENSOR_DIAGONAL_CODEC_EASY_AFTER;
    TR_TENSOR_DIAGONAL_DIGITS_AFTER]);;

let TR_TENSOR_DIAGONAL_SFAST_EMISSIONS_NUM = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q (Ix:I->bool) dst amount.
     tr_tensor_diagonal_codec_emissions c w U S k q Ix dst amount
     ==> ?dst' amount'. tr_tensor_diagonal_codec_emissions c w U S k q {i | i < CARD Ix} dst' amount'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (Ix:I->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_codec_emissions]; ALL_TAC] THEN
  MP_TAC(ISPECL [`{i:num | i < CARD (Ix:I->bool)}`; `Ix:I->bool`] CARD_EQ_BIJECTIONS) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num->I` (X_CHOOSE_TAC `h':I->num`)) THEN
  MAP_EVERY EXISTS_TAC [`\j:num. (dst:I->X->C) (h j)`; `\j:num. (amount:I->X->int) (h j)`] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_REINDEX THEN
  MAP_EVERY EXISTS_TAC [`Ix:I->bool`; `h':I->num`] THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_equiv]);;

let TR_TENSOR_DIAGONAL_SFAST_EMITS_OF_EMISSIONS = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q (Ix:I->bool) dst amount.
     tr_tensor_diagonal_codec_emissions c w U S k q Ix dst amount /\ CARD Ix <= k
     ==> tr_tensor_diagonal_codec_emits c w U S k q`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SFAST_EMISSIONS_NUM) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_EMITS; CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_PAD = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q.
     tr_tensor_diagonal_codec_emits c w U S k q /\ ~(tr_tensor_diagonal_codec_dom c = {})
     ==> ?dst amount. tr_tensor_diagonal_codec_emissions c w U S k q {i:num | i < k} dst amount`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_emits; GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `d0:num->X->C`
    (X_CHOOSE_THEN `a0:num->X->int` STRIP_ASSUME_TAC))) (X_CHOOSE_TAC `a:C`)) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SFAST_EMISSIONS_NUM) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`dst:num->X->C`; `amount:num->X->int`] THEN
  ABBREV_TAC `n = CARD(Ix:num->bool)` THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_emissions; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN STRIP_TAC THEN
  EXISTS_TAC `\i:num. if i < n then (dst:num->X->C) i else (\s:X. a)` THEN
  EXISTS_TAC `\i:num. if i < n then (amount:num->X->int) i else (\s:X. &0)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_CONST; TR_TENSOR_DIAGONAL_DIGITS_CONST];
    ASM_SMT_TAC[INT_POW_LE];
    X_GEN_TAC `s:X` THEN DISCH_TAC THEN ASM_SIMP_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `b:C` THEN CONV_TAC SYM_CONV THEN
    W(fun (asl,w) -> TRANS_TAC EQ_TRANS
       (mk_comb(mk_comb(`isum:(num->bool)->(num->int)->int`, `{i:num | i < n}`), rand(lhs w)))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_SUPERSET THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_POST_AT_ZERO];
      MATCH_MP_TAC ISUM_EQ THEN SIMP_TAC[IN_ELIM_THM]]]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_ZERO = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k.
     tr_tensor_diagonal_codec_emits c w U S k (\s b. &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_emits; tr_tensor_diagonal_codec_emissions] THEN
  MAP_EVERY EXISTS_TAC [`{}:num->bool`; `\i:num s:X. (ARB:C)`; `\i:num s:X. &0:int`] THEN
  REWRITE_TAC[CARD_CLAUSES; LE_0; FINITE_EMPTY; NOT_IN_EMPTY; ISUM_CLAUSES]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_ADD = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k k' q q'.
     tr_tensor_diagonal_codec_emits c w U S k q /\ tr_tensor_diagonal_codec_emits c w U S k' q'
     ==> tr_tensor_diagonal_codec_emits c w U S (k + k') (\s b. q s b + q' s b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_emits] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `d:num->X->C` (X_CHOOSE_THEN `a:num->X->int` STRIP_ASSUME_TAC)))
    (X_CHOOSE_THEN `Jx:num->bool` (X_CHOOSE_THEN `d':num->X->C` (X_CHOOSE_THEN `a':num->X->int` STRIP_ASSUME_TAC)))) THEN
  REWRITE_TAC[GSYM tr_tensor_diagonal_codec_emits] THEN
  MATCH_MP_TAC(INST_TYPE [`:num+num`,`:I`] TR_TENSOR_DIAGONAL_SFAST_EMITS_OF_EMISSIONS) THEN
  MAP_EVERY EXISTS_TAC [`IMAGE INL (Ix:num->bool) UNION IMAGE INR (Jx:num->bool)`;
                        `tr_tensor_diagonal_sum_elim (d:num->X->C) (d':num->X->C)`;
                        `tr_tensor_diagonal_sum_elim (a:num->X->int) (a':num->X->int)`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_ADD THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_MONO];
    ASM_SMT_TAC[tr_tensor_diagonal_codec_emissions; CARD_UNION_LE; FINITE_IMAGE; CARD_IMAGE_LE]]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_SINGLE = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k d z.
     tr_tensor_diagonal_codec_easy c w U S k d /\ (!s. s IN U ==> d s IN tr_tensor_diagonal_codec_dom c) /\
     tr_tensor_diagonal_digits w U S k z /\ (!s. s IN U ==> abs (z s) <= &2 pow k) /\ 1 <= k
     ==> tr_tensor_diagonal_codec_emits c w U S k (\s. tr_tensor_diagonal_post_at (d s) (z s))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_emits; tr_tensor_diagonal_codec_emissions] THEN
  MAP_EVERY EXISTS_TAC [`{0}`; `\i:num. (d:X->C)`; `\i:num. (z:X->int)`] THEN
  ASM_SMT_TAC[CARD_SING; FINITE_SING; ISUM_SING]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_FINSET_SUM = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S (t:I->bool) tt f.
     FINITE t /\ (!i. i IN t ==> tr_tensor_diagonal_codec_emits c w U S (tt i) (f i))
     ==> tr_tensor_diagonal_codec_emits c w U S (nsum t tt) (\s b. isum t (\i. f i s b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`t:I->bool`,`t:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[ISUM_CLAUSES; TR_TENSOR_DIAGONAL_CODEC_EMITS_ZERO; IN_INSERT; NSUM_CLAUSES;
    TR_TENSOR_DIAGONAL_CODEC_EMITS_ADD; ETA_AX]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_SUM = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k (Ix:I->bool) f.
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_codec_emits c w U S k (f i))
     ==> tr_tensor_diagonal_codec_emits c w U S (CARD Ix * k) (\s b. isum Ix (\i. f i s b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:(C->bool)#(B->bool)#(C->B->bool)`; `w:num`; `U:X->bool`; `S:(X->bool)->bool`;
                 `Ix:I->bool`; `\i:I. (k:num)`; `f:I->X->C->int`]
    TR_TENSOR_DIAGONAL_CODEC_EMITS_FINSET_SUM) THEN
  ASM_SIMP_TAC[NSUM_CONST]);;

let TR_TENSOR_DIAGONAL_SFAST_CODEC_SUM_PARTS = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) (d:(D->bool)#(E->bool)#(D->E->bool)).
     tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_sum c d) =
       IMAGE INL (tr_tensor_diagonal_codec_dom c) UNION IMAGE INR (tr_tensor_diagonal_codec_dom d) /\
     tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_codec_sum c d) =
       IMAGE INL (INL one INSERT IMAGE INR (tr_tensor_diagonal_codec_idx c)) UNION
       IMAGE INR (INL one INSERT IMAGE INR (tr_tensor_diagonal_codec_idx d)) /\
     (!x. tr_tensor_diagonal_codec_val (tr_tensor_diagonal_codec_sum c d) (INL x) =
          tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_sum_elim (\u. T) (tr_tensor_diagonal_codec_val c x))
                                      (tr_tensor_diagonal_sum_elim (\u. F) (\j. F))) /\
     (!y. tr_tensor_diagonal_codec_val (tr_tensor_diagonal_codec_sum c d) (INR y) =
          tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_sum_elim (\u. F) (\j. F))
                                      (tr_tensor_diagonal_sum_elim (\u. T) (tr_tensor_diagonal_codec_val d y)))`,
  REWRITE_TAC[tr_tensor_diagonal_codec_sum; tr_tensor_diagonal_codec_restrict;
    tr_tensor_diagonal_codec_prod; tr_tensor_diagonal_codec_option;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; tr_tensor_diagonal_sum_elim;
    tr_tensor_diagonal_option_elim; option_DISTINCT]);;

let TR_TENSOR_DIAGONAL_SFAST_CODEC_PROD_PARTS = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) (d:(D->bool)#(E->bool)#(D->E->bool)).
     tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_prod c d) =
       tr_tensor_diagonal_codec_dom c CROSS tr_tensor_diagonal_codec_dom d /\
     tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_codec_prod c d) =
       IMAGE INL (tr_tensor_diagonal_codec_idx c) UNION IMAGE INR (tr_tensor_diagonal_codec_idx d) /\
     (!x y. tr_tensor_diagonal_codec_val (tr_tensor_diagonal_codec_prod c d) (x,y) =
            tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_codec_val c x) (tr_tensor_diagonal_codec_val d y))`,
  REWRITE_TAC[tr_tensor_diagonal_codec_prod; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let TR_TENSOR_DIAGONAL_SFAST_EASY_SUM_INL = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) (d:(D->bool)#(E->bool)#(D->E->bool)) w (U:X->bool) S k f.
     tr_tensor_diagonal_codec_easy c w U S k f
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_sum c d) w U S k (\s. INL (f s))`,
  SIMP_TAC[tr_tensor_diagonal_codec_easy; TR_TENSOR_DIAGONAL_SFAST_CODEC_SUM_PARTS; FORALL_IN_UNION;
    FORALL_IN_IMAGE; FORALL_IN_INSERT; tr_tensor_diagonal_sum_elim; TR_TENSOR_DIAGONAL_BIT_CONST]);;

let TR_TENSOR_DIAGONAL_SFAST_EASY_SUM_INR = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) (d:(D->bool)#(E->bool)#(D->E->bool)) w (U:X->bool) S k f.
     tr_tensor_diagonal_codec_easy d w U S k f
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_sum c d) w U S k (\s. INR (f s))`,
  SIMP_TAC[tr_tensor_diagonal_codec_easy; TR_TENSOR_DIAGONAL_SFAST_CODEC_SUM_PARTS; FORALL_IN_UNION;
    FORALL_IN_IMAGE; FORALL_IN_INSERT; tr_tensor_diagonal_sum_elim; TR_TENSOR_DIAGONAL_BIT_CONST]);;

let TR_TENSOR_DIAGONAL_SFAST_EASY_PROD_PAIR = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) (d:(D->bool)#(E->bool)#(D->E->bool)) w (U:X->bool) S k f g.
     tr_tensor_diagonal_codec_easy c w U S k f /\ tr_tensor_diagonal_codec_easy d w U S k g
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_prod c d) w U S k (\s. (f s, g s))`,
  ASM_SIMP_TAC[tr_tensor_diagonal_codec_easy; TR_TENSOR_DIAGONAL_SFAST_CODEC_PROD_PARTS;
    FORALL_IN_UNION; FORALL_IN_IMAGE; tr_tensor_diagonal_sum_elim]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_DENSE = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q.
     FINITE (tr_tensor_diagonal_codec_dom c) /\
     (!b. b IN tr_tensor_diagonal_codec_dom c ==> tr_tensor_diagonal_digits w U S k (\s. q s b)) /\
     (!s b. s IN U ==> abs (q s b) <= &2 pow k) /\
     (!s b. s IN U /\ ~(b IN tr_tensor_diagonal_codec_dom c) ==> q s b = &0) /\
     CARD (tr_tensor_diagonal_codec_dom c) <= k
     ==> tr_tensor_diagonal_codec_emits c w U S k q`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:C`,`:I`] TR_TENSOR_DIAGONAL_SFAST_EMITS_OF_EMISSIONS) THEN
  MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_codec_dom (c:(C->bool)#(B->bool)#(C->B->bool))`;
                        `\b:C s:X. b`; `\b:C s:X. (q:X->C->int) s b`] THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_codec_emissions; TR_TENSOR_DIAGONAL_CODEC_EASY_CONST] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `s:X` THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_post_at] THEN X_GEN_TAC `b:C` THEN
  TRANS_TAC EQ_TRANS `isum (tr_tensor_diagonal_codec_dom (c:(C->bool)#(B->bool)#(C->B->bool)))
                        (\a. if a = b then (q:X->C->int) s b else &0)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ISUM_DELTA] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[ISUM_EQ]]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_EMBED = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) (d:(D->bool)#(E->bool)#(D->E->bool))
    w (U:X->bool) S k q send q'.
     tr_tensor_diagonal_codec_emits c w U S k q /\
     (!s a. s IN U /\ a IN tr_tensor_diagonal_codec_dom c ==> send s a IN tr_tensor_diagonal_codec_dom d) /\
     (!s a b. s IN U /\ a IN tr_tensor_diagonal_codec_dom c /\ b IN tr_tensor_diagonal_codec_dom c /\
              send s a = send s b ==> a = b) /\
     (!f. tr_tensor_diagonal_codec_easy c w U S k f /\ (!s. s IN U ==> f s IN tr_tensor_diagonal_codec_dom c)
          ==> tr_tensor_diagonal_codec_easy d w U S k (\s. send s (f s))) /\
     (!s a. s IN U /\ a IN tr_tensor_diagonal_codec_dom c ==> q' s (send s a) = q s a) /\
     (!s b. s IN U /\ ~(?a. a IN tr_tensor_diagonal_codec_dom c /\ send s a = b) ==> q' s b = &0)
     ==> tr_tensor_diagonal_codec_emits d w U S k q'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_emits] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `dst:num->X->C` (X_CHOOSE_THEN `amount:num->X->int`
      STRIP_ASSUME_TAC)))
    STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`Ix:num->bool`; `\i:num s:X. (send:X->C->D) s ((dst:num->X->C) i s)`;
                        `amount:num->X->int`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `tr_tensor_diagonal_codec_emissions (c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q
                 (Ix:num->bool) (dst:num->X->C) (amount:num->X->int)` THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_emissions] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    X_GEN_TAC `s:X` THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `b:D` THEN
    ASM_CASES_TAC `?a:C. a IN tr_tensor_diagonal_codec_dom (c:(C->bool)#(B->bool)#(C->B->bool)) /\ (send:X->C->D) s a = b` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `a:C` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[tr_tensor_diagonal_post_at] THEN
      ASM_SMT_TAC[ISUM_EQ];
      ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISUM_EQ_0 THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_diagonal_post_at] THEN
      ASM_SMT_TAC[]]]);;

let TR_TENSOR_DIAGONAL_SFAST_EMITS_OFF_DOM = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q s a.
     tr_tensor_diagonal_codec_emits c w U S k q /\ s IN U /\ ~(a IN tr_tensor_diagonal_codec_dom c)
     ==> q s a = &0`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec_emits; TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_HIT;
    tr_tensor_diagonal_codec_emissions]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_INL = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) (d:(D->bool)#(E->bool)#(D->E->bool))
    w (U:X->bool) S k q.
     tr_tensor_diagonal_codec_emits c w U S k q
     ==> tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_codec_sum c d) w U S k
           (\s. tr_tensor_diagonal_sum_elim (q s) (\b. &0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_EMBED THEN
  MAP_EVERY EXISTS_TAC [`c:(C->bool)#(B->bool)#(C->B->bool)`; `q:X->C->int`; `\s:X a:C. (INL a:C+D)`] THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_SFAST_CODEC_SUM_PARTS; tr_tensor_diagonal_sum_elim; sum_INJECTIVE] THEN
  REPEAT CONJ_TAC THENL
   [SET_TAC[];
    MESON_TAC[];
    MESON_TAC[TR_TENSOR_DIAGONAL_SFAST_EASY_SUM_INL];
    ASM_SMT_TAC[sum_CASES; tr_tensor_diagonal_sum_elim; TR_TENSOR_DIAGONAL_SFAST_EMITS_OFF_DOM]]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_INR = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) (d:(D->bool)#(E->bool)#(D->E->bool))
    w (U:X->bool) S k q.
     tr_tensor_diagonal_codec_emits c w U S k q
     ==> tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_codec_sum d c) w U S k
           (\s. tr_tensor_diagonal_sum_elim (\b. &0) (q s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_EMBED THEN
  MAP_EVERY EXISTS_TAC [`c:(C->bool)#(B->bool)#(C->B->bool)`; `q:X->C->int`; `\s:X a:C. (INR a:D+C)`] THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_SFAST_CODEC_SUM_PARTS; tr_tensor_diagonal_sum_elim; sum_INJECTIVE] THEN
  REPEAT CONJ_TAC THENL
   [SET_TAC[];
    MESON_TAC[];
    MESON_TAC[TR_TENSOR_DIAGONAL_SFAST_EASY_SUM_INR];
    ASM_SMT_TAC[sum_CASES; tr_tensor_diagonal_sum_elim; TR_TENSOR_DIAGONAL_SFAST_EMITS_OFF_DOM]]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_SUM_ELIM = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) (d:(D->bool)#(E->bool)#(D->E->bool))
    w (U:X->bool) S k k' q q'.
     tr_tensor_diagonal_codec_emits c w U S k q /\ tr_tensor_diagonal_codec_emits d w U S k' q'
     ==> tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_codec_sum c d) w U S (k + k')
           (\s. tr_tensor_diagonal_sum_elim (q s) (q' s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_CONGR THEN
  EXISTS_TAC `\s b. tr_tensor_diagonal_sum_elim ((q:X->C->int) s) (\b. &0) b +
                    tr_tensor_diagonal_sum_elim (\b. &0) ((q':X->D->int) s) b` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_ADD THEN ASM_SIMP_TAC[ETA_AX;
      TR_TENSOR_DIAGONAL_CODEC_EMITS_INL; TR_TENSOR_DIAGONAL_CODEC_EMITS_INR];
    ASM_SMT_TAC[sum_CASES; tr_tensor_diagonal_sum_elim]]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_TAG = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) (d:(D->bool)#(E->bool)#(D->E->bool))
    w (U:X->bool) S k q u.
     tr_tensor_diagonal_codec_emits c w U S k q /\ tr_tensor_diagonal_codec_easy d w U S k u /\
     (!s. s IN U ==> u s IN tr_tensor_diagonal_codec_dom d)
     ==> tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_codec_prod d c) w U S k
           (\s a. if FST a = u s then q s (SND a) else &0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_EMBED THEN
  MAP_EVERY EXISTS_TAC [`c:(C->bool)#(B->bool)#(C->B->bool)`; `q:X->C->int`;
                        `\s:X a:C. ((u:X->D) s,a)`] THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_SFAST_CODEC_PROD_PARTS; IN_CROSS; PAIR_EQ] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    MESON_TAC[];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SFAST_EASY_PROD_PAIR];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SFAST_EMITS_OFF_DOM]]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_SUPPORT_BOUND = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q s.
     tr_tensor_diagonal_codec_emits c w U S k q /\ s IN U ==> tr_tensor_diagonal_load (q s) <= k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_emits] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `dst:num->X->C`
    (X_CHOOSE_THEN `amount:num->X->int` STRIP_ASSUME_TAC))) ASSUME_TAC) THEN
  REWRITE_TAC[tr_tensor_diagonal_load] THEN
  TRANS_TAC LE_TRANS `CARD (IMAGE (\i. (dst:num->X->C) i s) Ix)` THEN ASM_SMT_TAC[CARD_SUBSET;
    FINITE_IMAGE;
    IN_IMAGE; TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_HIT; CARD_IMAGE_LE;
      tr_tensor_diagonal_codec_emissions]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_BOUND = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q s a.
     tr_tensor_diagonal_codec_emits c w U S k q /\ s IN U ==> abs (q s a) <= &(k * 2 EXP k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_emits] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `dst:num->X->C`
    (X_CHOOSE_THEN `amount:num->X->int` STRIP_ASSUME_TAC))) ASSUME_TAC) THEN
  MP_TAC(ISPECL [`c:(C->bool)#(B->bool)#(C->B->bool)`; `w:num`; `U:X->bool`; `S:(X->bool)->bool`;
    `k:num`;
                 `q:X->C->int`; `Ix:num->bool`; `dst:num->X->C`; `amount:num->X->int`; `s:X`; `a:C`]
    TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_APPLY) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC INT_LE_TRANS `&(CARD (Ix:num->bool)) * (&2:int) pow k` THEN
  ASM_SMT_TAC[ISUM_ABS_BOUND; tr_tensor_diagonal_codec_emissions;
    INT_OF_NUM_MUL; INT_OF_NUM_POW; INT_LE_RMUL]);;

(* ------------------------------------------------------------------------- *)
(* Supports.                                                                 *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_LOAD_LE_CARD = prove
 (`!(X:C->bool) q.
     FINITE X /\ (!a. ~(q a = &0) ==> a IN X) ==> tr_tensor_diagonal_load q <= CARD X`,
  ASM_SMT_TAC[tr_tensor_diagonal_load; CARD_SUBSET]);;

let TR_TENSOR_DIAGONAL_LOAD_POS_IFF = prove
 (`!q:C->int.
     FINITE {a | ~(q a = &0)} ==> (0 < tr_tensor_diagonal_load q <=> ?a. ~(q a = &0))`,
  ASM_SMT_TAC[tr_tensor_diagonal_load; CARD_EQ_0]);;

let TR_TENSOR_DIAGONAL_LOAD_ZERO = prove
 (`tr_tensor_diagonal_load (\a:C. &0) = 0`,
  REWRITE_TAC[tr_tensor_diagonal_load; EMPTY_GSPEC; CARD_CLAUSES]);;

let TR_TENSOR_DIAGONAL_LOAD_ADD_LE = prove
 (`!q q':C->int.
     FINITE {a | ~(q a = &0)} /\ FINITE {a | ~(q' a = &0)}
     ==> tr_tensor_diagonal_load (\a. q a + q' a) <= tr_tensor_diagonal_load q + tr_tensor_diagonal_load q'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_load] THEN
  TRANS_TAC LE_TRANS `CARD ({a:C | ~((q:C->int) a = &0)} UNION {a | ~((q':C->int) a = &0)})` THEN
  ASM_SMT_TAC[CARD_UNION_LE; CARD_SUBSET; FINITE_UNION]);;

let TR_TENSOR_DIAGONAL_SFAST_FINITE_SUPPORT_SUM = prove
 (`!(s:I->bool) (q:I->C->int).
     FINITE s /\ (!i. i IN s ==> FINITE {a | ~(q i a = &0)})
     ==> FINITE {a | ~(isum s (\i. q i a) = &0)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `UNIONS (IMAGE (\i:I. {a:C | ~((q:I->C->int) i a = &0)}) s)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE] THEN
  ASM_SMT_TAC[ISUM_EQ_0]);;

let TR_TENSOR_DIAGONAL_LOAD_FINSET_SUM_LE = prove
 (`!(s:I->bool) (q:I->C->int).
     FINITE s /\ (!i. i IN s ==> FINITE {a | ~(q i a = &0)})
     ==> tr_tensor_diagonal_load (\a. isum s (\i. q i a)) <= nsum s (\i. tr_tensor_diagonal_load (q i))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[ISUM_CLAUSES; NSUM_CLAUSES; TR_TENSOR_DIAGONAL_LOAD_ZERO; LE_REFL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IN_INSERT] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[ISUM_CLAUSES; NSUM_CLAUSES] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_LOAD_ADD_LE; TR_TENSOR_DIAGONAL_SFAST_FINITE_SUPPORT_SUM]);;

let TR_TENSOR_DIAGONAL_LOAD_POST_AT_LE = prove
 (`!(a:C) z. tr_tensor_diagonal_load (tr_tensor_diagonal_post_at a z) <= 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_load] THEN
  TRANS_TAC LE_TRANS `CARD {a:C}` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING;
      tr_tensor_diagonal_post_at] THEN MESON_TAC[];
    REWRITE_TAC[CARD_SING; LE_REFL]]);;

let TR_TENSOR_DIAGONAL_LOAD_MULTISET_SUM_LE = prove
 (`!(m:D->num) (q:D->C->int).
     tr_tensor_diagonal_multiset (:D) m /\ (!x. FINITE {a | ~(q x a = &0)})
     ==> tr_tensor_diagonal_load (\a. tr_tensor_diagonal_misum m (\x. q x a)) <= tr_tensor_diagonal_mnsum m (\x. tr_tensor_diagonal_load (q x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_msupp (m:D->num))` ASSUME_TAC THENL
   [ASM_MESON_TAC[tr_tensor_diagonal_multiset]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_misum; tr_tensor_diagonal_mnsum] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_msupp (m:D->num)`; `\x:D a:C. &(m x) * (q:D->C->int) x a`]
    TR_TENSOR_DIAGONAL_LOAD_FINSET_SUM_LE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN
  X_GEN_TAC `x:D` THEN DISCH_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_load (\a:C. &((m:D->num) x) * (q:D->C->int) x a) =
                tr_tensor_diagonal_load (q x)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_load; INT_ENTIRE; INT_OF_NUM_EQ];
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `l:num = 1 * l`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_LOAD_SUM_ELIM = prove
 (`!(q:C->int) (q':D->int).
     FINITE {a | ~(q a = &0)} /\ FINITE {a | ~(q' a = &0)}
     ==> tr_tensor_diagonal_load (tr_tensor_diagonal_sum_elim q q') = tr_tensor_diagonal_load q + tr_tensor_diagonal_load q'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_load] THEN
  SUBGOAL_THEN `{a | ~(tr_tensor_diagonal_sum_elim (q:C->int) (q':D->int) a = &0)} =
                IMAGE INL {a | ~(q a = &0)} UNION IMAGE INR {a | ~(q' a = &0)}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `b:C+D` THEN
    STRUCT_CASES_TAC(ISPEC `b:C+D` sum_CASES) THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_sum_elim; sum_INJECTIVE; sum_DISTINCT; UNWIND_THM1];
    ALL_TAC] THEN
  ASM_SMT_TAC[CARD_UNION; FINITE_IMAGE; IN_IMAGE; CARD_IMAGE_INJ]);;

(* ------------------------------------------------------------------------- *)
(* Consequences of the local description.                                    *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_SFAST_EMITS_FINITE_SUPPORT = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q s.
     tr_tensor_diagonal_codec_emits c w U S k q /\ s IN U ==> FINITE {a | ~(q s a = &0)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_emits] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `dst:num->X->C`
    (X_CHOOSE_THEN `amount:num->X->int` STRIP_ASSUME_TAC))) ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `IMAGE (\i. (dst:num->X->C) i s) Ix` THEN
  ASM_SMT_TAC[FINITE_IMAGE; tr_tensor_diagonal_codec_emissions; IN_IMAGE;
    TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_HIT]);;

let TR_TENSOR_DIAGONAL_SFAST_MISUM_CONG = prove
 (`!(X:A->bool) m f g.
     tr_tensor_diagonal_multiset X m /\ (!x. x IN X ==> f x = g x)
     ==> tr_tensor_diagonal_misum m f = tr_tensor_diagonal_misum m g`,
  ASM_SMT_TAC[tr_tensor_diagonal_multiset; tr_tensor_diagonal_misum; ISUM_EQ]);;

let TR_TENSOR_DIAGONAL_SFAST_MISUM_ABS_LE = prove
 (`!(X:A->bool) m f b.
     tr_tensor_diagonal_multiset X m /\ (!x. x IN X ==> abs (f x) <= &b)
     ==> abs (tr_tensor_diagonal_misum m f) <= &(tr_tensor_diagonal_mcard m * b)`,
  REWRITE_TAC[tr_tensor_diagonal_multiset; tr_tensor_diagonal_misum; tr_tensor_diagonal_mcard; SUBSET] THEN
  ASM_SMT_TAC[INT_LE_TRANS; ISUM_ABS; ISUM_LE; INT_ABS_MUL; INT_ABS_NUM; INT_LE_LMUL; ISUM_RMUL;
    REAL_OF_NUM_ISUM; INT_OF_NUM_MUL]);;

let TR_TENSOR_DIAGONAL_SOUP_FAST_DATA_LOAD_CHARGES = prove
 (`!s (A:diagonal_soup) w k
    (rowc:(R->bool)#(B1->bool)#(R->B1->bool))
    (key:(K->bool)#(B2->bool)#(K->B2->bool))
    (coord:(C->bool)#(B3->bool)#(C->B3->bool)) m.
     tr_tensor_diagonal_soup_fast_data s A w k rowc key coord /\ tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row A) m
     ==> tr_tensor_diagonal_load (tr_tensor_diagonal_soup_charges A m) <= tr_tensor_diagonal_mcard m * k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_soup_fast_data] THEN STRIP_TAC THEN
  ABBREV_TAC `ch = \r:R. if r IN tr_tensor_diagonal_soup_Row (A:diagonal_soup)
                         then tr_tensor_diagonal_soup_charge A r else (\a:C. &0)` THEN
  SUBGOAL_THEN `tr_tensor_diagonal_soup_charges (A:diagonal_soup) m =
                (\a. tr_tensor_diagonal_misum m (\r. (ch:R->C->int) r a))` SUBST1_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_soup_charges; TR_TENSOR_DIAGONAL_SFAST_MISUM_CONG];
    ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `tr_tensor_diagonal_mnsum m (\r:R. tr_tensor_diagonal_load ((ch:R->C->int) r))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_LOAD_MULTISET_SUM_LE THEN CONJ_TAC THENL
     [UNDISCH_TAC `tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row (A:diagonal_soup)) m` THEN
      SIMP_TAC[tr_tensor_diagonal_multiset; SUBSET_UNIV];
      X_GEN_TAC `r:R` THEN EXPAND_TAC "ch" THEN COND_CASES_TAC THENL
       [MATCH_MP_TAC(INST_TYPE [`:B3`,`:B`] TR_TENSOR_DIAGONAL_SFAST_EMITS_FINITE_SUPPORT) THEN
        ASM_SMT_TAC[];
        REWRITE_TAC[EMPTY_GSPEC; FINITE_EMPTY]]];
    ASM_SMT_TAC[tr_tensor_diagonal_mnsum; tr_tensor_diagonal_mcard; NSUM_RMUL; NSUM_LE;
      tr_tensor_diagonal_multiset; LE_MULT_LCANCEL;
      TR_TENSOR_DIAGONAL_CODEC_EMITS_SUPPORT_BOUND]]);;

let TR_TENSOR_DIAGONAL_SOUP_FAST_DATA_CHARGES_BOUND = prove
 (`!s (A:diagonal_soup) w k
    (rowc:(R->bool)#(B1->bool)#(R->B1->bool))
    (key:(K->bool)#(B2->bool)#(K->B2->bool))
    (coord:(C->bool)#(B3->bool)#(C->B3->bool)) m a.
     tr_tensor_diagonal_soup_fast_data s A w k rowc key coord /\ tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row A) m
     ==> abs (tr_tensor_diagonal_soup_charges A m a) <= &(tr_tensor_diagonal_mcard m * (k * 2 EXP k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_soup_fast_data] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_charges] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SFAST_MISUM_ABS_LE; TR_TENSOR_DIAGONAL_CODEC_EMITS_BOUND]);;

let TR_TENSOR_DIAGONAL_SOUP_FAST_DATA_EXPONENT_BOUND = prove
 (`!s (A:diagonal_soup) w k
    (rowc:(R->bool)#(B1->bool)#(R->B1->bool))
    (key:(K->bool)#(B2->bool)#(K->B2->bool))
    (coord:(C->bool)#(B3->bool)#(C->B3->bool)) m.
     tr_tensor_diagonal_soup_fast_data s A w k rowc key coord /\ tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row A) m
     ==> abs (tr_tensor_diagonal_soup_exponent A m) <= &(tr_tensor_diagonal_mcard m * 2 EXP k)`,
  ASM_SMT_TAC[tr_tensor_diagonal_soup_fast_data; tr_tensor_diagonal_soup_exponent;
    TR_TENSOR_DIAGONAL_SFAST_MISUM_ABS_LE; INT_OF_NUM_POW]);;
