(* ========================================================================= *)
(* From prices to spectral spaces. A price with the trivial absolute value   *)
(* gives compatible logarithmic spectral prices (rates); for coefficient     *)
(* fields that are not number fields the same function is a log price        *)
(* (tr_schanuel_tensor_price_is_price). Both convert natural logarithms to   *)
(* binary logarithms and preserve the width, even when it is zero.           *)
(*                                                                           *)
(*   rh_price_to_rates k P          the rates of the price P                 *)
(*   rh_price_to_tensor_price k P   the log price of the price P             *)
(*   RH_PRICE_TO_RATES              rh_price_to_rates k P are rates          *)
(*   RH_PRICE_TO_RATES_APPLY, RH_PRICE_TO_RATES_WIDTH                        *)
(*   RH_SPECTRAL_PRICE_REVEAL_COST  the value of a lift of the rates to an   *)
(*                                  extension ring at a raw tensor           *)
(*   RH_PRICE_TO_TENSOR_PRICE       rh_price_to_tensor_price k P is a log    *)
(*                                  price                                    *)
(*   RH_PRICE_TO_TENSOR_PRICE_APPLY, _D                                      *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml,                         *)
(* Tensor/rh_tensor_rate_basic.ml and                                        *)
(* Tensor/tr_schanuel_tensor_price_basic.ml).                                *)
(* - The price is its value function P:(S)layout->(idx->A)->real option      *)
(*   with rh_price k W (rh_triv_av k) P.                                     *)
(* - Objects are canonical representatives x = (L,TT), so the value of the   *)
(*   price at an object is P (FST x) (SND x) (its independence of the        *)
(*   representative is a theorem, RH_PRICE_TO_RATES_APPLY).                  *)
(*   rh_price_to_rates k P is this value, with NONE taken to 0               *)
(*   (rh_bot_unbot (&0)) and divided by log 2, restricted to the objects     *)
(*   (RESTRICTION, so that it is a log price, which vanishes to ARB off the  *)
(*   objects). Rates are rh_tensor_rate_is_rates k (:S).                     *)
(* - rh_price_to_tensor_price k P is the same function as                    *)
(*   rh_price_to_rates k P; that the field is not a number field is the      *)
(*   hypothesis ~number_field k of RH_PRICE_TO_TENSOR_PRICE.                 *)
(*   RH_PRICE_TO_TENSOR_PRICE_APPLY and _D hold without it.                  *)
(* - A raw tensor is the pair (L,TT) with TT in the carrier on the format,   *)
(*   and its object is tr_schanuel_tensor_price_raw_obj k (L,TT); the real   *)
(*   value of the price is rh_flex_price_real P L TT. The index set of a     *)
(*   width is a finite nonempty set J:B->bool of any type, and the set of    *)
(*   its sites is IMAGE g J.                                                 *)
(* - RH_PRICE_TO_TENSOR_PRICE_D: a plane price is                            *)
(*   rh_plane_price k (rh_triv_av k) P (sites real^2, W the flat width);     *)
(*   that the distance is the Euclidean one is equality at all pairs of      *)
(*   sites.                                                                  *)
(* - The lemmas RH_SPECTRAL_PRICE_TENSOR_PRICE_... are internal to the       *)
(*   proofs.                                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/rh_price_defs.ml";;
needs "Tensor/rh_price_basic.ml";;
needs "Tensor/rh_price_soft.ml";;
needs "Tensor/rh_tensor_rate_basic.ml";;
needs "Tensor/rh_tensor_rate_base_change.ml";;
needs "Tensor/tr_tensor_flat_geometry.ml";;
needs "Tensor/rh_price_sum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_price_to_rates = new_definition
 `rh_price_to_rates (k:A ring) (P:flex_price) =
    RESTRICTION (tr_schanuel_tensor_price_obj k)
      (\x:(S)layout#(idx->A). rh_bot_unbot (&0) (P (FST x) (SND x)) / log(&2))`;;

let RH_SPECTRAL_PRICE_TENSOR_PRICE_QUOTE = prove
 (`!(k:A ring) v (P:flex_price) r.
        rh_flex_price k v P /\ tr_schanuel_tensor_price_raw k r
        ==> P (FST (tr_schanuel_tensor_price_raw_obj k r))
              (SND (tr_schanuel_tensor_price_raw_obj k r)) =
            P (FST r) (SND r)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ; tr_schanuel_tensor_price_raw_rel;
    tr_schanuel_tensor_price_raw_iso; RH_FLEX_PRICE_VAL_EQUIV; tr_schanuel_tensor_price_raw;
    RH_FLEX_PRICE_VAL_EQ_BOT; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_RAW]);;

let RH_SPECTRAL_PRICE_TENSOR_PRICE_OBJ_ZERO = prove
 (`!(k:A ring) v (P:flex_price).
        rh_flex_price k v P
        ==> P (FST (tr_schanuel_tensor_price_obj_zero k))
              (SND (tr_schanuel_tensor_price_obj_zero k:(S)layout#(idx->A))) = NONE`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_zero; RH_SPECTRAL_PRICE_TENSOR_PRICE_QUOTE;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ZERO_RAW; RH_FLEX_PRICE_VAL_EQ_BOT;
    tr_schanuel_tensor_price_raw_zero; RING_0]);;

let RH_SPECTRAL_PRICE_TENSOR_PRICE_OBJ_ONE = prove
 (`!(k:A ring) v (P:flex_price).
        rh_flex_price k v P
        ==> P (FST (tr_schanuel_tensor_price_obj_one k))
              (SND (tr_schanuel_tensor_price_obj_one k:(S)layout#(idx->A))) = SOME(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_obj_one] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_SPECTRAL_PRICE_TENSOR_PRICE_QUOTE
    (CONJ th (SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_RAW))]) THEN
  ASM_SMT_TAC[RH_FLEX_PRICE_VAL_ONE;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT]);;

let RH_SPECTRAL_PRICE_TENSOR_PRICE_OBJ_MUL = prove
 (`!(k:A ring) v (P:flex_price) x y.
        rh_flex_price k v P /\
        x IN tr_schanuel_tensor_price_obj k /\ y IN tr_schanuel_tensor_price_obj k
        ==> P (FST (tr_schanuel_tensor_price_obj_mul k x y))
              (SND (tr_schanuel_tensor_price_obj_mul k x y)) =
            rh_bot_add (P (FST x) (SND x)) (P (FST y) (SND y))`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; tr_schanuel_tensor_price_obj_mul;
    RH_SPECTRAL_PRICE_TENSOR_PRICE_QUOTE; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW;
    tr_schanuel_tensor_price_raw_prod; RH_FLEX_PRICE_VAL_TMUL; tr_schanuel_tensor_price_raw]);;

let RH_SPECTRAL_PRICE_TENSOR_PRICE_OBJ_RES = prove
 (`!(k:A ring) (P:flex_price) x y.
        rh_flex_price k (rh_triv_av k) P /\
        x IN tr_schanuel_tensor_price_obj k /\ y IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_res k x y
        ==> rh_bot_le (P (FST y) (SND y)) (P (FST x) (SND x))`,
  ASM_SMT_TAC[RH_FLEX_PRICE_VAL_LE_OF_RES; tr_schanuel_tensor_price_obj_res;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; tr_schanuel_tensor_price_raw]);;

let RH_SPECTRAL_PRICE_TENSOR_PRICE_POINT = prove
 (`!(k:A ring) W (P:flex_price) s.
        rh_price k W (rh_triv_av k) P /\ FINITE s /\ ~(s = {}) /\ &0 < W s
        ==> rh_tensor_rate_is_point k s
              (\x. rh_exp_bot (rh_scale_bot (inv (W s)) (P (FST x) (SND x))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  REWRITE_TAC[rh_tensor_rate_is_point; RH_EXP_BOT_NONNEG] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_SPECTRAL_PRICE_TENSOR_PRICE_OBJ_ZERO; rh_scale_bot;
                rh_exp_bot];
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_SPECTRAL_PRICE_TENSOR_PRICE_OBJ_ONE th]) THEN
    REWRITE_TAC[rh_scale_bot; rh_exp_bot; REAL_MUL_RZERO; REAL_EXP_0];
    REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM] THEN ASM_SMT_TAC[RH_EXP_BOT_LE_EXP_BOT;
      RH_SCALE_BOT_MONO; REAL_LE_INV_EQ; RH_SPECTRAL_PRICE_TENSOR_PRICE_OBJ_RES];
    REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RH_SPECTRAL_PRICE_TENSOR_PRICE_OBJ_MUL; RH_SCALE_BOT_ADD; RH_EXP_BOT_ADD];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`; `P:flex_price`;
                   `(L:(S)layout),(\x. ring_sum (k:A ring) (J:idx->bool)
                                        (\j. (t:idx->idx->A) j x))`]
           RH_SPECTRAL_PRICE_TENSOR_PRICE_QUOTE) THEN
    ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw; RING_SUM] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `sum (J:idx->bool)
        (\j. rh_exp_bot (rh_scale_bot (inv ((W:(S->bool)->real) s))
          ((P:flex_price)
             (FST (tr_schanuel_tensor_price_raw_obj (k:A ring)
                     ((L:(S)layout),(t:idx->idx->A) j)))
             (SND (tr_schanuel_tensor_price_raw_obj k (L,t j)))))) =
      sum J (\j. rh_exp_bot (rh_scale_bot (inv (W s)) (P L (t j))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN ASM_SMT_TAC[RH_SPECTRAL_PRICE_TENSOR_PRICE_QUOTE;
       tr_schanuel_tensor_price_raw];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `rh_triv_av (k:A ring)`;
                   `P:flex_price`; `J:idx->bool`;
                   `s:S->bool`; `L:(S)layout`; `t:idx->idx->A`] RH_PRICE_DIRECT) THEN
    ASM_SMT_TAC[rh_is_block; rh_tensor_rate_reads; RH_EXP_BOT_SOFT]]);;

let RH_SPECTRAL_PRICE_TENSOR_PRICE_ZERO_WIDTH = prove
 (`!(k:A ring) W (P:flex_price) s x.
        rh_price k W (rh_triv_av k) P /\ FINITE s /\
        (~(s = {}) ==> W s = &0) /\
        x IN rh_tensor_rate_objs k s /\ ~(x = tr_schanuel_tensor_price_obj_zero k)
        ==> P (FST x) (SND x) = SOME(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_FLEX_PRICE_FIELD) THEN
  UNDISCH_TAC `x IN rh_tensor_rate_objs (k:A ring) (s:S->bool)` THEN
  REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM RH_BOT_LE_ANTISYM] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_SPECTRAL_PRICE_TENSOR_PRICE_OBJ_RES; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_ONE;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN; RH_SPECTRAL_PRICE_TENSOR_PRICE_OBJ_ONE]] THEN
  ASM_CASES_TAC `s:S->bool = {}` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:flex_price`;
                   `tr_schanuel_tensor_price_obj_one (k:A ring):(S)layout#(idx->A)`;
                   `x:(S)layout#(idx->A)`] RH_SPECTRAL_PRICE_TENSOR_PRICE_OBJ_RES) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_SPECTRAL_PRICE_TENSOR_PRICE_OBJ_ONE th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN] THEN
    MATCH_MP_TAC RH_TENSOR_RATE_RES_LONE THEN EXISTS_TAC `{}:S->bool` THEN
    ASM_SIMP_TAC[NOT_IN_EMPTY; RH_TENSOR_RATE_OBJS_CLAUSES;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_NE_ZERO; rh_tensor_rate_objs; IN_ELIM_THM];
    ALL_TAC] THEN
  TRANS_TAC RH_BOT_LE_TRANS `(P:flex_price) (tr_tensor_layout_shared
    (s:S->bool) (\a:S. a) (tr_tensor_layout_fmt (FST (x:(S)layout#(idx->A))))) (tr_tensor_shared
    (k:A ring) s)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`; `P:flex_price`;
                   `tr_schanuel_tensor_price_raw_label (k:A ring) (s:S->bool) (\a:S. a)
                      (tr_tensor_layout_fmt (FST (x:(S)layout#(idx->A))))`]
           RH_SPECTRAL_PRICE_TENSOR_PRICE_QUOTE) THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW; tr_schanuel_tensor_price_raw_label;
      RH_SPECTRAL_PRICE_TENSOR_PRICE_OBJ_RES; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
      TR_SCHANUEL_TENSOR_PRICE_RAW_FORMAT; IMAGE_ID; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ;
      TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF; TR_SCHANUEL_TENSOR_PRICE_OBJ_REP];
    ASM_SMT_TAC[RH_PRICE_VAL_SHARED; TR_TENSOR_LAYOUT_FINITE; IMAGE_ID; RH_BOT_LE_REFL;
      TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF; TR_SCHANUEL_TENSOR_PRICE_OBJ_REP]]);;

let RH_PRICE_TO_RATES = prove
 (`!(k:A ring) (W:(S->bool)->real) (P:flex_price).
        rh_price k W (rh_triv_av k) P
        ==> rh_tensor_rate_is_rates k (:S) (rh_price_to_rates k P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  REWRITE_TAC[rh_tensor_rate_is_rates; SUBSET_UNIV] THEN
  X_GEN_TAC `s:S->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[rh_tensor_rate_scaled] THEN
  ASM_CASES_TAC `~(s:S->bool = {}) /\ &0 < W s` THENL
   [DISJ2_TAC THEN
    EXISTS_TAC `\x:(S)layout#(idx->A).
                  rh_exp_bot (rh_scale_bot (inv (W (s:S->bool)))
                    ((P:flex_price) (FST x) (SND x)))` THEN
    EXISTS_TAC `W (s:S->bool):real` THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[RH_SPECTRAL_PRICE_TENSOR_PRICE_POINT] THEN
    X_GEN_TAC `x:(S)layout#(idx->A)` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[rh_price_to_rates; RESTRICTION; RH_TENSOR_RATE_OBJS_OBJ] THEN
    SPEC_TAC(`(P:flex_price) (FST x) (SND x)`, `oo:real option`) THEN
    MATCH_MP_TAC option_INDUCT THEN
    REWRITE_TAC[rh_bot_unbot; rh_scale_bot; rh_exp_bot; rh_tensor_rate_logb2;
                LIB_RLOG_0; LIB_RLOG_EXP] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `a:real` THEN
    UNDISCH_TAC `&0 < W (s:S->bool)` THEN CONV_TAC REAL_FIELD;
    DISJ1_TAC THEN X_GEN_TAC `x:(S)layout#(idx->A)` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[rh_price_to_rates; RESTRICTION; RH_TENSOR_RATE_OBJS_OBJ] THEN
    ASM_SMT_TAC[RH_SPECTRAL_PRICE_TENSOR_PRICE_OBJ_ZERO; rh_bot_unbot;
      RH_SPECTRAL_PRICE_TENSOR_PRICE_ZERO_WIDTH; RH_PRICE_WIDTH_NONNEG]]);;

let RH_PRICE_TO_RATES_APPLY = prove
 (`!(k:A ring) (W:(S->bool)->real) (P:flex_price)
    (L:(S)layout) (TT:idx->A).
        rh_price k W (rh_triv_av k) P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> rh_price_to_rates k P (tr_schanuel_tensor_price_raw_obj k (L,TT)) =
            rh_flex_price_real P L TT / log(&2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_raw (k:A ring) ((L:(S)layout),(TT:idx->A))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw]; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_price_to_rates; RESTRICTION; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN] THEN
  ASM_SMT_TAC[rh_flex_price_real; RH_SPECTRAL_PRICE_TENSOR_PRICE_QUOTE]);;

let RH_PRICE_TO_RATES_WIDTH = prove
 (`!(k:A ring) (W:(S->bool)->real) (P:flex_price)
    (J:B->bool) (g:B->S).
        rh_price k W (rh_triv_av k) P /\ FINITE J /\ ~(J = {})
        ==> rh_tensor_rate_rates_width k (rh_price_to_rates k P) J g =
            W (IMAGE g J)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_rates_width;
    tr_schanuel_tensor_price_raw_label] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_PRICE_TO_RATES_APPLY o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_shared; RING_0; RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[rh_flex_price_real] THEN
  MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `rh_triv_av (k:A ring)`;
                 `P:flex_price`; `J:B->bool`; `g:B->S`; `ixnums 2`] RH_PRICE_VAL_SHARED) THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS; HAS_SIZE_0; HAS_SIZE; rh_bot_unbot;
    real_div; REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_MUL_RID; LOG_POS_LT]);;

let RH_SPECTRAL_PRICE_REVEAL_COST = prove
 (`!(k:A ring) (W:(S->bool)->real) (P:flex_price)
    (l:B ring) (sg:A->B) q (N:(S)layout) (V:idx->A).
     rh_price k W (rh_triv_av k) P /\ ring_homomorphism (k,l) sg /\
     rh_tensor_rate_price_lift k l sg (:S) (rh_price_to_rates k P) q /\
     (!y. y IN tr_tensor_layout_fmt N ==> V y IN ring_carrier k)
     ==> q (tr_schanuel_tensor_price_raw_obj l (N,\y. sg (V y))) =
         rh_flex_price_real P N V / log(&2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw_obj (l:B ring) ((N:(S)layout),\y. (sg:A->B) (V y)) =
    tr_schanuel_tensor_price_obj_base l sg (tr_schanuel_tensor_price_raw_obj k (N,V))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `sg:A->B`; `(N:(S)layout),(V:idx->A)`]
           TR_SCHANUEL_TENSOR_PRICE_RAW_BASE_OBJ) THEN
    ASM_SIMP_TAC[tr_schanuel_tensor_price_raw_base; tr_schanuel_tensor_price_raw];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_tensor_rate_price_lift; RH_TENSOR_RATE_OBJS_UNIV;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; RH_PRICE_TO_RATES_APPLY; tr_schanuel_tensor_price_raw]);;

let rh_price_to_tensor_price = new_definition
 `rh_price_to_tensor_price (k:A ring) (P:flex_price) = rh_price_to_rates k P`;;

let RH_PRICE_TO_TENSOR_PRICE = prove
 (`!(k:A ring) (W:(S->bool)->real) (P:flex_price).
        rh_price k W (rh_triv_av k) P /\ ~number_field k
        ==> tr_schanuel_tensor_price_is_price k (rh_price_to_tensor_price k P)`,
  ASM_SMT_TAC[RH_PRICE_FLEX_PRICE; RH_FLEX_PRICE_FIELD; rh_price_to_tensor_price; rh_price_to_rates;
    RESTRICTION_IDEMP; RH_TENSOR_RATE_PRICE_ID; RH_TENSOR_RATE_IS_RATES_LIFT; RING_HOMOMORPHISM_ID;
    RH_PRICE_TO_RATES]);;

let RH_PRICE_TO_TENSOR_PRICE_APPLY = prove
 (`!(k:A ring) (W:(S->bool)->real) (P:flex_price)
    (L:(S)layout) (TT:idx->A).
        rh_price k W (rh_triv_av k) P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> rh_price_to_tensor_price k P
              (tr_schanuel_tensor_price_raw_obj k (L,TT)) =
            rh_flex_price_real P L TT / log(&2)`,
  REWRITE_TAC[rh_price_to_tensor_price; RH_PRICE_TO_RATES_APPLY]);;

let RH_PRICE_TO_TENSOR_PRICE_D = prove
 (`!(k:A ring) (P:plane_price).
        rh_plane_price k (rh_triv_av k) P
        ==> !a b. tr_schanuel_tensor_price_price_d k
                    (rh_price_to_tensor_price k P) a b = dist(a,b)`,
  REWRITE_TAC[rh_plane_price] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_price_d; rh_price_to_tensor_price;
              tr_schanuel_tensor_price_raw_edge] THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_flat_width`; `P:plane_price`;
                 `tr_tensor_layout_wire (a:real^2) b (ixnums 2)`;
                 `tr_tensor_wire (k:A ring)`] RH_PRICE_TO_RATES_APPLY) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_wire; RING_0; RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[rh_flex_price_real] THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_flat_width`; `rh_triv_av (k:A ring)`;
                 `P:plane_price`; `a:real^2`; `b:real^2`; `ixnums 2`] RH_PRICE_VAL_WIRE) THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS; HAS_SIZE_0; HAS_SIZE; rh_bot_unbot;
    TR_TENSOR_FLAT_CAP_WIDTH_PAIR; real_div; REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_MUL_RID;
    LOG_POS_LT]);;
