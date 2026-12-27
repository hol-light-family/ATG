(* ========================================================================= *)
(* RH_PRICE_VAL_REVEAL (RH/rh_spectral_price_reveal.ml) in the language of   *)
(* views: RH_PRICE_COST_REVEAL. A signal x that is available at every site   *)
(* of a nonempty finite set s is revealed to the sites of a finite set t at  *)
(* a cost of at most the width increment W(s UNION t) - W s times log of     *)
(* the size of the alphabet of x.                                            *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_view_defs.ml and                 *)
(* Tensor/rh_price_view_cost.ml).                                            *)
(* - The price is its value function P with rh_price k W (rh_triv_av k) P;   *)
(*   the cost is rh_price_cost k P V TT, where the view V has a FINITE       *)
(*   carrier and TT has values in the carrier of k.                          *)
(* - The alphabet is a finite nonempty set Aset:B->bool of any type B; the   *)
(*   signal is x:idx->B mapping the carrier of V into Aset; the size of the  *)
(*   alphabet is CARD Aset. The copies of x at the sites of t (on the whole  *)
(*   carrier of V) are rh_view_copies (rh_view_carrier V) t x.               *)
(* - That x is available at the site i is rh_view_has V i x; s and t are     *)
(*   finite sets of sites, with ~(s = {}).                                   *)
(* The statement needs Tensor/rh_price_view_cost.ml; the other needs lines   *)
(* are for the proof.                                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_view_api.ml";;
needs "Tensor/rh_price_view_cost.ml";;
needs "RH/rh_spectral_price_reveal.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_MARGINAL_LOCAL_COST_ENCODE_EQ = prove
 (`!(V:(S)view) y y' i.
     FINITE (rh_view_carrier V) /\
     y IN rh_view_carrier V /\ y' IN rh_view_carrier V /\
     rh_view_encode V y = rh_view_encode V y'
     ==> rh_view_rel V i y y'`,
  ASM_SMT_TAC[RH_VIEW_REL_LAYOUT_ENCODE; RH_VIEW_LAYOUT;
    RH_VIEW_ENCODE_IN_SPACE]);;

let RH_MARGINAL_LOCAL_COST_ALPHABET = prove
 (`!Aset:B->bool.
     FINITE Aset
     ==> ?cd:B->idx.
           (!a. a IN Aset ==> cd a IN ixnums (CARD Aset)) /\
           (!a b. a IN Aset /\ b IN Aset ==> (cd a = cd b <=> a = b))`,
  ASM_SMT_TAC[TR_TENSOR_ENUM_LEMMA; BIJ; SURJ]);;

let RH_PRICE_COST_REVEAL = prove
 (`!(k:A ring) (W:(S->bool)->real) (P:flex_price)
    (V:(S)view) (TT:idx->A) (Aset:B->bool) (x:idx->B) (s:S->bool) (t:S->bool).
     rh_price k W (rh_triv_av k) P /\
     FINITE (rh_view_carrier V) /\
     (!y. y IN rh_view_carrier V ==> TT y IN ring_carrier k) /\
     FINITE Aset /\ ~(Aset = {}) /\
     (!y. y IN rh_view_carrier V ==> x y IN Aset) /\
     FINITE s /\ ~(s = {}) /\ FINITE t /\
     (!i. i IN s ==> rh_view_has V i x)
     ==> rh_bot_le
           (rh_price_cost k P
              (rh_view_sup V (rh_view_copies (rh_view_carrier V) t x)) TT)
           (rh_bot_add (rh_price_cost k P V TT)
              (SOME((W (s UNION t) - W s) * log(&(CARD Aset)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  MP_TAC(SPEC_ALL RH_MARGINAL_LOCAL_COST_ALPHABET) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `CARD (ixnums (CARD (Aset:B->bool))) = CARD Aset /\
                FINITE (ixnums (CARD (Aset:B->bool)))` MP_TAC THENL
   [REWRITE_TAC[TR_BASIC_CARD_IXNUMS; TR_BASIC_FINITE_IXNUMS]; ALL_TAC] THEN
  SPEC_TAC(`ixnums (CARD (Aset:B->bool))`,`N:idx->bool`) THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `cd:B->idx` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(?i0:S. i0 IN s) /\ (?a0:B. a0 IN Aset)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
  ABBREV_TAC
   `xx = \z:idx. if ?y. y IN rh_view_carrier (V:(S)view) /\
                        rh_view_encode V y = z
                 then (cd:B->idx)
                      ((x:idx->B) (@y. y IN rh_view_carrier V /\
                                       rh_view_encode V y = z))
                 else cd (a0:B)` THEN
  SUBGOAL_THEN `!y. y IN rh_view_carrier (V:(S)view)
                    ==> (xx:idx->idx) (rh_view_encode V y) =
                        (cd:B->idx) ((x:idx->B) y)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_view_has; RH_MARGINAL_LOCAL_COST_ENCODE_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `f = \y:idx. ixpair (rh_view_encode (V:(S)view) y)
                     (ixfun (t:S->bool) (\j:S. (cd:B->idx) ((x:idx->B) y)))` THEN
  ABBREV_TAC `Lb = tr_tensor_layout_prod (rh_view_layout (V:(S)view))
                     (tr_tensor_layout_shared (t:S->bool) (\i:S. i)
                        (N:idx->bool))` THEN
  SUBGOAL_THEN `rh_view_carrier (rh_view_sup (V:(S)view)
                  (rh_view_copies (rh_view_carrier V) t (x:idx->B))) =
                rh_view_carrier V` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPIES; INTER_IDEMPOT];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_view_comap (rh_view_carrier (V:(S)view))
                  (tr_tensor_layout_view Lb) (f:idx->idx) =
                rh_view_sup V (rh_view_copies (rh_view_carrier V) t (x:idx->B))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_VIEW_EXT] THEN
    MAP_EVERY X_GEN_TAC [`i:S`; `y1:idx`; `y2:idx`] THEN
    ASM_SIMP_TAC[RH_VIEW_REL_COMAP; RH_VIEW_REL_SUP; RH_VIEW_REL_COPIES;
                 TR_TENSOR_LAYOUT_REL_VIEW] THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD_PAIR;
      RH_VIEW_REL_LAYOUT_ENCODE; TR_TENSOR_LAYOUT_REL_SHARED;
      TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`;
                 `P:flex_price`; `Lb:(S)layout`;
                 `rh_view_sup (V:(S)view)
                    (rh_view_copies (rh_view_carrier V) t (x:idx->B))`;
                 `f:idx->idx`; `TT:idx->A`] RH_PRICE_COST_REALIZE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(P:flex_price) (Lb:(S)layout)
      (rh_view_push (k:A ring) (rh_view_carrier (V:(S)view)) (f:idx->idx)
         (TT:idx->A)) =
    P Lb (\z:idx. if !i:S. i IN (t:S->bool)
                           ==> ixapp t (ixsnd z) i = (xx:idx->idx) (ixfst z)
                  then rh_view_expand k V TT (ixfst z) else ring_0 k)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `rh_triv_av (k:A ring)`] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RH_PRICE_VIEW_RESTRICTIONS_EXPAND_IN; RING_0];
      ALL_TAC] THEN
    EXPAND_TAC "Lb" THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; RH_VIEW_LAYOUT;
      TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_FORALL_IN_IXPROD;
      TR_BASIC_IXPAIR] THEN
    MAP_EVERY X_GEN_TAC [`a:idx`; `b:idx`] THEN STRIP_TAC THEN
    REWRITE_TAC[rh_view_expand; rh_view_push] THEN
    COND_CASES_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXFUN_IXAPP; TR_BASIC_IXFUN_EQ];
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(SMT[RING_SUM_CLAUSES]
       `(u:idx->bool) = {} ==> ring_sum (k:A ring) u (TT:idx->A) = ring_0 k`) THEN
      ASM_SMT_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXAPP_IXFUN]];
    ALL_TAC] THEN
  REWRITE_TAC[rh_price_cost] THEN EXPAND_TAC "Lb" THEN
  MATCH_MP_TAC RH_PRICE_VAL_REVEAL THEN
  ASM_SMT_TAC[RH_PRICE_VIEW_RESTRICTIONS_EXPAND_IN; RH_VIEW_EXPAND_APPLY_NE_ZERO;
    rh_view_has; RH_VIEW_REL_LAYOUT_ENCODE]);;
