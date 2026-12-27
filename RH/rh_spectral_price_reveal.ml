(* ========================================================================= *)
(* The cost of adding copies of a signal x that is readable (on the support  *)
(* of TT) at every site of a nonempty finite set s, to the sites of a        *)
(* finite set t, is at most the width increment W(s UNION t) - W s times     *)
(* log of the size of the alphabet of x (RH_PRICE_VAL_REVEAL).               *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml and                      *)
(* Tensor/rh_price_basic.ml).                                                *)
(* - The price is its value function P with rh_price k W (rh_triv_av k) P;   *)
(*   its value at the layout L and the tensor TT is P L TT. The width W is   *)
(*   W:(S->bool)->real; s, t are finite sets of sites, and s is not empty.   *)
(* - The alphabet is a finite nonempty set Aset:idx->bool (it is a layout    *)
(*   format); the signal is x:idx->idx mapping the format of L into Aset;    *)
(*   the size of the alphabet is CARD Aset.                                  *)
(* - The layout of the copies is tr_tensor_layout_shared t (\i. i) Aset; a   *)
(*   point z of the product format has the parts ixfst z and ixsnd z, and    *)
(*   the letter of z at the site i is ixapp t (ixsnd z) i.                   *)
(* - The hypothesis that x is readable quantifies over all a, b; related     *)
(*   points lie in the format, so it speaks of the format only. TT has       *)
(*   values in the carrier of k.                                             *)
(* - Inequalities and sums of values (real option): rh_bot_le, rh_bot_add,   *)
(*   SOME.                                                                   *)
(* The statement needs only Tensor/rh_price_basic.ml; the other needs lines  *)
(* are for the proof.                                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_basic.ml";;
needs "RH/rh_spectral_price_tensor_price.ml";;
needs "Tensor/rh_tensor_rate_base_change.ml";;
needs "RH/rh_tensor_rate_copy_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_SPECTRAL_PRICE_REVEAL_REINDEX_INJ = prove
 (`!(t:S->bool) (Ib:idx->bool) (b:idx->S) (X:idx->bool) w w'.
        FINITE t /\ FINITE Ib /\
        (!i. i IN t ==> ?kk. kk IN Ib /\ b kk = i) /\
        w IN ixpi t (\i. X) /\ w' IN ixpi t (\i. X) /\
        ixfun Ib (\kk. ixapp t w (b kk)) = ixfun Ib (\kk. ixapp t w' (b kk))
        ==> w = w'`,
  ASM_SMT_TAC[TR_BASIC_IXPI_EXT; TR_BASIC_IXFUN_EQ]);;

let RH_SPECTRAL_PRICE_REVEAL_REINDEX_BIJ = prove
 (`!(t:S->bool) (Ib:idx->bool) (b:idx->S) (X:idx->bool) (Y:idx->bool).
        FINITE t /\ FINITE Ib /\ BIJ b Ib t
        ==> BIJ (\z. ixpair (ixfst z) (ixfun Ib (\kk. ixapp t (ixsnd z) (b kk))))
                (ixprod Y (ixpi t (\i. X))) (ixprod Y (ixpi Ib (\i. X)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_BASIC_IXPROD_FST_SND; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI;
    TR_BASIC_IXAPP_IN_IXPI] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`z:idx`; `z':idx`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Y:idx->bool`; `ixpi (t:S->bool) (\i. (X:idx->bool))`; `z:idx`]
           TR_BASIC_IXPROD_FST_SND) THEN
    MP_TAC(ISPECL [`Y:idx->bool`; `ixpi (t:S->bool) (\i. (X:idx->bool))`; `z':idx`]
           TR_BASIC_IXPROD_FST_SND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
    DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
    UNDISCH_TAC
     `ixpair (ixfst z) (ixfun Ib (\kk. ixapp (t:S->bool) (ixsnd z) ((b:idx->S) kk))) =
      ixpair (ixfst z') (ixfun Ib (\kk. ixapp t (ixsnd z') (b kk)))` THEN
    REWRITE_TAC[TR_BASIC_IXPAIR] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ixsnd (z:idx) = ixsnd z'` ASSUME_TAC THENL
     [MATCH_MP_TAC RH_SPECTRAL_PRICE_REVEAL_REINDEX_INJ THEN
      MAP_EVERY EXISTS_TAC [`t:S->bool`; `Ib:idx->bool`; `b:idx->S`; `X:idx->bool`] THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD] THEN
  MAP_EVERY X_GEN_TAC [`y:idx`; `w:idx`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Ib:idx->bool`; `\i:idx. (X:idx->bool)`; `w:idx`] TR_BASIC_IN_IXPI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `h:idx->idx` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ixpair y (ixfun (t:S->bool)
                (\i. (h:idx->idx) (@kk. kk IN Ib /\ (b:idx->S) kk = i)))` THEN
  ASM_SMT_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI;
    TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_EQ]);;

let RH_SPECTRAL_PRICE_REVEAL_REINDEX_LOCAL = prove
 (`!(L:(S)layout) (t:S->bool) (Ib:idx->bool) (b:idx->S) (X:idx->bool).
        FINITE t /\ FINITE Ib /\ FINITE X /\ BIJ b Ib t
        ==> tr_tensor_layout_local
              (tr_tensor_layout_prod L (tr_tensor_layout_shared t (\i. i) X))
              (tr_tensor_layout_prod L (tr_tensor_layout_shared Ib b X))
              (\z. ixpair (ixfst z) (ixfun Ib (\kk. ixapp t (ixsnd z) (b kk))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`t:S->bool`; `Ib:idx->bool`; `b:idx->S`; `X:idx->bool`;
                 `tr_tensor_layout_fmt (L:(S)layout)`]
         RH_SPECTRAL_PRICE_REVEAL_REINDEX_BIJ) THEN
  ASM_SMT_TAC[BIJ; INJ; tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD;
    TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_IXPAIR; TR_BASIC_IXPROD_FST_SND; TR_BASIC_IXAPP_IXFUN]);;

let RH_SPECTRAL_PRICE_REVEAL_REINDEX = prove
 (`!(k:A ring) v (P:flex_price) (L:(S)layout) (TT:idx->A)
    (Aset:idx->bool) (x:idx->idx) (t:S->bool) (Ib:idx->bool) (b:idx->S).
     rh_flex_price k v P /\
     (!z. z IN tr_tensor_layout_fmt L ==> TT z IN ring_carrier k) /\
     FINITE Aset /\ FINITE t /\ FINITE Ib /\ BIJ b Ib t
     ==> P (tr_tensor_layout_prod L (tr_tensor_layout_shared t (\i. i) Aset))
           (\z. if !i. i IN t ==> ixapp t (ixsnd z) i = x (ixfst z)
                then TT (ixfst z) else ring_0 k) =
         P (tr_tensor_layout_prod L (tr_tensor_layout_shared Ib b Aset))
           (\z. if !kk. kk IN Ib ==> ixapp Ib (ixsnd z) kk = x (ixfst z)
                then TT (ixfst z) else ring_0 k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_FLEX_PRICE_VAL_EQUIV THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `v:A->real`;
    `\z. ixpair (ixfst z) (ixfun Ib (\kk. ixapp (t:S->bool) (ixsnd z) ((b:idx->S) kk)))`] THEN
  ASM_SIMP_TAC[RH_SPECTRAL_PRICE_REVEAL_REINDEX_LOCAL; TR_TENSOR_LAYOUT_REL_PROD;
    TR_TENSOR_LAYOUT_REL_SHARED; RH_SPECTRAL_PRICE_REVEAL_REINDEX_BIJ; TR_BASIC_FORALL_IN_IXPROD;
    TR_BASIC_IXPAIR] THEN
  ASM_SMT_TAC[RING_0; TR_BASIC_IXAPP_IXFUN; BIJ; SURJ]);;

let RH_SPECTRAL_PRICE_REVEAL_WIDTH = prove
 (`!(k:A ring) (W:(S->bool)->real) (P:flex_price)
    (l:B ring) (sg:A->B) q (J:idx->bool) (g:idx->S).
     rh_price k W (rh_triv_av k) P /\ field l /\ ring_homomorphism (k,l) sg /\
     rh_tensor_rate_price_lift k l sg (:S) (rh_price_to_rates k P) q /\
     FINITE J /\ ~(J = {})
     ==> tr_schanuel_tensor_price_price_width l q J g = W (IMAGE g J)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_FLEX_PRICE_FIELD o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `sg:A->B`; `(:S)`;
                 `rh_price_to_rates (k:A ring) (P:flex_price)`;
                 `q:(S)layout#(idx->B)->real`; `J:idx->bool`; `g:idx->S`]
         RH_TENSOR_RATE_PRICE_LIFT_WIDTH) THEN
  ASM_REWRITE_TAC[SUBSET_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RH_PRICE_TO_RATES_WIDTH THEN ASM_REWRITE_TAC[]);;

let RH_SPECTRAL_PRICE_REVEAL_IMAGE_IXCASE = prove
 (`!(Ia:idx->bool) (a:idx->S) Ib b.
        IMAGE (ixcase a b) (ixsum Ia Ib) = IMAGE a Ia UNION IMAGE b Ib`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNION; TR_BASIC_IN_IXSUM] THEN
  MESON_TAC[TR_BASIC_IXCASE]);;

let RH_SPECTRAL_PRICE_REVEAL_IXNUMS_NONEMPTY = prove
 (`!n. ~(n = 0) ==> ~(ixnums n = {})`,
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; TR_BASIC_IN_IXNUMS] THEN
  MESON_TAC[ARITH_RULE `~(n = 0) ==> 0 < n`]);;

let RH_SPECTRAL_PRICE_REVEAL_BIJ_IMAGE = prove
 (`!(f:B->C) s t. BIJ f s t ==> IMAGE f s = t`,
  REWRITE_TAC[BIJ; INJ; SURJ; EXTENSION; IN_IMAGE] THEN MESON_TAC[]);;

let RH_SPECTRAL_PRICE_REVEAL_DIV_LEMMA = prove
 (`!u v c g l. &0 < l /\ u / l <= v / l + c * g / l ==> u <= v + c * g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `v / l + c * g / l = (v + c * g) / l` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `&0 < l` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_MESON_TAC[REAL_LE_DIV2_EQ]);;

let RH_PRICE_VAL_REVEAL = prove
 (`!(k:A ring) (W:(S->bool)->real) (P:flex_price)
    (L:(S)layout) (TT:idx->A) (Aset:idx->bool) (x:idx->idx)
    (s:S->bool) (t:S->bool).
     rh_price k W (rh_triv_av k) P /\
     (!z. z IN tr_tensor_layout_fmt L ==> TT z IN ring_carrier k) /\
     FINITE Aset /\ ~(Aset = {}) /\
     (!z. z IN tr_tensor_layout_fmt L ==> x z IN Aset) /\
     FINITE s /\ ~(s = {}) /\ FINITE t /\
     (!i a b. i IN s /\ ~(TT a = ring_0 k) /\ ~(TT b = ring_0 k) /\
              tr_tensor_layout_rel L i a b
              ==> x a = x b)
     ==> rh_bot_le
           (P (tr_tensor_layout_prod L (tr_tensor_layout_shared t (\i. i) Aset))
              (\z. if !i. i IN t ==> ixapp t (ixsnd z) i = x (ixfst z)
                   then TT (ixfst z) else ring_0 k))
           (rh_bot_add (P L TT)
              (SOME((W (s UNION t) - W s) * log(&(CARD Aset)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_FLEX_PRICE_FIELD) THEN
  MP_TAC(ISPEC `s:S->bool` TR_TENSOR_ENUM_LEMMA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:idx->S`) THEN
  MP_TAC(ISPEC `t:S->bool` TR_TENSOR_ENUM_LEMMA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:idx->S`) THEN
  MP_TAC(ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`; `P:flex_price`;
                 `L:(S)layout`; `TT:idx->A`; `Aset:idx->bool`; `x:idx->idx`;
                 `t:S->bool`; `ixnums (CARD (t:S->bool))`; `b:idx->S`]
         RH_SPECTRAL_PRICE_REVEAL_REINDEX) THEN
  ASM_REWRITE_TAC[TR_BASIC_FINITE_IXNUMS] THEN
  DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `Ib = ixnums (CARD (t:S->bool))` THEN
  ABBREV_TAC `Ia = ixnums (CARD (s:S->bool))` THEN
  ABBREV_TAC `M = tr_tensor_layout_prod (L:(S)layout)
                    (tr_tensor_layout_shared (Ib:idx->bool) (b:idx->S) Aset)` THEN
  ABBREV_TAC `U = \z. if !kk:idx. kk IN (Ib:idx->bool) ==> ixapp Ib (ixsnd z) kk = (x:idx->idx) (ixfst z)
                      then (TT:idx->A) (ixfst z) else ring_0 (k:A ring)` THEN
  SUBGOAL_THEN `FINITE (Ib:idx->bool) /\ FINITE (Ia:idx->bool) /\ ~(Ia = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; RH_SPECTRAL_PRICE_REVEAL_IXNUMS_NONEMPTY; CARD_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN tr_tensor_layout_fmt (M:(S)layout) ==> (U:idx->A) z IN ring_carrier k`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["U"; "M"] THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `(P:flex_price) M U = NONE` THENL
   [ASM_REWRITE_TAC[RH_BOT_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `~((P:flex_price) L TT = NONE)` ASSUME_TAC THENL
   [UNDISCH_TAC `~((P:flex_price) M U = NONE)` THEN
    ASM_SIMP_TAC[RH_FLEX_PRICE_VAL_EQ_BOT; CONTRAPOS_THM] THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["U"; "M"] THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `rh_price_to_rates (k:A ring) (P:flex_price)`]
         RH_TENSOR_RATE_RATES_BIG) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_PRICE_TO_RATES];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[rh_tensor_rate_price_lift]) THEN
  MP_TAC(ISPECL [`l:(((real->num)->A)#((real->num)->A)->bool) ring`;
                 `q:(S)layout#(idx->(((real->num)->A)#((real->num)->A)->bool))->real`;
                 `Ia:idx->bool`; `a:idx->S`; `Ib:idx->bool`; `b:idx->S`; `L:(S)layout`;
                 `\y. (sg:A->(((real->num)->A)#((real->num)->A)->bool)) ((TT:idx->A) y)`;
                 `Aset:idx->bool`; `x:idx->idx`] RH_TENSOR_RATE_COPY_MASK_MANY) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; BIJ; INJ; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. if !kk:idx. kk IN (Ib:idx->bool) ==> ixapp Ib (ixsnd z) kk = (x:idx->idx) (ixfst z)
         then (sg:A->(((real->num)->A)#((real->num)->A)->bool)) ((TT:idx->A) (ixfst z))
         else ring_0 (l:(((real->num)->A)#((real->num)->A)->bool) ring)) =
    (\z. sg ((U:idx->A) z))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  REWRITE_TAC[rh_tensor_rate_copy_lot] THEN
  MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `P:flex_price`;
                 `l:(((real->num)->A)#((real->num)->A)->bool) ring`;
                 `sg:A->(((real->num)->A)#((real->num)->A)->bool)`;
                 `q:(S)layout#(idx->(((real->num)->A)#((real->num)->A)->bool))->real`]
         RH_SPECTRAL_PRICE_REVEAL_COST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ixsum (Ia:idx->bool) (Ib:idx->bool) = {})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(Ia:idx->bool = {})` THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; TR_BASIC_IN_IXSUM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_SPECTRAL_PRICE_REVEAL_WIDTH; TR_BASIC_FINITE_IXSUM;
               RH_SPECTRAL_PRICE_REVEAL_IMAGE_IXCASE;
               RH_SPECTRAL_PRICE_REVEAL_BIJ_IMAGE; TR_TENSOR_BITS_EQ] THEN
  UNDISCH_TAC `~((P:flex_price) M U = NONE)` THEN
  UNDISCH_TAC `~((P:flex_price) L TT = NONE)` THEN
  REWRITE_TAC[rh_flex_price_real] THEN
  SPEC_TAC(`(P:flex_price) M U`,`pu:real option`) THEN
  SPEC_TAC(`(P:flex_price) L TT`,`pv:real option`) THEN
  MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[] THEN X_GEN_TAC `v0:real` THEN
  MATCH_MP_TAC option_INDUCT THEN ASM_SMT_TAC[rh_bot_unbot; RH_BOT_ADD; RH_BOT_LE;
    RH_SPECTRAL_PRICE_REVEAL_DIV_LEMMA; LOG_POS_LT]);;
