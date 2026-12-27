(* ========================================================================= *)
(* Wires. The price of a diagonal tensor on a wire between two sites is a    *)
(* soft maximum at the scale of their distance (BEAL_CONE_PROOF_DIAG); a leg *)
(* whose generators are multiples of observations of another leg is sent     *)
(* along the wire at that price (BEAL_CONE_PROOF_SEND; from it the           *)
(* discounted inclusion of legs BEAL_CONE_PROOF_LEG_DISCOUNT, the weighted   *)
(* wire cost from a controlling tap BEAL_CONE_PROOF_WIRE, moving a tap       *)
(* BEAL_CONE_PROOF_FRAME_TAP). The file has no definition.                   *)
(*                                                                           *)
(* BEAL_CONE_PROOF_LEG_DISCOUNT, _WIRE are the proofs of the laws            *)
(* BEAL_CONE_COSTS_LEG_DISCOUNT, _WIRE of Beal/beal_cone.ml. Each is stated  *)
(* in exactly the form of the law (same variables, same hypotheses in the    *)
(* same order, same conclusion), so that the law is proved there by          *)
(* MATCH_ACCEPT_TAC. This file does not need Beal/beal_cone.ml and uses no   *)
(* cost law.                                                                 *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone.ml, Beal/beal_cone_at_site.ml).          *)
(* - The index set of a generating family is a finite set J. Where the       *)
(*   family is placed at a site (beal_cone_fam_atom a J g in                 *)
(*   BEAL_CONE_PROOF_SIM_AT_SITE) or is the format of a layout               *)
(*   (tr_tensor_layout_wire a p J in BEAL_CONE_PROOF_DIAG), J is a set of    *)
(*   idx; in BEAL_CONE_PROOF_SOFT_REAL, _SEND and in the two laws it is a    *)
(*   set of ANY type C (the proofs move the family to idx:                   *)
(*   BEAL_CONE_LEG_GEN_REINDEX, TR_TENSOR_ENUM_LEMMA).                       *)
(* - The soft maximum is rh_soft J w c; the logarithm with a bottom element  *)
(*   is rh_log_bot; a real among the reals with a bottom element is SOME r,  *)
(*   their order rh_bot_le; the wire between a and p is                      *)
(*   tr_tensor_layout_wire a p J, and the diagonal tensor of d is            *)
(*   \v. if ixfst v = ixsnd v then d (ixfst v) else ring_0 ...               *)
(* - That g i is an observable of the leg M is g i IN M; the multiple of f   *)
(*   by u is \x. ring_mul .. u (f x); that d i is not zero is                *)
(*   ~(d i = ring_0 ..), with the values of d in the carrier.                *)
(* - The logarithm is lib_rlog (in BEAL_CONE_PROOF_WIRE the sum of           *)
(*   exponentials is 0 for an empty index set, and lib_rlog(&0) = &0); the   *)
(*   distance is dist(a,p).                                                  *)
(* - BEAL_CONE_PROOF_FRAME_TAP: the alphabet of the values of v is a finite  *)
(*   nonempty set Y of any type B with v x IN Y for x in X; its size is      *)
(*   CARD Y. (For a larger set Y the bound is weaker.)                       *)
(* - BEAL_CONE_PROOF_SEND: the typing of d (values in the carrier on J) is   *)
(*   explicit.                                                               *)
(* - No hypothesis excludes a = p in BEAL_CONE_PROOF_DIAG, _SEND,            *)
(*   _FRAME_TAP, or J empty in _SIM_AT_SITE, _DIAG, _SEND, _WIRE;            *)
(*   _SIM_AT_SITE, _SEND, _LEG_DISCOUNT have no finiteness of X.             *)
(* The proofs. BEAL_CONE_PROOF_DIAG: the diagonal tensor is the sum of the   *)
(* multiples d i of the delta tensors at (i,i), a block family for the sites *)
(* {a,p}, so RH_PRICE_DIRECT applies, with RH_FLEX_PRICE_VAL_SMUL,           *)
(* _VAL_DELTA and TR_TENSOR_FLAT_CAP_WIDTH_PAIR                              *)
(* (Tensor/tr_tensor_flat_geometry.ml); compare RH_PRICE_VAL_WIRE_SOFT       *)
(* (Tensor/rh_price_sum.ml). BEAL_CONE_PROOF_SOFT_REAL unfolds rh_soft.      *)
(* BEAL_CONE_PROOF_SEND: BEAL_CONE_PROOF_FRAME_CONTRACT with the atom        *)
(* families at p and a and the diagonal tensor; an index set of any type is  *)
(* first enumerated by a finite set of idx (TR_TENSOR_ENUM_LEMMA,            *)
(* BEAL_CONE_LEG_GEN_REINDEX, RH_SOFT_EQUIV). BEAL_CONE_PROOF_LEG_DISCOUNT,  *)
(* _WIRE, _FRAME_TAP: BEAL_CONE_PROOF_SEND with the multipliers inv u, a     *)
(* preimage d i of exp(--(s i)) under the absolute value                     *)
(* (BEAL_CONE_PM_ONTO), and 1 (then RH_SOFT_CONST for _FRAME_TAP).           *)
(* Lemma: BEAL_CONE_WIRE_AV (the ring of a price model is a field with an    *)
(* absolute value that is 1 at 1).                                           *)
(* Inputs: Beal/beal_cone_frame.ml (BEAL_CONE_PROOF_FRAME_CONTRACT; through  *)
(* it Beal/beal_cone_ordinary.ml, Beal/beal_cone_price.ml,                   *)
(* Beal/beal_cone_at_site.ml);                                               *)
(* Tensor/rh_price_basic.ml, Tensor/rh_price_soft.ml,                        *)
(* Tensor/tr_tensor_flat_geometry.ml through Beal/beal_prelude.ml.           *)
(* Used in Beal/beal_cone_mix.ml (BEAL_CONE_PROOF_FRAME_TAP).                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_frame.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_CONE_PROOF_SIM_AT_SITE = prove
 (`!(L:beal_pm) X M J g a.
        beal_cone_price_model L /\ beal_cone_leg L X M /\
        FINITE J /\ (!i. i IN J ==> g i IN M)
        ==> beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L) X
              (beal_cone_body_out L X (beal_cone_leg_at_site L X M a))
              (beal_cone_fam_atom a J g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_ATSITE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `J0:idx->bool`
   (X_CHOOSE_THEN `f0:idx->idx->A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL BEAL_CONE_LEG_AT_SITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_BODY_OUT_GEN) THEN
  MATCH_MP_TAC BEAL_CONE_FAM_SIM_TRANS THEN
  EXISTS_TAC `beal_cone_fam_atom (a:real^2) J0 (f0:idx->idx->A)` THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_GENS_FAM; BEAL_CONE_BODY_GENS_SIM;
    BEAL_CONE_LEG_GEN_AT_SITE; BEAL_CONE_LEG_GEN_SIM]);;

(* The price of a diagonal tensor on a wire *)
let BEAL_CONE_PROOF_DIAG = prove
 (`!(L:beal_pm) J a p d.
        beal_cone_price_model L /\ FINITE J /\
        (!i. i IN J ==> d i IN ring_carrier (beal_cone_pm_ring L))
        ==> beal_cone_pm_price L (tr_tensor_layout_wire a p J)
              (\v. if ixfst v = ixsnd v then d (ixfst v)
                   else ring_0 (beal_cone_pm_ring L)) =
            rh_soft J (dist(a,p))
              (\i. rh_log_bot (beal_cone_pm_av L (d i)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_ORDINARY_FLEX) THEN
  MP_TAC(ISPECL [`a:real^2`; `p:real^2`; `J:idx->bool`]
    TR_TENSOR_LAYOUT_REL_WIRE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `beal_cone_pm_price (L:beal_pm) (tr_tensor_layout_wire a p J)
      (\x. ring_sum (beal_cone_pm_ring L) J
             (\i. ring_mul (beal_cone_pm_ring L) ((d:idx->A) i)
                    (if x = ixpair i i then ring_1 (beal_cone_pm_ring L)
                     else ring_0 (beal_cone_pm_ring L))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
    MAP_EVERY EXISTS_TAC
     [`beal_cone_pm_ring (L:beal_pm)`; `beal_cone_pm_av (L:beal_pm)`] THEN
    ASM_REWRITE_TAC[RING_SUM; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
    MAP_EVERY X_GEN_TAC [`u:idx`; `w:idx`] THEN STRIP_TAC THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      TRANS_TAC EQ_TRANS
       `ring_sum (beal_cone_pm_ring (L:beal_pm)) J
          (\i:idx. if i = u then (d:idx->A) u
                   else ring_0 (beal_cone_pm_ring L))` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO];
        ASM_SIMP_TAC[RING_SUM_DELTA]];
      ASM_SMT_TAC[RING_SUM_EQ_0; RING_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_cone_pm_ring (L:beal_pm)`; `tr_tensor_flat_width`;
    `beal_cone_pm_av (L:beal_pm)`; `beal_cone_pm_price (L:beal_pm)`;
    `J:idx->bool`; `{a:real^2,p}`; `tr_tensor_layout_wire (a:real^2) p J`;
    `\(i:idx) (x:idx). ring_mul (beal_cone_pm_ring (L:beal_pm)) ((d:idx->A) i)
            (if x = ixpair i i then ring_1 (beal_cone_pm_ring L)
             else ring_0 (beal_cone_pm_ring L))`]
   RH_PRICE_DIRECT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[tr_tensor_layout_wire; TR_TENSOR_LAYOUT_SUPP_PROD;
        TR_TENSOR_LAYOUT_SUPP_ATOM];
      ASM_SIMP_TAC[RING_MUL; TR_TENSOR_LAYOUT_COND_01];
      ASM_SMT_TAC[RING_MUL_RZERO; rh_is_block]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_TENSOR_FLAT_CAP_WIDTH_PAIR] THEN
  MATCH_MP_TAC RH_SOFT_CONGR THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`beal_cone_pm_ring (L:beal_pm)`; `beal_cone_pm_av (L:beal_pm)`;
    `beal_cone_pm_price (L:beal_pm)`; `tr_tensor_layout_wire (a:real^2) p J`;
    `(d:idx->A) i`;
    `\x:idx. if x = ixpair i i then ring_1 (beal_cone_pm_ring (L:beal_pm))
             else ring_0 (beal_cone_pm_ring L)`]
   RH_FLEX_PRICE_VAL_SMUL) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_COND_01; RH_FLEX_PRICE_VAL_DELTA;
    TR_BASIC_IXPAIR_IN_IXPROD; RH_BOT_ADD_LID]);;

let BEAL_CONE_PROOF_SOFT_REAL = prove
 (`!(J:C->bool) D s.
        FINITE J /\ ~(J = {}) /\ ~(D = &0)
        ==> rh_soft J D (\i. SOME(s i)) =
            SOME(D * lib_rlog(sum J (\i. exp(s i / D))))`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_ARITH `x / y:real = inv y * x`; rh_soft; rh_scale_bot;
    rh_exp_bot] THEN
  ASM_SMT_TAC[SUM_POS_LT_ALL; REAL_EXP_POS_LT; RH_LOG_BOT_POS; rh_scale_bot;
    LIB_RLOG_POS]);;

(* Simulate leg M at p if its generators are multiples of observables of     *)
(* leg N; pay just the wire cost                                             *)
let BEAL_CONE_PROOF_SEND = prove
 (`!(L:beal_pm) X M N (J:C->bool) f g d a p r.
        beal_cone_price_model L /\
        beal_cone_leg L X M /\ beal_cone_leg L X N /\ FINITE J /\
        beal_cone_leg_gen L X M J f /\
        (!i. i IN J ==> d i IN ring_carrier (beal_cone_pm_ring L)) /\
        (!i. i IN J ==> g i IN N) /\
        (!i x. i IN J /\ x IN X
               ==> f i x = ring_mul (beal_cone_pm_ring L) (g i x) (d i)) /\
        rh_bot_le
          (rh_soft J (dist(a,p)) (\i. rh_log_bot (beal_cone_pm_av L (d i))))
          (SOME r)
        ==> beal_cone_body_frame_le L X
              (beal_cone_leg_at_site L X M p) (beal_cone_leg_at_site L X N a)
              r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `J:C->bool` TR_TENSOR_ENUM_LEMMA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:idx->C`) THEN
  ABBREV_TAC `J' = ixnums (CARD (J:C->bool))` THEN
  SUBGOAL_THEN `FINITE (J':idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J'" THEN REWRITE_TAC[TR_BASIC_FINITE_IXNUMS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j. j IN J' ==> (e:idx->C) j IN J) /\
    (!i. i IN J ==> ?j. j IN J' /\ e j = i)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BIJ; SURJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(j:idx) x. j IN J' /\ x IN X
                ==> (g:C->idx->A) ((e:idx->C) j) x IN
                    ring_carrier (beal_cone_pm_ring (L:beal_pm))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG_TYPED];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_PROOF_FRAME_CONTRACT THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cone_fam_atom (p:real^2) J' (\j. (f:C->idx->A) ((e:idx->C) j))`;
    `beal_cone_fam_atom (a:real^2) J' (\j. (g:C->idx->A) ((e:idx->C) j))`;
    `\v. if ixfst v = ixsnd v then (d:C->A) ((e:idx->C) (ixfst v))
         else ring_0 (beal_cone_pm_ring (L:beal_pm))`] THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_AT_SITE] THEN
  SUBGOAL_THEN
   `(!h:idx->idx->A. beal_cone_fam_idx (beal_cone_fam_atom (a:real^2) J' h) = J') /\
    (!h:idx->idx->A. beal_cone_fam_idx (beal_cone_fam_atom (p:real^2) J' h) = J')`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_cone_fam_idx; beal_cone_fam_atom; TR_TENSOR_LAYOUT_REL_ATOM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[beal_cone_fam; beal_cone_fam_atom; beal_cone_fam_coeff];
    ASM_SMT_TAC[BEAL_CONE_LEG_GEN_AT_SITE; BEAL_CONE_LEG_GEN_REINDEX];
    MATCH_MP_TAC BEAL_CONE_PROOF_SIM_AT_SITE THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[TR_BASIC_IXPAIR; RING_0];
    REWRITE_TAC[beal_cone_fam_atom; beal_cone_fam_coeff; TR_BASIC_IXPAIR] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (beal_cone_pm_ring (L:beal_pm)) J'
        (\i:idx. if i = j
                 then ring_mul (beal_cone_pm_ring L)
                        ((g:C->idx->A) ((e:idx->C) j) x) ((d:C->A) (e j))
                 else ring_0 (beal_cone_pm_ring L))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL];
      ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RZERO]];
    REWRITE_TAC[beal_cone_fam_atom; beal_cone_fam_lay;
                GSYM tr_tensor_layout_wire] THEN
    MP_TAC(ISPECL
     [`L:beal_pm`; `J':idx->bool`; `a:real^2`; `p:real^2`;
      `\j. (d:C->A) ((e:idx->C) j)`] BEAL_CONE_PROOF_DIAG) THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RH_SOFT_EQUIV]]);;

(* The ring of a price model is a field with an absolute value that is 1     *)
(* at 1.                                                                     *)
let BEAL_CONE_WIRE_AV = prove
 (`!L:beal_pm.
        beal_cone_price_model L
        ==> field (beal_cone_pm_ring L) /\
            absolute_value (beal_cone_pm_ring L) (beal_cone_pm_av L) /\
            beal_cone_pm_av L (ring_1 (beal_cone_pm_ring L)) = &1`,
  SIMP_TAC[BEAL_CONE_SLIDE_AV]);;

(* Discounted inclusion of legs (the law BEAL_CONE_COSTS_LEG_DISCOUNT)       *)
let BEAL_CONE_PROOF_LEG_DISCOUNT = prove
 (`!(L:beal_pm) X M N a u.
        beal_cone_price_model L /\
        beal_cone_leg L X M /\ beal_cone_leg L X N /\
        u IN ring_carrier (beal_cone_pm_ring L) /\
        ~(u = ring_0 (beal_cone_pm_ring L)) /\
        (!f. f IN M ==> (\x. ring_mul (beal_cone_pm_ring L) u (f x)) IN N)
        ==> beal_cone_body_frame_le L X
              (beal_cone_leg_at_site L X M a) (beal_cone_leg_at_site L X N a)
              (--(lib_rlog(beal_cone_pm_av L u)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_LEG_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (X_CHOOSE_THEN `f:num->idx->A` ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_WIRE_AV) THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `M:beal_leg`; `N:beal_leg`;
    `{i:num | i < n}`; `f:num->idx->A`;
    `\(i:num) (x:idx). ring_mul (beal_cone_pm_ring (L:beal_pm)) u
                         ((f:num->idx->A) i x)`;
    `\i:num. ring_inv (beal_cone_pm_ring (L:beal_pm)) u`;
    `a:real^2`; `a:real^2`; `--(lib_rlog(beal_cone_pm_av (L:beal_pm) u))`]
   BEAL_CONE_PROOF_SEND) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_INV; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_GEN_MEM];
    ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG_TYPED; FIELD_MUL_RINV; RING_INV;
      RING_MUL_LID; RING_MUL_AC; BEAL_CONE_LEG_GEN_MEM];
    SIMP_TAC[DIST_REFL; RH_SOFT_ZERO; RH_PRICE_DEFS_SUP_LE_LEMMA;
      FINITE_NUMSEG_LT] THEN
    ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT; ABSOLUTE_VALUE_INV; RH_LOG_BOT_POS;
      REAL_LT_INV_EQ; LOG_INV; LIB_RLOG_POS; RH_BOT_LE]]);;

(* Send a leg from its controlling tap; weighted wire cost (the law          *)
(* BEAL_CONE_COSTS_WIRE)                                                     *)
let BEAL_CONE_PROOF_WIRE = prove
 (`!(L:beal_pm) X (J:C->bool) M f (v:idx->B) s a p.
        beal_cone_price_model L /\ FINITE X /\ FINITE J /\
        beal_cone_leg L X M /\ beal_cone_leg_gen L X M J f /\
        (!x x' i. x IN X /\ x' IN X /\ v x = v x' /\ i IN J
                  ==> f i x = f i x') /\
        (!i x. i IN J /\ x IN X
               ==> beal_cone_pm_av L (f i x) <= exp(--(s i))) /\
        ~(a = p)
        ==> beal_cone_body_frame_le L X
              (beal_cone_body_add L X (beal_cone_body_tap L X a v)
                                      (beal_cone_leg_at_site L X M p))
              (beal_cone_body_tap L X a v)
              (dist(a,p) *
               lib_rlog(sum J (\i. exp(--(s i) / dist(a,p)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_WIRE_AV) THEN
  SUBGOAL_THEN
   `?d:C->A. !i. d i IN ring_carrier (beal_cone_pm_ring (L:beal_pm)) /\
                 beal_cone_pm_av L (d i) = exp(--(s i))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `i:C` THEN
    MATCH_MP_TAC BEAL_CONE_PM_ONTO THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i:C. ~((d:C->A) i = ring_0 (beal_cone_pm_ring (L:beal_pm)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_EQ_0; REAL_EXP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(i:C) x. i IN J /\ x IN X
              ==> (f:C->idx->A) i x IN
                  ring_carrier (beal_cone_pm_ring (L:beal_pm))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_SPANS_LEG_TYPED; BEAL_CONE_LEG_GEN_MEM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_CONE_LEG_TAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_cone_body_frame_le (L:beal_pm) X
      (beal_cone_leg_at_site L X M p)
      (beal_cone_leg_at_site L X (beal_cone_leg_tap L X (v:idx->B)) a)
      (dist(a,p) * lib_rlog(sum (J:C->bool) (\i. exp(--(s i) / dist(a,p)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_PROOF_SEND THEN MAP_EVERY EXISTS_TAC [`J:C->bool`;
      `f:C->idx->A`; `\(i:C) (x:idx). ring_mul (beal_cone_pm_ring (L:beal_pm))
      ((f:C->idx->A) i x) (ring_inv (beal_cone_pm_ring L) ((d:C->A) i))`;
      `d:C->A`] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:C` THEN DISCH_TAC THEN
      REWRITE_TAC[BEAL_CONE_LEG_MEM_TAP; BEAL_CONE_PM_MEM_INT] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RING_MUL; RING_INV; ABSOLUTE_VALUE_MUL;
                     ABSOLUTE_VALUE_INV] THEN
        ASM_SMT_TAC[real_div; REAL_LE_LDIV_EQ; REAL_EXP_POS_LT];
        ASM_SMT_TAC[]];
      ASM_SMT_TAC[FIELD_MUL_LINV; RING_INV; RING_MUL_RID; RING_MUL_ASSOC];
      SIMP_TAC[RH_LOG_BOT_POS; REAL_EXP_POS_LT; LOG_EXP] THEN
      ASM_CASES_TAC `J:C->bool = {}` THENL
       [ASM_REWRITE_TAC[RH_SOFT_EMPTY; RH_BOT_LE]; ALL_TAC] THEN
      ASM_SIMP_TAC[BEAL_CONE_PROOF_SOFT_REAL; DIST_EQ_0; RH_BOT_LE; REAL_LE_REFL]];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_FRAME_LE_ADD_LEFT; BEAL_CONE_LEG_AT_SITE;
    BEAL_CONE_LEG_TAP_AT_SITE; BEAL_CONE_BODY_TAP_ADD_SELF]);;

(* Moving a tap costs at most the distance times the log of the size of the  *)
(* alphabet                                                                  *)
let BEAL_CONE_PROOF_FRAME_TAP = prove
 (`!(L:beal_pm) X (Y:B->bool) v a p.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\ ~(Y = {}) /\
        (!x. x IN X ==> v x IN Y)
        ==> beal_cone_body_frame_le L X
              (beal_cone_body_tap L X p v) (beal_cone_body_tap L X a v)
              (dist(a,p) * lib_rlog(&(CARD Y)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_WIRE_AV) THEN
  ASM_SIMP_TAC[GSYM BEAL_CONE_LEG_TAP_AT_SITE] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `beal_cone_leg_tap (L:beal_pm) X (v:idx->B)`;
    `beal_cone_leg_tap (L:beal_pm) X (v:idx->B)`; `Y:B->bool`;
    `\(b:B) (x:idx). if (v:idx->B) x = b
                     then ring_1 (beal_cone_pm_ring (L:beal_pm))
                     else ring_0 (beal_cone_pm_ring L)`;
    `\(b:B) (x:idx). if (v:idx->B) x = b
                     then ring_1 (beal_cone_pm_ring (L:beal_pm))
                     else ring_0 (beal_cone_pm_ring L)`;
    `\b:B. ring_1 (beal_cone_pm_ring (L:beal_pm))`;
    `a:real^2`; `p:real^2`; `dist(a:real^2,p) * lib_rlog(&(CARD (Y:B->bool)))`]
   BEAL_CONE_PROOF_SEND) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[BEAL_CONE_LEG_TAP; RING_1; BEAL_CONE_LEG_TAP_IND] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_LEG_GEN_TAP; SUBSET; FORALL_IN_IMAGE];
    ASM_SMT_TAC[RING_MUL_RID; TR_TENSOR_LAYOUT_COND_01];
    ASM_SIMP_TAC[RH_LOG_BOT_POS; REAL_LT_01; LOG_1; RH_SOFT_CONST;
                 RH_BOT_ADD; RH_PRICE_SUM_RLOG_CARD_LEMMA; RH_BOT_LE] THEN
    REAL_ARITH_TAC]);;

type_invention_error := false;;
