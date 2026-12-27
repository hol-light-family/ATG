(* ========================================================================= *)
(* Ordinary prices are convex along slides. The three bodies of a slide have *)
(* generating families on one layout of pairs of sites, with the sites       *)
(* interpolating and with diagonal penalties whose logarithms interpolate to *)
(* zero; the joint convexity of the plane price with diagonal penalties      *)
(* (BEAL_CONE_PM_DIAG of Beal/beal_gauss_diagonal.ml) then gives the         *)
(* inequality.                                                               *)
(*                                                                           *)
(*   beal_cone_proof_mix t             the interpolated site of a pair of    *)
(*                                     sites                                 *)
(*   BEAL_CONE_PROOF_SLIDE_WITNESS     the generating families of the three  *)
(*                                     bodies of a slide                     *)
(*   BEAL_CONE_PROOF_SLIDE_ORD         the convexity of the ordinary price   *)
(* BEAL_CONE_PROOF_SLIDE_ORD is the proof of the law                         *)
(* BEAL_CONE_COSTS_ORD_SLIDE of Beal/beal_cone.ml. It is stated in the form  *)
(* of the law with fewer hypotheses: the law has in addition ~(X = {}) and   *)
(* the separation of the three bodies. The law follows by MATCH_MP_TAC of    *)
(* this theorem and ASM_REWRITE_TAC[]. The stronger form is needed below     *)
(* Beal/beal_cone.ml (Beal/beal_cone_mix.ml, Beal/beal_cone_limit.ml apply   *)
(* it to bodies not known to be separated). This file does not need          *)
(* Beal/beal_cone.ml and uses no cost law.                                   *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone_price.ml, Beal/beal_gauss_diagonal.ml).  *)
(* - BEAL_CONE_PROOF_SLIDE_WITNESS: the existential is over                  *)
(*   D:(real^2#real^2)layout (a layout carries its finite format); the       *)
(*   family of the first body is the pair (tr_tensor_layout_map D FST,u0)    *)
(*   with u0:idx->idx->A (assignment, then index); that the penalty d is     *)
(*   pure on D is tr_tensor_layout_pure (beal_cone_pm_ring L) D d (it        *)
(*   contains the typing of d on the format); that it does not vanish is     *)
(*   ~(d i = ring_0 ..) for i in the format; the equations between the       *)
(*   coefficients are required for assignments in X and indices in the       *)
(*   format.                                                                 *)
(* - The logarithm is lib_rlog, as in the rule BEAL_CONE_BODY_SLIDE_LEG (the *)
(*   arguments are positive here: LIB_RLOG_POS gives log, the form of        *)
(*   BEAL_CONE_PM_DIAG).                                                     *)
(* - BEAL_CONE_PROOF_SLIDE_WITNESS has no finiteness of X;                   *)
(*   beal_cone_price_model L is a hypothesis.                                *)
(* The proofs. BEAL_CONE_PROOF_SLIDE_WITNESS is an induction on the          *)
(* derivation of the slide (BEAL_CONE_BODY_SLIDE_INDUCT) with                *)
(* TR_TENSOR_LAYOUT_MAP_COMP, _MAP_ID, _MAP_PROD, _MAP_ATOM, _PURE_CONST,    *)
(* _PURE_TMUL, _PURE_MAP, _AT_PURE (Tensor/tr_tensor_layout_basic.ml,        *)
(* Tensor/tr_tensor_layout_restrictions.ml) and BEAL_CONE_BODY_GEN_ADD,      *)
(* _GEN_COMAP, _GEN_MAP, BEAL_CONE_LEG_GEN_AT_SITE. The conclusion is the    *)
(* predicate beal_cone_slide_wit; the five cases of the induction are the    *)
(* lemmas BEAL_CONE_SLIDE_WIT_REFL, _ADD, _COMAP, _SHIFT, _LEG, and the      *)
(* induction carries the slide itself along, so that the three bodies are    *)
(* bodies (BEAL_CONE_BODY_SLIDE_BODY) where BEAL_CONE_BODY_GEN_ADD,          *)
(* _GEN_COMAP, _GEN_MAP ask it. BEAL_CONE_PROOF_SLIDE_ORD:                   *)
(* BEAL_CONE_PROOF_ORD_EQ three times, the totals of the two outer families  *)
(* are the total of the middle one times the penalties on the format         *)
(* (RING_SUM_RMUL; the price sees the tensor on the format only), then       *)
(* BEAL_CONE_PM_DIAG with lib_rlog = log at the positive absolute values.    *)
(* Lemmas: BEAL_CONE_SLIDE_FLEX (the price of a price model is a flexible    *)
(* price), _REAL_CONGR (the real price depends on the tensor on the format   *)
(* only), _MAP_MAP (two changes of sites as a rewrite), _MUL4, _DIV_LEMMA    *)
(* (ring identities), _GEN_TYPED, _WIT_REFL .. _WIT_LEG. BEAL_CONE_SLIDE_AV  *)
(* (a price model is a field with an absolute value, av 1 = 1) stands in     *)
(* Beal/beal_cone_price_model.ml.                                            *)
(* Inputs: Beal/beal_cone_ordinary.ml (BEAL_CONE_PROOF_ORD_EQ; through it    *)
(* Beal/beal_cone_price.ml: beal_cone_body_slide);                           *)
(* Beal/beal_gauss_diagonal.ml (BEAL_CONE_PM_DIAG);                          *)
(* Tensor/tr_tensor_layout_restrictions.ml through Beal/beal_prelude.ml.     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_ordinary.ml";;
needs "Beal/beal_gauss_diagonal.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The interpolated site of a pair of sites                                  *)
let beal_cone_proof_mix = new_definition
 `beal_cone_proof_mix (t:real) =
    \a:real^2#real^2. (&1 - t) % FST a + t % SND a`;;

(* ------------------------------------------------------------------------- *)
(* Lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The conclusion of BEAL_CONE_PROOF_SLIDE_WITNESS as a predicate (the       *)
(* induction hypothesis of the proof)                                        *)
let beal_cone_slide_wit = new_definition
 `beal_cone_slide_wit (L:beal_pm) (t:real) (X:idx->bool)
                      (b0:beal_body) (b1:beal_body) (bm:beal_body) <=>
    ?(D:(real^2#real^2)layout) u0 u1 um d0 d1.
        beal_cone_body_gen L X b0 (tr_tensor_layout_map D FST,u0) /\
        beal_cone_body_gen L X b1 (tr_tensor_layout_map D SND,u1) /\
        beal_cone_body_gen L X bm
          (tr_tensor_layout_map D (beal_cone_proof_mix t),um) /\
        (!x i. x IN X /\ i IN tr_tensor_layout_fmt D
               ==> u0 x i = ring_mul (beal_cone_pm_ring L) (um x i) (d0 i)) /\
        (!x i. x IN X /\ i IN tr_tensor_layout_fmt D
               ==> u1 x i = ring_mul (beal_cone_pm_ring L) (um x i) (d1 i)) /\
        tr_tensor_layout_pure (beal_cone_pm_ring L) D d0 /\
        tr_tensor_layout_pure (beal_cone_pm_ring L) D d1 /\
        (!i. i IN tr_tensor_layout_fmt D
             ==> ~(d0 i = ring_0 (beal_cone_pm_ring L))) /\
        (!i. i IN tr_tensor_layout_fmt D
             ==> ~(d1 i = ring_0 (beal_cone_pm_ring L))) /\
        (!i. i IN tr_tensor_layout_fmt D
             ==> (&1 - t) * lib_rlog(beal_cone_pm_av L (d0 i)) +
                 t * lib_rlog(beal_cone_pm_av L (d1 i)) = &0)`;;

(* The price is a flexible price (the form the price lemmas of Tensor/ ask) *)
let BEAL_CONE_SLIDE_FLEX = prove
 (`!L:beal_pm.
        beal_cone_price_model L
        ==> rh_flex_price (beal_cone_pm_ring L) (beal_cone_pm_av L)
                          (beal_cone_pm_price L)`,
  SIMP_TAC[BEAL_CONE_ORDINARY_FLEX]);;

(* The real price depends on the tensor on the format only *)
let BEAL_CONE_SLIDE_REAL_CONGR = prove
 (`!(L:beal_pm) D TT U.
        beal_cone_price_model L /\
        (!x. x IN tr_tensor_layout_fmt D
             ==> TT x IN ring_carrier (beal_cone_pm_ring L)) /\
        (!x. x IN tr_tensor_layout_fmt D ==> U x = TT x)
        ==> rh_flex_price_real (beal_cone_pm_price L) D U =
            rh_flex_price_real (beal_cone_pm_price L) D TT`,
  ASM_SMT_TAC[rh_flex_price_real; RH_FLEX_PRICE_CONGR; BEAL_CONE_SLIDE_FLEX]);;

(* Two changes of sites in succession (by TR_TENSOR_LAYOUT_MAP_COMP)         *)
let BEAL_CONE_SLIDE_MAP_MAP = prove
 (`!(D:(S)layout) (f:S->U) (g:U->V).
        tr_tensor_layout_map (tr_tensor_layout_map D f) g =
        tr_tensor_layout_map D (\s. g (f s))`,
  REWRITE_TAC[TR_TENSOR_LAYOUT_MAP_COMP]);;

let BEAL_CONE_SLIDE_MUL4 = prove
 (`!(r:A ring) a b c d.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_mul r (ring_mul r a b) (ring_mul r c d) =
            ring_mul r (ring_mul r a c) (ring_mul r b d)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let BEAL_CONE_SLIDE_DIV_LEMMA = prove
 (`!(r:A ring) c f m.
        field r /\ c IN ring_carrier r /\ f IN ring_carrier r /\
        m IN ring_carrier r /\ ~(m = ring_0 r)
        ==> ring_mul r c f = ring_mul r (ring_mul r m f) (ring_div r c m)`,
  FIELD_TAC);;

(* The coefficients of a generating family on a layout D with changed sites  *)
(* are in the field on the format of D                                       *)
let BEAL_CONE_SLIDE_GEN_TYPED = prove
 (`!(L:beal_pm) X b (D:(S)layout) (f:S->real^2) u.
        beal_cone_body_gen L X b (tr_tensor_layout_map D f,u)
        ==> !x i. x IN X /\ i IN tr_tensor_layout_fmt D
                  ==> u x i IN ring_carrier (beal_cone_pm_ring L)`,
  ASM_SMT_TAC[BEAL_CONE_BODY_GENS_FAM; beal_cone_fam; beal_cone_fam_idx;
    beal_cone_fam_coeff; TR_TENSOR_LAYOUT_REL_MAP]);;

(* The five cases of the induction of BEAL_CONE_PROOF_SLIDE_WITNESS (the     *)
(* rules BEAL_CONE_BODY_SLIDE_REFL, _ADD, _COMAP, _SHIFT, _LEG)              *)
let BEAL_CONE_SLIDE_WIT_REFL = prove
 (`!(L:beal_pm) t X b.
        beal_cone_price_model L /\ beal_cone_body L X b
        ==> beal_cone_slide_wit L t X b b b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_slide_wit] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_SLIDE_AV) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_BODY_OUT_GEN) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CONE_BODY_GENS_FAM) THEN
  REWRITE_TAC[beal_cone_fam; beal_cone_fam_idx; beal_cone_fam_coeff] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_map
       (beal_cone_fam_lay (beal_cone_body_out (L:beal_pm) X b))
       (\a:real^2. (a,a))`;
    `beal_cone_fam_coeff (beal_cone_body_out (L:beal_pm) X b)`;
    `beal_cone_fam_coeff (beal_cone_body_out (L:beal_pm) X b)`;
    `beal_cone_fam_coeff (beal_cone_body_out (L:beal_pm) X b)`;
    `\i:idx. ring_1 (beal_cone_pm_ring (L:beal_pm))`;
    `\i:idx. ring_1 (beal_cone_pm_ring (L:beal_pm))`] THEN
  ASM_SIMP_TAC[BEAL_CONE_SLIDE_MAP_MAP; beal_cone_proof_mix;
    VECTOR_ARITH `(&1 - t) % (s:real^2) + t % s = s`; TR_TENSOR_LAYOUT_MAP_ID;
    TR_TENSOR_LAYOUT_REL_MAP; beal_cone_fam_lay; beal_cone_fam_coeff;
    RING_MUL_RID; TR_TENSOR_LAYOUT_PURE_CONST; RING_1; lib_rlog; REAL_OF_NUM_EQ;
    ARITH; REAL_ABS_NUM; LOG_1] THEN
  REAL_ARITH_TAC);;

let BEAL_CONE_SLIDE_WIT_ADD = prove
 (`!(L:beal_pm) t X b c e b' c' e'.
        beal_cone_price_model L /\
        beal_cone_body L X b /\ beal_cone_body L X c /\
        beal_cone_body L X e /\
        beal_cone_body L X b' /\ beal_cone_body L X c' /\
        beal_cone_body L X e' /\
        beal_cone_slide_wit L t X b c e /\
        beal_cone_slide_wit L t X b' c' e'
        ==> beal_cone_slide_wit L t X (beal_cone_body_add L X b b')
              (beal_cone_body_add L X c c') (beal_cone_body_add L X e e')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_slide_wit] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_SLIDE_AV) THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_prod (D:(real^2#real^2)layout) D'`;
    `\x:idx. tr_tensor_tmul (beal_cone_pm_ring (L:beal_pm)) (u0 x) (u0' x)`;
    `\x:idx. tr_tensor_tmul (beal_cone_pm_ring (L:beal_pm)) (u1 x) (u1' x)`;
    `\x:idx. tr_tensor_tmul (beal_cone_pm_ring (L:beal_pm)) (um x) (um' x)`;
    `tr_tensor_tmul (beal_cone_pm_ring (L:beal_pm)) d0 d0'`;
    `tr_tensor_tmul (beal_cone_pm_ring (L:beal_pm)) d1 d1'`] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_MAP_PROD; tr_tensor_tmul;
    REWRITE_RULE [FORALL_PAIR_THM; beal_cone_fam_tmul; beal_cone_fam_lay;
    beal_cone_fam_coeff] (ISPEC `L:beal_pm` BEAL_CONE_BODY_GEN_ADD)] THEN
  ASM_SIMP_TAC[GSYM tr_tensor_tmul; TR_TENSOR_LAYOUT_PURE_TMUL] THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD;
              TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
              IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  SUBGOAL_THEN
   `(!x i. x IN X /\ i IN tr_tensor_layout_fmt (D:(real^2#real^2)layout)
           ==> (um:idx->idx->A) x i IN ring_carrier (beal_cone_pm_ring L)) /\
    (!x i. x IN X /\ i IN tr_tensor_layout_fmt (D':(real^2#real^2)layout)
           ==> (um':idx->idx->A) x i IN ring_carrier (beal_cone_pm_ring L)) /\
    (!i. i IN tr_tensor_layout_fmt (D:(real^2#real^2)layout)
         ==> (d0:idx->A) i IN ring_carrier (beal_cone_pm_ring L) /\
             (d1:idx->A) i IN ring_carrier (beal_cone_pm_ring L)) /\
    (!i. i IN tr_tensor_layout_fmt (D':(real^2#real^2)layout)
         ==> (d0':idx->A) i IN ring_carrier (beal_cone_pm_ring L) /\
             (d1':idx->A) i IN ring_carrier (beal_cone_pm_ring L))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_SLIDE_GEN_TYPED; TR_TENSOR_LAYOUT_PURE_IN_CARRIER];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_SLIDE_MUL4];
    ASM_SMT_TAC[BEAL_CONE_SLIDE_MUL4];
    ASM_SMT_TAC[FIELD_MUL_EQ_0];
    ASM_SMT_TAC[FIELD_MUL_EQ_0];
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
    SUBGOAL_THEN
     `~(beal_cone_pm_av (L:beal_pm) (d0 (i:idx)) = &0) /\
      ~(beal_cone_pm_av (L:beal_pm) (d1 (i:idx)) = &0) /\
      ~(beal_cone_pm_av (L:beal_pm) (d0' (j:idx)) = &0) /\
      ~(beal_cone_pm_av (L:beal_pm) (d1' (j:idx)) = &0)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ABSOLUTE_VALUE_EQ_0]; ALL_TAC] THEN
    ASM_SMT_TAC[LIB_RLOG_MUL]]);;

let BEAL_CONE_SLIDE_WIT_COMAP = prove
 (`!(L:beal_pm) t X Y b c e f.
        beal_cone_price_model L /\
        beal_cone_body L X b /\ beal_cone_body L X c /\
        beal_cone_body L X e /\
        (!y. y IN Y ==> f y IN X) /\
        beal_cone_slide_wit L t X b c e
        ==> beal_cone_slide_wit L t Y (beal_cone_body_comap L X Y b f)
              (beal_cone_body_comap L X Y c f)
              (beal_cone_body_comap L X Y e f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_slide_wit] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`D:(real^2#real^2)layout`; `\y:idx. (u0:idx->idx->A) (f y)`;
    `\y:idx. (u1:idx->idx->A) (f y)`; `\y:idx. (um:idx->idx->A) (f y)`;
    `d0:idx->A`; `d1:idx->A`] THEN
  ASM_SIMP_TAC[REWRITE_RULE
   [FORALL_PAIR_THM; beal_cone_fam_comap; beal_cone_fam_lay;
    beal_cone_fam_coeff] (ISPEC `L:beal_pm` BEAL_CONE_BODY_GEN_COMAP)]);;

let BEAL_CONE_SLIDE_WIT_SHIFT = prove
 (`!(L:beal_pm) t X b c e a p.
        beal_cone_price_model L /\
        beal_cone_body L X b /\ beal_cone_body L X c /\
        beal_cone_body L X e /\
        beal_cone_slide_wit L t X b c e
        ==> beal_cone_slide_wit L t X (beal_cone_body_shift L X b a)
              (beal_cone_body_shift L X c p)
              (beal_cone_body_shift L X e ((&1 - t) % a + t % p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_slide_wit] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_map (D:(real^2#real^2)layout)
       (\x:real^2#real^2. (FST x + a:real^2,SND x + p:real^2))`;
    `u0:idx->idx->A`; `u1:idx->idx->A`; `um:idx->idx->A`;
    `d0:idx->A`; `d1:idx->A`] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `b:beal_body`;
     `(tr_tensor_layout_map (D:(real^2#real^2)layout) FST,(u0:idx->idx->A))`;
     `\q:real^2. q + a`] BEAL_CONE_BODY_GEN_MAP) THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `c:beal_body`;
     `(tr_tensor_layout_map (D:(real^2#real^2)layout) SND,(u1:idx->idx->A))`;
     `\q:real^2. q + p`] BEAL_CONE_BODY_GEN_MAP) THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `e:beal_body`;
     `(tr_tensor_layout_map (D:(real^2#real^2)layout) (beal_cone_proof_mix t),
       (um:idx->idx->A))`;
     `\q:real^2. q + ((&1 - t) % a + t % p)`] BEAL_CONE_BODY_GEN_MAP) THEN
  ASM_REWRITE_TAC[beal_cone_fam_map; beal_cone_fam_lay; beal_cone_fam_coeff;
    GSYM beal_cone_body_shift; BEAL_CONE_SLIDE_MAP_MAP; beal_cone_proof_mix;
    TR_TENSOR_LAYOUT_REL_MAP; VECTOR_ARITH `(&1 - t) % (x + a:real^2) + t % (y +
    p) = ((&1 - t) % x + t % y) + ((&1 - t) % a + t % p)`] THEN
  REPEAT DISCH_TAC THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PURE_MAP]);;

let BEAL_CONE_SLIDE_WIT_LEG = prove
 (`!(L:beal_pm) t X J M0 M1 Mm (f:idx->idx->A) c0 c1 cm a p.
        beal_cone_price_model L /\ FINITE J /\
        beal_cone_leg L X M0 /\ beal_cone_leg L X M1 /\ beal_cone_leg L X Mm /\
        (!i x. i IN J /\ x IN X
               ==> f i x IN ring_carrier (beal_cone_pm_ring L)) /\
        (!i. i IN J
             ==> c0 i IN ring_carrier (beal_cone_pm_ring L) /\
                 c1 i IN ring_carrier (beal_cone_pm_ring L) /\
                 cm i IN ring_carrier (beal_cone_pm_ring L) /\
                 ~(c0 i = ring_0 (beal_cone_pm_ring L)) /\
                 ~(c1 i = ring_0 (beal_cone_pm_ring L)) /\
                 ~(cm i = ring_0 (beal_cone_pm_ring L))) /\
        beal_cone_leg_gen L X M0 J
          (\i x. ring_mul (beal_cone_pm_ring L) (c0 i) (f i x)) /\
        beal_cone_leg_gen L X M1 J
          (\i x. ring_mul (beal_cone_pm_ring L) (c1 i) (f i x)) /\
        beal_cone_leg_gen L X Mm J
          (\i x. ring_mul (beal_cone_pm_ring L) (cm i) (f i x)) /\
        (!i. i IN J
             ==> lib_rlog(beal_cone_pm_av L (cm i)) =
                 (&1 - t) * lib_rlog(beal_cone_pm_av L (c0 i)) +
                 t * lib_rlog(beal_cone_pm_av L (c1 i)))
        ==> beal_cone_slide_wit L t X
              (beal_cone_leg_at_site L X M0 a) (beal_cone_leg_at_site L X M1 p)
              (beal_cone_leg_at_site L X Mm ((&1 - t) % a + t % p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_slide_wit] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_SLIDE_AV) THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_atom (a:real^2,p:real^2) (J:idx->bool)`;
    `\(x:idx) (i:idx).
        ring_mul (beal_cone_pm_ring (L:beal_pm)) (c0 i) (f i x)`;
    `\(x:idx) (i:idx).
        ring_mul (beal_cone_pm_ring (L:beal_pm)) (c1 i) (f i x)`;
    `\(x:idx) (i:idx).
        ring_mul (beal_cone_pm_ring (L:beal_pm)) (cm i) (f i x)`;
    `\i:idx. ring_div (beal_cone_pm_ring (L:beal_pm)) (c0 i) (cm i)`;
    `\i:idx. ring_div (beal_cone_pm_ring (L:beal_pm)) (c1 i) (cm i)`] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_MAP_ATOM; beal_cone_proof_mix;
    TR_TENSOR_LAYOUT_REL_ATOM;
    REWRITE_RULE[beal_cone_fam_atom] BEAL_CONE_LEG_GEN_AT_SITE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_SLIDE_DIV_LEMMA];
    ASM_SMT_TAC[BEAL_CONE_SLIDE_DIV_LEMMA];
    MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN
    EXISTS_TAC `(a:real^2,p:real^2)` THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_AT_ATOM; TR_TENSOR_LAYOUT_REL_ATOM;
                 RING_DIV];
    MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN
    EXISTS_TAC `(a:real^2,p:real^2)` THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_AT_ATOM; TR_TENSOR_LAYOUT_REL_ATOM;
                 RING_DIV];
    ASM_SMT_TAC[FIELD_DIV_EQ_0];
    ASM_SMT_TAC[FIELD_DIV_EQ_0];
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV] THEN
    ASM_SMT_TAC[ABSOLUTE_VALUE_EQ_0; LIB_RLOG_DIV]]);;

(* The three bodies of a slide have representatives with sites and diagonal  *)
(* penalties interpolating simultaneously                                    *)
let BEAL_CONE_PROOF_SLIDE_WITNESS = prove
 (`!(L:beal_pm) X t b0 b1 bm.
        beal_cone_price_model L /\ beal_cone_body_slide L t X b0 b1 bm
        ==> ?(D:(real^2#real^2)layout) u0 u1 um d0 d1.
                beal_cone_body_gen L X b0 (tr_tensor_layout_map D FST,u0) /\
                beal_cone_body_gen L X b1 (tr_tensor_layout_map D SND,u1) /\
                beal_cone_body_gen L X bm
                  (tr_tensor_layout_map D (beal_cone_proof_mix t),um) /\
                (!x i. x IN X /\ i IN tr_tensor_layout_fmt D
                       ==> u0 x i =
                           ring_mul (beal_cone_pm_ring L) (um x i) (d0 i)) /\
                (!x i. x IN X /\ i IN tr_tensor_layout_fmt D
                       ==> u1 x i =
                           ring_mul (beal_cone_pm_ring L) (um x i) (d1 i)) /\
                tr_tensor_layout_pure (beal_cone_pm_ring L) D d0 /\
                tr_tensor_layout_pure (beal_cone_pm_ring L) D d1 /\
                (!i. i IN tr_tensor_layout_fmt D
                     ==> ~(d0 i = ring_0 (beal_cone_pm_ring L))) /\
                (!i. i IN tr_tensor_layout_fmt D
                     ==> ~(d1 i = ring_0 (beal_cone_pm_ring L))) /\
                (!i. i IN tr_tensor_layout_fmt D
                     ==> (&1 - t) * lib_rlog(beal_cone_pm_av L (d0 i)) +
                         t * lib_rlog(beal_cone_pm_av L (d1 i)) = &0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[GSYM beal_cone_slide_wit] THEN
  MAP_EVERY (fun v -> SPEC_TAC(v,v))
   [`bm:beal_body`; `b1:beal_body`; `b0:beal_body`; `X:idx->bool`] THEN
  MATCH_MP_TAC(derive_strong_induction
   (BEAL_CONE_BODY_SLIDE_RULES,BEAL_CONE_BODY_SLIDE_INDUCT)) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_SLIDE_WIT_REFL];
    ASM_SMT_TAC[BEAL_CONE_SLIDE_WIT_ADD; BEAL_CONE_BODY_SLIDE_BODY];
    ASM_SMT_TAC[BEAL_CONE_SLIDE_WIT_COMAP; BEAL_CONE_BODY_SLIDE_BODY];
    ASM_SMT_TAC[BEAL_CONE_SLIDE_WIT_SHIFT; BEAL_CONE_BODY_SLIDE_BODY];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_CONE_SLIDE_WIT_LEG THEN
    MAP_EVERY EXISTS_TAC
     [`J:idx->bool`; `f:idx->idx->A`; `c0:idx->A`; `c1:idx->A`;
      `cm:idx->A`] THEN
    ASM_REWRITE_TAC[]]);;

(* Ordinary prices are convex along slides (the law                          *)
(* BEAL_CONE_COSTS_ORD_SLIDE, without its hypotheses of nonemptiness and     *)
(* separation)                                                               *)
let BEAL_CONE_PROOF_SLIDE_ORD = prove
 (`!(L:beal_pm) X t b0 b1 bm.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_body_slide L t X b0 b1 bm /\ &0 <= t /\ t <= &1
        ==> beal_cone_body_ord L X bm <=
            (&1 - t) * beal_cone_body_ord L X b0 +
            t * beal_cone_body_ord L X b1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_PROOF_SLIDE_WITNESS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_CONE_SLIDE_AV) THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_ORD_EQ; BEAL_CONE_BODY_SLIDE_BODY] THEN
  REWRITE_TAC[beal_cone_fam_lay; beal_cone_fam_total; beal_cone_fam_coeff] THEN
  ABBREV_TAC `TT = \i:idx. ring_sum (beal_cone_pm_ring (L:beal_pm)) X
                              (\x:idx. (um:idx->idx->A) x i)` THEN
  SUBGOAL_THEN
   `!(u:idx->idx->A) (d:idx->A) (g:real^2#real^2->real^2).
        (!x i. x IN X /\ i IN tr_tensor_layout_fmt (D:(real^2#real^2)layout)
               ==> u x i = ring_mul (beal_cone_pm_ring L) (um x i) (d i)) /\
        (!i. i IN tr_tensor_layout_fmt D
             ==> d i IN ring_carrier (beal_cone_pm_ring L))
        ==> rh_flex_price_real (beal_cone_pm_price (L:beal_pm))
              (tr_tensor_layout_map D g)
              (\i. ring_sum (beal_cone_pm_ring L) X (\x. u x i)) =
            rh_flex_price_real (beal_cone_pm_price L)
              (tr_tensor_layout_map D g)
              (\i. ring_mul (beal_cone_pm_ring L) (TT i) (d i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_SLIDE_REAL_CONGR; TR_TENSOR_LAYOUT_REL_MAP;
      RING_SUM_RMUL; RING_SUM_EQ; RING_SUM; BEAL_CONE_SLIDE_GEN_TYPED];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(SPECL [`u0:idx->idx->A`; `d0:idx->A`;
                  `FST:real^2#real^2->real^2`] th) THEN
    MP_TAC(SPECL [`u1:idx->idx->A`; `d1:idx->A`;
                  `SND:real^2#real^2->real^2`] th)) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `D:(real^2#real^2)layout`; `TT:idx->A`;
                 `d0:idx->A`; `d1:idx->A`; `t:real`] BEAL_CONE_PM_DIAG) THEN
  ASM_SMT_TAC[beal_cone_proof_mix; ABSOLUTE_VALUE_POS_LT; LIB_RLOG_POS;
    RING_SUM; TR_TENSOR_LAYOUT_PURE_IN_CARRIER]);;

type_invention_error := false;;
