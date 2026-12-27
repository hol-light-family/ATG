(* ========================================================================= *)
(* Support file of Beal/beal_gauss_constant_tensors.ml: a field ka of any    *)
(* type that has characteristic 0 and is algebraic over its prime field has  *)
(* a cold price with the product formula                                     *)
(* (BEAL_GAUSS_SUPPORT_COLD_PRICE_EXISTS_PF).                                *)
(*                                                                           *)
(* Why it is a statement of its own. Tensor/rh_price_global.ml has the       *)
(* theorem for the field of the algebraic numbers inside C only:             *)
(*   RH_COLD_PRICE_EXISTS_PF: ?H. rh_cold_price algebraic_numbers H /\       *)
(*                                rh_cold_price_product_formula              *)
(*                                  algebraic_numbers H                      *)
(* and for the subfields of C of algebraic numbers there is                  *)
(*   RH_PRICE_LOCAL_PRODUCT_FORMULA_GLOBAL (Tensor/rh_price_global.ml):      *)
(*   Ac SUBSET ring_carrier                                                  *)
(*   algebraic_numbers ==> ?H. rh_cold_price (subfield_generated             *)
(*   complex_ring Ac) H /\ rh_cold_price_product_formula (..) H              *)
(* (its proof cites RH_PRICE_LOCAL_PRODUCT_FORMULA of                        *)
(* Tensor/rh_price_envelope_close.ml). BEAL_GAUSS_EXISTS_CORE of             *)
(* Beal/beal_gauss_constant_tensors.ml applies the theorem to an arbitrary   *)
(* algebraically closed field of characteristic 0 that is algebraic over its *)
(* prime field (its users take the algebraic closure of a number field, a    *)
(* type of its own).                                                         *)
(*                                                                           *)
(* Proof (a pullback along a homomorphism of fields). A field ka of          *)
(* characteristic 0 that is algebraic over its prime field has a ring        *)
(* monomorphism j into algebraic_numbers (BEAL_GAUSS_SUPPORT_COLD_EMBEDDING: *)
(* PRIME_SUBFIELD_HOMOMORPHISM_EXISTS, ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_ *)
(* NUMBERS, ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM, as in the proof of        *)
(* BEAL_GAUSS_SYSTEM_HAS_QBAR in Beal/beal_gauss_local_model.ml, in the      *)
(* other direction). Take H' for algebraic_numbers itself from               *)
(* RH_COLD_PRICE_EXISTS_PF and put H L TT = H' L (\x. j (TT x)). The image   *)
(* subfield of j and the theorem RH_PRICE_LOCAL_PRODUCT_FORMULA_GLOBAL for   *)
(* it are not needed, because prices pull back along any homomorphism        *)
(* j : ka -> kb of fields (it is injective,                                  *)
(* TR_SCHANUEL_TENSOR_PRICE_FIELD_HOM_MONO of                                *)
(* Tensor/tr_schanuel_tensor_price_tensor.ml): if v = v' o j on the carrier  *)
(* of ka then rh_flex_price, rh_price, rh_plane_price for (kb, v', P) give   *)
(* the same for ka, v and \L TT. P L (\x. j (TT x)), and rh_cold_price kb P  *)
(* gives rh_cold_price ka of the pullback (the trivial absolute value of kb  *)
(* restricts to that of ka on the carrier). Every clause quantifies over     *)
(* tensors typed in ka only. The flexible price is RH_PRICE_MODEL_FLEX_PRICE *)
(* (Tensor/rh_price_limit.ml) at the constant model \i. j along the net      *)
(* sequentially: the pullback is the limit of the constant family. The       *)
(* direct sum law is transported by hand (RING_HOMOMORPHISM_SUM,             *)
(* RH_FLEX_PRICE_CONGR for the two tensors that agree on the format,         *)
(* RH_PRICE_DIRECT; a block family is mapped to a block family because j 0 = *)
(* 0), the scaling law is read off. The product formula: for a number field  *)
(* inside C with i into ka apply the product formula of H' to \x. j (i x); a *)
(* sample (av,price) of H' gives the sample (\x. av (j x), \L TT. price L    *)
(* (\x. j (TT x))) of H (the plane price pulls back as above, the other two  *)
(* conjuncts of rh_cold_price_sample are read off), with the same real       *)
(* prices in the inequality.                                                 *)
(*                                                                           *)
(* The 11 lemmas of the proof, all of general use (ka:A ring, kb:B ring,     *)
(* j:A->B a homomorphism of fields):                                         *)
(*   BEAL_GAUSS_SUPPORT_COLD_ABSOLUTE_VALUE_PULLBACK                         *)
(*                                         v = v' o j on the carrier is an   *)
(*                                         absolute value of ka              *)
(*   _TRIV_AV                              rh_triv_av ka x =                 *)
(*                                         rh_triv_av kb (j x) on the        *)
(*                                         carrier                           *)
(*   _IS_BLOCK_MAP                         rh_is_block is kept by j          *)
(*   _FLEX_PRICE_PULLBACK, _PRICE_PULLBACK, _PLANE_PRICE_PULLBACK,           *)
(*   _COLD_PRICE_PULLBACK                  the pullback \L TT. P L (\x. j    *)
(*                                         (TT x)) of a price is a price     *)
(*                                         (sites of any type for the first  *)
(*                                         two)                              *)
(*   _SAMPLE_PULLBACK, _PRODUCT_FORMULA_AT_PULLBACK,                         *)
(*   _PRODUCT_FORMULA_PULLBACK             samples and the product formula   *)
(*                                         of the pullback                   *)
(*   _EMBEDDING                            the monomorphism of ka into       *)
(*                                         algebraic_numbers                 *)
(*                                                                           *)
(* Load cost. The proof needs RH_COLD_PRICE_EXISTS_PF of                     *)
(* Tensor/rh_price_global.ml (a long load; it is deliberately not in         *)
(* Beal/beal_prelude.ml). The needs lines for it and for                     *)
(* Tensor/rh_price_descent.ml (which it loads; nothing of it is cited here)  *)
(* are below. With them the files Beal/beal_gauss_constant_tensors.ml,       *)
(* Beal/beal_gauss_existence.ml and the files above them load in seconds     *)
(* only where Tensor/rh_price_global.ml is loaded already.                   *)
(*                                                                           *)
(* Encoding: the hypotheses on the field are field ka, ring_char ka = 0 and  *)
(* !x. x IN ring_carrier ka ==> algebraic_over                               *)
(* (subfield_generated ka {},ka) I x (the forms of Beal/beal_gauss_box.ml);  *)
(* a cold price with the product formula is H with rh_cold_price ka H and    *)
(* rh_cold_price_product_formula ka H (Tensor/rh_price_defs.ml,              *)
(* Tensor/rh_price_product_formula.ml, both in the prelude).                 *)
(* Inputs: the prelude (the price definitions, Tensor/rh_price_limit.ml,     *)
(* Library/fieldtheory.ml, ANT/algebraic_numbers.ml);                        *)
(* Tensor/rh_price_global.ml (see Load cost).                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Tensor/rh_price_descent.ml";;
needs "Tensor/rh_price_global.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Homomorphisms of fields: injectivity, absolute values, block families.    *)
(* ------------------------------------------------------------------------- *)

(* An absolute value pulls back along a monomorphism; only the values of v   *)
(* on the carrier matter                                                     *)
let BEAL_GAUSS_SUPPORT_COLD_ABSOLUTE_VALUE_PULLBACK = prove
 (`!(ka:A ring) (kb:B ring) j v v'.
        ring_monomorphism (ka,kb) j /\
        (!x. x IN ring_carrier ka ==> v x = v' (j x)) /\
        absolute_value kb v'
        ==> absolute_value ka v`,
  ASM_SIMP_TAC[RING_MONOMORPHISM_ALT_EQ; ring_homomorphism; absolute_value;
    SUBSET; FORALL_IN_IMAGE; RING_ADD; RING_MUL]);;

(* The trivial absolute value of kb restricts to that of ka *)
let BEAL_GAUSS_SUPPORT_COLD_TRIV_AV = prove
 (`!(ka:A ring) (kb:B ring) j x.
        ring_monomorphism (ka,kb) j /\ x IN ring_carrier ka
        ==> rh_triv_av ka x = rh_triv_av kb (j x)`,
  ASM_SMT_TAC[RH_TRIV_AV_APPLY; RING_MONOMORPHISM_EQ_0]);;

(* A map that sends 0 to 0 sends block families to block families (no typing *)
(* of the family is needed)                                                  *)
let BEAL_GAUSS_SUPPORT_COLD_IS_BLOCK_MAP = prove
 (`!(ka:A ring) (kb:B ring) j (s:S->bool) (L:(S)layout) (J:C->bool) TT.
        j (ring_0 ka) = ring_0 kb /\ rh_is_block ka s L J TT
        ==> rh_is_block kb s L J (\i x. j (TT i x))`,
  ASM_SMT_TAC[rh_is_block]);;

(* ------------------------------------------------------------------------- *)
(* Prices pull back along a homomorphism of fields.                          *)
(* ------------------------------------------------------------------------- *)

(* Flexible prices: RH_PRICE_MODEL_FLEX_PRICE at the constant model \i. j    *)
(* along the net sequentially                                                *)
let BEAL_GAUSS_SUPPORT_COLD_FLEX_PRICE_PULLBACK = prove
 (`!(ka:A ring) (kb:B ring) j v v' (P:(S)layout->(idx->B)->real option).
        field ka /\ ring_homomorphism (ka,kb) j /\
        (!x. x IN ring_carrier ka ==> v x = v' (j x)) /\
        rh_flex_price kb v' P
        ==> rh_flex_price ka v (\L TT. P L (\x. j (TT x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (kb:B ring) /\ absolute_value kb (v':B->real)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_flex_price; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (ka:A ring,kb:B ring) j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_FIELD_HOM_MONO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `\i:num. (kb:B ring)`; `sequentially`;
    `\i:num. (j:A->B)`; `\i:num. (v':B->real)`; `v:A->real`;
    `\i:num. (P:(S)layout->(idx->B)->real option)`;
    `\(L:(S)layout) (TT:idx->A).
        (P:(S)layout->(idx->B)->real option) L (\x. (j:A->B) (TT x))`]
   RH_PRICE_MODEL_FLEX_PRICE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; rh_price_converges;
                  LIMIT_CONST; RH_BOT_TOPOLOGY_TOPSPACE; IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_SUPPORT_COLD_ABSOLUTE_VALUE_PULLBACK];
    UNDISCH_TAC `ring_homomorphism (ka:A ring,kb:B ring) j` THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; rh_price_model;
      EVENTUALLY_TRUE];
    ASM_SIMP_TAC[rh_price_tracks; EVENTUALLY_TRUE]]);;

(* Prices with a width: the direct sum law is transported by hand *)
let BEAL_GAUSS_SUPPORT_COLD_PRICE_PULLBACK = prove
 (`!(ka:A ring) (kb:B ring) j W v v' (P:(S)layout->(idx->B)->real option).
        field ka /\ ring_homomorphism (ka,kb) j /\
        (!x. x IN ring_carrier ka ==> v x = v' (j x)) /\
        rh_price kb W v' P
        ==> rh_price ka W v (\L TT. P L (\x. j (TT x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_price]) THEN
  ASM_REWRITE_TAC[rh_price] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_SUPPORT_COLD_FLEX_PRICE_PULLBACK];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier ka ==> (j:A->B) x IN ring_carrier kb) /\
    j (ring_0 (ka:A ring)) = ring_0 (kb:B ring)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (ka:A ring,kb:B ring) j` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(P:(S)layout->(idx->B)->real option) L
      (\x. ring_sum kb J (\i. (j:A->B) ((TT:idx->idx->A) i x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
    MAP_EVERY EXISTS_TAC [`kb:B ring`; `v':B->real`] THEN
    ASM_REWRITE_TAC[RING_SUM] THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th -> MP_TAC(ISPECL
     [`\i:idx. (TT:idx->idx->A) i x`; `J:idx->bool`]
     (MATCH_MP RING_HOMOMORPHISM_SUM th))) THEN
    ASM_SIMP_TAC[o_DEF];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_GAUSS_SUPPORT_COLD_IS_BLOCK_MAP]);;

(* Plane prices *)
let BEAL_GAUSS_SUPPORT_COLD_PLANE_PRICE_PULLBACK = prove
 (`!(ka:A ring) (kb:B ring) j v v'
    (P:plane_price_b).
        field ka /\ ring_homomorphism (ka,kb) j /\
        (!x. x IN ring_carrier ka ==> v x = v' (j x)) /\
        rh_plane_price kb v' P
        ==> rh_plane_price ka v (\L TT. P L (\x. j (TT x)))`,
  REWRITE_TAC[rh_plane_price; BEAL_GAUSS_SUPPORT_COLD_PRICE_PULLBACK]);;

(* Cold prices: the trivial absolute values correspond, the scaling law is   *)
(* read off                                                                  *)
let BEAL_GAUSS_SUPPORT_COLD_COLD_PRICE_PULLBACK = prove
 (`!(ka:A ring) (kb:B ring) j (P:plane_price_b).
        field ka /\ ring_homomorphism (ka,kb) j /\ rh_cold_price kb P
        ==> rh_cold_price ka (\L TT. P L (\x. j (TT x)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_cold_price]) THEN
  REWRITE_TAC[rh_cold_price] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_SUPPORT_COLD_PRICE_PULLBACK;
      BEAL_GAUSS_SUPPORT_COLD_TRIV_AV; TR_SCHANUEL_TENSOR_PRICE_FIELD_HOM_MONO;
      RH_PRICE_FLEX_PRICE; RH_FLEX_PRICE_FIELD];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_homomorphism (ka:A ring,kb:B ring) j` THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Samples and the product formula of the pullback.                          *)
(* ------------------------------------------------------------------------- *)

(* A sample of H for \x. j (i x) gives a sample of the pullback for i *)
let BEAL_GAUSS_SUPPORT_COLD_SAMPLE_PULLBACK = prove
 (`!(ka:A ring) (kb:B ring) j (H:plane_price_b)
    (k:K ring) (i:K->A) t P av price.
        field ka /\ ring_homomorphism (ka,kb) j /\
        rh_cold_price_sample kb H k (\x. j (i x)) t P av price
        ==> rh_cold_price_sample ka (\L TT. H L (\x. j (TT x))) k i t P
              (\x. av (j x)) (\L TT. price L (\x. j (TT x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_cold_price_sample] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_SUPPORT_COLD_PLANE_PRICE_PULLBACK];
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_homomorphism (ka:A ring,kb:B ring) j` THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]]);;

(* The product formula at one field k (of any type, no hypothesis on k, i) *)
let BEAL_GAUSS_SUPPORT_COLD_PRODUCT_FORMULA_AT_PULLBACK = prove
 (`!(ka:A ring) (kb:B ring) j (H:plane_price_b)
    (k:K ring) (i:K->A).
        field ka /\ ring_homomorphism (ka,kb) j /\
        rh_cold_price_product_formula_at kb H k (\x. j (i x))
        ==> rh_cold_price_product_formula_at ka
              (\L TT. H L (\x. j (TT x))) k i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_cold_price_product_formula_at] THEN
  STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`L:(real^2)layout`; `TT:idx->K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`s:(K->bool)->bool`; `t:real`]) THEN
  ASM_REWRITE_TAC[rh_flex_price_real] THEN
  DISCH_THEN(X_CHOOSE_THEN `av:(K->bool)->B->real`
   (X_CHOOSE_THEN `price:(K->bool)->plane_price_b` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`\(P:K->bool) (x:A). (av:(K->bool)->B->real) P ((j:A->B) x)`;
    `\(P:K->bool) (L:(real^2)layout) (TT:idx->A).
        (price:(K->bool)->plane_price_b) P L
          (\x. (j:A->B) (TT x))`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:K->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_GAUSS_SUPPORT_COLD_SAMPLE_PULLBACK THEN
  EXISTS_TAC `kb:B ring` THEN ASM_SIMP_TAC[]);;

(* The product formula for all number fields inside C *)
let BEAL_GAUSS_SUPPORT_COLD_PRODUCT_FORMULA_PULLBACK = prove
 (`!(ka:A ring) (kb:B ring) j (H:plane_price_b).
        field ka /\ ring_homomorphism (ka,kb) j /\
        rh_cold_price_product_formula kb H
        ==> rh_cold_price_product_formula ka (\L TT. H L (\x. j (TT x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_cold_price_product_formula] THEN
  ASM_SMT_TAC[BEAL_GAUSS_SUPPORT_COLD_PRODUCT_FORMULA_AT_PULLBACK;
    RING_HOMOMORPHISM_COMPOSE; o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* The embedding into the algebraic numbers, and the theorem.                *)
(* ------------------------------------------------------------------------- *)

(* A field of characteristic 0 that is algebraic over its prime field embeds *)
(* into the algebraic numbers                                                *)
let BEAL_GAUSS_SUPPORT_COLD_EMBEDDING = prove
 (`!ka:A ring.
        field ka /\ ring_char ka = 0 /\
        (!x. x IN ring_carrier ka
             ==> algebraic_over (subfield_generated ka {},ka) I x)
        ==> ?j. ring_monomorphism (ka,algebraic_numbers) j`,
  ASM_SMT_TAC[PRIME_SUBFIELD_HOMOMORPHISM_EXISTS; FIELD_ALGEBRAIC_NUMBERS;
    RING_CHAR_ALGEBRAIC_NUMBERS; ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM;
    algebraic_extension; FIELD_EXTENSION_SUBFIELD_GENERATED;
    ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_NUMBERS;
    TR_SCHANUEL_TENSOR_PRICE_FIELD_HOM_MONO]);;

(* A cold price with the product formula, for a field of any type            *)
let BEAL_GAUSS_SUPPORT_COLD_PRICE_EXISTS_PF = prove
 (`!ka:A ring.
        field ka /\ ring_char ka = 0 /\
        (!x. x IN ring_carrier ka
             ==> algebraic_over (subfield_generated ka {},ka) I x)
        ==> ?H. rh_cold_price ka H /\ rh_cold_price_product_formula ka H`,
  ASM_SMT_TAC[BEAL_GAUSS_SUPPORT_COLD_EMBEDDING;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; RH_COLD_PRICE_EXISTS_PF;
    BEAL_GAUSS_SUPPORT_COLD_COLD_PRICE_PULLBACK;
    BEAL_GAUSS_SUPPORT_COLD_PRODUCT_FORMULA_PULLBACK]);;

type_invention_error := false;;
