(* ========================================================================= *)
(* Scaled models: the constructor of zoom laboratories.                      *)
(* From a family of prices P i on one arena field, with the heated absolute  *)
(* value identity                                                            *)
(* beal_cone_pm_av (P i) (emb x) = tr_arith_fin_place_abv k v x rpow t i     *)
(* and an algebraic closure of the rationals in the arena,                   *)
(* beal_sm_of_prices builds a scaled model whose laboratory at i is the      *)
(* chosen local model beal_lm_make above P i, with the image of an integral  *)
(* basis of the number field as the set of base scalars; BEAL_SM_MAKE_MEM    *)
(* says that the integers of the number field then lie in every stage        *)
(* subring.                                                                  *)
(*                                                                           *)
(*   beal_sm_make_base k emb             the base scalars (a finite set:     *)
(*                                       BEAL_SM_MAKE_BASE_FINITE)           *)
(*   beal_sm_of_prices k v emb u P b t   the zoom laboratory of the prices   *)
(*                                       P i, with BEAL_SM_OF_PRICES (it is  *)
(*                                       a scaled model at v, kappa)         *)
(*                                                                           *)
(* Encoding (as Beal/beal_scaled_model.ml,                                   *)
(* Beal/beal_local_model_construction.ml).                                   *)
(* - The arena. A price P:beal_pmb carries its ring, so a family of prices   *)
(*   on the one arena field is P:I->beal_pmb with                            *)
(*   !i. beal_cone_price_model (P i) /\ beal_cone_pm_ring (P i) = kb for a   *)
(*   ring kb:B ring; characteristic 0 is ring_char kb = 0, the embedding is  *)
(*   ring_homomorphism (k,kb) emb, and the algebraic closure of the          *)
(*   rationals in the arena is ?h. ring_homomorphism (algebraic_numbers,kb)  *)
(*   h (as the condition BEAL_LM_HAS_QBAR of beal_lm_local_model). In        *)
(*   BEAL_SM_MAKE_MEM there is one price P and kb is beal_cone_pm_ring P.    *)
(* - beal_sm_make_base k emb is the image under emb of the family w i,       *)
(*   i < n, where n = extension_degree (subfield_generated k {},k) I is the  *)
(*   degree and w is chosen by @ among the free bases of ring_of_integers k  *)
(*   over the integers (free_basis of ANT/; the existence that the @ needs   *)
(*   is RING_OF_INTEGERS_FREE, ANT/ring_of_integers.ml). The number field k  *)
(*   is an argument. Only that it is a finite set and BEAL_SM_MAKE_MEM are   *)
(*   used.                                                                   *)
(* - beal_sm_of_prices k v emb u P b t is the tuple (emb,u,lab,b,t) of       *)
(*   Beal/beal_scaled_model.ml with                                          *)
(*   lab i = beal_lm_make p (P i) (beal_sm_make_base k emb), p the residue   *)
(*   prime of v. kappa is not an argument of the constant; the conditions on *)
(*   b and t and the absolute value identity are the hypotheses of           *)
(*   BEAL_SM_OF_PRICES.                                                      *)
(* - BEAL_SM_MAKE_MEM has the hypothesis                                     *)
(*   beal_cone_pm_av P (ring_of_num (beal_cone_pm_ring P) p) < &1 for the    *)
(*   residue prime p, as BEAL_LM_MAKE has.                                   *)
(* - BEAL_SM_OF_PRICES_CLAUSES (the components of the tuple) and             *)
(*   BEAL_SM_OF_PRICES_LAB_PM (the price of the laboratory i is P i) hold    *)
(*   without hypothesis; BEAL_SM_OF_PRICES_RING: the arena field of the      *)
(*   result is kb.                                                           *)
(*                                                                           *)
(* Inputs: Beal/beal_scaled_model.ml (beal_sm, beal_sm_scaled_model,         *)
(* BEAL_SM_TUPLE, BEAL_SM_RING_UNIQUE),                                      *)
(* Beal/beal_local_model_construction.ml (beal_lm_make, BEAL_LM_MAKE,        *)
(* BEAL_LM_MAKE_PM, BEAL_LM_MEM_MAKE), Beal/beal_local_model.ml              *)
(* (BEAL_LM_MEM_O_OF_IS_INTEGRAL, BEAL_LM_S_SUBRING, BEAL_LM_S_CARRIER);     *)
(* Tensor/tr_arith_place_value.ml of the prelude                             *)
(* (TR_ARITH_FIN_PLACE_ABV_RES_PRIME, _LT_ONE).                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_scaled_model.ml";;
needs "Beal/beal_local_model_construction.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The base scalars: the image of the chosen integral basis.                 *)
(* ------------------------------------------------------------------------- *)

let beal_sm_make_base = new_definition
 `beal_sm_make_base (k:K ring) (emb:K->B) =
    IMAGE (\i. emb ((@w. free_basis (integer_ring,ring_of_integers k)
                           (ring_of_int k)
                           (extension_degree (subfield_generated k {},k) I)
                           w) i))
          {i | i < extension_degree (subfield_generated k {},k) I}`;;

(* The base is a finite set (for every k and emb) *)
let BEAL_SM_MAKE_BASE_FINITE = prove
 (`!(k:K ring) (emb:K->B). FINITE (beal_sm_make_base k emb)`,
  ASM_SIMP_TAC[beal_sm_make_base; FINITE_IMAGE; FINITE_NUMSEG_LT]);;

let BEAL_SM_MAKE_MEM = prove
 (`!(k:K ring) v (P:beal_pmb) emb x j.
        number_field k /\ v IN tr_arith_fin_place k /\
        beal_cone_price_model P /\
        ring_char (beal_cone_pm_ring P) = 0 /\
        ring_homomorphism (k,beal_cone_pm_ring P) emb /\
        (?h. ring_homomorphism (algebraic_numbers,beal_cone_pm_ring P) h) /\
        beal_cone_pm_av P
          (ring_of_num (beal_cone_pm_ring P)
                       (tr_arith_fin_place_res_prime k v)) < &1 /\
        x IN ring_carrier (ring_of_integers k)
        ==> emb x IN
            beal_lm_s (beal_lm_make (tr_arith_fin_place_res_prime k v) P
                                    (beal_sm_make_base k emb)) j`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_ARITH_FIN_PLACE_RES_PRIME]; ALL_TAC] THEN
  ABBREV_TAC
   `Lm:beal_lm = beal_lm_make p (P:beal_pmb)
                   (beal_sm_make_base (k:K ring) (emb:K->B))` THEN
  SUBGOAL_THEN
   `beal_lm_local_model p (Lm:beal_lm) /\ beal_lm_pm Lm = P`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_MAKE_PM; BEAL_LM_MAKE; BEAL_SM_MAKE_BASE_FINITE];
    ALL_TAC] THEN
  (* x as a sum over the chosen integral basis w, with integers c *)
  ABBREV_TAC `n = extension_degree (subfield_generated (k:K ring) {},k) I` THEN
  ABBREV_TAC
   `w = @w. free_basis (integer_ring,ring_of_integers (k:K ring))
                       (ring_of_int k) n w` THEN
  SUBGOAL_THEN
   `free_basis (integer_ring,ring_of_integers (k:K ring)) (ring_of_int k) n w`
  MP_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_FREE];
    ALL_TAC] THEN
  REWRITE_TAC[free_basis; INTEGER_RING; IN_UNIV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1)) THEN
  DISCH_THEN(MP_TAC o SPEC `x:K`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` SUBST1_TAC) THEN
  SUBGOAL_THEN
   `ring_homomorphism (ring_of_integers (k:K ring),
                       beal_cone_pm_ring (P:beal_pmb)) (emb:K->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_of_integers; RING_HOMOMORPHISM_FROM_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(beal_lm_s (Lm:beal_lm) j) subring_of (beal_cone_pm_ring (P:beal_pmb))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_S_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ring_of_int (beal_cone_pm_ring (P:beal_pmb)) m IN
        beal_lm_s (Lm:beal_lm) j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_S_CARRIER; RING_OF_INT; RING_OF_INT_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ring_of_int (k:K ring) m IN ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [MESON_TAC[RING_OF_INT; RING_OF_INTEGERS]; ALL_TAC] THEN
  (* BEAL_LM_MEM_MAKE and BEAL_LM_MEM_O_OF_IS_INTEGRAL on the basis *)
  SUBGOAL_THEN
   `!i:num. i < n ==> (emb:K->B) (w i) IN beal_lm_s (Lm:beal_lm) j`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "Lm" THEN
    MATCH_MP_TAC BEAL_LM_MEM_MAKE THEN
    ASM_REWRITE_TAC[BEAL_SM_MAKE_BASE_FINITE] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[beal_sm_make_base; IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `i:num` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC BEAL_LM_MEM_O_OF_IS_INTEGRAL THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`integer_ring`; `k:K ring`; `beal_cone_pm_ring (P:beal_pmb)`;
        `ring_of_int (k:K ring)`; `emb:K->B`; `(w:num->K) i`]
       INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
      ANTS_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM];
        ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[FUN_EQ_THM; o_THM; RING_HOMOMORPHISM_RING_OF_INT]];
    ALL_TAC] THEN
  (* the image of the sum lies in the stage subring, term by term *)
  MP_TAC(ISPECL
   [`ring_of_integers (k:K ring)`; `beal_cone_pm_ring (P:beal_pmb)`;
    `emb:K->B`] (INST_TYPE [`:num`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\i. ring_mul (ring_of_integers (k:K ring)) (ring_of_int k (c i))
                  ((w:num->K) i)`; `{i:num | i < n}`]) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_MUL; IN_SUBRING_SUM; o_THM;
    RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_RING_OF_INT; IN_SUBRING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The zoom laboratory of a family of prices.                                *)
(* ------------------------------------------------------------------------- *)

let beal_sm_of_prices = new_definition
 `beal_sm_of_prices (k:K ring) (v:K->bool) (emb:K->B) (u:(I)net)
                    (P:I->beal_pmb) (b:I->real) (t:I->real) : beal_sm =
    (emb,u,
     (\i. beal_lm_make (tr_arith_fin_place_res_prime k v) (P i)
                       (beal_sm_make_base k emb)),
     b,t)`;;

(* The components of beal_sm_of_prices *)
let BEAL_SM_OF_PRICES_CLAUSES = prove
 (`!(k:K ring) v (emb:K->B) (u:(I)net) P b t.
        beal_sm_emb (beal_sm_of_prices k v emb u P b t) = emb /\
        beal_sm_u (beal_sm_of_prices k v emb u P b t) = u /\
        (!i. beal_sm_lab (beal_sm_of_prices k v emb u P b t) i =
             beal_lm_make (tr_arith_fin_place_res_prime k v) (P i)
                          (beal_sm_make_base k emb)) /\
        beal_sm_b (beal_sm_of_prices k v emb u P b t) = b /\
        beal_sm_t (beal_sm_of_prices k v emb u P b t) = t`,
  REWRITE_TAC[beal_sm_of_prices; BEAL_SM_TUPLE]);;

(* The price of the laboratory i is P i *)
let BEAL_SM_OF_PRICES_LAB_PM = prove
 (`!(k:K ring) v (emb:K->B) (u:(I)net) P b t i.
        beal_lm_pm (beal_sm_lab (beal_sm_of_prices k v emb u P b t) i) = P i`,
  REWRITE_TAC[BEAL_SM_OF_PRICES_CLAUSES; BEAL_LM_MAKE_PM]);;

(* The arena field of beal_sm_of_prices is the common ring of the prices *)
let BEAL_SM_OF_PRICES_RING = prove
 (`!(k:K ring) v (emb:K->B) (u:(I)net) P b t kb.
        (!i. beal_cone_pm_ring (P i) = kb)
        ==> beal_sm_ring (beal_sm_of_prices k v emb u P b t) = kb`,
  ASM_SMT_TAC[BEAL_SM_RING_UNIQUE; BEAL_SM_OF_PRICES_LAB_PM]);;

(* beal_sm_of_prices gives a scaled model at v, kappa *)
let BEAL_SM_OF_PRICES = prove
 (`!(k:K ring) v kappa (kb:B ring) emb (u:(I)net) P b t.
        number_field k /\ v IN tr_arith_fin_place k /\
        ring_char kb = 0 /\ ring_homomorphism (k,kb) emb /\
        (?h. ring_homomorphism (algebraic_numbers,kb) h) /\
        lib_ultrafilter u /\
        (!i. beal_cone_price_model (P i) /\ beal_cone_pm_ring (P i) = kb) /\
        (!i. &0 < b i) /\ (!i. &0 < t i) /\
        lib_tendsto b u at_posinfinity /\
        ((\i. b i * t i) ---> kappa) u /\
        (&0 < kappa ==> !i. b i * t i = kappa) /\
        (!i x. x IN ring_carrier k
               ==> beal_cone_pm_av (P i) (emb x) =
                   tr_arith_fin_place_abv k v x rpow t i)
        ==> beal_sm_scaled_model k v kappa
              (beal_sm_of_prices k v emb u P b t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_sm_ring
      (beal_sm_of_prices (k:K ring) v (emb:K->B) (u:(I)net) P b t) = kb`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_SM_OF_PRICES_RING THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the absolute value of the residue prime is below 1 *)
  SUBGOAL_THEN
   `!i:I. beal_cone_pm_av (P i:beal_pmb)
            (ring_of_num (kb:B ring)
                         (tr_arith_fin_place_res_prime (k:K ring) v)) < &1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; RING_OF_NUM; RPOW_LT2; RPOW_ONE;
     TR_ARITH_FIN_PLACE_ABV_RES_PRIME_LT_ONE; TR_ARITH_FIN_PLACE_ABV_RES_PRIME;
     REAL_LE_INV_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_sm_scaled_model; BEAL_SM_OF_PRICES_CLAUSES;
    BEAL_LM_MAKE_PM; BEAL_LM_MAKE; TR_ARITH_FIN_PLACE_RES_PRIME;
    BEAL_SM_MAKE_BASE_FINITE; BEAL_SM_MAKE_MEM]);;

type_invention_error := false;;
