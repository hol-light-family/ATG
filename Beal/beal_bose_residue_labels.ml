(* ========================================================================= *)
(* Residue-separated labels in a local model. A monic polynomial with as     *)
(* many separated integral roots as its degree splits, its roots are         *)
(* pairwise at distance 1, and a point where it is small is close to exactly *)
(* one root (beal_lm_good); the Teichmueller letters and the m-th roots of   *)
(* unity (m a unit of the model) are such root systems; sums of two          *)
(* Teichmueller letters are Teichmueller letters up to a multiple of p; and  *)
(* the reductions of the Teichmueller letters extend to a finite group of    *)
(* labels with a noise coordinate (beal_lm_extn, BEAL_LM_TEICH_EXTN).        *)
(*                                                                           *)
(*   beal_lm_good Lm D P x     x is a separated root system of P on the      *)
(*                             index set D (BEAL_LM_GOOD_SPLIT, _SEP,        *)
(*                             _CLOSE)                                       *)
(*   :beal_extn                the data (X,f,Y,equiv,noise) of a test domain *)
(*   beal_lm_extn_x e, beal_lm_extn_f e, beal_lm_extn_y e,                   *)
(*   beal_lm_extn_equiv e, beal_lm_extn_noise e                              *)
(*                             its components                                *)
(*   beal_lm_extn R m e        e is a valid test domain for the group R and  *)
(*                             the number m (BEAL_LM_EXTN_NONEMPTY)          *)
(*   BEAL_LM_TEICH_MEM, BEAL_LM_TEICH_SEP, BEAL_LM_TEICH_ADD                 *)
(*                             the Teichmueller letters                      *)
(*   BEAL_LM_BRANCHES          the m-th roots of unity                       *)
(*   BEAL_LM_NOT_RED_SUB_MEM_P, BEAL_LM_SEP_LIFT_RED                         *)
(*                             separation of residues                        *)
(*   BEAL_LM_TEICH_EXTN        the extension of the Teichmueller labels      *)
(*                                                                           *)
(* Encoding (Beal/beal_local_model.ml; Beal/beal_bose_seed_basic.ml).        *)
(* - A local model is Lm:beal_lm with beal_lm_local_model p Lm; its field is *)
(*   beal_cone_pm_ring (beal_lm_pm Lm), its absolute value is                *)
(*   beal_cone_pm_av (beal_lm_pm Lm), natural numbers enter the field by     *)
(*   ring_of_num; the net of the indices is beal_lm_u.                       *)
(* - The Teichmueller letters beal_bose_seed_teich ka p n i lie in ka:A ring *)
(*   with algebraically_closed_field ka /\ ring_char ka = 0 and enter the    *)
(*   field k of the model by emb with ring_homomorphism (ka,k) emb, as in    *)
(*   Beal/beal_bose_seed_basic.ml. The prime of beal_bose_seed_q p n and of  *)
(*   beal_bose_seed_teich is the prime p of the local model.                 *)
(* - The index sets are the sets ixnums (beal_bose_seed_q p n) and ixnums m  *)
(*   of idx, and the label families (the Teichmueller letters, the roots of  *)
(*   BEAL_LM_BRANCHES, the family c of BEAL_LM_EXTN_AUX) are functions on    *)
(*   idx: they are used as labels on assignment sets. Pairwise statements    *)
(*   are written out: !i j. i IN .. /\ j IN .. /\ ~(i = j) ==> P i j.        *)
(* - Polynomials over k are the elements of ring_carrier (poly_ring k (:1)), *)
(*   with monic, poly_deg, poly_eval, poly_deriv, poly_var k one (the        *)
(*   variable X), poly_const k c (the constant c), poly_pow, poly_sub of     *)
(*   Library/ringtheory.ml; the product over D of the factors X - x i is     *)
(*   ring_product in the polynomial ring.                                    *)
(* - beal_lm_good Lm D P x has the index set D:idx->bool; its conjuncts are  *)
(*   the typing (FINITE D, P a polynomial) and six conditions.               *)
(* - A test domain is a TUPLE                                                *)
(*       e:beal_extn = (X,f,Y,equiv,noise)                                   *)
(*         :(idx)group#(idx->idx)#(idx->bool)#(idx->idx)#(idx->idx)          *)
(*   with accessors and the validity predicate beal_lm_extn R m e, R an      *)
(*   (idx)group (at the uses R = ring_additive_group (beal_lm_r Lm i)).      *)
(*   X is the (idx)group beal_lm_extn_x e, abelian and finite; f is a        *)
(*   group_homomorphism from X to R; Y is a finite nonempty set of idx;      *)
(*   equiv is a map with BIJ .. (ixprod (ixnums m) Y) (group_carrier X);     *)
(*   noise has values in the carrier of R on Y. The functions are only       *)
(*   applied, never compared, so they are not normalized. The range of f is  *)
(*   IMAGE (beal_lm_extn_f e) (group_carrier (beal_lm_extn_x e)).            *)
(* - The multiples of p in R = beal_lm_r Lm i are the set                    *)
(*   {ring_mul R (ring_of_num R p) z | z IN ring_carrier R}; an additive     *)
(*   subgroup Z of R is Z with Z subgroup_of ring_additive_group R.          *)
(* - The family of test domains of BEAL_LM_TEICH_EXTN is a function          *)
(*   e:(B)beal_lm_iota->beal_extn that is valid at EVERY index (the groups   *)
(*   and homomorphisms are needed at every index:                            *)
(*   BEAL_LM_BOSE_IMPL_TEICH_AUX of Beal/beal_bose_slot.ml applies           *)
(*   BEAL_LM_BOSE_IMPL_TEST_PRICE_GAP to them); the equations hold           *)
(*   eventually along beal_lm_u.                                             *)
(* - BEAL_LM_TEICH_INTEGRAL_P and BEAL_LM_TEICH_POW_P are stated for an      *)
(*   arbitrary ring kb in place of the field of a local model, and these     *)
(*   two and BEAL_LM_TEICH_MEM for EVERY i:idx (not only                     *)
(*   i IN ixnums (beal_bose_seed_q p n)): the statements of                  *)
(*   Beal/beal_bose_seed_basic.ml about beal_bose_seed_teich hold for every  *)
(*   argument.                                                               *)
(* - Typing hypotheses: z in the field in BEAL_LM_GOOD_CLOSE; c with values  *)
(*   in beal_lm_r Lm i on ixnums m, Z a subgroup, g z in beal_lm_r Lm i in   *)
(*   BEAL_LM_EXTN_AUX; abelian_group R in BEAL_LM_EXTN_NONEMPTY.             *)
(* - BEAL_LM_CHOOSE_EVENTUALLY: the sets X i are nonempty SUBSETS of one     *)
(*   type, and the chosen function has its values in them.                   *)
(*                                                                           *)
(* Proofs. BEAL_LM_GOOD_SPLIT is MONIC_POLY_EQ_ROOTS_PRODUCT of              *)
(* Library/ringtheory.ml. For BEAL_LM_GOOD_SEP and BEAL_LM_GOOD_CLOSE the    *)
(* absolute value of P at z is the product of the av (z - x i), and the      *)
(* derivative of P at x i is the product of the x i - x j over the other j   *)
(* (lemma BEAL_LM_GOOD_CONTEXT). BEAL_LM_TEICH_ADD_AUX uses the lemma        *)
(* BEAL_LM_FRESHMAN_PRIME_POW (by induction from RING_FRESHMAN_DIVIDES of    *)
(* FLT/wittvectors.ml), applied in the subring beal_lm_o Lm.                 *)
(* BEAL_LM_BRANCHES takes a primitive m-th root of unity of                  *)
(* algebraic_numbers under the embedding of BEAL_LM_HAS_QBAR and shows       *)
(* beal_lm_good for X^m - 1. BEAL_LM_EXTN_NONEMPTY takes for X the additive  *)
(* group of beal_ix_ring (integer_mod_ring m); BEAL_LM_EXTN_AUX gets the     *)
(* subgroup by FINITE_SUBGROUP_OF_SETWISE; BEAL_LM_TEICH_SEP follows from    *)
(* BEAL_LM_TEICH_GOOD and BEAL_LM_GOOD_SEP; BEAL_LM_TEICH_ADD from           *)
(* BEAL_LM_GOOD_CLOSE, BEAL_LM_TEICH_ADD_AUX and BEAL_LM_TEICH_GOOD;         *)
(* BEAL_LM_TEICH_EXTN from BEAL_LM_EXTN_AUX, BEAL_LM_TEICH_ADD, _TEICH_MEM,  *)
(* _TEICH_SEP, _NOT_RED_SUB_MEM_P, _CHOOSE_EVENTUALLY and _EXTN_NONEMPTY.    *)
(* Auxiliary lemmas: BEAL_LM_PRODUCT_EVAL, _PRODUCT_DERIV_EVAL (it is        *)
(* POLY_EVAL_DERIV_RING_PRODUCT_X_MINUS of Library/ring_det.ml),             *)
(* _AV_SETTING (the prime, the lab field, its absolute value and the lab     *)
(* scalars of a local model as one conjunction), _GOOD_CONTEXT, _AV_SUB_ONE, *)
(* _SEED_Q_GE_2, _FRESHMAN_PRIME_POW,                                        *)
(* _MONIC_VAR_POW_SUB_CONST.                                                 *)
(*                                                                           *)
(* Inputs: Beal/beal_local_model.ml (the local model, beal_lm_red,           *)
(* beal_lm_lift, beal_lm_threshold, beal_lm_u); Beal/beal_bose_seed_basic.ml *)
(* (beal_bose_seed_q, beal_bose_seed_teich and their theorems);              *)
(* Beal/beal_lib_ix.ml (beal_ix_ring, for the proof of BEAL_LM_EXTN_NONEMPTY *)
(* only); FLT/wittvectors.ml (RING_FRESHMAN_DIVIDES);                        *)
(* Library/ringtheory.ml, Library/ring_groups.ml,                            *)
(* Library/grouptheory.ml, Tensor/tr_basic.ml through the preludes.          *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 50 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_local_model.ml";;
needs "Beal/beal_bose_seed_basic.ml";;
needs "Beal/beal_lib_ix.ml";;
needs "FLT/wittvectors.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Separated root systems.                                                   *)
(* ------------------------------------------------------------------------- *)

(* x is a separated root system of P on the finite index set D               *)
let beal_lm_good = new_definition
 `beal_lm_good (Lm:beal_lm) (D:idx->bool) (P:(1->num)->B) (x:idx->B) <=>
    FINITE D /\
    P IN ring_carrier (poly_ring (beal_cone_pm_ring (beal_lm_pm Lm)) (:1)) /\
    monic (beal_cone_pm_ring (beal_lm_pm Lm)) P /\
    poly_deg (beal_cone_pm_ring (beal_lm_pm Lm)) P = CARD D /\
    (!i j. i IN D /\ j IN D /\ x i = x j ==> i = j) /\
    (!i. i IN D
         ==> poly_eval (beal_cone_pm_ring (beal_lm_pm Lm)) P (x i) =
             ring_0 (beal_cone_pm_ring (beal_lm_pm Lm))) /\
    (!i. i IN D ==> x i IN beal_lm_o Lm) /\
    (!i. i IN D
         ==> beal_cone_pm_av (beal_lm_pm Lm)
               (poly_eval (beal_cone_pm_ring (beal_lm_pm Lm))
                  (poly_deriv (beal_cone_pm_ring (beal_lm_pm Lm)) P) (x i)) =
             &1)`;;

(* the value at z of the product of the X - x i                              *)
let BEAL_LM_PRODUCT_EVAL = prove
 (`!(k:B ring) D (x:idx->B) z.
        FINITE D /\ (!i. i IN D ==> x i IN ring_carrier k) /\
        z IN ring_carrier k
        ==> poly_eval k (ring_product (poly_ring k (:1)) D
                (\i. poly_sub k (poly_var k one) (poly_const k (x i)))) z =
            ring_product k D (\i. ring_sub k z (x i))`,
  ASM_SMT_TAC[POLY_EVAL_RING_PRODUCT; POLY_X_MINUS_A_IN_CARRIER; RING_PRODUCT_EQ;
    POLY_EVAL_SUB; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST; POLY_EVAL_VAR;
    POLY_EVAL_CONST]);;

(* the derivative of that product at the root x i is the product of the x i  *)
(* - x j over the other j                                                    *)
let BEAL_LM_PRODUCT_DERIV_EVAL = prove
 (`!(k:B ring) D (x:idx->B) i.
        FINITE D /\ (!j. j IN D ==> x j IN ring_carrier k) /\ i IN D
        ==> poly_eval k (poly_deriv k (ring_product (poly_ring k (:1)) D
                (\j. poly_sub k (poly_var k one) (poly_const k (x j)))))
              (x i) =
            ring_product k (D DELETE i) (\j. ring_sub k (x i) (x j))`,
  MATCH_ACCEPT_TAC POLY_EVAL_DERIV_RING_PRODUCT_X_MINUS);;

(* P is the product of the X - x i *)
let BEAL_LM_GOOD_SPLIT = prove
 (`!p (Lm:beal_lm) D P x.
        beal_lm_local_model p Lm /\ beal_lm_good Lm D P x
        ==> P = ring_product
                  (poly_ring (beal_cone_pm_ring (beal_lm_pm Lm)) (:1)) D
                  (\i. poly_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                         (poly_var (beal_cone_pm_ring (beal_lm_pm Lm)) one)
                         (poly_const (beal_cone_pm_ring (beal_lm_pm Lm))
                                     (x i)))`,
  ASM_SMT_TAC[BEAL_LM_FIELD; BEAL_LM_O_SUBRING; subring_of; beal_lm_good;
    MONIC_POLY_EQ_ROOTS_PRODUCT; FIELD_IMP_INTEGRAL_DOMAIN]);;

(* The setting of a local model: its prime, its lab field with the           *)
(* ultrametric absolute value, the absolute value of p, and the lab scalars  *)
let BEAL_LM_AV_SETTING = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm
        ==> prime p /\
            field (beal_cone_pm_ring (beal_lm_pm Lm)) /\
            ~(ring_1 (beal_cone_pm_ring (beal_lm_pm Lm)) =
              ring_0 (beal_cone_pm_ring (beal_lm_pm Lm))) /\
            nonarchimedean_absolute_value (beal_cone_pm_ring (beal_lm_pm Lm))
                                          (beal_cone_pm_av (beal_lm_pm Lm)) /\
            absolute_value (beal_cone_pm_ring (beal_lm_pm Lm))
                           (beal_cone_pm_av (beal_lm_pm Lm)) /\
            beal_cone_pm_av (beal_lm_pm Lm)
              (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p) < &1 /\
            &0 < beal_cone_pm_av (beal_lm_pm Lm)
                   (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p) /\
            (beal_lm_o Lm) subring_of (beal_cone_pm_ring (beal_lm_pm Lm)) /\
            beal_lm_o Lm SUBSET ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm))`,
  ASM_SMT_TAC[BEAL_LM_O_SUBRING; BEAL_LM_PRIME; BEAL_LM_FIELD; FIELD_NONTRIVIAL;
    BEAL_LM_PM; BEAL_CONE_PM_ULTRA; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE;
    BEAL_LM_AV_P_LT; BEAL_LM_AV_P_POS; subring_of]);;

(* what the proofs of BEAL_LM_GOOD_SEP and BEAL_LM_GOOD_CLOSE use: the       *)
(* absolute value of P at z is the product of the av (z - x i), the product  *)
(* of the av (x i - x j) over the other j is 1, and each factor is at most 1 *)
let BEAL_LM_GOOD_CONTEXT = prove
 (`!p (Lm:beal_lm) D P x.
        beal_lm_local_model p Lm /\ beal_lm_good Lm D P x
        ==> field (beal_cone_pm_ring (beal_lm_pm Lm)) /\
            ~(ring_1 (beal_cone_pm_ring (beal_lm_pm Lm)) =
              ring_0 (beal_cone_pm_ring (beal_lm_pm Lm))) /\
            nonarchimedean_absolute_value (beal_cone_pm_ring (beal_lm_pm Lm))
              (beal_cone_pm_av (beal_lm_pm Lm)) /\
            absolute_value (beal_cone_pm_ring (beal_lm_pm Lm))
              (beal_cone_pm_av (beal_lm_pm Lm)) /\
            FINITE D /\
            (!i. i IN D
                 ==> x i IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm))) /\
            (!i j. i IN D /\ j IN D
                   ==> ring_sub (beal_cone_pm_ring (beal_lm_pm Lm)) (x i) (x j)
                       IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
                       &0 <= beal_cone_pm_av (beal_lm_pm Lm)
                              (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                                 (x i) (x j)) /\
                       beal_cone_pm_av (beal_lm_pm Lm)
                         (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                            (x i) (x j)) <= &1) /\
            (!z. z IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm))
                 ==> beal_cone_pm_av (beal_lm_pm Lm)
                       (poly_eval (beal_cone_pm_ring (beal_lm_pm Lm)) P z) =
                     product D
                       (\i. beal_cone_pm_av (beal_lm_pm Lm)
                              (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                                 z (x i)))) /\
            (!i. i IN D
                 ==> product (D DELETE i)
                       (\j. beal_cone_pm_av (beal_lm_pm Lm)
                              (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                                 (x i) (x j))) = &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_AV_SETTING) THEN
  MP_TAC(SPEC_ALL BEAL_LM_GOOD_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_lm_good]) THEN
  ABBREV_TAC `k = beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC `av = beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))` THEN
  SUBGOAL_THEN `!i. i IN D ==> (x:idx->B) i IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[IN_SUBRING_SUB; absolute_value; BEAL_LM_AV_LE_ONE];
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_LM_PRODUCT_EVAL] THEN
    MP_TAC(ISPECL [`k:B ring`; `av:B->real`;
                   `\i:idx. ring_sub k (z:B) ((x:idx->B) i)`; `D:idx->bool`]
      ABSOLUTE_VALUE_RING_PRODUCT) THEN
    ASM_SIMP_TAC[RING_SUB];
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:idx` o check (can (find_term (fun t -> t =
      `poly_deriv (k:B ring)`)) o concl)) THEN
    ASM_SIMP_TAC[BEAL_LM_PRODUCT_DERIV_EVAL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`k:B ring`; `av:B->real`;
                   `\j:idx. ring_sub k ((x:idx->B) i) (x j)`;
                   `D DELETE (i:idx)`]
      ABSOLUTE_VALUE_RING_PRODUCT) THEN
    ASM_SIMP_TAC[RING_SUB; FINITE_DELETE; IN_DELETE]]);;

let BEAL_LM_GOOD_SEP = prove
 (`!p (Lm:beal_lm) D P x i j.
        beal_lm_local_model p Lm /\ beal_lm_good Lm D P x /\
        i IN D /\ j IN D /\ ~(i = j)
        ==> beal_cone_pm_av (beal_lm_pm Lm)
              (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm)) (x i) (x j)) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_GOOD_CONTEXT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `k = beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC `av = beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))` THEN
  STRIP_TAC THEN
  ABBREV_TAC `f = \l:idx. (av:B->real) (ring_sub k ((x:idx->B) i) (x l))` THEN
  SUBGOAL_THEN `!l. l IN D ==> &0 <= (f:idx->real) l /\ f l <= &1`
  ASSUME_TAC THENL [EXPAND_TAC "f" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `product (D DELETE i) (f:idx->real) = &1` ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= product ((D DELETE i) DELETE j) (f:idx->real) /\
    product ((D DELETE i) DELETE j) f <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_POS_LE; PRODUCT_LE_1; FINITE_DELETE; IN_DELETE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(av:B->real) (ring_sub k ((x:idx->B) i) (x j)) = f j`
  SUBST1_TAC THENL [EXPAND_TAC "f" THEN REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:idx`) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(f:idx->real) j`;
                 `product ((D DELETE i) DELETE j) (f:idx->real)`; `&1`]
    REAL_LE_LMUL) THEN
  ASM_SIMP_TAC[PRODUCT_DELETE; FINITE_DELETE; IN_DELETE] THEN ASM_REAL_ARITH_TAC);;

let BEAL_LM_GOOD_CLOSE = prove
 (`!p (Lm:beal_lm) D P x z.
        beal_lm_local_model p Lm /\ beal_lm_good Lm D P x /\
        z IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
        beal_cone_pm_av (beal_lm_pm Lm)
          (poly_eval (beal_cone_pm_ring (beal_lm_pm Lm)) P z) < &1
        ==> ?i. i IN D /\
                beal_cone_pm_av (beal_lm_pm Lm)
                  (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm)) z (x i)) =
                beal_cone_pm_av (beal_lm_pm Lm)
                  (poly_eval (beal_cone_pm_ring (beal_lm_pm Lm)) P z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_GOOD_CONTEXT) THEN
  ASM_SIMP_TAC[] THEN
  UNDISCH_TAC
   `beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))
      (poly_eval (beal_cone_pm_ring (beal_lm_pm Lm)) P (z:B)) < &1` THEN
  ABBREV_TAC `k = beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC `av = beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))` THEN
  DISCH_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `g = \i:idx. (av:B->real) (ring_sub k (z:B) ((x:idx->B) i))` THEN
  SUBGOAL_THEN `(av:B->real) (poly_eval k P (z:B)) = product D (g:idx->real)`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "g" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?i. i IN D /\ (g:idx->real) i < &1`
   (X_CHOOSE_THEN `i:idx` STRIP_ASSUME_TAC)
  THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`; REAL_NOT_LT]) THEN
    SUBGOAL_THEN `product D (\i:idx. &1) <= product D (g:idx->real)` MP_TAC
    THENL
     [MATCH_MP_TAC PRODUCT_LE THEN ASM_SIMP_TAC[REAL_POS];
      REWRITE_TAC[PRODUCT_ONE] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `i:idx` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(av:B->real) (ring_sub k z ((x:idx->B) i)) = g i`
  SUBST1_TAC THENL [EXPAND_TAC "g" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM PRODUCT_DELETE] THEN
  SUBGOAL_THEN `product (D DELETE i) (g:idx->real) = &1`
   (fun th -> REWRITE_TAC[th; REAL_MUL_RID]) THEN
  MATCH_MP_TAC PRODUCT_EQ_1 THEN X_GEN_TAC `j:idx` THEN
  REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
  EXPAND_TAC "g" THEN
  SUBGOAL_THEN
   `(x:idx->B) i IN ring_carrier k /\ x j IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k z ((x:idx->B) j) =
    ring_add k (ring_sub k (x i) (x j)) (ring_sub k z (x i))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(x:idx->B) j IN ring_carrier k` THEN
    UNDISCH_TAC `(x:idx->B) i IN ring_carrier k` THEN
    UNDISCH_TAC `(z:B) IN ring_carrier k` THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  ASM_SMT_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT; RING_SUB;
    BEAL_LM_GOOD_SEP]);;

(* ------------------------------------------------------------------------- *)
(* The Teichmueller letters in a local model.                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_TEICH_INTEGRAL_P = prove
 (`!(ka:A ring) (kb:B ring) emb p n i.
        algebraically_closed_field ka /\ ring_char ka = 0 /\ prime p /\
        ring_homomorphism (ka,kb) emb
        ==> integral_element (integer_ring,kb) (ring_of_int kb)
              (emb (beal_bose_seed_teich ka p n i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `ka:A ring`; `kb:B ring`; `ring_of_int (ka:A ring)`;
    `emb:A->B`; `beal_bose_seed_teich (ka:A ring) p n i`]
   INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
               BEAL_BOSE_SEED_TEICH_INTEGRAL] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC INTEGRAL_ELEMENT_EQ_MAP THEN
  REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_RING_OF_INT]);;

let BEAL_LM_TEICH_POW_P = prove
 (`!(ka:A ring) (kb:B ring) emb p n i.
        algebraically_closed_field ka /\ ring_char ka = 0 /\ prime p /\
        ring_homomorphism (ka,kb) emb
        ==> ring_pow kb (emb (beal_bose_seed_teich ka p n i))
                        (beal_bose_seed_q p n) =
            emb (beal_bose_seed_teich ka p n i)`,
  ASM_SMT_TAC[BEAL_BOSE_SEED_TEICH_POW; RING_HOMOMORPHISM_POW;
    BEAL_BOSE_SEED_TEICH]);;

(* a - 1 has absolute value 1 when a has absolute value below 1              *)
let BEAL_LM_AV_SUB_ONE = prove
 (`!(k:B ring) f a.
        nonarchimedean_absolute_value k f /\ ~(ring_1 k = ring_0 k) /\
        a IN ring_carrier k /\ f a < &1
        ==> f (ring_sub k a (ring_1 k)) = &1`,
  ASM_SMT_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; ABSOLUTE_VALUE_SUB; RING_1;
    NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_STRICT; ABSOLUTE_VALUE_1]);;

let BEAL_LM_SEED_Q_GE_2 = prove
 (`!p n. prime p ==> 2 <= beal_bose_seed_q p n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_bose_seed_q] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  TRANS_TAC LE_TRANS `p EXP 1` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[EXP_1]; REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC]);;

let BEAL_LM_TEICH_GOOD = prove
 (`!p (Lm:beal_lm) (ka:A ring) emb n.
        beal_lm_local_model p Lm /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        ring_homomorphism (ka,beal_cone_pm_ring (beal_lm_pm Lm)) emb
        ==> beal_lm_good Lm (ixnums (beal_bose_seed_q p n))
              (poly_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                 (poly_pow (beal_cone_pm_ring (beal_lm_pm Lm))
                    (poly_var (beal_cone_pm_ring (beal_lm_pm Lm)) one)
                    (beal_bose_seed_q p n))
                 (poly_var (beal_cone_pm_ring (beal_lm_pm Lm)) one))
              (\i. emb (beal_bose_seed_teich ka p n i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_AV_SETTING) THEN
  MP_TAC(SPEC_ALL BEAL_LM_SEED_Q_GE_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. (emb:A->B) (beal_bose_seed_teich ka p n i) IN beal_lm_o Lm /\
        emb (beal_bose_seed_teich ka p n i) IN
        ring_carrier (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) /\
        ring_pow (beal_cone_pm_ring (beal_lm_pm Lm))
                 (emb (beal_bose_seed_teich ka p n i))
                 (beal_bose_seed_q p n) =
        emb (beal_bose_seed_teich ka p n i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_TEICH_INTEGRAL_P; BEAL_LM_MEM_O_OF_IS_INTEGRAL;
     BEAL_LM_TEICH_POW_P];
    ALL_TAC] THEN
  REWRITE_TAC[beal_lm_good; TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS] THEN
  ABBREV_TAC `k = beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC `av = beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC `q = beal_bose_seed_q p n` THEN
  ASM_SIMP_TAC[POLY_VAR_POW_SUB_VAR; MONIC_VAR_POW_SUB_VAR] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_BOSE_SEED_TEICH_INJECTIVE; FIELD_HOMOMORPHISM_IMP_MONOMORPHISM;
      ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; RING_HOMOMORPHISM_1; RING_1;
      ring_monomorphism; BEAL_BOSE_SEED_TEICH];
    ASM_SMT_TAC[POLY_EVAL_SUB; POLY_EVAL_POW; POLY_EVAL_VAR; RING_POLYNOMIAL_POW;
      RING_POLYNOMIAL_VAR; RING_SUB_REFL];
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_DERIV_SUB; RING_POWERSERIES_POW; RING_POWERSERIES_VAR;
      POLY_DERIV_VAR_POW; POLY_DERIV_VAR; POLY_EVAL_SUB; POLY_EVAL_MUL;
      POLY_EVAL_POW; POLY_EVAL_VAR; POLY_EVAL_CONST; RING_POLYNOMIAL_MUL;
      RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST; RING_OF_NUM;
      RING_1] THEN
    MATCH_MP_TAC BEAL_LM_AV_SUB_ONE THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW; ABSOLUTE_VALUE_MUL;
      ABSOLUTE_VALUE_POW] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `(av:B->real) (ring_of_num k q) * &1` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; absolute_value; RING_OF_NUM; REAL_POW_1_LE;
       BEAL_LM_AV_LE_ONE];
      REWRITE_TAC[REAL_MUL_RID] THEN EXPAND_TAC "q" THEN
      REWRITE_TAC[beal_bose_seed_q; RING_OF_NUM_EXP] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; RING_OF_NUM] THEN
      ASM_SIMP_TAC[REAL_POW_1_LT; REAL_LT_IMP_LE; ADD_EQ_0; ARITH_EQ]]]);;

let BEAL_LM_TEICH_MEM = prove
 (`!p (Lm:beal_lm) (ka:A ring) emb n i.
        beal_lm_local_model p Lm /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        ring_homomorphism (ka,beal_cone_pm_ring (beal_lm_pm Lm)) emb
        ==> emb (beal_bose_seed_teich ka p n i) IN beal_lm_o Lm`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_LM_MEM_O_OF_IS_INTEGRAL THEN
  EXISTS_TAC `p:num` THEN ASM_SMT_TAC[BEAL_LM_TEICH_INTEGRAL_P; BEAL_LM_PRIME]);;

let BEAL_LM_TEICH_SEP = prove
 (`!p (Lm:beal_lm) (ka:A ring) emb n i j.
        beal_lm_local_model p Lm /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        ring_homomorphism (ka,beal_cone_pm_ring (beal_lm_pm Lm)) emb /\
        i IN ixnums (beal_bose_seed_q p n) /\
        j IN ixnums (beal_bose_seed_q p n) /\ ~(i = j)
        ==> beal_cone_pm_av (beal_lm_pm Lm)
              (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                 (emb (beal_bose_seed_teich ka p n i))
                 (emb (beal_bose_seed_teich ka p n j))) = &1`,
  ASM_SMT_TAC[BEAL_LM_GOOD_SEP; BEAL_LM_TEICH_GOOD]);;

(* In every ring p divides (x + y)^(p^(m+1)) - (x^(p^(m+1)) + y^(p^(m+1)))   *)
let BEAL_LM_FRESHMAN_PRIME_POW = prove
 (`!(r:A ring) p m x y.
        prime p /\ x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_divides r (ring_of_num r p)
              (ring_sub r (ring_pow r (ring_add r x y) (p EXP (m + 1)))
                 (ring_add r (ring_pow r x (p EXP (m + 1)))
                             (ring_pow r y (p EXP (m + 1)))))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; EXP_1; RING_FRESHMAN_DIVIDES]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`]) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `p EXP (SUC m + 1) = p EXP (m + 1) * p` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `SUC m + 1 = SUC(m + 1)`; EXP] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_MUL; RING_ADD] THEN
  ABBREV_TAC `a = ring_pow r (x:A) (p EXP (m + 1))` THEN
  ABBREV_TAC `b = ring_pow r (y:A) (p EXP (m + 1))` THEN
  ABBREV_TAC `s = ring_pow r (ring_add r (x:A) y) (p EXP (m + 1))` THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier r /\ b IN ring_carrier r /\ s IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"; "s"] THEN ASM_SIMP_TAC[RING_POW; RING_ADD];
    ALL_TAC] THEN
  (* s = a + b modulo p, so s^p = (a + b)^p = a^p + b^p modulo p *)
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `a:A`; `b:A`] RING_FRESHMAN_DIVIDES) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A`; `ring_add r a b:A`; `p:num`]
    RING_DIVIDES_SUB_POW) THEN
  ASM_SIMP_TAC[RING_ADD; PRIME_IMP_NZ] THEN
  MAP_EVERY ABBREV_TAC
   [`t1 = ring_pow r (s:A) p`; `t2 = ring_pow r (ring_add r a (b:A)) p`;
    `t3 = ring_add r (ring_pow r (a:A) p) (ring_pow r b p)`] THEN
  SUBGOAL_THEN
   `(t1:A) IN ring_carrier r /\ t2 IN ring_carrier r /\ t3 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t1"; "t2"; "t3"] THEN
    ASM_SIMP_TAC[RING_POW; RING_ADD];
    ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub r t1 t3:A = ring_add r (ring_sub r t1 t2) (ring_sub r t2 t3)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(t1:A) IN ring_carrier r`; `(t2:A) IN ring_carrier r`;
      `(t3:A) IN ring_carrier r`] THEN
    CONV_TAC RING_RULE;
    ASM_MESON_TAC[RING_DIVIDES_ADD; RING_DIVIDES_TRANS]]);;

let BEAL_LM_TEICH_ADD_AUX = prove
 (`!p (Lm:beal_lm) (ka:A ring) emb n i j.
        beal_lm_local_model p Lm /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        ring_homomorphism (ka,beal_cone_pm_ring (beal_lm_pm Lm)) emb /\
        i IN ixnums (beal_bose_seed_q p n) /\
        j IN ixnums (beal_bose_seed_q p n)
        ==> beal_cone_pm_av (beal_lm_pm Lm)
              (poly_eval (beal_cone_pm_ring (beal_lm_pm Lm))
                 (poly_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                    (poly_pow (beal_cone_pm_ring (beal_lm_pm Lm))
                       (poly_var (beal_cone_pm_ring (beal_lm_pm Lm)) one)
                       (beal_bose_seed_q p n))
                    (poly_var (beal_cone_pm_ring (beal_lm_pm Lm)) one))
                 (ring_add (beal_cone_pm_ring (beal_lm_pm Lm))
                    (emb (beal_bose_seed_teich ka p n i))
                    (emb (beal_bose_seed_teich ka p n j)))) <=
            beal_cone_pm_av (beal_lm_pm Lm)
              (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_AV_SETTING) THEN
  ABBREV_TAC `k = beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC `av = beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC `ci = (emb:A->B) (beal_bose_seed_teich ka p n i)` THEN
  ABBREV_TAC `cj = (emb:A->B) (beal_bose_seed_teich ka p n j)` THEN
  SUBGOAL_THEN
   `(ci:B) IN beal_lm_o Lm /\ cj IN beal_lm_o Lm /\
    ci IN ring_carrier k /\ cj IN ring_carrier k /\
    ring_pow k ci (beal_bose_seed_q p n) = ci /\
    ring_pow k cj (beal_bose_seed_q p n) = cj`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_TEICH_MEM; BEAL_LM_TEICH_POW_P];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_POW; POLY_EVAL_VAR; RING_ADD;
               RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR] THEN
  MP_TAC(ISPECL [`subring_generated k (beal_lm_o (Lm:beal_lm)):B ring`;
                 `p:num`; `n:num`; `ci:B`; `cj:B`]
    BEAL_LM_FRESHMAN_PRIME_POW) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; ring_divides;
    CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
    RING_OF_NUM_SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED] THEN
  ASM_SMT_TAC[beal_bose_seed_q; ABSOLUTE_VALUE_MUL; REAL_MUL_RID;
    REAL_LE_LMUL; BEAL_LM_AV_LE_ONE]);;

(* An element integral over the integers is algebraic over the prime field   *)
(* (the step inside the proof of BEAL_LM_MEM_O_OF_IS_INTEGRAL): a lemma of   *)
(* the proof of BEAL_LM_TEICH_ADD                                            *)
let BEAL_LM_IS_ALGEBRAIC_OF_IS_INTEGRAL = prove
 (`!(k:B ring) x.
        field k /\ integral_element (integer_ring,k) (ring_of_int k) x
        ==> algebraic_over (subfield_generated k {},k) I x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC;
    FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `k:B ring`; `ring_of_int (k:B ring)`;
    `ring_carrier (subfield_generated (k:B ring) {})`; `x:B`]
   INTEGRAL_ELEMENT_OVER_SUBRING) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                  SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[RING_OF_INT;
    RING_OF_INT_SUBFIELD_GENERATED]);;

let BEAL_LM_TEICH_ADD = prove
 (`!p (Lm:beal_lm) (ka:A ring) emb n i j.
        beal_lm_local_model p Lm /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        ring_homomorphism (ka,beal_cone_pm_ring (beal_lm_pm Lm)) emb /\
        i IN ixnums (beal_bose_seed_q p n) /\
        j IN ixnums (beal_bose_seed_q p n)
        ==> ?l y. l IN ixnums (beal_bose_seed_q p n) /\
                  y IN beal_lm_o Lm /\
                  ring_add (beal_cone_pm_ring (beal_lm_pm Lm))
                    (emb (beal_bose_seed_teich ka p n i))
                    (emb (beal_bose_seed_teich ka p n j)) =
                  ring_add (beal_cone_pm_ring (beal_lm_pm Lm))
                    (emb (beal_bose_seed_teich ka p n l))
                    (ring_mul (beal_cone_pm_ring (beal_lm_pm Lm))
                       (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p)
                       y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_AV_SETTING) THEN
  MP_TAC(SPEC_ALL BEAL_LM_TEICH_ADD_AUX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_TEICH_GOOD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `k = beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC `av = beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC `cc = \l:idx. (emb:A->B) (beal_bose_seed_teich ka p n l)` THEN
  SUBGOAL_THEN
   `!l. integral_element (integer_ring,k) (ring_of_int k) ((cc:idx->B) l) /\
        cc l IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER; BEAL_LM_TEICH_INTEGRAL_P];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. (emb:A->B) (beal_bose_seed_teich ka p n l) = cc l`
   (fun th -> REWRITE_TAC[th] THEN RULE_ASSUM_TAC(REWRITE_RULE[th]))
  THENL [EXPAND_TAC "cc" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `ixnums (beal_bose_seed_q p n)`;
    `poly_sub k (poly_pow k (poly_var k one) (beal_bose_seed_q p n))
               (poly_var (k:B ring) one)`;
    `cc:idx->B`; `ring_add k ((cc:idx->B) i) (cc j)`] BEAL_LM_GOOD_CLOSE) THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:idx` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `w = ring_sub k (ring_add k ((cc:idx->B) i) (cc j)) (cc l)` THEN
  ABBREV_TAC `pk = ring_of_num (k:B ring) p` THEN
  SUBGOAL_THEN `(pk:B) IN ring_carrier k /\ ~(pk = ring_0 k) /\
                (w:B) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM; RING_SUB; RING_ADD; ABSOLUTE_VALUE_0];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`l:idx`; `ring_div k (w:B) pk`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_LM_MEM_O_OF_ALG THEN EXISTS_TAC `p:num` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV; REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_DIV THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_LM_IS_ALGEBRAIC_OF_IS_INTEGRAL; INTEGRAL_ELEMENT_SUB;
       RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGRAL_ELEMENT_ADD];
      ASM_SMT_TAC[ALGEBRAIC_OVER_IMAGE; FIELD_EXTENSION_SUBFIELD_GENERATED;
        RING_OF_NUM; I_THM; RING_OF_NUM_SUBFIELD_GENERATED]];
    REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL [`k:B ring`; `pk:B`] FIELD_MUL_RINV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "w" THEN
    RING_TAC THEN
    ASM_SIMP_TAC[RING_INV; RING_ADD]]);;

(* ------------------------------------------------------------------------- *)
(* Residue-separated roots of unity.                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_MONIC_VAR_POW_SUB_CONST = prove
 (`!(r:A ring) n c.
        ~(ring_1 r = ring_0 r) /\ c IN ring_carrier r /\ ~(n = 0)
        ==> monic r (poly_sub r (poly_pow r (poly_var r one) n)
                                (poly_const r c))`,
  ASM_SMT_TAC[monic; POLY_VAR_POW_SUB_CONST; COEFF_POLY_SUB; COEFF_POLY_VARPOW;
    COEFF_POLY_CONST; RING_SUB_RZERO; RING_1]);;

(* Residue-separated roots for the power-root branching argument             *)
let BEAL_LM_BRANCHES = prove
 (`!p (Lm:beal_lm) m.
        beal_lm_local_model p Lm /\ 0 < m /\
        beal_cone_pm_av (beal_lm_pm Lm)
          (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) m) = &1
        ==> ?x. (!i. i IN ixnums m ==> x i IN beal_lm_o Lm) /\
                (!i. i IN ixnums m
                     ==> ring_pow (beal_cone_pm_ring (beal_lm_pm Lm))
                                  (x i) m =
                         ring_1 (beal_cone_pm_ring (beal_lm_pm Lm))) /\
                (!i j. i IN ixnums m /\ j IN ixnums m /\ ~(i = j)
                       ==> beal_cone_pm_av (beal_lm_pm Lm)
                             (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                                       (x i) (x j)) = &1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_LM_AV_SETTING) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `h:complex->B` o MATCH_MP BEAL_LM_HAS_QBAR) THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`algebraic_numbers`; `m:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_NUMBERS;
                  RING_CHAR_ALGEBRAIC_NUMBERS; DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  ABBREV_TAC `k = beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC `av = beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC
   `x = \i:idx. (h:complex->B)
                 (ring_pow algebraic_numbers z (@a. i = Ixn a))` THEN
  SUBGOAL_THEN
   `!a. (x:idx->B) (Ixn a) = h (ring_pow algebraic_numbers z a)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow algebraic_numbers z m = ring_1 algebraic_numbers`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (x:idx->B) (Ixn a) IN ring_carrier k /\
        ring_pow k (x (Ixn a)) m = ring_1 k`
  (LABEL_TAC "xm") THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th); RING_POW]) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RING_POW];
      ASM_SMT_TAC[RING_POW_MUL; RING_POW_ONE;
        RING_HOMOMORPHISM_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_lm_good (Lm:beal_lm) (ixnums m)
      (poly_sub k (poly_pow k (poly_var k one) m) (poly_const k (ring_1 k)))
      (x:idx->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_lm_good; TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS;
      POLY_VAR_POW_SUB_CONST; BEAL_LM_MONIC_VAR_POW_SUB_CONST; RING_1;
      TR_BASIC_IN_IXNUMS] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_POW_EQ_LT; FIELD_HOMOMORPHISM_IMP_MONOMORPHISM;
       FIELD_ALGEBRAIC_NUMBERS; RING_HOMOMORPHISM_1; ring_monomorphism;
       RING_POW];
      ASM_SMT_TAC[POLY_EVAL_SUB; POLY_EVAL_POW; POLY_EVAL_VAR; POLY_EVAL_CONST;
        RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST; RING_1;
        RING_SUB_REFL];
      ASM_SMT_TAC[BEAL_LM_MEM_O_OF_IS_INTEGRAL; BEAL_BOSE_SEED_FIN_ORDER_INTEGRAL];
      X_GEN_TAC `i:idx` THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
      REMOVE_THEN "xm" (MP_TAC o SPEC `a:num`) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `c = (h:complex->B) (ring_pow algebraic_numbers z a)` THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(av:B->real) c = &1` ASSUME_TAC THENL
       [ASM_SMT_TAC[ABSOLUTE_VALUE_POW; ABSOLUTE_VALUE_1; REAL_POW_EQ_1_IMP;
         absolute_value];
        ALL_TAC] THEN
      ASM_SIMP_TAC[POLY_DERIV_SUB; RING_POWERSERIES_POW; RING_POWERSERIES_VAR;
        RING_POWERSERIES_CONST; POLY_DERIV_VAR_POW; POLY_DERIV_CONST; RING_1;
        POLY_EVAL_SUB; POLY_EVAL_MUL; POLY_EVAL_POW; POLY_EVAL_VAR; POLY_EVAL_CONST;
        POLY_EVAL_0; RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
        RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_0; RING_OF_NUM; RING_SUB_RZERO;
        RING_MUL; RING_POW; ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; REAL_MUL_LID;
        REAL_POW_ONE]];
    ALL_TAC] THEN
  EXISTS_TAC `x:idx->B` THEN ASM_SMT_TAC[beal_lm_good; BEAL_LM_GOOD_SEP]);;

(* ------------------------------------------------------------------------- *)
(* Test domains for capacity from a finite group.                            *)
(* ------------------------------------------------------------------------- *)

(* The type of the data of a test domain: (X with its group structure, f, Y, *)
(* equiv, noise)                                                             *)
new_type_abbrev("beal_extn",
 `:(idx)group#(idx->idx)#(idx->bool)#(idx->idx)#(idx->idx)`);;

(* The accessors *)
let beal_lm_extn_x = new_definition
 `beal_lm_extn_x (e:beal_extn) = FST e`;;

let beal_lm_extn_f = new_definition
 `beal_lm_extn_f (e:beal_extn) = FST(SND e)`;;

let beal_lm_extn_y = new_definition
 `beal_lm_extn_y (e:beal_extn) = FST(SND(SND e))`;;

let beal_lm_extn_equiv = new_definition
 `beal_lm_extn_equiv (e:beal_extn) = FST(SND(SND(SND e)))`;;

let beal_lm_extn_noise = new_definition
 `beal_lm_extn_noise (e:beal_extn) = SND(SND(SND(SND e)))`;;

(* A test domain that decomposes as a list of labels plus a small-noise      *)
(* coordinate                                                                *)
let beal_lm_extn = new_definition
 `beal_lm_extn (R:(idx)group) (m:num) (e:beal_extn) <=>
    abelian_group (beal_lm_extn_x e) /\
    FINITE (group_carrier (beal_lm_extn_x e)) /\
    group_homomorphism (beal_lm_extn_x e,R) (beal_lm_extn_f e) /\
    FINITE (beal_lm_extn_y e) /\
    ~(beal_lm_extn_y e = {}) /\
    BIJ (beal_lm_extn_equiv e) (ixprod (ixnums m) (beal_lm_extn_y e))
        (group_carrier (beal_lm_extn_x e)) /\
    (!y. y IN beal_lm_extn_y e ==> beal_lm_extn_noise e y IN group_carrier R)`;;

(* The accessors at a tuple *)
let BEAL_LM_EXTN_MK = prove
 (`!(G:(idx)group) (f:idx->idx) (Y:idx->bool) (eq:idx->idx) (nz:idx->idx).
        beal_lm_extn_x (G,f,Y,eq,nz) = G /\
        beal_lm_extn_f (G,f,Y,eq,nz) = f /\
        beal_lm_extn_y (G,f,Y,eq,nz) = Y /\
        beal_lm_extn_equiv (G,f,Y,eq,nz) = eq /\
        beal_lm_extn_noise (G,f,Y,eq,nz) = nz`,
  REWRITE_TAC[beal_lm_extn_x; beal_lm_extn_f; beal_lm_extn_y;
              beal_lm_extn_equiv; beal_lm_extn_noise]);;

let BEAL_LM_EXTN_NONEMPTY = prove
 (`!(R:(idx)group) m. abelian_group R /\ ~(m = 0)
                      ==> ?e. beal_lm_extn R m e`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `(ring_additive_group (beal_ix_ring (integer_mod_ring m)),
     (\x:idx. group_id (R:(idx)group)),{ixunit},ixfst,
     (\y:idx. group_id (R:(idx)group))):beal_extn` THEN
  ASM_SIMP_TAC[beal_lm_extn; BEAL_LM_EXTN_MK; ABELIAN_RING_ADDITIVE_GROUP;
    RING_ADDITIVE_GROUP; GROUP_HOMOMORPHISM_TRIVIAL; FINITE_SING; NOT_INSERT_EMPTY;
    GROUP_ID; BEAL_IX_RING_CARRIER; FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING;
    TR_BASIC_FINITE_IXNUMS; BIJ; INJ; SURJ; TR_BASIC_IN_IXPROD; IN_SING] THEN
  SMT_TAC[TR_BASIC_IXPAIR]);;

let BEAL_LM_EXTN_AUX = prove
 (`!p (Lm:beal_lm) i m c Z g.
        beal_lm_local_model p Lm /\
        (!j. j IN ixnums m ==> c j IN ring_carrier (beal_lm_r Lm i)) /\
        Z subgroup_of ring_additive_group (beal_lm_r Lm i) /\
        (?j. j IN ixnums m /\ c j = ring_0 (beal_lm_r Lm i)) /\
        (!x y. x IN ixnums m /\ y IN ixnums m
               ==> ?z. z IN ixnums m /\
                       ring_sub (beal_lm_r Lm i)
                         (ring_add (beal_lm_r Lm i) (c x) (c y)) (c z) IN Z) /\
        (!x y. x IN ixnums m /\ y IN ixnums m /\ ~(x = y)
               ==> ~(ring_sub (beal_lm_r Lm i) (c x) (c y) IN Z)) /\
        (!z. z IN Z
             ==> g z IN ring_carrier (beal_lm_r Lm i) /\
                 ring_mul (beal_lm_r Lm i)
                   (ring_of_num (beal_lm_r Lm i) p) (g z) = z)
        ==> ?e. beal_lm_extn (ring_additive_group (beal_lm_r Lm i)) m e /\
                (!j. j IN ixnums m
                     ==> c j IN IMAGE (beal_lm_extn_f e)
                                      (group_carrier (beal_lm_extn_x e))) /\
                (!j y. j IN ixnums m /\ y IN beal_lm_extn_y e
                       ==> beal_lm_extn_f e
                             (beal_lm_extn_equiv e (ixpair j y)) =
                           ring_add (beal_lm_r Lm i) (c j)
                             (ring_mul (beal_lm_r Lm i)
                                (ring_of_num (beal_lm_r Lm i) p)
                                (beal_lm_extn_noise e y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cR")
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `j0:idx` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "hadd") (CONJUNCTS_THEN2 (LABEL_TAC "hinj")
       (LABEL_TAC "hg"))))))) THEN
  REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_FINITE) THEN
  ABBREV_TAC `R = beal_lm_r (Lm:beal_lm) i` THEN
  ABBREV_TAC `r = \a:idx. ring_add R ((c:idx->idx) (ixfst a)) (ixsnd a)` THEN
  ABBREV_TAC `H = IMAGE (r:idx->idx) (ixprod (ixnums m) Z)` THEN
  SUBGOAL_THEN `FINITE (Z:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j z. (r:idx->idx) (ixpair j z) = ring_add R (c j) z`
  ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[TR_BASIC_IXPAIR]; ALL_TAC] THEN
  SUBGOAL_THEN `(H:idx->bool) subgroup_of ring_additive_group R`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_additive_group (R:(idx)ring)`; `H:idx->bool`]
      FINITE_SUBGROUP_OF_SETWISE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FINITE_IMAGE; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; group_setmul] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "H" THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; TR_BASIC_FORALL_IN_IXPROD; RING_ADD];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `(r:idx->idx) (ixpair j0 (ring_0 R))` THEN
      ASM_SMT_TAC[FUN_IN_IMAGE; TR_BASIC_IXPAIR_IN_IXPROD];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN EXPAND_TAC "H" THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
                  TR_BASIC_FORALL_IN_IXPROD] THEN
      ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:idx` THEN DISCH_TAC THEN X_GEN_TAC `a:idx` THEN
      DISCH_TAC THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
      X_GEN_TAC `b:idx` THEN DISCH_TAC THEN
      USE_THEN "hadd" (MP_TAC o SPECL [`x:idx`; `y:idx`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:idx` STRIP_ASSUME_TAC) THEN
      EXPAND_TAC "H" THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `ixpair z (ring_add R (ring_add R
           (ring_sub R (ring_add R ((c:idx->idx) x) (c y)) (c z)) a) b)` THEN
      ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD] THEN
      RING_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `(subgroup_generated (ring_additive_group R) H,(\x:idx. x),Z,r,g):beal_extn` THEN
  ASM_SIMP_TAC[beal_lm_extn; BEAL_LM_EXTN_MK; IMAGE_ID;
    CARRIER_SUBGROUP_GENERATED_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
    ABELIAN_RING_ADDITIVE_GROUP; GROUP_HOMOMORPHISM_INCLUSION;
    RING_ADDITIVE_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS];
    ASM SET_TAC[];
    EXPAND_TAC "H" THEN REWRITE_TAC[BIJ; INJ; SURJ; FORALL_IN_IMAGE; IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [MESON_TAC[];
      ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
        TR_BASIC_IXPAIR] THEN
      X_GEN_TAC `x:idx` THEN DISCH_TAC THEN X_GEN_TAC `a:idx` THEN
      DISCH_TAC THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
      X_GEN_TAC `b:idx` THEN DISCH_TAC THEN
      DISCH_TAC THEN ASM_CASES_TAC `x:idx = y` THENL
       [UNDISCH_TAC `ring_add R ((c:idx->idx) x) a = ring_add R (c y) b` THEN
        ASM_SIMP_TAC[RING_ADD_LCANCEL];
        USE_THEN "hinj" (MP_TAC o SPECL [`x:idx`; `y:idx`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC(TAUT `b ==> ~b ==> c`) THEN
        SUBGOAL_THEN
         `ring_sub R ((c:idx->idx) x) (c y) = ring_add R b (ring_neg R a)`
        SUBST1_TAC THENL
         [UNDISCH_TAC
           `ring_add R ((c:idx->idx) x) a = ring_add R (c y) b` THEN
          RING_TAC THEN
          ASM_SIMP_TAC[];
          ASM_SIMP_TAC[]]];
      MESON_TAC[];
      MESON_TAC[]];
    ASM_SMT_TAC[IN_IMAGE; TR_BASIC_IXPAIR_IN_IXPROD; RING_ADD_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Separation of residues.                                                   *)
(* ------------------------------------------------------------------------- *)

(* Distinct residues in the stage subring remain distinct modulo p times the *)
(* lab                                                                       *)
let BEAL_LM_NOT_RED_SUB_MEM_P = prove
 (`!p (Lm:beal_lm) i x y.
        beal_lm_local_model p Lm /\
        x IN beal_lm_s Lm i /\ y IN beal_lm_s Lm i /\
        beal_cone_pm_av (beal_lm_pm Lm)
          (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm)) x y) = &1
        ==> ~(ring_sub (beal_lm_r Lm i)
                (beal_lm_red Lm i x) (beal_lm_red Lm i y) IN
              {ring_mul (beal_lm_r Lm i) (ring_of_num (beal_lm_r Lm i) p) z |
               z | z IN ring_carrier (beal_lm_r Lm i)})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `z:idx` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_ULTRA o
    MATCH_MP BEAL_LM_PM) THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_S_SUBRING) THEN
  REWRITE_TAC[subring_of; SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) p IN
    beal_lm_s Lm i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM; BEAL_LM_S_CARRIER; RING_OF_NUM_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_lm_lift (Lm:beal_lm) i z IN beal_lm_s Lm i`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_LM_LIFT_MEM]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_LM_THRESHOLD_LT) THEN
  MP_TAC(SPEC_ALL BEAL_LM_AV_P_LT) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `z:idx`]
    BEAL_LM_LIFT_AV) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`;
                 `ring_sub (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) x y`;
                 `ring_mul (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))
                    (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p)
                    (beal_lm_lift Lm i z)`] BEAL_LM_RED_EQ_IFF) THEN
  ASM_SIMP_TAC[BEAL_LM_RED_SUB; BEAL_LM_RED_MUL; BEAL_LM_RED_NAT_CAST;
               BEAL_LM_RED_LIFT; ring_sub] THEN
  REWRITE_TAC[GSYM ring_sub] THEN
  ABBREV_TAC `k = beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC `av = beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC `w = beal_lm_lift (Lm:beal_lm) i z` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`k:B ring`; `av:B->real`; `ring_sub k (x:B) y`;
                 `ring_mul k (ring_of_num k p) (w:B)`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_STRICT) THEN
  MP_TAC(ISPECL [`k:B ring`; `av:B->real`; `ring_of_num k p:B`]
    ABSOLUTE_VALUE_POS) THEN
  ASM_SIMP_TAC[RING_SUB; ABSOLUTE_VALUE_MUL] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `av (ring_of_num k p:B) * av (w:B) < &1` ASSUME_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `av (ring_of_num k p:B) * &1` THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_MUL_RID];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let BEAL_LM_SEP_LIFT_RED = prove
 (`!p (Lm:beal_lm) i x y.
        beal_lm_local_model p Lm /\
        x IN beal_lm_s Lm i /\ y IN beal_lm_s Lm i /\
        beal_cone_pm_av (beal_lm_pm Lm)
          (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm)) x y) = &1
        ==> beal_cone_pm_av (beal_lm_pm Lm)
              (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                 (beal_lm_lift Lm i (beal_lm_red Lm i x))
                 (beal_lm_lift Lm i (beal_lm_red Lm i y))) = &1`,
  REPEAT GEN_TAC THEN INTRO_TAC "lm xs ys sep" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_PM_ULTRA o
    MATCH_MP BEAL_LM_PM) THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_S_SUBRING) THEN
  REWRITE_TAC[subring_of; SUBSET] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_THRESHOLD_LT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_LIFT_RED_SUB) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `y:B`]
    BEAL_LM_LIFT_RED_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = beal_lm_lift (Lm:beal_lm) i (beal_lm_red Lm i x)` THEN
  ABBREV_TAC `b = beal_lm_lift (Lm:beal_lm) i (beal_lm_red Lm i y)` THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC `k = beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC `av = beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))` THEN
  SUBGOAL_THEN
   `(x:B) IN ring_carrier k /\ y IN ring_carrier k /\
    a IN ring_carrier k /\ b IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_LM_LIFT_MEM; BEAL_LM_RED]; ALL_TAC] THEN
  MP_TAC(RING_RULE
   `ring_sub k (a:B) b =
    ring_add k (ring_sub k x y)
               (ring_sub k (ring_sub k a x) (ring_sub k b y))`) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "sep" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  MP_TAC(ISPECL [`k:B ring`; `av:B->real`; `ring_sub k (a:B) x`;
                 `ring_sub k (b:B) y`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE) THEN
  ASM_SIMP_TAC[RING_SUB] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The extension of the Teichmueller labels.                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_CHOOSE_EVENTUALLY = prove
 (`!(u:(Z)net) (X:Z->W->bool) P.
        (!i. ~(X i = {})) /\
        eventually (\i. ?x. x IN X i /\ P i x) u
        ==> ?x. (!i. x i IN X i) /\ eventually (\i. P i (x i)) u`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\i:Z. if ?x:W. x IN X i /\ P i x then @x. x IN X i /\ P i x
          else @x. x IN X i` THEN
  ASM_SMT_TAC[EVENTUALLY_MONO]);;

(* Extend Teichmueller labels by a small noise coordinate                    *)
let BEAL_LM_TEICH_EXTN = prove
 (`!p (Lm:beal_lm) (ka:A ring) emb n.
        beal_lm_local_model p Lm /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        ring_homomorphism (ka,beal_cone_pm_ring (beal_lm_pm Lm)) emb
        ==> ?e. (!i. beal_lm_extn (ring_additive_group (beal_lm_r Lm i))
                                  (beal_bose_seed_q p n) (e i)) /\
                eventually
                 (\i. (!j. j IN ixnums (beal_bose_seed_q p n)
                           ==> beal_lm_red Lm i
                                 (emb (beal_bose_seed_teich ka p n j)) IN
                               IMAGE (beal_lm_extn_f (e i))
                                     (group_carrier (beal_lm_extn_x (e i)))) /\
                      (!j y. j IN ixnums (beal_bose_seed_q p n) /\
                             y IN beal_lm_extn_y (e i)
                             ==> beal_lm_extn_f (e i)
                                   (beal_lm_extn_equiv (e i) (ixpair j y)) =
                                 ring_add (beal_lm_r Lm i)
                                   (beal_lm_red Lm i
                                      (emb (beal_bose_seed_teich ka p n j)))
                                   (ring_mul (beal_lm_r Lm i)
                                      (ring_of_num (beal_lm_r Lm i) p)
                                      (beal_lm_extn_noise (e i) y))))
                 beal_lm_u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PRIME) THEN
  MP_TAC(ISPECL
   [`beal_lm_u:((B)beal_lm_iota)net`;
    `\i:(B)beal_lm_iota.
        {e | beal_lm_extn (ring_additive_group (beal_lm_r (Lm:beal_lm) i))
                          (beal_bose_seed_q p n) e}`;
    `\(i:(B)beal_lm_iota) (e:beal_extn).
        (!j. j IN ixnums (beal_bose_seed_q p n)
             ==> beal_lm_red (Lm:beal_lm) i
                   ((emb:A->B) (beal_bose_seed_teich ka p n j)) IN
                 IMAGE (beal_lm_extn_f e)
                       (group_carrier (beal_lm_extn_x e))) /\
        (!j y. j IN ixnums (beal_bose_seed_q p n) /\
               y IN beal_lm_extn_y e
               ==> beal_lm_extn_f e (beal_lm_extn_equiv e (ixpair j y)) =
                   ring_add (beal_lm_r Lm i)
                     (beal_lm_red Lm i (emb (beal_bose_seed_teich ka p n j)))
                     (ring_mul (beal_lm_r Lm i)
                        (ring_of_num (beal_lm_r Lm i) p)
                        (beal_lm_extn_noise e y)))`]
   BEAL_LM_CHOOSE_EVENTUALLY) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN ASM_SMT_TAC[MEMBER_NOT_EMPTY; BEAL_LM_EXTN_NONEMPTY;
     ABELIAN_RING_ADDITIVE_GROUP; BEAL_BOSE_SEED_Q_NE_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `ka:A ring`; `emb:A->B`; `n:num`]
    BEAL_LM_TEICH_ADD) THEN
  ASM_REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`kk:idx->idx->idx`; `zz:idx->idx->B`] THEN
  DISCH_THEN(LABEL_TAC "add") THEN
  SUBGOAL_THEN `Ixn 0 IN ixnums (beal_bose_seed_q p n)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXNUMS; BEAL_BOSE_SEED_ONE_LT_Q];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
     (\i:(B)beal_lm_iota.
        (!j. j IN ixnums (beal_bose_seed_q p n)
             ==> (emb:A->B) (beal_bose_seed_teich ka p n j) IN
                 beal_lm_s (Lm:beal_lm) i) /\
        (!a. a IN ixprod (ixnums (beal_bose_seed_q p n))
                         (ixnums (beal_bose_seed_q p n))
             ==> (zz:idx->idx->B) (ixfst a) (ixsnd a) IN beal_lm_s Lm i))
     beal_lm_u`
  MP_TAC THENL
   [SUBGOAL_THEN `~(ixnums (beal_bose_seed_q p n) = {})` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[EVENTUALLY_AND; EVENTUALLY_FORALL; TR_BASIC_FINITE_IXNUMS;
      TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY; TR_BASIC_FORALL_IN_IXPROD;
      TR_BASIC_IXPAIR; BEAL_LM_EVENTUALLY_MEM_S; BEAL_LM_TEICH_MEM];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:(B)beal_lm_iota` THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_LM_EXTN_AUX THEN MAP_EVERY EXISTS_TAC [`{ring_mul (beal_lm_r
    (Lm:beal_lm) i) (ring_of_num (beal_lm_r Lm i) p) z | z | z IN ring_carrier
    (beal_lm_r Lm i)}`; `\z:idx. @w. w IN ring_carrier (beal_lm_r (Lm:beal_lm) i) /\
    ring_mul (beal_lm_r Lm i) (ring_of_num (beal_lm_r Lm i) p) w = z`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_S_SUBRING) THEN
  REWRITE_TAC[subring_of; SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) p IN
    beal_lm_s Lm i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM; BEAL_LM_S_CARRIER; RING_OF_NUM_SUBRING_GENERATED];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_RED];
    REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_GSPEC;
                  IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      ASM_SMT_TAC[RING_MUL; RING_OF_NUM; RING_0; RING_NEG; RING_ADD;
        RING_MUL_RZERO; RING_MUL_RNEG; RING_ADD_LDISTRIB];
    EXISTS_TAC `Ixn 0` THEN ASM_SMT_TAC[BEAL_BOSE_SEED_TEICH_ZERO;
      RING_HOMOMORPHISM_0; BEAL_LM_RED_ZERO];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "add" (MP_TAC o SPECL [`x:idx`; `y:idx`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      EXISTS_TAC `(kk:idx->idx->idx) x y` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `beal_lm_red (Lm:beal_lm) i ((zz:idx->idx->B) x y)` THEN
      CONJ_TAC THENL [ASM_SMT_TAC[BEAL_LM_RED]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM BEAL_LM_RED_ADD] THEN
      ASM_SIMP_TAC[BEAL_LM_RED_ADD; BEAL_LM_RED_MUL; BEAL_LM_RED_NAT_CAST] THEN
      MATCH_MP_TAC(RING_RULE `ring_sub r (ring_add r a b) a = (b:idx)`) THEN
      ASM_SMT_TAC[BEAL_LM_RED; RING_MUL; RING_OF_NUM];
    ASM_SMT_TAC[BEAL_LM_NOT_RED_SUB_MEM_P; BEAL_LM_TEICH_SEP];
    ASM_SMT_TAC[]]);;

type_invention_error := false;;
