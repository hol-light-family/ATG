(* ========================================================================= *)
(* The placement of a prism with the lifting properties in the stage rings   *)
(* of a scaled model: a coefficient map from the ring of the prism to the    *)
(* frame rings that is compatible with the global literals, sends            *)
(* Teichmuller elements to Teichmuller elements of sections, and whose       *)
(* values at the kernel generators eta are killed by the ghost evaluations.  *)
(*                                                                           *)
(*   beal_jets_build_placed k v e av Z b P C                                 *)
(*                               the three conditions on a coefficient map C *)
(*                               (BEAL_JETS_BUILD_PLACED_COMPATIBILITY,      *)
(*                               _PLACED_TEICH, _PLACED_ETA)                 *)
(*   beal_jets_build_section_hom k v e av Z                                  *)
(*                               the germ of the sections                    *)
(*                               (BEAL_JETS_BUILD_SECTION_HOM: a ring        *)
(*                               homomorphism)                               *)
(*   beal_jets_build_section_red k v e av Z m                                *)
(*                               the sections reduced modulo m, as germs of  *)
(*                               cosets (BEAL_JETS_BUILD_SECTION_RED: a ring *)
(*                               homomorphism; _SECTION_RED_DEF)             *)
(*   beal_jets_build_placed_germ k v e av Z b P ph                           *)
(*                               the two conditions on a homomorphism ph     *)
(*                               into the germs of the frame rings: its      *)
(*                               values on the constants and on the          *)
(*                               Teichmuller elements                        *)
(*                               (BEAL_JETS_BUILD_EXISTS_GERM: one exists)   *)
(*   beal_jets_build_eval_hom k v e av Z b P i                               *)
(*                               the evaluation at a slot, reduced modulo    *)
(*                               p ^ n in the sections, as germs of Q        *)
(*                               (BEAL_JETS_BUILD_EVAL_HOM: a ring           *)
(*                               homomorphism; _EVAL_HOM_DEF, _EVAL_GERM)    *)
(*   BEAL_JETS_BUILD_PLACE       a coefficient map with the three conditions *)
(*                               exists                                      *)
(*                                                                           *)
(* Encoding (Beal/beal_jets_stage_rings.ml, Beal/beal_jets_prism.ml,         *)
(* Beal/beal_jets_prism_lift.ml, Beal/beal_jets_witt_germ.ml,                *)
(* Beal/beal_lib_fontaine.ml).                                               *)
(* - Z, b, p as in Beal/beal_jets_stage_rings.ml; in the comments n is       *)
(*   beal_jets_budget_n b, and X, Q, T are the rings on codes                *)
(*   beal_jets_build_x k v Z b z, beal_jets_build_q k v Z b z,               *)
(*   beal_jets_build_t k v Z n z of that file. The place datum (e,av) of     *)
(*   Beal/beal_scaled_model_padic.ml: C_p is pbeal_cp av, the ring on its    *)
(*   closed unit ball is beal_font_oc av, the section of zz at the stage z   *)
(*   is beal_sm_sec k v e av Z zz z. The prism is P:beal_prism with          *)
(*   beal_jets_prism k p av P.                                               *)
(* - A coefficient map is C:R->beal_sm_iota->idx with the hypothesis         *)
(*   beal_jets_coeff (beal_sm_uu Z) (beal_jets_prism_ring P)                 *)
(*   (beal_jets_build_x k v Z b) C (Beal/beal_jet_bounds_frame.ml); the      *)
(*   predicate beal_jets_build_placed has the three conditions only. In the  *)
(*   existential of BEAL_JETS_BUILD_PLACE the typing of C is inside.         *)
(* - The branch of ta is beal_jets_emb k e ta                                *)
(*   (Beal/beal_jet_bounds_lower.ml), for ta in the Galois group; a slot is  *)
(*   i IN beal_jets_slot k.                                                  *)
(* - The logarithm of the norm of the nonzero zz is                          *)
(*   log (pbeal_cnorm av zz); the normalized valuation of x at the slot i    *)
(*   is beal_jets_prism_w p av P i x (Beal/beal_jets_prism.ml).              *)
(* - The ring of germs of a family Y of rings is                             *)
(*   beal_jets_germ_ring (beal_sm_uu Z) Y, the germ of a family is           *)
(*   beal_jets_germ_ring_mk, the map of germs induced by a family of         *)
(*   homomorphisms is beal_jets_germ_ring_map                                *)
(*   (Beal/beal_jets_witt_germ.ml). The germ rings of this file: of the      *)
(*   stage rings \z. beal_sm_r Z z, of the quotients                         *)
(*   \z. beal_jets_red m (beal_sm_r Z z) (COSETS: the ring b of              *)
(*   BEAL_JETS_PRISM_LIFTS_LIFT), of X and of Q (on codes).                  *)
(*   beal_jets_build_eval_hom composes the section into the germs of the     *)
(*   cosets with the germ map of the code of Q.                              *)
(* - The lifting properties of the prism: the predicate                      *)
(*   beal_jets_prism_lifts k p av P at the three types the proofs use        *)
(*   (Beal/beal_jets_prism_lift.ml): BEAL_JETS_PRISM_LIFTS_LIFT for          *)
(*   a = the germs of X, b = the germs of the cosets modulo p;               *)
(*   BEAL_JETS_PRISM_LIFTS_HOM_EXT for the germs of Q:                       *)
(*     (:(beal_sm_iota->idx)->bool) (:(beal_sm_iota->idx->bool)->bool)       *)
(*     (:(beal_sm_iota->idx)->bool).                                         *)
(*   The lift is taken at the Witt vectors of length n (with                 *)
(*   beal_jets_germ_ring_desc_w of Beal/beal_jets_witt_germ.ml; the ring of  *)
(*   all Witt vectors is not used).                                          *)
(* - ph is a map from the ring of the prism into the germs of X with         *)
(*   ring_homomorphism (inside the existential of                            *)
(*   BEAL_JETS_BUILD_EXISTS_GERM; a hypothesis of                            *)
(*   BEAL_JETS_BUILD_EVAL_GERM). Equality of ring homomorphisms              *)
(*   (BEAL_JETS_BUILD_EVAL_GERM) is equality on the carrier.                 *)
(* - Typing is explicit: x in the ring of integers, in the ring of the       *)
(*   prism; zz in the unit ball.                                             *)
(* Inputs: Beal/beal_jets_stage_rings.ml, Beal/beal_jets_prism_lift.ml,      *)
(* Beal/beal_scaled_model_padic.ml, Beal/beal_jets_witt_germ.ml.             *)
(* Lemmas of the proofs (names BEAL_JETS_BUILD_PL_...):                      *)
(*   beal_jets_build_pl_const k v Z b   the homomorphism of the constants in *)
(*                               BEAL_JETS_BUILD_EXISTS_GERM: x |-> the germ *)
(*                               of beal_jets_build_r k v Z b z x            *)
(*                               (BEAL_JETS_BUILD_PL_CONST: a ring           *)
(*                               homomorphism from the ring of integers)     *)
(*   beal_jets_build_pl_witt k v Z b    the homomorphism from the Witt       *)
(*                               vectors in BEAL_JETS_BUILD_EXISTS_GERM,     *)
(*                               from the Witt vectors of length n of the    *)
(*                               germs of the cosets modulo p                *)
(*                               (BEAL_JETS_BUILD_PL_WITT: a ring            *)
(*                               homomorphism; _PL_WITT_TEICH: its value at  *)
(*                               the Teichmuller element of a section)       *)
(*   _PL_MK, _PL_EVENTUALLY      the germ of a family: typing, 0, 1, sums,   *)
(*                               products; equal germs are eventually equal  *)
(*   _PL_QCODE, _PL_QCAST, _PL_RED_IN, _PL_IN, _PL_LCODE   typing and codes  *)
(*                               at the stage rings                          *)
(*   _PL_LISTEN_MK               BEAL_JETS_GERM_RING_MAP_MK for the family   *)
(*                               beal_jets_build_listen                      *)
(* The proofs cite the lemmas BEAL_JETS_BUILD_SR_... of                      *)
(* Beal/beal_jets_stage_rings.ml (the code is a ring homomorphism). In       *)
(* BEAL_JETS_BUILD_PLACE the representatives are chosen by SKOLEM_THM from   *)
(* BEAL_JETS_GERM_RING_SURJ; the nonzero branch for                          *)
(* BEAL_JETS_PRISM_TEICH_NE is beal_jets_emb k e I.                          *)
(* Arithmetic priority: real. Every natural-number binder is annotated.      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jets_stage_rings.ml";;
needs "Beal/beal_jets_prism_lift.ml";;
needs "Beal/beal_scaled_model_padic.ml";;
needs "Beal/beal_jets_witt_germ.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Placements.                                                               *)
(* ------------------------------------------------------------------------- *)

(* Properties of the placement needed in building the frame: the conditions  *)
(* BEAL_JETS_BUILD_PLACED_COMPATIBILITY, _PLACED_TEICH, _PLACED_ETA          *)
let beal_jets_build_placed = new_definition
 `beal_jets_build_placed (k:K ring) (v:K->bool) (e:K->complex)
                         (av:complex->real) (Z:beal_sm) (b:beal_budget)
                         (P:beal_prism) (C:R->beal_sm_iota->idx) <=>
    (!x. x IN ring_carrier (ring_of_integers k)
         ==> eventually
               (\z. C (beal_jets_prism_of P x) z =
                    beal_jets_build_lit k v Z b z
                      (beal_stap_mod_map k
                         (tr_arith_fin_place_res_prime k v EXP
                          beal_jets_budget_n b) x))
               (beal_sm_uu Z)) /\
    (!x. beal_jets_prism_is_teich P x /\
         ~(x = ring_0 (beal_jets_prism_ring P))
         ==> ?zz. zz IN ring_carrier (pbeal_cp av) /\
                  pbeal_cnorm av zz <= &1 /\
                  ~(zz = ring_0 (pbeal_cp av)) /\
                  (!i. i IN beal_jets_slot k
                       ==> beal_jets_prism_w
                             (tr_arith_fin_place_res_prime k v) av P i x =
                           &(tr_arith_fin_place_res_prime k v) pow
                             (2 * beal_jets_budget_n b) *
                           --(log (pbeal_cnorm av zz))) /\
                  eventually
                    (\z. C x z =
                         beal_jets_build_l k v Z b z
                           (beal_jets_build_teich k v Z
                              (beal_jets_budget_n b) z
                              (beal_sm_sec k v e av Z zz z)))
                    (beal_sm_uu Z)) /\
    (!(s:num) ta.
         ta IN group_carrier (galois_group (subfield_generated k {},k) I)
         ==> eventually
               (\z. beal_jets_build_listen k v Z b s ta z
                      (C (beal_jets_prism_eta P (s,beal_jets_emb k e ta)) z) =
                    ring_0 (beal_jets_build_q k v Z b z))
               (beal_sm_uu Z))`;;

let BEAL_JETS_BUILD_PLACED_COMPATIBILITY = prove
 (`!(k:K ring) v e av (Z:beal_sm) b (P:beal_prism) C.
        beal_jets_build_placed k v e av Z b P C
        ==> (!x. x IN ring_carrier (ring_of_integers k)
                 ==> eventually
                       (\z. C (beal_jets_prism_of P x) z =
                            beal_jets_build_lit k v Z b z
                              (beal_stap_mod_map k
                                 (tr_arith_fin_place_res_prime k v EXP
                                  beal_jets_budget_n b) x))
                       (beal_sm_uu Z))`,
  ASM_SMT_TAC[beal_jets_build_placed]);;

let BEAL_JETS_BUILD_PLACED_TEICH = prove
 (`!(k:K ring) v e av (Z:beal_sm) b (P:beal_prism) C.
        beal_jets_build_placed k v e av Z b P C
        ==> (!x. beal_jets_prism_is_teich P x /\
                 ~(x = ring_0 (beal_jets_prism_ring P))
                 ==> ?zz. zz IN ring_carrier (pbeal_cp av) /\
                          pbeal_cnorm av zz <= &1 /\
                          ~(zz = ring_0 (pbeal_cp av)) /\
                          (!i. i IN beal_jets_slot k
                               ==> beal_jets_prism_w
                                     (tr_arith_fin_place_res_prime k v) av P
                                     i x =
                                   &(tr_arith_fin_place_res_prime k v) pow
                                     (2 * beal_jets_budget_n b) *
                                   --(log (pbeal_cnorm av zz))) /\
                          eventually
                            (\z. C x z =
                                 beal_jets_build_l k v Z b z
                                   (beal_jets_build_teich k v Z
                                      (beal_jets_budget_n b) z
                                      (beal_sm_sec k v e av Z zz z)))
                            (beal_sm_uu Z))`,
  ASM_SMT_TAC[beal_jets_build_placed]);;

let BEAL_JETS_BUILD_PLACED_ETA = prove
 (`!(k:K ring) v e av (Z:beal_sm) b (P:beal_prism) C.
        beal_jets_build_placed k v e av Z b P C
        ==> (!(s:num) ta.
                ta IN group_carrier
                        (galois_group (subfield_generated k {},k) I)
                ==> eventually
                      (\z. beal_jets_build_listen k v Z b s ta z
                             (C (beal_jets_prism_eta P
                                   (s,beal_jets_emb k e ta)) z) =
                           ring_0 (beal_jets_build_q k v Z b z))
                      (beal_sm_uu Z))`,
  ASM_SMT_TAC[beal_jets_build_placed]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas of the proofs on germs (prefix BEAL_JETS_BUILD_PL): the germ of a  *)
(* family (typing, zero, one, sums and products), and                        *)
(* BEAL_JETS_GERM_RING_EQ in the direction that is used.                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_BUILD_PL_MK = prove
 (`!(u:I net) (X:I->A ring).
        (!x. (!i. x i IN ring_carrier (X i))
             ==> beal_jets_germ_ring_mk u X x IN
                 ring_carrier (beal_jets_germ_ring u X)) /\
        beal_jets_germ_ring_mk u X (\i. ring_0 (X i)) =
        ring_0 (beal_jets_germ_ring u X) /\
        beal_jets_germ_ring_mk u X (\i. ring_1 (X i)) =
        ring_1 (beal_jets_germ_ring u X) /\
        (!x y. (!i. x i IN ring_carrier (X i)) /\
               (!i. y i IN ring_carrier (X i))
               ==> ring_add (beal_jets_germ_ring u X)
                     (beal_jets_germ_ring_mk u X x)
                     (beal_jets_germ_ring_mk u X y) =
                   beal_jets_germ_ring_mk u X
                     (\i. ring_add (X i) (x i) (y i))) /\
        (!x y. (!i. x i IN ring_carrier (X i)) /\
               (!i. y i IN ring_carrier (X i))
               ==> ring_mul (beal_jets_germ_ring u X)
                     (beal_jets_germ_ring_mk u X x)
                     (beal_jets_germ_ring_mk u X y) =
                   beal_jets_germ_ring_mk u X
                     (\i. ring_mul (X i) (x i) (y i)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_GERM_RING_MK) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
    BEAL_JETS_GERM_RING_PRODUCT_CARRIER; BEAL_JETS_GERM_RING_PRODUCT_OPS]);;

let BEAL_JETS_BUILD_PL_EVENTUALLY = prove
 (`!(u:I net) (X:I->A ring) x y.
        (!i. x i IN ring_carrier (X i)) /\ (!i. y i IN ring_carrier (X i)) /\
        beal_jets_germ_ring_mk u X x = beal_jets_germ_ring_mk u X y
        ==> eventually (\i. x i = y i) u`,
  SMT_TAC[BEAL_JETS_GERM_RING_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Sections as germs.                                                        *)
(* ------------------------------------------------------------------------- *)

(* The germ of the sections, from the unit ball to the germs of stage rings *)
let beal_jets_build_section_hom = new_definition
 `beal_jets_build_section_hom (k:K ring) (v:K->bool) (e:K->complex)
                              (av:complex->real) (Z:beal_sm) =
    \x. beal_jets_germ_ring_mk (beal_sm_uu Z) (\z. beal_sm_r Z z)
          (\z. beal_sm_sec k v e av Z x z)`;;

(* beal_jets_build_section_hom is a ring homomorphism from the unit ball *)
let BEAL_JETS_BUILD_SECTION_HOM = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e av
        ==> ring_homomorphism
              (beal_font_oc av,
               beal_jets_germ_ring (beal_sm_uu Z) (\z. beal_sm_r Z z))
              (beal_jets_build_section_hom k v e av Z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PLACE_ABS_EMB_PABS) THEN
  ASM_SIMP_TAC[BEAL_FONT_OC_HOM; beal_jets_build_section_hom; BEAL_SM_SEC;
    BEAL_JETS_BUILD_PL_MK; BEAL_SM_SEC_ZERO; BEAL_SM_SEC_ONE;
    BEAL_JETS_GERM_RING_EQ; RING_ADD; RING_MUL; BEAL_SM_SEC_ADD;
    BEAL_SM_SEC_MUL]);;

(* The sections reduced modulo m, as germs of cosets *)
let beal_jets_build_section_red = new_definition
 `beal_jets_build_section_red (k:K ring) (v:K->bool) (e:K->complex)
                              (av:complex->real) (Z:beal_sm) (m:num) =
    \x. beal_jets_germ_ring_map (beal_sm_uu Z) (\z. beal_sm_r Z z)
          (\z. beal_jets_red m (beal_sm_r Z z))
          (\z. beal_jets_red_mk m (beal_sm_r Z z))
          (beal_jets_build_section_hom k v e av Z x)`;;

(* beal_jets_build_section_red is a ring homomorphism *)
let BEAL_JETS_BUILD_SECTION_RED = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) (m:num).
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e av
        ==> ring_homomorphism
              (beal_font_oc av,
               beal_jets_germ_ring (beal_sm_uu Z)
                 (\z. beal_jets_red m (beal_sm_r Z z)))
              (beal_jets_build_section_red k v e av Z m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_build_section_red] THEN
  MATCH_MP_TAC BEAL_JETS_GERM_RING_HOM_COMPOSE THEN
  ASM_SMT_TAC[BEAL_JETS_GERM_RING_MAP; BEAL_JETS_RED_MK;
    BEAL_JETS_BUILD_SECTION_HOM; ETA_AX]);;

let BEAL_JETS_BUILD_SECTION_RED_DEF = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) (m:num) x.
        beal_sm_scaled_model k v kappa Z
        ==> beal_jets_build_section_red k v e av Z m x =
            beal_jets_germ_ring_mk (beal_sm_uu Z)
              (\z. beal_jets_red m (beal_sm_r Z z))
              (\z. beal_jets_red_mk m (beal_sm_r Z z)
                     (beal_sm_sec k v e av Z x z))`,
  ASM_SMT_TAC[beal_jets_build_section_red; beal_jets_build_section_hom;
    BEAL_JETS_GERM_RING_MAP_MK; BEAL_JETS_RED_MK; BEAL_SM_SEC]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas of the proofs at the stage rings: typing; the code of Q; the two   *)
(* maps that enter the Fontaine lift (beal_jets_build_pl_const from the      *)
(* constants, beal_jets_build_pl_witt from the Witt vectors of length n of   *)
(* germs of cosets, both into the germs of X) with their laws; the germ map  *)
(* of beal_jets_build_listen.                                                *)
(* ------------------------------------------------------------------------- *)

(* The code of the cosets modulo p ^ n is a ring homomorphism onto Q *)
let BEAL_JETS_BUILD_PL_QCODE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b z.
        beal_sm_scaled_model k v kappa Z
        ==> ring_homomorphism
              (beal_jets_red
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
                 (beal_sm_r Z z),
               beal_jets_build_q k v Z b z)
              (beal_ix_code
                 (ring_carrier
                    (beal_jets_red
                       (tr_arith_fin_place_res_prime k v EXP
                        beal_jets_budget_n b)
                       (beal_sm_r Z z))))`,
  ASM_SMT_TAC[beal_jets_build_q; BEAL_JETS_BUILD_SR_CODE_HOM;
    BEAL_JETS_RED_FINITE; BEAL_SM_R_FINITE]);;

(* p ^ n = 0 in Q *)
let BEAL_JETS_BUILD_PL_QCAST = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b z.
        beal_sm_scaled_model k v kappa Z
        ==> ring_of_num (beal_jets_build_q k v Z b z)
              (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b) =
            ring_0 (beal_jets_build_q k v Z b z)`,
  ASM_SMT_TAC[BEAL_JETS_BUILD_PL_QCODE; RING_HOMOMORPHISM_RING_OF_NUM;
    ring_homomorphism; BEAL_JETS_RED_CAST_SELF]);;

(* The reduction of a section is a coset *)
let BEAL_JETS_BUILD_PL_RED_IN = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) (m:num) x z.
        beal_sm_scaled_model k v kappa Z
        ==> beal_jets_red_mk m (beal_sm_r Z z) (beal_sm_sec k v e av Z x z) IN
            ring_carrier (beal_jets_red m (beal_sm_r Z z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `beal_sm_r (Z:beal_sm) z`] BEAL_JETS_RED_MK) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; BEAL_SM_SEC]);;

(* Typing of beal_jets_build_mk, beal_jets_build_l, beal_jets_build_r *)
let BEAL_JETS_BUILD_PL_IN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b.
        beal_sm_scaled_model k v kappa Z
        ==> (!z a. a IN ring_carrier (beal_sm_r Z z)
                   ==> beal_jets_build_mk k v Z b z a IN
                       ring_carrier (beal_jets_build_q k v Z b z)) /\
            (!z x. x IN ring_carrier
                          (beal_jets_build_t k v Z (beal_jets_budget_n b) z)
                   ==> beal_jets_build_l k v Z b z x IN
                       ring_carrier (beal_jets_build_x k v Z b z)) /\
            (!z x. x IN ring_carrier (ring_of_integers k)
                   ==> beal_jets_build_r k v Z b z x IN
                       ring_carrier (beal_jets_build_x k v Z b z))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[AND_FORALL_THM] THEN X_GEN_TAC `z:beal_sm_iota` THEN
  FIRST_ASSUM(MP_TAC o SPECL [`b:beal_budget`; `z:beal_sm_iota`] o
    MATCH_MP BEAL_JETS_BUILD_MK) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`b:beal_budget`; `z:beal_sm_iota`] o
    MATCH_MP BEAL_JETS_BUILD_L) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`b:beal_budget`; `z:beal_sm_iota`] o
    MATCH_MP BEAL_JETS_BUILD_R) THEN
  ASM_SIMP_TAC[ring_epimorphism; ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

(* The homomorphism of the constants: the constants, as germs of X *)
let beal_jets_build_pl_const = new_definition
 `beal_jets_build_pl_const (k:K ring) (v:K->bool) (Z:beal_sm)
                           (b:beal_budget) =
    \x. beal_jets_germ_ring_mk (beal_sm_uu Z) (beal_jets_build_x k v Z b)
          (\z. beal_jets_build_r k v Z b z x)`;;

(* The homomorphism from the Witt vectors of length n of the germs of the    *)
(* cosets modulo p: beal_jets_germ_ring_desc_w followed by the germ map of   *)
(* beal_jets_build_l on codes                                                *)
let beal_jets_build_pl_witt = new_definition
 `beal_jets_build_pl_witt (k:K ring) (v:K->bool) (Z:beal_sm)
                          (b:beal_budget) =
    \y. beal_jets_germ_ring_map (beal_sm_uu Z)
          (\z. beal_witt (tr_arith_fin_place_res_prime k v)
                 (beal_jets_budget_n b)
                 (beal_jets_red (tr_arith_fin_place_res_prime k v)
                                (beal_sm_r Z z)))
          (beal_jets_build_x k v Z b)
          (\z w. beal_jets_build_l k v Z b z
                   (beal_ix_code
                      (ring_carrier
                         (beal_witt (tr_arith_fin_place_res_prime k v)
                            (beal_jets_budget_n b)
                            (beal_jets_red (tr_arith_fin_place_res_prime k v)
                                           (beal_sm_r Z z)))) w))
          (beal_jets_germ_ring_desc_w (tr_arith_fin_place_res_prime k v)
             (beal_jets_budget_n b) (beal_sm_uu Z)
             (\z. beal_jets_red (tr_arith_fin_place_res_prime k v)
                                (beal_sm_r Z z)) y)`;;

let BEAL_JETS_BUILD_PL_CONST = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b.
        beal_sm_scaled_model k v kappa Z
        ==> ring_homomorphism
              (ring_of_integers k,
               beal_jets_germ_ring (beal_sm_uu Z) (beal_jets_build_x k v Z b))
              (beal_jets_build_pl_const k v Z b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_build_pl_const] THEN
  MATCH_MP_TAC BEAL_JETS_GERM_RING_HOM_COMPOSE THEN
  EXISTS_TAC
   `product_ring (:beal_sm_iota)
      (beal_jets_build_x (k:K ring) v (Z:beal_sm) b)` THEN
  ASM_SIMP_TAC[BEAL_JETS_GERM_RING_MK; RING_HOMOMORPHISM_COMPONENTWISE_UNIV;
    ETA_AX; BEAL_JETS_BUILD_R]);;

(* beal_jets_build_l after the code of T, from the Witt vectors of cosets *)
let BEAL_JETS_BUILD_PL_LCODE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b z.
        beal_sm_scaled_model k v kappa Z
        ==> ring_homomorphism
              (beal_witt (tr_arith_fin_place_res_prime k v)
                 (beal_jets_budget_n b)
                 (beal_jets_red (tr_arith_fin_place_res_prime k v)
                                (beal_sm_r Z z)),
               beal_jets_build_x k v Z b z)
              (\w. beal_jets_build_l k v Z b z
                     (beal_ix_code
                        (ring_carrier
                           (beal_witt (tr_arith_fin_place_res_prime k v)
                              (beal_jets_budget_n b)
                              (beal_jets_red
                                 (tr_arith_fin_place_res_prime k v)
                                 (beal_sm_r Z z)))) w))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_JETS_GERM_RING_HOM_COMPOSE THEN
  ASM_SMT_TAC[ETA_AX; beal_jets_build_t; BEAL_JETS_BUILD_SR_CODE_HOM;
    BEAL_JETS_BUILD_SR_WFIN; BEAL_SM_RES_PRIME; BEAL_SM_R_FINITE;
    BEAL_JETS_BUILD_L]);;

let BEAL_JETS_BUILD_PL_WITT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b.
        beal_sm_scaled_model k v kappa Z
        ==> ring_homomorphism
              (beal_witt (tr_arith_fin_place_res_prime k v)
                 (beal_jets_budget_n b)
                 (beal_jets_germ_ring (beal_sm_uu Z)
                    (\z. beal_jets_red (tr_arith_fin_place_res_prime k v)
                                       (beal_sm_r Z z))),
               beal_jets_germ_ring (beal_sm_uu Z) (beal_jets_build_x k v Z b))
              (beal_jets_build_pl_witt k v Z b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_build_pl_witt] THEN
  MATCH_MP_TAC BEAL_JETS_GERM_RING_HOM_COMPOSE THEN
  ASM_SMT_TAC[BEAL_JETS_GERM_RING_DESC_W; BEAL_JETS_GERM_RING_MAP;
    BEAL_JETS_BUILD_PL_LCODE; BEAL_SM_RES_PRIME; ETA_AX]);;

(* The value of beal_jets_build_pl_witt at the Teichmuller element of a      *)
(* reduced section                                                           *)
let BEAL_JETS_BUILD_PL_WITT_TEICH = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) b zz.
        beal_sm_scaled_model k v kappa Z
        ==> beal_jets_build_pl_witt k v Z b
              (beal_witt_teich
                 (beal_jets_germ_ring (beal_sm_uu Z)
                    (\z. beal_jets_red (tr_arith_fin_place_res_prime k v)
                                       (beal_sm_r Z z)))
                 (beal_jets_budget_n b)
                 (beal_jets_build_section_red k v e av Z
                    (tr_arith_fin_place_res_prime k v) zz)) =
            beal_jets_germ_ring_mk (beal_sm_uu Z) (beal_jets_build_x k v Z b)
              (\z. beal_jets_build_l k v Z b z
                     (beal_jets_build_teich k v Z (beal_jets_budget_n b) z
                        (beal_sm_sec k v e av Z zz z)))`,
  ASM_SIMP_TAC[beal_jets_build_pl_witt; beal_jets_build_teich;
    BEAL_JETS_BUILD_SECTION_RED_DEF; BEAL_SM_RES_PRIME;
    BEAL_JETS_BUILD_PL_RED_IN; BEAL_JETS_BUILD_PL_LCODE;
    BEAL_JETS_GERM_RING_DESC_W_TEICH; BEAL_JETS_GERM_RING_MAP_MK;
    BEAL_WITT_TEICH]);;

(* BEAL_JETS_GERM_RING_MAP_MK for the family beal_jets_build_listen *)
let BEAL_JETS_BUILD_PL_LISTEN_MK = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (s:num) ta c.
        beal_sm_scaled_model k v kappa Z /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        (!z. c z IN ring_carrier (beal_jets_build_x k v Z b z))
        ==> beal_jets_germ_ring_map (beal_sm_uu Z)
              (beal_jets_build_x k v Z b) (beal_jets_build_q k v Z b)
              (\z. beal_jets_build_listen k v Z b s ta z)
              (beal_jets_germ_ring_mk (beal_sm_uu Z)
                 (beal_jets_build_x k v Z b) c) =
            beal_jets_germ_ring_mk (beal_sm_uu Z) (beal_jets_build_q k v Z b)
              (\z. beal_jets_build_listen k v Z b s ta z (c z))`,
  ASM_SMT_TAC[BEAL_JETS_GERM_RING_MAP_MK; BEAL_JETS_BUILD_LISTEN]);;

(* The conditions on ph: the constants and the Teichmuller elements *)
let beal_jets_build_placed_germ = new_definition
 `beal_jets_build_placed_germ (k:K ring) (v:K->bool) (e:K->complex)
                              (av:complex->real) (Z:beal_sm) (b:beal_budget)
                              (P:beal_prism)
                              (ph:R->(beal_sm_iota->idx)->bool) <=>
    (!x. x IN ring_carrier (ring_of_integers k)
         ==> ph (beal_jets_prism_of P x) =
             beal_jets_germ_ring_mk (beal_sm_uu Z)
               (beal_jets_build_x k v Z b)
               (\z. beal_jets_build_r k v Z b z x)) /\
    (!x. beal_jets_prism_is_teich P x
         ==> ?zz. zz IN ring_carrier (pbeal_cp av) /\
                  pbeal_cnorm av zz <= &1 /\
                  ph x =
                  beal_jets_germ_ring_mk (beal_sm_uu Z)
                    (beal_jets_build_x k v Z b)
                    (\z. beal_jets_build_l k v Z b z
                           (beal_jets_build_teich k v Z
                              (beal_jets_budget_n b) z
                              (beal_sm_sec k v e av Z zz z))) /\
                  (!g. g IN complex_embeddings k
                       ==> beal_jets_prism_ev P (0,g) x =
                           ring_pow (pbeal_cp av) zz
                             (tr_arith_fin_place_res_prime k v EXP
                              (2 * beal_jets_budget_n b))))`;;

let BEAL_JETS_BUILD_EXISTS_GERM = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) b (P:beal_prism).
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_prism_lifts k (tr_arith_fin_place_res_prime k v) av P
          (:(beal_sm_iota->idx)->bool) (:(beal_sm_iota->idx->bool)->bool)
          (:(beal_sm_iota->idx)->bool)
        ==> ?ph. ring_homomorphism
                   (beal_jets_prism_ring P,
                    beal_jets_germ_ring (beal_sm_uu Z)
                      (beal_jets_build_x k v Z b)) ph /\
                 beal_jets_build_placed_germ k v e av Z b P ph`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`2 * beal_jets_budget_n b`; `beal_jets_budget_n b`;
    `beal_jets_germ_ring (beal_sm_uu (Z:beal_sm))
       (beal_jets_build_x (k:K ring) v Z b)`;
    `beal_jets_germ_ring (beal_sm_uu (Z:beal_sm))
       (\z. beal_jets_red (tr_arith_fin_place_res_prime (k:K ring) v)
                          (beal_sm_r Z z))`;
    `beal_jets_build_section_red (k:K ring) v e av (Z:beal_sm)
       (tr_arith_fin_place_res_prime k v)`;
    `beal_jets_build_pl_const (k:K ring) v (Z:beal_sm) b`;
    `beal_jets_build_pl_witt (k:K ring) v (Z:beal_sm) b`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] BEAL_JETS_PRISM_LIFTS_LIFT)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_GERM_RING_CAST_ZERO; BEAL_JETS_RED_CAST_SELF;
     BEAL_JETS_BUILD_SECTION_RED; BEAL_JETS_BUILD_PL_CONST;
     BEAL_JETS_BUILD_PL_WITT];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  ASM_SIMP_TAC[beal_jets_build_placed_germ; beal_jets_build_pl_const;
    BEAL_JETS_BUILD_PL_WITT_TEICH]);;

(* The evaluation at a slot, reduced modulo p ^ n in the sections, as germs  *)
(* of Q                                                                      *)
let beal_jets_build_eval_hom = new_definition
 `beal_jets_build_eval_hom (k:K ring) (v:K->bool) (e:K->complex)
                           (av:complex->real) (Z:beal_sm) (b:beal_budget)
                           (P:beal_prism) (i:num#(K->complex)) =
    \x. beal_jets_germ_ring_map (beal_sm_uu Z)
          (\z. beal_jets_red
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
                 (beal_sm_r Z z))
          (beal_jets_build_q k v Z b)
          (\z. beal_ix_code
                 (ring_carrier
                    (beal_jets_red
                       (tr_arith_fin_place_res_prime k v EXP
                        beal_jets_budget_n b)
                       (beal_sm_r Z z))))
          (beal_jets_build_section_red k v e av Z
             (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
             (beal_jets_prism_ev P i (x:R)))`;;

(* beal_jets_build_eval_hom is a ring homomorphism *)
let BEAL_JETS_BUILD_EVAL_HOM = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) b (P:beal_prism) i.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        i IN beal_jets_slot k
        ==> ring_homomorphism
              (beal_jets_prism_ring P,
               beal_jets_germ_ring (beal_sm_uu Z) (beal_jets_build_q k v Z b))
              (beal_jets_build_eval_hom k v e av Z b P i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_build_eval_hom] THEN
  MATCH_MP_TAC BEAL_JETS_GERM_RING_HOM_COMPOSE THEN
  EXISTS_TAC
   `beal_jets_germ_ring (beal_sm_uu (Z:beal_sm))
      (\z. beal_jets_red
             (tr_arith_fin_place_res_prime (k:K ring) v EXP
              beal_jets_budget_n b) (beal_sm_r Z z))` THEN
  ASM_SIMP_TAC[BEAL_JETS_GERM_RING_MAP; BEAL_JETS_BUILD_PL_QCODE] THEN
  MATCH_MP_TAC BEAL_JETS_GERM_RING_HOM_COMPOSE THEN
  ASM_SMT_TAC[BEAL_JETS_BUILD_SECTION_RED; ETA_AX; BEAL_PLACE_ABS_EMB_PABS;
    BEAL_FONT_OC_HOM_INTO; BEAL_JETS_PRISM_EV;
    BEAL_JETS_PRISM_NORM_EV_LE_ONE]);;

let BEAL_JETS_BUILD_EVAL_HOM_DEF = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) b (P:beal_prism) i x.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        i IN beal_jets_slot k /\
        x IN ring_carrier (beal_jets_prism_ring P)
        ==> beal_jets_build_eval_hom k v e av Z b P i x =
            beal_jets_germ_ring_mk (beal_sm_uu Z) (beal_jets_build_q k v Z b)
              (\z. beal_jets_build_mk k v Z b z
                     (beal_sm_sec k v e av Z (beal_jets_prism_ev P i x) z))`,
  ASM_SIMP_TAC[beal_jets_build_eval_hom; beal_jets_build_mk;
    BEAL_JETS_BUILD_SECTION_RED_DEF; BEAL_JETS_GERM_RING_MAP_MK;
    BEAL_JETS_BUILD_PL_QCODE; BEAL_JETS_BUILD_PL_RED_IN]);;

let BEAL_JETS_BUILD_EVAL_GERM = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) b (P:beal_prism) ph (s:num) ta.
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_prism_lifts k (tr_arith_fin_place_res_prime k v) av P
          (:(beal_sm_iota->idx)->bool) (:(beal_sm_iota->idx->bool)->bool)
          (:(beal_sm_iota->idx)->bool) /\
        ring_homomorphism
          (beal_jets_prism_ring P,
           beal_jets_germ_ring (beal_sm_uu Z) (beal_jets_build_x k v Z b))
          ph /\
        beal_jets_build_placed_germ k v e av Z b P ph /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> !x. x IN ring_carrier (beal_jets_prism_ring P)
                ==> beal_jets_germ_ring_map (beal_sm_uu Z)
                      (beal_jets_build_x k v Z b) (beal_jets_build_q k v Z b)
                      (\z. beal_jets_build_listen k v Z b s ta z) (ph x) =
                    beal_jets_build_eval_hom k v e av Z b P
                      (s,beal_jets_emb k e ta) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:num,beal_jets_emb (k:K ring) e ta) IN beal_jets_slot k /\
    beal_jets_emb (k:K ring) e ta IN complex_embeddings k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_SLOT; BEAL_JETS_EMB];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`beal_jets_germ_ring (beal_sm_uu (Z:beal_sm))
       (beal_jets_build_q (k:K ring) v Z b)`;
    `beal_jets_budget_n b`;
    `\x:R. beal_jets_germ_ring_map (beal_sm_uu (Z:beal_sm))
             (beal_jets_build_x (k:K ring) v Z b) (beal_jets_build_q k v Z b)
             (\z. beal_jets_build_listen k v Z b s ta z) (ph x)`;
    `beal_jets_build_eval_hom (k:K ring) v e av (Z:beal_sm) b (P:beal_prism)
       (s,beal_jets_emb k e ta)`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] BEAL_JETS_PRISM_LIFTS_HOM_EXT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_GERM_RING_CAST_ZERO; BEAL_JETS_BUILD_PL_QCAST];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_GERM_RING_HOM_COMPOSE THEN
    ASM_SMT_TAC[BEAL_JETS_GERM_RING_MAP; BEAL_JETS_BUILD_LISTEN];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_BUILD_EVAL_HOM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier (ring_of_integers (k:K ring))
         ==> x IN ring_carrier k /\
             inverse (ta:K->K) x IN ring_carrier (ring_of_integers k)) /\
    (!x z. beal_sm_sec (k:K ring) v e av (Z:beal_sm) x z IN
           ring_carrier (beal_sm_r Z z))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET; BEAL_JETS_BUILD_SR_INV;
                  RING_HOMOMORPHISM_IN_CARRIER; BEAL_SM_SEC];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `b:beal_budget` o
    MATCH_MP BEAL_JETS_BUILD_PL_IN) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_jets_build_placed_germ]) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) o
    MATCH_MP BEAL_JETS_PRISM_OF) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_BUILD_PL_LISTEN_MK; BEAL_JETS_BUILD_EVAL_HOM_DEF;
      BEAL_JETS_BUILD_LISTEN_R; beal_jets_build_branch; BEAL_JETS_PRISM_EV_OF;
      BEAL_JETS_EMB_APPLY; BEAL_SM_SEC_EMBEDDING];
    ALL_TAC] THEN
  X_GEN_TAC `x:R` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:R`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `zz:cp` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_PL_LISTEN_MK; BEAL_JETS_BUILD_EVAL_HOM_DEF;
    BEAL_JETS_PRISM_IS_TEICH; BEAL_JETS_BUILD_TEICH] THEN
  ABBREV_TAC `n = beal_jets_budget_n b` THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  SUBGOAL_THEN
   `!z. beal_jets_build_listen (k:K ring) v (Z:beal_sm) b s ta z
          (beal_jets_build_l k v Z b z
             (beal_jets_build_teich k v Z n z (beal_sm_sec k v e av Z zz z))) =
        beal_jets_build_mk k v Z b z
          (ring_pow (beal_sm_r Z z) (beal_sm_sec k v e av Z zz z)
                    (p EXP (2 * n + s)))`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[BEAL_JETS_BUILD_LISTEN_L; BEAL_JETS_BUILD_LATE_TEICH;
      BEAL_JETS_BUILD_TEICH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_prism_ev (P:beal_prism) (s,beal_jets_emb (k:K ring) e ta) x =
    ring_pow (pbeal_cp av) zz (p EXP (2 * n + s))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_PRISM_TEICH_CONSISTENT; RING_POW_POW;
     EXP_ADD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_JETS_GERM_RING_EQ; RING_POW] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `e:K->complex`;
    `av:complex->real`; `Z:beal_sm`; `zz:cp`; `p EXP (2 * n + s)`]
   BEAL_SM_SEC_POW) THEN
  ASM_SMT_TAC[EVENTUALLY_MONO]);;

let BEAL_JETS_BUILD_PLACE = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) b (P:beal_prism).
        beal_sm_scaled_model k v kappa Z /\ beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_prism_lifts k (tr_arith_fin_place_res_prime k v) av P
          (:(beal_sm_iota->idx)->bool) (:(beal_sm_iota->idx->bool)->bool)
          (:(beal_sm_iota->idx)->bool)
        ==> ?C. beal_jets_coeff (beal_sm_uu Z) (beal_jets_prism_ring P)
                  (beal_jets_build_x k v Z b) C /\
                beal_jets_build_placed k v e av Z b P C`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_BUILD_EXISTS_GERM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph:R->(beal_sm_iota->idx)->bool`
    STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
  SUBGOAL_THEN
   `?C:R->beal_sm_iota->idx.
        !x. x IN ring_carrier (beal_jets_prism_ring (P:beal_prism))
            ==> (!z. C x z IN
                     ring_carrier
                       (beal_jets_build_x (k:K ring) v (Z:beal_sm) b z)) /\
                beal_jets_germ_ring_mk (beal_sm_uu Z)
                  (beal_jets_build_x k v Z b) (C x) =
                (ph:R->(beal_sm_iota->idx)->bool) x`
  (X_CHOOSE_THEN `C:R->beal_sm_iota->idx` (LABEL_TAC "cf")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_SMT_TAC[BEAL_JETS_GERM_RING_SURJ];
    ALL_TAC] THEN
  EXISTS_TAC `C:R->beal_sm_iota->idx` THEN
  MP_TAC(ISPECL [`beal_sm_uu (Z:beal_sm)`;
                 `beal_jets_build_x (k:K ring) v (Z:beal_sm) b`]
    BEAL_JETS_BUILD_PL_MK) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[beal_jets_coeff] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SMT_TAC[BEAL_JETS_BUILD_PL_EVENTUALLY; RING_1];
      ALL_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:R`; `y:R`] THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_JETS_BUILD_PL_EVENTUALLY THEN
    EXISTS_TAC `beal_jets_build_x (k:K ring) v (Z:beal_sm) b` THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; ETA_AX] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`(C:R->beal_sm_iota->idx) x`;
                    `(C:R->beal_sm_iota->idx) y`] th) THEN
      ASM_SIMP_TAC[] THEN NO_TAC);
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let th' = GEN_REWRITE_RULE I [beal_jets_build_placed_germ] th in
    ASSUME_TAC(CONJUNCT1 th') THEN LABEL_TAC "pteich" (CONJUNCT2 th')) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `b:beal_budget` o
    MATCH_MP BEAL_JETS_BUILD_PL_IN) THEN
  REWRITE_TAC[beal_jets_build_placed] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) o
      MATCH_MP BEAL_JETS_PRISM_OF) THEN
    ASM_SMT_TAC[BEAL_JETS_BUILD_PL_EVENTUALLY; EVENTUALLY_MONO;
      BEAL_JETS_BUILD_LIT_MOD_O];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime (tr_arith_fin_place_res_prime (k:K ring) v) /\
    pbeal_pabs (tr_arith_fin_place_res_prime (k:K ring) v) av /\
    beal_jets_emb (k:K ring) e I IN complex_embeddings k /\
    (!x z. beal_sm_sec (k:K ring) v e av (Z:beal_sm) x z IN
           ring_carrier (beal_sm_r Z z))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PLACE_ABS_EMB_PABS; BEAL_PABS;
      BEAL_JETS_EMB; GROUP_ID; GALOIS_GROUP; BEAL_SM_SEC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:R` THEN STRIP_TAC THEN
    REMOVE_THEN "pteich" (MP_TAC o SPEC `x:R`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `zz:cp` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `zz:cp` THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
    ABBREV_TAC `n = beal_jets_budget_n b` THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ c ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_JETS_PRISM_TEICH_NE; BEAL_JETS_SLOT; RING_POW_ZERO;
       EXP_EQ_0; PRIME_IMP_NZ];
      DISCH_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; BEAL_JETS_SLOT] THEN
      MAP_EVERY X_GEN_TAC [`s':num`; `g:K->complex`] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:K ring`; `p:num`; `av:complex->real`; `P:beal_prism`; `x:R`;
        `(s':num,g:K->complex)`; `(0,g:K->complex)`]
       BEAL_JETS_PRISM_TEICH_W) THEN
      ASM_SMT_TAC[BEAL_JETS_SLOT; beal_jets_prism_w; real_pow;
        PBEAL_M4_CP_NORM_POW; LIB_RLOG_POW; REAL_OF_NUM_POW; LIB_RLOG_POS;
        PBEAL_M4_CP_NORM_POS_LT; REAL_MUL_RNEG];
      ASM_SMT_TAC[BEAL_JETS_BUILD_PL_EVENTUALLY; BEAL_JETS_BUILD_TEICH;
        BEAL_JETS_PRISM_IS_TEICH]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(s:num,beal_jets_emb (k:K ring) e ta) IN beal_jets_slot k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_SLOT; BEAL_JETS_EMB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_prism_eta (P:beal_prism) (s,beal_jets_emb (k:K ring) e ta) IN
    ring_carrier (beal_jets_prism_ring P)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_PRISM_ETA];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_JETS_BUILD_EVAL_GERM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `beal_jets_prism_eta (P:beal_prism)
      (s,beal_jets_emb (k:K ring) e ta)`) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `et = beal_jets_prism_eta (P:beal_prism)
           (s,beal_jets_emb (k:K ring) e ta)` THEN
  REMOVE_THEN "cf" (MP_TAC o SPEC `et:R`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_PL_LISTEN_MK; BEAL_JETS_BUILD_EVAL_HOM_DEF] THEN
  SUBGOAL_THEN
   `beal_jets_prism_ev (P:beal_prism) (s,beal_jets_emb (k:K ring) e ta) et =
    ring_0 (pbeal_cp av)`
  SUBST1_TAC THENL
   [EXPAND_TAC "et" THEN ASM_SIMP_TAC[BEAL_JETS_PRISM_EV_ETA_SELF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. beal_jets_build_mk (k:K ring) v (Z:beal_sm) b z
          (beal_sm_sec k v e av Z (ring_0 (pbeal_cp av)) z) =
        ring_0 (beal_jets_build_q k v Z b z)`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[BEAL_SM_SEC_ZERO] THEN
    MP_TAC(SPEC_ALL BEAL_JETS_BUILD_MK) THEN
    ASM_SIMP_TAC[ring_epimorphism; ring_homomorphism];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC BEAL_JETS_BUILD_PL_EVENTUALLY THEN
  EXISTS_TAC `beal_jets_build_q (k:K ring) v (Z:beal_sm) b` THEN
  ASM_REWRITE_TAC[RING_0] THEN X_GEN_TAC `z:beal_sm_iota` THEN
  MP_TAC(SPEC_ALL BEAL_JETS_BUILD_LISTEN) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

type_invention_error := false;;
