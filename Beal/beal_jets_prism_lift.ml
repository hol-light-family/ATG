(* ========================================================================= *)
(* The lifting properties of a prism: homomorphisms out of its ring into a   *)
(* ring that receives Witt vectors, with prescribed values on the constants  *)
(* and on the Teichmuller elements (BEAL_JETS_PRISM_LIFTS_LIFT), and the     *)
(* uniqueness of homomorphisms into rings where p is nilpotent               *)
(* (BEAL_JETS_PRISM_LIFTS_HOM_EXT).                                          *)
(*                                                                           *)
(*   beal_jets_prism_lifts k p f P (:A) (:B) (:C)                            *)
(*                              the two lifting properties of the prism P    *)
(*   beal_font_oc f             (Beal/beal_lib_fontaine.ml) the ring on the  *)
(*                              closed unit ball of pbeal_cp f;              *)
(*                              BEAL_FONT_OC, _OC_HOM, _OC_HOM_INTO          *)
(* That prisms with the lifting properties exist is no constant: it is the   *)
(* theorem BEAL_JETS_PRISMS of Beal/beal_jets_prism_construction.ml, where   *)
(* the prism is the constant beal_jets_fontaine_prism k p f.                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The two properties quantify over all rings. A HOL proposition cannot    *)
(*   quantify over types, so the predicate has the types as phantom          *)
(*   arguments (as abc_cost_bonus (:A) in ERH; the arguments are the         *)
(*   universal sets (:A), (:B), (:C)): beal_jets_prism_lifts k p f P (:A)    *)
(*   (:B) (:C) is the conjunction of the lifting property for the rings      *)
(*   a:A ring, b:B ring and of the uniqueness for the rings a:C ring (three  *)
(*   types, since the two properties are used independently:                 *)
(*   Beal/beal_jets_place.ml uses the first at germ rings of the frame       *)
(*   rings and of the residue rings, the second at a third germ ring). The   *)
(*   theorem BEAL_JETS_FONTAINE_LIFTS of                                     *)
(*   Beal/beal_jets_prism_construction.ml proves the predicate for the       *)
(*   constructed prism, polymorphically in A, B, C. A theorem that uses the  *)
(*   lifting properties has the predicate at the types its proof uses as     *)
(*   hypotheses.                                                             *)
(* - The Witt ring: in place of the ring of ALL Witt vectors stand the       *)
(*   truncated rings beal_witt p n b of EVERY length n                       *)
(*   (Beal/beal_lib_witt.ml): the homomorphism from the Witt vectors is      *)
(*   fw:(num->B)->A with ring_homomorphism (beal_witt p n b,a) fw, n         *)
(*   universally quantified, and the Teichmuller element of x is             *)
(*   beal_witt_teich b n x.                                                  *)
(* - That p is 0 in b is ring_of_num b p = ring_0 b; that p is nilpotent in  *)
(*   a is ring_of_num a (p EXP N) = ring_0 a for some N (N a variable of     *)
(*   the statement). A homomorphism from the closed unit ball into b is      *)
(*   c:cp->B with ring_homomorphism (beal_font_oc f,b) c; an element of the  *)
(*   closed unit ball is z:cp in the carrier of pbeal_cp f with              *)
(*   pbeal_cnorm f z <= &1. Equality of ring homomorphisms is equality on    *)
(*   the carrier.                                                            *)
(* - The homomorphism of the constants (from ring_of_integers k into a) is   *)
(*   the variable oo (o is the composition operator of HOL Light); the two   *)
(*   homomorphisms of BEAL_JETS_PRISM_LIFTS_HOM_EXT are h, g (f is the       *)
(*   absolute value).                                                        *)
(* Inputs: Beal/beal_jets_prism.ml (the prism), Beal/beal_lib_fontaine.ml    *)
(* (beal_font_oc), Beal/beal_lib_witt.ml (beal_witt, beal_witt_teich).       *)
(* Arithmetic priority: real. Every natural-number binder is annotated.      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_lib_fontaine.ml";;
needs "Beal/beal_lib_witt.ml";;
needs "Beal/beal_jets_prism.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The lifting properties of the prism P, at the types A, B (the lifting     *)
(* property) and C (the uniqueness)                                          *)
let beal_jets_prism_lifts = new_definition
 `beal_jets_prism_lifts (k:K ring) (p:num) (f:complex->real) (P:beal_prism)
                        (ta:A->bool) (tb:B->bool) (tc:C->bool) <=>
    (!(m:num) (n:num) (a:A ring) (b:B ring) (c:cp->B) (oo:K->A)
      (fw:(num->B)->A).
        ring_of_num b p = ring_0 b /\
        ring_homomorphism (beal_font_oc f,b) c /\
        ring_homomorphism (ring_of_integers k,a) oo /\
        ring_homomorphism (beal_witt p n b,a) fw
        ==> ?ph. ring_homomorphism (beal_jets_prism_ring P,a) ph /\
                 (!x. x IN ring_carrier (ring_of_integers k)
                      ==> ph (beal_jets_prism_of P x) = oo x) /\
                 (!x. beal_jets_prism_is_teich P x
                      ==> ?z. z IN ring_carrier (pbeal_cp f) /\
                              pbeal_cnorm f z <= &1 /\
                              ph x = fw (beal_witt_teich b n (c z)) /\
                              !g. g IN complex_embeddings k
                                  ==> beal_jets_prism_ev P (0,g) x =
                                      ring_pow (pbeal_cp f) z (p EXP m))) /\
    (!(a:C ring) (N:num) (h:R->C) (g:R->C).
        ring_of_num a (p EXP N) = ring_0 a /\
        ring_homomorphism (beal_jets_prism_ring P,a) h /\
        ring_homomorphism (beal_jets_prism_ring P,a) g /\
        (!x. x IN ring_carrier (ring_of_integers k)
             ==> h (beal_jets_prism_of P x) = g (beal_jets_prism_of P x)) /\
        (!x. beal_jets_prism_is_teich P x ==> h x = g x)
        ==> !x. x IN ring_carrier (beal_jets_prism_ring P) ==> h x = g x)`;;

(* The lifting property (to the length n: see the header) *)
let BEAL_JETS_PRISM_LIFTS_LIFT = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) (m:num) (n:num)
    (a:A ring) (b:B ring) (c:cp->B) (oo:K->A) (fw:(num->B)->A).
        beal_jets_prism_lifts k p f P (:A) (:B) (:C) /\
        ring_of_num b p = ring_0 b /\
        ring_homomorphism (beal_font_oc f,b) c /\
        ring_homomorphism (ring_of_integers k,a) oo /\
        ring_homomorphism (beal_witt p n b,a) fw
        ==> ?ph. ring_homomorphism (beal_jets_prism_ring P,a) ph /\
                 (!x. x IN ring_carrier (ring_of_integers k)
                      ==> ph (beal_jets_prism_of P x) = oo x) /\
                 (!x. beal_jets_prism_is_teich P x
                      ==> ?z. z IN ring_carrier (pbeal_cp f) /\
                              pbeal_cnorm f z <= &1 /\
                              ph x = fw (beal_witt_teich b n (c z)) /\
                              !g. g IN complex_embeddings k
                                  ==> beal_jets_prism_ev P (0,g) x =
                                      ring_pow (pbeal_cp f) z (p EXP m))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [beal_jets_prism_lifts])
   MP_TAC) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(CONJUNCT2 th) THEN
                       REWRITE_TAC[CONJUNCT1 th]));;

let BEAL_JETS_PRISM_LIFTS_HOM_EXT = prove
 (`!(k:K ring) (p:num) (f:complex->real) (P:beal_prism) (a:C ring) (N:num)
    (h:R->C) (g:R->C).
        beal_jets_prism_lifts k p f P (:A) (:B) (:C) /\
        ring_of_num a (p EXP N) = ring_0 a /\
        ring_homomorphism (beal_jets_prism_ring P,a) h /\
        ring_homomorphism (beal_jets_prism_ring P,a) g /\
        (!x. x IN ring_carrier (ring_of_integers k)
             ==> h (beal_jets_prism_of P x) = g (beal_jets_prism_of P x)) /\
        (!x. beal_jets_prism_is_teich P x ==> h x = g x)
        ==> !x. x IN ring_carrier (beal_jets_prism_ring P) ==> h x = g x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [beal_jets_prism_lifts])
   MP_TAC) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(CONJUNCT2 th) THEN
                       MAP_EVERY EXISTS_TAC [`a:C ring`; `N:num`] THEN
                       REWRITE_TAC[CONJUNCT1 th]));;

type_invention_error := false;;
