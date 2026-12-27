(* ========================================================================= *)
(* The existence of a pricing system over every number field: a valid Gauss  *)
(* system over the algebraic closure of K (BEAL_GAUSS_EXISTENCE), a zoom of  *)
(* it (BEAL_GAUSS_EXISTS_ZOOM), the window protocol of the zoom              *)
(* (BEAL_GAUSS_ZOOM_SHEET of Beal/beal_window_protocol_main.ml) and the      *)
(* system of a zoom with the window protocol                                 *)
(* (BEAL_WP_EXISTS_SYSTEM_OF_SHEET of                                        *)
(* Beal/beal_window_price_protocol_bounds.ml), at a place above 2.           *)
(*                                                                           *)
(*   BEAL_WP_FROM_INPUTS             the existence of a pricing system       *)
(*   :beal_wp_arena, :beal_wp_ix     the two types of the system (type       *)
(*                                   abbreviations over the type variable K) *)
(*   BEAL_WP_EXISTS_CLOSURE          an algebraic closure of a number field, *)
(*                                   of type K#num, is algebraically closed, *)
(*                                   of characteristic 0 and algebraic over  *)
(*                                   its prime field                         *)
(*   BEAL_WP_EXISTS_SYSTEM_OF_VALID  the polymorphic step                    *)
(*                                                                           *)
(* A pricing system is data (the tuple P:beal_wp_system with the validity    *)
(* beal_wp_system (:B) (:I) k P of Beal/beal_window_price_system.ml), and    *)
(* BEAL_WP_FROM_INPUTS is an existence theorem: a file that uses it has the  *)
(* needs line of this file and cites BEAL_WP_FROM_INPUTS.                    *)
(*                                                                           *)
(* The statement, and how it is used.                                        *)
(*   BEAL_WP_FROM_INPUTS                                                     *)
(*     !k:K ring. number_field k                                             *)
(*        ==> ?P:beal_wp_system.                                             *)
(*              beal_wp_system (:beal_wp_arena) (:beal_wp_ix) k P            *)
(* - The only hypothesis is number_field k: the laws that the proof uses are *)
(*   theorems of their files (below), not hypotheses.                        *)
(* - The types. A pricing system is a system for the scaled models of one    *)
(*   pair of types, the phantom arguments of beal_wp_system: the arena type  *)
(*   and the outer index type. The statement names the types that the proof  *)
(*   builds, with two type abbreviations over the type variable K:           *)
(*     beal_wp_arena  the arena field of the Gauss system of                 *)
(*                    BEAL_GAUSS_EXISTENCE over the algebraic closure of K:  *)
(*                    beal_garena (Beal/beal_gauss_extend.ml) at A := K#num, *)
(*                    the type of the algebraic closure                      *)
(*                    (EXISTS_ALGEBRAIC_CLOSURE);                            *)
(*     beal_wp_ix     the index type of the zoom of BEAL_GAUSS_EXISTS_ZOOM:  *)
(*                    beal_gzoom_ix (Beal/beal_gauss_zoom.ml) at the samples *)
(*                    W := beal_gsample                                      *)
(*                    (Beal/beal_gauss_constant_tensors.ml) of that system.  *)
(*   A file that uses the theorem never needs to know them: every statement  *)
(*   about a system is polymorphic in the phantom types (:B) (:I), so after  *)
(*     MP_TAC(ISPEC k BEAL_WP_FROM_INPUTS) THEN ASM_REWRITE_TAC[] THEN       *)
(*     DISCH_THEN(CHOOSE_THEN ASSUME_TAC)                                    *)
(*   the assumption beal_wp_system (..) (..) k P matches the hypothesis      *)
(*   beal_wp_system (:B) (:I) k P of those statements by MATCH_MP, which     *)
(*   instantiates B and I (as in Beal/beal_spectral_bound_inequality.ml, at  *)
(*   the type complex). The two abbreviations and beal_wp_system are over    *)
(*   the type variable K: for a field k of another type (k:complex ring)     *)
(*   ISPEC instantiates K, and a quotation cannot name the two types or      *)
(*   annotate P:beal_wp_system (leave P without annotation). A proof of      *)
(*   something for all scaled models (a transfer) proves it for Z:beal_sm at *)
(*   these two types.                                                        *)
(* - The system is not named (it depends on the choices of the system, the   *)
(*   zoom and the place). BEAL_WP_EXISTS_SYSTEM_OF_VALID gives, for any      *)
(*   valid Gauss system with a zoom and any finite place, a system at the    *)
(*   arena type of that system and the index type of that zoom.              *)
(*                                                                           *)
(* The laws and their files (each is a needs line):                          *)
(*   the existence of Gauss systems  Beal/beal_gauss_existence.ml            *)
(*                                   (BEAL_GAUSS_EXISTENCE is cited by the   *)
(*                                   proof)                                  *)
(*   the cost laws                   Beal/beal_cone.ml                       *)
(*   the penalty bound               Beal/beal_degree_penalty.ml             *)
(*   the universal Bose laws         Beal/beal_bose_existence.ml             *)
(*   the profile laws                Beal/beal_profile_existence.ml          *)
(*   the sensor formula              Beal/beal_sensor_main.ml (see the head  *)
(*                                   of Beal/beal_sensor_formula.ml)         *)
(* The proof of this file uses the last five only through                    *)
(* BEAL_GAUSS_ZOOM_SHEET (Beal/beal_window_protocol_main.ml) and             *)
(* BEAL_WP_EXISTS_SYSTEM_OF_SHEET                                            *)
(* (Beal/beal_window_price_protocol_bounds.ml).                              *)
(* Inputs: Beal/beal_window_price_protocol_bounds.ml                         *)
(* (BEAL_WP_EXISTS_SYSTEM_OF_SHEET), Beal/beal_window_protocol_main.ml       *)
(* (BEAL_GAUSS_ZOOM_SHEET), Beal/beal_gauss_zoom.ml                          *)
(* (BEAL_GAUSS_EXISTS_ZOOM), the six files above; Library/fieldtheory.ml     *)
(* (EXISTS_ALGEBRAIC_CLOSURE, ALGEBRAIC_EXTENSION_TRANS,                     *)
(* ALGEBRAIC_OVER_RANGE, PRIME_SUBFIELD_MONOMORPHIC_IMAGE) and               *)
(* Tensor/tr_arith_place_below.ml (TR_ARITH_P_PLACES_NONEMPTY: a place above *)
(* 2).                                                                       *)
(* Arithmetic priority: real. No index variable; no set abstraction.         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_protocol_bounds.ml";;
needs "Beal/beal_window_protocol_main.ml";;
needs "Beal/beal_gauss_zoom.ml";;
needs "Beal/beal_gauss_existence.ml";;     (* the existence of Gauss systems *)
needs "Beal/beal_cone.ml";;                (* the cost laws *)
needs "Beal/beal_degree_penalty.ml";;      (* the penalty bound *)
needs "Beal/beal_bose_existence.ml";;      (* the universal Bose laws *)
needs "Beal/beal_profile_existence.ml";;   (* the profile laws *)
needs "Beal/beal_sensor_main.ml";;         (* the sensor formula *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The types of the pricing system that exists: the arena type and the       *)
(* outer index type of the scaled models over which it is a system.          *)
(* beal_wp_arena is beal_garena (Beal/beal_gauss_extend.ml: the field of     *)
(* fractions of the polynomials in the variables R x N) over the type K#num  *)
(* of the algebraic closure of K; beal_wp_ix is beal_gzoom_ix                *)
(* (Beal/beal_gauss_zoom.ml) at the samples beal_gsample                     *)
(* (Beal/beal_gauss_constant_tensors.ml) over that arena.                    *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_wp_arena",
 `:((real#num->num)->K#num)#((real#num->num)->K#num)->bool`);;

new_type_abbrev("beal_wp_ix",
 `:(((K->bool)#(real)option)->num#num->
    ((beal_wp_arena->real)#((real^2)layout->(idx->beal_wp_arena)->real))->
    real)#(num#num)`);;

(* ------------------------------------------------------------------------- *)
(* The two steps of the proof of BEAL_WP_FROM_INPUTS.                        *)
(* ------------------------------------------------------------------------- *)

(* The algebraic closure of a number field with what BEAL_GAUSS_EXISTENCE    *)
(* asks of it. Its type is K#num (EXISTS_ALGEBRAIC_CLOSURE).                 *)
let BEAL_WP_EXISTS_CLOSURE = prove
 (`!k:K ring.
        number_field k
        ==> ?(ka:(K#num)ring) e.
                algebraically_closed_field ka /\ ring_char ka = 0 /\
                (!x. x IN ring_carrier ka
                     ==> algebraic_over (subfield_generated ka {},ka) I x) /\
                ring_homomorphism (k,ka) e`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
  MP_TAC(ISPEC `k:K ring` EXISTS_ALGEBRAIC_CLOSURE) THEN
  ASM_REWRITE_TAC[algebraic_closure] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:(K#num)ring` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:K->K#num` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [algebraic_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE];
    X_GEN_TAC `x:K#num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`I:K->K`; `j:K->K#num`; `subfield_generated (k:K ring) {}`; `k:K ring`;
      `c:(K#num)ring`] ALGEBRAIC_EXTENSION_TRANS) THEN
    ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; I_O_ID; algebraic_extension;
      ALGEBRAIC_OVER_RANGE; field_extension; PRIME_SUBFIELD_MONOMORPHIC_IMAGE;
      SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

(* The pricing system of a zoom of a valid Gauss system, at the arena type B *)
(* of the system and the index type J of the zoom (polymorphic). From        *)
(* BEAL_GAUSS_ZOOM_SHEET and BEAL_WP_EXISTS_SYSTEM_OF_SHEET.                 *)
let BEAL_WP_EXISTS_SYSTEM_OF_VALID = prove
 (`!(k:K ring) (ka:A ring) e (S:beal_gsys) (Q:beal_gzoom) v0.
        beal_gauss_system k ka e S /\ beal_gauss_zoom k S Q /\
        beal_gauss_system_valid k ka e S /\
        ring_char ka = 0 /\ algebraically_closed_field ka /\
        v0 IN tr_arith_fin_place k
        ==> ?P:beal_wp_system. beal_wp_system (:B) (:J) k P`,
  ASM_SMT_TAC[BEAL_WP_EXISTS_SYSTEM_OF_SHEET; BEAL_GAUSS_ZOOM_SHEET]);;

(* ------------------------------------------------------------------------- *)
(* The existence of a pricing system over every number field.                *)
(* ------------------------------------------------------------------------- *)

(* From the statements above, the law BEAL_GAUSS_EXISTENCE,                  *)
(* BEAL_GAUSS_EXISTS_ZOOM and a place above 2.                               *)
let BEAL_WP_FROM_INPUTS = prove
 (`!k:K ring.
        number_field k
        ==> ?P:beal_wp_system.
                beal_wp_system (:beal_wp_arena) (:beal_wp_ix) k P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_WP_EXISTS_CLOSURE) THEN
  DISCH_THEN(X_CHOOSE_THEN `ka:(K#num)ring`
   (X_CHOOSE_THEN `e:K->K#num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:K ring`; `ka:(K#num)ring`; `e:K->K#num`]
    BEAL_GAUSS_EXISTENCE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_GAUSS_EXISTS_ZOOM) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `2`] TR_ARITH_P_PLACES_NONEMPTY) THEN
  ASM_SMT_TAC[PRIME_2; TR_ARITH_MEM_P_PLACES;
    BEAL_WP_EXISTS_SYSTEM_OF_VALID]);;

type_invention_error := false;;
