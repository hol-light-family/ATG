(* ========================================================================= *)
(* A Gauss system satisfying the product formula on constant tensors: over   *)
(* every algebraically closed field of characteristic 0 that is algebraic    *)
(* over Q, and every embedding of a number field into it, there is a Gauss   *)
(* system with a core (BEAL_GAUSS_EXISTS_CORE; the file has no definition).  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The hypotheses on the field ka are written as in                        *)
(*   Beal/beal_gauss_box.ml; the embedding is i with                         *)
(*   ring_homomorphism (k,ka) i.                                             *)
(* - The statement names the types that the proof builds: the arena field    *)
(*   is fraction_ring (poly_ring ka (:real#num)), of the type beal_garena    *)
(*   over A (Beal/beal_gauss_extend.ml), and the samples are codes of prices *)
(*   on it (Beal/beal_gauss_box.ml, beal_gcode at B = beal_garena). Two type *)
(*   abbreviations make the type of the system readable; they are defined    *)
(*   here, the first file that states a system of this type, and used again  *)
(*   in Beal/beal_gauss_existence.ml and in the files that use it:           *)
(*     :beal_gprice    a price on the arena field (beal_pmb at beal_garena)  *)
(*     :beal_gsample   a sample: the code of such a price (beal_gcode at     *)
(*                     beal_garena)                                          *)
(*   Both have the type variable A.                                          *)
(* - The cold price with the product formula. Tensor/rh_price_global.ml (not *)
(*   in the prelude) has it for the field                                    *)
(*   algebraic_numbers only (RH_COLD_PRICE_EXISTS_PF). So this file has NO   *)
(*   needs line for Tensor/rh_price_global.ml: it takes the cold price over  *)
(*   a field of any type from the library statement                          *)
(*   BEAL_GAUSS_SUPPORT_COLD_PRICE_EXISTS_PF of                              *)
(*   Beal/beal_gauss_support_cold.ml, whose proof (a transport along an      *)
(*   isomorphism onto a subfield of algebraic_numbers) loads that file.      *)
(* Inputs: Beal/beal_gauss_core.ml (beal_gauss_core),                        *)
(* Beal/beal_gauss_mean_formula.ml (BEAL_GAUSS_CORE_OF_PRICES),              *)
(* Beal/beal_gauss_extend.ml (BEAL_GAUSS_EXISTS_EXTENDING, beal_garena),     *)
(* Beal/beal_gauss_support_cold.ml (the cold price). The theorem is proved   *)
(* from BEAL_GAUSS_CORE_OF_PRICES, BEAL_GAUSS_EXISTS_EXTENDING and the       *)
(* library statement.                                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_core.ml";;
needs "Beal/beal_gauss_mean_formula.ml";;
needs "Beal/beal_gauss_extend.ml";;
needs "Beal/beal_gauss_support_cold.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The types of the systems that exist: prices on the arena field            *)
(* fraction_ring (poly_ring ka (:real#num)), and samples that are codes of   *)
(* such prices (type variable A)                                             *)
new_type_abbrev("beal_gprice",
 `:(beal_garena)ring#(beal_garena->real)#
   ((real^2)layout->(idx->beal_garena)->real option)`);;

new_type_abbrev("beal_gsample",
 `:(beal_garena->real)#((real^2)layout->(idx->beal_garena)->real)`);;

(* There is a Gauss system with a core *)
let BEAL_GAUSS_EXISTS_CORE = prove
 (`!(k:K ring) (ka:A ring) i.
        number_field k /\ algebraically_closed_field ka /\
        ring_char ka = 0 /\
        (!x. x IN ring_carrier ka
             ==> algebraic_over (subfield_generated ka {},ka) I x) /\
        ring_homomorphism (k,ka) i
        ==> ?S:((A->beal_garena)#(real->num->beal_garena))#beal_gprice#
               ((K->bool)->real->beal_gsample->bool)#
               ((K->bool)->real->beal_gsample->beal_gprice)#
               ((K->bool)->real->(beal_gsample->real)->real).
              beal_gauss_system k ka i S /\ beal_gauss_core k ka i S`,
  ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
    BEAL_GAUSS_SUPPORT_COLD_PRICE_EXISTS_PF; BEAL_GAUSS_EXISTS_EXTENDING;
    BEAL_GAUSS_CORE_OF_PRICES]);;

type_invention_error := false;;
