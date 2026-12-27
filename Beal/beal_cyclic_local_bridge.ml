(* ========================================================================= *)
(* Beal's conjecture, the bridge, second half: the vocabulary of the local   *)
(* bridge (definitions only, with one short lemma). At a prime, the local    *)
(* predicate of the cyclic height inequality (Beal/beal_cyclic_local.ml) is  *)
(* turned into a flag of the spectral inequality (Beal/beal_spectral.ml)     *)
(* that fits the row of the cover and pays a credible gain.                  *)
(*                                                                           *)
(*   beal_cyclic_freq q  (a beal_band)   the frequency band [1/q,1)          *)
(*   beal_cyclic_credible fl sg q g      a guaranteed contribution at a flag *)
(*   beal_cyclic_shape_penalty s fl      the penalty of the flag fl          *)
(*   beal_cyclic_shape_corr s f w z      the height correction at a finite   *)
(*                                       place                               *)
(* The local bridge is the theorem BEAL_CYCLIC_LOCAL_BRIDGE                  *)
(* (Beal/beal_cyclic_local_estimate.ml); how its statement is written is     *)
(* said in the header of that file.                                          *)
(*                                                                           *)
(* Representation (Beal/beal_cyclic_jets.ml, Beal/beal_spectral.ml): the     *)
(* numbers are algebraic numbers measured by an absolute value f with        *)
(* beal_pabs p f. A flag is fl:beal_flag, a band is a beal_band. Flags are   *)
(* named fl, absolute values f, shapes s.                                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - beal_cyclic_freq q is beal_band_mk (inv q) (&1), which is the band      *)
(*   [1/q,1) when 1 < q (BEAL_CYCLIC_FREQ) and an unspecified band           *)
(*   otherwise. Every statement that uses it has the hypothesis &1 < q;      *)
(*   beal_cyclic_credible is only meaningful under it.                       *)
(* - beal_cyclic_credible is a conjunction of four conditions; the second    *)
(*   is an implication.                                                      *)
(* - beal_cyclic_shape_penalty: the argument of the logarithm,               *)
(*   a^2 + e a b + b^2 for the first row (a,b) of the flag, is positive for  *)
(*   every flag (the row is not zero and the form is positive definite for   *)
(*   e = 0, 1).                                                              *)
(* - beal_cyclic_shape_corr: log(max 1 (f z)) has an argument >= 1. The      *)
(*   second logarithm, of the larger norm of the two entries of the row, is  *)
(*   lib_rlog (Tensor/lib_real_log.ml: log(abs x), and 0 at 0); its argument *)
(*   is positive when w is a root of the shape and w, z are algebraic.       *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_local.ml (the shape, the local predicate),       *)
(* Beal/beal_spectral.ml (flags, beal_spectral_flag_psi), Beal/beal_band.ml, *)
(* Tensor/lib_real_log.ml (through Beal/beal_prelude.ml).                    *)
(* Priority: num (every binder is annotated).                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cyclic_local.ml";;
needs "Beal/beal_spectral.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* The frequency band [1/q,1) (for 1 < q) *)
let beal_cyclic_freq = new_definition
 `beal_cyclic_freq (q:real) = beal_band_mk (inv q) (&1)`;;

(* The ends of the band *)
let BEAL_CYCLIC_FREQ = prove
 (`!q:real. &1 < q
            ==> beal_band_lo(beal_cyclic_freq q) = inv q /\
                beal_band_hi(beal_cyclic_freq q) = &1`,
  ASM_SMT_TAC[beal_cyclic_freq; BEAL_BAND_MK; REAL_LT_INV_EQ; REAL_LT_INV2]);;

(* A guaranteed contribution at a flag (four conditions); meaningful for     *)
(* 1 < q                                                                     *)
let beal_cyclic_credible = new_definition
 `beal_cyclic_credible (fl:beal_flag) (sg:real) (q:real) (g:real) <=>
        (q - &1) * g <=
        beal_spectral_flag_psi fl (beal_cyclic_freq q) -
        beal_spectral_flag_w fl * sg /\
        (&0 < beal_spectral_flag_w fl ==> &0 <= sg) /\
        beal_spectral_flag_w fl <=
        sqrt q * exp(--sg / &2) * beal_spectral_flag_c fl /\
        (q - &1) * g <= &2 * (&1 - &1 / sqrt q) * beal_spectral_flag_w fl`;;

let beal_cyclic_shape_penalty = new_definition
 `beal_cyclic_shape_penalty (s:beal_cyclic_shape) (fl:beal_flag) =
        (log(real_of_int(FST(beal_spectral_flag_alpha fl)) pow 2 +
             &(beal_cyclic_shape_e s) *
             real_of_int(FST(beal_spectral_flag_alpha fl)) *
             real_of_int(SND(beal_spectral_flag_alpha fl)) +
             real_of_int(SND(beal_spectral_flag_alpha fl)) pow 2) +
         log(&2) - beal_cyclic_shape_delta s) / &2`;;

(* The height correction at a finite place *)
let beal_cyclic_shape_corr = new_definition
 `beal_cyclic_shape_corr (s:beal_cyclic_shape) (f:complex->real)
                         (w:complex) (z:complex) =
        log(max (&1) (f z)) -
        lib_rlog(max (f(FST(beal_cyclic_shape_row s w z)))
                     (f(SND(beal_cyclic_shape_row s w z))))`;;

type_invention_error := false;;
