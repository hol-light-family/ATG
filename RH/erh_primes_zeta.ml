(* ========================================================================= *)
(* The degree-one prime series for the Dedekind zeta function of a general   *)
(* number field (the general version of RH/rh_primes_zeta.ml, which is the   *)
(* case K = Q, with its own continuation rh_primes_zeta_fn): for every       *)
(* continuation g of the Dedekind zeta function of k, the prime series       *)
(* counting the degree-one places above p (weights                           *)
(* CARD(erh_hecke_ones k p) * rh_primes_d_log p) has the negatives of the    *)
(* orders of the meromorphic zeta function as residues on the half-plane     *)
(* Re s > 1/2 (ERH_PRIMES_ZETA_HAS_RESIDUES).                                *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - The number field is k:A ring with number_field k; a continuation is    *)
(*    erh_is_continuation k g, and the meromorphic zeta function is          *)
(*    rh_meromorphic_zeta g (RH/erh_dedekind_zeta.ml,                        *)
(*    RH/rh_dedekind_zeta.ml).                                               *)
(*  - The degree-one places above p are erh_hecke_ones k p                   *)
(*    (RH/erh_hecke_defs.ml); the order is the integer                       *)
(*    erh_hecke_mero_order f s (RH/erh_hecke_mero.ml, 0 where the order is   *)
(*    not finite); its cast to C is Cx(real_of_int ...).                     *)
(*  - The proof uses ERH_HECKE_HAS_RESIDUES of RH/erh_hecke_prime.ml for     *)
(*    the trivial character and ERH_HECKE_CONTINUATION_EQ_L of               *)
(*    RH/erh_hecke_zeta.ml.                                                  *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_hecke_prime.ml";;
needs "RH/erh_hecke_zeta.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

let ERH_PRIMES_ZETA_HAS_RESIDUES = prove
 (`!(k:A ring) (g:complex->complex).
        number_field k /\ erh_is_continuation k g
        ==> rh_primes_has_residues
              (\p. Cx(&(CARD(erh_hecke_ones k p))) * Cx(rh_primes_d_log p))
              (\s. --Cx(real_of_int
                          (erh_hecke_mero_order (rh_meromorphic_zeta g) s)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(\x. Cx(&1)):adele->complex`]
    ERH_HECKE_HAS_RESIDUES) THEN
  ASM_SIMP_TAC[ERH_HECKE_FINITE_ORDER_ONE; ERH_HECKE_WEIGHT_ONE; erh_hecke_res;
               ERH_HECKE_CONTINUATION_EQ_L; int_neg_th; CX_NEG]);;
