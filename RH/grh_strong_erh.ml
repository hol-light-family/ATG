(* ========================================================================= *)
(* The strong form of the extended Riemann hypothesis for Dedekind zeta      *)
(* functions, deduced from the theorem of RH/extended_riemann_hypothesis.ml: *)
(* for a number field k and every entire g with g s = (s - 1) dedekind_zeta  *)
(* k s for Re s > 1, every zero of g in the whole plane has real part 1/2 or *)
(* is a nonpositive integer.                                                 *)
(*                                                                           *)
(*   ERH_GRH_DEDEKIND_ZETA_ZEROS                                             *)
(*   |- !k g. number_field k /\ g holomorphic_on (:complex) /\               *)
(*            (!s. &1 < Re s ==> g s = (s - Cx(&1)) dedekind_zeta k s)       *)
(*            ==> !s. g s = Cx(&0) ==> Re s = &1 / &2 \/ ?n. s = --Cx(&n)    *)
(*                                                                           *)
(* (k:A ring; products are written as juxtaposition in the comments.) The    *)
(* statement is for every entire g that continues                            *)
(* (s - 1) dedekind_zeta k s, not only for the one that                      *)
(* ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE (RH/extended_riemann_hypothesis.ml)  *)
(* gives. That theorem puts the zeros in the strip 0 < Re s < 1 on the       *)
(* critical line; here the zeros off the line are shown to be nonpositive    *)
(* integers. Which of these are zeros is settled in RH/erh_grh_sharp.ml (the *)
(* negative integers) and RH/grh_sharp_zero.ml (the point 0).                *)
(*                                                                           *)
(* Route.                                                                    *)
(*  - g is the function that ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE gives      *)
(*    (identity theorem, ERH_IS_CONTINUATION_EQ_OF_AGREES of                 *)
(*    RH/erh_dedekind_zeta.ml), so its zeros in the strip are on the line.   *)
(*  - Re s >= 1: no zeros (ERH_HECKE_L_NONVANISHING of                       *)
(*    RH/erh_hecke_prime.ml for the trivial character, through               *)
(*    ERH_HECKE_CONTINUATION_EQ_L of RH/erh_hecke_zeta.ml, and g(1) <> 0).   *)
(*  - Re s <= 0, s <> 0: g is the function h = Q Zt of                       *)
(*    ERH_GRH_TATE_TRIVIAL_DATA (RH/erh_grh_tate.ml). A zero s of Zt would   *)
(*    give the zero 1 - s of Zt, hence of h, with Re(1 - s) >= 1, by the     *)
(*    functional equation cv Zt(1 - s) = cw(s) Zt(s). So Q s = 0, and        *)
(*    Q s = inv(c0 G s) / s makes s a zero of the Gamma factor               *)
(*    G = erh_tate_arch_gamma k {} (RH/erh_tate_arch.ml): the product over   *)
(*    the real embeddings of pi^(-s/2) Gamma(s/2), times                     *)
(*    ((2 pi)^-s Gamma(s))^r2, r2 = CARD(complex_infinite_places k). In HOL  *)
(*    cgamma is 0 at its poles (CGAMMA_EQ_0 of Multivariate/gamma.ml), so    *)
(*    the zeros of G are nonpositive integers.                               *)
(*  - s = 0 is of the form --Cx(&n) itself.                                  *)
(*                                                                           *)
(* Lemmas (ERH_GRH_GAMMA_ZEROS and ERH_GRH_CONTINUATION_LEFT_ZEROS are used  *)
(* again in RH/erh_grh_sharp.ml):                                            *)
(*   ERH_GRH_GAMMA_ZEROS   G s = 0 <=> ?n. s = --Cx(&n) /\                   *)
(*       (EVEN n \/ ~(complex_infinite_places k = {}));                      *)
(*   ERH_GRH_CONTINUATION_NONZERO_RIGHT   a continuation has no zero on      *)
(*       Re s >= 1;                                                          *)
(*   ERH_GRH_CONTINUATION_LEFT_ZEROS   a zero s <> 0 of a continuation on    *)
(*       Re s <= 0 is a zero of G.                                           *)
(*                                                                           *)
(* Encoding. number_field k is defined in ANT/numfield.ml and                *)
(* dedekind_zeta k in ANT/dedekind_zeta.ml (the Dirichlet series of the      *)
(* ideal counts); entire is g holomorphic_on (:complex). In the lemmas a     *)
(* continuation is a g with erh_is_continuation k g                          *)
(* (RH/erh_dedekind_zeta.ml): g is entire, g(1) <> 0 and                     *)
(* g s = (s - 1) dedekind_zeta k s for Re s > 1. real_embeddings k is        *)
(* defined in ANT/infinite_places.ml and complex_infinite_places k in        *)
(* FLT/infinite_adele_mixed.ml (the infinite places that do not come         *)
(* from a real embedding).                                                   *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_hecke_prime.ml";;
needs "RH/erh_hecke_zeta.ml";;
needs "RH/extended_riemann_hypothesis.ml";;
needs "RH/erh_grh_tate.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The zeros of the Gamma factor of the trivial character.                   *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_GAMMA_ZEROS_LEMMA = prove
 (`(!(s:complex) n. s / Cx(&2) + Cx(&n) = Cx(&0) <=> s = --Cx(&(2 * n))) /\
   (!(s:complex) n. s + Cx(&n) = Cx(&0) <=> s = --Cx(&n))`,
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN CONJ_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

let ERH_GRH_GAMMA_ZEROS = prove
 (`!(k:A ring) s.
        number_field k
        ==> (erh_tate_arch_gamma k {} s = Cx(&0) <=>
             ?n. s = --Cx(&n) /\
                 (EVEN n \/ ~(complex_infinite_places k = {})))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_TATE_ARCH_REAL_EMBEDDINGS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    MATCH_MP FINITE_INFINITE_PLACES_REAL_COMPLEX) THEN
  SUBGOAL_THEN `real_embeddings (k:A ring) = {}
                ==> ~(complex_infinite_places k = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[complex_infinite_places; real_infinite_places; infinite_places;
     IMAGE_EQ_EMPTY; COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[erh_tate_arch_gamma; erh_tate_arch_gamma_r; NOT_IN_EMPTY;
    COMPLEX_ADD_RID; CPRODUCT_CONST; COMPLEX_ENTIRE; COMPLEX_POW_EQ_0;
    CPOW_EQ_0; CX_INJ; PI_NZ; CARD_EQ_0; REAL_ENTIRE; REAL_OF_NUM_EQ; ARITH_EQ;
    CGAMMA_EQ_0; ERH_GRH_GAMMA_ZEROS_LEMMA] THEN ASM_SMT_TAC[EVEN_EXISTS]);;

(* ------------------------------------------------------------------------- *)
(* A continuation has no zero on Re s >= 1.                                  *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_CONTINUATION_NONZERO_RIGHT = prove
 (`!(k:A ring) g s.
        number_field k /\ erh_is_continuation k g /\ &1 <= Re s
        ==> ~(g s = Cx(&0))`,
  ASM_SMT_TAC[erh_is_continuation; ERH_HECKE_L_NONVANISHING;
    ERH_HECKE_FINITE_ORDER_ONE; FINITE_EMPTY; EMPTY_SUBSET;
    ERH_HECKE_CONTINUATION_EQ_L; RH_MEROMORPHIC_ZETA_ZERO_IFF]);;

(* ------------------------------------------------------------------------- *)
(* A zero s <> 0 of a continuation on Re s <= 0 is a zero of the Gamma       *)
(* factor (the functional equation of Zt and the formula for Q).             *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_CONTINUATION_LEFT_ZEROS = prove
 (`!(k:A ring) g s.
        number_field k /\ erh_is_continuation k g /\
        Re s <= &0 /\ ~(s = Cx(&0)) /\ g s = Cx(&0)
        ==> erh_tate_arch_gamma k {} s = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `h:complex->complex`
   (X_CHOOSE_THEN `Q:complex->complex` (X_CHOOSE_THEN `Zt:complex->complex`
   (X_CHOOSE_THEN `cv:complex` (X_CHOOSE_THEN `cw:complex->complex`
   (X_CHOOSE_THEN `c0:real` STRIP_ASSUME_TAC))))) o
   MATCH_MP ERH_GRH_TATE_TRIVIAL_DATA) THEN
  ASM_SMT_TAC[ERH_GRH_SHARP_EQ_EULER; ERH_GRH_CONTINUATION_NONZERO_RIGHT;
    RE_SUB; RE_CX; COMPLEX_ENTIRE; COMPLEX_DIV_EQ_0; COMPLEX_INV_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The strong form of ERH, for every continuation g.                         *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_DEDEKIND_ZETA_ZEROS = prove
 (`!(k:A ring) g.
        number_field k /\ g holomorphic_on (:complex) /\
        (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s)
        ==> !s. g s = Cx(&0) ==> Re s = &1 / &2 \/ ?n. s = --Cx(&n)`,
  ASM_SMT_TAC[ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE; erh_is_continuation;
    ERH_IS_CONTINUATION_EQ_OF_AGREES; ERH_GRH_CONTINUATION_NONZERO_RIGHT;
    COMPLEX_NEG_0; ERH_GRH_CONTINUATION_LEFT_ZEROS; ERH_GRH_GAMMA_ZEROS]);;
