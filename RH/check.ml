(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   the Riemann hypothesis                                                  *)
(*   the extended Riemann hypothesis for number fields                       *)
(*   forms of the generalized Riemann hypothesis                             *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "RH/check.ml";;                                                   *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=RH/check.ml HOL_ML_PATH=$PWD/init.ml \                        *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "RH/riemann_hypothesis.ml";;
needs "RH/extended_riemann_hypothesis.ml";;
needs "RH/grh_main.ml";;
needs "RH/grh_lfun.ml";;
needs "RH/grh_strong_erh.ml";;
needs "RH/grh_sharp_zero.ml";;
needs "RH/grh_hecke_rat.ml";;
needs "RH/grh_abelian.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["RH_MAIN_RIEMANN_HYPOTHESIS",RH_MAIN_RIEMANN_HYPOTHESIS;
  "RH_MAIN_RIEMANN_ZETA_ZEROS",RH_MAIN_RIEMANN_ZETA_ZEROS;
  "ERH_MAIN_CRITICAL_LINE",ERH_MAIN_CRITICAL_LINE;
  "ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE",ERH_MAIN_DEDEKIND_ZETA_CRITICAL_LINE;
  "ERH_MAIN_RIEMANN_HYPOTHESIS",ERH_MAIN_RIEMANN_HYPOTHESIS;
  "ERH_GRH_DIRICHLET_L_CRITICAL_LINE",ERH_GRH_DIRICHLET_L_CRITICAL_LINE;
  "ERH_GRH_PRIMITIVE_L_CRITICAL_LINE",ERH_GRH_PRIMITIVE_L_CRITICAL_LINE;
  "ERH_GRH_RIEMANN_HYPOTHESIS",ERH_GRH_RIEMANN_HYPOTHESIS;
  "ERH_GRH_RIEMANN_ZETA_ZEROS",ERH_GRH_RIEMANN_ZETA_ZEROS;
  "ERH_GRH_DEDEKIND_ZETA_CRITICAL_LINE_ALL",ERH_GRH_DEDEKIND_ZETA_CRITICAL_LINE_ALL;
  "ERH_GRH_DIRICHLET_L_NONZERO",ERH_GRH_DIRICHLET_L_NONZERO;
  "ERH_GRH_DIRICHLET_SERIES_NONZERO",ERH_GRH_DIRICHLET_SERIES_NONZERO;
  "ERH_GRH_DIRICHLET_SERIES_CRITICAL_LINE",ERH_GRH_DIRICHLET_SERIES_CRITICAL_LINE;
  "ERH_GRH_PRIMITIVE_L_ZEROS",ERH_GRH_PRIMITIVE_L_ZEROS;
  "ERH_GRH_EULER_FACTOR_NONZERO",ERH_GRH_EULER_FACTOR_NONZERO;
  "ERH_GRH_PRINCIPAL_FACTOR_HOLOMORPHIC",ERH_GRH_PRINCIPAL_FACTOR_HOLOMORPHIC;
  "ERH_GRH_PRINCIPAL_FACTOR_REAL",ERH_GRH_PRINCIPAL_FACTOR_REAL;
  "ERH_GRH_PRINCIPAL_FACTOR_MONO",ERH_GRH_PRINCIPAL_FACTOR_MONO;
  "ERH_GRH_EULER_MASCHERONI_POS",ERH_GRH_EULER_MASCHERONI_POS;
  "ERH_GRH_FINITE_PART_POS",ERH_GRH_FINITE_PART_POS;
  "ERH_GRH_PRINCIPAL_L_1_NONZERO",ERH_GRH_PRINCIPAL_L_1_NONZERO;
  "ERH_GRH_DIRICHLET_L_ZEROS",ERH_GRH_DIRICHLET_L_ZEROS;
  "ERH_GRH_GAMMA_ZEROS_LEMMA",ERH_GRH_GAMMA_ZEROS_LEMMA;
  "ERH_GRH_GAMMA_ZEROS",ERH_GRH_GAMMA_ZEROS;
  "ERH_GRH_CONTINUATION_NONZERO_RIGHT",ERH_GRH_CONTINUATION_NONZERO_RIGHT;
  "ERH_GRH_CONTINUATION_LEFT_ZEROS",ERH_GRH_CONTINUATION_LEFT_ZEROS;
  "ERH_GRH_DEDEKIND_ZETA_ZEROS",ERH_GRH_DEDEKIND_ZETA_ZEROS;
  "ERH_GRH_SHARP_ALGEBRA",ERH_GRH_SHARP_ALGEBRA;
  "ERH_GRH_SHARP_TRIVIAL_DATA",ERH_GRH_SHARP_TRIVIAL_DATA;
  "ERH_GRH_SHARP_CARD_PLACES",ERH_GRH_SHARP_CARD_PLACES;
  "ERH_GRH_SHARP_RECIP_CGAMMA",ERH_GRH_SHARP_RECIP_CGAMMA;
  "ERH_GRH_SHARP_GAMMA_R_INV",ERH_GRH_SHARP_GAMMA_R_INV;
  "ERH_GRH_SHARP_GAMMA_C_INV",ERH_GRH_SHARP_GAMMA_C_INV;
  "ERH_GRH_SHARP_RECIP_CGAMMA_HOLOMORPHIC",ERH_GRH_SHARP_RECIP_CGAMMA_HOLOMORPHIC;
  "ERH_GRH_SHARP_POW_LEMMA",ERH_GRH_SHARP_POW_LEMMA;
  "ERH_GRH_SHARP_GAMMA_INV_FACTOR",ERH_GRH_SHARP_GAMMA_INV_FACTOR;
  "ERH_GRH_SHARP_Q_AT_0",ERH_GRH_SHARP_Q_AT_0;
  "ERH_GRH_DEDEKIND_ZETA_ZERO_AT_0",ERH_GRH_DEDEKIND_ZETA_ZERO_AT_0;
  "ERH_GRH_DEDEKIND_ZETA_TRIVIAL_ZEROS",ERH_GRH_DEDEKIND_ZETA_TRIVIAL_ZEROS;
  "ERH_GRH_HECKE_RAT_PRIME_PLACE",ERH_GRH_HECKE_RAT_PRIME_PLACE;
  "ERH_GRH_HECKE_RAT_PLACE_CASES",ERH_GRH_HECKE_RAT_PLACE_CASES;
  "ERH_GRH_HECKE_RAT_PLACE_INJ",ERH_GRH_HECKE_RAT_PLACE_INJ;
  "ERH_GRH_HECKE_RAT_HDET",ERH_GRH_HECKE_RAT_HDET;
  "ERH_GRH_HECKE_RAT_CHI_UNIF",ERH_GRH_HECKE_RAT_CHI_UNIF;
  "ERH_GRH_HECKE_RAT_EULER",ERH_GRH_HECKE_RAT_EULER;
  "ERH_GRH_HECKE_RAT_CPRODUCT_EXCISE",ERH_GRH_HECKE_RAT_CPRODUCT_EXCISE;
  "ERH_GRH_HECKE_RAT_CPRODUCT_COMPARE",ERH_GRH_HECKE_RAT_CPRODUCT_COMPARE;
  "ERH_GRH_HECKE_RAT_EXCEPTIONAL_FINITE",ERH_GRH_HECKE_RAT_EXCEPTIONAL_FINITE;
  "ERH_GRH_HECKE_RAT_EULER_PRIMES",ERH_GRH_HECKE_RAT_EULER_PRIMES;
  "ERH_GRH_HECKE_RAT_DIR_FACTOR_NONZERO",ERH_GRH_HECKE_RAT_DIR_FACTOR_NONZERO;
  "ERH_GRH_HECKE_RAT_COMPARE",ERH_GRH_HECKE_RAT_COMPARE;
  "ERH_GRH_HECKE_RAT_DIR_FACTOR_HOLOMORPHIC",ERH_GRH_HECKE_RAT_DIR_FACTOR_HOLOMORPHIC;
  "ERH_GRH_HECKE_RAT_DIRICHLET_IDENTITY",ERH_GRH_HECKE_RAT_DIRICHLET_IDENTITY;
  "ERH_GRH_HECKE_RAT",ERH_GRH_HECKE_RAT;
  "ERH_GRH_FAMILY_PRODUCTS_CPRODUCT",ERH_GRH_FAMILY_PRODUCTS_CPRODUCT;
  "ERH_GRH_FAMILY_PRODUCTS_CORRECT",ERH_GRH_FAMILY_PRODUCTS_CORRECT;
  "ERH_GRH_ABELIAN_MATCH_ALL",ERH_GRH_ABELIAN_MATCH_ALL;
  "ERH_GRH_BAD_FINITE",ERH_GRH_BAD_FINITE;
  "ERH_GRH_ABELIAN_FACTOR",ERH_GRH_ABELIAN_FACTOR;
  "ERH_GRH_ANALYTIC_POINTWISE",ERH_GRH_ANALYTIC_POINTWISE;
  "ERH_GRH_ABELIAN_CHARS",ERH_GRH_ABELIAN_CHARS;
  "ERH_GRH_IS_L_EULER_EQ_OFF",ERH_GRH_IS_L_EULER_EQ_OFF;
  "ERH_GRH_L_EULER_EQ_OFF",ERH_GRH_L_EULER_EQ_OFF;
  "ERH_GRH_L_ZERO_OFF",ERH_GRH_L_ZERO_OFF;
  "ERH_GRH_ARTIN_LOCAL_VALUE_RESTRICTION",ERH_GRH_ARTIN_LOCAL_VALUE_RESTRICTION;
  "ERH_GRH_HECKE_ABELIAN",ERH_GRH_HECKE_ABELIAN;
  "ERH_GRH_ARTIN_ABELIAN",ERH_GRH_ARTIN_ABELIAN];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
