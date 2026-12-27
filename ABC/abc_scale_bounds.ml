(* ========================================================================= *)
(* Basic bounds for the scale parameters: positivity, zeta <= 1,             *)
(* separation > 1 and mstar > 1.                                             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Scales as in ABC/abc_scale.ml (s:real#num, validity abc_scale s). N is  *)
(*   abc_scale_big_n: its theorem is ABC_SCALE_BIG_N_POS.                    *)
(* - ABC_SCALE_MSTAR_POS and ABC_SCALE_BIG_N_POS hold for every pair s (no   *)
(*   hypothesis), the others need abc_scale s.                               *)
(* - That n, mstar and N are not zero is covered by the positivity theorems  *)
(*   (ABC_SCALE_N_POS, ABC_SCALE_MSTAR_POS, ABC_SCALE_BIG_N_POS); no         *)
(*   separate theorems.                                                      *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 22 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_scale.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_SCALE_S_POS = prove
 (`!s:real#num. abc_scale s ==> &0 < abc_scale_s s`,
  ASM_SMT_TAC[abc_scale]);;

let ABC_SCALE_S_GT_ONE = prove
 (`!s:real#num. abc_scale s ==> &1 < abc_scale_s s`,
  ASM_SMT_TAC[abc_scale]);;

let ABC_SCALE_N_POS = prove
 (`!s:real#num. abc_scale s ==> 0 < abc_scale_n s`,
  REWRITE_TAC[abc_scale] THEN ARITH_TAC);;

let ABC_SCALE_CSTAR_POS = prove
 (`!s:real#num. abc_scale s ==> &0 < abc_scale_cstar s`,
  SIMP_TAC[abc_scale_cstar; REAL_POW_LT; ABC_SCALE_S_POS]);;

let ABC_SCALE_RHO_POS = prove
 (`!s:real#num. abc_scale s ==> &0 < abc_scale_rho s`,
  SIMP_TAC[abc_scale_rho; REAL_LT_DIV; REAL_POW_LT; ABC_SCALE_S_POS;
           REAL_LT_01]);;

let ABC_SCALE_ZETA_POS = prove
 (`!s:real#num. abc_scale s ==> &0 < abc_scale_zeta s`,
  SIMP_TAC[abc_scale_zeta; REAL_LT_DIV; ABC_SCALE_S_POS; REAL_LT_01]);;

let ABC_SCALE_ZETA_LT_ONE = prove
 (`!s:real#num. abc_scale s ==> abc_scale_zeta s < &1`,
  SIMP_TAC[abc_scale_zeta; REAL_LT_LDIV_EQ; ABC_SCALE_S_POS; REAL_MUL_LID;
    ABC_SCALE_S_GT_ONE]);;

let ABC_SCALE_ZETA_LE_ONE = prove
 (`!s:real#num. abc_scale s ==> abc_scale_zeta s <= &1`,
  SIMP_TAC[ABC_SCALE_ZETA_LT_ONE; REAL_LT_IMP_LE]);;

let ABC_SCALE_B_POS = prove
 (`!s:real#num. abc_scale s ==> &0 < abc_scale_b s`,
  SIMP_TAC[abc_scale_b; REAL_POW_LT; ABC_SCALE_S_POS]);;

let ABC_SCALE_MSTAR_POS = prove
 (`!s:real#num. 0 < abc_scale_mstar s`,
  SIMP_TAC[abc_scale_mstar; ABC_NAT_CEIL_POS; REAL_EXP_POS_LT]);;

let ABC_SCALE_BIG_N_POS = prove
 (`!s:real#num. 0 < abc_scale_big_n s`,
  SIMP_TAC[abc_scale_big_n; ABC_NAT_CEIL_POS; REAL_EXP_POS_LT]);;

let ABC_SCALE_SEPARATION_GT_ONE = prove
 (`!s:real#num. abc_scale s ==> &1 < abc_scale_separation s`,
  ASM_SMT_TAC[abc_scale_separation; REAL_LT_DIV;
    ABC_SCALE_ZETA_POS; ABC_SCALE_MSTAR_POS]);;

let ABC_SCALE_SEPARATION_POS = prove
 (`!s:real#num. abc_scale s ==> &0 < abc_scale_separation s`,
  MESON_TAC[ABC_SCALE_SEPARATION_GT_ONE; REAL_LT_TRANS; REAL_LT_01]);;

let ABC_SCALE_GAMMA_POS = prove
 (`!s:real#num. abc_scale s ==> &0 < abc_scale_gamma s`,
  SIMP_TAC[abc_scale_gamma; REAL_LT_DIV; REAL_POW_LT; ABC_SCALE_S_POS;
           REAL_LT_01]);;

let ABC_SCALE_A_POS = prove
 (`!s:real#num. abc_scale s ==> &0 < abc_scale_a s`,
  SIMP_TAC[abc_scale_a; REAL_LT_DIV; REAL_POW_LT; ABC_SCALE_S_POS;
           REAL_LT_01]);;

let ABC_SCALE_BETA_POS = prove
 (`!s:real#num. abc_scale s ==> &0 < abc_scale_beta s`,
  SIMP_TAC[abc_scale_beta; REAL_LT_DIV; REAL_POW_LT; ABC_SCALE_S_POS;
           REAL_LT_01]);;

let ABC_SCALE_LAM_POS = prove
 (`!s:real#num. abc_scale s ==> &0 < abc_scale_lam s`,
  SIMP_TAC[abc_scale_lam; REAL_LT_DIV; REAL_POW_LT; ABC_SCALE_S_POS;
           REAL_LT_01]);;

let ABC_SCALE_KAPPA_POS = prove
 (`!s:real#num. abc_scale s ==> &0 < abc_scale_kappa s`,
  SIMP_TAC[abc_scale_kappa; REAL_POW_LT; ABC_SCALE_S_POS]);;

let ABC_SCALE_CMASK_POS = prove
 (`!s:real#num. abc_scale s ==> &0 < abc_scale_cmask s`,
  SIMP_TAC[abc_scale_cmask; REAL_POW_LT; ABC_SCALE_S_POS]);;

let ABC_SCALE_EXP_ARG_POS = prove
 (`!s:real#num c. abc_scale s /\ &0 < c
                  ==> &0 < c * &(abc_scale_n s) * abc_scale_b s`,
  ASM_SMT_TAC[REAL_LT_MUL; ABC_SCALE_B_POS; ABC_SCALE_N_POS]);;

let ABC_SCALE_MSTAR_GT_ONE = prove
 (`!s:real#num. abc_scale s ==> 1 < abc_scale_mstar s`,
  ASM_SMT_TAC[abc_scale_mstar; ABC_NAT_CEIL_LE; REAL_NOT_LE;
    REAL_EXP_LT_1; ABC_SCALE_EXP_ARG_POS]);;
