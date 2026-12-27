(* ========================================================================= *)
(* Internal scales of a pulse: the powering exponent k, the large parameter  *)
(* B, and the geometric scales expressed as powers of B.                     *)
(*                                                                           *)
(* Encoding. The parameters are a pair p:num#real with the predicate         *)
(* rh_resonance_params q p (six conditions: 2 <= q, 2 <= k, k is a power of  *)
(* q, k <= B, 100 q <= B, 10^4 <= B); the accessors are                      *)
(* rh_resonance_params_k p = FST p and rh_resonance_params_b p = SND p (the  *)
(* parameter B). The scales chi, T, U, g, wf, W, eta, c, sigma, zeta, w0,    *)
(* kappa are rh_resonance_params_chi, _t, _u, _g, _wf, _w, _eta, _c, _sigma, *)
(* _zeta, _w0, _kappa (functions of p; inverses are inv).                    *)
(*                                                                           *)
(* The theorems assume rh_resonance_params q p.                              *)
(*                                                                           *)
(* Priority: prioritize_real; naturals are typed.                            *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 30 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/transcendentals.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_resonance_params_k = new_definition
 `rh_resonance_params_k (p:num#real) = FST p`;;

let rh_resonance_params_b = new_definition
 `rh_resonance_params_b (p:num#real) = SND p`;;

let rh_resonance_params = new_definition
 `rh_resonance_params (q:num) (p:num#real) <=>
        2 <= q /\
        2 <= rh_resonance_params_k p /\
        (?a. rh_resonance_params_k p = q EXP a) /\
        &(rh_resonance_params_k p) <= rh_resonance_params_b p /\
        &100 * &q <= rh_resonance_params_b p /\
        &10 pow 4 <= rh_resonance_params_b p`;;

(* ------------------------------------------------------------------------- *)
(* The scales.                                                               *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_params_chi = new_definition
 `rh_resonance_params_chi (p:num#real) = inv(rh_resonance_params_b p pow 12)`;;

let rh_resonance_params_t = new_definition
 `rh_resonance_params_t (p:num#real) = rh_resonance_params_b p pow 120`;;

let rh_resonance_params_u = new_definition
 `rh_resonance_params_u (p:num#real) = rh_resonance_params_b p pow 130`;;

let rh_resonance_params_g = new_definition
 `rh_resonance_params_g (p:num#real) = inv(rh_resonance_params_b p pow 200)`;;

let rh_resonance_params_wf = new_definition
 `rh_resonance_params_wf (p:num#real) = inv(rh_resonance_params_b p pow 250)`;;

let rh_resonance_params_w = new_definition
 `rh_resonance_params_w (p:num#real) = rh_resonance_params_b p pow 5000`;;

let rh_resonance_params_eta = new_definition
 `rh_resonance_params_eta (p:num#real) = inv(rh_resonance_params_b p pow 2)`;;

let rh_resonance_params_c = new_definition
 `rh_resonance_params_c (p:num#real) = inv(rh_resonance_params_b p pow 60)`;;

let rh_resonance_params_sigma = new_definition
 `rh_resonance_params_sigma (p:num#real) =
        inv(rh_resonance_params_b p pow 45)`;;

let rh_resonance_params_zeta = new_definition
 `rh_resonance_params_zeta (p:num#real) = inv(rh_resonance_params_b p pow 40)`;;

let rh_resonance_params_w0 = new_definition
 `rh_resonance_params_w0 (p:num#real) = inv(rh_resonance_params_b p pow 15)`;;

let rh_resonance_params_kappa = new_definition
 `rh_resonance_params_kappa (p:num#real) =
        rh_resonance_params_sigma p / rh_resonance_params_t p`;;

(* ------------------------------------------------------------------------- *)
(* Basic bounds and positivity.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_PARAMS_B_POS = prove
 (`!q p. rh_resonance_params q p ==> &0 < rh_resonance_params_b p`,
  ASM_SMT_TAC[rh_resonance_params]);;

let RH_RESONANCE_PARAMS_K_POS = prove
 (`!q p. rh_resonance_params q p ==> 0 < rh_resonance_params_k p`,
  REWRITE_TAC[rh_resonance_params] THEN REPEAT STRIP_TAC THEN ASM_ARITH_TAC);;

let RH_RESONANCE_PARAMS_Q_LE = prove
 (`!q p. rh_resonance_params q p ==> &q <= rh_resonance_params_b p`,
  ASM_SMT_TAC[rh_resonance_params]);;

let RH_RESONANCE_PARAMS_T_POS = prove
 (`!q p. rh_resonance_params q p ==> &0 < rh_resonance_params_t p`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_B_POS; rh_resonance_params_t; REAL_POW_LT]);;

let RH_RESONANCE_PARAMS_U_POS = prove
 (`!q p. rh_resonance_params q p ==> &0 < rh_resonance_params_u p`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_B_POS; rh_resonance_params_u; REAL_POW_LT]);;

let RH_RESONANCE_PARAMS_G_POS = prove
 (`!q p. rh_resonance_params q p ==> &0 < rh_resonance_params_g p`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_B_POS; rh_resonance_params_g; REAL_LT_INV;
    REAL_POW_LT]);;

let RH_RESONANCE_PARAMS_WF_POS = prove
 (`!q p. rh_resonance_params q p ==> &0 < rh_resonance_params_wf p`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_B_POS; rh_resonance_params_wf; REAL_LT_INV;
    REAL_POW_LT]);;

let RH_RESONANCE_PARAMS_W_POS = prove
 (`!q p. rh_resonance_params q p ==> &0 < rh_resonance_params_w p`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_B_POS; rh_resonance_params_w; REAL_POW_LT]);;

let RH_RESONANCE_PARAMS_ETA_POS = prove
 (`!q p. rh_resonance_params q p ==> &0 < rh_resonance_params_eta p`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_B_POS; rh_resonance_params_eta; REAL_LT_INV;
    REAL_POW_LT]);;

let RH_RESONANCE_PARAMS_C_POS = prove
 (`!q p. rh_resonance_params q p ==> &0 < rh_resonance_params_c p`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_B_POS; rh_resonance_params_c; REAL_LT_INV;
    REAL_POW_LT]);;

let RH_RESONANCE_PARAMS_SIGMA_POS = prove
 (`!q p. rh_resonance_params q p ==> &0 < rh_resonance_params_sigma p`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_B_POS; rh_resonance_params_sigma; REAL_LT_INV;
    REAL_POW_LT]);;

let RH_RESONANCE_PARAMS_ZETA_POS = prove
 (`!q p. rh_resonance_params q p ==> &0 < rh_resonance_params_zeta p`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_B_POS; rh_resonance_params_zeta; REAL_LT_INV;
    REAL_POW_LT]);;

let RH_RESONANCE_PARAMS_KAPPA_POS = prove
 (`!q p. rh_resonance_params q p ==> &0 < rh_resonance_params_kappa p`,
  ASM_SMT_TAC[rh_resonance_params_kappa; REAL_LT_DIV;
    RH_RESONANCE_PARAMS_SIGMA_POS; RH_RESONANCE_PARAMS_T_POS]);;
