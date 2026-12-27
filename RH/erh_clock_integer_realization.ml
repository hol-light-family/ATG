(* ========================================================================= *)
(* Realizing a clock job for a general number field K (Integral realization  *)
(* and estimates in the ERH paper). Only the correction output is built, as  *)
(* an integral signal r: split the anchor into its cells, run the formula on *)
(* that vector with one split per letter occurrence (a block reads one       *)
(* component, multiplies by the letter, splits and keeps one component), and *)
(* sum over the end cells. Widths are controlled by the charge of the        *)
(* formula and the birth errors are budgeted with rh_birth_can (composition  *)
(* adds errors; the total allowance depends on the number of leaves only).   *)
(* General version of RH/rh_clock_integer_realization.ml (K = Q).            *)
(*                                                                           *)
(*   ERH_CLOCK_REALIZATION           realizing a correction formula on the   *)
(*                                   integral letters                        *)
(*                                                                           *)
(* Encoding (RH/rh_clock_integer_run.ml, RH/rh_clock_integer_estimates.ml,   *)
(* RH/erh_reflection_fan_splitting.ml, RH/rh_resonance_birth_can.ml,         *)
(* RH/erh_primes_digit_width.ml).                                            *)
(*  - The ring is r = ring_of_integers kh for the number field kh:A ring     *)
(*    (HOL rings are commutative; in RH/rh_clock_integer_realization.ml it   *)
(*    is the ring of integers); the width bound is erh_width_le r, which     *)
(*    includes the typing (the element is in the carrier of r).              *)
(*  - States are views S with rh_birth_state S, the labels of a state are    *)
(*    the carrier of its view; rh_birth_can S e P (:H) (:L) has the phantom  *)
(*    cold price types, shared with the splitting theorem ERH_FAN_SPLITTING. *)
(*  - Signals on the labels, as in RH/erh_clock_peel_job.ml:                 *)
(*    rh_clock_is_split, rh_clock_run and rh_clock_trace are taken over      *)
(*    product_ring (rh_view_carrier Tv) (\v. r), whose elements are the      *)
(*    signals RESTRICTION'ed to the carrier: the compositions of x, of the   *)
(*    letters and of yy with f, and the components of a vector xs, are       *)
(*    restricted to the carrier. Vectors of signals are xs:idx->C->A.        *)
(*  - A fan is the data n x y cut with rh_fan n x y cut; the number of its   *)
(*    bins is CARD (rh_fan_bins n); the end cells are a set with ends SUBSET *)
(*    rh_fan_bins n; the walls are a function wall with rh_cell (wall cc) on *)
(*    the bins; the correction formula is e with                             *)
(*    rh_clock_is_correction p (rh_fan_bins n) t e rty for any phantom rty   *)
(*    (only its syntactic budget is used).                                   *)
(*  - The letters and the anchor are letters:rh_clock_letter->idx->A         *)
(*    (letters of the alphabet) and yy.                                      *)
(*  - ERH_CLOCK_REALIZATION is stated for kh:A ring with number_field kh.    *)
(*    The fan splitting theorem is no hypothesis: the proof cites the        *)
(*    theorem ERH_FAN_SPLITTING (RH/erh_reflection_fan_theorem.ml, which     *)
(*    this file also needs) at (:A) and the cold price types H, L.           *)
(*  - The two arguments of the proof do not depend on K and stand in         *)
(*    RH/rh_clock_integer_realization.ml for a ring r and a width predicate: *)
(*    RH_CLOCK_REALIZATION_CAN_RUN_OF_WIDTH (the induction) and              *)
(*    RH_CLOCK_REALIZATION_OF_WIDTH (split the anchor, run, sum over the end *)
(*    cells), cited here at ring_of_integers kh and erh_width_le; so does    *)
(*    ERH_CLOCK_REALIZATION_PROD (the label product ring of a ring r on      *)
(*    RESTRICTION'ed signals).                                               *)
(*  - ERH_CLOCK_REALIZATION assumes rh_clock_params p. The trace output is   *)
(*    RESTRICTION (rh_view_carrier Tv) r (r itself is unconstrained off the  *)
(*    carrier), as in RH/rh_clock_integer_realization.ml.                    *)
(*                                                                           *)
(* Priority: prioritize_real (widths, budgets); ring elements are typed.     *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

type_invention_error := false;;
needs "ANT/numfield.ml";;
needs "RH/rh_clock_formula_api.ml";;
needs "RH/rh_clock_integer_run.ml";;
needs "RH/erh_reflection_fan_splitting.ml";;
needs "RH/rh_clock_integer_estimates.ml";;
needs "RH/erh_primes_digit_width.ml";;
needs "RH/rh_resonance_birth_can.ml";;
needs "RH/rh_clock_integer_realization.ml";;
needs "RH/erh_reflection_fan_theorem.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Realizing a correction formula on the integral letters.                   *)
(* ------------------------------------------------------------------------- *)

let ERH_CLOCK_REALIZATION = prove
 (`!(kh:A ring) (hty:H->bool) (lty:L->bool) (rty:R->bool).
        number_field kh
        ==> ?B0. !p n x y cut t e ends eta_r S letters yy.
              rh_clock_params p /\ B0 <= rh_clock_params_big_b p /\
              rh_fan n x y cut /\
              &(CARD (rh_fan_bins n)) <= exp(&(rh_clock_params_big_b p) pow 4) /\
              rh_clock_is_correction p (rh_fan_bins n) t e rty /\
              ends SUBSET rh_fan_bins n /\
              &0 <= eta_r /\ eta_r <= &(rh_clock_params_big_b p) pow 402 /\
              rh_birth_state S /\
              (!l i. l IN rh_clock_letters (rh_clock_params_big_b p) /\
                     i IN rh_view_carrier S
                     ==> erh_width_le (ring_of_integers kh) (letters l i)
                           (&(rh_clock_params_big_b p) pow 3 +
                            &(rh_clock_letter_cost l) * eta_r)) /\
              (!i. i IN rh_view_carrier S
                   ==> erh_width_le (ring_of_integers kh) (yy i)
                         (&(rh_clock_params_big_b p)))
              ==> ?wall.
                    (!cc. cc IN rh_fan_bins n ==> rh_cell (wall cc)) /\
                    (!cc P. cc IN rh_fan_bins n /\
                            ~(P IN rh_fan_inside n x y cut cc)
                            ==> rh_clock_params_z p * norm P <=
                                rh_pl_fun (rh_cell_support (wall cc)) P) /\
                    rh_birth_can S (rh_clock_params_tol p)
                      (\Tv f (r:idx->A).
                         (!i. i IN rh_view_carrier Tv
                              ==> erh_width_le (ring_of_integers kh) (r i)
                                    ((&(rh_clock_params_d p) -
                                      &(rh_clock_params_m p)) * eta_r +
                                     &(rh_clock_params_m p) *
                                     &(rh_clock_params_big_b p) pow 200)) /\
                         rh_clock_trace
                           (product_ring (rh_view_carrier Tv)
                                         (\v. ring_of_integers kh))
                           (rh_fan_bins n)
                           (\cc z. rh_view_holds_on (rh_view_center Tv)
                                     (wall cc) z)
                           (\l. RESTRICTION (rh_view_carrier Tv)
                                  (\e'. letters l (f e')))
                           (RESTRICTION (rh_view_carrier Tv) (\e'. yy (f e')))
                           e ends (RESTRICTION (rh_view_carrier Tv) r))
                      hty lty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `kh:A ring` (ISPECL [`(:A)`; `hty:H->bool`; `lty:L->bool`]
    ERH_FAN_SPLITTING)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (LABEL_TAC "fan")) THEN
  MP_TAC(SPEC `C0:real` REAL_ARCH_SIMPLE) THEN DISCH_THEN(X_CHOOSE_TAC `B0:num`) THEN
  EXISTS_TAC `B0:num` THEN
  MAP_EVERY X_GEN_TAC [`p:rh_clock_params`; `n:num`; `fx:real^2`; `fy:real^2`;
                       `cut:num->real`; `t:rh_fan_bin->real`;
                       `e:(rh_fan_bin,rh_clock_letter)rh_clock_expr`;
                       `ends:rh_fan_bin->bool`; `eta_r:real`; `S:(real^2)view`;
                       `letters:rh_clock_letter->idx->A`; `yy:idx->A`] THEN
  STRIP_TAC THEN
  MAP_EVERY (MP_TAC o SPEC_ALL)
   [RH_CLOCK_REALIZATION_BASE_LE_Q; RH_CLOCK_REALIZATION_CELLS_LE_Q;
    RH_CLOCK_REALIZATION_WALLS_LE_Q] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REMOVE_THEN "fan" (MP_TAC o SPEC `rh_clock_realization_q p`) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[erh_fan_splitting] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `fx:real^2`; `fy:real^2`; `cut:num->real`] o
             CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RH_FAN_BIN_CARD]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `wall:rh_fan_bin->real^2->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `rh_clock_realization_q p * norm(P:real^2)` THEN
    ASM_SIMP_TAC[REAL_LE_RMUL; NORM_POS_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_CLOCK_REALIZATION_OF_WIDTH THEN ASM_SMT_TAC[ERH_WIDTH_LE_ZERO;
    ERH_WIDTH_LE_MUL; ERH_WIDTH_LE_INT_CAST; ERH_WIDTH_LE_ADD_OF_LE; ERH_WIDTH_LE_MONO;
    ERH_WIDTH_LE_SUM_OF_CARD; erh_width_le]);;
