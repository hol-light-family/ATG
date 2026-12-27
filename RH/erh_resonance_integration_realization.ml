(* ========================================================================= *)
(* Realizing a pulse on the initial tensor, for a general number field K.    *)
(* General version of RH/rh_resonance_integration_realization.ml. A          *)
(* realization bundles exactly the result of the pulse construction over     *)
(* O_K x O_K applied to the initial state; for pricing, prices allow copies  *)
(* of the second vector label at a finite set D                              *)
(* (rh_resonance_realization_star: D is empty for high digits, a point of    *)
(* the positive horizontal axis for low digits). With the mirror bound and   *)
(* pulse saturation, every realization satisfies the birth estimate          *)
(* (including the toll of the copies) and standalone saturation, for all     *)
(* large lane counts: that theorem, ERH_RESONANCE_REALIZATION_PRICED, cites  *)
(* the mirror bound and stands in RH/erh_resonance_pulse.ml; its lemmas      *)
(* are here.                                                                 *)
(*                                                                           *)
(*   erh_resonance_realization kh Q p n Tv f setup g (:K) (:L)               *)
(*                                     a realization, by its data            *)
(*   erh_resonance_realization_out kh p setup g   its output                 *)
(*   erh_resonance_realization_o kh p setup g     the leading part of it     *)
(*   ERH_RESONANCE_REALIZATION_PULSE              a realization is a pulse   *)
(*   rh_resonance_realization_star q n Tv f D     the view with the copies   *)
(*                         at D (it does not mention K and is that of        *)
(*                         RH/rh_resonance_integration_realization.ml; q is  *)
(*                         the rational prime erh_digit_prime_q Q)           *)
(*   RH_RESONANCE_REALIZATION_STAR_EMPTY          for empty D it is Tv (of   *)
(*                         the same file; its hypothesis is the typing of f, *)
(*                         a consequence of rh_birth_born)                   *)
(*   erh_resonance_realization_reduced Q setup    the reduced setup          *)
(*   ERH_RESONANCE_REALIZATION_REDUCED_PULSE      it is a setup and gives a  *)
(*                                                pulse                      *)
(*   erh_resonance_realization_priced kh Q p n Tv f setup g H Jq s j         *)
(*                                     the two price estimates               *)
(*   ERH_RESONANCE_REALIZE                        realizations exist         *)
(*                                                                           *)
(* Encoding (RH/erh_resonance_integration_foundation.ml,                     *)
(* RH/erh_resonance_construct_spec.ml, RH/erh_comparison_saturation.ml;      *)
(* the digit primes of RH/erh_primes_digit_defs.ml).                         *)
(* - The number field is kh:A ring, a digit prime Q:(A)erh_digit_prime_data  *)
(*   (q is erh_digit_prime_q Q). A realization is given by its data, the     *)
(*   view Tv (a state), the projection f:idx->idx, the setup over the        *)
(*   product ring prod_ring (ring_of_integers kh) (ring_of_integers kh)      *)
(*   (O_K x O_K) and the fork g (a pair of branches), with the predicate     *)
(*   erh_resonance_realization: the conditions in order, the equations for   *)
(*   the controller and the input on the labels of Tv (and the lanes),       *)
(*   exactly as in the conclusion of ERH_RESONANCE_CONSTRUCT. The predicate  *)
(*   passes on the phantom coefficient types (kty:K->bool) (lty:L->bool) of  *)
(*   rh_birth_born; the price estimates use (:A) for the cold price H over   *)
(*   kh:A ring and (:int) for the cold price Jq over the integers modulo q.  *)
(* - erh_resonance_realization_reduced Q setup is the mapped setup           *)
(*   rh_resonance_setup_map (\x. erh_digit_prime_res Q (FST x)) setup (it    *)
(*   does not depend on D: setups carry no view), a setup over               *)
(*   integer_mod_ring q on the view rh_resonance_realization_star q n Tv f D *)
(*   for finite D (ERH_RESONANCE_REALIZATION_REDUCED_PULSE states this, and  *)
(*   that it gives a pulse with the output                                   *)
(*   rh_resonance_sig_map (erh_digit_prime_res Q) of                         *)
(*   erh_resonance_realization_o kh p setup g).                              *)
(* - erh_resonance_realization_priced: the conjunction of the two            *)
(*   estimates, for all finite D (and for all profiles Fp with               *)
(*   rh_aperture_profile (rh_profile_fun Fp)); the exponent is               *)
(*   rh_resonance_exponent; j is a digit of the scale s.                     *)
(* - ERH_RESONANCE_REALIZE and ERH_RESONANCE_REALIZATION_PRICED: q >= 10^6   *)
(*   is 1000000 <= erh_digit_prime_q Q; the construction is not a            *)
(*   hypothesis: the proof of ERH_RESONANCE_REALIZE cites the theorem        *)
(*   ERH_RESONANCE_CONSTRUCT (RH/erh_resonance_construct_pulse.ml, which     *)
(*   this file also needs) at (:A) kty lty (the number fields on the type A  *)
(*   of kh); that a realization exists is the existence of the data; for all *)
(*   large lane counts is explicit; the conditions on the digit prime, the   *)
(*   parameters, the scale and the digit, and the cold prices are explicit.  *)
(*   Pulse saturation (it does not mention K) is not a hypothesis either:    *)
(*   the proof of ERH_RESONANCE_REALIZATION_PRICED cites the theorem         *)
(*   RH_RESONANCE_PULSE_SATURATION (RH/rh_resonance_secant_proof.ml). Nor    *)
(*   is the mirror bound: that proof cites the theorem                       *)
(*   RH_REFLECTION_MIRROR_MIRROR_BOUND (RH/rh_reflection_mirror_bound.ml,    *)
(*   which this file does not load); so ERH_RESONANCE_REALIZATION_PRICED     *)
(*   stands in RH/erh_resonance_pulse.ml, which loads both.                  *)
(* - Auxiliary lemmas: ERH_RESONANCE_REALIZATION_RES_HOM and _COPY_B; those  *)
(*   that do not mention K are the ones of                                   *)
(*   RH/rh_resonance_integration_realization.ml:                             *)
(*   RH_RESONANCE_REALIZATION_STAR_CARRIER, _BORN_MAPS, _CTRL_PERMUTES,      *)
(*   _COPY_EQ, cited here, and _COST_EXTRA, _COST_REVEAL, _MIRROR_ERROR,     *)
(*   _SUP_ASSOC, cited by ERH_RESONANCE_REALIZATION_PRICED.                  *)
(* - number_field kh is a hypothesis where erh_digit_prime kh Q (which       *)
(*   includes it) is not.                                                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_resonance_integration_foundation.ml";;
needs "RH/rh_resonance_circuit_map.ml";;
needs "RH/erh_resonance_construct_spec.ml";;
needs "RH/erh_comparison_saturation.ml";;
needs "RH/rh_resonance_secant_spec.ml";;
needs "RH/rh_resonance_birth_ops.ml";;
needs "RH/rh_resonance_geometry_mirror.ml";;
needs "RH/rh_label_centered_price.ml";;
needs "RH/rh_price_geometry_width.ml";;
needs "RH/rh_resonance_integration_realization.ml";;
needs "RH/erh_resonance_construct_pulse.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Realizations.                                                             *)
(* ------------------------------------------------------------------------- *)

let erh_resonance_realization = new_definition
 `erh_resonance_realization (kh:A ring) (Q:(A)erh_digit_prime_data)
      (p:num#real) (n:num) (Tv:(real^2)view) (f:idx->idx)
      (setup:(A#A)rh_resonance_setup)
      (g:(A#A)rh_resonance_branch#(A#A)rh_resonance_branch)
      (kty:K->bool) (lty:L->bool) <=>
    rh_birth_born (rh_resonance_initial_start (erh_digit_prime_q Q) p n) Tv f
      (&n / rh_resonance_params_b p pow 120) kty lty /\
    rh_resonance_setup (prod_ring (ring_of_integers kh) (ring_of_integers kh))
      p Tv n setup /\
    (!e. e IN rh_view_carrier Tv
         ==> rh_resonance_setup_ctrl setup e = rh_resonance_initial_ctrl n (f e))
    /\
    (!a e. a < n /\ e IN rh_view_carrier Tv
           ==> rh_resonance_setup_y setup a e =
               erh_resonance_initial_input kh Q n a (f e)) /\
    rh_resonance_fork_final
      (prod_ring (ring_of_integers kh) (ring_of_integers kh)) p Tv n g setup /\
    erh_resonance_narrow (ring_of_integers kh) n (rh_view_carrier Tv)
      (rh_resonance_fork_raw
         (prod_ring (ring_of_integers kh) (ring_of_integers kh)) p g
         (rh_resonance_setup_ctrl setup) (rh_resonance_params_k p))
      (&(rh_resonance_params_k p) * log(rh_resonance_params_b p) pow 4) /\
    erh_resonance_branch_narrow (ring_of_integers kh) p n (rh_view_carrier Tv)
      (FST g)
      (&(rh_resonance_params_k p) * log(rh_resonance_params_b p) pow 4) /\
    erh_resonance_branch_narrow (ring_of_integers kh) p n (rh_view_carrier Tv)
      (SND g)
      (&(rh_resonance_params_k p) * log(rh_resonance_params_b p) pow 4)`;;

let erh_resonance_realization_out = new_definition
 `erh_resonance_realization_out (kh:A ring) (p:num#real)
      (setup:(A#A)rh_resonance_setup)
      (g:(A#A)rh_resonance_branch#(A#A)rh_resonance_branch) =
    rh_resonance_fork_raw
      (prod_ring (ring_of_integers kh) (ring_of_integers kh)) p g
      (rh_resonance_setup_ctrl setup) (rh_resonance_params_k p)`;;

let erh_resonance_realization_o = new_definition
 `erh_resonance_realization_o (kh:A ring) (p:num#real)
      (setup:(A#A)rh_resonance_setup)
      (g:(A#A)rh_resonance_branch#(A#A)rh_resonance_branch) =
    rh_resonance_lead (erh_resonance_realization_out kh p setup g)`;;

let ERH_RESONANCE_REALIZATION_PULSE = prove
 (`!(kh:A ring) Q (p:num#real) n Tv f setup g (kty:K->bool) (lty:L->bool).
        number_field kh /\
        erh_resonance_realization kh Q p n Tv f setup g kty lty
        ==> rh_resonance_pulse
              (prod_ring (ring_of_integers kh) (ring_of_integers kh)) p Tv n
              setup (erh_resonance_realization_out kh p setup g)`,
  ASM_SMT_TAC[erh_resonance_realization; rh_resonance_pulse;
    erh_resonance_realization_out]);;

(* ------------------------------------------------------------------------- *)
(* The reduced setup (views with copies: rh_resonance_realization_star).     *)
(* ------------------------------------------------------------------------- *)

let erh_resonance_realization_reduced = new_definition
 `erh_resonance_realization_reduced (Q:(A)erh_digit_prime_data)
      (setup:(A#A)rh_resonance_setup) =
    rh_resonance_setup_map (\x:A#A. erh_digit_prime_res Q (FST x)) setup`;;

let ERH_RESONANCE_REALIZATION_RES_HOM = prove
 (`!(kh:A ring) Q.
        erh_digit_prime kh Q
        ==> ring_homomorphism
              (prod_ring (ring_of_integers kh) (ring_of_integers kh),
               integer_mod_ring (erh_digit_prime_q Q))
              (\x:A#A. erh_digit_prime_res Q (FST x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:A#A. erh_digit_prime_res (Q:(A)erh_digit_prime_data)
                           (FST x)) = erh_digit_prime_res Q o FST`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_FST;
    ERH_DIGIT_PRIME_RES_HOM]);;

let ERH_RESONANCE_REALIZATION_REDUCED_PULSE = prove
 (`!(kh:A ring) Q (p:num#real) n Tv f setup g (kty:K->bool) (lty:L->bool) D.
        erh_digit_prime kh Q /\ FINITE D /\
        erh_resonance_realization kh Q p n Tv f setup g kty lty
        ==> rh_resonance_setup (integer_mod_ring (erh_digit_prime_q Q)) p
              (rh_resonance_realization_star (erh_digit_prime_q Q) n Tv f D) n
              (erh_resonance_realization_reduced Q setup) /\
            rh_resonance_pulse (integer_mod_ring (erh_digit_prime_q Q)) p
              (rh_resonance_realization_star (erh_digit_prime_q Q) n Tv f D) n
              (erh_resonance_realization_reduced Q setup)
              (rh_resonance_sig_map (erh_digit_prime_res Q)
                 (erh_resonance_realization_o kh p setup g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `number_field (kh:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ERH_DIGIT_PRIME_NUMBER_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ERH_RESONANCE_REALIZATION_PULSE o
    CONJ (ASSUME `number_field (kh:A ring)`)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [erh_resonance_realization]) THEN
  MP_TAC(SPECL [`erh_digit_prime_q (Q:(A)erh_digit_prime_data)`;
                `p:num#real`; `n:num`; `Tv:(real^2)view`;
                `f:idx->idx`; `D:real^2->bool`]
               RH_RESONANCE_REALIZATION_STAR_CARRIER) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[erh_resonance_realization_reduced] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_SETUP_MAP_VALID; ERH_RESONANCE_REALIZATION_RES_HOM;
      RH_RESONANCE_REALIZATION_BORN_MAPS; RH_RESONANCE_INITIAL_START_CARRIER];
    SUBGOAL_THEN
     `rh_resonance_sig_map (erh_digit_prime_res (Q:(A)erh_digit_prime_data))
        (erh_resonance_realization_o (kh:A ring) p setup g) =
      rh_resonance_sig_map (\x:A#A. erh_digit_prime_res Q (FST x))
        (erh_resonance_realization_out kh p setup g)`
    SUBST1_TAC THENL
     [REWRITE_TAC[erh_resonance_realization_o; rh_resonance_sig_map;
                  rh_resonance_lead];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_RESONANCE_PULSE_MAP; ERH_RESONANCE_REALIZATION_RES_HOM;
      RH_RESONANCE_REALIZATION_BORN_MAPS; RH_RESONANCE_INITIAL_START_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* The price estimates of a realization.                                     *)
(* ------------------------------------------------------------------------- *)

let erh_resonance_realization_priced = new_definition
 `erh_resonance_realization_priced (kh:A ring) (Q:(A)erh_digit_prime_data)
      (p:num#real) (n:num) (Tv:(real^2)view) (f:idx->idx)
      (setup:(A#A)rh_resonance_setup)
      (g:(A#A)rh_resonance_branch#(A#A)rh_resonance_branch)
      (H:plane_price)
      (Jq:plane_price_int) (s:rh_scale) (j:num) <=>
    (!D. FINITE D
         ==> rh_price_center kh H Tv +
             &n * rh_resonance_initial_toll (erh_digit_prime_q Q) p D <=
             rh_price_center (integer_mod_ring (erh_digit_prime_q Q)) Jq
               (rh_resonance_realization_star (erh_digit_prime_q Q) n Tv f D) +
             &n * (&rh_resonance_exponent / rh_digit_big_r s j)) /\
    (!D Fp. FINITE D /\ rh_aperture_profile (rh_profile_fun Fp)
            ==> erh_saturation Q Jq rh_resonance_exponent s j Fp
                  (rh_resonance_realization_star (erh_digit_prime_q Q) n Tv f D)
                  n (erh_resonance_realization_o kh p setup g))`;;

(* ------------------------------------------------------------------------- *)
(* Realizations exist; they are priced on many lanes.                        *)
(* ------------------------------------------------------------------------- *)

let ERH_RESONANCE_REALIZE = prove
 (`!(kh:A ring) Q sa (kty:K->bool) (lty:L->bool).
        erh_digit_prime kh Q /\ 1000000 <= erh_digit_prime_q Q
        ==> rh_primes_scale_large (erh_digit_prime_q Q) sa
              (\s. !j. j IN rh_digit s
                       ==> ?p. rh_resonance_params (erh_digit_prime_q Q) p /\
                               erh_resonance_tuned kh Q s p j /\
                               !n. ?Tv f setup g.
                                     erh_resonance_realization kh Q p n Tv f
                                       setup g kty lty)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJ (ISPECL [`(:A)`; `kty:K->bool`; `lty:L->bool`]
    ERH_RESONANCE_CONSTRUCT)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `kh:A ring`) STRIP_ASSUME_TAC) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ERH_DIGIT_PRIME_NUMBER_FIELD];
    DISCH_THEN(X_CHOOSE_TAC `C:real`)] THEN
  MATCH_MP_TAC RH_PRIMES_SCALE_LARGE_MONO THEN
  EXISTS_TAC `\s. !j. j IN rh_digit s
                      ==> ?p. rh_resonance_params
                                (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) p /\
                              erh_resonance_tuned (kh:A ring) Q s p j /\
                              C <= rh_resonance_params_b p` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ERH_RESONANCE_EXISTS_TUNED];
    ALL_TAC] THEN
  X_GEN_TAC `s:rh_scale` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:num#real` STRIP_ASSUME_TAC o
                C MATCH_MP (ASSUME `j IN rh_digit s`)) THEN
  EXISTS_TAC `p:num#real` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`erh_digit_prime_q (Q:(A)erh_digit_prime_data)`; `p:num#real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`n:num`;
    `rh_resonance_initial_start (erh_digit_prime_q (Q:(A)erh_digit_prime_data))
       p n`;
    `rh_resonance_initial_ctrl n`;
    `erh_resonance_initial_input (kh:A ring) Q n`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_INITIAL_START_CARRIER; RH_RESONANCE_INITIAL_HOLDS_CTRL;
      ERH_RESONANCE_INITIAL_HELD_INPUT; RH_RESONANCE_REALIZATION_CTRL_PERMUTES;
      RH_RESONANCE_INITIAL_START_STATE; ERH_DIGIT_PRIME_PRIME_Q;
      erh_resonance_narrow; ERH_WIDTH_LE_MONO; ERH_RESONANCE_INITIAL_WIDTH_FST;
      ERH_RESONANCE_INITIAL_WIDTH_SND; erh_resonance_tuned];
    ALL_TAC] THEN
  REWRITE_TAC[erh_resonance_realization] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  MESON_TAC[]);;

let ERH_RESONANCE_REALIZATION_COPY_B = prove
 (`!(kh:A ring) Q (p:num#real) n Tv f setup g (kty:K->bool) (lty:L->bool).
        erh_digit_prime kh Q /\
        erh_resonance_realization kh Q p n Tv f setup g kty lty
        ==> rh_view_copy (rh_view_carrier Tv) (vector[-- &1; &1]:real^2)
              (\e. rh_resonance_lane_code n
                     (\j. rh_resonance_setup_b
                            (erh_resonance_realization_reduced Q setup) j e)) =
            rh_view_comap (rh_view_carrier Tv)
              (rh_resonance_initial_reveal (erh_digit_prime_q Q) n) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[erh_resonance_realization]) THEN
  SUBGOAL_THEN `!e. e IN rh_view_carrier (Tv:(real^2)view)
                    ==> (f:idx->idx) e IN
                        rh_resonance_labels
                          (erh_digit_prime_q (Q:(A)erh_digit_prime_data)) n`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP RH_RESONANCE_REALIZATION_BORN_MAPS) THEN
    REWRITE_TAC[RH_RESONANCE_INITIAL_START_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_resonance_initial_reveal; RH_VIEW_COMAP_COPY] THEN
  MATCH_MP_TAC RH_RESONANCE_REALIZATION_COPY_EQ THEN
  X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[rh_resonance_lane_code; rh_reflection_mirror_permuted;
    RH_REFLECTION_MIRROR_WORD_CODE_INJ] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[erh_resonance_realization_reduced; rh_resonance_setup_map;
              rh_resonance_setup_b; rh_resonance_setup_ctrl;
              rh_resonance_setup_y; rh_resonance_sig_map;
              rh_resonance_scramble] THEN
  SUBGOAL_THEN
   `rh_resonance_setup_ctrl (setup:(A#A)rh_resonance_setup) e =
    rh_resonance_initial_ctrl n ((f:idx->idx) e)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `inverse (rh_resonance_initial_ctrl n ((f:idx->idx) e)) i < n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_REALIZATION_CTRL_PERMUTES; PERMUTES_IN_IMAGE;
     PERMUTES_INVERSE];
    ALL_TAC] THEN
  ASM_SMT_TAC[ERH_RESONANCE_INITIAL_RES_FST; rh_resonance_initial_ctrl]);;
