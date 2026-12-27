(* ========================================================================= *)
(* Realizing a pulse on the initial tensor. A realization bundles exactly    *)
(* the result of the integer pulse construction applied to the initial       *)
(* state; for pricing, prices allow copies of the second vector label at a   *)
(* finite set D (rh_resonance_realization_star: D is empty for high digits,  *)
(* a point of the positive horizontal axis for low digits). With the mirror  *)
(* bound and pulse saturation, every realization satisfies the birth         *)
(* estimate (including the toll of the copies) and standalone saturation,    *)
(* for all large lane counts: that theorem,                                  *)
(* RH_RESONANCE_REALIZATION_PRICED, cites the mirror bound and stands in     *)
(* RH/rh_resonance_pulse.ml; its lemmas are here.                            *)
(*                                                                           *)
(*   rh_resonance_realization q p n Tv f setup g (:K) (:L)                   *)
(*                                     a realization, by its data            *)
(*   rh_resonance_realization_out p setup g   its output                     *)
(*   rh_resonance_realization_o p setup g     the leading part of it         *)
(*   RH_RESONANCE_REALIZATION_PULSE           a realization is a pulse       *)
(*   rh_resonance_realization_star q n Tv f D the view with the copies at D  *)
(*   RH_RESONANCE_REALIZATION_STAR_EMPTY      for empty D it is Tv           *)
(*   rh_resonance_realization_reduced q setup the reduced setup              *)
(*   RH_RESONANCE_REALIZATION_REDUCED_PULSE   it is a setup and gives a      *)
(*                                            pulse                          *)
(*   rh_resonance_realization_priced q p n Tv f setup g kh H Jq s j          *)
(*                                     the two price estimates               *)
(*   RH_RESONANCE_REALIZE                     realizations exist             *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_resonance_integration_foundation.ml,               *)
(* RH/rh_resonance_construct_spec.ml, RH/rh_resonance_circuit.ml,            *)
(* RH/rh_resonance_circuit_map.ml, RH/rh_resonance_secant_spec.ml,           *)
(* RH/rh_comparison_saturation.ml, RH/rh_reflection_mirror_spec.ml).         *)
(* - A realization is given by its data, the view Tv (a state), the          *)
(*   projection f:idx->idx, the setup over the product ring                  *)
(*   prod_ring integer_ring integer_ring (O_K x O_K for K = Q) and the       *)
(*   fork g (a pair of branches), with the predicate                         *)
(*   rh_resonance_realization: the conditions in order, the equations for    *)
(*   the controller and the input on the labels of Tv (and the lanes),       *)
(*   exactly as in the conclusion of RH_RESONANCE_CONSTRUCT. The predicate   *)
(*   passes on the phantom coefficient types (kty:K->bool) (lty:L->bool)     *)
(*   of rh_birth_born; the price estimates use (:A) for the cold price H     *)
(*   over kh:A ring and (:int) for the cold price Jq over the integers       *)
(*   modulo q.                                                               *)
(* - rh_resonance_realization_star q n Tv f D (a view on the labels of Tv)   *)
(*   is the sup of Tv and the comap along f of the extra copies; D is a set  *)
(*   of points, FINITE in the theorems. RH_RESONANCE_REALIZATION_STAR_EMPTY  *)
(*   needs the typing of f (labels of Tv to the initial labels).             *)
(* - rh_resonance_realization_reduced q setup is the mapped setup            *)
(*   rh_resonance_setup_map (\x. rh_digit_prime_res q (FST x)) setup (it     *)
(*   does not depend on D: setups carry no view), a setup over               *)
(*   integer_mod_ring q on the view rh_resonance_realization_star q n Tv f D *)
(*   for finite D (RH_RESONANCE_REALIZATION_REDUCED_PULSE states this, and   *)
(*   that it gives a pulse with the output                                   *)
(*   rh_resonance_sig_map (rh_digit_prime_res q) of                          *)
(*   rh_resonance_realization_o p setup g).                                  *)
(* - rh_resonance_realization_priced: the conjunction of the two estimates,  *)
(*   for all finite D (and for all profiles Fp with                          *)
(*   rh_aperture_profile (rh_profile_fun Fp)); the exponent is               *)
(*   rh_resonance_exponent; j is a digit of the scale s.                     *)
(* - RH_RESONANCE_REALIZE and RH_RESONANCE_REALIZATION_PRICED: q >= 10^6 is  *)
(*   1000000 <= q; that a realization exists is the existence of the data;   *)
(*   for all large lane counts is explicit; the conditions on the digit      *)
(*   prime, the parameters, the scale and the digit, and the cold prices     *)
(*   are explicit. Pulse saturation is not a hypothesis: the proof of        *)
(*   RH_RESONANCE_REALIZATION_PRICED cites the theorem                       *)
(*   RH_RESONANCE_PULSE_SATURATION (RH/rh_resonance_secant_proof.ml). Nor    *)
(*   is the mirror bound: that proof cites the theorem                       *)
(*   RH_REFLECTION_MIRROR_MIRROR_BOUND (RH/rh_reflection_mirror_bound.ml,    *)
(*   which this file does not load); so RH_RESONANCE_REALIZATION_PRICED      *)
(*   stands in RH/rh_resonance_pulse.ml, which loads both.                   *)
(* - The lemmas of this file that the proof of                               *)
(*   RH_RESONANCE_REALIZATION_PRICED cites:                                  *)
(*   RH_RESONANCE_REALIZATION_STAR_CARRIER, _BORN_MAPS, _REDUCED_PULSE,      *)
(*   _COPY_B, _COST_EXTRA, _COST_REVEAL, _MIRROR_ERROR, _SUP_ASSOC.          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_integration_foundation.ml";;
needs "RH/rh_resonance_circuit_map.ml";;
needs "RH/rh_resonance_construct_spec.ml";;
needs "RH/rh_comparison_saturation.ml";;
needs "RH/rh_resonance_secant_spec.ml";;
needs "RH/rh_resonance_birth_ops.ml";;
needs "RH/rh_resonance_geometry_mirror.ml";;
needs "RH/rh_label_centered_price.ml";;
needs "RH/rh_price_geometry_width.ml";;
needs "RH/rh_resonance_construct_pulse.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Realizations.                                                             *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_realization = new_definition
 `rh_resonance_realization (q:num) (p:num#real) (n:num) (Tv:(real^2)view)
      (f:idx->idx) (setup:(int#int)rh_resonance_setup)
      (g:(int#int)rh_resonance_branch#(int#int)rh_resonance_branch)
      (kty:K->bool) (lty:L->bool) <=>
    rh_birth_born (rh_resonance_initial_start q p n) Tv f
      (&n / rh_resonance_params_b p pow 120) kty lty /\
    rh_resonance_setup (prod_ring integer_ring integer_ring) p Tv n setup /\
    (!e. e IN rh_view_carrier Tv
         ==> rh_resonance_setup_ctrl setup e = rh_resonance_initial_ctrl n (f e)) /\
    (!a e. a < n /\ e IN rh_view_carrier Tv
           ==> rh_resonance_setup_y setup a e =
               rh_resonance_initial_input q n a (f e)) /\
    rh_resonance_fork_final (prod_ring integer_ring integer_ring) p Tv n g
      setup /\
    rh_resonance_narrow n (rh_view_carrier Tv)
      (rh_resonance_fork_raw (prod_ring integer_ring integer_ring) p g
         (rh_resonance_setup_ctrl setup) (rh_resonance_params_k p))
      (&(rh_resonance_params_k p) * log(rh_resonance_params_b p) pow 4) /\
    rh_resonance_branch_narrow p n (rh_view_carrier Tv) (FST g)
      (&(rh_resonance_params_k p) * log(rh_resonance_params_b p) pow 4) /\
    rh_resonance_branch_narrow p n (rh_view_carrier Tv) (SND g)
      (&(rh_resonance_params_k p) * log(rh_resonance_params_b p) pow 4)`;;

let rh_resonance_realization_out = new_definition
 `rh_resonance_realization_out (p:num#real)
      (setup:(int#int)rh_resonance_setup)
      (g:(int#int)rh_resonance_branch#(int#int)rh_resonance_branch) =
    rh_resonance_fork_raw (prod_ring integer_ring integer_ring) p g
      (rh_resonance_setup_ctrl setup) (rh_resonance_params_k p)`;;

let rh_resonance_realization_o = new_definition
 `rh_resonance_realization_o (p:num#real)
      (setup:(int#int)rh_resonance_setup)
      (g:(int#int)rh_resonance_branch#(int#int)rh_resonance_branch) =
    rh_resonance_lead (rh_resonance_realization_out p setup g)`;;

let RH_RESONANCE_REALIZATION_PULSE = prove
 (`!q (p:num#real) n Tv f setup g (kty:K->bool) (lty:L->bool).
        rh_resonance_realization q p n Tv f setup g kty lty
        ==> rh_resonance_pulse (prod_ring integer_ring integer_ring) p Tv n
              setup (rh_resonance_realization_out p setup g)`,
  ASM_SMT_TAC[rh_resonance_realization; rh_resonance_pulse;
    rh_resonance_realization_out]);;

(* ------------------------------------------------------------------------- *)
(* Views with copies of the second vector label; the reduced setup.          *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_realization_star = new_definition
 `rh_resonance_realization_star (q:num) (n:num) (Tv:(real^2)view)
      (f:idx->idx) (D:real^2->bool) =
    rh_view_sup Tv
      (rh_view_comap (rh_view_carrier Tv) (rh_resonance_initial_extra q n D) f)`;;

let RH_RESONANCE_REALIZATION_STAR_EMPTY = prove
 (`!q n (Tv:(real^2)view) (f:idx->idx).
        (!e. e IN rh_view_carrier Tv ==> f e IN rh_resonance_labels q n)
        ==> rh_resonance_realization_star q n Tv f {} = Tv`,
  REWRITE_TAC[rh_resonance_realization_star; RH_RESONANCE_INITIAL_EXTRA_EMPTY] THEN
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP; RH_VIEW_REL_BOT;
    RH_VIEW_REL_IN]);;

let rh_resonance_realization_reduced = new_definition
 `rh_resonance_realization_reduced (q:num)
      (setup:(int#int)rh_resonance_setup) =
    rh_resonance_setup_map (\x:int#int. rh_digit_prime_res q (FST x)) setup`;;

let RH_RESONANCE_REALIZATION_RES_HOM = prove
 (`!q. ring_homomorphism (prod_ring integer_ring integer_ring,
                          integer_mod_ring q)
                         (\x:int#int. rh_digit_prime_res q (FST x))`,
  GEN_TAC THEN
  SUBGOAL_THEN `(\x:int#int. rh_digit_prime_res q (FST x)) =
                ring_of_int (integer_mod_ring q) o FST`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; rh_digit_prime_res;
                INTEGER_MOD_RING_OF_INT];
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_FST;
      RING_HOMOMORPHISM_INTEGER_RING_OF_INT]]);;

let RH_RESONANCE_REALIZATION_STAR_CARRIER = prove
 (`!q (p:num#real) n (Tv:(real^2)view) (f:idx->idx) D.
        FINITE D /\
        (!e. e IN rh_view_carrier Tv ==> f e IN rh_resonance_labels q n)
        ==> rh_view_carrier (rh_resonance_realization_star q n Tv f D) =
            rh_view_carrier Tv /\
            rh_view_le (rh_view_center Tv)
              (rh_view_center (rh_resonance_realization_star q n Tv f D))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_realization_star; rh_view_le; RH_VIEW_REL_CENTER;
              RH_VIEW_REL_SUP] THEN
  CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  ASM_SIMP_TAC[RH_VIEW_REL_COMAP; rh_resonance_initial_extra;
               RH_VIEW_REL_COPIES] THEN
  ASM SET_TAC[]);;

let RH_RESONANCE_REALIZATION_BORN_MAPS = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (f:idx->idx) (e:real)
    (kty:K->bool) (lty:L->bool).
        rh_birth_born S Tv f e kty lty
        ==> !y. y IN rh_view_carrier Tv ==> f y IN rh_view_carrier S`,
  REWRITE_TAC[rh_birth_born; rh_birth_hom] THEN MESON_TAC[]);;

let RH_RESONANCE_REALIZATION_REDUCED_PULSE = prove
 (`!q (p:num#real) n Tv f setup g (kty:K->bool) (lty:L->bool) D.
        rh_digit_prime q /\ FINITE D /\
        rh_resonance_realization q p n Tv f setup g kty lty
        ==> rh_resonance_setup (integer_mod_ring q) p
              (rh_resonance_realization_star q n Tv f D) n
              (rh_resonance_realization_reduced q setup) /\
            rh_resonance_pulse (integer_mod_ring q) p
              (rh_resonance_realization_star q n Tv f D) n
              (rh_resonance_realization_reduced q setup)
              (rh_resonance_sig_map (rh_digit_prime_res q)
                 (rh_resonance_realization_o p setup g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_REALIZATION_PULSE) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [rh_resonance_realization]) THEN
  SUBGOAL_THEN `!e. e IN rh_view_carrier (Tv:(real^2)view)
                    ==> (f:idx->idx) e IN rh_resonance_labels q n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_REALIZATION_BORN_MAPS; RH_RESONANCE_INITIAL_START_CARRIER];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_REALIZATION_STAR_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_realization_reduced] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_SETUP_MAP_VALID; RH_RESONANCE_REALIZATION_RES_HOM];
    SUBGOAL_THEN
     `rh_resonance_sig_map (rh_digit_prime_res q)
        (rh_resonance_realization_o p setup g) =
      rh_resonance_sig_map (\x:int#int. rh_digit_prime_res q (FST x))
        (rh_resonance_realization_out p setup g)`
    SUBST1_TAC THENL
     [REWRITE_TAC[rh_resonance_realization_o; rh_resonance_sig_map;
                  rh_resonance_lead];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RH_RESONANCE_PULSE_MAP; RH_RESONANCE_REALIZATION_RES_HOM]]);;

(* ------------------------------------------------------------------------- *)
(* The two price estimates.                                                  *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_realization_priced = new_definition
 `rh_resonance_realization_priced (q:num) (p:num#real) (n:num)
      (Tv:(real^2)view) (f:idx->idx) (setup:(int#int)rh_resonance_setup)
      (g:(int#int)rh_resonance_branch#(int#int)rh_resonance_branch)
      (kh:A ring) (H:plane_price)
      (Jq:plane_price_int) (s:rh_scale) (j:num) <=>
    (!D. FINITE D
         ==> rh_price_center kh H Tv +
             &n * rh_resonance_initial_toll q p D <=
             rh_price_center (integer_mod_ring q) Jq
               (rh_resonance_realization_star q n Tv f D) +
             &n * (&rh_resonance_exponent / rh_digit_big_r s j)) /\
    (!D Fp. FINITE D /\ rh_aperture_profile (rh_profile_fun Fp)
            ==> rh_saturation q Jq rh_resonance_exponent s j Fp
                  (rh_resonance_realization_star q n Tv f D) n
                  (rh_resonance_realization_o p setup g))`;;

(* ------------------------------------------------------------------------- *)
(* Realizations exist; they are priced on many lanes.                        *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_REALIZATION_CTRL_PERMUTES = prove
 (`!q n e. e IN rh_resonance_labels q n
           ==> rh_resonance_initial_ctrl n e permutes {j | j < n}`,
  ASM_SMT_TAC[rh_resonance_labels; rh_resonance_initial_ctrl;
    rh_reflection_mirror_labels; TR_BASIC_IXPROD_FST_SND; RH_REFLECTION_MIRROR_PERMS]);;

let RH_RESONANCE_REALIZE = prove
 (`!q sa (kty:K->bool) (lty:L->bool).
        rh_digit_prime q /\ 1000000 <= q
        ==> rh_primes_scale_large q sa
              (\s. !j. j IN rh_digit s
                       ==> ?p. rh_resonance_params q p /\
                               rh_resonance_tuned q s p j /\
                               !n. ?Tv f setup g.
                                     rh_resonance_realization q p n Tv f
                                       setup g kty lty)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJ
   (SPEC_ALL RH_RESONANCE_CONSTRUCT)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `C:real`) STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC RH_PRIMES_SCALE_LARGE_MONO THEN
  EXISTS_TAC `\s. !j. j IN rh_digit s
                      ==> ?p. rh_resonance_params q p /\
                              rh_resonance_tuned q s p j /\
                              C <= rh_resonance_params_b p` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_EXISTS_TUNED];
    ALL_TAC] THEN
  X_GEN_TAC `s:rh_scale` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:num#real` STRIP_ASSUME_TAC o
                C MATCH_MP (ASSUME `j IN rh_digit s`)) THEN
  EXISTS_TAC `p:num#real` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `p:num#real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`n:num`; `rh_resonance_initial_start q p n`;
    `rh_resonance_initial_ctrl n`; `rh_resonance_initial_input q n`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RH_RESONANCE_INITIAL_START_CARRIER;
                RH_RESONANCE_INITIAL_HOLDS_CTRL] THEN
    ASM_SMT_TAC[RH_RESONANCE_INITIAL_HELD_INPUT; RH_RESONANCE_REALIZATION_CTRL_PERMUTES;
      RH_RESONANCE_INITIAL_START_STATE; rh_digit_prime; rh_resonance_narrow;
      RH_WIDTH_LE_MONO; RH_RESONANCE_INITIAL_WIDTH_FST; RH_RESONANCE_INITIAL_WIDTH_SND;
      rh_resonance_tuned];
    ALL_TAC] THEN
  REWRITE_TAC[rh_resonance_realization] THEN
  MESON_TAC[]);;

let RH_RESONANCE_REALIZATION_BASE_PROD = prove
 (`!q n (S:real^2->bool) K1.
        FINITE S /\ FINITE K1
        ==> rh_reflection_mirror_base_view q n S K1 =
            rh_view_prod
              (rh_view_copies (rh_reflection_mirror_words q n) K1 (\x:idx. x))
              (rh_view_copies (rh_reflection_mirror_perms n) S (\x:idx. x))`,
  REWRITE_TAC[rh_reflection_mirror_base_view; RH_VIEW_EXT; RH_VIEW_REL_SUP;
              RH_VIEW_REL_PROD; rh_reflection_mirror_labels] THEN
  ASM_SMT_TAC[RH_VIEW_REL_COPIES; TR_BASIC_IXPROD_FST_SND]);;

let RH_RESONANCE_REALIZATION_WORDS_PERMS = prove
 (`!q n. ~(q = 0)
         ==> FINITE (rh_reflection_mirror_words q n) /\
             ~(rh_reflection_mirror_words q n = {}) /\
             FINITE (rh_reflection_mirror_perms n) /\
             ~(rh_reflection_mirror_perms n = {}) /\
             CARD (rh_reflection_mirror_words q n) = q EXP n /\
             CARD (rh_reflection_mirror_perms n) = FACT n`,
  ASM_SMT_TAC[CARD_CLAUSES; RH_REFLECTION_MIRROR_WORDS; EXP_EQ_0;
    RH_REFLECTION_MIRROR_PERMS; FACT_NZ]);;

let RH_RESONANCE_REALIZATION_CENTER_BASE = prove
 (`!q (p:num#real) n (k:A ring) P.
        ~(q = 0) /\ rh_resonance_params q p /\ rh_cold_price k P
        ==> rh_price_center k P
              (rh_reflection_mirror_base_view q n
                 (rh_resonance_params_ssites p) (rh_resonance_params_kinsites p)) =
            tr_tensor_flat_width (vec 0 INSERT rh_resonance_params_kinsites p) *
            lib_rlog (&(q EXP n)) +
            tr_tensor_flat_width (vec 0 INSERT rh_resonance_params_ssites p) *
            lib_rlog (&(FACT n))`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_MIRROR_DATA; rh_reflection_mirror_mirror_data;
    RH_RESONANCE_REALIZATION_BASE_PROD; RH_COLD_PRICE_PRICE;
    RH_RESONANCE_REALIZATION_WORDS_PERMS; RH_PRICE_CENTER_PROD; RH_VIEW_REL_COPIES;
    RH_PRICE_CENTER_COPIES]);;

let RH_RESONANCE_REALIZATION_BASE_CARRIER = prove
 (`!q (p:num#real) n.
        ~(q = 0) /\ rh_resonance_params q p
        ==> FINITE (rh_view_carrier (rh_reflection_mirror_base_view q n
                     (rh_resonance_params_ssites p)
                     (rh_resonance_params_kinsites p))) /\
            ~(rh_view_carrier (rh_reflection_mirror_base_view q n
                     (rh_resonance_params_ssites p)
                     (rh_resonance_params_kinsites p)) = {})`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_MIRROR_DATA; rh_reflection_mirror_mirror_data;
    RH_RESONANCE_REALIZATION_BASE_PROD; RH_VIEW_REL_PROD; RH_VIEW_REL_COPIES;
    TR_BASIC_IXPROD_EQ_EMPTY; RH_RESONANCE_REALIZATION_WORDS_PERMS;
    TR_BASIC_FINITE_IXPROD]);;

let RH_RESONANCE_REALIZATION_HULL_UNION = prove
 (`!s t:real^2->bool.
        rh_cell_hull (s UNION t) = rh_cell_sup (rh_cell_hull s) (rh_cell_hull t)`,
  MATCH_ACCEPT_TAC RH_LABEL_REVEAL_HULL_UNION);;

let RH_RESONANCE_REALIZATION_COST_EXTRA = prove
 (`!q (p:num#real) n D (k:A ring) P (k':B ring) P'.
        rh_resonance_params q p /\ rh_cold_price k P /\ rh_cold_price k' P' /\
        FINITE D
        ==> rh_price_center k' P'
              (rh_view_sup (rh_resonance_initial_start q p n)
                           (rh_resonance_initial_extra q n D)) =
            rh_price_center k P (rh_resonance_initial_start q p n) +
            &n * rh_resonance_initial_toll q p D`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_RESONANCE_PARAMS_MIRROR_DATA) THEN
  REWRITE_TAC[rh_reflection_mirror_mirror_data] THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_REALIZATION_WORDS_PERMS) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_RESONANCE_INITIAL_START_EXTRA; rh_resonance_initial_start] THEN
  STRIP_ASSUME_TAC(MATCH_MP RH_COLD_PRICE_PRICE (ASSUME `rh_cold_price (k:A ring) P`))
    THEN
  STRIP_ASSUME_TAC(MATCH_MP RH_COLD_PRICE_PRICE (ASSUME `rh_cold_price (k':B ring) P'`))
    THEN
  ASM_SIMP_TAC[RH_PRICE_CENTER_PROD; RH_VIEW_REL_COPIES; FINITE_UNION;
    RH_RESONANCE_REALIZATION_CENTER_BASE; RH_RESONANCE_REALIZATION_BASE_CARRIER] THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_flat_width`; `rh_triv_av (k:A ring)`;
                 `P:plane_price`; `rh_reflection_mirror_words q n`;
                 `rh_resonance_params_kinsites p`] RH_PRICE_CENTER_COPIES) THEN
  MP_TAC(ISPECL [`k':B ring`; `tr_tensor_flat_width`; `rh_triv_av (k':B ring)`;
                 `P':plane_price_b`; `rh_reflection_mirror_words q n`;
                 `rh_resonance_params_kinsites p UNION D`]
                RH_PRICE_CENTER_COPIES) THEN
  ASM_SMT_TAC[FINITE_UNION; rh_resonance_initial_toll; rh_resonance_params_kin;
    RH_RESONANCE_REALIZATION_HULL_UNION; RH_CELL_WIDTH_HULL; REAL_OF_NUM_POW;
    LIB_RLOG_POW; LIB_RLOG_POS]);;

let RH_RESONANCE_REALIZATION_COST_REVEAL = prove
 (`!q (p:num#real) n D (k:B ring) P.
        rh_resonance_params q p /\ rh_cold_price k P /\ FINITE D
        ==> rh_price_center k P
              (rh_view_sup
                 (rh_view_sup (rh_resonance_initial_start q p n)
                              (rh_resonance_initial_extra q n D))
                 (rh_resonance_initial_reveal q n)) -
            rh_price_center k P
              (rh_view_sup (rh_resonance_initial_start q p n)
                           (rh_resonance_initial_extra q n D)) =
            rh_price_center k P
              (rh_view_sup
                 (rh_reflection_mirror_base_view q n
                    (rh_resonance_params_ssites p)
                    (rh_resonance_params_kinsites p))
                 (rh_view_copy (rh_reflection_mirror_labels q n)
                    (vector[-- &1; &1]:real^2)
                    (rh_reflection_mirror_permuted n))) -
            rh_price_center k P
              (rh_reflection_mirror_base_view q n
                 (rh_resonance_params_ssites p)
                 (rh_resonance_params_kinsites p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_RESONANCE_PARAMS_MIRROR_DATA) THEN
  REWRITE_TAC[rh_reflection_mirror_mirror_data] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_REALIZATION_BASE_CARRIER) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_REALIZATION_WORDS_PERMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_RESONANCE_INITIAL_START_EXTRA;
               RH_RESONANCE_INITIAL_START_EXTRA_REVEAL] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  SUBGOAL_THEN
   `rh_view_carrier
      (rh_view_sup
         (rh_reflection_mirror_base_view q n (rh_resonance_params_ssites p)
            (rh_resonance_params_kinsites p))
         (rh_view_copy (rh_reflection_mirror_labels q n)
            (vector[-- &1; &1]:real^2) (rh_reflection_mirror_permuted n))) =
    rh_view_carrier
      (rh_reflection_mirror_base_view q n (rh_resonance_params_ssites p)
         (rh_resonance_params_kinsites p))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPY;
                 RH_RESONANCE_REALIZATION_BASE_PROD; RH_VIEW_REL_PROD;
                 RH_VIEW_REL_COPIES; rh_reflection_mirror_labels] THEN
    SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRICE_CENTER_PROD; RH_VIEW_REL_COPIES; FINITE_UNION] THEN
  REAL_ARITH_TAC);;

let RH_RESONANCE_REALIZATION_COPY_EQ = prove
 (`!D (s:real^2) (f:idx->A) g.
        (!x. x IN D ==> f x = g x)
        ==> rh_view_copy D s f = rh_view_copy D s g`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COPY]);;

let RH_RESONANCE_REALIZATION_COPY_B = prove
 (`!q (p:num#real) n Tv f setup g (kty:K->bool) (lty:L->bool).
        rh_digit_prime q /\
        rh_resonance_realization q p n Tv f setup g kty lty
        ==> rh_view_copy (rh_view_carrier Tv) (vector[-- &1; &1]:real^2)
              (\e. rh_resonance_lane_code n
                     (\j. rh_resonance_setup_b
                            (rh_resonance_realization_reduced q setup) j e)) =
            rh_view_comap (rh_view_carrier Tv)
              (rh_resonance_initial_reveal q n) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[rh_resonance_realization]) THEN
  SUBGOAL_THEN `!e. e IN rh_view_carrier (Tv:(real^2)view)
                    ==> (f:idx->idx) e IN rh_resonance_labels q n`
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
  REWRITE_TAC[rh_resonance_realization_reduced; rh_resonance_setup_map;
              rh_resonance_setup_b; rh_resonance_setup_ctrl;
              rh_resonance_setup_y; rh_resonance_sig_map;
              rh_resonance_scramble] THEN
  SUBGOAL_THEN
   `rh_resonance_setup_ctrl (setup:(int#int)rh_resonance_setup) e =
    rh_resonance_initial_ctrl n ((f:idx->idx) e)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `inverse (rh_resonance_initial_ctrl n ((f:idx->idx) e)) i < n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_REALIZATION_CTRL_PERMUTES; PERMUTES_IN_IMAGE;
     PERMUTES_INVERSE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_RESONANCE_INITIAL_RES_FST; NUM_OF_INT_OF_NUM] THEN
  REWRITE_TAC[rh_resonance_initial_ctrl]);;

let RH_RESONANCE_REALIZATION_MIRROR_ERROR = prove
 (`!q (p:num#real) n I.
        rh_resonance_params q p
        ==> &n * (log(&q) * I - inv(rh_resonance_params_b p pow 110)) <=
            &n * (log(&q) * (I - &5 / rh_resonance_params_t p)) -
            &n / rh_resonance_params_b p pow 120`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_PARAMS_Q_LE) THEN
  ASM_REWRITE_TAC[rh_resonance_params_t] THEN
  ABBREV_TAC `B = rh_resonance_params_b p` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < B` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&6 * B <= B pow 10` ASSUME_TAC THENL
   [SUBGOAL_THEN `B pow 10 = B pow 9 * B` SUBST1_TAC THENL
     [CONV_TAC REAL_RING; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `(&10 pow 4) pow 9` THEN
      CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&5 * log(&q) + &1) * inv(B pow 120) <= inv(B pow 110)`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `B pow 10 * inv(B pow 120)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_INV_EQ; REAL_POW_LE; LOG_LT_X];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < B` THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &n` MP_TAC THENL [REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= n * ((v:real) - (&5 * l + &1) * u)
    ==> n * (l * i - v) <= n * (l * (i - &5 * u)) - n * u`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_REALIZATION_SUP_ASSOC = prove
 (`!(U:(real^2)view) V W.
        rh_view_sup (rh_view_sup U V) W = rh_view_sup U (rh_view_sup V W)`,
  REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; CONJ_ACI]);;
