(* ========================================================================= *)
(* Sending the multiplexed windows: the power sensors of a protocol P, that  *)
(* is the rig (Beal/beal_power_price_power_sensors.ml) with its signal and   *)
(* noise coefficients, and the scores (the weights for the formal            *)
(* variables).                                                               *)
(*                                                                           *)
(*   beal_wp_mux_sector P i        the sector of the sensor i                *)
(*   beal_wp_mux_piece P i : idx->bool                                       *)
(*                                 the set of the CODES of the pieces        *)
(*   beal_wp_mux_piece_mk sk : idx   the code of the sector sk               *)
(*   beal_wp_mux_piece_val a : beal_sector   the sector of the code a        *)
(*   beal_wp_mux_term N P i : idx->bool   the terms of the sensor i          *)
(*   beal_wp_mux_noise D N P : idx->bool   the noise variables, across all   *)
(*                                 sensors                                   *)
(*   beal_wp_mux_assign A J D N P b   the assignments; b is the scale for    *)
(*                                 seeds                                     *)
(*   beal_wp_mux_level N P h tt u  the tap height for the noise symbol u     *)
(*   beal_wp_mux_height h tt       the common sensor height                  *)
(*   beal_wp_mux_floor_score P h tt i   a common factor of the score         *)
(*   beal_wp_mux_coeff_score P h tt i j   the score increment in a slot      *)
(*                                 before the bounded perturbations          *)
(*   beal_wp_mux_score P h tt de be i t   the full scores                    *)
(*   beal_wp_mux_carrier k J N P live i j x   the signal, disabled in a      *)
(*                                 blank comparison                          *)
(*   beal_wp_mux_coefficient k ka J D N P e live b i t x                     *)
(*                                 the coefficient of a term over the        *)
(*                                 algebraic closure                         *)
(*   beal_wp_mux_rig_env A J D N P b   the environment of the rig            *)
(*   beal_wp_mux_rig_tap A J D N P h tt live b   the taps of the rig         *)
(*   beal_wp_mux_rig k ka A J D N P e h tt live b : beal_prig   the rig      *)
(* Theorems: BEAL_WP_MUX_RIG (the rig is valid), BEAL_WP_MUX_RIG_TYPED;      *)
(* scaling: BEAL_WP_MUX_HEIGHT_SCALE, _FLOOR_SCORE_SCALE,                    *)
(* _COEFF_SCORE_SCALE, _SCORE_SCALE, _LEVEL_SCALE, _RIG_TAP_SCALE,           *)
(* _RIG_SCALE; growth: BEAL_WP_MUX_TENDS_LOG_CARD, _HEIGHT_POS,              *)
(* _FLOOR_SCORE_POS, _TENDSTO_COEFF_SCORE, _EVENTUALLY_FLOOR_SCORE_LT.       *)
(*                                                                           *)
(* Encoding (that of Beal/beal_sensor_multiplexing.ml for the protocol:      *)
(* P:beal_wp_mux with beal_wp_mux k A J D N P, J and D sets of idx, K the    *)
(* type of the field k; and of Beal/beal_power_price_power_sensors.ml for    *)
(* rigs).                                                                    *)
(* - The algebraically closed field of characteristic 0 is ka:A ring with    *)
(*   algebraically_closed_field ka /\ ring_char ka = 0 (as in                *)
(*   Beal/beal_bose_seed_basic.ml); the type variable is A because the       *)
(*   abbreviation beal_prig is over A. The homomorphism of k into it is      *)
(*   e:K->A with ring_homomorphism (k,ka) e. The set X of the environment is *)
(*   beal_cone_env_carrier A; live is a bool. The seeds at the scale b are   *)
(*   beal_bose_seed b, their values in ka are beal_bose_seed_value ka b.     *)
(* - A slot (the terminal one included) is j:num with j < N + 1 as an        *)
(*   ARGUMENT (beal_wp_mux_coeff_score, beal_wp_mux_carrier; the baseline    *)
(*   correction is be:idx->num->real) and the code Ixn j, in ixnums (N + 1), *)
(*   inside the index sets beal_wp_mux_term and beal_wp_mux_noise (the       *)
(*   number of a code c is @j. c = Ixn j, as in Beal/beal_packet.ml). The    *)
(*   terminal slot is N; a function that is 0 there and f j at the other     *)
(*   slots is  if j = N then 0 else f j.                                     *)
(* - The pieces of the sensor i are the sectors in beal_cut_parts of the cut *)
(*   of its window. They index environments (the atoms                       *)
(*   beal_cone_env_atom (beal_wp_mux_piece_val ..) (beal_bose_seed b) in     *)
(*   beal_wp_mux_rig_env) and are components of the indices of the rig, so   *)
(*   they are CODED in idx: beal_wp_mux_piece_mk sk =                        *)
(*   ixpair (ixreal lo) (ixreal hi) is the code of the sector sk (injective: *)
(*   BEAL_WP_MUX_PIECE_MK_INJ), beal_wp_mux_piece_val a the sector of the    *)
(*   code a (chosen by @; BEAL_WP_MUX_PIECE_VAL_MK), and beal_wp_mux_piece   *)
(*   P i the image of beal_cut_parts under the coding                        *)
(*   (BEAL_WP_MUX_MEM_PIECE, _PIECE_VAL, _PIECE_FINITE, _PIECE_CARD). The    *)
(*   core piece beal_wp_mux_core P i of Beal/beal_sensor_bracket.ml is       *)
(*   beal_wp_mux_piece_mk (beal_cut_j ..) (BEAL_WP_MUX_PIECE_CORE).          *)
(* - The terms of the sensor i (one signal and one noise per piece, in each  *)
(*   slot) are ixprod (ixnums (N + 1)) (ixoption (beal_wp_mux_piece P i)):   *)
(*   the signal of the slot j is ixpair (Ixn j) ixnone, the noise of the     *)
(*   slot j and the piece a is ixpair (Ixn j) (ixsome a). The noise symbols  *)
(*   are ixsigma D (\i. ixprod (ixnums (N + 1)) (beal_wp_mux_piece P i)):    *)
(*   the symbol of the sensor i, the slot j and the piece a is               *)
(*   ixpair i (ixpair (Ixn j) a). The assignments (a point of X for every    *)
(*   s IN J and a seed for every noise symbol) are                           *)
(*   ixprod (ixpi J (\s. X)) (ixpi (beal_wp_mux_noise D N P)                 *)
(*   (\u. beal_bose_seed b)): the point at s is ixapp J (ixfst x) s and the  *)
(*   seed at u is ixapp (beal_wp_mux_noise D N P) (ixsnd x) u                *)
(*   (BEAL_WP_MUX_ASSIGN_PROJ).                                              *)
(* - The functions of a term or of a noise symbol (beal_wp_mux_level,        *)
(*   beal_wp_mux_score, beal_wp_mux_coefficient) take the CODE and decode it *)
(*   (ixfst, ixsnd, @j. c = Ixn j, ixsnd t = ixnone for a signal,            *)
(*   @a. ixsnd t = ixsome a); so beal_wp_mux_score P h tt de be :            *)
(*   idx->idx->real is a family of weights as Beal/beal_power_price_torus.ml *)
(*   wants it (beal_pp_wt, beal_pp_shift) and beal_wp_mux_coefficient is the *)
(*   component coeff of a rig. The values at the codes are                   *)
(*   BEAL_WP_MUX_LEVEL_MK, _SCORE_CLAUSES, _COEFFICIENT_CLAUSES; the         *)
(*   quantifiers over terms and noise symbols unfold by                      *)
(*   BEAL_WP_MUX_FORALL_IN_TERM, _FORALL_IN_NOISE. Outside the codes the     *)
(*   functions are junk; the equations between them                          *)
(*   (BEAL_WP_MUX_SCORE_SCALE, _LEVEL_SCALE) hold for ALL arguments.         *)
(* - beal_wp_mux_carrier: the argument x is the code ixfst of an assignment  *)
(*   (in ixpi J (\s. X)); the value 0 is ring_0 k; that the value is an      *)
(*   integer of k is BEAL_WP_MUX_CARRIER.                                    *)
(* - beal_wp_mux_rig is the LITERAL tuple (beal_wp_mux_rig_env .., the view  *)
(*   of beal_wp_mux_rig_tap .., (\s. beal_wp_mux_height h tt),               *)
(*   beal_wp_mux_coefficient ..) : beal_prig, so that BEAL_WP_MUX_RIG_SCALE  *)
(*   is an equation of tuples (BEAL_PP_RIG_EXT). Its sensors are D, the      *)
(*   terms of the sensor i are beal_wp_mux_term N P i, its carrier is the    *)
(*   set of the assignments (BEAL_WP_MUX_RIG_CARRIER). The two conditions of *)
(*   validity (BEAL_PP_RIG_TAP_ZERO, BEAL_PP_RIG_INTEGRAL) are part of the   *)
(*   statement BEAL_WP_MUX_RIG (validity beal_pp_rig).                       *)
(* - The sums of beal_wp_mux_rig_tap are beal_wp_tap_list_sum over J and     *)
(*   over beal_wp_mux_noise D N P; the view of a tap list is                 *)
(*   beal_wp_tap_list_view (assignments).                                    *)
(* - The logarithm of the number of assignments is lib_rlog(&(CARD ..)); a   *)
(*   limit 0 at infinity is (f ---> &0) at_posinfinity, a function that      *)
(*   tends to infinity is lib_tendsto f at_posinfinity at_posinfinity, and   *)
(*   eventually for large tt is eventually .. at_posinfinity (as in          *)
(*   Beal/beal_bose_seed_basic.ml).                                          *)
(* - Hypotheses. The validity of the protocol is beal_wp_mux k A J D N P and *)
(*   the finiteness of the index sets is FINITE J /\ FINITE D; they stand    *)
(*   where a proof uses them. Not needed, and absent: &0 < d in              *)
(*   BEAL_WP_MUX_LEVEL_SCALE, _RIG_TAP_SCALE, _RIG_SCALE (present in         *)
(*   BEAL_WP_MUX_FLOOR_SCORE_SCALE, _COEFF_SCORE_SCALE, _SCORE_SCALE: the    *)
(*   band is scaled); the hypotheses on e and ka in BEAL_WP_MUX_RIG_TYPED,   *)
(*   _RIG_SCALE; the validity of P and the index bounds in the scale         *)
(*   statements of scores and levels, in BEAL_WP_MUX_FLOOR_SCORE_POS,        *)
(*   _TENDSTO_COEFF_SCORE (true for every j:num) and                         *)
(*   _EVENTUALLY_FLOOR_SCORE_LT.                                             *)
(* - BEAL_WP_MUX_SCORE_SCALE: the multiples of de and be by g * d are        *)
(*   \s. (g * d) * de s and \s j. (g * d) * be s j.                          *)
(* Further theorems: the coding of the pieces (BEAL_WP_MUX_PIECE_MK_INJ,     *)
(* _PIECE_VAL_MK, _MEM_PIECE, _PIECE_VAL, _PIECE_CORE, _PIECE_FINITE,        *)
(* _PIECE_CARD, _PIECE_LE); membership and finiteness of the terms, the      *)
(* noise symbols and the assignments (_MEM_TERM, _FORALL_IN_TERM,            *)
(* _TERM_FINITE, _MEM_NOISE, _FORALL_IN_NOISE, _NOISE_FINITE,                *)
(* _ASSIGN_FINITE, _ASSIGN_NONEMPTY, _ASSIGN_PROJ); the decoding             *)
(* (_IXN_SELECT) and the values at codes (_LEVEL_MK, _SCORE_CLAUSES,         *)
(* _COEFFICIENT_CLAUSES); the typing of the carrier, the environment, the    *)
(* taps and the rig (_CARRIER, _RIG_ENV_CARRIER, _RIG_ENV_REL, _RIG_TAP,     *)
(* _RIG_CLAUSES, _RIG_CARRIER, _RIG); what scaling leaves unchanged          *)
(* (_SCALE_INVARIANTS); lemmas of the proofs (_MULTISET_ASK, _MULTISET_SUM,  *)
(* _MULTISET_ADD, _MULTISET_RAISE, _INTEGRAL_IMAGE).                         *)
(* Inputs: Beal/beal_sensor_tap_list.ml (with                                *)
(* Beal/beal_sensor_multiplexing.ml: the protocols, tap lists, views),       *)
(* Beal/beal_sensor_parts.ml (beal_cut_parts),                               *)
(* Beal/beal_power_price_power_sensors.ml (:beal_prig, beal_pp_rig,          *)
(* beal_pp_rig_typed, beal_pp_rig_scale), Beal/beal_bose_seed_basic.ml       *)
(* (beal_bose_seed, beal_bose_seed_value and                                 *)
(* BEAL_BOSE_SEED_VALUE_INTEGRAL, _TENDS_LOG_CARD); Tensor/tr_basic.ml       *)
(* (idx), ANT/numfield.ml, ANT/integral.ml through the prelude.              *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_tap_list.ml";;
needs "Beal/beal_sensor_parts.ml";;
needs "Beal/beal_power_price_power_sensors.ml";;
needs "Beal/beal_bose_seed_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The sector of a sensor; the pieces of its cut, coded in idx.              *)
(* ------------------------------------------------------------------------- *)

(* The sector for each sensor *)

let beal_wp_mux_sector = new_definition
 `beal_wp_mux_sector (P:beal_wp_mux) (i:idx) =
    beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i))`;;

(* The code of a sector in idx; injective *)

let beal_wp_mux_piece_mk = new_definition
 `beal_wp_mux_piece_mk (sk:beal_sector) =
    ixpair (ixreal (beal_cone_sector_lo sk)) (ixreal (beal_cone_sector_hi sk))`;;

(* The sector of a code *)

let beal_wp_mux_piece_val = new_definition
 `beal_wp_mux_piece_val (a:idx) = @sk. beal_wp_mux_piece_mk sk = a`;;

(* The pieces of the sector, as a finite set of codes *)

let beal_wp_mux_piece = new_definition
 `beal_wp_mux_piece (P:beal_wp_mux) (i:idx) =
    IMAGE beal_wp_mux_piece_mk
          (beal_cut_parts (beal_wp_win_cut (beal_wp_mux_win P i)))`;;

(* The coding of the pieces *)

let BEAL_WP_MUX_PIECE_MK_INJ = prove
 (`!sk sk'. beal_wp_mux_piece_mk sk = beal_wp_mux_piece_mk sk' <=> sk = sk'`,
  REWRITE_TAC[beal_wp_mux_piece_mk; TR_BASIC_IXPAIR; TR_BASIC_IXNUM_INJ;
              BEAL_CONE_SECTOR_EXT]);;

let BEAL_WP_MUX_PIECE_VAL_MK = prove
 (`!sk. beal_wp_mux_piece_val (beal_wp_mux_piece_mk sk) = sk`,
  ASM_SMT_TAC[beal_wp_mux_piece_val; BEAL_WP_MUX_PIECE_MK_INJ]);;

let BEAL_WP_MUX_MEM_PIECE = prove
 (`!(P:beal_wp_mux) i a.
        a IN beal_wp_mux_piece P i <=>
        ?sk. sk IN beal_cut_parts (beal_wp_win_cut (beal_wp_mux_win P i)) /\
             a = beal_wp_mux_piece_mk sk`,
  REWRITE_TAC[beal_wp_mux_piece; IN_IMAGE] THEN MESON_TAC[]);;

let BEAL_WP_MUX_PIECE_VAL = prove
 (`!(P:beal_wp_mux) i a.
        a IN beal_wp_mux_piece P i
        ==> beal_wp_mux_piece_val a IN
            beal_cut_parts (beal_wp_win_cut (beal_wp_mux_win P i)) /\
            beal_wp_mux_piece_mk (beal_wp_mux_piece_val a) = a`,
  ASM_SMT_TAC[BEAL_WP_MUX_MEM_PIECE; BEAL_WP_MUX_PIECE_VAL_MK]);;

(* The core piece, the subsector J of the cut (beal_wp_mux_core of           *)
(* Beal/beal_sensor_bracket.ml is this code), is a piece                     *)

let BEAL_WP_MUX_PIECE_CORE = prove
 (`!(P:beal_wp_mux) i.
        beal_wp_mux_piece_mk
          (beal_cut_j (beal_wp_win_cut (beal_wp_mux_win P i))) IN
        beal_wp_mux_piece P i`,
  REWRITE_TAC[BEAL_WP_MUX_MEM_PIECE] THEN MESON_TAC[BEAL_CUT_MEM_PARTS]);;

(* The pieces are finitely many, as many as the parts of the cut *)

let BEAL_WP_MUX_PIECE_FINITE = prove
 (`!(P:beal_wp_mux) i. FINITE (beal_wp_mux_piece P i)`,
  SIMP_TAC[beal_wp_mux_piece; FINITE_IMAGE; BEAL_CUT_FINITE_PARTS]);;

let BEAL_WP_MUX_PIECE_CARD = prove
 (`!(P:beal_wp_mux) i.
        CARD (beal_wp_mux_piece P i) =
        CARD (beal_cut_parts (beal_wp_win_cut (beal_wp_mux_win P i)))`,
  ASM_SMT_TAC[beal_wp_mux_piece; CARD_IMAGE_INJ; BEAL_CUT_FINITE_PARTS;
    BEAL_WP_MUX_PIECE_MK_INJ]);;

(* A piece lies in the sector of its sensor *)

let BEAL_WP_MUX_PIECE_LE = prove
 (`!(P:beal_wp_mux) i a.
        a IN beal_wp_mux_piece P i
        ==> beal_cone_sector_le (beal_wp_mux_piece_val a)
                                (beal_wp_mux_sector P i)`,
  ASM_SMT_TAC[BEAL_WP_MUX_PIECE_VAL; BEAL_CUT_PARTITION_PARTS; beal_cone_sector_partition;
    beal_wp_mux_sector]);;

(* ------------------------------------------------------------------------- *)
(* Terms, noise variables, assignments.                                      *)
(* ------------------------------------------------------------------------- *)

(* The terms of a sensor: one signal and one noise per piece, in each slot   *)
(* (including the terminal one)                                              *)

let beal_wp_mux_term = new_definition
 `beal_wp_mux_term (N:num) (P:beal_wp_mux) (i:idx) =
    ixprod (ixnums (N + 1)) (ixoption (beal_wp_mux_piece P i))`;;

(* Membership in the terms unfolded *)

let BEAL_WP_MUX_MEM_TERM = prove
 (`!(N:num) (P:beal_wp_mux) i t.
        t IN beal_wp_mux_term N P i <=>
        ?j:num. j < N + 1 /\
                (t = ixpair (Ixn j) ixnone \/
                 ?a. a IN beal_wp_mux_piece P i /\
                     t = ixpair (Ixn j) (ixsome a))`,
  ASM_SMT_TAC[beal_wp_mux_term; TR_BASIC_IN_IXPROD; TR_BASIC_IN_IXNUMS; ixoption;
    IN_IMAGE]);;

let BEAL_WP_MUX_FORALL_IN_TERM = prove
 (`!(N:num) (P:beal_wp_mux) i Q.
        (!t. t IN beal_wp_mux_term N P i ==> Q t) <=>
        (!j:num. j < N + 1 ==> Q (ixpair (Ixn j) ixnone)) /\
        (!(j:num) a. j < N + 1 /\ a IN beal_wp_mux_piece P i
                     ==> Q (ixpair (Ixn j) (ixsome a)))`,
  REWRITE_TAC[BEAL_WP_MUX_MEM_TERM] THEN MESON_TAC[]);;

let BEAL_WP_MUX_TERM_FINITE = prove
 (`!(N:num) (P:beal_wp_mux) i. FINITE (beal_wp_mux_term N P i)`,
  SIMP_TAC[beal_wp_mux_term; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS;
           TR_BASIC_FINITE_IXOPTION; BEAL_WP_MUX_PIECE_FINITE]);;

(* The noise variables, across all sensors *)

let beal_wp_mux_noise = new_definition
 `beal_wp_mux_noise (D:idx->bool) (N:num) (P:beal_wp_mux) =
    ixsigma D (\i. ixprod (ixnums (N + 1)) (beal_wp_mux_piece P i))`;;

(* Membership in the noise variables unfolded *)

let BEAL_WP_MUX_MEM_NOISE = prove
 (`!D (N:num) (P:beal_wp_mux) u.
        u IN beal_wp_mux_noise D N P <=>
        ?i (j:num) a. i IN D /\ j < N + 1 /\ a IN beal_wp_mux_piece P i /\
                      u = ixpair i (ixpair (Ixn j) a)`,
  ASM_SMT_TAC[beal_wp_mux_noise; TR_BASIC_IN_IXSIGMA; TR_BASIC_IN_IXPROD;
    TR_BASIC_IN_IXNUMS]);;

let BEAL_WP_MUX_FORALL_IN_NOISE = prove
 (`!D (N:num) (P:beal_wp_mux) Q.
        (!u. u IN beal_wp_mux_noise D N P ==> Q u) <=>
        (!i (j:num) a. i IN D /\ j < N + 1 /\ a IN beal_wp_mux_piece P i
                       ==> Q (ixpair i (ixpair (Ixn j) a)))`,
  REWRITE_TAC[BEAL_WP_MUX_MEM_NOISE] THEN MESON_TAC[]);;

let BEAL_WP_MUX_NOISE_FINITE = prove
 (`!D (N:num) (P:beal_wp_mux).
        FINITE D ==> FINITE (beal_wp_mux_noise D N P)`,
  ASM_SMT_TAC[beal_wp_mux_noise; TR_BASIC_FINITE_IXSIGMA; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_FINITE_IXNUMS; BEAL_WP_MUX_PIECE_FINITE]);;

(* The assignments; b is the scale for seeds *)

let beal_wp_mux_assign = new_definition
 `beal_wp_mux_assign (A:beal_env) (J:idx->bool) (D:idx->bool) (N:num)
                     (P:beal_wp_mux) (b:real) =
    ixprod (ixpi J (\s:idx. beal_cone_env_carrier A))
           (ixpi (beal_wp_mux_noise D N P) (\u:idx. beal_bose_seed b))`;;

let BEAL_WP_MUX_ASSIGN_FINITE = prove
 (`!A J D (N:num) (P:beal_wp_mux) b.
        FINITE (beal_cone_env_carrier A) /\ FINITE J /\ FINITE D
        ==> FINITE (beal_wp_mux_assign A J D N P b)`,
  ASM_SMT_TAC[beal_wp_mux_assign; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXPI;
    BEAL_WP_MUX_NOISE_FINITE; BEAL_BOSE_SEED_FINITE]);;

let BEAL_WP_MUX_ASSIGN_NONEMPTY = prove
 (`!A J D (N:num) (P:beal_wp_mux) b.
        ~(beal_cone_env_carrier A = {})
        ==> ~(beal_wp_mux_assign A J D N P b = {})`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_wp_mux_assign; TR_BASIC_IXPROD_EQ_EMPTY; DE_MORGAN_THM] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; ixpi; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `x0:idx`) THEN
  MP_TAC(SPEC `b:real` BEAL_BOSE_SEED_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `y0:idx`) THEN CONJ_TAC THENL
   [EXISTS_TAC `ixfun (J:idx->bool) (\s:idx. x0:idx)` THEN
    EXISTS_TAC `\s:idx. x0:idx` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `ixfun (beal_wp_mux_noise D N (P:beal_wp_mux)) (\u:idx. y0:idx)` THEN
    EXISTS_TAC `\u:idx. y0:idx` THEN ASM_REWRITE_TAC[]]);;

(* The components of an assignment *)

let BEAL_WP_MUX_ASSIGN_PROJ = prove
 (`!A J D (N:num) (P:beal_wp_mux) b x.
        x IN beal_wp_mux_assign A J D N P b
        ==> ixfst x IN ixpi J (\s:idx. beal_cone_env_carrier A) /\
            ixsnd x IN ixpi (beal_wp_mux_noise D N P)
                            (\u:idx. beal_bose_seed b) /\
            (FINITE J
             ==> !s. s IN J
                     ==> ixapp J (ixfst x) s IN beal_cone_env_carrier A) /\
            (FINITE D
             ==> !u. u IN beal_wp_mux_noise D N P
                     ==> ixapp (beal_wp_mux_noise D N P) (ixsnd x) u IN
                         beal_bose_seed b)`,
  ASM_SIMP_TAC[beal_wp_mux_assign; TR_BASIC_IXPROD_FST_SND; TR_BASIC_IXAPP_IN_IXPI;
    BEAL_WP_MUX_NOISE_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* Levels and scores.                                                        *)
(* ------------------------------------------------------------------------- *)

(* The decoding of the codes Ixn j and ixsome a *)

let BEAL_WP_MUX_IXN_SELECT = prove
 (`(!j:num. (@j'. Ixn j = Ixn j') = j) /\
   (!a:idx. (@a'. ixsome a = ixsome a') = a) /\
   (!a:idx. ~(ixsome a = ixnone))`,
  ASM_SMT_TAC[TR_BASIC_IXOPTION_INJ]);;

(* The level: tap height for the noise symbol u *)

let beal_wp_mux_level = new_definition
 `beal_wp_mux_level (N:num) (P:beal_wp_mux) (h:real) (tt:real) (u:idx) =
    if beal_wp_mux_piece_val (ixsnd (ixsnd u)) =
       beal_cut_j (beal_wp_win_cut (beal_wp_mux_win P (ixfst u)))
    then (beal_wp_mux_start P (ixfst u) - &(@j. ixfst (ixsnd u) = Ixn j)) *
         (h * tt) +
         (if (@j. ixfst (ixsnd u) = Ixn j) = N then &0
          else beal_wp_mux_top P (ixfst u) (@j. ixfst (ixsnd u) = Ixn j))
    else (&N - &(@j. ixfst (ixsnd u) = Ixn j)) * (h * tt)`;;

(* The level at the code of a noise symbol *)

let BEAL_WP_MUX_LEVEL_MK = prove
 (`!(N:num) (P:beal_wp_mux) h tt i (j:num) a.
        beal_wp_mux_level N P h tt (ixpair i (ixpair (Ixn j) a)) =
        if beal_wp_mux_piece_val a =
           beal_cut_j (beal_wp_win_cut (beal_wp_mux_win P i))
        then (beal_wp_mux_start P i - &j) * (h * tt) +
             (if j = N then &0 else beal_wp_mux_top P i j)
        else (&N - &j) * (h * tt)`,
  REWRITE_TAC[beal_wp_mux_level; TR_BASIC_IXPAIR; BEAL_WP_MUX_IXN_SELECT]);;

(* The common sensor height *)

let beal_wp_mux_height = new_definition
 `beal_wp_mux_height (h:real) (tt:real) = h * tt pow 2`;;

(* The floor score: a common factor of the score (valuation times zoom) *)

let beal_wp_mux_floor_score = new_definition
 `beal_wp_mux_floor_score (P:beal_wp_mux) (h:real) (tt:real) (i:idx) =
    beal_wp_mux_height h tt * beal_band_lo (beal_wp_mux_base P i)`;;

(* The score increment in a slot before the bounded perturbations *)

let beal_wp_mux_coeff_score = new_definition
 `beal_wp_mux_coeff_score (P:beal_wp_mux) (h:real) (tt:real) (i:idx)
                          (j:num) =
    beal_band_lo (beal_sens_band_at (beal_wp_mux_base P i) j) /
    (&1 - beal_sens_ratio (beal_wp_mux_base P i)) * (h * tt)`;;

(* The full scores. The shift de controls window tops, be the baseline       *)
(* correction                                                                *)

let beal_wp_mux_score = new_definition
 `beal_wp_mux_score (P:beal_wp_mux) (h:real) (tt:real) (de:idx->real)
                    (be:idx->num->real) (i:idx) (t:idx) =
    beal_wp_mux_floor_score P h tt i +
    (beal_wp_mux_coeff_score P h tt i (@j. ixfst t = Ixn j) +
     be i (@j. ixfst t = Ixn j) -
     (if ixsnd t = ixnone then de i else &0))`;;

(* The score at the two kinds of terms *)

let BEAL_WP_MUX_SCORE_CLAUSES = prove
 (`(!(P:beal_wp_mux) h tt de be i (j:num).
        beal_wp_mux_score P h tt de be i (ixpair (Ixn j) ixnone) =
        beal_wp_mux_floor_score P h tt i +
        (beal_wp_mux_coeff_score P h tt i j + be i j - de i)) /\
   (!(P:beal_wp_mux) h tt de be i (j:num) a.
        beal_wp_mux_score P h tt de be i (ixpair (Ixn j) (ixsome a)) =
        beal_wp_mux_floor_score P h tt i +
        (beal_wp_mux_coeff_score P h tt i j + be i j))`,
  REWRITE_TAC[beal_wp_mux_score; TR_BASIC_IXPAIR; BEAL_WP_MUX_IXN_SELECT;
              REAL_SUB_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Signals and coefficients.                                                 *)
(* ------------------------------------------------------------------------- *)

(* The carrier: the signal, disabled in a blank comparison *)

let beal_wp_mux_carrier = new_definition
 `beal_wp_mux_carrier (k:K ring) (J:idx->bool) (N:num) (P:beal_wp_mux)
                      (live:bool) (i:idx) (j:num) (x:idx) =
    if live
    then (if j = N then ring_0 k
          else beal_wp_win_x (beal_wp_mux_win P i)
                             (ixapp J x (beal_wp_mux_page P i j)))
    else ring_0 k`;;

(* Typing of the carrier: an integer of k *)

let BEAL_WP_MUX_CARRIER = prove
 (`!(k:K ring) A J D (N:num) P live i (j:num) x.
        beal_wp_mux k A J D N P /\ FINITE J /\ i IN D /\ j < N + 1 /\
        x IN ixpi J (\s:idx. beal_cone_env_carrier A)
        ==> beal_wp_mux_carrier k J N P live i j x IN
            ring_carrier (ring_of_integers k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_carrier] THEN
  SUBGOAL_THEN `ring_0 (k:K ring) IN ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [MESON_TAC[RING_0; RING_OF_INTEGERS]; ALL_TAC] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC BEAL_WP_WIN_X_INTEGER THEN EXISTS_TAC `A:beal_env` THEN
  SUBGOAL_THEN `(j:num) < N` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`j < N + 1`; `~(j = N:num)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_WIN; TR_BASIC_IXAPP_IN_IXPI; BEAL_WP_MUX_PAGE]);;

(* The coefficient of a term over the algebraic closure *)

let beal_wp_mux_coefficient = new_definition
 `beal_wp_mux_coefficient (k:K ring) (ka:A ring) (J:idx->bool) (D:idx->bool)
                          (N:num) (P:beal_wp_mux) (e:K->A) (live:bool)
                          (b:real) (i:idx) (t:idx) (x:idx) =
    if ixsnd t = ixnone
    then e (beal_wp_mux_carrier k J N P live i (@j. ixfst t = Ixn j)
                                (ixfst x))
    else ring_mul ka (e (beal_wp_win_d (beal_wp_mux_win P i)))
           (beal_bose_seed_value ka b
              (ixapp (beal_wp_mux_noise D N P) (ixsnd x)
                 (ixpair i (ixpair (ixfst t) (@a. ixsnd t = ixsome a)))))`;;

(* The coefficient at the two kinds of terms *)

let BEAL_WP_MUX_COEFFICIENT_CLAUSES = prove
 (`(!(k:K ring) (ka:A ring) J D (N:num) (P:beal_wp_mux) e live b i (j:num) x.
        beal_wp_mux_coefficient k ka J D N P e live b i
                                (ixpair (Ixn j) ixnone) x =
        e (beal_wp_mux_carrier k J N P live i j (ixfst x))) /\
   (!(k:K ring) (ka:A ring) J D (N:num) (P:beal_wp_mux) e live b i (j:num)
     a x.
        beal_wp_mux_coefficient k ka J D N P e live b i
                                (ixpair (Ixn j) (ixsome a)) x =
        ring_mul ka (e (beal_wp_win_d (beal_wp_mux_win P i)))
          (beal_bose_seed_value ka b
             (ixapp (beal_wp_mux_noise D N P) (ixsnd x)
                    (ixpair i (ixpair (Ixn j) a)))))`,
  REWRITE_TAC[beal_wp_mux_coefficient; TR_BASIC_IXPAIR;
              BEAL_WP_MUX_IXN_SELECT]);;

(* ------------------------------------------------------------------------- *)
(* The rig of a protocol.                                                    *)
(* ------------------------------------------------------------------------- *)

let beal_wp_mux_rig_env = new_definition
 `beal_wp_mux_rig_env (A:beal_env) (J:idx->bool) (D:idx->bool) (N:num)
                      (P:beal_wp_mux) (b:real) =
    beal_cone_env_prod
      (beal_cone_env_pi J (\s:idx. A))
      (beal_cone_env_pi (beal_wp_mux_noise D N P)
         (\u. beal_cone_env_atom (beal_wp_mux_piece_val (ixsnd (ixsnd u)))
                                 (beal_bose_seed b)))`;;

(* The carrier of the environment of the rig: the assignments *)

let BEAL_WP_MUX_RIG_ENV_CARRIER = prove
 (`!A J D (N:num) (P:beal_wp_mux) b.
        FINITE J /\ FINITE D
        ==> beal_cone_env_carrier (beal_wp_mux_rig_env A J D N P b) =
            beal_wp_mux_assign A J D N P b`,
  ASM_SIMP_TAC[beal_wp_mux_rig_env; beal_wp_mux_assign; BEAL_CONE_ENV_PROD;
    BEAL_CONE_ENV_PI; BEAL_WP_MUX_NOISE_FINITE; BEAL_CONE_ENV_ATOM]);;

(* The relation of the environment of the rig: the sheets agree in A, and    *)
(* the noise symbols whose piece lies in the sector agree                    *)

let BEAL_WP_MUX_RIG_ENV_REL = prove
 (`!A J D (N:num) (P:beal_wp_mux) b si x y.
        FINITE J /\ FINITE D
        ==> (beal_cone_env_rel (beal_wp_mux_rig_env A J D N P b) si x y <=>
             x IN beal_wp_mux_assign A J D N P b /\
             y IN beal_wp_mux_assign A J D N P b /\
             (!s. s IN J
                  ==> beal_cone_env_rel A si (ixapp J (ixfst x) s)
                                             (ixapp J (ixfst y) s)) /\
             (!u. u IN beal_wp_mux_noise D N P /\
                  beal_cone_sector_le
                    (beal_wp_mux_piece_val (ixsnd (ixsnd u))) si
                  ==> ixapp (beal_wp_mux_noise D N P) (ixsnd x) u =
                      ixapp (beal_wp_mux_noise D N P) (ixsnd y) u))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_wp_mux_rig_env; beal_wp_mux_assign;
               BEAL_CONE_ENVIRONMENT_PROD_REL;
               BEAL_CONE_ENV_PI; BEAL_WP_MUX_NOISE_FINITE;
               BEAL_CONE_ENV_ATOM] THEN
  ABBREV_TAC `XJ = ixpi J (\s:idx. beal_cone_env_carrier A)` THEN
  ABBREV_TAC `XN = ixpi (beal_wp_mux_noise D N (P:beal_wp_mux))
                        (\u:idx. beal_bose_seed b)` THEN
  ASM_CASES_TAC `x IN ixprod XJ XN` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `y IN ixprod XJ XN` THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`beal_wp_mux_noise D N (P:beal_wp_mux)`;
                 `\u:idx. beal_bose_seed b`] TR_BASIC_IXAPP_IN_IXPI) THEN
  ASM_SMT_TAC[BEAL_WP_MUX_NOISE_FINITE]);;

(* The taps of the rig: taps for shifted sheets and noise symbols, plus      *)
(* base at zero                                                              *)

let beal_wp_mux_rig_tap = new_definition
 `beal_wp_mux_rig_tap (A:beal_env) (J:idx->bool) (D:idx->bool) (N:num)
                      (P:beal_wp_mux) (h:real) (tt:real) (live:bool)
                      (b:real) =
    beal_wp_tap_list_add
      (beal_wp_tap_list_ask (beal_wp_mux_assign A J D N P b) (\x:idx. x) (&0))
      (beal_wp_tap_list_add
         (beal_wp_tap_list_sum (beal_wp_mux_assign A J D N P b) J
            (\s. beal_wp_tap_list_pull (beal_wp_mux_assign A J D N P b)
                   (\x. ixapp J (ixfst x) s)
                   (beal_wp_tap_list_raise (beal_cone_env_carrier A)
                      (if live then beal_wp_mux_tap P s
                       else beal_wp_tap_list_zero)
                      (beal_wp_mux_off P s * (h * tt)))))
         (beal_wp_tap_list_sum (beal_wp_mux_assign A J D N P b)
            (beal_wp_mux_noise D N P)
            (\u. beal_wp_tap_list_ask (beal_wp_mux_assign A J D N P b)
                   (\x. ixapp (beal_wp_mux_noise D N P) (ixsnd x) u)
                   (beal_wp_mux_level N P h tt u))))`;;

(* Tap lists are multisets (lemmas of the proofs) *)

let BEAL_WP_MUX_MULTISET_ASK = prove
 (`!X (f:idx->B) h. beal_wp_multiset (beal_wp_tap_list_ask X f h)`,
  ASM_SMT_TAC[BEAL_WP_TAP_LIST_MULTISET; BEAL_WP_TAP_LIST_ASK]);;

let BEAL_WP_MUX_MULTISET_SUM = prove
 (`!X (J:I->bool) f. beal_wp_multiset (beal_wp_tap_list_sum X J f)`,
  ASM_SMT_TAC[BEAL_WP_TAP_LIST_MULTISET; BEAL_WP_TAP_LIST_SUM]);;

let BEAL_WP_MUX_MULTISET_ADD = prove
 (`!s t. beal_wp_multiset s /\ beal_wp_multiset t
         ==> beal_wp_multiset (beal_wp_tap_list_add s t)`,
  REWRITE_TAC[beal_wp_tap_list_add; BEAL_WP_MULTISET_ADD]);;

let BEAL_WP_MUX_MULTISET_RAISE = prove
 (`!X t a. beal_wp_multiset t
           ==> beal_wp_multiset (beal_wp_tap_list_raise X t a)`,
  ASM_SMT_TAC[beal_wp_tap_list_raise; BEAL_WP_MUX_MULTISET_ADD; BEAL_WP_MUX_MULTISET_ASK;
    beal_wp_tap_list_shift; BEAL_WP_MULTISET_MAP]);;

(* Typing of the taps of the rig: a tap list on the assignments, for all     *)
(* arguments                                                                 *)

let BEAL_WP_MUX_RIG_TAP = prove
 (`!A J D (N:num) (P:beal_wp_mux) h tt live b.
        beal_wp_tap_list (beal_wp_mux_assign A J D N P b)
                         (beal_wp_mux_rig_tap A J D N P h tt live b)`,
  ASM_SIMP_TAC[beal_wp_mux_rig_tap; BEAL_WP_TAP_LIST_ADD; BEAL_WP_TAP_LIST_ASK;
    BEAL_WP_TAP_LIST_SUM]);;

(* The rig: realize as raw sensors; sites scaled by h; large parameter tt;   *)
(* live toggles the sheets' taps and signals; b determines the seed          *)
(* alphabets. A literal tuple (env,tap,top,coeff).                           *)

let beal_wp_mux_rig = new_definition
 `beal_wp_mux_rig (k:K ring) (ka:A ring) (A:beal_env) (J:idx->bool)
                  (D:idx->bool) (N:num) (P:beal_wp_mux) (e:K->A) (h:real)
                  (tt:real) (live:bool) (b:real) =
    ((beal_wp_mux_rig_env A J D N P b,
      beal_wp_tap_list_view (beal_wp_mux_assign A J D N P b)
                            (beal_wp_mux_rig_tap A J D N P h tt live b),
      (\s:idx. beal_wp_mux_height h tt),
      beal_wp_mux_coefficient k ka J D N P e live b):beal_prig)`;;

(* The components of the rig *)

let BEAL_WP_MUX_RIG_CLAUSES = prove
 (`(!(k:K ring) (ka:A ring) A J D (N:num) (P:beal_wp_mux) e h tt live b.
        beal_pp_rig_env (beal_wp_mux_rig k ka A J D N P e h tt live b) =
        beal_wp_mux_rig_env A J D N P b) /\
   (!(k:K ring) (ka:A ring) A J D (N:num) (P:beal_wp_mux) e h tt live b.
        beal_pp_rig_tap (beal_wp_mux_rig k ka A J D N P e h tt live b) =
        beal_wp_tap_list_view (beal_wp_mux_assign A J D N P b)
                              (beal_wp_mux_rig_tap A J D N P h tt live b)) /\
   (!(k:K ring) (ka:A ring) A J D (N:num) (P:beal_wp_mux) e h tt live b s.
        beal_pp_rig_top (beal_wp_mux_rig k ka A J D N P e h tt live b) s =
        beal_wp_mux_height h tt) /\
   (!(k:K ring) (ka:A ring) A J D (N:num) (P:beal_wp_mux) e h tt live b.
        beal_pp_rig_coeff (beal_wp_mux_rig k ka A J D N P e h tt live b) =
        beal_wp_mux_coefficient k ka J D N P e live b)`,
  REWRITE_TAC[beal_wp_mux_rig; beal_pp_rig_env; beal_pp_rig_tap;
              beal_pp_rig_top; beal_pp_rig_coeff]);;

(* The carrier of the rig is the set of the assignments *)

let BEAL_WP_MUX_RIG_CARRIER = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) (P:beal_wp_mux) e h tt live b.
        FINITE J /\ FINITE D
        ==> beal_pp_rig_carrier (beal_wp_mux_rig k ka A J D N P e h tt live b) =
            beal_wp_mux_assign A J D N P b`,
  SIMP_TAC[beal_pp_rig_carrier; BEAL_WP_MUX_RIG_CLAUSES;
           BEAL_WP_MUX_RIG_ENV_CARRIER]);;

(* A homomorphism maps the integers of k to integral elements *)

let BEAL_WP_MUX_INTEGRAL_IMAGE = prove
 (`!(k:K ring) (ka:A ring) e x.
        ring_homomorphism (k,ka) e /\
        x IN ring_carrier (ring_of_integers k)
        ==> integral_element (integer_ring,ka) (ring_of_int ka) (e x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `k:K ring`; `ka:A ring`;
                 `ring_of_int (k:K ring)`; `e:K->A`; `x:K`]
    INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FUN_EQ_THM; o_THM;
    RING_HOMOMORPHISM_RING_OF_INT]);;

(* The rig is valid: a rig on the assignments, with sensors D and the terms  *)
(* beal_wp_mux_term N P                                                      *)

let BEAL_WP_MUX_RIG = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e h tt live b.
        beal_wp_mux k A J D N P /\ FINITE J /\ FINITE D /\
        ring_homomorphism (k,ka) e /\
        algebraically_closed_field ka /\ ring_char ka = 0
        ==> beal_pp_rig ka (beal_wp_mux_assign A J D N P b) D
                        (beal_wp_mux_term N P)
                        (beal_wp_mux_rig k ka A J D N P e h tt live b)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_pp_rig; BEAL_WP_MUX_RIG_CLAUSES;
               BEAL_WP_MUX_RIG_ENV_CARRIER] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_TAP_LIST_VIEW_REL; BEAL_WP_TAP_LIST_MULTISET; BEAL_WP_MUX_RIG_TAP];
    ASM_SIMP_TAC[beal_wp_mux_rig_tap; BEAL_WP_TAP_LIST_VIEW_ADD; BEAL_WP_MUX_MULTISET_ASK;
      BEAL_WP_MUX_MULTISET_SUM; BEAL_WP_MUX_MULTISET_ADD; BEAL_WP_TAP_LIST_VIEW_ASK;
      BEAL_CONE_UP_ZERO; RH_VIEW_HAS_SUP_LEFT; RH_VIEW_HAS_COPY];
    X_GEN_TAC `i:idx` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[BEAL_WP_MUX_FORALL_IN_TERM; BEAL_WP_MUX_COEFFICIENT_CLAUSES] THEN
    ASM_SMT_TAC[BEAL_WP_MUX_INTEGRAL_IMAGE; BEAL_WP_MUX_CARRIER; BEAL_WP_MUX_ASSIGN_PROJ;
      INTEGRAL_ELEMENT_MUL; RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
      BEAL_BOSE_SEED_VALUE_INTEGRAL; BEAL_WP_WIN_D_INTEGER; BEAL_WP_MUX_WIN]]);;

let BEAL_WP_MUX_RIG_TYPED = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e h tt live b.
        beal_wp_mux k A J D N P /\ FINITE J /\ FINITE D
        ==> beal_pp_rig_typed D (beal_wp_mux_term N P)
              (beal_wp_mux_rig k ka A J D N P e h tt live b)
              (beal_wp_mux_sector P)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pp_rig_typed; BEAL_WP_MUX_RIG_CLAUSES;
              beal_cone_env_typed] THEN
  X_GEN_TAC `i:idx` THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_FORALL_IN_TERM; BEAL_WP_MUX_RIG_ENV_REL;
    BEAL_WP_MUX_COEFFICIENT_CLAUSES] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[beal_wp_mux_carrier] THEN
  ASM_SMT_TAC[BEAL_WP_WIN_TYPED; BEAL_WP_MUX_WIN; beal_cone_env_typed; beal_wp_mux_sector;
    BEAL_WP_MUX_PAGE];
    ASM_SMT_TAC[BEAL_WP_MUX_MEM_NOISE; TR_BASIC_IXPAIR; BEAL_WP_MUX_PIECE_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Scaling.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* What scaling does not change *)

let BEAL_WP_MUX_SCALE_INVARIANTS = prove
 (`(!(P:beal_wp_mux) g d.
        beal_wp_mux_sector (beal_wp_mux_scale P g d) = beal_wp_mux_sector P) /\
   (!(P:beal_wp_mux) g d.
        beal_wp_mux_piece (beal_wp_mux_scale P g d) = beal_wp_mux_piece P) /\
   (!(N:num) (P:beal_wp_mux) g d.
        beal_wp_mux_term N (beal_wp_mux_scale P g d) = beal_wp_mux_term N P) /\
   (!D (N:num) (P:beal_wp_mux) g d.
        beal_wp_mux_noise D N (beal_wp_mux_scale P g d) =
        beal_wp_mux_noise D N P) /\
   (!A J D (N:num) (P:beal_wp_mux) g d.
        beal_wp_mux_assign A J D N (beal_wp_mux_scale P g d) =
        beal_wp_mux_assign A J D N P) /\
   (!(k:K ring) J (N:num) (P:beal_wp_mux) g d.
        beal_wp_mux_carrier k J N (beal_wp_mux_scale P g d) =
        beal_wp_mux_carrier k J N P) /\
   (!(k:K ring) (ka:A ring) J D (N:num) (P:beal_wp_mux) g d.
        beal_wp_mux_coefficient k ka J D N (beal_wp_mux_scale P g d) =
        beal_wp_mux_coefficient k ka J D N P) /\
   (!A J D (N:num) (P:beal_wp_mux) g d.
        beal_wp_mux_rig_env A J D N (beal_wp_mux_scale P g d) =
        beal_wp_mux_rig_env A J D N P)`,
  REWRITE_TAC[FUN_EQ_THM; beal_wp_mux_sector; beal_wp_mux_piece;
              beal_wp_mux_term; beal_wp_mux_noise; beal_wp_mux_assign;
              beal_wp_mux_carrier; beal_wp_mux_coefficient;
              beal_wp_mux_rig_env; BEAL_WP_MUX_WIN_SCALE;
              BEAL_WP_MUX_PAGE_SCALE]);;

let BEAL_WP_MUX_HEIGHT_SCALE = prove
 (`!g h tt. beal_wp_mux_height (g * h) tt = g * beal_wp_mux_height h tt`,
  REWRITE_TAC[beal_wp_mux_height] THEN REAL_ARITH_TAC);;

let BEAL_WP_MUX_FLOOR_SCORE_SCALE = prove
 (`!(P:beal_wp_mux) g d h tt i.
        &0 < d
        ==> beal_wp_mux_floor_score (beal_wp_mux_scale P g d) (g * h) tt i =
            (g * d) * beal_wp_mux_floor_score P h tt i`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_wp_mux_floor_score; BEAL_WP_MUX_BASE_SCALE;
               BEAL_BAND_LO_SCALE; BEAL_WP_MUX_HEIGHT_SCALE] THEN
  REAL_ARITH_TAC);;

let BEAL_WP_MUX_COEFF_SCORE_SCALE = prove
 (`!(P:beal_wp_mux) g d h tt i (j:num).
        &0 < d
        ==> beal_wp_mux_coeff_score (beal_wp_mux_scale P g d) (g * h) tt i j =
            (g * d) * beal_wp_mux_coeff_score P h tt i j`,
  ASM_SMT_TAC[beal_wp_mux_coeff_score; BEAL_WP_MUX_BASE_SCALE; BEAL_SENS_BAND_AT_SCALE;
    BEAL_BAND_LO_SCALE; BEAL_SENS_RATIO_SCALE]);;

let BEAL_WP_MUX_SCORE_SCALE = prove
 (`!(P:beal_wp_mux) g d h tt de be i t.
        &0 < d
        ==> beal_wp_mux_score (beal_wp_mux_scale P g d) (g * h) tt
              (\s. (g * d) * de s) (\s (j:num). (g * d) * be s j) i t =
            (g * d) * beal_wp_mux_score P h tt de be i t`,
  ASM_SMT_TAC[beal_wp_mux_score; BEAL_WP_MUX_FLOOR_SCORE_SCALE;
    BEAL_WP_MUX_COEFF_SCORE_SCALE]);;

let BEAL_WP_MUX_LEVEL_SCALE = prove
 (`!(N:num) (P:beal_wp_mux) g d h tt u.
        beal_wp_mux_level N (beal_wp_mux_scale P g d) (g * h) tt u =
        g * beal_wp_mux_level N P h tt u`,
  ASM_SMT_TAC[beal_wp_mux_level; BEAL_WP_MUX_WIN_SCALE; BEAL_WP_MUX_START_SCALE;
    BEAL_WP_MUX_TOP_SCALE]);;

let BEAL_WP_MUX_RIG_TAP_SCALE = prove
 (`!(k:K ring) A J D (N:num) P g d h tt live b.
        beal_wp_mux k A J D N P /\ FINITE J /\ FINITE D
        ==> beal_wp_mux_rig_tap A J D N (beal_wp_mux_scale P g d) (g * h) tt
                                live b =
            beal_wp_tap_list_scale g (beal_wp_mux_rig_tap A J D N P h tt live b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_rig_tap; BEAL_WP_MUX_SCALE_INVARIANTS;
              BEAL_WP_MUX_TAP_SCALE; BEAL_WP_MUX_OFF_SCALE;
              BEAL_WP_MUX_LEVEL_SCALE] THEN
  ABBREV_TAC `XA = beal_wp_mux_assign A J D N (P:beal_wp_mux) b` THEN
  ABBREV_TAC `NO = beal_wp_mux_noise D N (P:beal_wp_mux)` THEN
  ABBREV_TAC `X = beal_cone_env_carrier A` THEN
  SUBGOAL_THEN `FINITE (NO:idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "NO" THEN ASM_SIMP_TAC[BEAL_WP_MUX_NOISE_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN J
        ==> beal_wp_multiset
             (if live then beal_wp_mux_tap (P:beal_wp_mux) s
              else beal_wp_tap_list_zero)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_TAP_LIST_MULTISET; BEAL_WP_TAP_LIST_ZERO; BEAL_WP_MUX_TAP];
    ALL_TAC] THEN
  SIMP_TAC[BEAL_WP_TAP_LIST_SCALE_ADD; BEAL_WP_MUX_MULTISET_ASK;
           BEAL_WP_MUX_MULTISET_SUM; BEAL_WP_MUX_MULTISET_ADD;
           BEAL_WP_TAP_LIST_SCALE_ASK; REAL_MUL_RZERO] THEN
  AP_TERM_TAC THEN BINOP_TAC THENL
   [MP_TAC(ISPECL
   [`XA:idx->bool`; `g:real`; `J:idx->bool`;
    `\s. beal_wp_tap_list_pull XA (\x. ixapp J (ixfst x) s)
          (beal_wp_tap_list_raise X
            (if live then beal_wp_mux_tap (P:beal_wp_mux) s
             else beal_wp_tap_list_zero)
            (beal_wp_mux_off P s * h * tt))`]
   BEAL_WP_TAP_LIST_SCALE_SUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_TAP_LIST_PULL; BEAL_WP_MUX_MULTISET_RAISE];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC BEAL_WP_TAP_LIST_SUM_EQ THEN X_GEN_TAC `s:idx` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[BEAL_WP_TAP_LIST_SCALE_PULL; BEAL_WP_MUX_MULTISET_RAISE;
    BEAL_WP_TAP_LIST_SCALE_RAISE] THEN
  ASM_SMT_TAC[BEAL_WP_TAP_LIST_SCALE_ZERO];
    ASM_SIMP_TAC[BEAL_WP_TAP_LIST_SCALE_SUM; BEAL_WP_TAP_LIST_ASK;
      BEAL_WP_TAP_LIST_SCALE_ASK]]);;

(* An equation of tuples *)

let BEAL_WP_MUX_RIG_SCALE = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e g d h tt live b.
        beal_wp_mux k A J D N P /\ FINITE J /\ FINITE D
        ==> beal_wp_mux_rig k ka A J D N (beal_wp_mux_scale P g d) e (g * h) tt
                            live b =
            beal_pp_rig_scale (beal_wp_mux_rig k ka A J D N P e h tt live b) g`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PP_RIG_EXT; BEAL_PP_RIG_SCALE_CLAUSES; BEAL_WP_MUX_RIG_CLAUSES;
    BEAL_WP_MUX_SCALE_INVARIANTS; FUN_EQ_THM; BEAL_WP_MUX_HEIGHT_SCALE;
    BEAL_WP_MUX_RIG_TAP_SCALE] THEN
  ASM_SMT_TAC[BEAL_WP_TAP_LIST_VIEW_SCALE; BEAL_WP_TAP_LIST_MULTISET;
    BEAL_WP_MUX_RIG_TAP]);;

(* ------------------------------------------------------------------------- *)
(* Growth.                                                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_MUX_TENDS_LOG_CARD = prove
 (`!A J D (N:num) (P:beal_wp_mux).
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> ((\b. lib_rlog(&(CARD(beal_wp_mux_assign A J D N P b))) / b)
             ---> &0) at_posinfinity`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `NO = beal_wp_mux_noise D N (P:beal_wp_mux)` THEN
  ABBREV_TAC `X = beal_cone_env_carrier A` THEN
  SUBGOAL_THEN `FINITE (NO:idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "NO" THEN ASM_SIMP_TAC[BEAL_WP_MUX_NOISE_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. lib_rlog(&(CARD(beal_wp_mux_assign A J D N (P:beal_wp_mux) b))) / b =
        (&(CARD(J:idx->bool)) * lib_rlog(&(CARD(X:idx->bool)))) / b +
        &(CARD(NO:idx->bool)) * (lib_rlog(&(CARD(beal_bose_seed b))) / b)`
   (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `b:real` THEN ASM_SIMP_TAC[beal_wp_mux_assign; TR_BASIC_CARD_IXPROD;
      TR_BASIC_FINITE_IXPI; TR_BASIC_CARD_IXPI; BEAL_BOSE_SEED_FINITE; NPRODUCT_CONST] THEN
    ASM_SMT_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_POW; REAL_POW_EQ_0; CARD_EQ_0;
      BEAL_BOSE_SEED_FINITE; BEAL_BOSE_SEED_NONEMPTY; LIB_RLOG_MUL; LIB_RLOG_POW;
      real_div];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `&0 = &0 + &(CARD(NO:idx->bool)) * &0`] THEN
  MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[REALLIM_LMUL; BEAL_BOSE_SEED_TENDS_LOG_CARD]] THEN
  ABBREV_TAC `c = &(CARD(J:idx->bool)) * lib_rlog(&(CARD(X:idx->bool)))` THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `abs c / e + &1` THEN ASM_SMT_TAC[REAL_LE_DIV; REAL_ABS_DIV;
    REAL_LT_LDIV_EQ]);;

let BEAL_WP_MUX_HEIGHT_POS = prove
 (`!h tt. &0 < h /\ &0 < tt ==> &0 < beal_wp_mux_height h tt`,
  SIMP_TAC[beal_wp_mux_height; REAL_LT_MUL; REAL_POW_LT]);;

let BEAL_WP_MUX_FLOOR_SCORE_POS = prove
 (`!(P:beal_wp_mux) h tt i.
        &0 < h /\ &0 < tt ==> &0 < beal_wp_mux_floor_score P h tt i`,
  SIMP_TAC[beal_wp_mux_floor_score; REAL_LT_MUL; BEAL_WP_MUX_HEIGHT_POS;
           BEAL_BAND_POS]);;

let BEAL_WP_MUX_TENDSTO_COEFF_SCORE = prove
 (`!(P:beal_wp_mux) h i (j:num).
        &0 < h
        ==> lib_tendsto (\tt. beal_wp_mux_coeff_score P h tt i j)
                        at_posinfinity at_posinfinity`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[lib_tendsto; EVENTUALLY_AT_POSINFINITY; beal_wp_mux_coeff_score] THEN
  X_GEN_TAC `p:real->bool` THEN
  DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN
  ABBREV_TAC `q = beal_band_lo (beal_sens_band_at (beal_wp_mux_base (P:beal_wp_mux) i) j) /
    (&1 - beal_sens_ratio (beal_wp_mux_base P i))` THEN
  EXISTS_TAC `c / (q * h)` THEN ASM_SMT_TAC[REAL_LT_MUL; real_ge; REAL_LE_LDIV_EQ;
    REAL_LT_DIV; BEAL_BAND_POS; BEAL_SENS_RATIO_LT]);;

(* A finite conjunction of eventual facts *)

let BEAL_WP_MUX_EVENTUALLY_FLOOR_SCORE_LT = prove
 (`!D (N:num) (P:beal_wp_mux) h de be.
        FINITE D /\ &0 < h
        ==> eventually
              (\tt. !i t. i IN D /\ t IN beal_wp_mux_term N P i
                          ==> beal_wp_mux_floor_score P h tt i <
                              beal_wp_mux_score P h tt de be i t)
              at_posinfinity`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC RH_PRICE_LIMIT_FORALL THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_PRICE_LIMIT_FORALL THEN
  REWRITE_TAC[BEAL_WP_MUX_TERM_FINITE] THEN X_GEN_TAC `t:idx` THEN
  DISCH_TAC THEN REWRITE_TAC[beal_wp_mux_score] THEN
  MP_TAC(ISPECL [`P:beal_wp_mux`; `h:real`; `i:idx`;
                 `@j:num. ixfst t = Ixn j`] BEAL_WP_MUX_TENDSTO_COEFF_SCORE) THEN
  ASM_REWRITE_TAC[lib_tendsto] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\y. (if ixsnd t = ixnone then (de:idx->real) i else &0) -
        (be:idx->num->real) i (@j. ixfst t = Ixn j) < y`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN
    EXISTS_TAC `(if ixsnd t = ixnone then (de:idx->real) i else &0) -
                (be:idx->num->real) i (@j. ixfst t = Ixn j) + &1` THEN
    REAL_ARITH_TAC;
    ASM_SMT_TAC[EVENTUALLY_MONO]]);;

type_invention_error := false;;
