(* ========================================================================= *)
(* The protocol of a sweep with noise: an alphabet of noise symbols with     *)
(* values in the integers, the environment of the independent noise letters  *)
(* and its product with the environment of the packet, the vectors of pure   *)
(* and noisy outputs, the readings (raw taps, basal taps, noisy taps), the   *)
(* specification of the noisy taps, tagging schemes and the requirements on  *)
(* them.                                                                     *)
(*                                                                           *)
(* The constants (prefix beal_cal_sweep_data; sd is the sweep datum, n the   *)
(* noise, t the tagging scheme, L the series).                               *)
(*   :beal_cal_sweep_data_noise      a noise: the pair (alpha,play) of       *)
(*                                   type (idx->bool)#(idx->K); validity     *)
(*                                   beal_cal_sweep_data_is_noise k n        *)
(*   beal_cal_sweep_data_noise_alpha n, beal_cal_sweep_data_noise_play n     *)
(*                                   its components                          *)
(*   beal_cal_sweep_data_noise q A sd n          the noise environment       *)
(*   beal_cal_sweep_data_assign q A sd n         the assignments             *)
(*   beal_cal_sweep_data_context q A sd n        the context                 *)
(*   beal_cal_sweep_data_output k q A sd i x a   the pure outputs            *)
(*   beal_cal_sweep_data_noise_vec q A n i z a   the noise vector            *)
(*   beal_cal_sweep_data_mix k q A sd n i y a    the noisy outputs           *)
(*   beal_cal_sweep_data_raw L k q A sd          the raw taps                *)
(*   beal_cal_sweep_data_basal L A sd            the basal tap               *)
(*   beal_cal_sweep_data_noise_tap L q A sd n d  the tap on the noise        *)
(*   beal_cal_sweep_data_joint_basal L q A sd n  the joint basal tap         *)
(*   beal_cal_sweep_data_noisy L k q A sd n      the noisy taps              *)
(*   beal_cal_sweep_data_noise_bound L k q A sd n c e                        *)
(*                                   the specification of the noisy taps     *)
(*   :beal_cal_sweep_data_tags       a tagging scheme: the triple            *)
(*                                   (markers,N,probe); validity             *)
(*                                   beal_cal_sweep_data_tags L k A J sd t   *)
(*   beal_cal_sweep_data_tags_markers t, beal_cal_sweep_data_tags_n t,       *)
(*   beal_cal_sweep_data_tags_probe t                                        *)
(*                                   its components                          *)
(*   beal_cal_sweep_data_atom_tap L sd n         the tap on a noise letter   *)
(*   beal_cal_sweep_data_tags_single L k J sd n t H a                        *)
(*                                   the tags on a noise letter              *)
(*   beal_cal_sweep_data_tags_valid L k q A J sd n t H                       *)
(*                                   the requirements on a tagging scheme    *)
(* The name beal_cal_sweep_data_noise is used twice: the type abbreviation   *)
(* is the type of a noise (the validity of a noise is                        *)
(* beal_cal_sweep_data_is_noise, as beal_packet_is_leaf), the constant       *)
(* beal_cal_sweep_data_noise is the environment.                             *)
(*                                                                           *)
(* Encoding (that of Beal/beal_calibration_sweep_definitions.ml,             *)
(* Beal/beal_calibration_sweep_setup.ml and Beal/beal_packet.ml).            *)
(* - The field: the file is for every number field, k:K ring over the type   *)
(*   variable K, with the integers O = ring_of_integers k. The series        *)
(*   L:beal_series is arbitrary (type variables A of the laboratories, I of  *)
(*   the index).                                                             *)
(* - A noise is the pair n = (alpha,play) with alpha a finite nonempty set   *)
(*   of idx and play:idx->K an integer on alpha (not normalized).            *)
(* - The noise letters are indexed by the set ixprod (ixnums q) A; the       *)
(*   index (i,a) is ixpair (Ixn i) a. A noise assignment is a code z in      *)
(*   ixpi (ixprod (ixnums q) A) (\p. alpha), the carrier of the noise        *)
(*   environment beal_cone_env_pi (ixprod (ixnums q) A)                      *)
(*   (\p. beal_cone_env_atom mid alpha); its letter at (i,a) is              *)
(*   ixapp (ixprod (ixnums q) A) z (ixpair (Ixn i) a).                       *)
(*   beal_cal_sweep_data_assign is ixprod of the two carriers (of the        *)
(*   packet environment and of the noise environment), with ixfst y,         *)
(*   ixsnd y the components of y; the context is beal_cone_env_prod. The     *)
(*   carriers are given by BEAL_CAL_SWEEP_DATA_NOISE_CARRIER,                *)
(*   _CONTEXT_CARRIER (FINITE A).                                            *)
(* - The indices are (i:num) with i < q, and a IN A; vectors of integers     *)
(*   over A are functions idx->K; the product of a matrix M and a vector v,  *)
(*   at a, is rmatrix_apply O A A M v a (for a IN A it is ring_sum O A       *)
(*   (\b. ring_mul O (M a b) (v b)) by RMATRIX_APPLY_COMPONENT). In          *)
(*   beal_cal_sweep_data_raw the product of B = beal_cal_sweep_data_mat_b sd *)
(*   and the output, at a, is then beal_packet_row k q A P (B a) i x (P the  *)
(*   packet) after unfolding beal_cal_sweep_data_output and beal_packet_row. *)
(*   The sum in beal_cal_sweep_data_mix is ring_add O.                       *)
(* - Readings: the readings of the file are readings of L on the constant    *)
(*   families (\z. E) of the packet environment, of the noise environment,   *)
(*   of the context and of the atom environment. A sup over A and over the   *)
(*   i < q is beal_pc_read_fsup L (\z. E) over A and {i | i < q}; the full   *)
(*   tap at depth d is beal_pc_read_tap L (\z. E) (beal_cone_up d)           *)
(*   (\z x. x); a tap on a combination of outputs is beal_pc_read_tap_mod L  *)
(*   k E c d 0 f; the reading of a residue probe P is beal_pc_probe_read L   *)
(*   mid (\z. ring_additive_group (beal_stap_mod_ring k N)) (\z. E) P f      *)
(*   with f = \z x. beal_stap_mod_map k N (play n x).                        *)
(* - A residue probe is a probe P with beal_pc_probe L mid                   *)
(*   (\z. ring_additive_group (beal_stap_mod_ring k N)) P                    *)
(*   (Beal/beal_probe_calculus_residue.ml); with it go                       *)
(*   beal_pc_world_has_residue k N W, beal_pc_probe_focus L mid .. P all     *)
(*   (vec 0), beal_pc_probe_scalar_stable L mid k N P and the order          *)
(*   beal_pc_probe_le P Q. Here mid and all are beal_angle_mid and           *)
(*   beal_angle_all of the angle of the packet.                              *)
(* - beal_cal_sweep_data_noise_bound and beal_cal_sweep_data_tags_valid are  *)
(*   conjunctions (of two and of six propositions), with one theorem for     *)
(*   each conjunct, of the form: predicate ==> the conjunct                  *)
(*   (BEAL_CAL_SWEEP_DATA_NOISE_BOUND_TAPS, _NOISE_BOUND_BOUND;              *)
(*   BEAL_CAL_SWEEP_DATA_TAGS_VALID_MARKERS, _TAGS_VALID_SUPPLY,             *)
(*   _TAGS_VALID_JOINT, _TAGS_VALID_DEFECT, _TAGS_VALID_CEIL,                *)
(*   _TAGS_VALID_STABLE). A tagging scheme is the triple                     *)
(*   t = (markers,N,probe) with the validity predicate                       *)
(*   beal_cal_sweep_data_tags L k A J sd t (markers is a reading on the      *)
(*   packet environment, N is not 0, probe j d is a residue probe for        *)
(*   j IN J and every d).                                                    *)
(* - Asymptotic values are sequences: the constant e is \z. e; an equation   *)
(*   of costs is beal_asym_eq (FST L), an inequality beal_asym_le (FST L);   *)
(*   the bounds of readings are beal_pc_read_bound L (\z. E) R S (\z. e);    *)
(*   the sum of costs in BEAL_CAL_SWEEP_DATA_TAGS_VALID_JOINT is the         *)
(*   pointwise sum of the sequences.                                         *)
(* - In BEAL_CAL_SWEEP_DATA_NOISE_BOUND_TAPS and _TAGS_VALID_SUPPLY the      *)
(*   world W and the value range over all worlds and values; the hypothesis  *)
(*   beal_pc_world_sees gives the validity of the world and the typing of    *)
(*   the value, because beal_cal_sweep_data_noisy is normalized by its       *)
(*   definition (a finite sup) and the markers are a reading wherever a      *)
(*   tagging scheme is valid (beal_cal_sweep_data_tags).                     *)
(* - BEAL_CAL_SWEEP_DATA_NOISE_TYPED and _CONTEXT_TYPED need FINITE A only:  *)
(*   the environments are defined for every datum and noise.                 *)
(* The theorems: the components of an explicit noise                         *)
(* (BEAL_CAL_SWEEP_DATA_NOISE_CLAUSES), the components and the validity of   *)
(* an explicit tagging scheme (_TAGS_CLAUSES, _TAGS_TUPLE) and the parts of  *)
(* the validity (_NOISE_FIN, _NOISE_NE, _NOISE_PLAY_INTEGER, _TAGS_MARKERS,  *)
(* _TAGS_NE, _TAGS_PROBE); the carriers of the two environments, finite and  *)
(* nonempty (_NOISE_CARRIER, _CONTEXT_CARRIER, _NOISE_FINITE,                *)
(* _CONTEXT_FINITE), and their typing (_NOISE_TYPED, _CONTEXT_TYPED); the    *)
(* typing of the operations (_OUTPUT, _NOISE_VEC, _MIX: integers; _RAW,      *)
(* _BASAL, _NOISE_TAP, _JOINT_BASAL, _NOISY, _ATOM_TAP, _TAGS_SINGLE:        *)
(* readings); the conjuncts of beal_cal_sweep_data_noise_bound and           *)
(* beal_cal_sweep_data_tags_valid.                                           *)
(* Inputs: Beal/beal_calibration_sweep_setup.ml (labels, depth, band, the    *)
(* bills; through it the sweep data and the packet),                         *)
(* Beal/beal_probe_calculus_residue.ml (beal_pc_world_has_residue,           *)
(* beal_pc_probe_scalar_stable; through it the sector taps, the residue      *)
(* rings on codes and the laws of the probe calculus).                       *)
(* Arithmetic priority: real. Natural-number binders (q, i, N) annotated.    *)
(* ========================================================================= *)
(* Pruned for this repository: 55 of the 56 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_sweep_setup.ml";;
needs "Beal/beal_probe_calculus_residue.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A noise: an alphabet of noise symbols; the pair (alpha,play).             *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_cal_sweep_data_noise",`:(idx->bool)#(idx->K)`);;

let beal_cal_sweep_data_noise_alpha = new_definition
 `beal_cal_sweep_data_noise_alpha (n:beal_cal_sweep_data_noise) = FST n`;;

let beal_cal_sweep_data_noise_play = new_definition
 `beal_cal_sweep_data_noise_play (n:beal_cal_sweep_data_noise) = SND n`;;

(* A valid noise: alpha is finite and not empty, play is an integer on alpha *)
let beal_cal_sweep_data_is_noise = new_definition
 `beal_cal_sweep_data_is_noise (k:K ring) (n:beal_cal_sweep_data_noise) <=>
    FINITE (beal_cal_sweep_data_noise_alpha n) /\
    ~(beal_cal_sweep_data_noise_alpha n = {}) /\
    (!z. z IN beal_cal_sweep_data_noise_alpha n
         ==> beal_cal_sweep_data_noise_play n z IN
             ring_carrier (ring_of_integers k))`;;

(* The components of an explicit noise *)
let BEAL_CAL_SWEEP_DATA_NOISE_CLAUSES = prove
 (`!(al:idx->bool) (pl:idx->K).
        beal_cal_sweep_data_noise_alpha (al,pl) = al /\
        beal_cal_sweep_data_noise_play (al,pl) = pl`,
  REWRITE_TAC[beal_cal_sweep_data_noise_alpha;
              beal_cal_sweep_data_noise_play]);;

let BEAL_CAL_SWEEP_DATA_NOISE_FIN = prove
 (`!(k:K ring) n.
        beal_cal_sweep_data_is_noise k n
        ==> FINITE (beal_cal_sweep_data_noise_alpha n)`,
  SIMP_TAC[beal_cal_sweep_data_is_noise]);;

let BEAL_CAL_SWEEP_DATA_NOISE_NE = prove
 (`!(k:K ring) n.
        beal_cal_sweep_data_is_noise k n
        ==> ~(beal_cal_sweep_data_noise_alpha n = {})`,
  SIMP_TAC[beal_cal_sweep_data_is_noise]);;

(* The values of play on alpha are integers of K *)
let BEAL_CAL_SWEEP_DATA_NOISE_PLAY_INTEGER = prove
 (`!(k:K ring) n z.
        beal_cal_sweep_data_is_noise k n /\
        z IN beal_cal_sweep_data_noise_alpha n
        ==> beal_cal_sweep_data_noise_play n z IN
            ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_cal_sweep_data_is_noise]);;

(* ------------------------------------------------------------------------- *)
(* The environments of a sweep with noise.                                   *)
(* ------------------------------------------------------------------------- *)

(* The noise environment: independent noise on every coordinate *)
let beal_cal_sweep_data_noise = new_definition
 `beal_cal_sweep_data_noise (q:num) (A:idx->bool) (sd:beal_cal_sweep_data)
                            (n:beal_cal_sweep_data_noise) =
    beal_cone_env_pi (ixprod (ixnums q) A)
      (\p:idx. beal_cone_env_atom
                 (beal_angle_mid (beal_packet_angle (beal_cal_sweep_data_p sd)))
                 (beal_cal_sweep_data_noise_alpha n))`;;

(* The assignments: pairs of a packet assignment and a noise assignment *)
let beal_cal_sweep_data_assign = new_definition
 `beal_cal_sweep_data_assign (q:num) (A:idx->bool) (sd:beal_cal_sweep_data)
                             (n:beal_cal_sweep_data_noise) =
    ixprod (beal_packet_assign A (beal_cal_sweep_data_p sd))
           (ixpi (ixprod (ixnums q) A)
                 (\p:idx. beal_cal_sweep_data_noise_alpha n))`;;

(* The context: the product of the packet and the noise environment *)
let beal_cal_sweep_data_context = new_definition
 `beal_cal_sweep_data_context (q:num) (A:idx->bool) (sd:beal_cal_sweep_data)
                              (n:beal_cal_sweep_data_noise) =
    beal_cone_env_prod
      (beal_packet_env A (beal_cal_sweep_data_p sd))
      (beal_cal_sweep_data_noise q A sd n)`;;

(* The carrier of the noise environment *)
let BEAL_CAL_SWEEP_DATA_NOISE_CARRIER = prove
 (`!(q:num) A (sd:beal_cal_sweep_data) n.
        FINITE A
        ==> beal_cone_env_carrier (beal_cal_sweep_data_noise q A sd n) =
            ixpi (ixprod (ixnums q) A)
                 (\p:idx. beal_cal_sweep_data_noise_alpha n)`,
  SIMP_TAC[beal_cal_sweep_data_noise; BEAL_CONE_ENV_PI;
           TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS;
           BEAL_CONE_ENV_ATOM]);;

(* The carrier of the context is the set of the assignments *)
let BEAL_CAL_SWEEP_DATA_CONTEXT_CARRIER = prove
 (`!(q:num) A (sd:beal_cal_sweep_data) n.
        FINITE A
        ==> beal_cone_env_carrier (beal_cal_sweep_data_context q A sd n) =
            beal_cal_sweep_data_assign q A sd n`,
  SIMP_TAC[beal_cal_sweep_data_context; beal_cal_sweep_data_assign;
           BEAL_CONE_ENV_PROD; BEAL_PACKET_ENV_CARRIER;
           BEAL_CAL_SWEEP_DATA_NOISE_CARRIER]);;

(* The carrier of the noise environment is finite and not empty *)
let BEAL_CAL_SWEEP_DATA_NOISE_FINITE = prove
 (`!(k:K ring) (q:num) A (sd:beal_cal_sweep_data) n.
        FINITE A /\ beal_cal_sweep_data_is_noise k n
        ==> FINITE (beal_cone_env_carrier
                      (beal_cal_sweep_data_noise q A sd n)) /\
            ~(beal_cone_env_carrier
                (beal_cal_sweep_data_noise q A sd n) = {})`,
  ASM_SMT_TAC[beal_cal_sweep_data_is_noise; BEAL_CAL_SWEEP_DATA_NOISE_CARRIER;
    TR_BASIC_FINITE_IXPI; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS;
    TR_BASIC_IXPI_EQ_EMPTY]);;

(* The carrier of the context is finite and not empty *)
let BEAL_CAL_SWEEP_DATA_CONTEXT_FINITE = prove
 (`!(k:K ring) (q:num) A J (sd:beal_cal_sweep_data) n.
        FINITE A /\ beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n
        ==> FINITE (beal_cone_env_carrier
                      (beal_cal_sweep_data_context q A sd n)) /\
            ~(beal_cone_env_carrier
                (beal_cal_sweep_data_context q A sd n) = {})`,
  ASM_SMT_TAC[BEAL_CAL_SWEEP_DATA_NOISE_FINITE; BEAL_PACKET_ENV_FINITE;
    BEAL_CAL_SWEEP_DATA_PACKET; beal_cal_sweep_data_context; BEAL_CONE_ENV_PROD;
    TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY]);;

(* ------------------------------------------------------------------------- *)
(* Outputs, noise vectors and noisy outputs.                                 *)
(* ------------------------------------------------------------------------- *)

(* The vector of pure outputs *)
let beal_cal_sweep_data_output = new_definition
 `beal_cal_sweep_data_output (k:K ring) (q:num) (A:idx->bool)
                             (sd:beal_cal_sweep_data) (i:num) (x:idx)
                             (a:idx) =
    beal_packet_out k q A (beal_cal_sweep_data_p sd) a i x`;;

(* The noise vector: play of the letter at (i,a) of the noise assignment z *)
let beal_cal_sweep_data_noise_vec = new_definition
 `beal_cal_sweep_data_noise_vec (q:num) (A:idx->bool)
                                (n:beal_cal_sweep_data_noise) (i:num)
                                (z:idx) (a:idx) =
    beal_cal_sweep_data_noise_play n
      (ixapp (ixprod (ixnums q) A) z (ixpair (Ixn i) a))`;;

(* The vector of noisy outputs *)
let beal_cal_sweep_data_mix = new_definition
 `beal_cal_sweep_data_mix (k:K ring) (q:num) (A:idx->bool)
                          (sd:beal_cal_sweep_data)
                          (n:beal_cal_sweep_data_noise) (i:num) (y:idx)
                          (a:idx) =
    ring_add (ring_of_integers k)
      (beal_cal_sweep_data_output k q A sd i (ixfst y) a)
      (beal_cal_sweep_data_noise_vec q A n i (ixsnd y) a)`;;

(* The type of output: an integer of K, for all arguments *)
let BEAL_CAL_SWEEP_DATA_OUTPUT = prove
 (`!(k:K ring) q A sd i x a.
        beal_cal_sweep_data_output k q A sd i x a IN
        ring_carrier (ring_of_integers k)`,
  REWRITE_TAC[beal_cal_sweep_data_output; BEAL_PACKET_OUT]);;

(* The type of the noise vector: an integer of K *)
let BEAL_CAL_SWEEP_DATA_NOISE_VEC = prove
 (`!(k:K ring) (q:num) A n (i:num) z a.
        FINITE A /\ beal_cal_sweep_data_is_noise k n /\ i < q /\ a IN A /\
        z IN ixpi (ixprod (ixnums q) A)
                  (\p:idx. beal_cal_sweep_data_noise_alpha n)
        ==> beal_cal_sweep_data_noise_vec q A n i z a IN
            ring_carrier (ring_of_integers k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_sweep_data_noise_vec] THEN
  MATCH_MP_TAC BEAL_CAL_SWEEP_DATA_NOISE_PLAY_INTEGER THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_BASIC_IXAPP_IN_IXPI THEN ASM_SMT_TAC[TR_BASIC_FINITE_IXPROD;
    TR_BASIC_FINITE_IXNUMS; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IN_IXNUMS]);;

(* The type of mix: an integer of K *)
let BEAL_CAL_SWEEP_DATA_MIX = prove
 (`!(k:K ring) (q:num) A sd n (i:num) y a.
        FINITE A /\ beal_cal_sweep_data_is_noise k n /\ i < q /\ a IN A /\
        y IN beal_cal_sweep_data_assign q A sd n
        ==> beal_cal_sweep_data_mix k q A sd n i y a IN
            ring_carrier (ring_of_integers k)`,
  ASM_SMT_TAC[beal_cal_sweep_data_mix; RING_ADD; BEAL_CAL_SWEEP_DATA_OUTPUT;
    BEAL_CAL_SWEEP_DATA_NOISE_VEC; TR_BASIC_IXPROD_FST_SND;
    beal_cal_sweep_data_assign]);;

let BEAL_CAL_SWEEP_DATA_NOISE_TYPED = prove
 (`!(q:num) A (sd:beal_cal_sweep_data) (n:beal_cal_sweep_data_noise)
    (f:idx->Y).
        FINITE A
        ==> beal_cone_env_typed (beal_cal_sweep_data_noise q A sd n)
              (beal_angle_mid (beal_packet_angle (beal_cal_sweep_data_p sd)))
              f`,
  ASM_SMT_TAC[beal_cone_env_typed; beal_cal_sweep_data_noise; BEAL_CONE_ENV_PI;
    TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS; BEAL_CONE_ENV_ATOM;
    BEAL_CONE_SECTOR_LE_REFL; TR_BASIC_IXPI_EXT]);;

let BEAL_CAL_SWEEP_DATA_CONTEXT_TYPED = prove
 (`!(q:num) A (sd:beal_cal_sweep_data) (n:beal_cal_sweep_data_noise)
    (f:idx->Y).
        FINITE A
        ==> beal_cone_env_typed (beal_cal_sweep_data_context q A sd n)
              (beal_angle_all (beal_packet_angle (beal_cal_sweep_data_p sd)))
              f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cone_env_typed; beal_cal_sweep_data_context;
              BEAL_CONE_ENVIRONMENT_PROD_REL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`A:idx->bool`; `beal_cal_sweep_data_p (sd:beal_cal_sweep_data)`;
    `\x:idx. x`] BEAL_PACKET_TYPED) THEN
  ASM_SMT_TAC[BEAL_CONE_ENV_TYPED_MONO; BEAL_CAL_SWEEP_DATA_NOISE_TYPED;
    BEAL_ANGLE_MID_LE; beal_cone_env_typed; TR_BASIC_IXPROD_FST_SND]);;

(* ------------------------------------------------------------------------- *)
(* The readings of a sweep: readings of the series L on the constant         *)
(* families of the packet environment, of the noise environment and of the   *)
(* context.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* The raw taps: taps on combinations of pure outputs, at the originally     *)
(* requested depths                                                          *)
let beal_cal_sweep_data_raw = new_definition
 `beal_cal_sweep_data_raw (L:beal_series) (k:K ring) (q:num) (A:idx->bool)
                          (sd:beal_cal_sweep_data) =
    beal_pc_read_fsup L
      (\z:I. beal_packet_env A (beal_cal_sweep_data_p sd)) A
      (\a. beal_pc_read_fsup L
             (\z:I. beal_packet_env A (beal_cal_sweep_data_p sd))
             {i:num | i < q}
             (\i. beal_pc_read_tap_mod L k
                    (beal_packet_env A (beal_cal_sweep_data_p sd))
                    (beal_angle_cut
                       (beal_packet_angle (beal_cal_sweep_data_p sd)))
                    (beal_cal_sweep_data_h sd a) 0
                    (\x. rmatrix_apply (ring_of_integers k) A A
                           (beal_cal_sweep_data_mat_b sd)
                           (beal_cal_sweep_data_output k q A sd i x) a)))`;;

(* The basal tap: full tap on packet letters, at base depth *)
let beal_cal_sweep_data_basal = new_definition
 `beal_cal_sweep_data_basal (L:beal_series) (A:idx->bool)
                            (sd:beal_cal_sweep_data) =
    beal_pc_read_tap L
      (\z:I. beal_packet_env A (beal_cal_sweep_data_p sd))
      (beal_cone_up (beal_cal_sweep_data_base sd))
      (\(z:I) (x:idx). x)`;;

(* The noise tap: full tap on noise letters *)
let beal_cal_sweep_data_noise_tap = new_definition
 `beal_cal_sweep_data_noise_tap (L:beal_series) (q:num) (A:idx->bool)
                                (sd:beal_cal_sweep_data)
                                (n:beal_cal_sweep_data_noise) (d:real) =
    beal_pc_read_tap L (\z:I. beal_cal_sweep_data_noise q A sd n)
      (beal_cone_up d) (\(z:I) (x:idx). x)`;;

(* The joint basal tap: full tap on all letters, at base depth *)
let beal_cal_sweep_data_joint_basal = new_definition
 `beal_cal_sweep_data_joint_basal (L:beal_series) (q:num) (A:idx->bool)
                                  (sd:beal_cal_sweep_data)
                                  (n:beal_cal_sweep_data_noise) =
    beal_pc_read_tap L (\z:I. beal_cal_sweep_data_context q A sd n)
      (beal_cone_up (beal_cal_sweep_data_base sd)) (\(z:I) (x:idx). x)`;;

(* The noisy taps: taps on combinations of noisy outputs, at clipped depths *)
let beal_cal_sweep_data_noisy = new_definition
 `beal_cal_sweep_data_noisy (L:beal_series) (k:K ring) (q:num)
                            (A:idx->bool) (sd:beal_cal_sweep_data)
                            (n:beal_cal_sweep_data_noise) =
    beal_pc_read_fsup L
      (\z:I. beal_cal_sweep_data_context q A sd n) {i:num | i < q}
      (\i. beal_pc_read_fsup L
             (\z:I. beal_cal_sweep_data_context q A sd n) A
             (\a. beal_pc_read_tap_mod L k
                    (beal_cal_sweep_data_context q A sd n)
                    (beal_angle_cut
                       (beal_packet_angle (beal_cal_sweep_data_p sd)))
                    (beal_cal_sweep_data_depth sd a) 0
                    (\y. rmatrix_apply (ring_of_integers k) A A
                           (beal_cal_sweep_data_mat_b sd)
                           (beal_cal_sweep_data_mix k q A sd n i y) a)))`;;

(* The specification and the cost of the noisy taps (the conjunction of two  *)
(* propositions)                                                             *)
let beal_cal_sweep_data_noise_bound = new_definition
 `beal_cal_sweep_data_noise_bound (L:beal_series) (k:K ring) (q:num)
                                  (A:idx->bool) (sd:beal_cal_sweep_data)
                                  (n:beal_cal_sweep_data_noise)
                                  (c:real) (e:real) <=>
    (!W y (i:num) a.
        beal_pc_world_sees W (beal_cal_sweep_data_noisy L k q A sd n) y /\
        i < q /\ a IN A
        ==> beal_pc_world_has_tap_mod L k W
              (beal_angle_cut (beal_packet_angle (beal_cal_sweep_data_p sd)))
              (beal_cal_sweep_data_depth sd a) 0
              (\z om. rmatrix_apply (ring_of_integers k) A A
                        (beal_cal_sweep_data_mat_b sd)
                        (beal_cal_sweep_data_mix k q A sd n i (y z om)) a)) /\
    beal_pc_read_bound L (\z. beal_cal_sweep_data_context q A sd n)
      (beal_cal_sweep_data_noisy L k q A sd n)
      (beal_cal_sweep_data_joint_basal L q A sd n)
      (\z. beal_cal_sweep_data_entropy k q A sd c e)`;;

let BEAL_CAL_SWEEP_DATA_NOISE_BOUND_TAPS = prove
 (`!(L:beal_series) (k:K ring) q A sd n c e W y (i:num) a.
        beal_cal_sweep_data_noise_bound L k q A sd n c e /\
        beal_pc_world_sees W (beal_cal_sweep_data_noisy L k q A sd n) y /\
        i < q /\ a IN A
        ==> beal_pc_world_has_tap_mod L k W
              (beal_angle_cut (beal_packet_angle (beal_cal_sweep_data_p sd)))
              (beal_cal_sweep_data_depth sd a) 0
              (\z om. rmatrix_apply (ring_of_integers k) A A
                        (beal_cal_sweep_data_mat_b sd)
                        (beal_cal_sweep_data_mix k q A sd n i (y z om)) a)`,
  ASM_SMT_TAC[beal_cal_sweep_data_noise_bound]);;

let BEAL_CAL_SWEEP_DATA_NOISE_BOUND_BOUND = prove
 (`!(L:beal_series) (k:K ring) q A sd n c e.
        beal_cal_sweep_data_noise_bound L k q A sd n c e
        ==> beal_pc_read_bound L (\z. beal_cal_sweep_data_context q A sd n)
              (beal_cal_sweep_data_noisy L k q A sd n)
              (beal_cal_sweep_data_joint_basal L q A sd n)
              (\z. beal_cal_sweep_data_entropy k q A sd c e)`,
  SIMP_TAC[beal_cal_sweep_data_noise_bound]);;

(* ------------------------------------------------------------------------- *)
(* A tagging scheme; the triple (markers,N,probe).                           *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_cal_sweep_data_tags",
 `:beal_probe#num#(idx->real->beal_probe)`);;

let beal_cal_sweep_data_tags_markers = new_definition
 `beal_cal_sweep_data_tags_markers (t:beal_cal_sweep_data_tags) = FST t`;;

let beal_cal_sweep_data_tags_n = new_definition
 `beal_cal_sweep_data_tags_n (t:beal_cal_sweep_data_tags) = FST(SND t)`;;

let beal_cal_sweep_data_tags_probe = new_definition
 `beal_cal_sweep_data_tags_probe (t:beal_cal_sweep_data_tags) = SND(SND t)`;;

(* A valid tagging scheme: the conditions on markers, N and probe *)
let beal_cal_sweep_data_tags = new_definition
 `beal_cal_sweep_data_tags (L:beal_series) (k:K ring) (A:idx->bool)
                           (J:idx->bool) (sd:beal_cal_sweep_data)
                           (t:beal_cal_sweep_data_tags) <=>
    beal_pc_read L (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
                 (beal_cal_sweep_data_tags_markers t) /\
    ~(beal_cal_sweep_data_tags_n t = 0) /\
    (!j d. j IN J
           ==> beal_pc_probe L
                 (beal_angle_mid
                    (beal_packet_angle (beal_cal_sweep_data_p sd)))
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k (beal_cal_sweep_data_tags_n t)))
                 (beal_cal_sweep_data_tags_probe t j d))`;;

(* The components of an explicit tagging scheme *)
let BEAL_CAL_SWEEP_DATA_TAGS_CLAUSES = prove
 (`!(R:beal_probe) (N:num) (pr:idx->real->beal_probe).
        beal_cal_sweep_data_tags_markers (R,N,pr) = R /\
        beal_cal_sweep_data_tags_n (R,N,pr) = N /\
        beal_cal_sweep_data_tags_probe (R,N,pr) = pr`,
  REWRITE_TAC[beal_cal_sweep_data_tags_markers; beal_cal_sweep_data_tags_n;
              beal_cal_sweep_data_tags_probe]);;

(* The validity of an explicit tagging scheme *)
let BEAL_CAL_SWEEP_DATA_TAGS_TUPLE = prove
 (`!(L:beal_series) (k:K ring) A J sd R (N:num) pr.
        beal_cal_sweep_data_tags L k A J sd (R,N,pr) <=>
        beal_pc_read L (\z. beal_packet_env A (beal_cal_sweep_data_p sd)) R /\
        ~(N = 0) /\
        (!j d. j IN J
               ==> beal_pc_probe L
                     (beal_angle_mid
                        (beal_packet_angle (beal_cal_sweep_data_p sd)))
                     (\z. ring_additive_group (beal_stap_mod_ring k N))
                     (pr j d))`,
  REWRITE_TAC[beal_cal_sweep_data_tags; BEAL_CAL_SWEEP_DATA_TAGS_CLAUSES]);;

(* The markers are a reading on the packet environment *)
let BEAL_CAL_SWEEP_DATA_TAGS_MARKERS = prove
 (`!(L:beal_series) (k:K ring) A J sd t.
        beal_cal_sweep_data_tags L k A J sd t
        ==> beal_pc_read L (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
                         (beal_cal_sweep_data_tags_markers t)`,
  SIMP_TAC[beal_cal_sweep_data_tags]);;

(* N is not 0 *)
let BEAL_CAL_SWEEP_DATA_TAGS_NE = prove
 (`!(L:beal_series) (k:K ring) A J sd t.
        beal_cal_sweep_data_tags L k A J sd t
        ==> ~(beal_cal_sweep_data_tags_n t = 0)`,
  SIMP_TAC[beal_cal_sweep_data_tags]);;

(* The probes probe j d with j IN J are residue probes *)
let BEAL_CAL_SWEEP_DATA_TAGS_PROBE = prove
 (`!(L:beal_series) (k:K ring) A J sd t j d.
        beal_cal_sweep_data_tags L k A J sd t /\ j IN J
        ==> beal_pc_probe L
              (beal_angle_mid (beal_packet_angle (beal_cal_sweep_data_p sd)))
              (\z. ring_additive_group
                     (beal_stap_mod_ring k (beal_cal_sweep_data_tags_n t)))
              (beal_cal_sweep_data_tags_probe t j d)`,
  SIMP_TAC[beal_cal_sweep_data_tags]);;

(* The atom tap: single letter of noise observed at base depth (a reading    *)
(* on the atom environment)                                                  *)
let beal_cal_sweep_data_atom_tap = new_definition
 `beal_cal_sweep_data_atom_tap (L:beal_series) (sd:beal_cal_sweep_data)
                               (n:beal_cal_sweep_data_noise) =
    beal_pc_read_tap L
      (\z:I. beal_cone_env_atom
               (beal_angle_mid (beal_packet_angle (beal_cal_sweep_data_p sd)))
               (beal_cal_sweep_data_noise_alpha n))
      (beal_cone_up (beal_cal_sweep_data_base sd)) (\(z:I) (x:idx). x)`;;

(* All tags through depth H on a single letter *)
let beal_cal_sweep_data_tags_single = new_definition
 `beal_cal_sweep_data_tags_single (L:beal_series) (k:K ring) (J:idx->bool)
                                  (sd:beal_cal_sweep_data)
                                  (n:beal_cal_sweep_data_noise)
                                  (t:beal_cal_sweep_data_tags) (H:real)
                                  (a:idx) =
    beal_pc_read_fsup L
      (\z:I. beal_cone_env_atom
               (beal_angle_mid (beal_packet_angle (beal_cal_sweep_data_p sd)))
               (beal_cal_sweep_data_noise_alpha n))
      (beal_cal_sweep_data_labels J sd a)
      (\j. beal_pc_probe_read L
             (beal_angle_mid (beal_packet_angle (beal_cal_sweep_data_p sd)))
             (\z. ring_additive_group
                    (beal_stap_mod_ring k (beal_cal_sweep_data_tags_n t)))
             (\z. beal_cone_env_atom
                    (beal_angle_mid
                       (beal_packet_angle (beal_cal_sweep_data_p sd)))
                    (beal_cal_sweep_data_noise_alpha n))
             (beal_cal_sweep_data_tags_probe t j H)
             (\z x. beal_stap_mod_map k (beal_cal_sweep_data_tags_n t)
                      (beal_cal_sweep_data_noise_play n x)))`;;

(* The requirements on a tagging scheme (the conjunction of six              *)
(* propositions). Markers cost little over basal; markers supply tags on     *)
(* outputs, for labels active there; tags at full depth are jointly          *)
(* saturated on a fresh noise letter, known already at base depth; raising   *)
(* the depth of a tag to full costs at most the nominal capacity increment;  *)
(* scalar stability allows working with linear combinations.                 *)
let beal_cal_sweep_data_tags_valid = new_definition
 `beal_cal_sweep_data_tags_valid (L:beal_series) (k:K ring) (q:num)
                                 (A:idx->bool) (J:idx->bool)
                                 (sd:beal_cal_sweep_data)
                                 (n:beal_cal_sweep_data_noise)
                                 (t:beal_cal_sweep_data_tags) (H:real) <=>
    beal_pc_read_bound L (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
      (beal_cal_sweep_data_tags_markers t)
      (beal_cal_sweep_data_basal L A sd)
      (\z. beal_cal_sweep_data_marker_cost q A J sd) /\
    (!W x a j (d:real) (i:num).
        beal_pc_world_sees W (beal_cal_sweep_data_tags_markers t) x /\
        a IN A /\ j IN beal_cal_sweep_data_labels J sd a /\
        beal_cal_sweep_data_base sd <= d /\ d <= H /\ i < q
        ==> beal_pc_world_has_residue k (beal_cal_sweep_data_tags_n t) W
              (beal_pc_probe_focus L
                 (beal_angle_mid
                    (beal_packet_angle (beal_cal_sweep_data_p sd)))
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k (beal_cal_sweep_data_tags_n t)))
                 (beal_cal_sweep_data_tags_probe t j d)
                 (beal_angle_all
                    (beal_packet_angle (beal_cal_sweep_data_p sd)))
                 (vec 0))
              (\z om. beal_cal_sweep_data_output k q A sd i (x z om) a)) /\
    (!a. a IN A
         ==> beal_asym_eq (FST L)
               (beal_pc_read_cost L
                  (\z. beal_cone_env_atom
                         (beal_angle_mid
                            (beal_packet_angle (beal_cal_sweep_data_p sd)))
                         (beal_cal_sweep_data_noise_alpha n))
                  (beal_pc_read_sup
                     (beal_cal_sweep_data_atom_tap L sd n)
                     (beal_cal_sweep_data_tags_single L k J sd n t H a)))
               (\ix. beal_pc_read_cost L
                       (\z. beal_cone_env_atom
                              (beal_angle_mid
                                 (beal_packet_angle
                                    (beal_cal_sweep_data_p sd)))
                              (beal_cal_sweep_data_noise_alpha n))
                       (beal_cal_sweep_data_atom_tap L sd n) ix +
                     beal_angle_omega
                       (beal_packet_angle (beal_cal_sweep_data_p sd)) *
                     sum (beal_cal_sweep_data_labels J sd a)
                         (\j. &2 *
                              beal_band_len (beal_cal_sweep_data_band sd j) *
                              (H - beal_cal_sweep_data_base sd)))) /\
    (!j (d:real).
        j IN J /\ beal_cal_sweep_data_base sd <= d /\ d <= H
        ==> beal_asym_le (FST L)
              (beal_pc_probe_defect L
                 (beal_angle_mid
                    (beal_packet_angle (beal_cal_sweep_data_p sd)))
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k (beal_cal_sweep_data_tags_n t)))
                 (beal_cal_sweep_data_tags_probe t j H)
                 (beal_cal_sweep_data_tags_probe t j d))
              (\z. beal_angle_omega
                     (beal_packet_angle (beal_cal_sweep_data_p sd)) *
                   (&2 * beal_band_len (beal_cal_sweep_data_band sd j) *
                    (H - d)))) /\
    (!j (d:real).
        j IN J /\ beal_cal_sweep_data_base sd <= d /\ d <= H
        ==> beal_pc_probe_le
              (beal_cal_sweep_data_tags_probe t j d)
              (beal_pc_probe_tap L
                 (beal_angle_mid
                    (beal_packet_angle (beal_cal_sweep_data_p sd)))
                 (\z. ring_additive_group
                        (beal_stap_mod_ring k (beal_cal_sweep_data_tags_n t)))
                 (beal_cone_up d))) /\
    (!j (d:real).
        j IN J /\ beal_cal_sweep_data_base sd <= d /\ d <= H
        ==> beal_pc_probe_scalar_stable L
              (beal_angle_mid (beal_packet_angle (beal_cal_sweep_data_p sd)))
              k (beal_cal_sweep_data_tags_n t)
              (beal_cal_sweep_data_tags_probe t j d))`;;

let BEAL_CAL_SWEEP_DATA_TAGS_VALID_MARKERS = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t H.
        beal_cal_sweep_data_tags_valid L k q A J sd n t H
        ==> beal_pc_read_bound L (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
              (beal_cal_sweep_data_tags_markers t)
              (beal_cal_sweep_data_basal L A sd)
              (\z. beal_cal_sweep_data_marker_cost q A J sd)`,
  ASM_SMT_TAC[beal_cal_sweep_data_tags_valid]);;

let BEAL_CAL_SWEEP_DATA_TAGS_VALID_SUPPLY = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t H.
        beal_cal_sweep_data_tags_valid L k q A J sd n t H
        ==> (!W x a j (d:real) (i:num).
                beal_pc_world_sees W (beal_cal_sweep_data_tags_markers t) x /\
                a IN A /\ j IN beal_cal_sweep_data_labels J sd a /\
                beal_cal_sweep_data_base sd <= d /\ d <= H /\ i < q
                ==> beal_pc_world_has_residue k (beal_cal_sweep_data_tags_n t) W
                      (beal_pc_probe_focus L
                         (beal_angle_mid
                            (beal_packet_angle (beal_cal_sweep_data_p sd)))
                         (\z. ring_additive_group
                                (beal_stap_mod_ring k (beal_cal_sweep_data_tags_n t)))
                         (beal_cal_sweep_data_tags_probe t j d)
                         (beal_angle_all
                            (beal_packet_angle (beal_cal_sweep_data_p sd)))
                         (vec 0))
                      (\z om. beal_cal_sweep_data_output k q A sd i (x z om) a))`,
  ASM_SMT_TAC[beal_cal_sweep_data_tags_valid]);;

let BEAL_CAL_SWEEP_DATA_TAGS_VALID_JOINT = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t H.
        beal_cal_sweep_data_tags_valid L k q A J sd n t H
        ==> (!a. a IN A
                 ==> beal_asym_eq (FST L)
                       (beal_pc_read_cost L
                          (\z. beal_cone_env_atom
                                 (beal_angle_mid
                                    (beal_packet_angle (beal_cal_sweep_data_p sd)))
                                 (beal_cal_sweep_data_noise_alpha n))
                          (beal_pc_read_sup
                             (beal_cal_sweep_data_atom_tap L sd n)
                             (beal_cal_sweep_data_tags_single L k J sd n t H a)))
                       (\ix. beal_pc_read_cost L
                               (\z. beal_cone_env_atom
                                      (beal_angle_mid
                                         (beal_packet_angle
                                            (beal_cal_sweep_data_p sd)))
                                      (beal_cal_sweep_data_noise_alpha n))
                               (beal_cal_sweep_data_atom_tap L sd n) ix +
                             beal_angle_omega
                               (beal_packet_angle (beal_cal_sweep_data_p sd)) *
                             sum (beal_cal_sweep_data_labels J sd a)
                                 (\j. &2 *
                                      beal_band_len (beal_cal_sweep_data_band sd j) *
                                      (H - beal_cal_sweep_data_base sd))))`,
  ASM_SMT_TAC[beal_cal_sweep_data_tags_valid]);;

let BEAL_CAL_SWEEP_DATA_TAGS_VALID_DEFECT = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t H.
        beal_cal_sweep_data_tags_valid L k q A J sd n t H
        ==> (!j (d:real).
                j IN J /\ beal_cal_sweep_data_base sd <= d /\ d <= H
                ==> beal_asym_le (FST L)
                      (beal_pc_probe_defect L
                         (beal_angle_mid
                            (beal_packet_angle (beal_cal_sweep_data_p sd)))
                         (\z. ring_additive_group
                                (beal_stap_mod_ring k (beal_cal_sweep_data_tags_n t)))
                         (beal_cal_sweep_data_tags_probe t j H)
                         (beal_cal_sweep_data_tags_probe t j d))
                      (\z. beal_angle_omega
                             (beal_packet_angle (beal_cal_sweep_data_p sd)) *
                           (&2 * beal_band_len (beal_cal_sweep_data_band sd j) *
                            (H - d))))`,
  ASM_SMT_TAC[beal_cal_sweep_data_tags_valid]);;

let BEAL_CAL_SWEEP_DATA_TAGS_VALID_CEIL = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t H.
        beal_cal_sweep_data_tags_valid L k q A J sd n t H
        ==> (!j (d:real).
                j IN J /\ beal_cal_sweep_data_base sd <= d /\ d <= H
                ==> beal_pc_probe_le
                      (beal_cal_sweep_data_tags_probe t j d)
                      (beal_pc_probe_tap L
                         (beal_angle_mid
                            (beal_packet_angle (beal_cal_sweep_data_p sd)))
                         (\z. ring_additive_group
                                (beal_stap_mod_ring k (beal_cal_sweep_data_tags_n t)))
                         (beal_cone_up d)))`,
  ASM_SMT_TAC[beal_cal_sweep_data_tags_valid]);;

let BEAL_CAL_SWEEP_DATA_TAGS_VALID_STABLE = prove
 (`!(L:beal_series) (k:K ring) q A J sd n t H.
        beal_cal_sweep_data_tags_valid L k q A J sd n t H
        ==> (!j (d:real).
                j IN J /\ beal_cal_sweep_data_base sd <= d /\ d <= H
                ==> beal_pc_probe_scalar_stable L
                      (beal_angle_mid (beal_packet_angle (beal_cal_sweep_data_p sd)))
                      k (beal_cal_sweep_data_tags_n t)
                      (beal_cal_sweep_data_tags_probe t j d))`,
  ASM_SMT_TAC[beal_cal_sweep_data_tags_valid]);;

(* ------------------------------------------------------------------------- *)
(* The typing of the readings: each is a reading of the series on its        *)
(* constant family of environments.                                          *)
(* ------------------------------------------------------------------------- *)

(* The raw taps, on the packet environment *)
let BEAL_CAL_SWEEP_DATA_RAW = prove
 (`!(L:beal_series) (k:K ring) q A J sd.
        beal_pc_series L /\ number_field k /\ FINITE A /\
        beal_cal_sweep_data k q A J sd
        ==> beal_pc_read L (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
                         (beal_cal_sweep_data_raw L k q A sd)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `q:num`; `A:idx->bool`;
                 `beal_cal_sweep_data_p (sd:beal_cal_sweep_data)`]
    BEAL_PACKET_ENV_FINITE) THEN
  ASM_SIMP_TAC[BEAL_CAL_SWEEP_DATA_PACKET; beal_cal_sweep_data_raw; BEAL_PC_READ_FSUP;
    beal_pc_envs; FINITE_NUMSEG_LT; BEAL_PC_READ_TAP_MOD; RMATRIX_APPLY_COMPONENT;
    RING_SUM]);;

(* The basal tap, on the packet environment *)
let BEAL_CAL_SWEEP_DATA_BASAL = prove
 (`!(L:beal_series) (k:K ring) q A J sd.
        beal_pc_series L /\ FINITE A /\ beal_cal_sweep_data k q A J sd
        ==> beal_pc_read L (\z. beal_packet_env A (beal_cal_sweep_data_p sd))
                         (beal_cal_sweep_data_basal L A sd)`,
  ASM_SMT_TAC[beal_cal_sweep_data_basal; BEAL_PC_READ_TAP; beal_pc_envs;
    BEAL_PACKET_ENV_FINITE; BEAL_CAL_SWEEP_DATA_PACKET]);;

(* The noise tap, on the noise environment *)
let BEAL_CAL_SWEEP_DATA_NOISE_TAP = prove
 (`!(L:beal_series) (k:K ring) (q:num) A (sd:beal_cal_sweep_data) n d.
        beal_pc_series L /\ FINITE A /\ beal_cal_sweep_data_is_noise k n
        ==> beal_pc_read L (\z. beal_cal_sweep_data_noise q A sd n)
                         (beal_cal_sweep_data_noise_tap L q A sd n d)`,
  ASM_SMT_TAC[beal_cal_sweep_data_noise_tap; BEAL_PC_READ_TAP; beal_pc_envs;
    BEAL_CAL_SWEEP_DATA_NOISE_FINITE]);;

(* The joint basal tap, on the context *)
let BEAL_CAL_SWEEP_DATA_JOINT_BASAL = prove
 (`!(L:beal_series) (k:K ring) q A J sd n.
        beal_pc_series L /\ FINITE A /\ beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n
        ==> beal_pc_read L (\z. beal_cal_sweep_data_context q A sd n)
                         (beal_cal_sweep_data_joint_basal L q A sd n)`,
  ASM_SMT_TAC[beal_cal_sweep_data_joint_basal; BEAL_PC_READ_TAP; beal_pc_envs;
    BEAL_CAL_SWEEP_DATA_CONTEXT_FINITE]);;

(* The noisy taps, on the context *)
let BEAL_CAL_SWEEP_DATA_NOISY = prove
 (`!(L:beal_series) (k:K ring) q A J sd n.
        beal_pc_series L /\ number_field k /\ FINITE A /\
        beal_cal_sweep_data k q A J sd /\
        beal_cal_sweep_data_is_noise k n
        ==> beal_pc_read L (\z. beal_cal_sweep_data_context q A sd n)
                         (beal_cal_sweep_data_noisy L k q A sd n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_SWEEP_DATA_CONTEXT_FINITE) THEN
  ASM_SIMP_TAC[beal_cal_sweep_data_noisy; BEAL_PC_READ_FSUP; beal_pc_envs;
    FINITE_NUMSEG_LT; BEAL_PC_READ_TAP_MOD; RMATRIX_APPLY_COMPONENT; RING_SUM]);;

(* The atom tap, on the atom environment *)
let BEAL_CAL_SWEEP_DATA_ATOM_TAP = prove
 (`!(L:beal_series) (k:K ring) (sd:beal_cal_sweep_data) n.
        beal_pc_series L /\ beal_cal_sweep_data_is_noise k n
        ==> beal_pc_read L
              (\z. beal_cone_env_atom
                     (beal_angle_mid
                        (beal_packet_angle (beal_cal_sweep_data_p sd)))
                     (beal_cal_sweep_data_noise_alpha n))
              (beal_cal_sweep_data_atom_tap L sd n)`,
  ASM_SMT_TAC[beal_cal_sweep_data_atom_tap; BEAL_PC_READ_TAP; beal_pc_envs;
    BEAL_CONE_ENV_ATOM; beal_cal_sweep_data_is_noise]);;

(* The tags on a single letter, on the atom environment *)
let BEAL_CAL_SWEEP_DATA_TAGS_SINGLE = prove
 (`!(L:beal_series) (k:K ring) A J sd n t H a.
        beal_pc_series L /\ number_field k /\ FINITE J /\
        beal_cal_sweep_data_is_noise k n /\
        beal_cal_sweep_data_tags L k A J sd t
        ==> beal_pc_read L
              (\z. beal_cone_env_atom
                     (beal_angle_mid
                        (beal_packet_angle (beal_cal_sweep_data_p sd)))
                     (beal_cal_sweep_data_noise_alpha n))
              (beal_cal_sweep_data_tags_single L k J sd n t H a)`,
  ASM_SMT_TAC[beal_pc_envs; BEAL_CONE_ENV_ATOM; beal_cal_sweep_data_is_noise;
    beal_cal_sweep_data_tags_single; BEAL_PC_READ_FSUP;
    BEAL_CAL_SWEEP_DATA_LABELS_FINITE; BEAL_PC_PROBE_READ;
    BEAL_CAL_SWEEP_DATA_TAGS_PROBE; RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP_IN;
    BEAL_CAL_SWEEP_DATA_TAGS_NE]);;

type_invention_error := false;;
