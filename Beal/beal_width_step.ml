(* ========================================================================= *)
(* The price bound for the width step in one laboratory (a scaled model at   *)
(* kappa = 0): the path of readings with affine heights on the digit taps    *)
(* and the masked prefix taps, its interpolation; the separation of the      *)
(* letters of the large packet into the old letters and the fresh digits,    *)
(* the reading beal_width_run_independent that reads the base together with  *)
(* independent digit tests on the fresh variables, its cost; the             *)
(* comparisons BEAL_WIDTH_RUN_LEFT, _MIDDLE, _RIGHT; and the theorem         *)
(* BEAL_WIDTH_RUN_STEP: the cost of core + reserve exceeds the cost of base  *)
(* by the total gain.                                                        *)
(*                                                                           *)
(*   beal_width_run_path k v Z D P A r s                                     *)
(*                                  the path of readings, at the height s    *)
(*   beal_width_run_separate P A z  the old letters and the fresh digits of  *)
(*                                  the assignment z of the large packet     *)
(*   beal_width_run_sep_env k P A r the environment of the separated         *)
(*                                  letters                                  *)
(*   beal_width_run_independent k v Z D P A r tt                             *)
(*                                  the reading of the base together with    *)
(*                                  the digit tests tt                       *)
(* The theorems: BEAL_WIDTH_RUN_PFX_TYPED, _INTERP_PATH, _SEES_PATH;         *)
(* BEAL_WIDTH_RUN_ISO, _ASSIGNS_DIGITS; BEAL_WIDTH_RUN_COST_INDEPENDENT,     *)
(* _SEES_INDEPENDENT; BEAL_WIDTH_RUN_LEFT, _MIDDLE, _RIGHT;                  *)
(* BEAL_WIDTH_RUN_TWICE; BEAL_WIDTH_RUN_STEP.                                *)
(*                                                                           *)
(* Encoding (that of Beal/beal_width_core.ml, Beal/beal_width_pure.ml).      *)
(* - The laboratory is Z:beal_sm with beal_sm_scaled_model k v (&0) Z; the   *)
(*   series is beal_sm_series Z, its ultrafilter beal_sm_uu Z; the reading   *)
(*   of a test t on an environment E is beal_wp_test_read k v (&0) Z E t.    *)
(*   The window laws are the hypothesis beal_sm_window_laws k v (&0) Z of    *)
(*   BEAL_WIDTH_RUN_MIDDLE, _RIGHT and _STEP.                                *)
(* - A reading on the environment of the large packet is R with              *)
(*   beal_pc_read (beal_sm_series Z)                                         *)
(*   (\z. beal_packet_env A (beal_width_run_large k D P r)) R.               *)
(* - The finite sups of beal_width_run_path are beal_pc_read_fsup over A,    *)
(*   over the index set iota = beal_width_low_iota (beal_width_setup_l P),   *)
(*   over (:bool) CROSS (the numbers below N i) for the digit taps           *)
(*   (u = (b,j), as in beal_width_run_given; N i = beal_width_setup_n P i)   *)
(*   and over the numbers below 2 * N i - 1 for the prefix taps; the binary  *)
(*   sups are beal_pc_read_sup. The value group of the prefix tap at (i,n)   *)
(*   is the prefix group                                                     *)
(*   ring_additive_group (beal_width_low_prefix k L i (n DIV q)), as in      *)
(*   beal_width_run_prefixes (Beal/beal_width_prefixes.ml).                  *)
(* - beal_width_run_separate P A is the map of codes                         *)
(*   z |-> ixpair (beal_width_run_ori A z) (the code in ixpi A of ixpi iota  *)
(*   of the Segre codes                                                      *)
(*   beal_segre_enc (N i) (beal_width_run_digits P A a i z)); its            *)
(*   bijectivity is part of beal_cone_env_is_iso in BEAL_WIDTH_RUN_ISO.      *)
(*   beal_width_run_sep_env k P A r is the product environment               *)
(*   beal_cone_env_prod of the environment of the old packet and             *)
(*   beal_cone_env_pi over A of beal_cone_env_pi over iota of the Segre      *)
(*   environments on the residue fields.                                     *)
(* - The value of the digits at a and i of a value x, in the Segre           *)
(*   environment, is                                                         *)
(*   \z w. beal_segre_enc (N i) (beal_width_run_digits P A a i (x z w)).     *)
(* - The digit tests are tt, a family of probes of the series of Z indexed   *)
(*   by idx (the type is written out: the abbreviation beal_probe is for     *)
(*   the type variables A, I), with the typing                               *)
(*   !i. i IN iota ==> beal_pc_read (beal_sm_series Z) (\z. Segre            *)
(*   environment at i) (tt i) (T is a HOL constant).                         *)
(*   beal_width_run_independent is beal_pc_read_comap along                  *)
(*   beal_width_run_separate P A of beal_pc_read_prod of the reading of the  *)
(*   base and the double beal_pc_read_pi of tt                               *)
(*   (Beal/beal_probe_calculus_tuples.ml).                                   *)
(* - Costs are sequences on beal_sm_iota up to beal_asym_eq (beal_sm_uu Z);  *)
(*   a constant a is \z. a; sums over A and over iota are sum; the number    *)
(*   of elements of A is CARD A.                                             *)
(* - Every statement about a run has the validity of the scaled model, the   *)
(*   setup and the run; the statements about a value x have beal_pc_world    *)
(*   and the typing of x (BEAL_WIDTH_RUN_SEES_PATH and _SEES_INDEPENDENT     *)
(*   have normalized left sides and unnormalized right sides).               *)
(* - BEAL_WIDTH_RUN_PFX_TYPED is stated for an arbitrary net (it holds at    *)
(*   every index).                                                           *)
(* - BEAL_WIDTH_RUN_TWICE is stated for an arbitrary net and                 *)
(*   representatives x, y, z.                                                *)
(* Typing statements: BEAL_WIDTH_RUN_SEP_ENV_CARRIER (the carrier of         *)
(* beal_width_run_sep_env), BEAL_WIDTH_RUN_SEPARATE (beal_width_run_separate *)
(* maps the assignments of the large packet into it),                        *)
(* BEAL_WIDTH_RUN_SEPARATE_CLAUSES (its components), BEAL_WIDTH_RUN_PATH,    *)
(* BEAL_WIDTH_RUN_INDEPENDENT (the two readings are readings on the          *)
(* environment of the large packet).                                         *)
(* Proof tools (tactics, not statements): BEAL_WIDTH_RUN_ORDER_TAC,          *)
(* BEAL_WIDTH_RUN_NORMAL_TAC, used by BEAL_WIDTH_RUN_LEFT, _MIDDLE, _RIGHT.  *)
(* The laws: the window laws of one model are a hypothesis; no theorem of    *)
(* the profile laws, the Bose laws or the cost laws is cited.                *)
(* Inputs: Beal/beal_width_gradient.ml; Beal/beal_segre_laws.ml              *)
(* (beal_segre_saturated, beal_segre_env, beal_segre_enc);                   *)
(* Beal/beal_window_price_read.ml (beal_wp_test_read);                       *)
(* Beal/beal_profile_rules.ml (beal_sm_window_laws); Beal/beal_width_core.ml *)
(* (BEAL_WIDTH_RUN_PREFIXES_ZERO, BEAL_WIDTH_RUN_LOADED_CORE_IFF; through    *)
(* it Beal/beal_width_prefixes.ml); Beal/beal_width_pure.ml                  *)
(* (beal_width_pure_digits, beal_width_pure_plus,                            *)
(* BEAL_WIDTH_PURE_SEES_PAIR, _COST_DIGITS, _VAL_LE);                        *)
(* Beal/beal_probe_calculus_tuples.ml (beal_pc_read_prod, beal_pc_read_pi).  *)
(* Used in Beal/beal_width_result.ml (BEAL_WIDTH_RUN_STEP).                  *)
(* Lemmas of the proofs (prefix BEAL_WIDTH_STEP_):                           *)
(* BEAL_WIDTH_STEP_LETTER_EQ (two letters of the large packet are equal      *)
(* when their old parts and their fresh digits agree), _SEPARATE_REL         *)
(* (beal_width_run_separate carries the relation of the environment of the   *)
(* large packet to that of beal_width_run_sep_env), _ENC_CONG (the code of   *)
(* a letter depends on its values at (b,i) with i < n only), _SEPARATE_INJ,  *)
(* _SEPARATE_SURJ (beal_width_run_separate is a bijection onto the carrier   *)
(* of beal_width_run_sep_env).                                               *)
(* Proofs. BEAL_WIDTH_RUN_COST_INDEPENDENT and _SEES_INDEPENDENT from        *)
(* BEAL_WIDTH_RUN_ISO and the laws of beal_pc_read_comap,                    *)
(* beal_pc_read_prod, beal_pc_read_pi; BEAL_WIDTH_RUN_LEFT, _MIDDLE, _RIGHT  *)
(* from BEAL_WIDTH_RUN_SEES_PATH, _SEES_INDEPENDENT,                         *)
(* BEAL_WIDTH_RUN_PREFIXES_ZERO, BEAL_WIDTH_RUN_LOADED_CORE_IFF,             *)
(* _LOADED_PREFIX_IFF, BEAL_WIDTH_RUN_OF_BUMP and                            *)
(* BEAL_WIDTH_PURE_SEES_PAIR, _SEES_DIGITS; BEAL_WIDTH_RUN_STEP from         *)
(* BEAL_WIDTH_RUN_INTERP_PATH, _LEFT, _MIDDLE, _RIGHT, _COST_INDEPENDENT,    *)
(* _TWICE and BEAL_WIDTH_PURE_VAL_LE, _COST_DIGITS.                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_width_gradient.ml";;
needs "Beal/beal_segre_laws.ml";;
needs "Beal/beal_window_price_read.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_width_core.ml";;
needs "Beal/beal_width_pure.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The path of readings.                                                     *)
(* ------------------------------------------------------------------------- *)

(* The path of readings with affine heights on both the digit taps and the   *)
(* masked prefix taps; the core is always read                               *)
let beal_width_run_path = new_definition
 `beal_width_run_path (k:K ring) (v:K->bool) (Z:beal_sm) (D:num)
                      (P:beal_width_setup) (A:idx->bool) (r:beal_width_run)
                      (s:real) =
    beal_pc_read_sup
      (beal_wp_test_read k v (&0) Z
         (beal_packet_env A (beal_width_run_large k D P r))
         (beal_width_run_core k D P A r))
      (beal_pc_read_sup
         (beal_pc_read_fsup (beal_sm_series Z)
            (\z. beal_packet_env A (beal_width_run_large k D P r)) A
            (\a. beal_pc_read_fsup (beal_sm_series Z)
                   (\z. beal_packet_env A (beal_width_run_large k D P r))
                   (beal_width_low_iota (beal_width_setup_l P))
                   (\i. beal_pc_read_fsup (beal_sm_series Z)
                          (\z. beal_packet_env A
                                 (beal_width_run_large k D P r))
                          ((:bool) CROSS {j | j < beal_width_setup_n P i})
                          (\u:bool#num.
                             beal_pc_read_tap (beal_sm_series Z)
                               (\z. beal_packet_env A
                                      (beal_width_run_large k D P r))
                               (beal_cone_up
                                  (beal_width_setup_inp P s i (SND u)))
                               (\(z:beal_sm_iota) x.
                                  beal_width_run_digits P A a i x u)))))
         (beal_pc_read_fsup (beal_sm_series Z)
            (\z. beal_packet_env A (beal_width_run_large k D P r)) A
            (\a. beal_pc_read_fsup (beal_sm_series Z)
                   (\z. beal_packet_env A (beal_width_run_large k D P r))
                   (beal_width_low_iota (beal_width_setup_l P))
                   (\i. beal_pc_read_fsup (beal_sm_series Z)
                          (\z. beal_packet_env A
                                 (beal_width_run_large k D P r))
                          {n | n < 2 * beal_width_setup_n P i - 1}
                          (\n. beal_pc_probe_read (beal_sm_series Z)
                                 (beal_angle_all (beal_width_setup_angle P))
                                 (\z. ring_additive_group
                                        (beal_width_low_prefix k
                                           (beal_width_setup_l P) i
                                           (n DIV beal_width_setup_q P)))
                                 (\z. beal_packet_env A
                                        (beal_width_run_large k D P r))
                                 (beal_width_run_mask (beal_sm_series Z) P r
                                    (\z. ring_additive_group
                                           (beal_width_low_prefix k
                                              (beal_width_setup_l P) i
                                              (n DIV beal_width_setup_q P)))
                                    s i n)
                                 (\(z:beal_sm_iota) x.
                                    beal_width_run_pfx k D P A r a i n
                                                       x))))))`;;

(* The path is a reading on the environment of the large packet *)
let BEAL_WIDTH_RUN_PATH = prove
 (`!(k:K ring) v (Z:beal_sm) D P A r s.
        beal_sm_scaled_model k v (&0) Z /\
        beal_width_setup k D P /\ beal_width_run k P A r
        ==> beal_pc_read (beal_sm_series Z)
              (\z. beal_packet_env A (beal_width_run_large k D P r))
              (beal_width_run_path k v Z D P A r s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RUN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_width_run_path] THEN
  MATCH_MP_TAC BEAL_PC_READ_SUP THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_TEST_READ; BEAL_WIDTH_RUN_CORE];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_SUP THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_FSUP THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_FSUP THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_FSUP THEN ASM_SIMP_TAC[FINITE_CROSS; FINITE_BOOL;
    FINITE_NUMSEG_LT; BEAL_PC_READ_TAP; BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP;
    BEAL_WIDTH_RUN_MASK; beal_pc_groups; ABELIAN_RING_ADDITIVE_GROUP;
    BEAL_WIDTH_LOW_PREFIX_FINITE; BEAL_WIDTH_RUN_PFX]);;

(* The prefixes are typed (for every net) *)
let BEAL_WIDTH_RUN_PFX_TYPED = prove
 (`!(u:(I)net) (k:K ring) D P A r a i (n:num).
        FINITE A
        ==> eventually
              (\z. beal_cone_env_typed
                     (beal_packet_env A (beal_width_run_large k D P r))
                     (beal_angle_all (beal_width_setup_angle P))
                     (beal_width_run_pfx k D P A r a i n)) u`,
  ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_PACKET_TYPED; BEAL_WIDTH_RUN_LARGE_CLAUSES]);;

let BEAL_WIDTH_RUN_INTERP_PATH = prove
 (`!(k:K ring) v (Z:beal_sm) D P A r.
        beal_sm_scaled_model k v (&0) Z /\
        beal_width_setup k D P /\ beal_width_run k P A r
        ==> beal_pc_read_interp (beal_sm_series Z)
              (\z. beal_packet_env A (beal_width_run_large k D P r))
              (&1 / &2)
              (beal_width_run_path k v Z D P A r (&0))
              (beal_width_run_path k v Z D P A r (&2 * beal_width_run_hh r))
              (beal_width_run_path k v Z D P A r (beal_width_run_hh r))`,
  let mask_read_tac : tactic =
    MATCH_MP_TAC BEAL_PC_PROBE_READ THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_WIDTH_RUN_MASK; beal_pc_groups; RING_ADDITIVE_GROUP;
       ABELIAN_RING_ADDITIVE_GROUP; BEAL_WIDTH_LOW_PREFIX_FINITE];
      ASM_SMT_TAC[BEAL_WIDTH_RUN_PFX]] in
  let rec read_tac : tactic = fun gl ->
    (FIRST
      [MATCH_MP_TAC BEAL_PC_READ_FSUP THEN ASM_SIMP_TAC[FINITE_NUMSEG_LT; FINITE_CROSS;
         FINITE_BOOL] THEN
       GEN_TAC THEN DISCH_TAC THEN read_tac;
       MATCH_MP_TAC BEAL_PC_READ_TAP THEN ASM_REWRITE_TAC[];
       mask_read_tac]) gl in
  let fs_tac tac =
    MATCH_MP_TAC BEAL_PC_READ_INTERP_FINSET_SUP THEN ASM_REWRITE_TAC[] THEN
    tac THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN read_tac; ALL_TAC] in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RUN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_read (beal_sm_series (Z:beal_sm))
      (\z. beal_packet_env A (beal_width_run_large (k:K ring) D P r))
      (beal_wp_test_read k v (&0) Z
         (beal_packet_env A (beal_width_run_large k D P r))
         (beal_width_run_core k D P A r))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_TEST_READ; BEAL_WIDTH_RUN_CORE];
    ALL_TAC] THEN
  REWRITE_TAC[beal_width_run_path] THEN
  MATCH_MP_TAC BEAL_PC_READ_INTERP_SUP THEN ASM_SIMP_TAC[BEAL_PC_READ_INTERP_REFL] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_SUP THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN read_tac;
    MATCH_MP_TAC BEAL_PC_READ_SUP THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN read_tac;
    MATCH_MP_TAC BEAL_PC_READ_SUP THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN read_tac;
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_INTERP_SUP THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [read_tac; read_tac; read_tac; read_tac; read_tac; read_tac;
    fs_tac ALL_TAC THEN X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
    fs_tac ALL_TAC THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    fs_tac (SIMP_TAC[FINITE_CROSS; FINITE_BOOL; FINITE_NUMSEG_LT]) THEN
    ASM_SMT_TAC[BEAL_PC_READ_INTERP_TAP; BEAL_WIDTH_UP_MID; beal_width_setup_inp;
      beal_width_widen; beal_width_ig];
    ALL_TAC] THEN
  fs_tac ALL_TAC THEN X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
  fs_tac ALL_TAC THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  fs_tac (REWRITE_TAC[FINITE_NUMSEG_LT]) THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_width_run_mask] THEN
  MATCH_MP_TAC BEAL_PC_READ_INTERP_READ_MASK THEN
  ASM_REWRITE_TAC[BEAL_ANGLE_MID_LE; RING_ADDITIVE_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_pc_groups; RING_ADDITIVE_GROUP; ABELIAN_RING_ADDITIVE_GROUP;
     BEAL_WIDTH_LOW_PREFIX_FINITE];
    ASM_SMT_TAC[BEAL_WIDTH_RUN_PFX];
    ASM_SIMP_TAC[ETA_AX; BEAL_WIDTH_RUN_PFX_TYPED];
    ASM_SMT_TAC[BEAL_WIDTH_UP_MID; beal_width_og]]);;

let BEAL_WIDTH_RUN_SEES_PATH = prove
 (`!(k:K ring) v (Z:beal_sm) W D P A r x s.
        beal_sm_scaled_model k v (&0) Z /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        beal_pc_val
          (\z. beal_packet_assign A (beal_width_run_large k D P r)) x /\
        beal_pc_world_assigns (beal_sm_series Z) W
          (\z. beal_packet_env A (beal_width_run_large k D P r)) x
        ==> (beal_pc_world_sees W (beal_width_run_path k v Z D P A r s) x <=>
             beal_pc_world_sees W
               (beal_wp_test_read k v (&0) Z
                  (beal_packet_env A (beal_width_run_large k D P r))
                  (beal_width_run_core k D P A r)) x /\
             beal_width_run_given (beal_sm_series Z) P A W x
               (beal_width_setup_inp P s) /\
             beal_width_run_prefixes (beal_sm_series Z) k D P A r W x s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RUN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_width_run_path; BEAL_PC_WORLD_SEES_SUP] THEN
  MATCH_MP_TAC(TAUT
   `(b <=> g) /\ (c <=> p) ==> (a /\ b /\ c <=> a /\ g /\ p)`) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[beal_width_run_given; BEAL_PC_WORLD_SEES_FINSET_SUP;
      BEAL_PC_WORLD_SEES_TAP; FORALL_PAIR_THM; IN_CROSS; IN_UNIV; IN_ELIM_THM;
        BEAL_PACKET_ENV_CARRIER] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_width_run_prefixes; BEAL_PC_WORLD_SEES_FINSET_SUP; IN_ELIM_THM;
    IMP_CONJ; RIGHT_FORALL_IMP_THM; BEAL_PACKET_ENV_CARRIER; BEAL_PC_WORLD_SEES_READ;
    RING_ADDITIVE_GROUP; BEAL_WIDTH_RUN_MASK; beal_pc_groups;
    ABELIAN_RING_ADDITIVE_GROUP; BEAL_WIDTH_LOW_PREFIX_FINITE; BEAL_WIDTH_RUN_PFX;
    ETA_AX; BEAL_WIDTH_RUN_PFX_TYPED]);;

(* ------------------------------------------------------------------------- *)
(* Separating the letters.                                                   *)
(* ------------------------------------------------------------------------- *)

(* The old letters and the fresh digits of an assignment of the large        *)
(* packet                                                                    *)
let beal_width_run_separate = new_definition
 `beal_width_run_separate (P:beal_width_setup) (A:idx->bool) (z:idx) =
    ixpair (beal_width_run_ori A z)
      (ixfun A
         (\a. ixfun (beal_width_low_iota (beal_width_setup_l P))
                (\i. beal_segre_enc (beal_width_setup_n P i)
                       (beal_width_run_digits P A a i z))))`;;

let beal_width_run_sep_env = new_definition
 `beal_width_run_sep_env (k:K ring) (P:beal_width_setup) (A:idx->bool)
                         (r:beal_width_run) =
    beal_cone_env_prod
      (beal_packet_env A (beal_width_run_old k P r))
      (beal_cone_env_pi A
         (\a. beal_cone_env_pi (beal_width_low_iota (beal_width_setup_l P))
                (\i. beal_segre_env (beal_width_setup_angle P)
                       (beal_width_setup_n P i)
                       (ring_carrier
                          (beal_width_res k
                             (beal_width_low_v (beal_width_setup_l P) i))))))`;;

(* The carrier of beal_width_run_sep_env *)
let BEAL_WIDTH_RUN_SEP_ENV_CARRIER = prove
 (`!(k:K ring) D P A r.
        beal_width_setup k D P /\ FINITE A
        ==> beal_cone_env_carrier (beal_width_run_sep_env k P A r) =
            ixprod (beal_packet_assign A (beal_width_run_old k P r))
              (ixpi A
                 (\a. ixpi (beal_width_low_iota (beal_width_setup_l P))
                        (\i. ixpi (ixprod (ixnums 2)
                                     (ixnums (beal_width_setup_n P i)))
                               (\c. ring_carrier
                                      (beal_width_res k
                                         (beal_width_low_v
                                            (beal_width_setup_l P) i))))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (beal_width_low_iota (beal_width_setup_l (P:beal_width_setup)))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_WIDTH_LOW_FIN; BEAL_WIDTH_SETUP_LOW]; ALL_TAC] THEN
  ASM_SIMP_TAC[beal_width_run_sep_env; BEAL_CONE_ENV_PROD; BEAL_PACKET_ENV_CARRIER;
    BEAL_CONE_ENV_PI; BEAL_SEGRE_ENV_CARRIER]);;

(* beal_width_run_separate maps the assignments of the large packet into     *)
(* the carrier of beal_width_run_sep_env                                     *)
let BEAL_WIDTH_RUN_SEPARATE = prove
 (`!(k:K ring) D P A r z.
        beal_width_setup k D P /\ FINITE A /\
        z IN beal_packet_assign A (beal_width_run_large k D P r)
        ==> beal_width_run_separate P A z IN
            beal_cone_env_carrier (beal_width_run_sep_env k P A r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (beal_width_low_iota (beal_width_setup_l (P:beal_width_setup)))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_WIDTH_LOW_FIN; BEAL_WIDTH_SETUP_LOW]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WIDTH_RUN_SEP_ENV_CARRIER; beal_width_run_separate;
    TR_BASIC_IXPAIR_IN_IXPROD; BEAL_WIDTH_RUN_ORI; TR_BASIC_IXFUN_IN_IXPI;
    BEAL_SEGRE_ENC_IN; BEAL_WIDTH_RUN_DIGITS]);;

(* The components of separate *)
let BEAL_WIDTH_RUN_SEPARATE_CLAUSES = prove
 (`!(k:K ring) D P A z.
        beal_width_setup k D P /\ FINITE A
        ==> ixfst (beal_width_run_separate P A z) = beal_width_run_ori A z /\
            !a i. a IN A /\ i IN beal_width_low_iota (beal_width_setup_l P)
                  ==> ixapp (beal_width_low_iota (beal_width_setup_l P))
                        (ixapp A (ixsnd (beal_width_run_separate P A z)) a)
                        i =
                      beal_segre_enc (beal_width_setup_n P i)
                        (beal_width_run_digits P A a i z)`,
  ASM_SMT_TAC[BEAL_WIDTH_LOW_FIN; BEAL_WIDTH_SETUP_LOW; beal_width_run_separate;
    TR_BASIC_IXPAIR; TR_BASIC_IXAPP_IXFUN]);;

(* Two letters of the large packet are equal when their old parts and    *)
(* their fresh digits agree                                                *)
let BEAL_WIDTH_STEP_LETTER_EQ = prove
 (`!(k:K ring) D P A r a b z z'.
        beal_width_setup k D P /\ FINITE A /\ a IN A /\
        z IN beal_packet_assign A (beal_width_run_large k D P r) /\
        z' IN beal_packet_assign A (beal_width_run_large k D P r)
        ==> (beal_packet_letter A z a b = beal_packet_letter A z' a b <=>
             ixfst (beal_packet_letter A z a b) =
             ixfst (beal_packet_letter A z' a b) /\
             !i (j:num).
                i IN beal_width_low_iota (beal_width_setup_l P) /\
                j < beal_width_setup_n P i
                ==> beal_width_run_digits P A a i z (b,j) =
                    beal_width_run_digits P A a i z' (b,j))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [SIMP_TAC[beal_width_run_digits]; ALL_TAC] THEN
  REWRITE_TAC[beal_width_run_digits; beal_width_setup_n] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_LOW_FIN) THEN
  MP_TAC(ISPECL
   [`A:idx->bool`; `beal_width_run_large (k:K ring) D P r`; `z:idx`;
    `a:idx`; `b:bool`] BEAL_PACKET_LETTER) THEN
  MP_TAC(ISPECL
   [`A:idx->bool`; `beal_width_run_large (k:K ring) D P r`; `z':idx`;
    `a:idx`; `b:bool`] BEAL_PACKET_LETTER) THEN
  ASM_SMT_TAC[BEAL_WIDTH_RUN_LARGE_CLAUSES; BEAL_WIDTH_SETUP_EXPAND_CLAUSES;
    TR_BASIC_IXPROD_FST_SND; BEAL_WIDTH_LOW_DIGITS_EXT]);;

(* beal_width_run_separate carries the relation of the environment of the    *)
(* large packet to the relation of beal_width_run_sep_env (the two           *)
(* directions for BEAL_WIDTH_RUN_ISO)                                        *)
let BEAL_WIDTH_STEP_SEPARATE_REL = prove
 (`!(k:K ring) D P A r si x y.
        number_field k /\ beal_width_setup k D P /\ beal_width_run k P A r /\
        x IN beal_packet_assign A (beal_width_run_large k D P r) /\
        y IN beal_packet_assign A (beal_width_run_large k D P r)
        ==> (beal_cone_env_rel
               (beal_packet_env A (beal_width_run_large k D P r)) si x y <=>
             beal_cone_env_rel (beal_width_run_sep_env k P A r) si
               (beal_width_run_separate P A x)
               (beal_width_run_separate P A y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_FINITE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_LOW_FIN) THEN
  ASM_SIMP_TAC[beal_width_run_sep_env; beal_width_run_separate; BEAL_CONE_ENV_PROD;
    BEAL_PACKET_ENV_REL; BEAL_CONE_ENV_PI; BEAL_SEGRE_ENV_REL; BEAL_SEGRE_ENV_CARRIER;
    TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_IN_IXPI; BEAL_SEGRE_ENC_IN;
    BEAL_SEGRE_DEC_ENC; BEAL_WIDTH_RUN_ORI_LETTER; BEAL_WIDTH_RUN_LARGE_CLAUSES;
    BEAL_WIDTH_RUN_OLD_CLAUSES; BEAL_WIDTH_RUN_ORI; BEAL_WIDTH_RUN_DIGITS] THEN
  ASM_SMT_TAC[BEAL_WIDTH_STEP_LETTER_EQ]);;

(* The code of a letter depends on its values at (b,i) with i < n only; the *)
(* map beal_width_run_separate is injective                                 *)
let BEAL_WIDTH_STEP_ENC_CONG = prove
 (`!(n:num) f g.
        (!b (i:num). i < n ==> f (b,i) = g (b,i))
        ==> beal_segre_enc n f = beal_segre_enc n g`,
  ASM_SIMP_TAC[beal_segre_enc; TR_BASIC_IXFUN_EQ; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_FINITE_IXNUMS; BEAL_SEGRE_FORALL_IX; BEAL_SEGRE_IX_PROJ]);;

let BEAL_WIDTH_STEP_SEPARATE_INJ = prove
 (`!(k:K ring) D P A r x y.
        number_field k /\ beal_width_setup k D P /\ beal_width_run k P A r /\
        x IN beal_packet_assign A (beal_width_run_large k D P r) /\
        y IN beal_packet_assign A (beal_width_run_large k D P r) /\
        beal_width_run_separate P A x = beal_width_run_separate P A y
        ==> x = y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_width_run_separate; TR_BASIC_IXPAIR] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_FINITE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_LOW_FIN) THEN
  MATCH_MP_TAC BEAL_PACKET_ASSIGN_EXT THEN
  MAP_EVERY EXISTS_TAC
   [`A:idx->bool`; `beal_width_run_large (k:K ring) D P r`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_WIDTH_STEP_LETTER_EQ] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_RUN_ORI_LETTER];
    ASM_SMT_TAC[TR_BASIC_IXFUN_EQ; BEAL_SEGRE_DEC_ENC]]);;

(* beal_width_run_separate is onto the carrier of beal_width_run_sep_env *)
let BEAL_WIDTH_STEP_SEPARATE_SURJ = prove
 (`!(k:K ring) D P A r p.
        number_field k /\ beal_width_setup k D P /\ beal_width_run k P A r /\
        p IN beal_cone_env_carrier (beal_width_run_sep_env k P A r)
        ==> ?z. z IN beal_packet_assign A (beal_width_run_large k D P r) /\
                beal_width_run_separate P A z = p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_FINITE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_LOW_FIN) THEN
  FIRST_X_ASSUM(MP_TAC o check ((=) `(IN):idx->(idx->bool)->bool` o fst o strip_comb o
    concl)) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_RUN_SEP_ENV_CARRIER] THEN
  REWRITE_TAC[TR_BASIC_IN_IXPROD; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`ol:idx`; `dd:idx`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  SUBGOAL_THEN
   `!a. a IN (A:idx->bool)
        ==> ixapp A dd a IN
            ixpi (beal_width_low_iota (beal_width_setup_l P))
              (\i. ixpi (ixprod (ixnums 2) (ixnums (beal_width_setup_n P i)))
                     (\c. ring_carrier
                            (beal_width_res (k:K ring)
                               (beal_width_low_v (beal_width_setup_l P) i))))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a i. a IN (A:idx->bool) /\
          i IN beal_width_low_iota (beal_width_setup_l P)
          ==> ixapp (beal_width_low_iota (beal_width_setup_l P))
                    (ixapp A dd a) i IN
              ixpi (ixprod (ixnums 2) (ixnums (beal_width_setup_n P i)))
                   (\c. ring_carrier
                         (beal_width_res (k:K ring)
                            (beal_width_low_v (beal_width_setup_l P) i)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  ABBREV_TAC
   `ff = \(a:idx) (b:bool).
          ixpair (beal_packet_letter A ol a b)
            (beal_width_low_digits_mk (beal_width_setup_l (P:beal_width_setup))
               (beal_width_setup_q P)
               (\i (j:num).
                  beal_segre_dec (beal_width_setup_n P i)
                    (ixapp (beal_width_low_iota (beal_width_setup_l P))
                           (ixapp A dd a) i) (b,j)))` THEN
  EXISTS_TAC `beal_packet_assign_mk A (ff:idx->bool->idx)` THEN
  SUBGOAL_THEN
   `beal_packet_assign_mk A (ff:idx->bool->idx) IN
    beal_packet_assign A (beal_width_run_large (k:K ring) D P r)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PACKET_ASSIGN_MK; BEAL_WIDTH_RUN_LARGE_CLAUSES;
     BEAL_WIDTH_SETUP_EXPAND_CLAUSES; TR_BASIC_IXPAIR_IN_IXPROD; BEAL_PACKET_LETTER;
     BEAL_WIDTH_RUN_OLD_CLAUSES; BEAL_WIDTH_LOW_DIGITS_MK; BEAL_SEGRE_DEC_IN;
     beal_width_setup_n];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_width_run_separate; TR_BASIC_IXPAIR] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PACKET_ASSIGN_EXT; BEAL_WIDTH_RUN_ORI; BEAL_WIDTH_RUN_ORI_LETTER;
      BEAL_PACKET_LETTER_MK; TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ixfun (A:idx->bool) (ixapp A dd)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IXAPP]] THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ] THEN X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `ixfun (beal_width_low_iota (beal_width_setup_l
    (P:beal_width_setup))) (ixapp (beal_width_low_iota (beal_width_setup_l P)) (ixapp
    (A:idx->bool) dd a))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[TR_BASIC_IXFUN_IXAPP]] THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ] THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `beal_segre_enc (beal_width_setup_n (P:beal_width_setup) i)
    (beal_segre_dec (beal_width_setup_n P i) (ixapp (beal_width_low_iota
    (beal_width_setup_l P)) (ixapp (A:idx->bool) dd a) i))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC BEAL_SEGRE_ENC_DEC THEN
    EXISTS_TAC
     `ring_carrier (beal_width_res (k:K ring)
                     (beal_width_low_v (beal_width_setup_l P) i))` THEN
    ASM_SIMP_TAC[]] THEN
  ASM_SMT_TAC[BEAL_WIDTH_STEP_ENC_CONG; beal_width_run_digits; BEAL_PACKET_LETTER_MK;
    TR_BASIC_IXPAIR; BEAL_WIDTH_LOW_DIGIT_DIGITS_MK; beal_width_setup_n]);;

let BEAL_WIDTH_RUN_ISO = prove
 (`!(k:K ring) D P A r.
        number_field k /\ beal_width_setup k D P /\ beal_width_run k P A r
        ==> beal_cone_env_is_iso
              (beal_packet_env A (beal_width_run_large k D P r))
              (beal_width_run_sep_env k P A r)
              (beal_width_run_separate P A)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_FINITE) THEN
  ASM_SIMP_TAC[beal_cone_env_is_iso; BEAL_PACKET_ENV_CARRIER] THEN ASM_SMT_TAC[BIJ;
    INJ; SURJ; BEAL_WIDTH_RUN_SEPARATE; BEAL_WIDTH_STEP_SEPARATE_INJ;
    BEAL_WIDTH_STEP_SEPARATE_SURJ; BEAL_WIDTH_STEP_SEPARATE_REL]);;

let BEAL_WIDTH_RUN_ASSIGNS_DIGITS = prove
 (`!(k:K ring) v (Z:beal_sm) W D P A r x a i.
        beal_sm_scaled_model k v (&0) Z /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        beal_pc_val
          (\z. beal_packet_assign A (beal_width_run_large k D P r)) x /\
        beal_pc_world_assigns (beal_sm_series Z) W
          (\z. beal_packet_env A (beal_width_run_large k D P r)) x /\
        a IN A /\ i IN beal_width_low_iota (beal_width_setup_l P)
        ==> beal_pc_world_assigns (beal_sm_series Z) W
              (\z. beal_segre_env (beal_width_setup_angle P)
                     (beal_width_setup_n P i)
                     (ring_carrier
                        (beal_width_res k
                           (beal_width_low_v (beal_width_setup_l P) i))))
              (\z w. beal_segre_enc (beal_width_setup_n P i)
                       (beal_width_run_digits P A a i (x z w)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_FINITE) THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `\z:beal_sm_iota. beal_packet_env A (beal_width_run_large (k:K ring) D P r)`;
    `\z:beal_sm_iota. beal_segre_env (beal_width_setup_angle P)
                     (beal_width_setup_n P i)
                     (ring_carrier
                        (beal_width_res (k:K ring)
                           (beal_width_low_v (beal_width_setup_l P) i)))`;
    `x:beal_sm_value`;
    `\(z:beal_sm_iota) (y:idx).
        beal_segre_enc (beal_width_setup_n (P:beal_width_setup) i)
                       (beal_width_run_digits P A a i y)`]
   BEAL_PC_WORLD_ASSIGNS_MAP) THEN
  ASM_SIMP_TAC[ALWAYS_EVENTUALLY; beal_cone_env_local; BEAL_SEGRE_ENV_REL;
    BEAL_PACKET_ENV_REL; BEAL_WIDTH_RUN_LARGE_CLAUSES; BEAL_SEGRE_ENC_IN;
    BEAL_SEGRE_DEC_ENC; beal_width_run_digits; BEAL_WIDTH_RUN_DIGITS]);;

(* Read the base together with independent digit tests on all fresh          *)
(* variables                                                                 *)
let beal_width_run_independent = new_definition
 `beal_width_run_independent (k:K ring) (v:K->bool) (Z:beal_sm) (D:num)
                             (P:beal_width_setup) (A:idx->bool)
                             (r:beal_width_run)
                             (tt:idx->beal_sm_world->
                                 beal_sm_value->
                                 bool) =
    beal_pc_read_comap (beal_sm_series Z)
      (\z. beal_width_run_sep_env k P A r)
      (\z. beal_packet_env A (beal_width_run_large k D P r))
      (beal_pc_read_prod (beal_sm_series Z)
         (\z. beal_packet_env A (beal_width_run_old k P r))
         (\z. beal_cone_env_pi A
                (\a. beal_cone_env_pi
                       (beal_width_low_iota (beal_width_setup_l P))
                       (\i. beal_segre_env (beal_width_setup_angle P)
                              (beal_width_setup_n P i)
                              (ring_carrier
                                 (beal_width_res k
                                    (beal_width_low_v
                                       (beal_width_setup_l P) i))))))
         (beal_wp_test_read k v (&0) Z
            (beal_packet_env A (beal_width_run_old k P r))
            (beal_width_run_base k P A r))
         (beal_pc_read_pi (beal_sm_series Z) A
            (\a z. beal_cone_env_pi
                     (beal_width_low_iota (beal_width_setup_l P))
                     (\i. beal_segre_env (beal_width_setup_angle P)
                            (beal_width_setup_n P i)
                            (ring_carrier
                               (beal_width_res k
                                  (beal_width_low_v
                                     (beal_width_setup_l P) i)))))
            (\a. beal_pc_read_pi (beal_sm_series Z)
                   (beal_width_low_iota (beal_width_setup_l P))
                   (\i z. beal_segre_env (beal_width_setup_angle P)
                            (beal_width_setup_n P i)
                            (ring_carrier
                               (beal_width_res k
                                  (beal_width_low_v
                                     (beal_width_setup_l P) i))))
                   tt)))
      (\z. beal_width_run_separate P A)`;;

(* beal_width_run_independent is a reading on the environment of the large   *)
(* packet                                                                    *)
let BEAL_WIDTH_RUN_INDEPENDENT = prove
 (`!(k:K ring) v (Z:beal_sm) D P A r tt.
        beal_sm_scaled_model k v (&0) Z /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        (!i. i IN beal_width_low_iota (beal_width_setup_l P)
             ==> beal_pc_read (beal_sm_series Z)
                   (\z. beal_segre_env (beal_width_setup_angle P)
                          (beal_width_setup_n P i)
                          (ring_carrier
                             (beal_width_res k
                                (beal_width_low_v (beal_width_setup_l P) i))))
                   (tt i))
        ==> beal_pc_read (beal_sm_series Z)
              (\z. beal_packet_env A (beal_width_run_large k D P r))
              (beal_width_run_independent k v Z D P A r tt)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_width_run_independent] THEN
  MATCH_MP_TAC BEAL_PC_READ_COMAP THEN
  ASM_SIMP_TAC[BEAL_WIDTH_RUN_SETTING] THEN CONJ_TAC THENL
   [REWRITE_TAC[beal_width_run_sep_env] THEN
    ASM_SMT_TAC[BEAL_PC_READ_PROD; BEAL_WP_TEST_READ; BEAL_WIDTH_RUN_BASE;
      BEAL_PC_READ_PI; BEAL_WIDTH_RUN_SETTING];
    ASM_SMT_TAC[BEAL_PACKET_ENV_CARRIER; BEAL_WIDTH_RUN_SEPARATE;
      BEAL_WIDTH_RUN_SETTING]]);;

let BEAL_WIDTH_RUN_COST_INDEPENDENT_EQ_LADD = prove
 (`!(u:(I)net) c x y.
        beal_asym_eq u x y
        ==> beal_asym_eq u (\i. c i + x i) (\i. c i + y i)`,
  REPEAT STRIP_TAC THEN
  BEAL_ASYM_LINARITH_TAC[ASSUME `beal_asym_eq (u:(I)net) x y`]);;

let BEAL_WIDTH_RUN_COST_INDEPENDENT_EQ_TRANS = prove
 (`!(u:(I)net) x y z.
        beal_asym_eq u x y ==> beal_asym_eq u y z ==> beal_asym_eq u x z`,
  MESON_TAC[BEAL_ASYM_EQ_TRANS]);;

let BEAL_WIDTH_RUN_COST_INDEPENDENT = prove
 (`!(k:K ring) v (Z:beal_sm) D P A r tt.
        beal_sm_scaled_model k v (&0) Z /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        (!i. i IN beal_width_low_iota (beal_width_setup_l P)
             ==> beal_pc_read (beal_sm_series Z)
                   (\z. beal_segre_env (beal_width_setup_angle P)
                          (beal_width_setup_n P i)
                          (ring_carrier
                             (beal_width_res k
                                (beal_width_low_v (beal_width_setup_l P) i))))
                   (tt i))
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_read_cost (beal_sm_series Z)
                 (\z. beal_packet_env A (beal_width_run_large k D P r))
                 (beal_width_run_independent k v Z D P A r tt))
              (\z. beal_pc_read_cost (beal_sm_series Z)
                     (\z. beal_packet_env A (beal_width_run_old k P r))
                     (beal_wp_test_read k v (&0) Z
                        (beal_packet_env A (beal_width_run_old k P r))
                        (beal_width_run_base k P A r)) z +
                   sum A
                     (\a. sum (beal_width_low_iota (beal_width_setup_l P))
                            (\i. beal_pc_read_cost (beal_sm_series Z)
                                   (\z. beal_segre_env
                                          (beal_width_setup_angle P)
                                          (beal_width_setup_n P i)
                                          (ring_carrier
                                             (beal_width_res k
                                                (beal_width_low_v
                                                   (beal_width_setup_l P)
                                                   i))))
                                   (tt i) z)))`,
  let step_tac l tac =
    W(MP_TAC o PART_MATCH (lhand o rand) l o lhand o snd) THEN
    ANTS_TAC THENL [tac; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP BEAL_WIDTH_RUN_COST_INDEPENDENT_EQ_TRANS) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RUN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_width_run_independent; GSYM BEAL_SM_SERIES_U] THEN
  step_tac BEAL_PC_READ_COST_COMAP
   (MP_TAC(SPEC_ALL BEAL_WIDTH_RUN_ISO) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[EVENTUALLY_TRUE] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[beal_width_run_sep_env] THEN
      ASM_SMT_TAC[BEAL_PC_READ_PROD; BEAL_PC_READ_PI; BEAL_WP_TEST_READ;
        BEAL_WIDTH_RUN_BASE];
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_cone_env_is_iso]) THEN
      SIMP_TAC[]]) THEN
  REWRITE_TAC[beal_width_run_sep_env] THEN
  step_tac BEAL_PC_READ_PROD_COST (ASM_SMT_TAC[BEAL_PC_READ_PI; BEAL_WP_TEST_READ;
    BEAL_WIDTH_RUN_BASE]) THEN
  MATCH_MP_TAC BEAL_WIDTH_RUN_COST_INDEPENDENT_EQ_LADD THEN REWRITE_TAC[ETA_AX] THEN
  step_tac BEAL_PC_READ_PI_COST (ASM_SMT_TAC[BEAL_PC_READ_PI]) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_ASYM_EQ_SUM THEN ASM_SMT_TAC[ETA_AX; BEAL_PC_READ_PI_COST]);;

let BEAL_WIDTH_RUN_SEES_INDEPENDENT = prove
 (`!(k:K ring) v (Z:beal_sm) W D P A r x tt.
        beal_sm_scaled_model k v (&0) Z /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        beal_pc_val
          (\z. beal_packet_assign A (beal_width_run_large k D P r)) x /\
        beal_pc_world_assigns (beal_sm_series Z) W
          (\z. beal_packet_env A (beal_width_run_large k D P r)) x /\
        (!i. i IN beal_width_low_iota (beal_width_setup_l P)
             ==> beal_pc_read (beal_sm_series Z)
                   (\z. beal_segre_env (beal_width_setup_angle P)
                          (beal_width_setup_n P i)
                          (ring_carrier
                             (beal_width_res k
                                (beal_width_low_v (beal_width_setup_l P) i))))
                   (tt i))
        ==> (beal_pc_world_sees W
               (beal_width_run_independent k v Z D P A r tt) x <=>
             beal_pc_world_sees W
               (beal_wp_test_read k v (&0) Z
                  (beal_packet_env A (beal_width_run_old k P r))
                  (beal_width_run_base k P A r))
               (\z w. beal_width_run_ori A (x z w)) /\
             !a i. a IN A /\ i IN beal_width_low_iota (beal_width_setup_l P)
                   ==> beal_pc_world_sees W (tt i)
                         (\z w. beal_segre_enc (beal_width_setup_n P i)
                                  (beal_width_run_digits P A a i (x z w))))`,
  let step_tac l tac =
    W(MP_TAC o PART_MATCH (lhand o rand) l o lhand o snd) THEN
    ANTS_TAC THENL [tac; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]
  and all_tac =
    MATCH_MP_TAC(MESON[]
     `(!a:idx. P a ==> (Q a <=> R a))
      ==> ((!a. P a ==> Q a) <=> (!a. P a ==> R a))`) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RUN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(GEN `z:idx` (SPEC_ALL BEAL_WIDTH_RUN_SEPARATE_CLAUSES)) THEN
  ASM_REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(z:beal_sm_iota) (w:beal_sm_samples).
        beal_width_run_separate P A
          ((x:beal_sm_value) z w) IN
        beal_cone_env_carrier (beal_width_run_sep_env (k:K ring) P A r)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_RUN_SEPARATE; beal_pc_val];
    ALL_TAC] THEN
  REWRITE_TAC[beal_width_run_independent] THEN
  step_tac BEAL_PC_WORLD_SEES_COMAP
   (ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[beal_width_run_sep_env] THEN
      ASM_SMT_TAC[BEAL_PC_READ_PROD; BEAL_WP_TEST_READ; BEAL_WIDTH_RUN_BASE;
        BEAL_PC_READ_PI];
      ASM_SMT_TAC[BEAL_PACKET_ENV_CARRIER; BEAL_WIDTH_RUN_SEPARATE];
      ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_CONE_ENV_IS_ISO_LOCAL; BEAL_WIDTH_RUN_ISO];
      ASM_SIMP_TAC[BEAL_PACKET_ENV_CARRIER]]) THEN
  ASM_REWRITE_TAC[] THEN
  step_tac BEAL_PC_WORLD_SEES_PROD
   (ASM_SMT_TAC[BEAL_WP_TEST_READ; BEAL_WIDTH_RUN_BASE; BEAL_PC_READ_PI; beal_pc_val;
     BEAL_CONE_ENV_PROD; beal_width_run_sep_env]) THEN
  ASM_REWRITE_TAC[] THEN BINOP_TAC THENL [REFL_TAC; ALL_TAC] THEN
  step_tac BEAL_PC_WORLD_SEES_PI
   (ASM_SMT_TAC[BEAL_PC_READ_PI; beal_pc_val; beal_width_run_sep_env;
     BEAL_CONE_ENV_PROD; TR_BASIC_IXPROD_FST_SND; BEAL_CONE_ENV_PI]) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN all_tac THEN
  X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
  step_tac BEAL_PC_WORLD_SEES_PI
   (ASM_REWRITE_TAC[beal_pc_val] THEN
    MAP_EVERY X_GEN_TAC [`z:beal_sm_iota`; `w:beal_sm_samples`] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`z:beal_sm_iota`; `w:beal_sm_samples`]) THEN
    REWRITE_TAC[beal_width_run_sep_env; BEAL_CONE_ENV_PROD] THEN
    DISCH_THEN(MP_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
    ASM_SIMP_TAC[BEAL_CONE_ENV_PI] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `A:idx->bool` TR_BASIC_IXAPP_IN_IXPI) THEN
    ASM_SMT_TAC[]) THEN
  all_tac THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Left, middle, right.                                                      *)
(* ------------------------------------------------------------------------- *)

(* Proof tools of BEAL_WIDTH_RUN_LEFT, _MIDDLE, _RIGHT. The first collects   *)
(* the facts on the scaled model, the setup and the run and applies          *)
(* BEAL_PC_READ_LE_IFF: the goal becomes: W sees the larger reading at x     *)
(* ==> W sees the smaller one. The second derives, from a typed reading      *)
(* that W sees at x, that W is a world, the typing of x and that W assigns   *)
(* x.                                                                        *)
let BEAL_WIDTH_RUN_ORDER_TAC =
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_FINITE) THEN
  SUBGOAL_THEN
   `FINITE (beal_width_low_iota (beal_width_setup_l (P:beal_width_setup))) /\
    beal_width_low (k:K ring) D (beal_width_setup_l P)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_WIDTH_LOW_FIN; BEAL_WIDTH_SETUP_LOW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN beal_width_low_iota (beal_width_setup_l (P:beal_width_setup))
        ==> field (beal_width_res (k:K ring)
                     (beal_width_low_v (beal_width_setup_l P) i)) /\
            FINITE (ring_carrier
                     (beal_width_res k
                        (beal_width_low_v (beal_width_setup_l P) i)))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_WIDTH_RES_FIELD; BEAL_WIDTH_RES_FINITE;
                  BEAL_WIDTH_LOW_V];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `D:num`; `P:beal_width_setup`; `A:idx->bool`;
                 `r:beal_width_run`] BEAL_WIDTH_RUN_LARGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `beal_width_setup_q (P:beal_width_setup)`;
                 `A:idx->bool`; `beal_width_run_large (k:K ring) D P r`]
    BEAL_PACKET_ENV_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  MAP_EVERY X_GEN_TAC
   [`W:(B,beal_sm_iota)beal_pc_world`;
    `x:beal_sm_iota->(B,beal_sm_iota)beal_pc_samples->idx`];;

let BEAL_WIDTH_RUN_NORMAL_TAC_LEMMA_1 = prove
 (`!(L:beal_series) A R W x.
        beal_pc_read L A R /\ beal_pc_world_sees W R x
        ==> beal_pc_world L W /\
            beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
            beal_pc_world_assigns L W A x`,
  REWRITE_TAC[beal_pc_world_sees; BEAL_PC_READ_NORMAL]);;

let BEAL_WIDTH_RUN_NORMAL_TAC =
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`;
    `\z:beal_sm_iota.
        beal_packet_env A (beal_width_run_large (k:K ring) D P r)`]
   BEAL_WIDTH_RUN_NORMAL_TAC_LEMMA_1) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(fun a -> FIRST_ASSUM(fun b ->
    MP_TAC(MATCH_MP th (CONJ a b))))) THEN
  ASM_SIMP_TAC[BEAL_PACKET_ENV_CARRIER] THEN STRIP_TAC;;

let BEAL_WIDTH_RUN_LEFT = prove
 (`!(k:K ring) v (Z:beal_sm) D P A r.
        beal_sm_scaled_model k v (&0) Z /\
        beal_width_setup k D P /\ beal_width_run k P A r
        ==> beal_pc_read_le
              (beal_width_run_path k v Z D P A r (&0))
              (beal_wp_test_read k v (&0) Z
                 (beal_packet_env A (beal_width_run_large k D P r))
                 (beal_wp_test_add (beal_width_run_core k D P A r)
                                   (beal_width_run_reserve k D P A r)))`,
  BEAL_WIDTH_RUN_ORDER_TAC THEN
  REWRITE_TAC[BEAL_WP_TEST_READ_ADD; BEAL_PC_WORLD_SEES_SUP] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `&0`; `Z:beal_sm`;
    `beal_packet_env A (beal_width_run_large (k:K ring) D P r)`;
    `beal_width_run_core (k:K ring) D P A r`] BEAL_WP_TEST_READ) THEN
  ASM_REWRITE_TAC[BEAL_WIDTH_RUN_CORE] THEN DISCH_TAC THEN
  BEAL_WIDTH_RUN_NORMAL_TAC THEN
  ASM_SIMP_TAC[BEAL_WIDTH_RUN_SEES_PATH] THEN CONJ_TAC THENL
   [REWRITE_TAC[beal_width_run_given; beal_width_setup_inp;
                BEAL_WIDTH_IG_ZERO; BEAL_WIDTH_WIDEN_ZERO;
                BEAL_CONE_UP_ZERO] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    BEAL_PC_MAP_TAC[];
    ASM_SIMP_TAC[BEAL_WIDTH_RUN_PREFIXES_ZERO]]);;

let BEAL_WIDTH_RUN_MIDDLE_COEFF_DEC_ENC = prove
 (`!(ff:(idx)ring) (n:num) f (r:num).
        beal_segre_coeff ff n (beal_segre_dec n (beal_segre_enc n f)) r =
        beal_segre_coeff ff n f r`,
  ASM_SMT_TAC[BEAL_SEGRE_COEFF_CONGR; BEAL_SEGRE_DEC_ENC]);;

(* The middle comparison (with the window laws) *)
let BEAL_WIDTH_RUN_MIDDLE = prove
 (`!(k:K ring) v (Z:beal_sm) D P A r.
        beal_sm_scaled_model k v (&0) Z /\
        beal_sm_window_laws k v (&0) Z /\
        beal_width_setup k D P /\ beal_width_run k P A r
        ==> beal_pc_read_le
              (beal_width_run_independent k v Z D P A r
                 (\i. beal_width_pure_plus (beal_sm_series Z)
                        (beal_width_setup_angle P) (beal_width_setup_n P i)
                        (beal_width_res k
                           (beal_width_low_v (beal_width_setup_l P) i))
                        (beal_width_run_hh r)))
              (beal_width_run_path k v Z D P A r (beal_width_run_hh r))`,
  BEAL_WIDTH_RUN_ORDER_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `Z:beal_sm`; `D:num`; `P:beal_width_setup`;
    `A:idx->bool`; `r:beal_width_run`; `beal_width_run_hh (r:beal_width_run)`]
   BEAL_WIDTH_RUN_PATH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  BEAL_WIDTH_RUN_NORMAL_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `Z:beal_sm`; `W:beal_sm_world`;
    `D:num`; `P:beal_width_setup`; `A:idx->bool`; `r:beal_width_run`;
    `x:beal_sm_value`; `beal_width_run_hh (r:beal_width_run)`]
   BEAL_WIDTH_RUN_SEES_PATH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_width_run_loaded (beal_sm_series (Z:beal_sm)) (k:K ring) D P A r
      (W:beal_sm_world)
      (x:beal_sm_value)
      (beal_width_run_hh r)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_width_run_loaded; REAL_LE_REFL]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WIDTH_RUN_SEES_INDEPENDENT; BEAL_WIDTH_PURE_PLUS] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_RUN_LOADED_CORE_IFF];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_width_pure_plus] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_WIDTH_PURE_SEES_PAIR o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[beal_segre_vector; beal_pc_val; BEAL_SEGRE_ENC_IN] THEN
      ASM_SMT_TAC[BEAL_WIDTH_RUN_DIGITS; beal_pc_val];
      ASM_SIMP_TAC[BEAL_WIDTH_RUN_ASSIGNS_DIGITS]];
    DISCH_THEN SUBST1_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[beal_segre_get; BEAL_SEGRE_DEC_ENC] THEN
    MATCH_MP_TAC BEAL_PC_WORLD_AT_COOL THEN
    EXISTS_TAC
     `beal_cone_up (beal_width_setup_inp (P:beal_width_setup)
                      (beal_width_run_hh (r:beal_width_run)) i j)` THEN
    ASM_REWRITE_TAC[BEAL_CONE_TEMP_UP] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `beal_width_run_given (beal_sm_series (Z:beal_sm))
          (P:beal_width_setup) A
          (W:beal_sm_world)
          (x:beal_sm_value)
          (beal_width_setup_inp P (beal_width_run_hh (r:beal_width_run)))` THEN
      ASM_SIMP_TAC[beal_width_run_given];
      ASM_SMT_TAC[beal_width_setup_inp; BEAL_WIDTH_LE_WIDEN; BEAL_WIDTH_IG_NONNEG;
        BEAL_WIDTH_RUN_NONNEG]];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`; `k:K ring`; `D:num`;
      `P:beal_width_setup`; `A:idx->bool`; `r:beal_width_run`;
      `W:beal_sm_world`; `x:beal_sm_value`;
      `beal_width_run_hh (r:beal_width_run)`; `a:idx`; `i:idx`; `n:num`]
     BEAL_WIDTH_RUN_LOADED_PREFIX_IFF) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `beal_width_run_prefixes (beal_sm_series (Z:beal_sm)) (k:K ring) D
        (P:beal_width_setup) A r
        (W:beal_sm_world)
        (x:beal_sm_value)
        (beal_width_run_hh r)` THEN
    ASM_SIMP_TAC[beal_width_run_prefixes; beal_width_run_mask; beal_segre_prod_coeff;
      BEAL_WIDTH_RUN_MIDDLE_COEFF_DEC_ENC]]);;

(* The right comparison (with the window laws) *)
let BEAL_WIDTH_RUN_RIGHT = prove
 (`!(k:K ring) v (Z:beal_sm) D P A r.
        beal_sm_scaled_model k v (&0) Z /\
        beal_sm_window_laws k v (&0) Z /\
        beal_width_setup k D P /\ beal_width_run k P A r
        ==> beal_pc_read_le
              (beal_width_run_path k v Z D P A r (&2 * beal_width_run_hh r))
              (beal_width_run_independent k v Z D P A r
                 (\i. beal_width_pure_digits (beal_sm_series Z)
                        (beal_width_setup_angle P) (beal_width_setup_n P i)
                        (beal_width_res k
                           (beal_width_low_v (beal_width_setup_l P) i))
                        (beal_width_setup_bump P (beal_width_run_hh r) i)))`,
  let dg =
    `(\i. beal_width_pure_digits (beal_sm_series (Z:beal_sm))
            (beal_width_setup_angle P) (beal_width_setup_n P i)
            (beal_width_res (k:K ring)
               (beal_width_low_v (beal_width_setup_l P) i))
            (beal_width_setup_bump P
               (beal_width_run_hh (r:beal_width_run)) i)):
      idx->beal_sm_world->
      beal_sm_value->bool` in
  BEAL_WIDTH_RUN_ORDER_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `Z:beal_sm`; `D:num`; `P:beal_width_setup`;
    `A:idx->bool`; `r:beal_width_run`; dg]
   BEAL_WIDTH_RUN_INDEPENDENT) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_PURE_DIGITS] THEN DISCH_TAC THEN
  BEAL_WIDTH_RUN_NORMAL_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `Z:beal_sm`; `W:beal_sm_world`;
    `D:num`; `P:beal_width_setup`; `A:idx->bool`; `r:beal_width_run`;
    `x:beal_sm_value`; dg]
   BEAL_WIDTH_RUN_SEES_INDEPENDENT) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_PURE_DIGITS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `k:K ring`; `D:num`; `P:beal_width_setup`;
    `A:idx->bool`; `r:beal_width_run`; `W:beal_sm_world`; `x:beal_sm_value`]
   BEAL_WIDTH_RUN_OF_BUMP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[beal_width_run_given] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:idx`; `i:idx`]) THEN
    ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) BEAL_WIDTH_PURE_SEES_DIGITS o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[beal_segre_vector; beal_pc_val; BEAL_SEGRE_ENC_IN] THEN
        ASM_SMT_TAC[BEAL_WIDTH_RUN_DIGITS; beal_pc_val];
        ASM_SIMP_TAC[BEAL_WIDTH_RUN_ASSIGNS_DIGITS]];
      ASM_SIMP_TAC[beal_segre_get; BEAL_SEGRE_DEC_ENC]];
    STRIP_TAC] THEN
  ASM_SMT_TAC[BEAL_WIDTH_RUN_LOADED_CORE_IFF; BEAL_WIDTH_RUN_SEES_PATH;
    BEAL_WIDTH_RUN_LOADED_GIVEN]);;

let BEAL_WIDTH_RUN_TWICE = prove
 (`!(u:(I)net) x y z.
        beal_asym_le u y (\i. (&1 - &1 / &2) * x i + &1 / &2 * z i)
        ==> beal_asym_le u (\i. y i + y i - z i) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_asym_le] THEN ASM_SMT_TAC[REAL_HALF;
    EVENTUALLY_MONO]);;

let BEAL_WIDTH_RUN_STEP_INTERP_COST = prove
 (`!(L:beal_series) A t R0 R1 Rm S0 S1 Sm.
        beal_pc_read_interp L A t R0 R1 Rm
        ==> beal_pc_read_le R0 S0
        ==> beal_pc_read_le R1 S1
        ==> beal_pc_read_le Sm Rm
        ==> beal_pc_series L /\
            beal_pc_read L A R0 /\ beal_pc_read L A R1 /\
            beal_pc_read L A Rm /\ beal_pc_read L A S0 /\
            beal_pc_read L A S1 /\ beal_pc_read L A Sm /\
            &0 <= t /\ t <= &1
        ==> beal_asym_le (FST L) (beal_pc_read_cost L A Sm)
              (\i. (&1 - t) * beal_pc_read_cost L A S0 i +
                   t * beal_pc_read_cost L A S1 i)`,
  ASM_SIMP_TAC[BEAL_PC_READ_INTERP_COST; BEAL_PC_READ_INTERP_MONO]);;

let BEAL_WIDTH_RUN_STEP_PAIR = prove
 (`!(u:(I)net) p d (va:real) (sp:real).
        beal_asym_le u (\i. va) p /\ beal_asym_eq u d (\i. sp)
        ==> beal_asym_le u (\i. &2 * va - sp) (\i. p i + p i - d i)`,
  REPEAT STRIP_TAC THEN
  BEAL_ASYM_LINARITH_TAC
   [ASSUME `beal_asym_le (u:(I)net) (\i. va) p`;
    ASSUME `beal_asym_eq (u:(I)net) d (\i. sp)`]);;

let BEAL_WIDTH_RUN_STEP_SUMS = prove
 (`!(u:(I)net) (A:C->bool) (J:D->bool) x y z cb (cp:D->I->real) cd
    (g:D->real).
        beal_asym_le u (\i. y i + y i - z i) x
        ==> beal_asym_eq u y (\i. cb i + sum A (\a. sum J (\j. cp j i)))
        ==> beal_asym_eq u z (\i. cb i + sum A (\a. sum J (\j. cd j i)))
        ==> FINITE A /\ FINITE J /\
            (!j. j IN J
                 ==> beal_asym_le u (\i. g j)
                                    (\i. cp j i + cp j i - cd j i))
        ==> beal_asym_le u (\i. cb i + &(CARD A) * sum J g) x`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "h1") THEN
  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN
  ONCE_REWRITE_TAC[TAUT
   `a /\ b /\ c /\ d /\ e ==> f <=> c /\ d /\ e ==> a /\ b ==> f`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[SUM_CONST] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h2") (LABEL_TAC "h3")) THEN
  SUBGOAL_THEN
   `beal_asym_le (u:(I)net)
      (\i. sum (A:C->bool) (\a. sum (J:D->bool) (\j. (g:D->real) j)))
      (\i. sum A (\a. sum J (\j. cp j i + cp j i - cd j i)))`
  MP_TAC THENL
   [ASM_SIMP_TAC[BEAL_ASYM_LE_SUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CONST; SUM_ADD; SUM_SUB; ETA_AX] THEN
  DISCH_THEN(LABEL_TAC "h4") THEN
  USE_THEN "h1" (fun h1 -> USE_THEN "h2" (fun h2 ->
  USE_THEN "h3" (fun h3 -> USE_THEN "h4" (fun h4 ->
    BEAL_ASYM_LINARITH_TAC[h1; h2; h3; h4])))));;

(* The price bound for the width step in one laboratory *)
let BEAL_WIDTH_RUN_STEP = prove
 (`!(k:K ring) v (Z:beal_sm) D P A r.
        beal_sm_scaled_model k v (&0) Z /\
        beal_sm_window_laws k v (&0) Z /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        beal_segre_saturated (beal_sm_series Z)
        ==> beal_asym_le (beal_sm_uu Z)
              (\z. beal_pc_read_cost (beal_sm_series Z)
                     (\z. beal_packet_env A (beal_width_run_old k P r))
                     (beal_wp_test_read k v (&0) Z
                        (beal_packet_env A (beal_width_run_old k P r))
                        (beal_width_run_base k P A r)) z +
                   &(CARD A) *
                   beal_width_setup_total_gain k P (beal_width_run_hh r))
              (beal_pc_read_cost (beal_sm_series Z)
                 (\z. beal_packet_env A (beal_width_run_large k D P r))
                 (beal_wp_test_read k v (&0) Z
                    (beal_packet_env A (beal_width_run_large k D P r))
                    (beal_wp_test_add (beal_width_run_core k D P A r)
                                      (beal_width_run_reserve k D P A r))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RUN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_NONNEG) THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RUN_LEFT) THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RUN_RIGHT) THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RUN_MIDDLE) THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_RUN_INTERP_PATH) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_WIDTH_RUN_STEP_INTERP_COST) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_RUN_PATH; BEAL_WIDTH_RUN_INDEPENDENT;
     BEAL_WIDTH_PURE_DIGITS; BEAL_WIDTH_PURE_PLUS; BEAL_WP_TEST_READ;
     BEAL_WP_TEST_ADD; BEAL_WIDTH_RUN_CORE; BEAL_WIDTH_RUN_RESERVE;
     BEAL_WIDTH_RES_FINITE; BEAL_WIDTH_LOW_V];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_SM_SERIES_U] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_TWICE) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `Z:beal_sm`; `D:num`; `P:beal_width_setup`;
    `A:idx->bool`; `r:beal_width_run`;
    `(\i. beal_width_pure_plus (beal_sm_series (Z:beal_sm))
            (beal_width_setup_angle P) (beal_width_setup_n P i)
            (beal_width_res (k:K ring)
               (beal_width_low_v (beal_width_setup_l P) i))
            (beal_width_run_hh (r:beal_width_run))):
      idx->beal_sm_world->
      beal_sm_value->bool`] BEAL_WIDTH_RUN_COST_INDEPENDENT) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_PURE_PLUS; BEAL_WIDTH_RES_FINITE; BEAL_WIDTH_LOW_V] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `Z:beal_sm`; `D:num`; `P:beal_width_setup`;
    `A:idx->bool`; `r:beal_width_run`;
    `(\i. beal_width_pure_digits (beal_sm_series (Z:beal_sm))
            (beal_width_setup_angle P) (beal_width_setup_n P i)
            (beal_width_res (k:K ring)
               (beal_width_low_v (beal_width_setup_l P) i))
            (beal_width_setup_bump P
               (beal_width_run_hh (r:beal_width_run)) i)):
      idx->beal_sm_world->
      beal_sm_value->bool`] BEAL_WIDTH_RUN_COST_INDEPENDENT) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_PURE_DIGITS; BEAL_WIDTH_RES_FINITE; BEAL_WIDTH_LOW_V] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun h1 ->
    let th1 = REWRITE_RULE[ETA_AX] (MATCH_MP BEAL_WIDTH_RUN_STEP_SUMS h1) in
    FIRST_ASSUM(fun h2 ->
      let th2 = MATCH_MP th1 h2 in
      FIRST_ASSUM(fun h3 -> MP_TAC(MATCH_MP th2 h3)))) THEN
  REWRITE_TAC[beal_width_setup_total_gain] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_width_gain] THEN MATCH_MP_TAC BEAL_WIDTH_RUN_STEP_PAIR THEN CONJ_TAC
    THENL
   [ASM_SMT_TAC[BEAL_WIDTH_PURE_VAL_LE; BEAL_SM_SERIES_U; ETA_AX;
     BEAL_WIDTH_RES_FIELD; BEAL_WIDTH_RES_FINITE; BEAL_WIDTH_LOW_V];
    MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`;
      `beal_width_setup_angle (P:beal_width_setup)`;
      `beal_width_setup_n (P:beal_width_setup) i`;
      `beal_width_res (k:K ring) (beal_width_low_v (beal_width_setup_l P) i)`;
      `beal_width_setup_bump (P:beal_width_setup)
         (beal_width_run_hh (r:beal_width_run)) i`]
     BEAL_WIDTH_PURE_COST_DIGITS) THEN
    ASM_SIMP_TAC[BEAL_SM_SERIES_U; ETA_AX; beal_width_spent;
      beal_width_setup_bump; BEAL_WIDTH_CAP_NONNEG; BEAL_WIDTH_RES_FIELD;
      BEAL_WIDTH_RES_FINITE; BEAL_WIDTH_LOW_V]]);;

type_invention_error := false;;
