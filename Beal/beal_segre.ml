(* ========================================================================= *)
(* Finite-field Segre saturation (beal_segre_saturated of                    *)
(* Beal/beal_segre_laws.ml) for the series of every scaled model whose test  *)
(* price agrees with the cold price of a pricing system on the tests made of *)
(* taps: the taps of a convolution gate over a finite field F are the        *)
(* reading of a test of taps modulo the characteristic (through an additive  *)
(* embedding of F into a power of O_K / p), the cold price of that test is   *)
(* its warm price at a place above the characteristic, and the warm prices   *)
(* are simulated by scaled models with kappa = 1, where the thermal bound    *)
(* BEAL_SEGRE_THERMAL of Beal/beal_segre_thermal.ml holds.                   *)
(*                                                                           *)
(* The theorems: BEAL_SEGRE_ENCODE, BEAL_SEGRE_MASK_TEST,                    *)
(* BEAL_SEGRE_STANDARD, BEAL_SEGRE_TEST, BEAL_SEGRE_SATURATED.               *)
(* This file proves none of the laws: the Segre bound is a theorem of        *)
(* Beal/beal_degree_segre.ml. The proof of BEAL_SEGRE_SATURATED cites the    *)
(* profile laws (BEAL_PROFILES_LAWS); the Bose laws and the Segre bound      *)
(* enter through BEAL_SEGRE_THERMAL.                                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The number field is k:K ring with number_field k (in                    *)
(*   BEAL_SEGRE_SATURATED it is part of beal_wp_system). The finite field F  *)
(*   is ff:(idx)ring with field ff /\ FINITE (ring_carrier ff), the form of  *)
(*   beal_segre_saturated; its characteristic is p with prime p /\           *)
(*   ring_char ff = p.                                                       *)
(* - O_K / p is the residue ring on codes beal_stap_mod_ring k p             *)
(*   (Beal/beal_sector_tap_support_mod_o.ml) and its power n the group       *)
(*   beal_ix_pi_group (ixnums n) (\j. ring_additive_group                    *)
(*   (beal_stap_mod_ring k p)) (Beal/beal_lib_ix.ml; the family of the law   *)
(*   BEAL_PC_WORLD_HAS_MASK_PI at J = ixnums n); an injective additive map e *)
(*   of F into it is group_monomorphism (ring_additive_group ff,..) e.       *)
(* - An environment is A:beal_env with a finite nonempty carrier; a test is  *)
(*   ta:beal_wp_test with beal_wp_test k A ta, that it is made of taps is    *)
(*   beal_wp_test_taps ta, its reading is beal_wp_test_read k v kappa Z A    *)
(*   ta, its test price is beal_sm_test_price k v kappa Z A ta               *)
(*   (Beal/beal_window_price_read.ml); the readings are readings of          *)
(*   beal_sm_series Z on the constant family \z. A.                          *)
(* - The mask on the constant family of F is beal_pc_probe_mask (series)     *)
(*   (beal_cut_i c) (\z. ring_additive_group ff) (beal_cut_j c) (vec 0)      *)
(*   (beal_cone_up t); the constant family of f is \z. f.                    *)
(* - A pricing system is P:beal_wp_system with the hypothesis                *)
(*   beal_wp_system (:B) (:I) k P (head of                                   *)
(*   Beal/beal_window_price_system.ml); its cold price is                    *)
(*   beal_wp_system_c P; agreement on the tests made of taps is              *)
(*   beal_wp_test_price_same_taps k.                                         *)
(* - The constant with the standard part of x is \i. beal_asym_st u x; an    *)
(*   equation of costs is beal_asym_eq.                                      *)
(* - THE TYPES OF THE SCALED MODELS. In BEAL_SEGRE_MASK_TEST and             *)
(*   BEAL_SEGRE_TEST the quantifier over Z under the existential ranges over *)
(*   the scaled models Z:beal_sm of one pair of types B, I (the statement is *)
(*   polymorphic in them, but each instance has its own witness).            *)
(*   Accordingly BEAL_SEGRE_SATURATED is stated for a scaled model Z over    *)
(*   the phantom types (:B) (:I) of the system P: its proof uses the test at *)
(*   Z and at the laboratories of the warm transfer of P, which have the     *)
(*   phantom types. This is the form in which it is used (in                 *)
(*   Beal/beal_calibration_calibrate.ml, as the saturation hypothesis of     *)
(*   BEAL_WIDTH_OF_SATURATED: the scaled models of the cold transfer of P).  *)
(*   A statement for a scaled model of other types would need the test of    *)
(*   BEAL_SEGRE_MASK_TEST and BEAL_SEGRE_TEST at two pairs of types at once. *)
(* - BEAL_SEGRE_MASK_TEST: the map f is typed into the carrier of ff on the  *)
(*   carrier of A; BEAL_SEGRE_STANDARD is stated for a series L.             *)
(* Inputs: Beal/beal_segre_laws.ml (beal_segre_env, beal_segre_taps,         *)
(* beal_segre_saturated, BEAL_SEGRE_TYPED);                                  *)
(* Beal/beal_window_price_system.ml (the system: BEAL_WP_SYSTEM_W_TRANSFER,  *)
(* BEAL_WP_SYSTEM_TAPS; through it Beal/beal_window_price_read.ml:           *)
(* beal_wp_test_read, BEAL_WP_TEST_READ_SUM, BEAL_WP_TEST_READ_TAP,          *)
(* beal_sm_test_price; Beal/beal_window_price_test.ml: BEAL_WP_TAP_MK,       *)
(* BEAL_WP_TEST_TAP, the sums of tests;                                      *)
(* Beal/beal_sector_tap_definitions.ml: beal_pc_read_tap_mod and             *)
(* BEAL_PC_READ_TAP_MOD_NE_ZERO, the residue rings on codes);                *)
(* Beal/beal_profile_rules.ml; Beal/beal_degree_degree_bound.ml;             *)
(* Beal/beal_segre_thermal.ml (BEAL_SEGRE_THERMAL); Beal/beal_segre_read.ml  *)
(* (BEAL_SEGRE_TYPED_OUTPUT); Tensor/tr_arith_place_below.ml                 *)
(* (TR_ARITH_P_PLACES_NONEMPTY, TR_ARITH_MEM_P_PLACES; it is in the          *)
(* prelude); Beal/beal_degree_segre.ml (the Segre bound, used through        *)
(* BEAL_SEGRE_THERMAL); Beal/beal_bose_existence.ml (the Bose laws) and      *)
(* Beal/beal_profile_existence.ml (the profile laws); no load cycle arises.  *)
(* Used in Beal/beal_calibration_calibrate.ml (BEAL_SEGRE_SATURATED, as the  *)
(* saturation hypothesis of BEAL_WIDTH_OF_SATURATED).                        *)
(* Lemmas for BEAL_SEGRE_ENCODE: BEAL_SEGRE_ENC_MOD_CHAR (the residue ring   *)
(* modulo a prime p has characteristic p), BEAL_SEGRE_ENC_PRIME_MAP (an      *)
(* additive injection between the prime subrings of two rings of one         *)
(* characteristic), BEAL_SEGRE_ENC_COORDS (additive coordinates of a finite  *)
(* field in a basis over its prime subring; Library/fieldtheory.ml:          *)
(* FINITE_EXTENSION_BASIS, RING_SPAN_FINITE, RING_INDEPENDENT_FINITE_EQ).    *)
(* BEAL_SEGRE_CMP_GROUPS of Beal/beal_segre_comparison.ml and                *)
(* BEAL_SEGRE_THM_ALPHA_CONV of Beal/beal_segre_thermal.ml are used.         *)
(* Proofs. BEAL_SEGRE_ENCODE: the coordinates in a basis over the prime      *)
(* subring, each sent to the residue ring through the two isomorphisms with  *)
(* the integers modulo p; BEAL_SEGRE_MASK_TEST: the readings are compared    *)
(* through BEAL_PC_READ_EXT (the signals agree on the carrier of A only);    *)
(* BEAL_SEGRE_SATURATED: the window laws of the laboratories are             *)
(* BEAL_PROFILES_LAWS, and BEAL_SEGRE_THERMAL is applied.                    *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_segre_laws.ml";;
needs "Beal/beal_window_price_system.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_degree_degree_bound.ml";;
needs "Beal/beal_segre_thermal.ml";;
needs "Beal/beal_segre_read.ml";;
needs "Beal/beal_degree_segre.ml";;
needs "Beal/beal_bose_existence.ml";;        (* the Bose laws *)
needs "Beal/beal_profile_existence.ml";;     (* the profile laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lemmas for BEAL_SEGRE_ENCODE.                                             *)
(* ------------------------------------------------------------------------- *)

(* The residue ring modulo a prime p has characteristic p *)
let BEAL_SEGRE_ENC_MOD_CHAR = prove
 (`!(k:K ring) p.
        number_field k /\ prime p
        ==> ring_char (beal_stap_mod_ring k p) = p`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `M = beal_stap_mod_ring (k:K ring) p` THEN
  SUBGOAL_THEN `ring_of_num (M:(idx)ring) p = ring_0 M` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_STAP_MOD_MAP; RING_HOMOMORPHISM_RING_OF_NUM;
     BEAL_STAP_MOD_MAP_EQ_ZERO; RING_OF_NUM; ring_of_integers;
     RING_OF_NUM_SUBRING_GENERATED; RING_DIVIDES_REFL; PRIME_GE_2];
    ALL_TAC] THEN
  ASM_SMT_TAC[TRIVIAL_RING_HAS_SIZE_1; HAS_SIZE; BEAL_STAP_MOD_RING_CARD;
    BEAL_RESIDUE_MOD_O_CARD; EXP_1; LE_EXP; number_field; EXTENSION_DEGREE_EQ_0;
    FINITE_IMP_FIELD_EXTENSION; RING_OF_NUM_EQ_0; RING_CHAR_EQ_1; prime;
      PRIME_GE_2]);;

(* A map between the prime subrings of two rings of the same characteristic, *)
(* additive and injective                                                    *)
let BEAL_SEGRE_ENC_PRIME_MAP = prove
 (`!(r:A ring) (s:B ring).
        ring_char r = ring_char s
        ==> ?th. (!y. th y IN ring_carrier s) /\
                 (!y y'. y IN ring_carrier (subring_generated r
                              {ring_of_int r n | n IN (:int)}) /\
                         y' IN ring_carrier (subring_generated r
                              {ring_of_int r n | n IN (:int)})
                         ==> th (ring_add r y y') =
                             ring_add s (th y) (th y')) /\
                 (!y y'. y IN ring_carrier (subring_generated r
                              {ring_of_int r n | n IN (:int)}) /\
                         y' IN ring_carrier (subring_generated r
                              {ring_of_int r n | n IN (:int)}) /\
                         th y = th y'
                         ==> y = y')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_ISOMORPHISM_PRIME_SUBRING) THEN
  MP_TAC(ISPEC `s:B ring` RING_ISOMORPHISM_PRIME_SUBRING) THEN
  ASM_REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  ABBREV_TAC `zq = integer_mod_ring (ring_char (s:B ring))` THEN
  ABBREV_TAC
   `kr = subring_generated (r:A ring) {ring_of_int r n | n IN (:int)}` THEN
  ABBREV_TAC
   `ks = subring_generated (s:B ring) {ring_of_int s n | n IN (:int)}` THEN
  DISCH_THEN(X_CHOOSE_THEN `g':B->int` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\y:A. ring_of_int (s:B ring) (g y)` THEN
  REWRITE_TAC[RING_OF_INT] THEN
  SUBGOAL_THEN
   `!y:A. y IN ring_carrier kr ==> (g:A->int) y IN ring_carrier zq`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (kr:A ring,zq:int ring) g` THEN
    REWRITE_TAC[ring_homomorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; SUBRING_GENERATED]);;

(* A finite field has a finite basis over its prime subring; the coordinates *)
(* are additive and determine the element *)
let BEAL_SEGRE_ENC_COORDS = prove
 (`!(ff:A ring).
        field ff /\ FINITE (ring_carrier ff)
        ==> ?(b:A->bool) crd.
              FINITE b /\
              (!x v. x IN ring_carrier ff /\ v IN b
                     ==> crd x v IN
                         ring_carrier (subring_generated ff
                            {ring_of_int ff n | n IN (:int)})) /\
              (!x y v. x IN ring_carrier ff /\ y IN ring_carrier ff /\ v IN b
                       ==> crd (ring_add ff x y) v =
                           ring_add ff (crd x v) (crd y v)) /\
              (!x y. x IN ring_carrier ff /\ y IN ring_carrier ff /\
                     (!v. v IN b ==> crd x v = crd y v)
                     ==> x = y)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `k0 = subring_generated (ff:A ring) {ring_of_int ff n | n IN (:int)}` THEN
  SUBGOAL_THEN `prime (ring_char (ff:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k0:A ring,ff) I` ASSUME_TAC THENL
   [EXPAND_TAC "k0" THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_FROM_PRIME_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `k0:A ring`; `ff:A ring`]
    FINITE_EQ_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[FINITE_EXTENSION_BASIS; ring_basis; ring_spanning] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field (k0:A ring) /\ ring_homomorphism (k0,ff) (I:A->A) /\
    ring_add k0 = ring_add ff /\
    (!a:A. a IN ring_carrier k0 ==> a IN ring_carrier ff)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism; SUBRING_GENERATED;
     RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `k0:A ring`; `ff:A ring`; `b:A->bool`]
    RING_SPAN_FINITE) THEN
  MP_TAC(ISPECL [`I:A->A`; `k0:A ring`; `ff:A ring`; `b:A->bool`]
    RING_INDEPENDENT_FINITE_EQ) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(LABEL_TAC "span") THEN
  (* the coordinates crd of an element in the basis b *)
  SUBGOAL_THEN
   `?crd:A->A->A.
        !x. x IN ring_carrier ff
            ==> (!v. v IN b ==> crd x v IN ring_carrier k0) /\
                x = ring_sum ff b (\v. ring_mul ff (crd x v) v)`
  (X_CHOOSE_TAC `crd:A->A->A`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_MESON_TAC[];
    REMOVE_THEN "span" (K ALL_TAC)] THEN
  SUBGOAL_THEN `!v:A. v IN b ==> v IN ring_carrier ff` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`b:A->bool`; `crd:A->A->A`] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`(crd:A->A->A) (ring_add ff x y)`;
      `\v:A. ring_add ff ((crd:A->A->A) x v) (crd y v)`] o
     check (fun th -> is_forall(concl th) &&
       (try fst(dest_var(fst(dest_forall(concl th)))) = "c"
        with Failure _ -> false))) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN(MP_TAC o SPEC `v:A`) THEN ASM_REWRITE_TAC[]] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`ff:A ring`; `\v:A. ring_mul ff ((crd:A->A->A) x v) v`;
        `\v:A. ring_mul ff ((crd:A->A->A) y v) v`; `b:A->bool`]
       RING_SUM_ADD) THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      MATCH_MP_TAC(MESON[]
       `(s:A) = s' /\ a = x ==> s = a ==> x = s'`) THEN
      ASM_SMT_TAC[RING_SUM_EQ; RING_ADD_RDISTRIB; RING_ADD];
      ASM_SMT_TAC[RING_ADD]];
    ASM_SMT_TAC[RING_SUM_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The taps over a finite field as a test of taps modulo the characteristic. *)
(* ------------------------------------------------------------------------- *)

(* An injective additive map of F into a power of the integers of K modulo p *)
let BEAL_SEGRE_ENCODE = prove
 (`!(k:K ring) (ff:(idx)ring) (p:num).
        number_field k /\ field ff /\ FINITE (ring_carrier ff) /\
        prime p /\ ring_char ff = p
        ==> ?(n:num) e.
                group_monomorphism
                  (ring_additive_group ff,
                   beal_ix_pi_group (ixnums n)
                     (\j. ring_additive_group (beal_stap_mod_ring k p))) e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `M = beal_stap_mod_ring (k:K ring) p` THEN
  SUBGOAL_THEN `ring_char (M:(idx)ring) = p` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_ENC_MOD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ff:(idx)ring`; `M:(idx)ring`] BEAL_SEGRE_ENC_PRIME_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `th:idx->idx` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "thinj")))) THEN
  MP_TAC(ISPEC `ff:(idx)ring` BEAL_SEGRE_ENC_COORDS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "crdinj")))) THEN
  MP_TAC(ISPECL [`b:idx->bool`; `CARD(b:idx->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `be:num->idx`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "index"))) THEN
  ABBREV_TAC `n = CARD(b:idx->bool)` THEN
  ABBREV_TAC `J = ixnums n` THEN
  SUBGOAL_THEN `FINITE (J:idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[TR_BASIC_FINITE_IXNUMS]; ALL_TAC] THEN
  ABBREV_TAC `nm = \j:idx. @i:num. j = Ixn i` THEN
  SUBGOAL_THEN `!i:num. (nm:idx->num) (Ixn i) = i` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j:idx. j IN J ==> (be:num->idx) (nm j) IN b` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXNUMS];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`;
    `\x:idx. ixfun J (\j:idx. (th:idx->idx)
                 ((crd:idx->idx->idx) x ((be:num->idx) (nm j))))`] THEN
  REMOVE_THEN "crdinj" (fun crdinj -> REMOVE_THEN "thinj" (fun thinj ->
  ASM_SIMP_TAC[group_monomorphism; GROUP_HOMOMORPHISM;
               BEAL_IX_PI_GROUP_COMPONENTS; RING_ADDITIVE_GROUP;
               SUBSET; FORALL_IN_IMAGE; TR_BASIC_IXFUN_IN_IXPI;
               TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC crdinj THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:idx` THEN DISCH_TAC THEN
  REMOVE_THEN "index" (MP_TAC o SPEC `v:idx`) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Ixn m`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXNUMS];
    ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC thinj THEN
  ASM_SIMP_TAC[])));;

let BEAL_SEGRE_MASK_TEST = prove
 (`!(k:K ring) (ff:(idx)ring) (p:num) (A:beal_env) c f t.
        number_field k /\ field ff /\ FINITE (ring_carrier ff) /\
        prime p /\ ring_char ff = p /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!x. x IN beal_cone_env_carrier A ==> f x IN ring_carrier ff) /\
        beal_cone_env_typed A (beal_cut_i c) f
        ==> ?ta. beal_wp_test k A ta /\ beal_wp_test_taps ta /\
                 !v kappa (Z:beal_sm).
                    beal_sm_scaled_model k v kappa Z
                    ==> beal_wp_test_read k v kappa Z A ta =
                        beal_pc_probe_read (beal_sm_series Z) (beal_cut_i c)
                          (\z. ring_additive_group ff) (\z. A)
                          (beal_pc_probe_mask (beal_sm_series Z)
                             (beal_cut_i c) (\z. ring_additive_group ff)
                             (beal_cut_j c) (vec 0) (beal_cone_up t))
                          (\z. f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_ENCODE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; group_monomorphism] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `e:idx->idx`] THEN
  ABBREV_TAC `M = beal_stap_mod_ring (k:K ring) p` THEN
  ABBREV_TAC `J = ixnums m` THEN
  SUBGOAL_THEN `FINITE (J:idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[TR_BASIC_FINITE_IXNUMS]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (ring_carrier (M:(idx)ring))` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN ASM_SIMP_TAC[BEAL_STAP_MOD_RING_FINITE]; ALL_TAC] THEN
  ABBREV_TAC
   `G = beal_ix_pi_group J (\j:idx. ring_additive_group (M:(idx)ring))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier ff
        ==> (e:idx->idx) x IN ixpi J (\j:idx. ring_carrier (M:(idx)ring))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    EXPAND_TAC "G" THEN
    ASM_SIMP_TAC[BEAL_IX_PI_GROUP; RING_ADDITIVE_GROUP; SUBSET;
                 FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(GEN `y:idx` (ISPECL [`k:K ring`; `p:num`; `y:idx`]
    BEAL_STAP_MOD_MAP_SURJECTIVE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `lf:idx->K` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN
   `!a (j:idx). a IN beal_cone_env_carrier A /\ j IN J
          ==> ixapp J ((e:idx->idx) (f a)) j IN ring_carrier (M:(idx)ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  ABBREV_TAC
   `ts = \j:idx. beal_wp_tap_mk A c
                   (\x:idx. (lf:idx->K) (ixapp J ((e:idx->idx) (f x)) j)) p` THEN
  POP_ASSUM(LABEL_TAC "ts") THEN
  SUBGOAL_THEN
   `!j:idx. j IN J ==> beal_wp_tap (k:K ring) A ((ts:idx->beal_wp_tap) j)`
  (LABEL_TAC "tap") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "ts" THEN
    MATCH_MP_TAC BEAL_WP_TAP_MK THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`A:beal_env`; `beal_cut_i c`; `f:idx->idx`;
      `\a:idx. (lf:idx->K) (ixapp J ((e:idx->idx) a) (j:idx))`]
     BEAL_CONE_ENV_TYPED_POST) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:idx. j IN J
        ==> beal_wp_test (k:K ring) A
              (beal_wp_test_tap ((ts:idx->beal_wp_tap) j) t)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_TEST_TAP]; ALL_TAC] THEN
  EXISTS_TAC
   `beal_wp_test_sum (k:K ring) A J
      (\j. beal_wp_test_tap ((ts:idx->beal_wp_tap) j) t)` THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SUM; beal_wp_test_taps; BEAL_WP_TEST_ALL_SUM;
    BEAL_WP_TEST_ALL_TAP] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_READ_SUM] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN
   `!j:idx. j IN J
        ==> beal_wp_tap_cut ((ts:idx->beal_wp_tap) j) = c /\
            beal_wp_tap_m (ts j) = p /\
            (!a. a IN beal_cone_env_carrier A
                 ==> beal_stap_mod_map (k:K ring) p (beal_wp_tap_x (ts j) a) =
                     ixapp J ((e:idx->idx) (f a)) j) /\
            beal_cone_env_typed A (beal_cut_i c) (beal_wp_tap_x (ts j))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    REMOVE_THEN "tap" (MP_TAC o SPEC `j:idx`) THEN
    ASM_REWRITE_TAC[beal_wp_tap] THEN
    EXPAND_TAC "ts" THEN ASM_SIMP_TAC[BEAL_WP_TAP_MK_CLAUSES; RESTRICTION];
    ALL_TAC] THEN
  REMOVE_THEN "ts" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `beal_pc_groups (\z:beal_sm_iota. ring_additive_group (ff:(idx)ring)) /\
    beal_pc_groups (\z:beal_sm_iota. ring_additive_group (M:(idx)ring)) /\
    beal_pc_envs (\z:beal_sm_iota. (A:beal_env))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_pc_envs; BEAL_SEGRE_CMP_GROUPS];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_EXT THEN
  MAP_EVERY EXISTS_TAC
   [`beal_sm_series (Z:beal_sm)`; `\z:beal_sm_iota. (A:beal_env)`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_FSUP; BEAL_WP_TEST_READ];
    ASM_SIMP_TAC[BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP; BEAL_PC_PROBE_MASK];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pc_val] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_FINSET_SUP; beal_pc_val; BEAL_WP_TEST_READ_TAP;
    beal_wp_tap_read; BEAL_PC_READ_TAP_MOD_NE_ZERO; BEAL_PC_WORLD_SEES_READ;
    BEAL_PC_PROBE_MASK; RING_ADDITIVE_GROUP; BEAL_CONE_ENV_TYPED_POST; ETA_AX;
    EVENTUALLY_TRUE] THEN
  SUBGOAL_THEN `beal_pc_groups (\z:beal_sm_iota. (G:(idx)group))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_groups; BEAL_IX_PI_GROUP; TR_BASIC_FINITE_IXPI];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM BEAL_PC_WORLD_HAS_MASK_PI; BEAL_CUT_LE; RING_ADDITIVE_GROUP;
    beal_pc_val] THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC BEAL_PC_WORLD_HAS_MASK_OF_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC
     [`\z:beal_sm_iota. (G:(idx)group)`; `\z:beal_sm_iota. (e:idx->idx)`] THEN
    ASM_SMT_TAC[BEAL_CUT_LE; RING_ADDITIVE_GROUP; beal_pc_val;
      ALWAYS_EVENTUALLY];
    DISCH_THEN(MP_TAC o SPECL
     [`\z:beal_sm_iota. (G:(idx)group)`; `\z:beal_sm_iota. (e:idx->idx)`] o
     MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_WORLD_HAS_MASK_MAP)) THEN
    ASM_SIMP_TAC[BEAL_CUT_LE]]);;

let BEAL_SEGRE_STANDARD = prove
 (`!(L:beal_series) g (n:num) t (ff:(idx)ring).
        beal_pc_series L /\ field ff /\ FINITE (ring_carrier ff)
        ==> beal_asym_eq (FST L)
              (\i. beal_asym_st (FST L)
                     (beal_pc_read_cost L
                        (\i. beal_segre_env g n (ring_carrier ff))
                        (beal_segre_taps L g n ff t)))
              (beal_pc_read_cost L
                 (\i. beal_segre_env g n (ring_carrier ff))
                 (beal_segre_taps L g n ff t))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `X = \i:I. ring_additive_group (ff:(idx)ring)` THEN
  ABBREV_TAC `A = \i:I. beal_segre_env g n (ring_carrier (ff:(idx)ring))` THEN
  SUBGOAL_THEN `beal_pc_groups (X:I->(idx)group)` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN
    ASM_SIMP_TAC[BEAL_SEGRE_CMP_GROUPS];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_pc_envs (A:I->beal_env)` ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN
    ASM_SIMP_TAC[BEAL_SEGRE_ENVS; RING_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = beal_pc_probe_mask (L:beal_series) (beal_angle_all g) X
          (beal_angle_mid g) (vec 0) (beal_cone_up t)` THEN
  SUBGOAL_THEN `beal_pc_probe (L:beal_series) (beal_angle_all g) X P`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SIMP_TAC[BEAL_PC_PROBE_MASK]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_segre_taps (L:beal_series) g n ff t =
    beal_pc_read_fsup L A {k:num | k < 2 * n - 1}
      (\k. beal_pc_probe_read L (beal_angle_all g) X A P
             (\i x. beal_segre_coeff ff n (beal_segre_dec n x) k))`
  (LABEL_TAC "taps") THENL
   [ASM_SIMP_TAC[beal_segre_taps; beal_segre_outputs];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:num. beal_pc_read (L:beal_series) A
              (beal_pc_probe_read L (beal_angle_all g) X A P
                 (\i x. beal_segre_coeff ff n (beal_segre_dec n x) k))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP; BEAL_SEGRE_COEFF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_read (L:beal_series) A (beal_segre_taps L g n ff t) /\
    beal_pc_read L A (beal_pc_read_bot L A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_READ_BOT; BEAL_PC_READ_FSUP; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  ABBREV_TAC
   `E0 = beal_cone_sector_width (beal_angle_mid g)
           (\r. max (beal_cone_temp r (beal_cone_up t) -
                     beal_cone_temp r (vec 0)) (&0)) *
         lib_rlog(&(CARD(ring_carrier (ff:(idx)ring))))` THEN
  SUBGOAL_THEN
   `beal_asym_eq (FST (L:beal_series))
      (beal_pc_probe_defect L (beal_angle_all g) X P
         (beal_pc_probe_tap L (beal_angle_all g) X (vec 0)))
      (\i. E0)`
  (LABEL_TAC "E0") THENL
   [ASM_SIMP_TAC[GSYM BEAL_PC_PROBE_FOCUS_TAP; BEAL_ANGLE_MID_LE] THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[beal_pc_probe_mask] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_PROBE_DEFECT_FOCUS o
      lhand o snd) THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_TAP; BEAL_ANGLE_MID_LE] THEN
    DISCH_THEN(MATCH_MP_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_ASYM_EQ_TRANS)) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_PROBE_DEFECT_TAP o
      lhand o snd) THEN
    EXPAND_TAC "X" THEN ASM_SIMP_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_ASYM_CONST_ST_OF_NONNEG THEN
  EXISTS_TAC `&(CARD {k:num | k < 2 * n - 1}) * E0` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_pc_series];
    MATCH_MP_TAC BEAL_PC_READ_COST_NONNEG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `A:I->beal_env`; `{k:num | k < 2 * n - 1}`;
    `\k:num. beal_pc_probe_read (L:beal_series) (beal_angle_all g) X A P
             (\i x. beal_segre_coeff ff n (beal_segre_dec n x) k)`;
    `\k:num. beal_pc_read_bot (L:beal_series) A`;
    `\k:num. beal_pc_probe_defect (L:beal_series) (beal_angle_all g) X P
         (beal_pc_probe_tap L (beal_angle_all g) X (vec 0))`]
   BEAL_PC_READ_UB_FINSET_SUP) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_PC_PROBE_READ_UB_BOT THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "X" THEN REWRITE_TAC[RING_ADDITIVE_GROUP; BEAL_SEGRE_COEFF];
      EXPAND_TAC "A" THEN
      ASM_SIMP_TAC[BEAL_SEGRE_TYPED_OUTPUT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_read_fsup (L:beal_series) A {k:num | k < 2 * n - 1}
      (\k. beal_pc_read_bot L A) = beal_pc_read_bot L A`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_pc_read_fsup; FUN_EQ_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "taps" (SUBST1_TAC o SYM) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c /\ d ==> e <=> d /\ a /\ b /\ c ==> e`]
   BEAL_PC_READ_UB_COST))) THEN
  ASM_SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PC_READ_COST_BOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "E0" (MP_TAC o SPEC `&(CARD {k:num | k < 2 * n - 1})` o
    MATCH_MP BEAL_ASYM_EQ_LMUL) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_SEGRE_TEST = prove
 (`!(k:K ring) (ff:(idx)ring) (p:num) g (n:num) t.
        number_field k /\ field ff /\ FINITE (ring_carrier ff) /\
        prime p /\ ring_char ff = p
        ==> ?ta. beal_wp_test k (beal_segre_env g n (ring_carrier ff)) ta /\
                 beal_wp_test_taps ta /\
                 !v kappa (Z:beal_sm).
                    beal_sm_scaled_model k v kappa Z
                    ==> beal_asym_eq (beal_sm_uu Z)
                          (\z. beal_sm_test_price k v kappa Z
                                 (beal_segre_env g n (ring_carrier ff)) ta)
                          (beal_pc_read_cost (beal_sm_series Z)
                             (\z. beal_segre_env g n (ring_carrier ff))
                             (beal_segre_taps (beal_sm_series Z) g n ff t))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `A = beal_segre_env g n (ring_carrier (ff:(idx)ring))` THEN
  ABBREV_TAC `c = beal_cut_mk (beal_angle_all g) (beal_angle_mid g)` THEN
  SUBGOAL_THEN
   `beal_cut_i c = beal_angle_all g /\ beal_cut_j c = beal_angle_mid g`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CUT_MK; BEAL_ANGLE_MID_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {})`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`g:beal_angle`; `n:num`;
                   `\i:num. ring_carrier (ff:(idx)ring)`] BEAL_SEGRE_ENVS) THEN
    ASM_REWRITE_TAC[RING_CARRIER_NONEMPTY; beal_pc_envs];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?ts:num->beal_wp_test.
       !j. beal_wp_test (k:K ring) A (ts j) /\ beal_wp_test_taps (ts j) /\
           !v kappa (Z:beal_sm).
              beal_sm_scaled_model k v kappa Z
              ==> beal_wp_test_read k v kappa Z A (ts j) =
                  beal_pc_probe_read (beal_sm_series Z) (beal_cut_i c)
                    (\z. ring_additive_group ff) (\z. A)
                    (beal_pc_probe_mask (beal_sm_series Z)
                       (beal_cut_i c) (\z. ring_additive_group ff)
                       (beal_cut_j c) (vec 0) (beal_cone_up t))
                    (\z x. beal_segre_coeff ff n (beal_segre_dec n x) j)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[BEAL_SEGRE_MASK_TEST;
     BEAL_SEGRE_COEFF; BEAL_SEGRE_TYPED];
    ALL_TAC] THEN
  EXISTS_TAC
   `beal_wp_test_sum (k:K ring) A {j:num | j < 2 * n - 1} ts` THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SUM; beal_wp_test_taps; BEAL_WP_TEST_ALL_SUM;
    FINITE_NUMSEG_LT] THEN
  ASM_REWRITE_TAC[GSYM beal_wp_test_taps] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_SM_TEST_PRICE_COST;
    BEAL_WP_TEST_READ_SUM; FINITE_NUMSEG_LT] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `g:beal_angle`; `n:num`; `t:real`;
    `ff:(idx)ring`] BEAL_SEGRE_STANDARD) THEN
  ASM_REWRITE_TAC[BEAL_SM_SERIES_U; beal_segre_taps; beal_segre_outputs] THEN
  ASM_SMT_TAC[BEAL_SM_SERIES]);;

(* ------------------------------------------------------------------------- *)
(* Saturation.                                                               *)
(* ------------------------------------------------------------------------- *)

(* Finite-field Segre saturation for any lab whose bill agrees with the      *)
(* system's cold bill on pure tap tests                                      *)
let BEAL_SEGRE_SATURATED = prove
 (`!(k:K ring) (P:beal_wp_system) v kappa (Z:beal_sm).
        beal_wp_system (:B) (:I) k P /\
        beal_sm_scaled_model k v kappa Z /\
        beal_wp_test_price_same_taps k (beal_sm_test_price k v kappa Z)
                                     (beal_wp_system_c P)
        ==> beal_segre_saturated (beal_sm_series Z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_segre_saturated; BEAL_SM_SERIES_U] THEN
  MAP_EVERY X_GEN_TAC
   [`g:beal_angle`; `n:num`; `ff:(idx)ring`; `t:real`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_SYSTEM_NUMBER_FIELD) THEN
  ABBREV_TAC `p = ring_char (ff:(idx)ring)` THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`] TR_ARITH_P_PLACES_NONEMPTY) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; TR_ARITH_MEM_P_PLACES] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:K->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_TEST) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `A = beal_segre_env g n (ring_carrier (ff:(idx)ring))` THEN
  DISCH_THEN(X_CHOOSE_THEN `ta:beal_wp_test` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "price")))) THEN
  SUBGOAL_THEN
   `FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {})`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`g:beal_angle`; `n:num`;
                   `\i:num. ring_carrier (ff:(idx)ring)`] BEAL_SEGRE_ENVS) THEN
    ASM_REWRITE_TAC[RING_CARRIER_NONEMPTY; beal_pc_envs];
    ALL_TAC] THEN
  ABBREV_TAC
   `c0 = ((t * beal_angle_omega g) * log(&(CARD(ring_carrier (ff:(idx)ring))))) *
         ((&2 * &n) * (&1 - &10 * beal_angle_eta g) - sqrt(&2 * &n))` THEN
  SUBGOAL_THEN
   `!L:beal_sm. beal_sm_scaled_model (k:K ring) w (&1) L
                ==> c0 <= beal_sm_test_price k w (&1) L A ta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`beal_sm_uu (L:beal_sm)`; `c0:real`;
                   `beal_sm_test_price (k:K ring) w (&1) (L:beal_sm) A ta`]
      BEAL_ASYM_CONST_LE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[BEAL_SM_UU]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REMOVE_THEN "price" (MP_TAC o SPECL [`w:K->bool`; `&1`; `L:beal_sm`]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `w:K->bool`; `&1`; `L:beal_sm`; `g:beal_angle`; `n:num`;
      `t:real`; `ff:(idx)ring`] BEAL_SEGRE_THERMAL) THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC BEAL_PROFILES_LAWS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC BEAL_SEGRE_THM_ALPHA_CONV THEN
    REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `c0 <= beal_sm_test_price (k:K ring) v kappa (Z:beal_sm) A ta`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`A:beal_env`; `ta:beal_wp_test`] o
      GEN_REWRITE_RULE I [beal_wp_test_price_same_taps]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM BEAL_WP_SYSTEM_TAPS; REAL_LT_01] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `P:beal_wp_system`; `w:K->bool`; `&1`]
     BEAL_WP_SYSTEM_W_TRANSFER) THEN
    ASM_REWRITE_TAC[REAL_LT_01; beal_wp_test_price_at] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `beal_wp_system_w (P:beal_wp_system) w (&1)`;
      `{beal_sm_test_price (k:K ring) w (&1) L | L |
        beal_sm_scaled_model k w (&1) (L:beal_sm)}`;
      `\b:beal_wp_test_price. (c0:real)`;
      `\b:beal_wp_test_price. b (A:beal_env) (ta:beal_wp_test)`]
     BEAL_WP_TEST_PRICE_TRANSFER_LE) THEN
    ASM_SIMP_TAC[BEAL_WP_TEST_PRICE_AFF_CONST; BEAL_WP_TEST_PRICE_AFF_COST;
      FORALL_IN_GSPEC];
    ALL_TAC] THEN
  REMOVE_THEN "price" (MP_TAC o SPECL
   [`v:K->bool`; `kappa:real`; `Z:beal_sm`]) THEN
  ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
  CONV_TAC BEAL_SEGRE_THM_ALPHA_CONV THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

type_invention_error := false;;
