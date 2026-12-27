(* ========================================================================= *)
(* The gap estimate of the neutral substitution: at cold, the test T with    *)
(* the neutral taps of a family of signals costs at most e / log p more than *)
(* T with the star of an auxiliary family for a large prime p (the taps are  *)
(* added one by one with BEAL_NS_INCREMENT of                                *)
(* Beal/beal_neutral_substitution_tile.ml, the windows coming from the star  *)
(* by BEAL_NS_EXTRACT of Beal/beal_neutral_substitution_transmission.ml).    *)
(*                                                                           *)
(*   BEAL_NS_DISCR_UNIT      the discriminant is a unit at almost all finite *)
(*                           places                                          *)
(*   BEAL_NS_GOOD_PLACE      above every large prime there is a place where  *)
(*                           the discriminant is a unit                      *)
(*   BEAL_NS_TAP_INDUCTION   induction over the neutral taps                 *)
(*   BEAL_NS_TOTAL           all neutral taps are added to T + star at the   *)
(*                           cost e / log p                                  *)
(*   BEAL_NS_GAP             the gap estimate                                *)
(*                                                                           *)
(* The laws. BEAL_NS_TOTAL and BEAL_NS_GAP use the profile laws of           *)
(* Beal/beal_profile_existence.ml and the jet laws of                        *)
(* Beal/beal_jet_bounds_local_jets.ml: BEAL_NS_TOTAL cites                   *)
(* BEAL_PROFILES_LAWS (the window laws of the cold scaled models that        *)
(* BEAL_NS_EXTRACT asks for) and uses the jet laws through                   *)
(* BEAL_NS_INCREMENT. The statements have no hypothesis for the laws: they   *)
(* have the typing, and that k is a Galois extension of its prime field.     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - BEAL_NS_DISCR_UNIT, _GOOD_PLACE, _TAP_INDUCTION are for a number field  *)
(*   of any type (k:K ring); BEAL_NS_TOTAL and BEAL_NS_GAP have the input s  *)
(*   and are at the type complex, with the typing of                         *)
(*   Beal/beal_neutral_substitution_transmission.ml (beal_spectral_field k,  *)
(*   beal_spectral_input k emb s, S a finite set of finite places, the       *)
(*   system P with its phantom types, A with a finite nonempty carrier,      *)
(*   FINITE J, the signals Y).                                               *)
(* - That the absolute value of the discriminant is 1 at almost all finite   *)
(*   places is the finiteness of the set of the finite places where it       *)
(*   fails; the discriminant as an element of the field is                   *)
(*   ring_of_int k (number_field_discriminant k).                            *)
(* - A prime is p:num with prime p; its logarithm is log(&p) (positive).     *)
(* - An auxiliary family is a with beal_ns_aux k s (beal_frob k) S d p m a;  *)
(*   m is quantified with a (m:num). The hypotheses &0 <= d, &0 < kappa      *)
(*   are fixed before the bound R.                                           *)
(* - BEAL_NS_TAP_INDUCTION: Q is a predicate on raw tests; the zero test is  *)
(*   beal_wp_test_zero; the index of the argument of a signal is i:num with  *)
(*   i < 2. The rule for sums is asked for tests on A only; the validity of  *)
(*   Y is not a hypothesis (summands that are not tests do not enter a sum   *)
(*   of tests).                                                              *)
(* - BEAL_NS_TOTAL, BEAL_NS_GAP: T (the variable tt) is a test on A; nothing *)
(*   else beyond the typing.                                                 *)
(* - BEAL_NS_TEST_SUM_INDUCT is the induction for sums of tests (a lemma on  *)
(*   Beal/beal_window_price_test.ml, used by BEAL_NS_TAP_INDUCTION).         *)
(* Inputs: Beal/beal_neutral_substitution_transmission.ml (BEAL_NS_EXTRACT;  *)
(* through it beal_ns_signals_star, beal_ns_signals_taps, beal_ns_aux),      *)
(* Beal/beal_neutral_substitution_tile.ml (BEAL_NS_INCREMENT,                *)
(* beal_ns_has_windows), the profile laws and the jet laws.                  *)
(* Used in Beal/beal_neutral_substitution.ml (BEAL_NS_DISCR_UNIT and         *)
(* BEAL_NS_GAP in the proof of BEAL_NS_RULE).                                *)
(* Proof notes. BEAL_NS_TOTAL: BEAL_NS_TAP_INDUCTION at the predicate        *)
(*   \t. !e. &0 < e ==> ?R. !p. prime p /\ R <= log(&p) ==> !m a tt. .. ==>  *)
(*       C (tt + star + t) <= C (tt + star) + e / log(&p);                   *)
(* zero: R = 0 (beal_wp_test_add t beal_wp_test_zero = t by unfolding); a    *)
(* tap: BEAL_NS_INCREMENT at c = the cut of Y, f = the coordinate i of the   *)
(* signal j (beal_ns_signals_arg unfolded, BEAL_NS_SIGNALS_TYPED with        *)
(* BEAL_CONE_ENV_TYPED_POST), t = the depth of j, the index set {i | i < m}  *)
(* with the bands \i. beal_band_scale (beal_ns_aux_d a i) kappa              *)
(* (BEAL_NS_AUX_COVER, BEAL_NS_COVERS_SCALE), and BEAL_NS_GOOD_PLACE for the *)
(* place; the hypothesis beal_ns_has_windows from BEAL_WP_TEST_READ_ADD (the *)
(* reading of tt + star sees the star) and BEAL_NS_EXTRACT; a sum: e / 2     *)
(* twice, max of the two bounds, the second at the test tt + x.              *)
(* BEAL_NS_GAP is proved from BEAL_NS_TOTAL                                  *)
(* (BEAL_WP_TEST_PRICE_AT_COST_MONO at BEAL_WP_SYSTEM_C_TRANSFER,            *)
(* REAL_LE_RDIV_EQ).                                                         *)
(* Arithmetic priority: real. Natural-number binders (p, m, i) are annotated *)
(* or forced by prime p and beal_ns_aux.                                     *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_neutral_substitution_transmission.ml";;
needs "Beal/beal_neutral_substitution_tile.ml";;
needs "Beal/beal_profile_existence.ml";;   (* the profile laws *)
needs "Beal/beal_jet_bounds_local_jets.ml";;   (* the jet laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Places where the discriminant is a unit.                                  *)
(* ------------------------------------------------------------------------- *)

(* The discriminant is a unit at almost all finite places                    *)
let BEAL_NS_DISCR_UNIT = prove
 (`!k:K ring.
        number_field k
        ==> FINITE {v | v IN tr_arith_fin_place k /\
                        ~(tr_arith_fin_place_abv k v
                            (ring_of_int k (number_field_discriminant k)) =
                          &1)}`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_EVENTUALLY_ONE; RING_OF_INT; number_field;
    RING_OF_INT_EQ_0_CHAR_0; NUMBER_FIELD_DISCRIMINANT_NONZERO]);;

(* Above every large prime there is a place where the discriminant is a      *)
(* unit                                                                      *)
let BEAL_NS_GOOD_PLACE = prove
 (`!k:K ring.
        number_field k
        ==> ?R. !p. prime p /\ R <= log(&p)
                    ==> ?v. v IN tr_arith_fin_place k /\
                            tr_arith_fin_place_res_prime k v = p /\
                            tr_arith_fin_place_abv k v
                              (ring_of_int k (number_field_discriminant k)) =
                            &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_NS_DISCR_UNIT) THEN
  DISCH_THEN(MP_TAC o ISPEC
    `\v:K->bool. log(&(tr_arith_fin_place_res_prime (k:K ring) v))` o
    MATCH_MP UPPER_BOUND_FINITE_SET_REAL) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `b + &1` THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `SOME (p:num)`]
    TR_ARITH_PLACE_BASE_SURJECTIVE) THEN
  ASM_SMT_TAC[tr_arith_place; IN_IMAGE; TR_ARITH_PLACE_BASE_INF;
    TR_ARITH_PLACE_BASE_FIN]);;

(* ------------------------------------------------------------------------- *)
(* Induction over the neutral taps.                                          *)
(* ------------------------------------------------------------------------- *)

(* Induction for a sum of tests over a finite index set of any type: the     *)
(* property is needed for the summands that are tests                        *)
let BEAL_NS_TEST_SUM_INDUCT = prove
 (`!(k:K ring) A (Q:beal_wp_test->bool) (s:I->bool) f.
        FINITE s /\
        Q beal_wp_test_zero /\
        (!x y. beal_wp_test k A x /\ beal_wp_test k A y /\ Q x /\ Q y
               ==> Q (beal_wp_test_add x y)) /\
        (!j. j IN s /\ beal_wp_test k A (f j) ==> Q (f j))
        ==> Q (beal_wp_test_sum k A s f)`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG;
    BEAL_WP_TEST_SUM_CLAUSES; BEAL_WP_TEST_SUM]);;

let BEAL_NS_TAP_INDUCTION = prove
 (`!(k:K ring) A J Y (Q:beal_wp_test->bool).
        FINITE J /\
        Q beal_wp_test_zero /\
        (!j (i:num).
            j IN J /\ i < 2
            ==> Q (beal_wp_test_tap (beal_ns_signals_arg A Y j i)
                                    (beal_ns_signals_t Y j))) /\
        (!x y. beal_wp_test k A x /\ beal_wp_test k A y /\ Q x /\ Q y
               ==> Q (beal_wp_test_add x y))
        ==> Q (beal_ns_signals_taps k A J Y (&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_ns_signals_taps; REAL_SUB_RZERO] THEN
  MATCH_MP_TAC BEAL_NS_TEST_SUM_INDUCT THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:idx` THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_NS_TEST_SUM_INDUCT THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The gap estimate.                                                         *)
(* ------------------------------------------------------------------------- *)

(* All neutral taps are added to T + star at the cost e / log p              *)
let BEAL_NS_TOTAL = prove
 (`!k emb s S d kappa P A J Y.
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_spectral_input k emb s /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ beal_ns_signals k A J Y /\
        &0 <= d /\ &0 < kappa /\
        (!j. j IN J ==> &0 <= beal_ns_signals_t Y j)
        ==> !e. &0 < e
                ==> ?R. !p. prime p /\ R <= log(&p)
                            ==> !(m:num) a tt.
                                   beal_ns_aux k s (beal_frob k) S d p m a /\
                                   beal_wp_test k A tt
                                   ==> beal_wp_system_c P A
                                         (beal_wp_test_add
                                            (beal_wp_test_add tt
                                               (beal_ns_signals_star
                                                  k A J Y a d m kappa))
                                            (beal_ns_signals_taps
                                               k A J Y (&0))) <=
                                       beal_wp_system_c P A
                                         (beal_wp_test_add tt
                                            (beal_ns_signals_star
                                               k A J Y a d m kappa)) +
                                       e / log(&p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  W(fun (asl,w) ->
    let t = `beal_ns_signals_taps (k:complex ring) A J Y (&0)` in
    let q = genvar(type_of t) in
    MP_TAC(ISPECL (butlast(snd(strip_comb t)) @ [mk_abs(q,subst [q,t] w)])
     BEAL_NS_TAP_INDUCTION)) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [(* zero: nothing is added *)
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `&0` THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[beal_wp_test_add; beal_wp_test_zero; ADD_CLAUSES] THEN
    ASM_SMT_TAC[REAL_LE_DIV];
    (* one tap: BEAL_NS_INCREMENT at a place above p where the             *)
    (* discriminant is a unit, the windows from the star by                *)
    (* BEAL_NS_EXTRACT                                                     *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(INST
     [`beal_ns_signals_cut
         (Y:beal_cut#(idx->idx->complex#complex)#(idx->real))`,`c:beal_cut`;
      `\a:idx. if i = 0 then FST(beal_ns_signals_y Y j a):complex
               else SND(beal_ns_signals_y Y j a)`,`f:idx->complex`;
      `beal_ns_signals_t
         (Y:beal_cut#(idx->idx->complex#complex)#(idx->real)) j`,`t:real`]
     (SPEC_ALL(INST_TYPE [`:num`,`:J`; `:complex`,`:K`]
       BEAL_NS_INCREMENT))) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_NS_SIGNALS_Y_INTEGER; BEAL_NS_SIGNALS_TYPED;
       BEAL_CONE_ENV_TYPED_POST];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `R1:real` (LABEL_TAC "inc")) THEN
    MP_TAC(ISPEC `k:complex ring` BEAL_NS_GOOD_PLACE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `R2:real` (LABEL_TAC "good")) THEN
    EXISTS_TAC `max R1 R2` THEN X_GEN_TAC `p:num` THEN
    REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    REMOVE_THEN "good" (MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:complex->bool` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "inc" (MP_TAC o SPEC `v:complex->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`{i:num | i < m}`;
      `\i:num. beal_band_scale (beal_ns_aux_d a i) kappa`]) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[BEAL_NS_COVERS_SCALE; ETA_AX; BEAL_NS_AUX_COVER];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `beal_wp_test_add tt (beal_ns_signals_star k A J Y a d m kappa)`) THEN
    REWRITE_TAC[beal_ns_signals_arg] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[BEAL_WP_TEST_ADD; BEAL_NS_SIGNALS_STAR] THEN
    X_GEN_TAC `Z:beal_sm_cx` THEN
    DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
    REWRITE_TAC[beal_ns_has_windows; BEAL_WP_TEST_READ_ADD;
                BEAL_PC_WORLD_SEES_SUP; IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`sg:complex->complex`; `n:num`] THEN STRIP_TAC THEN
    MP_TAC(INST
     [`beal_wp_system_v0 P:complex->bool`,`v:complex->bool`; `n:num`,`i:num`]
     (SPEC_ALL BEAL_NS_EXTRACT)) THEN
    ASM_REWRITE_TAC[BEAL_NS_SIGNAL_CLAUSES] THEN
    ASM_CASES_TAC `i = 0` THEN ASM_SIMP_TAC[];
    (* a sum: half of e for each summand, the second at the test tt + x    *)
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "hx") (LABEL_TAC "hy")))) THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    REMOVE_THEN "hx" (MP_TAC o SPEC `e / &2`) THEN
    REMOVE_THEN "hy" (MP_TAC o SPEC `e / &2`) THEN
    ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_THEN `Ry:real` (LABEL_TAC "hy")) THEN
    DISCH_THEN(X_CHOOSE_THEN `Rx:real` (LABEL_TAC "hx")) THEN
    EXISTS_TAC `max Rx Ry` THEN X_GEN_TAC `p:num` THEN
    REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    REMOVE_THEN "hx" (MP_TAC o SPEC `p:num`) THEN
    REMOVE_THEN "hy" (MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`m:num`; `a:beal_ns_aux`;
      `beal_wp_test_add tt (x:(complex)beal_wp_cmd#real->num)`]) THEN
    ASM_SIMP_TAC[BEAL_WP_TEST_ADD] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPECL
     [`m:num`; `a:beal_ns_aux`; `tt:(complex)beal_wp_cmd#real->num`]) THEN
    ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[beal_wp_test_add; ADD_AC] THEN
    REAL_ARITH_TAC]);;

let BEAL_NS_GAP = prove
 (`!k emb s S d kappa P A J Y tt e.
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_spectral_input k emb s /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        beal_wp_system (:B) (:I) k P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ beal_ns_signals k A J Y /\ beal_wp_test k A tt /\
        &0 <= d /\ &0 < kappa /\
        (!j. j IN J ==> &0 <= beal_ns_signals_t Y j) /\
        &0 < e
        ==> ?R. !p. prime p /\ R <= log(&p)
                    ==> !(m:num) a.
                           beal_ns_aux k s (beal_frob k) S d p m a
                           ==> (beal_wp_system_c P A
                                  (beal_wp_test_add tt
                                     (beal_ns_signals_taps k A J Y (&0))) -
                                beal_wp_system_c P A
                                  (beal_wp_test_add tt
                                     (beal_ns_signals_star
                                        k A J Y a d m kappa))) *
                               log(&p) <= e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_NS_TOTAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `R:real` THEN
  DISCH_TAC THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`m:num`; `a:beal_ns_aux`; `tt:(complex)beal_wp_cmd#real->num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_NS_PRIME_LOG_POS) THEN
  ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ; REAL_ARITH `c0 - c <= x <=> c0 <= c + x`]
    THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS)) THEN
  ASM_SMT_TAC[BEAL_WP_TEST_PRICE_AT_COST_MONO; BEAL_WP_SYSTEM_C_TRANSFER;
    BEAL_WP_TEST_ADD; BEAL_NS_SIGNALS_TAPS; BEAL_NS_SIGNALS_STAR;
    beal_wp_test_add]);;

type_invention_error := false;;
