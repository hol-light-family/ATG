(* ========================================================================= *)
(* The top theorem of the group: for every pricing system P and every input  *)
(* s of a Galois number field the rule of the neutral substitution holds,    *)
(* that is the product formula with the exact taps replaced locally by the   *)
(* taps of the flag and at cold by discounted exact taps.                    *)
(*                                                                           *)
(*   BEAL_NS_RULE                   the rule (the top theorem)               *)
(*   BEAL_NS_COVERED                every large finite set of finite places  *)
(*                                  covers the denominators of a test        *)
(*   BEAL_NS_REMOVE_ERROR           x <= y + e * c for all e > 0 (c > 0)     *)
(*                                  gives x <= y                             *)
(*   BEAL_NS_GE_OF_CONTINUOUS_LEFT  a lower bound of a continuous function   *)
(*                                  on a left neighbourhood of a point holds *)
(*                                  at the point                             *)
(*                                                                           *)
(* The laws. BEAL_NS_RULE has the typing hypotheses only: the profile laws   *)
(* and the jet laws are not among them (how a file uses the laws:            *)
(* Beal/beal_profile_rules.ml, Beal/beal_jet_bounds_jet_laws.ml). The file   *)
(* needs the law files Beal/beal_profile_existence.ml and                    *)
(* Beal/beal_jet_bounds_local_jets.ml; the proof of BEAL_NS_RULE uses the    *)
(* laws only through the statements of                                       *)
(* Beal/beal_neutral_substitution_transmission.ml, _gap.ml, _balance.ml and  *)
(* Beal/beal_window_price_mix.ml that it cites (no law theorem is cited in   *)
(* this file).                                                               *)
(*                                                                           *)
(* Encoding (that of Beal/beal_neutral_substitution_rule.ml).                *)
(* - BEAL_NS_RULE: the prime estimate is not a hypothesis (it is the theorem *)
(*   BEAL_PE_RESULT of Beal/beal_prime_estimate_main.ml; no statement of the *)
(*   group has a hypothesis for it); k:complex ring with                     *)
(*   beal_spectral_field k; that k is Galois over the rationals is           *)
(*   galois_extension (subfield_generated k {},k) I; the input is            *)
(*   s:beal_input with beal_spectral_input k emb s, for a family emb of      *)
(*   absolute values (no beal_spectral_place_emb k emb: nothing of the proof *)
(*   uses the embeddings); the pricing system is P with                      *)
(*   beal_wp_system (:B) (:I) k P; the conclusion is the proposition         *)
(*   beal_ns_rule (:B) (:I) k P s at the phantom types of the system (see    *)
(*   the header of Beal/beal_neutral_substitution_rule.ml).                  *)
(* - BEAL_NS_COVERED: for all V large enough in the directed set of the      *)
(*   finite sets of finite places is written ?V0. .. !V. FINITE V /\         *)
(*   V SUBSET tr_arith_fin_place k /\ V0 SUBSET V ==> ..                     *)
(* Inputs: Beal/beal_neutral_substitution_rule.ml (beal_ns_rule,             *)
(* beal_ns_supply), Beal/beal_prime_estimate_error_term.ml and               *)
(* Beal/beal_profile_rules.ml (needs lines; no name of them is cited here),  *)
(* Beal/beal_neutral_substitution_gap.ml (BEAL_NS_DISCR_UNIT, BEAL_NS_GAP;   *)
(* through it Beal/beal_neutral_substitution_transmission.ml:                *)
(* BEAL_NS_DISCOUNT, _FLAGGED, _PLAIN, _COOLED, and                          *)
(* Beal/beal_window_price_mix.ml: the continuity of the cold price),         *)
(* Beal/beal_neutral_substitution_balance.ml (BEAL_NS_SELECTION,             *)
(* BEAL_NS_BALANCE, BEAL_NS_CHARGE_POS), and the two law files.              *)
(* Proof of BEAL_NS_RULE. In this outline C (..) is the cold price           *)
(* beal_wp_system_c P A and W v (..) the warm price                          *)
(* beal_wp_system_w P v kappa A of a test, fee is beal_wp_test_fee k A, + is *)
(* beal_wp_test_add, and taps d, star, the flag taps are the tests           *)
(* beal_ns_signals_taps, beal_ns_signals_star, beal_ns_signals_flag_taps of  *)
(* the proof. Unfold beal_ns_rule; fix A, J, Y, tt, kappa, dl, S, H. The     *)
(* depths are nonnegative by beal_ns_signals_large and BEAL_BAND_WIDTH_POS.  *)
(* The function \d. C (tt + taps d) is continuous                            *)
(* (BEAL_WP_TEST_PRICE_AT_CONTINUOUS_COST with BEAL_WP_SYSTEM_C_TRANSFER;    *)
(* the mix hypothesis by BEAL_WP_TEST_MIX_REFL, _ADD, _SUM, _RUN), so it is  *)
(* enough to prove the inequality with taps d in place of taps (width) for d *)
(* in a left neighbourhood of the width (a limit of a nonstrict inequality:  *)
(* the lemma BEAL_NS_GE_OF_CONTINUOUS_LEFT of this file).                    *)
(* BEAL_NS_SELECTION at ph = beal_frob k (BEAL_FROB), G v = the discriminant *)
(* is a unit at v /\ beal_ns_supply .. v /\ ~(v IN H) (finite complement:    *)
(* BEAL_NS_DISCR_UNIT, the hypothesis on beal_ns_supply, FINITE H) gives,    *)
(* for such d, &0 <= d, a constant C > 0 and for every e > 0 and R a prime p *)
(* with R <= log p, an auxiliary family a with kappa * fee(star) <= e and a  *)
(* plan r with cost C * log p. BEAL_NS_REMOVE_ERROR at                       *)
(* c = beal_ns_charge n S H C (BEAL_NS_CHARGE_POS),                          *)
(* n v = tr_arith_place_weight k (INR v). For e > 0: BEAL_NS_GAP gives R;    *)
(* take p with max R 1 <= log p; BEAL_NS_COVERED at tt + star gives V0;      *)
(* V = V0 UNION S UNION H. Then BEAL_NS_BALANCE at I := complex->bool,       *)
(* L = log p, c = C (tt + star), c0 = C (tt + taps 0),                       *)
(* cdisc = C (tt + taps d), fee = kappa * fee tt, w v = W v (tt + star),     *)
(* wf v = W v (tt + the flag taps at v), w0 v = W v (tt + taps 0), r the     *)
(* plan: its hypotheses are BEAL_WP_SYSTEM_PF at V with BEAL_WP_TEST_FEE_ADD *)
(* and BEAL_NS_DISCOUNT; BEAL_NS_FLAGGED; BEAL_NS_PLAIN (BEAL_NS_PLAN_HITS:  *)
(* a denominator place is not in H); BEAL_NS_PLAN_RANGE; BEAL_NS_PLAN_COST;  *)
(* BEAL_NS_COOLED with BEAL_NS_PLAN_RANGE and BEAL_NS_PLAN_HITS.             *)
(* The hypotheses of BEAL_NS_RULE suffice as they stand: neither             *)
(* beal_spectral_place_emb k emb nor real_embeddings k = {} is needed.       *)
(* The form of BEAL_NS_BALANCE: its hypotheses on the weights n, on the      *)
(* range and the cost of the plan r and on the places outside S and H are    *)
(* asked for v IN V and W SUBSET V only. This is exactly what this proof     *)
(* has: V is a finite set of finite places, and the weights are              *)
(* nonnegative, the plan has its range and its cost, and BEAL_NS_COOLED      *)
(* applies, at finite places only (BEAL_NS_PLAN_RANGE, _PLAN_COST and        *)
(* BEAL_NS_COOLED have v IN tr_arith_fin_place k); hypotheses for all v of   *)
(* the index type could not be supplied here.                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_neutral_substitution_rule.ml";;
needs "Beal/beal_prime_estimate_error_term.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_neutral_substitution_gap.ml";;
needs "Beal/beal_neutral_substitution_balance.ml";;
needs "Beal/beal_profile_existence.ml";;   (* the profile laws *)
needs "Beal/beal_jet_bounds_local_jets.ml";;   (* the jet laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Every large finite set of finite places covers the denominators of a      *)
(* test                                                                      *)
let BEAL_NS_COVERED = prove
 (`!(k:K ring) A tt.
        number_field k /\ beal_wp_test k A tt
        ==> ?V0. FINITE V0 /\ V0 SUBSET tr_arith_fin_place k /\
                 !V. FINITE V /\ V SUBSET tr_arith_fin_place k /\
                     V0 SUBSET V
                     ==> beal_wp_test_covered k V tt`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`tt:beal_wp_test`,`tt:beal_wp_test`) THEN
  MATCH_MP_TAC BEAL_WP_TEST_INDUCT2 THEN
  REWRITE_TAC[beal_wp_test_covered; BEAL_WP_TEST_ALL_ZERO;
              BEAL_WP_TEST_ALL_TAP; BEAL_WP_TEST_ALL_WIN;
              BEAL_WP_TEST_ALL_ADD] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `{}:(K->bool)->bool` THEN
    REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET];
    ASM_SMT_TAC[FINITE_EMPTY];
    ASM_SMT_TAC[TR_ARITH_FIN_PLACE_EVENTUALLY_ONE; beal_wp_win;
      RING_OF_INTEGERS_SUBSET];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `Va:(K->bool)->bool` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `Vb:(K->bool)->bool` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `(Va:(K->bool)->bool) UNION Vb` THEN
    ASM_SMT_TAC[FINITE_UNION]]);;

let BEAL_NS_REMOVE_ERROR = prove
 (`!c x y. &0 < c /\ (!e. &0 < e ==> x <= y + e * c) ==> x <= y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(x - y) / (&2 * c)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_SUB_LT; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH] THEN
  SUBGOAL_THEN `(x - y) / (&2 * c) * c = (x - y) / &2` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD;
    ASM_REAL_ARITH_TAC]);;

(* A lower bound that holds on a left neighbourhood of a point passes to the *)
(* point for a continuous function                                           *)
let BEAL_NS_GE_OF_CONTINUOUS_LEFT = prove
 (`!f a b. f real_continuous_on (:real) /\
           eventually (\d. b <= f d) (atreal a within {d | d < a})
           ==> b <= f a`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[real_continuous_on; IN_UNIV; EVENTUALLY_WITHINREAL;
              IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `a:real`)
   (X_CHOOSE_THEN `dd:real` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b - (f:real->real) a`) THEN
  ASM_REWRITE_TAC[REAL_SUB_LT; NOT_EXISTS_THM] THEN
  X_GEN_TAC `de:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `a - min de dd / &2`)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a - min de dd / &2`) THEN
  ASM_REAL_ARITH_TAC);;

(* The rule of the neutral substitution holds for every pricing system and   *)
(* every input (the top theorem of the group)                                *)
let BEAL_NS_RULE = prove
 (`!k emb P s.
          beal_spectral_field k /\
          galois_extension (subfield_generated k {},k) I /\
          beal_spectral_input k emb s /\
          beal_wp_system (:B) (:I) k P
          ==> beal_ns_rule (:B) (:I) k P s`,
  (* the system, the signals and the test at the type complex; the cold    *)
  (* price of P on A as a function of the test; the tests of the proof     *)
  let ptm = inst [`:complex`,`:K`] `P:beal_wp_system`
  and ytm = inst [`:complex`,`:K`] `Y:beal_ns_signals`
  and tttm = inst [`:complex`,`:K`] `tt:beal_wp_test` in
  let pc = inst [`:complex`,`:K`] `beal_wp_system_c (P:beal_wp_system) A`
  and pv0 = inst [`:complex`,`:K`] `beal_wp_system_v0 (P:beal_wp_system)`
  and pw = inst [`:complex`,`:K`]
            `beal_wp_system_w (P:beal_wp_system) v kappa A`
  and vtm = `v:complex->bool` in
  let star = `beal_wp_test_add tt (beal_ns_signals_star k A J Y a d m kappa)`
  and taps0 =
    `beal_wp_test_add tt (beal_ns_signals_taps (k:complex ring) A J Y (&0))`
  and tapsd =
    `beal_wp_test_add tt (beal_ns_signals_taps (k:complex ring) A J Y d)`
  and flagt =
    `beal_wp_test_add tt
       (beal_ns_signals_flag_taps (k:complex ring) A J Y
          (beal_spectral_input_flag s v))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_ns_rule] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  ABBREV_TAC `wd = beal_band_width (beal_spectral_input_band s)` THEN
  SUBGOAL_THEN `&0 < wd` ASSUME_TAC THENL
   [EXPAND_TAC "wd" THEN REWRITE_TAC[BEAL_BAND_WIDTH_POS]; ALL_TAC] THEN
  (* the depths are nonnegative (beal_ns_signals_large); the weights of    *)
  (* the finite places are nonnegative                                     *)
  SUBGOAL_THEN
   `!j. j IN J
        ==> &0 <= beal_ns_signals_t
                    (Y:beal_cut#(idx->idx->complex#complex)#(idx->real)) j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_ns_signals_large];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN tr_arith_fin_place (k:complex ring)
        ==> &0 <= tr_arith_place_weight k (INR v)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_PLACE_WEIGHT_POS; tr_arith_place;
     FUN_IN_IMAGE];
    ALL_TAC] THEN
  (* it is enough to prove the inequality with a discount d slightly       *)
  (* smaller than the width: the cold price of tt + taps d is continuous   *)
  (* in d (the mix rules)                                                  *)
  MATCH_MP_TAC(REAL_ARITH `x - kf + c0 <= fw ==> x <= fw - c0 + kf`) THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
   [mk_abs(`d:real`,mk_comb(pc,tapsd)); `wd:real`; lhand w]
   BEAL_NS_GE_OF_CONTINUOUS_LEFT)) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:complex ring`; rator pc; pv0; `&0`; `A:beal_env`;
      mk_abs(`d:real`,tapsd)]
     BEAL_WP_TEST_PRICE_AT_CONTINUOUS_COST) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[BEAL_WP_SYSTEM_C_TRANSFER] THEN
    MAP_EVERY X_GEN_TAC [`x:real`; `y:real`; `u:real`] THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_WP_TEST_MIX_ADD THEN
    ASM_SIMP_TAC[BEAL_WP_TEST_MIX_REFL; beal_ns_signals_taps] THEN
    MATCH_MP_TAC BEAL_WP_TEST_MIX_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_WP_TEST_MIX_SUM THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    ASM_SMT_TAC[beal_wp_test_tap; BEAL_WP_TEST_MIX_RUN; beal_wp_cmd;
      BEAL_NS_SIGNALS_ARG];
    ALL_TAC] THEN
  (* BEAL_NS_SELECTION at the Frobenius elements and at the places G       *)
  (* where the discriminant is a unit, beal_ns_supply holds and that are   *)
  (* not in H                                                              *)
  MP_TAC(INST
   [`beal_frob (k:complex ring)`,`ph:(complex->bool)->complex->complex`;
    `\v:complex->bool.
       tr_arith_fin_place_abv k v
         (ring_of_int k (number_field_discriminant k)) = &1 /\
       beal_ns_supply (:B) (:I) k s A J Y tt kappa dl v /\
       ~(v IN H)`,`G:(complex->bool)->bool`]
   (SPEC_ALL BEAL_NS_SELECTION)) THEN
  ASM_REWRITE_TAC[BEAL_FROB] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{v | v IN tr_arith_fin_place (k:complex ring) /\
           ~(tr_arith_fin_place_abv k v
               (ring_of_int k (number_field_discriminant k)) = &1)} UNION
      {v | v IN tr_arith_fin_place k /\
           ~beal_ns_supply (:B) (:I) k s A J Y tt kappa dl v} UNION H` THEN
    ASM_SMT_TAC[FINITE_UNION; BEAL_NS_DISCR_UNIT];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `d:real` THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `C:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "choose")))) THEN
  (* an error e times the charge is allowed                                *)
  MATCH_MP_TAC(REAL_ARITH `x <= fd - c0 + kf ==> x - kf + c0 <= fd`) THEN
  MATCH_MP_TAC BEAL_NS_REMOVE_ERROR THEN
  EXISTS_TAC
   `beal_ns_charge (\v:complex->bool. tr_arith_place_weight k (INR v))
                   S H C` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_NS_CHARGE_POS];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  (* the gap estimate gives R; a prime p with max R 1 <= log p, an         *)
  (* auxiliary family a with a small fee and a cooling plan r              *)
  MP_TAC(SPEC_ALL BEAL_NS_GAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` (LABEL_TAC "gap")) THEN
  REMOVE_THEN "choose" (MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `max R (&1)`) THEN REWRITE_TAC[REAL_MAX_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `a:beal_ns_aux`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_TAC `r:(complex->bool)->real`)))))))) THEN
  REMOVE_THEN "gap" (MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`m:num`; `a:beal_ns_aux`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN (mk_comb(`beal_wp_test (k:complex ring) A`,star))
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_TEST_ADD; BEAL_NS_SIGNALS_STAR]; ALL_TAC] THEN
  (* a finite set V of finite places that contains S and H and covers the  *)
  (* denominators of tt + star                                             *)
  SUBGOAL_THEN
   `?V. FINITE V /\ V SUBSET tr_arith_fin_place k /\
        S SUBSET V /\ H SUBSET V /\
        beal_wp_test_covered k V
          (beal_wp_test_add tt (beal_ns_signals_star k A J Y a d m kappa))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:complex ring`; `A:beal_env`; star]
      BEAL_NS_COVERED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `V0:(complex->bool)->bool`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(V0:(complex->bool)->bool) UNION S UNION H` THEN
    ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!v:complex->bool. v IN V ==> v IN tr_arith_fin_place k) /\
    (!v:complex->bool. v IN S ==> v IN tr_arith_fin_place k) /\
    (!v:complex->bool. v IN H ==> v IN tr_arith_fin_place k) /\
    (!v:complex->bool. v IN S ==> v IN V) /\
    (!v:complex->bool. v IN H ==> v IN V) /\
    (!v:complex->bool. v IN H ==> ~(v IN S))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_DISJOINT];
    ALL_TAC] THEN
  (* the product formula on V and the local comparisons:                   *)
  (* BEAL_NS_BALANCE at c = C (tt + star), c0 = C (tt + taps 0),           *)
  (* cdisc = C (tt + taps d), w, wf, w0 the warm prices of tt + star,      *)
  (* tt + flag taps, tt + taps 0                                           *)
  MATCH_MP_TAC(REAL_ARITH
    `x <= a - b + c + d ==> x <= (a - b + c) + d`) THEN
  MATCH_MP_TAC BEAL_NS_BALANCE THEN MAP_EVERY EXISTS_TAC
    [`V:(complex->bool)->bool`; mk_comb(pc,star); `log(&p)`;
    mk_abs(vtm,mk_comb(pw,star)); `r:(complex->bool)->real`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [(* the weights *)
    X_GEN_TAC `v:complex->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    (* the product formula for tt + star, with discount and the fee *)
    MP_TAC(ISPECL
     [`k:complex ring`; ptm; `A:beal_env`; `kappa:real`;
      `V:(complex->bool)->bool`; star] BEAL_WP_SYSTEM_PF) THEN
    ASM_SMT_TAC[BEAL_NS_DISCOUNT; BEAL_WP_TEST_FEE_ADD; BEAL_WP_TEST_MULTISET;
      BEAL_NS_SIGNALS_STAR];
    (* at a place of S: flagged *)
    ASM_SMT_TAC[BEAL_NS_FLAGGED];
    (* at a place of H: plain (a denominator place is not in H) *)
    ASM_SMT_TAC[BEAL_NS_PLAIN; BEAL_NS_PLAN_HITS];
    (* the range of the plan *)
    ASM_SMT_TAC[BEAL_NS_PLAN_RANGE];
    (* the cost of the plan *)
    X_GEN_TAC `W:(complex->bool)->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `W:(complex->bool)->bool` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_NS_PLAN_COST)) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; REWRITE_TAC[]];
    (* at the other places of V: cooled *)
    X_GEN_TAC `v:complex->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `v:complex->bool` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_NS_PLAN_RANGE)) THEN
    STRIP_TAC THEN
    MP_TAC(INST [`(r:(complex->bool)->real) v`,`r:real`]
     (SPEC_ALL BEAL_NS_COOLED)) THEN
    ASM_SMT_TAC[BEAL_NS_PLAN_HITS]]);;

type_invention_error := false;;
