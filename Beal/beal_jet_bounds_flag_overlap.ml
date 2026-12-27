(* ========================================================================= *)
(* THE FLAG OVERLAP. For a ready frame of a scaled model, a fold that is     *)
(* sized for (d,U) and a budget with p^(2e) | p^b.n, hi U <= e log p, the    *)
(* overlap meet descends to the tuples modulo p^(2e); its pull to any        *)
(* modulus N divisible by p^(2e), shifted up by d, is a flag overlap (the    *)
(* pack of Beal/beal_jet_bounds_jet_laws.ml), provided the meet has capacity *)
(* at least the gain (BEAL_JETS_FLAG_OVERLAP_BUILD). Hence                   *)
(* (BEAL_JETS_FLAG_OVERLAP) the lower jet interface gives, for every input,  *)
(* place and A >= w/2, a loss with leaf packs for all large t and flag       *)
(* overlaps for all large U at all moduli divisible by some q, in every      *)
(* scaled model. This is one of the jet laws: BEAL_JETS_JETS_FLAG_OVERLAP of *)
(* Beal/beal_jet_bounds_local_jets.ml follows from it by BEAL_JETS_LOWER     *)
(* (BEAL_JB_JET_API_FLAG_OVERLAP is the projection of the predicate of the   *)
(* law).                                                                     *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_extraction.ml, _overlap_descent.ml,        *)
(* _overlap_meet.ml, _leaf.ml; Beal/beal_jet_bounds_jet_laws.ml for the      *)
(* packs and the law; Beal/beal_jet_bounds_lower.ml for beal_jets_lower).    *)
(* - The file is at the type complex with THE PLACE DATUM OF THE INPUT       *)
(*   (\x. x, emb v). BEAL_JETS_FLAG_OVERLAP_BUILD has the complex block and  *)
(*   the model block of Beal/beal_jet_bounds_leaf.ml (the frame is ready:    *)
(*   beal_jets_ready k v (\x. x) kappa Z b tt); the logarithm of the prime   *)
(*   is log(&(tr_arith_fin_place_res_prime k v)); that there is a flag       *)
(*   overlap is ?Q. beal_sm_flag_overlap k v Z kappa s c d A U loss N Q (the *)
(*   overlap is its probe; the predicate contains &0 < kappa and ~(N = 0)).  *)
(*   The proof takes the probe R shifted up by d, with R the pull of the     *)
(*   descended probe along beal_jets_flag_overlap_lower k                    *)
(*   (beal_sm_overlap_coords s) (p EXP (e * 2)) N.                           *)
(* - BEAL_JETS_FLAG_OVERLAP: the lower jet interface is the hypothesis       *)
(*   beal_jets_lower (:R) (:B) (:I) k at the types B, I of the scaled models *)
(*   of the statement and a type variable R for the ring of the prisms       *)
(*   (header of Beal/beal_jet_bounds_lower.ml). The conclusion is LITERALLY  *)
(*   the body of beal_jb_jet_api_flag_overlap (:B) (:I) k emb at s, v,       *)
(*   U0 := A: loss, the threshold of t, the threshold of U and q are chosen  *)
(*   before the scaled models, which are quantified at the types B, I        *)
(*   (phantom types of the law). The prism is obtained from beal_jets_lower  *)
(*   at the datum (\x. x, emb v) of the input (BEAL_JETS_LOWER_PRISM with    *)
(*   BEAL_PLACE_ABS_EMB_ID).                                                 *)
(* - That the field is Galois over Q is galois_extension                     *)
(*   (subfield_generated k {},k) I, a hypothesis of BEAL_JETS_FLAG_OVERLAP   *)
(*   (not of BEAL_JETS_FLAG_OVERLAP_BUILD).                                  *)
(* - The profile laws: the proofs use them through                           *)
(*   BEAL_JETS_FLAG_OVERLAP_BY_MARKER and BEAL_JETS_EVENTUALLY_LEAF only;    *)
(*   Beal/beal_profile_existence.ml is loaded through                        *)
(*   Beal/beal_jet_bounds_leaf.ml and _extraction.ml.                        *)
(* Inputs: Beal/beal_jet_bounds_extraction.ml (beal_jets_flag_overlap_gets,  *)
(* beal_jets_flag_overlap_sized, BEAL_JETS_FLAG_OVERLAP_BY_TAPS, _BY_MARKER, *)
(* _GETS_LOWER, _EVENTUALLY_SIZED; through it                                *)
(* BEAL_JETS_FLAG_OVERLAP_DESCEND, _SURJ_LOWER, beal_jets_flag_overlap_gain, *)
(* BEAL_JETS_FLAG_OVERLAP_EVENTUALLY_GAIN, the meet),                        *)
(* Beal/beal_jet_bounds_leaf.ml (BEAL_JETS_EVENTUALLY_LEAF; the budget and   *)
(* the frame of the proof of BEAL_JETS_FLAG_OVERLAP are its tactics          *)
(* BEAL_JB_LEAF_BUDGET_TAC, BEAL_JB_LEAF_FRAME_TAC, the frame variable is    *)
(* beal_jb_leaf_frame_tm).                                                   *)
(* The proof of BEAL_JETS_FLAG_OVERLAP_BUILD uses the lemmas and tactics     *)
(* BEAL_JB_OVERLAP_MEET_... of Beal/beal_jet_bounds_overlap_meet.ml and      *)
(* BEAL_JB_EXTRACTION_PI_GROUPS of Beal/beal_jet_bounds_extraction.ml.       *)
(* Arithmetic priority: real. The natural-number binders N, e, q are         *)
(* annotated or fixed by a constant.                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_extraction.ml";;
needs "Beal/beal_jet_bounds_leaf.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The flag overlap of a ready frame.                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_FLAG_OVERLAP_BUILD = prove
 (`!k emb s v kappa
    (Z:beal_sm_cx)
    (P:beal_prism_cx)
    b tt ff c d A U (N:num) (e:num).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_sm_scaled_model k v kappa Z /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame (beal_sm_series Z) k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_ready k v (\x. x) kappa Z b tt /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        ~(N = 0) /\
        beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <= A /\
        &0 <= U /\ &0 <= d /\
        beal_jets_flag_overlap_sized ff b d U /\
        beal_band_hi (beal_spectral_input_band s) * U <=
        &e * log(&(tr_arith_fin_place_res_prime k v)) /\
        e * 2 <= beal_jets_budget_n b /\
        (tr_arith_fin_place_res_prime k v EXP (e * 2)) divides N /\
        beal_jets_flag_overlap_gain k s v A
          (beal_jets_fold_loss k (tr_arith_fin_place_res_prime k v) (emb v) s ff P) <=
        beal_pc_b_probe_cap (beal_sm_series Z) (beal_cut_j c)
          (\z. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
          (beal_jets_flag_overlap_meet (beal_sm_series Z) k s v P b tt ff
             (beal_cut_j c) A U)
        ==> ?Q. beal_sm_flag_overlap k v Z kappa s c d A U
                  (beal_jets_fold_loss k (tr_arith_fin_place_res_prime k v) (emb v) s ff P) N Q`,
  let embtm = `emb:(complex->bool)->complex->real` in
  (* the arguments L k p av P b tt of the frame among the assumptions *)
  let frame_then (ttac:term list -> tactic) : tactic =
    FIRST_ASSUM(fun th ->
      let h,args = strip_comb(concl th) in
      if is_const h && fst(dest_const h) = "beal_jets_frame" then ttac args
      else failwith "frame_then") in
  let via_tac : tactic =
    REWRITE_TAC[GSYM beal_jets_flag_overlap_gets;
                GSYM beal_jets_flag_overlap_reduce_tuple] THEN
    USE_THEN "q" (fun q -> W(fun (asl,w) ->
      let ga = snd(strip_comb w) in
      let xx = rand(el 6 ga) in
      let th n = ISPECL
        [el 0 ga; `k:complex ring`; `beal_sm_overlap_coords s`; el 2 ga;
         el 3 ga; el 4 ga; xx; `M:num`; n; rand(concl q)]
        BEAL_JETS_FLAG_OVERLAP_GETS_LOWER in
      MP_TAC(th `N:num`) THEN MP_TAC(th `Nb:num`))) THEN
    ASM_REWRITE_TAC[BEAL_SM_OVERLAP_COORDS_FINITE] THEN
    DISCH_THEN(fun a -> DISCH_THEN(fun b -> REWRITE_TAC[b; GSYM a])) in
  BEAL_JB_OVERLAP_MEET_SETUP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [beal_jets_ready]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FLAG_OVERLAP_SIZED_SHIFTS) THEN
  SUBGOAL_THEN
   `~(tr_arith_fin_place_res_prime (k:complex ring) v EXP (e * 2) = 0) /\
    (tr_arith_fin_place_res_prime (k:complex ring) v EXP (e * 2)) divides
    (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ; DIVIDES_EXP_LE_IMP]; ALL_TAC] THEN
  frame_then (fun fa ->
    MP_TAC(ISPECL
     [el 0 fa; el 1 fa; embtm; `s:beal_input`; `v:complex->bool`; el 4 fa;
      el 5 fa; el 6 fa; `ff:beal_fold`; `beal_cut_j c`; `A:real`; `U:real`;
      `e:num`] BEAL_JETS_FLAG_OVERLAP_DESCEND)) THEN
  ASM_REWRITE_TAC[beal_jets_flag_overlap_coord] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:beal_sm_world-> beal_sm_value->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "q") (CONJUNCTS_THEN2 (LABEL_TAC "hq")
       (LABEL_TAC "qc")))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_jets_flag_overlap_coord]) THEN
  ABBREV_TAC
   `M = tr_arith_fin_place_res_prime (k:complex ring) v EXP (e * 2)` THEN
  ABBREV_TAC
   `Nb = tr_arith_fin_place_res_prime (k:complex ring) v EXP
         beal_jets_budget_n b` THEN
  MP_TAC(ISPECL [`k:complex ring`; `beal_sm_overlap_coords s`]
   (INST_TYPE [`:I#(B)beal_lm_iota`,`:I`] BEAL_JB_EXTRACTION_PI_GROUPS)) THEN
  ASM_REWRITE_TAC[BEAL_SM_OVERLAP_COORDS_FINITE] THEN
  DISCH_THEN(LABEL_TAC "gr") THEN
  MP_TAC(ISPECL [`k:complex ring`; `beal_sm_overlap_coords s`; `M:num`]
   (INST_TYPE [`:I#(B)beal_lm_iota`,`:I`] BEAL_JETS_FLAG_OVERLAP_LOWER)) THEN
  ASM_REWRITE_TAC[BEAL_SM_OVERLAP_COORDS_FINITE] THEN
  DISCH_THEN(LABEL_TAC "lo") THEN
  USE_THEN "q" (fun q ->
    let qa = snd(strip_comb(concl q)) in
    let xm = el 2 qa in
    let xn = subst [`N:num`,`M:num`] xm in
    let lw = `beal_jets_flag_overlap_lower (k:complex ring)
                (beal_sm_overlap_coords s) M N:I#(B)beal_lm_iota->idx->idx` in
    let r = list_mk_icomb "beal_pc_b_probe_pull"
              [el 0 qa; el 1 qa; xn; xm; el 3 qa; lw] in
    SUBGOAL_THEN (list_mk_icomb "beal_pc_b_probe" [el 0 qa; el 1 qa; xn; r])
     (LABEL_TAC "r") THENL
     [MATCH_MP_TAC BEAL_PC_B_PROBE_PULL THEN ASM_SIMP_TAC[];
      EXISTS_TAC (list_mk_icomb "beal_pc_probe_shift"
                   [el 0 qa; el 1 qa; xn; r; `beal_cone_up d`])]) THEN
  ASM_REWRITE_TAC[beal_sm_flag_overlap] THEN
  USE_THEN "r" (ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_RAW) THEN
  USE_THEN "gr" (fun th -> FIRST_ASSUM(fun nz ->
    if concl nz = `~(N = 0)` then ASSUME_TAC(MATCH_MP th nz)
    else failwith "")) THEN
  REPEAT CONJ_TAC THENL
   [(* the probe *)
    MATCH_MP_TAC BEAL_PC_PROBE_SHIFT THEN ASM_REWRITE_TAC[];
    USE_THEN "r" (MP_TAC o MATCH_MP BEAL_PC_B_PROBE_FLOOR) THEN
    W(fun (asl,w) ->
      let fl = lhand w in
      let ta = snd(strip_comb(rand(rator fl))) in
      MP_TAC(ISPECL
       [el 0 ta; el 1 ta; el 2 ta; rand(rator fl); rand fl; `beal_cone_up d`]
       BEAL_PC_PROBE_SHIFT_LE_SHIFT_IFF)) THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_SHIFT_TAP; VECTOR_ADD_LID];
      ASM_SMT_TAC[BEAL_PC_B_PROBE_CEIL_PULL; beal_pc_b_probe_ceil;
        BEAL_PC_PROBE_SHIFT_LE_SHIFT_IFF; BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_SHIFT_TAP;
        BEAL_CONE_UP_ADD];
      SUBGOAL_THEN
       `!n. ~(n = 0) /\ M divides n
            ==> beal_pc_b_probe_cap
                  (beal_sm_series (Z:beal_sm_cx))
                  (beal_cut_j c)
                  (\i. beal_ix_pi_group (beal_sm_overlap_coords s)
                         (\j. ring_additive_group
                                (beal_stap_mod_ring (k:complex ring) n)))
                  (beal_pc_b_probe_pull (beal_sm_series Z) (beal_cut_j c)
                     (\i. beal_ix_pi_group (beal_sm_overlap_coords s)
                            (\j. ring_additive_group (beal_stap_mod_ring k n)))
                     (\i. beal_ix_pi_group (beal_sm_overlap_coords s)
                            (\j. ring_additive_group (beal_stap_mod_ring k M)))
                     Q
                     (beal_jets_flag_overlap_lower k (beal_sm_overlap_coords s)
                        M n)) =
                beal_pc_b_probe_cap (beal_sm_series Z) (beal_cut_j c)
                  (\i. beal_ix_pi_group (beal_sm_overlap_coords s)
                         (\j. ring_additive_group (beal_stap_mod_ring k M)))
                  Q`
      (LABEL_TAC "cp") THENL
       [ASM_SIMP_TAC[BEAL_PC_B_PROBE_CAP_PULL; BEAL_JETS_FLAG_OVERLAP_SURJ_LOWER;
          BEAL_SM_OVERLAP_COORDS_FINITE];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `beal_jets_flag_overlap_gain k s v A
          (beal_jets_fold_loss k (tr_arith_fin_place_res_prime k v) (emb v) s ff
             (P:beal_prism_cx)) <=
        beal_pc_b_probe_cap
          (beal_sm_series (Z:beal_sm_cx))
          (beal_cut_j c)
          (\i. beal_ix_pi_group (beal_sm_overlap_coords s)
                 (\j. ring_additive_group (beal_stap_mod_ring (k:complex ring) N)))
          (beal_pc_b_probe_pull (beal_sm_series Z) (beal_cut_j c)
             (\i. beal_ix_pi_group (beal_sm_overlap_coords s)
                    (\j. ring_additive_group (beal_stap_mod_ring k N)))
             (\i. beal_ix_pi_group (beal_sm_overlap_coords s)
                    (\j. ring_additive_group (beal_stap_mod_ring k M)))
             Q
             (beal_jets_flag_overlap_lower k (beal_sm_overlap_coords s) M N))`
      (LABEL_TAC "hc") THENL
       [ASM_SMT_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM BEAL_SM_SERIES_U] THEN
      SUBGOAL_THEN `lib_ultrafilter (FST (beal_sm_series (Z:beal_sm_cx)))`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[beal_pc_series];
        ALL_TAC] THEN
      USE_THEN "r" (fun r -> USE_THEN "hc" (fun hc ->
        let ra = snd(strip_comb(concl r)) in
        let l = el 0 ra and sj = el 1 ra and x = el 2 ra and rr = el 3 ra in
        let u = mk_icomb(`FST:(A)net#B->(A)net`,l) in
        let up = `beal_cone_up d` in
        let pp = list_mk_icomb "beal_pc_probe_shift" [l; sj; x; rr; up] in
        let capr = rand(concl hc) and gg = lhand(concl hc) in
        let th1 = ISPECL [l; sj; x; rr; up] BEAL_PC_PROBE_LEN_SHIFT
        and th2 = REWRITE_RULE[beal_pc_b_probe_scale]
                   (ISPECL [l; sj; x; rr] BEAL_PC_B_PROBE_SCALE_CAP)
        and th3 = REWRITE_RULE[beal_pc_b_probe_scale]
                   (ISPECL [u; sj; gg; capr] BEAL_PC_B_PROBE_SCALE_LE) in
        let mid = lhand(rand(concl th2)) in
        let tgt = rand(concl(REWRITE_CONV[beal_pc_probe_cap]
                   (list_mk_icomb "beal_asym_le"
                     [u; mid; list_mk_icomb "beal_pc_probe_cap" [l; sj; x; pp; up]]))) in
        SUBGOAL_THEN tgt (LABEL_TAC "b") THENL
         [MP_TAC th1 THEN MP_TAC th2 THEN ASM_REWRITE_TAC[] THEN
          DISCH_THEN(fun t2 -> DISCH_THEN(fun t1 ->
            BEAL_ASYM_LINARITH_TAC[t1; t2]));
          ALL_TAC] THEN
        MATCH_MP_TAC BEAL_ASYM_LE_TRANS THEN EXISTS_TAC mid THEN CONJ_TAC THENL
         [MP_TAC th3 THEN ASM_SIMP_TAC[beal_jets_flag_overlap_gain];
          REWRITE_TAC[beal_pc_probe_cap] THEN
          USE_THEN "b" MATCH_ACCEPT_TAC]));
    REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hx") (LABEL_TAC "hf")) THEN
      USE_THEN "hx" (ASSUME_TAC o MATCH_MP BEAL_PC_WORLD_HAS_TAP_MOD_WORLD o
        REWRITE_RULE[BEAL_JB_OVERLAP_MEET_COORDS_MEM] o SPEC `ixinr (Ixn 0)`) THEN
      via_tac THEN
    (* by marker *)
      frame_then (fun fa -> W(fun (asl,w) ->
        let ga = snd(strip_comb w) in
        MP_TAC(REWRITE_RULE[beal_jets_flag_overlap_coord] (ISPECL
         [`k:complex ring`; embtm; `s:beal_input`; `v:complex->bool`;
          `kappa:real`; `Z:beal_sm_cx`;
          el 4 fa; el 5 fa; el 6 fa; `ff:beal_fold`; el 2 ga; el 3 ga;
          `d:real`; `A:real`; `U:real`; rand(el 6 ga)]
         BEAL_JETS_FLAG_OVERLAP_BY_MARKER)))) THEN
      ASM_REWRITE_TAC[];
    (* by taps *)
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tx") (CONJUNCTS_THEN2
        (LABEL_TAC "tc") (CONJUNCTS_THEN2 (LABEL_TAC "ta") (LABEL_TAC "tb")))) THEN
      USE_THEN "ta" (ASSUME_TAC o MATCH_MP BEAL_PC_WORLD_HAS_TAP_MOD_WORLD) THEN
      via_tac THEN
      frame_then (fun fa -> W(fun (asl,w) ->
        let ga = snd(strip_comb w) in
        MP_TAC(REWRITE_RULE[beal_jets_flag_overlap_coord] (ISPECL
         [el 0 fa; `k:complex ring`; embtm; `s:beal_input`; `v:complex->bool`;
          el 4 fa; el 5 fa; el 6 fa; `ff:beal_fold`; el 2 ga; el 3 ga;
          `d:real`; `A:real`; `U:real`; rand(el 6 ga)]
         BEAL_JETS_FLAG_OVERLAP_BY_TAPS)))) THEN
      ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The jet law of the flag overlap from the lower jet interface.             *)
(* ------------------------------------------------------------------------- *)

(* The conclusion is the body of beal_jb_jet_api_flag_overlap (:B) (:I) k    *)
(* emb at s, v, A                                                            *)
let BEAL_JETS_FLAG_OVERLAP = prove
 (`!k emb s v A.
        beal_jets_lower (:R) (:B) (:I) k /\
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\
        v IN tr_arith_fin_place k /\
        beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <= A
        ==> ?loss.
              &0 <= loss /\
              eventually
               (\t. !kappa
                     (Z:beal_sm_cx)
                     si.
                        beal_sm_scaled_model k v kappa Z /\ &0 < kappa
                        ==> ?lp. beal_sm_leaf_pack k Z kappa s si t loss lp)
               at_posinfinity /\
              eventually
               (\U. ?q. 0 < q /\
                        !kappa
                         (Z:beal_sm_cx)
                         N c d.
                            beal_sm_scaled_model k v kappa Z /\ &0 < kappa /\
                            ~(N = 0) /\ q divides N /\ &0 <= d
                            ==> ?Q. beal_sm_flag_overlap k v Z kappa s c d
                                                         A U loss N Q)
               at_posinfinity`,
  let ptm = `P:beal_prism_cx`
  and is_ev th =
    let c = concl th in
    is_comb c && is_comb(rator c) && is_const(rator(rator c)) &&
    fst(dest_const(rator(rator c))) = "eventually" in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  MP_TAC(ISPECL [`k:complex ring`; `v:complex->bool`]
    TR_ARITH_FIN_PLACE_RES_PRIME) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the place datum of the input *)
  SUBGOAL_THEN `beal_place_abs_emb k v (\x:complex. x) (emb v)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PLACE_ABS_EMB_ID; beal_spectral_field; beal_spectral_place_emb];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `v:complex->bool`; `\x:complex. x`;
    `(emb:(complex->bool)->complex->real) v`] BEAL_JETS_LOWER_PRISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN ptm STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:complex ring) v`;
    `beal_spectral_input_band s`] BEAL_JETS_FOLD_EXISTS_FOLD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `ff:beal_fold`) THEN
  EXISTS_TAC
   `beal_jets_fold_loss k (tr_arith_fin_place_res_prime k v)
      ((emb:(complex->bool)->complex->real) v) s ff
      (P:beal_prism_cx)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_FOLD_LOSS_NONNEG THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_JETS_EVENTUALLY_LEAF THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL (INST_TYPE [`:B`,`:A`; `:I#(B)beal_lm_iota`,`:I`]
    BEAL_JETS_FLAG_OVERLAP_EVENTUALLY_GAIN)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(prove(`eventually (\U. &0 <= U) at_posinfinity`,
    REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
    EXISTS_TAC `&0` THEN REWRITE_TAC[])) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `U:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the exponent e and the modulus q = p^(e*2) *)
  SUBGOAL_THEN `&0 < log(&(tr_arith_fin_place_res_prime (k:complex ring) v))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_LOG_PRIME_POS]; ALL_TAC] THEN
  MP_TAC(SPEC
   `(beal_band_hi (beal_spectral_input_band s) * U) /
    log(&(tr_arith_fin_place_res_prime (k:complex ring) v))` REAL_ARCH_LT) THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (ASSUME_TAC o MATCH_MP REAL_LT_IMP_LE)) THEN
  EXISTS_TAC `tr_arith_fin_place_res_prime (k:complex ring) v EXP (e * 2)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[EXP_LT_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* a valid budget that is priced, sized and has n >= e*2 *)
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:complex ring) v`; `&0`; `0`; `e * 2`]
   BEAL_JETS_AMPLE_GE) THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:complex ring) v`;
    `beal_spectral_input_band s`; `ff:beal_fold`; `d:real`; `U:real`]
   BEAL_JETS_FLAG_OVERLAP_EVENTUALLY_SIZED) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check is_ev) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  REWRITE_TAC[BEAL_JETS_AMPLE_EVENTUALLY] THEN
  BEAL_JB_LEAF_BUDGET_TAC THEN
  STRIP_TAC THEN
  BEAL_JB_LEAF_FRAME_TAC THEN
  MATCH_MP_TAC BEAL_JETS_FLAG_OVERLAP_BUILD THEN
  MAP_EVERY EXISTS_TAC
   [`b:beal_budget`; beal_jb_leaf_frame_tm; `e:num`] THEN
  ASM_SMT_TAC[beal_jets_ready; BEAL_SM_SERIES]);;

type_invention_error := false;;
