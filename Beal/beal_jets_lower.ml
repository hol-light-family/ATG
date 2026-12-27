(* ========================================================================= *)
(* The ghost probes of the frame, the frame assembled from the main probe,   *)
(* the ghosts and a placed prism, its realization (ghost windows on global   *)
(* literals are the ordinary windows at shifted frequencies), and THE LOWER  *)
(* JET THEOREM: for a Galois number field the arithmetic prisms give the     *)
(* lower jet interface beal_jets_lower.                                      *)
(*                                                                           *)
(*   BEAL_JETS_BUILD_REINDEX     beal_jets_emb k e is a bijection from the   *)
(*                               Galois group onto the branches              *)
(*   beal_jets_build_reindex_symm k e                                        *)
(*                               its inverse (BEAL_JETS_BUILD_REINDEX_SYMM:  *)
(*                               the two laws of the inverse)                *)
(*   beal_jets_build_ghost k v e kappa Z b s si g                            *)
(*                               the ghost probe of the slot s               *)
(*                               (BEAL_JETS_BUILD_GHOST: a bounded probe)    *)
(*   BEAL_JETS_BUILD_GHOST_TRACKS, _GHOST_LE, _GHOST_KILLED                  *)
(*                               for FST s <= beal_jets_budget_shifts b the  *)
(*                               ghost probes follow the strips, lie below   *)
(*                               the main probe, and their pull along the    *)
(*                               action of beal_jets_prism_eta P s is the    *)
(*                               bottom probe                                *)
(*   beal_jets_build_assemble k v e kappa Z b C                              *)
(*                               the frame (BEAL_JETS_BUILD_ASSEMBLE: it is  *)
(*                               a frame)                                    *)
(*   BEAL_JETS_BUILD_REALIZED    the frame is realized                       *)
(*   BEAL_JETS_LOWER             the lower jet theorem (and the hypothesis   *)
(*                               form BEAL_JETS_LOWER_OF_LAWS)               *)
(*                                                                           *)
(* Encoding (Beal/beal_jets_main.ml and the files below it;                  *)
(* Beal/beal_jet_bounds_lower.ml, Beal/beal_jet_bounds_frame.ml).            *)
(* - A Galois number field is k:K ring with number_field k and               *)
(*   galois_extension (subfield_generated k {},k) I. The embedding of a      *)
(*   place v is given by the place datum (e,av) with beal_place_abs_emb k v  *)
(*   e av; the branch of an automorphism ta is beal_jets_emb k e ta; a slot  *)
(*   is s IN beal_jets_slot k, with the components FST s, SND s.             *)
(* - That beal_jets_emb k e is a bijection is the statement                  *)
(*   BEAL_JETS_BUILD_REINDEX (BIJ); its inverse is the constant              *)
(*   beal_jets_build_reindex_symm k e g, chosen by @.                        *)
(* - beal_jets_build_ghost is a conditional on FST s <=                      *)
(*   beal_jets_budget_shifts b; the heights of the ghost stage at the shift  *)
(*   FST s are beal_jets_build_project_heights of the data of                *)
(*   BEAL_JETS_BUILD_HIGH; the bottom probe is beal_pc_b_probe_bot on        *)
(*   beal_jets_build_x k v Z b.                                              *)
(* - beal_jets_build_assemble k v e kappa Z b C is the tuple (X, lit, C, F,  *)
(*   ghost) of the type beal_frame at the series of the scaled model; that   *)
(*   it is a frame is the statement BEAL_JETS_BUILD_ASSEMBLE (the predicate  *)
(*   beal_jets_frame holds of it). That it is realized is                    *)
(*   beal_jets_realized k v e kappa Z b of it.                               *)
(* - THE THEOREM BEAL_JETS_LOWER. The lower jet interface is the predicate   *)
(*   beal_jets_lower (:R) (:B) (:I) k of Beal/beal_jet_bounds_lower.ml       *)
(*   (phantom types: R the type of the ring of the prisms, B, I the types    *)
(*   of the scaled models); the conclusion is exactly that predicate. The    *)
(*   arithmetic prisms have no constant (Beal/beal_jets_prism_lift.ml): the  *)
(*   hypothesis is written out, for every prime p and absolute value av      *)
(*   above it a prism P with the lifting properties AT THE THREE TYPES THE   *)
(*   PROOF USES (those of BEAL_JETS_BUILD_PLACE). It is discharged in        *)
(*   Beal/beal_jet_bounds_local_jets.ml by BEAL_JETS_PRISMS of               *)
(*   Beal/beal_jets_prism_construction.ml, which is polymorphic in the three *)
(*   types (R is then the type of the constructed prism).                    *)
(*   The profile laws are no hypothesis of BEAL_JETS_LOWER: the file has the *)
(*   needs line of Beal/beal_profile_existence.ml. BEAL_JETS_LOWER_OF_LAWS   *)
(*   is the same statement with the explicit hypothesis that every scaled    *)
(*   model of k has the window laws: it is proved first, and BEAL_JETS_LOWER *)
(*   follows from it by BEAL_PROFILES_LAWS.                                  *)
(* - beal_jets_lower is for every place datum (e,av) of every finite place.  *)
(*   The proof works for every datum (beal_sm_sec, the frame and the prism   *)
(*   are for every datum).                                                   *)
(* - Typing is explicit: the slot, the strips, C a coefficient map.          *)
(* Lemmas: BEAL_JETS_LOWER_EMB_COMPOSE (beal_jets_emb k e ta is              *)
(* beal_jets_emb k e I after the inverse of ta; the inverse is in the        *)
(* Galois group), _TAU (the automorphism of a slot and the homomorphism      *)
(* beal_jets_build_listen at it), _HIGH_TRACKS, _HIGH_HAS_MUL                *)
(* (BEAL_JETS_BUILD_PROJECT_TRACKS and BEAL_JETS_BUILD_PROJECT_HAS_MUL at    *)
(* the data of BEAL_JETS_BUILD_HIGH).                                        *)
(* The proof of BEAL_JETS_BUILD_REINDEX is not a cardinality argument: it    *)
(* uses the dictionary between the Galois group and the complex embeddings   *)
(* of the library (BEAL_GALOIS_COUNT_EMBEDDINGS).                            *)
(* Inputs: Beal/beal_jet_bounds_lower.ml (beal_jets_realized,                *)
(* beal_jets_available, beal_jets_lower), Beal/beal_jets_prism_lift.ml       *)
(* (beal_jets_prism_lifts), Beal/beal_profile_rules.ml (the window laws),    *)
(* Beal/beal_jets_main.ml, Beal/beal_lib_galois_count.ml                     *)
(* (BEAL_GALOIS_COUNT_EMBEDDINGS). Uses the profile laws                     *)
(* (Beal/beal_profile_existence.ml: BEAL_PROFILES_LAWS closes the theorem).  *)
(* Arithmetic priority: real. Every natural-number binder is annotated or    *)
(* fixed by a constant (FST s is a number).                                  *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_lower.ml";;
needs "Beal/beal_jets_prism_lift.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_jets_main.ml";;
needs "Beal/beal_lib_galois_count.ml";;
needs "Beal/beal_profile_existence.ml";;      (* the profile laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The branches of a Galois field are indexed by the Galois group.           *)
(* ------------------------------------------------------------------------- *)

(* beal_jets_emb k e ta is the base embedding beal_jets_emb k e I after the  *)
(* inverse of ta, and the inverse stays in the Galois group                  *)
let BEAL_JETS_LOWER_EMB_COMPOSE = prove
 (`!(k:K ring) v e av ta.
        galois_extension (subfield_generated k {},k) I /\
        beal_place_abs_emb k v e av /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_jets_emb k e I IN complex_embeddings k /\
            inverse ta IN
            group_carrier (galois_group (subfield_generated k {},k) I) /\
            inverse (inverse ta) = ta /\
            beal_jets_emb k e ta = (\x. beal_jets_emb k e I (inverse ta x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `G = galois_group (subfield_generated (k:K ring) {},k) I` THEN
  SUBGOAL_THEN `(I:K->K) IN group_carrier G /\
                inverse (ta:K->K) IN group_carrier G /\
                inverse (inverse ta) = ta`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ID; GROUP_INV; GROUP_INV_INV; GALOIS_GROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_EMB];
    ALL_TAC] THEN
  SUBGOAL_THEN `inverse (ta:K->K) permutes ring_carrier (k:K ring)`
  MP_TAC THENL
   [UNDISCH_TAC `inverse (ta:K->K) IN group_carrier G` THEN
    EXPAND_TAC "G" THEN ASM_SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP PERMUTES_IN_IMAGE th) THEN MP_TAC th) THEN
  REWRITE_TAC[permutes] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[beal_jets_emb; FUN_EQ_THM; RESTRICTION] THEN
  ASM_SMT_TAC[inverse; I_THM]);;

(* beal_jets_emb k e is a bijection from the Galois group onto the branches *)
let BEAL_JETS_BUILD_REINDEX = prove
 (`!(k:K ring) v e av.
        galois_extension (subfield_generated k {},k) I /\
        beal_place_abs_emb k v e av
        ==> BIJ (beal_jets_emb k e)
                (group_carrier (galois_group (subfield_generated k {},k) I))
                (complex_embeddings k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PLACE_ABS_EMB_NUMBER_FIELD) THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `e:K->complex`; `av:complex->real`]
    BEAL_JETS_LOWER_EMB_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "comp") THEN
  SUBGOAL_THEN `beal_jets_emb (k:K ring) e I IN complex_embeddings k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `beal_jets_emb (k:K ring) e I`]
    BEAL_GALOIS_COUNT_EMBEDDINGS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "sur") (LABEL_TAC "inj"))) THEN
  REWRITE_TAC[BIJ; INJ; SURJ] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ c ==> (a /\ b) /\ (a /\ c)`) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_JETS_EMB];
    MAP_EVERY X_GEN_TAC [`ta:K->K`; `tb:K->K`] THEN STRIP_TAC THEN
    USE_THEN "comp" (MP_TAC o SPEC `ta:K->K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (LABEL_TAC "ea")))) THEN
    USE_THEN "comp" (MP_TAC o SPEC `tb:K->K`) THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `h:K->complex` THEN DISCH_TAC THEN
    REMOVE_THEN "sur" (MP_TAC o SPEC `h:K->complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `ta:K->K` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `inverse (ta:K->K)` THEN
    USE_THEN "comp" (MP_TAC o SPEC `ta:K->K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    REMOVE_THEN "comp" (MP_TAC o SPEC `inverse (ta:K->K)`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* The inverse of the bijection: the automorphism of a branch *)
let beal_jets_build_reindex_symm = new_definition
 `beal_jets_build_reindex_symm (k:K ring) (e:K->complex) (g:K->complex) =
    @ta. ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
         beal_jets_emb k e ta = g`;;

(* the laws of the inverse *)
let BEAL_JETS_BUILD_REINDEX_SYMM = prove
 (`!(k:K ring) v e av.
        galois_extension (subfield_generated k {},k) I /\
        beal_place_abs_emb k v e av
        ==> (!g. g IN complex_embeddings k
                 ==> beal_jets_build_reindex_symm k e g IN
                     group_carrier
                       (galois_group (subfield_generated k {},k) I) /\
                     beal_jets_emb k e (beal_jets_build_reindex_symm k e g) =
                     g) /\
            (!ta. ta IN group_carrier
                          (galois_group (subfield_generated k {},k) I)
                  ==> beal_jets_build_reindex_symm k e
                        (beal_jets_emb k e ta) = ta)`,
  ASM_SMT_TAC[BEAL_JETS_BUILD_REINDEX; BIJ; INJ; SURJ; beal_jets_build_reindex_symm]);;

(* ------------------------------------------------------------------------- *)
(* The ghost probes.                                                         *)
(* ------------------------------------------------------------------------- *)

let beal_jets_build_ghost = new_definition
 `beal_jets_build_ghost (k:K ring) (v:K->bool) (e:K->complex) (kappa:real)
                        (Z:beal_sm) (b:beal_budget) (s:num#(K->complex))
                        (si:beal_sector) (g:real->real) =
    if FST s <= beal_jets_budget_shifts b
    then beal_pc_b_probe_pull (beal_sm_series Z) si
           (\z. ring_additive_group (beal_jets_build_x k v Z b z))
           (\z. ring_additive_group (beal_jets_build_q k v Z b z))
           (beal_jets_build_project_heights Z
              (kappa * &(tr_arith_fin_place_res_prime k v) pow (FST s))
              Beal_shape_id
              (beal_jets_build_q k v Z b) (beal_jets_build_mk k v Z b) si g)
           (\z. beal_jets_build_listen k v Z b (FST s)
                  (beal_jets_build_reindex_symm k e (SND s)) z)
    else beal_pc_b_probe_bot (beal_sm_series Z) si
           (\z. ring_additive_group (beal_jets_build_x k v Z b z))`;;

(* the automorphism of a slot: it is in the Galois group, beal_jets_emb k e  *)
(* takes it back to the branch, and beal_jets_build_listen at it is a        *)
(* homomorphism from beal_jets_build_x to beal_jets_build_q                  *)
let BEAL_JETS_LOWER_TAU = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) b s.
        beal_sm_scaled_model k v kappa Z /\
        galois_extension (subfield_generated k {},k) I /\
        beal_place_abs_emb k v e av /\
        s IN beal_jets_slot k
        ==> beal_jets_build_reindex_symm k e (SND s) IN
            group_carrier (galois_group (subfield_generated k {},k) I) /\
            beal_jets_emb k e (beal_jets_build_reindex_symm k e (SND s)) =
            SND s /\
            (!n z. ring_homomorphism
                     (beal_jets_build_x k v Z b z,beal_jets_build_q k v Z b z)
                     (beal_jets_build_listen k v Z b n
                        (beal_jets_build_reindex_symm k e (SND s)) z)) /\
            (!n z. group_homomorphism
                     (ring_additive_group (beal_jets_build_x k v Z b z),
                      ring_additive_group (beal_jets_build_q k v Z b z))
                     (beal_jets_build_listen k v Z b n
                        (beal_jets_build_reindex_symm k e (SND s)) z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_slot; IN_ELIM_THM] THEN
  ASM_SMT_TAC[BEAL_JETS_BUILD_REINDEX_SYMM; BEAL_JETS_BUILD_LISTEN;
    GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP]);;

(* The heights of the ghost stage (BEAL_JETS_BUILD_HIGH) follow the strips *)
let BEAL_JETS_LOWER_HIGH_TRACKS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (s:num) si.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        s <= beal_jets_budget_shifts b
        ==> beal_jets_build_tracks b (beal_sm_series Z) si
              (\z. ring_additive_group (beal_jets_build_q k v Z b z))
              (beal_jets_build_project_heights Z
                 (kappa * &(tr_arith_fin_place_res_prime k v) pow s)
                 Beal_shape_id
                 (beal_jets_build_q k v Z b) (beal_jets_build_mk k v Z b)
                 si)`,
  ASM_SIMP_TAC[BEAL_JETS_BUILD_PROJECT_TRACKS; BEAL_JETS_BUILD_Q;
    BEAL_JETS_BUILD_HIGH]);;

(* the ghost probe is a bounded probe, for every slot *)
let BEAL_JETS_BUILD_GHOST = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) b s si g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        galois_extension (subfield_generated k {},k) I /\
        beal_place_abs_emb k v e av /\
        s IN beal_jets_slot k /\
        beal_jets_strip b g
        ==> beal_pc_b_probe (beal_sm_series Z) si
              (\z. ring_additive_group (beal_jets_build_x k v Z b z))
              (beal_jets_build_ghost k v e kappa Z b s si g)`,
  ASM_SMT_TAC[BEAL_JETS_MAIN_GROUPS; beal_jets_build_ghost; BEAL_PC_B_PROBE_PULL;
    BEAL_JETS_TAP_HIGH_HEIGHTS; BEAL_JETS_LOWER_TAU; BEAL_PC_B_PROBE_BOT]);;

let BEAL_JETS_BUILD_GHOST_TRACKS = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) b s si.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        galois_extension (subfield_generated k {},k) I /\
        beal_place_abs_emb k v e av /\
        s IN beal_jets_slot k /\
        FST s <= beal_jets_budget_shifts b
        ==> beal_jets_build_tracks b (beal_sm_series Z) si
              (\z. ring_additive_group (beal_jets_build_x k v Z b z))
              (beal_jets_build_ghost k v e kappa Z b s si)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `b:beal_budget` o
    MATCH_MP BEAL_JETS_MAIN_GROUPS) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  ASM_REWRITE_TAC[beal_jets_build_ghost] THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_TRACKS_PULL; BEAL_JETS_TAP_HIGH_HEIGHTS;
    BEAL_JETS_LOWER_TAU; BEAL_JETS_LOWER_HIGH_TRACKS; ETA_AX]);;

(* BEAL_JETS_BUILD_PROJECT_HAS_MUL at the data of BEAL_JETS_BUILD_HIGH *)
let BEAL_JETS_LOWER_HIGH_HAS_MUL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (s:num) si g W zz x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g /\
        (!z. zz z IN ring_carrier (beal_jets_build_q k v Z b z)) /\
        beal_pc_world_has W
          (beal_jets_build_project_heights Z
             (kappa * &(tr_arith_fin_place_res_prime k v) pow s)
             Beal_shape_id
             (beal_jets_build_q k v Z b) (beal_jets_build_mk k v Z b) si g) x
        ==> beal_pc_world_has W
              (beal_jets_build_project_heights Z
                 (kappa * &(tr_arith_fin_place_res_prime k v) pow s)
                 Beal_shape_id
                 (beal_jets_build_q k v Z b) (beal_jets_build_mk k v Z b)
                 si g)
              (\z w. ring_mul (beal_jets_build_q k v Z b z) (zz z) (x z w))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_BUILD_PROJECT_HAS_MUL THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`; `b:beal_budget`] THEN
  ASM_SMT_TAC[BEAL_JETS_BUILD_Q; BEAL_JETS_BUILD_HIGH]);;

let BEAL_JETS_BUILD_GHOST_LE = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) b s si g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        galois_extension (subfield_generated k {},k) I /\
        beal_place_abs_emb k v e av /\
        s IN beal_jets_slot k /\
        FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g
        ==> beal_pc_probe_le
              (beal_jets_build_ghost k v e kappa Z b s si g)
              (beal_jets_build_main_probe k v kappa Z b si g)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `b:beal_budget` o
    MATCH_MP BEAL_JETS_MAIN_GROUPS) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_LOWER_TAU) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ta = beal_jets_build_reindex_symm (k:K ring) e
                     (SND(s:num#(K->complex)))` THEN
  ABBREV_TAC `n = FST(s:num#(K->complex))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!z c. c IN ring_carrier
                  (beal_jets_build_t (k:K ring) v (Z:beal_sm)
                     (beal_jets_budget_n b) z)
           ==> beal_jets_build_late k v Z b n z c IN
               ring_carrier (beal_jets_build_q k v Z b z)) /\
    (!z i. i < beal_jets_over_ix k
           ==> beal_jets_build_branch k v Z b ta z
                 (beal_jets_over_basis k i) IN
               ring_carrier (beal_jets_build_q k v Z b z))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_OVER_BASIS o
      MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
    REWRITE_TAC[free_basis] THEN
    ASM_MESON_TAC[BEAL_JETS_BUILD_LATE; BEAL_JETS_BUILD_BRANCH;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_jets_build_ghost; BEAL_PC_PROBE_LE_IFF;
    BEAL_JETS_BUILD_HAS_MAIN; BEAL_PC_B_PROBE_HAS_PULL;
    BEAL_JETS_TAP_HIGH_HEIGHTS; BEAL_JETS_TAP_HAS_TAP; beal_pc_val;
    RING_ADDITIVE_GROUP; BEAL_JETS_BUILD_LISTEN_SUM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_JETS_MAIN_HAS_SUM_MUL THEN
  MAP_EVERY EXISTS_TAC [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW; BEAL_JETS_TAP_HIGH_HEIGHTS;
    FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_JETS_MAIN_PROJ_IN;
    BEAL_JETS_LOWER_HIGH_HAS_MUL; BEAL_JETS_BUILD_HAS_LATE]);;

let BEAL_JETS_BUILD_GHOST_KILLED = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) b (P:beal_prism) C s si g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        galois_extension (subfield_generated k {},k) I /\
        beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_coeff (beal_sm_uu Z) (beal_jets_prism_ring P)
                        (beal_jets_build_x k v Z b) C /\
        beal_jets_build_placed k v e av Z b P C /\
        s IN beal_jets_slot k /\
        FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g
        ==> beal_pc_b_probe_pull (beal_sm_series Z) si
              (\z. ring_additive_group (beal_jets_build_x k v Z b z))
              (\z. ring_additive_group (beal_jets_build_x k v Z b z))
              (beal_jets_build_ghost k v e kappa Z b s si g)
              (beal_jets_coeff_act (beal_jets_build_x k v Z b) C
                                   (beal_jets_prism_eta P s)) =
            beal_pc_b_probe_bot (beal_sm_series Z) si
              (\z. ring_additive_group (beal_jets_build_x k v Z b z))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `b:beal_budget` o
    MATCH_MP BEAL_JETS_MAIN_GROUPS) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_LOWER_TAU) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ta = beal_jets_build_reindex_symm (k:K ring) e
                     (SND(s:num#(K->complex)))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. (C:R->beal_sm_iota->idx) (beal_jets_prism_eta (P:beal_prism) s) z IN
        ring_carrier (beal_jets_build_x (k:K ring) v (Z:beal_sm) b z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_COEFF_REP; BEAL_JETS_PRISM_ETA];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_jets_build_ghost; BEAL_PC_B_PROBE_PULL_PULL;
    BEAL_JETS_TAP_HIGH_HEIGHTS; beal_jets_coeff_act; BEAL_JETS_BASE_MUL_HOM] THEN
  W(MP_TAC o PART_MATCH (rator o lhand o rand) BEAL_PC_B_PROBE_PULL_ZERO o
    rator o lhand o snd) THEN
  ASM_SIMP_TAC[BEAL_JETS_TAP_HIGH_HEIGHTS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_PULL_CONGR THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES_U; GROUP_HOMOMORPHISM_TRIVIAL;
    BEAL_JETS_TAP_HIGH_HEIGHTS] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:beal_sm_iota` THEN
    MATCH_MP_TAC BEAL_JETS_BASE_HOM_COMPOSE THEN
    ASM_SMT_TAC[BEAL_JETS_BASE_MUL_HOM];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`FST(s:num#(K->complex))`; `ta:K->K`] o
    MATCH_MP BEAL_JETS_BUILD_PLACED_ETA) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_MUL_LZERO;
    RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The frame and its realization.                                            *)
(* ------------------------------------------------------------------------- *)

(* The frame (X, lit, C, F, ghost) *)
let beal_jets_build_assemble = new_definition
 `beal_jets_build_assemble (k:K ring) (v:K->bool) (e:K->complex)
                           (kappa:real) (Z:beal_sm) (b:beal_budget)
                           (C:R->beal_sm_iota->idx) =
    (beal_jets_build_x k v Z b,
     beal_jets_build_lit k v Z b,
     C,
     beal_jets_build_main_probe k v kappa Z b,
     beal_jets_build_ghost k v e kappa Z b)`;;

(* It is a frame of the series of the scaled model over the prism. The       *)
(* comments in the proof name the conjuncts of beal_jets_frame by their      *)
(* projections (Beal/beal_jet_bounds_frame.ml).                              *)
let BEAL_JETS_BUILD_ASSEMBLE = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) b (P:beal_prism) C.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        galois_extension (subfield_generated k {},k) I /\
        beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_coeff (beal_sm_uu Z) (beal_jets_prism_ring P)
                        (beal_jets_build_x k v Z b) C /\
        beal_jets_build_placed k v e av Z b P C
        ==> beal_jets_frame (beal_sm_series Z) k
              (tr_arith_fin_place_res_prime k v) av P b
              (beal_jets_build_assemble k v e kappa Z b C)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_jets_frame; beal_jets_build_assemble;
              BEAL_JETS_FRAME_CLAUSES; BEAL_SM_SERIES_U] THEN
  REPEAT CONJ_TAC THENL
   [(* BEAL_JETS_FRAME_FINITE *)
    ASM_MESON_TAC[BEAL_JETS_BUILD_X];
    (* BEAL_JETS_FRAME_LITERAL *)
    ASM_SMT_TAC[BEAL_JETS_BUILD_LIT];
    (* BEAL_JETS_FRAME_C *)
    FIRST_ASSUM ACCEPT_TAC;
    (* BEAL_JETS_FRAME_COMPATIBLE *)
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP BEAL_JETS_BUILD_PLACED_COMPATIBILITY);
    (* BEAL_JETS_FRAME_F *)
    ASM_SMT_TAC[BEAL_JETS_BUILD_MAIN_PROBE];
    (* BEAL_JETS_FRAME_CAP_F *)
    ASM_SMT_TAC[BEAL_JETS_BUILD_CAP_MAIN];
    (* BEAL_JETS_FRAME_CEIL_F *)
    ASM_SMT_TAC[BEAL_JETS_BUILD_TRACKS_MAIN; BEAL_JETS_BUILD_TRACKS_CEIL;
      beal_jets_strip_ceil];
    (* BEAL_JETS_FRAME_SUP_F *)
    ASM_SMT_TAC[BEAL_JETS_BUILD_TRACKS_MAIN; BEAL_JETS_BUILD_TRACKS_SUP];
    (* BEAL_JETS_FRAME_COOL_F *)
    ASM_SMT_TAC[BEAL_JETS_BUILD_TRACKS_MAIN; BEAL_JETS_BUILD_TRACKS_COOL];
    (* BEAL_JETS_FRAME_INTERP_F *)
    ASM_SMT_TAC[BEAL_JETS_BUILD_TRACKS_MAIN; BEAL_JETS_BUILD_TRACKS_CURVED];
    (* BEAL_JETS_FRAME_SATURATE *)
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_JETS_BUILD_SATURATE_MAIN];
    (* BEAL_JETS_FRAME_STABLE *)
    ASM_SMT_TAC[BEAL_JETS_BUILD_STABLE_MAIN];
    (* BEAL_JETS_FRAME_TEICH *)
    ASM_SMT_TAC[BEAL_JETS_BUILD_TEICH_MAIN];
    (* BEAL_JETS_FRAME_GATE *)
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_JETS_BUILD_GATE_MAIN];
    (* BEAL_JETS_FRAME_GHOST *)
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_JETS_BUILD_GHOST];
    (* BEAL_JETS_FRAME_GHOST_LE *)
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_JETS_BUILD_GHOST_LE];
    (* BEAL_JETS_FRAME_GHOST_KILLED *)
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_JETS_BUILD_GHOST_KILLED];
    (* BEAL_JETS_FRAME_SUP_GHOST *)
    ASM_SMT_TAC[BEAL_JETS_BUILD_GHOST_TRACKS; BEAL_JETS_BUILD_TRACKS_SUP];
    (* BEAL_JETS_FRAME_INTERP_GHOST *)
    ASM_SMT_TAC[BEAL_JETS_BUILD_GHOST_TRACKS; BEAL_JETS_BUILD_TRACKS_CURVED];
    (* BEAL_JETS_FRAME_CAP_GHOST_LE *)
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `b:beal_budget` o
      MATCH_MP BEAL_JETS_MAIN_GROUPS) THEN
    ASM_REWRITE_TAC[beal_jets_build_ghost] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `b:beal_budget`;
      `FST(s:num#(K->complex))`] BEAL_JETS_BUILD_HIGH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_B_PROBE_CAP_PULL_LE o
      lhand o snd) THEN
    ASM_SIMP_TAC[BEAL_JETS_TAP_HIGH_HEIGHTS; BEAL_JETS_LOWER_TAU;
      BEAL_JETS_BUILD_PROJECT_CAP; BEAL_JETS_BUILD_Q; beal_prof_shape_dim;
      REAL_MUL_LID];
    (* BEAL_JETS_FRAME_LE_CAP_GHOST *)
    ASM_SIMP_TAC[beal_jets_build_ghost; BEAL_JETS_BUILD_LE_CAP_HIGH;
      BEAL_JETS_LOWER_TAU]]);;

let BEAL_JETS_BUILD_REALIZED = prove
 (`!(k:K ring) v kappa e av (Z:beal_sm) b (P:beal_prism) C.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        galois_extension (subfield_generated k {},k) I /\
        beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_coeff (beal_sm_uu Z) (beal_jets_prism_ring P)
                        (beal_jets_build_x k v Z b) C /\
        beal_jets_build_placed k v e av Z b P C
        ==> beal_jets_realized k v e kappa Z b
              (beal_jets_build_assemble k v e kappa Z b C)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_jets_realized; beal_jets_build_assemble;
              BEAL_JETS_FRAME_CLAUSES] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `b:beal_budget` o
    MATCH_MP BEAL_JETS_MAIN_GROUPS) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `b:beal_budget`;
    `n:num`; `beal_cut_j c`; `g:real->real`] BEAL_JETS_TAP_HIGH_HEIGHTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_RAW) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) o
    MATCH_MP BEAL_JETS_BUILD_SR_INV) THEN
  ASM_SIMP_TAC[beal_jets_build_ghost; beal_pc_b_probe_pull;
    BEAL_JETS_BUILD_REINDEX_SYMM; GSYM BEAL_PC_PROBE_PULL_FOCUS; BEAL_CUT_LE;
    GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; BEAL_JETS_BUILD_LISTEN;
    BEAL_PC_WORLD_HAS_PULL; BEAL_PC_PROBE_FOCUS; BEAL_JETS_BUILD_LIT_MOD_O;
    BEAL_JETS_BUILD_LISTEN_R; BEAL_JETS_BUILD_BRANCH_DEF;
    BEAL_PC_WORLD_HAS_TAP; beal_pc_val; RING_ADDITIVE_GROUP;
    BEAL_JETS_BUILD_PL_IN; BEAL_PC_WORLD_TYPED_MAP; BEAL_PC_WORLD_AT_MAP] THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_SM_REALIZES_PROFILE_GLOB)) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `b:beal_budget`;
    `kappa * &(tr_arith_fin_place_res_prime (k:K ring) v) pow n`;
    `Beal_shape_id`; `beal_jets_build_q (k:K ring) v (Z:beal_sm) b`;
    `beal_jets_build_mk (k:K ring) v (Z:beal_sm) b`; `c:beal_cut`;
    `g:real->real`] BEAL_JETS_BUILD_PROJECT_HAS_FOCUS) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; beal_sm_realizes_profile;
    BEAL_JETS_BUILD_Q; BEAL_JETS_BUILD_HIGH; BEAL_PC_WORLD_HAS_TAP;
    BEAL_JETS_BASE_RING_GROUPS; BEAL_SM_R_FINITE; BEAL_PROF_SHAPE_ID_X;
    RING_ADDITIVE_GROUP; BEAL_PC_WORLD_TYPED_MAP; BEAL_PC_WORLD_AT_MAP]));;

(* ------------------------------------------------------------------------- *)
(* The lower jet theorem.                                                    *)
(* ------------------------------------------------------------------------- *)

(* The lower jet theorem, with the profile laws as an explicit hypothesis *)
let BEAL_JETS_LOWER_OF_LAWS = prove
 (`!(k:K ring).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        (!v kappa (Z:beal_sm).
             beal_sm_scaled_model k v kappa Z
             ==> beal_sm_window_laws k v kappa Z) /\
        (!p av. beal_pabs p av
                ==> ?P:beal_prism.
                        beal_jets_prism k p av P /\
                        beal_jets_prism_lifts k p av P
                          (:(beal_sm_iota->idx)->bool)
                          (:(beal_sm_iota->idx->bool)->bool)
                          (:(beal_sm_iota->idx)->bool))
        ==> beal_jets_lower (:R) (:B) (:I) k`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_jets_lower] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`tr_arith_fin_place_res_prime (k:K ring) v`; `av:complex->real`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[BEAL_PLACE_ABS_EMB_PABS]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `P:beal_prism` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_jets_available] THEN
  ASM_SMT_TAC[BEAL_JETS_BUILD_PLACE; BEAL_JETS_BUILD_ASSEMBLE;
    BEAL_JETS_BUILD_REALIZED]);;

(* The lower jet theorem. It rests on two other components: the profile      *)
(* laws (BEAL_PROFILES_LAWS, used in the proof) and the arithmetic prisms    *)
(* (a hypothesis, written out)                                               *)
let BEAL_JETS_LOWER = prove
 (`!(k:K ring).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        (!p av. beal_pabs p av
                ==> ?P:beal_prism.
                        beal_jets_prism k p av P /\
                        beal_jets_prism_lifts k p av P
                          (:(beal_sm_iota->idx)->bool)
                          (:(beal_sm_iota->idx->bool)->bool)
                          (:(beal_sm_iota->idx)->bool))
        ==> beal_jets_lower (:R) (:B) (:I) k`,
  ASM_SMT_TAC[BEAL_JETS_LOWER_OF_LAWS; BEAL_PROFILES_LAWS]);;

type_invention_error := false;;
