(* ------------------------------------------------------------------------- *)
(* Resetting a grammar: per-kit invariants (tr_tensor_diagonal_grammar_well) *)
(* and conditions for a round of surgery (tr_tensor_diagonal_grammar_ready); *)
(* the reset of a well-bounded kit into a cut-ready deck whose records are   *)
(* environments of labels (profile of a kit record, panel certificate code,  *)
(* separator code) and whose numerical states are the kit records with that  *)
(* profile, refining the kit exactly (TR_TENSOR_DIAGONAL_GRAMMAR_RESET);     *)
(* initialization of kits from slabs (tr_tensor_diagonal_grammar_init_kit);  *)
(* volume and bill accounting across bundles, the invariant                  *)
(* tr_tensor_diagonal_grammar_budgeted, counting under a volume cap, the     *)
(* final trim.                                                               *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_grammar_knit.ml,       *)
(* Tensor/tr_tensor_diagonal_grammar_project.ml,                             *)
(* Tensor/tr_tensor_diagonal_grammar_replace.ml and                          *)
(* Tensor/tr_tensor_diagonal_disk_spec.ml):                                  *)
(* - Kits, decks and cut decks are the records of the first three of these   *)
(*   files; kit records R, socket keys M, statistics D are types. The        *)
(*   statistics have an explicit finite carrier Dx:D->bool (first argument   *)
(*   of tr_tensor_diagonal_grammar_well, tr_tensor_diagonal_grammar_ready    *)
(*   and the reset constructions); their number is CARD Dx. Charge bounds    *)
(*   are stated on Dx. tr_tensor_diagonal_grammar_well also requires the kit *)
(*   charges to vanish outside Dx (canonical form): the profile stores the   *)
(*   charge function of a record, so that the reset deck has exactly the     *)
(*   charges of the kit (equal as functions) while the set of profiles stays *)
(*   finite. The charges of tr_tensor_diagonal_grammar_init_kit vanish       *)
(*   everywhere.                                                             *)
(* - Typing hypotheses are explicit: tr_tensor_diagonal_kit b U, cut deck    *)
(*   validity, FINITE, configurations in tr_tensor_diagonal_knit_cfg,        *)
(*   families in cartesian_product. tr_tensor_diagonal_grammar_ready takes   *)
(*   the cap K as an argument.                                               *)
(* - The reset data (cert, sep, send) are a define_type record of type       *)
(*   (A,B,C)tr_tensor_diagonal_grammar_reset (cert alphabet A, separator     *)
(*   alphabet B, kit records C) with validity                                *)
(*   tr_tensor_diagonal_grammar_reset Dx b U rate K w Z n p. The sockets     *)
(*   that send gives are pairs num#num.                                      *)
(* - Profiles, labels and tiles are the sets                                 *)
(*   tr_tensor_diagonal_grammar_reset_Profile (capital P:                    *)
(*   tr_tensor_diagonal_grammar_reset_profile is the function),              *)
(*   _reset_label, _reset_tile; _reset_profile takes the kit, _reset_data    *)
(*   and _reset_terminal take no reset data; tiles are canonical             *)
(*   environments (tr_tensor_diagonal_env) passing the test.                 *)
(*   tr_tensor_diagonal_grammar_reset_deck is a cut deck with records the    *)
(*   tiles, keys the darts of labels, sockets tr_tensor_diagonal_env_sock    *)
(*   (no new constant), part names the whole type num and states the kit     *)
(*   records; its validity is TR_TENSOR_DIAGONAL_GRAMMAR_RESET_DECK. That    *)
(*   the full kit of its deck projects to the kit and refines it are the     *)
(*   theorems TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROJ and _RESET_REFINES, for  *)
(*   the forgetful map SND.                                                  *)
(* - Existence and uniqueness of a lift f with values in the tiles is        *)
(*   tr_tensor_diagonal_unique_labelling on V. Vertex sets in                *)
(*   TR_TENSOR_DIAGONAL_GRAMMAR_RESET_REALIZE, _RESET_PASS, _RESET_SOUND,    *)
(*   _RESET_UNIQUE_LIFT are of any type.                                     *)
(* - tr_tensor_diagonal_grammar_init_kit is polymorphic in the statistics    *)
(*   type (all charges zero); tr_tensor_diagonal_grammar_init_gate is the    *)
(*   one-coordinate gate at a given statistic t. The records of the kit are  *)
(*   pairs (vertex, state) (tr_tensor_diagonal_sigma), its keys (dart,       *)
(*   number) pairs. TR_TENSOR_DIAGONAL_GRAMMAR_INIT_SOCKET_MATCH,            *)
(*   _INIT_SOCKET_INJ, _INIT_UNIFORM, _INIT_CANONICAL and                    *)
(*   _INIT_CANONICAL_OF are lemmas for the proofs of this file.              *)
(* - tr_tensor_diagonal_grammar_volume, _bill, _budgeted take the index set  *)
(*   Ix of the bundle and the knits (kits); families of configurations are   *)
(*   members of cartesian_product. All slabs and kits of a bundle have the   *)
(*   same types.                                                             *)
(* - TR_TENSOR_DIAGONAL_GRAMMAR_RESET has no hypothesis for the panel        *)
(*   certificates: its proof cites                                           *)
(*   TR_TENSOR_DIAGONAL_HAS_PANEL_CERT_ASSEMBLY_STEP, for which this file    *)
(*   also needs Tensor/tr_tensor_diagonal_disk_panel.ml.                     *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_grammar_replace.ml";;
needs "Tensor/tr_tensor_diagonal_grammar_spec.ml";;
needs "Tensor/tr_tensor_diagonal_disk_panel.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Per-kit invariant and readiness for surgery.                              *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_well = new_definition
 `tr_tensor_diagonal_grammar_well (Dx:D->bool) (U:(R,M,D)tr_tensor_diagonal_kit) K w Z n <=>
    (!x c. c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit U) x
           ==> tr_tensor_diagonal_mcard c <= n) /\
    (!r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U)
         ==> tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit U) r <= K) /\
    (!r d. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) /\ d IN Dx
           ==> abs (tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit U) r d) <= &Z) /\
    (!r d. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) /\ ~(d IN Dx)
           ==> tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit U) r d = &0) /\
    (!h. CARD {r | r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) /\
                   tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit U) r <= h}
         <= 2 EXP ((h + 1) * w))`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_WELL_CARD = prove
 (`!b (Dx:D->bool) (U:(R,M,D)tr_tensor_diagonal_kit) K w Z n.
     tr_tensor_diagonal_kit b U /\ tr_tensor_diagonal_grammar_well Dx U K w Z n
     ==> CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U)) <= 2 EXP ((K + 1) * w)`,
  MAP_EVERY X_GEN_TAC [`b:num`; `Dx:D->bool`; `U:(R,M,D)tr_tensor_diagonal_kit`; `kk:num`; `w:num`; `z:num`;
                       `n:num`] THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_well] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `kk:num`) THEN
  MATCH_MP_TAC(ARITH_RULE `a = b ==> b <= c ==> a <= c:num`) THEN AP_TERM_TAC THEN
  ASM SET_TAC[]);;

let tr_tensor_diagonal_grammar_ready = new_definition
 `tr_tensor_diagonal_grammar_ready (Dx:D->bool) K (L:(D,I,M,R,S)tr_tensor_diagonal_grammar_cut_deck) w Z n <=>
    (!x c. c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit L) x
           ==> tr_tensor_diagonal_mcard c <= n) /\
    (!r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit L)
         ==> tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_grammar_cut_deck_knit L) r <= K) /\
    (!r d. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit L) /\ d IN Dx
           ==> abs (tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_grammar_cut_deck_knit L) r d) <= &Z) /\
    (CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit L)) + 2) EXP K <= 2 EXP w /\
    (!r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit L)
         ==> tr_tensor_diagonal_local_rule_small
               (tr_tensor_diagonal_deck_rule (tr_tensor_diagonal_grammar_cut_deck_deck L) r) ((K + 1) * (2 * w))) /\
    (!r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit L) /\
         tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_grammar_cut_deck_knit L) r = 0
         ==> tr_tensor_diagonal_local_rule_small
               (tr_tensor_diagonal_deck_rule (tr_tensor_diagonal_grammar_cut_deck_deck L) r) (2 * w)) /\
    (!r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit L)
         ==> CARD (tr_tensor_diagonal_local_rule_state
                     (tr_tensor_diagonal_deck_rule (tr_tensor_diagonal_grammar_cut_deck_deck L) r)) <=
             2 EXP ((tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_grammar_cut_deck_knit L) r + 1) * w))`;;

(* Label cost ceiling for planning the reset.                                *)

let tr_tensor_diagonal_grammar_overhead = new_definition
 `tr_tensor_diagonal_grammar_overhead K e n Z d =
    let prof = (n + 1) * (2 * ((K + 1) * (2 * Z + 1) EXP d)) in
    let label = prof * ((n + n + 2) EXP 1000 * (n + 2) EXP e) in
    (label * (label * 4) EXP 4 + 2) EXP K`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_OVERHEAD_MONO = prove
 (`!K e n n' Z Z' d d'.
     n <= n' /\ Z <= Z' /\ d <= d'
     ==> tr_tensor_diagonal_grammar_overhead K e n Z d <= tr_tensor_diagonal_grammar_overhead K e n' Z' d'`,
  MAP_EVERY X_GEN_TAC [`kk:num`; `e:num`; `n:num`; `n':num`; `z:num`; `z':num`; `d:num`; `d':num`] THEN
  STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_overhead; LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `!a b. a <= b ==> (a * (a * 4) EXP 4 + 2) EXP kk <= (b * (b * 4) EXP 4 + 2) EXP kk`
  MATCH_MP_TAC THENL
   [ASM_SMT_TAC[EXP_MONO_LE_IMP; LE_ADD2; LE_MULT2];
    ALL_TAC] THEN
  MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL] THEN
    MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL] THEN
    TRANS_TAC LE_TRANS `(2 * z' + 1) EXP d` THEN ASM_SMT_TAC[EXP_MONO_LE_IMP; LE_EXP];
    MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THEN MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Reset data.                                                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_reset_INDUCT,tr_tensor_diagonal_grammar_reset_RECURSION = define_type
 "tr_tensor_diagonal_grammar_reset =
    tr_tensor_diagonal_grammar_mk_reset ((A)tr_tensor_diagonal_panel_cert) ((B)tr_tensor_diagonal_sep_scheme)
      (C->num->num#num)";;

let tr_tensor_diagonal_grammar_reset_cert = define
 `tr_tensor_diagonal_grammar_reset_cert
    (tr_tensor_diagonal_grammar_mk_reset (ct:(X)tr_tensor_diagonal_panel_cert) (sp:(Y)tr_tensor_diagonal_sep_scheme)
       (sd:R->num->num#num)) = ct`;;

let tr_tensor_diagonal_grammar_reset_sep = define
 `tr_tensor_diagonal_grammar_reset_sep
    (tr_tensor_diagonal_grammar_mk_reset (ct:(X)tr_tensor_diagonal_panel_cert) (sp:(Y)tr_tensor_diagonal_sep_scheme)
       (sd:R->num->num#num)) = sp`;;

let tr_tensor_diagonal_grammar_reset_send = define
 `tr_tensor_diagonal_grammar_reset_send
    (tr_tensor_diagonal_grammar_mk_reset (ct:(X)tr_tensor_diagonal_panel_cert) (sp:(Y)tr_tensor_diagonal_sep_scheme)
       (sd:R->num->num#num)) = sd`;;

let tr_tensor_diagonal_grammar_reset = new_definition
 `tr_tensor_diagonal_grammar_reset (Dx:D->bool) b (U:(R,M,D)tr_tensor_diagonal_kit) rate K w Z n
      (p:(X,Y,R)tr_tensor_diagonal_grammar_reset) <=>
    tr_tensor_diagonal_grammar_well Dx U K w Z n /\
    tr_tensor_diagonal_panel_cert n b (tr_tensor_diagonal_grammar_reset_cert p) /\
    tr_tensor_diagonal_sep_scheme n rate K (tr_tensor_diagonal_grammar_reset_sep p) /\
    tr_tensor_diagonal_same_matches (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U))
      (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U)) (tr_tensor_diagonal_grammar_reset_send p) /\
    (!r i. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) /\ i < 4
           ==> MAX (FST (tr_tensor_diagonal_grammar_reset_send p r i))
                   (SND (tr_tensor_diagonal_grammar_reset_send p r i)) < 2 EXP ((K + 1) * (2 * w))) /\
    (!r i. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) /\
           tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit U) r = 0 /\ i < 4
           ==> MAX (FST (tr_tensor_diagonal_grammar_reset_send p r i))
                   (SND (tr_tensor_diagonal_grammar_reset_send p r i)) < 2 EXP (2 * w))`;;

(* Structural data retained from a record.                                  *)

let tr_tensor_diagonal_grammar_reset_Profile = new_definition
 `tr_tensor_diagonal_grammar_reset_Profile b (Dx:D->bool) K Z =
    {((t:num option),(bt:bool),(h:num),(f:D->int)) | t,bt,h,f |
       (!i. t = SOME i ==> i < b) /\ h < K + 1 /\
       (!d. d IN Dx ==> abs (f d) <= &Z) /\ (!d. ~(d IN Dx) ==> f d = &0)}`;;

let tr_tensor_diagonal_grammar_reset_profile = new_definition
 `tr_tensor_diagonal_grammar_reset_profile (U:(R,M,D)tr_tensor_diagonal_kit) r =
    (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit U) r,
     tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit U) r,
     tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit U) r,
     tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit U) r)`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROFILE_MEM = prove
 (`!b (Dx:D->bool) K Z t bt h f.
     (t,bt,h,f) IN tr_tensor_diagonal_grammar_reset_Profile b Dx K Z <=>
     (!i. t = SOME i ==> i < b) /\ h < K + 1 /\
     (!d. d IN Dx ==> abs (f d) <= &Z) /\ (!d. ~(d IN Dx) ==> f d = &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_reset_Profile; IN_ELIM_THM; PAIR_EQ] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_ENV_UNIV = prove
 (`!(X:B->bool) e. e IN tr_tensor_diagonal_env X ==> e IN tr_tensor_diagonal_env (:B)`,
  ASM_SMT_TAC[tr_tensor_diagonal_env; tr_tensor_diagonal_dart; IN_CROSS_FST_SND;
    IN_CARTESIAN_PRODUCT]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROFILE_IN = prove
 (`!b (Dx:D->bool) (U:(R,M,D)tr_tensor_diagonal_kit) K w Z n r.
     tr_tensor_diagonal_kit b U /\ tr_tensor_diagonal_grammar_well Dx U K w Z n /\
     r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U)
     ==> tr_tensor_diagonal_grammar_reset_profile U r IN tr_tensor_diagonal_grammar_reset_Profile b Dx K Z`,
  ASM_SMT_TAC[tr_tensor_diagonal_kit; tr_tensor_diagonal_knit; tr_tensor_diagonal_grammar_well;
    tr_tensor_diagonal_grammar_reset_profile; TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROFILE_MEM]);;

let tr_tensor_diagonal_grammar_reset_label = new_definition
 `tr_tensor_diagonal_grammar_reset_label b (Dx:D->bool) K Z (p:(X,Y,R)tr_tensor_diagonal_grammar_reset) =
    tr_tensor_diagonal_grammar_reset_Profile b Dx K Z CROSS
    (tr_tensor_diagonal_panel_cert_alphabet (tr_tensor_diagonal_grammar_reset_cert p) CROSS
     tr_tensor_diagonal_sep_scheme_alphabet (tr_tensor_diagonal_grammar_reset_sep p))`;;

let tr_tensor_diagonal_grammar_reset_test = new_definition
 `tr_tensor_diagonal_grammar_reset_test (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)
      (e:(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) <=>
    tr_tensor_diagonal_panel_cert_test (tr_tensor_diagonal_grammar_reset_cert p)
      (tr_tensor_diagonal_env_map (\l:((num)option#bool#num#(D->int))#X#Y. FST (FST l),FST (SND l)) e) /\
    tr_tensor_diagonal_sep_scheme_test (tr_tensor_diagonal_grammar_reset_sep p)
      (tr_tensor_diagonal_env_map
         (\l:((num)option#bool#num#(D->int))#X#Y.
             tr_tensor_diagonal_panel_cert_name (tr_tensor_diagonal_grammar_reset_cert p) (FST (SND l)),SND (SND l))
         e)`;;

let tr_tensor_diagonal_grammar_reset_tile = new_definition
 `tr_tensor_diagonal_grammar_reset_tile b (Dx:D->bool) K Z (p:(X,Y,R)tr_tensor_diagonal_grammar_reset) =
    {e | e IN tr_tensor_diagonal_env (tr_tensor_diagonal_grammar_reset_label b Dx K Z p) /\
         tr_tensor_diagonal_grammar_reset_test p e}`;;

let tr_tensor_diagonal_grammar_reset_data = new_definition
 `tr_tensor_diagonal_grammar_reset_data
      (r:(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) =
    FST (FST r)`;;

let tr_tensor_diagonal_grammar_reset_terminal = new_definition
 `tr_tensor_diagonal_grammar_reset_terminal
      (r:(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) =
    FST (tr_tensor_diagonal_grammar_reset_data r)`;;

let tr_tensor_diagonal_grammar_reset_name = new_definition
 `tr_tensor_diagonal_grammar_reset_name (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)
      (r:(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) =
    tr_tensor_diagonal_panel_cert_name (tr_tensor_diagonal_grammar_reset_cert p) (FST (SND (FST r)))`;;

let tr_tensor_diagonal_grammar_reset_part = new_definition
 `tr_tensor_diagonal_grammar_reset_part (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)
      (r:(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) =
    tr_tensor_diagonal_sep_scheme_key (tr_tensor_diagonal_grammar_reset_sep p) (SND (SND (FST r)))`;;

let tr_tensor_diagonal_grammar_reset_rule = new_definition
 `tr_tensor_diagonal_grammar_reset_rule (U:(R,M,D)tr_tensor_diagonal_kit) (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)
      (r:(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) =
    tr_tensor_diagonal_mk_local_rule
      {s | s IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) /\
           tr_tensor_diagonal_grammar_reset_profile U s = tr_tensor_diagonal_grammar_reset_data r}
      (tr_tensor_diagonal_grammar_reset_send p) (tr_tensor_diagonal_kit_wt U)`;;

(* Lifting through a matched map.                                           *)

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_REALIZE = prove
 (`!b (Dx:D->bool) K Z (p:(X,Y,R)tr_tensor_diagonal_grammar_reset) (V:A->bool) G f v.
     tr_tensor_diagonal_map V G /\ (!u. u IN V ==> f u IN tr_tensor_diagonal_grammar_reset_tile b Dx K Z p) /\
     tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports tr_tensor_diagonal_env_sock f) /\ v IN V
     ==> f v = tr_tensor_diagonal_map_env G (\u. FST (f u)) v`,
  MAP_EVERY X_GEN_TAC [`b:num`; `Dx:D->bool`; `kk:num`; `z:num`; `p:(X,Y,R)tr_tensor_diagonal_grammar_reset`;
                       `V:A->bool`; `G:A#num->A#num`;
                       `f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)`;
                       `v:A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`;
                 `f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)`]
         TR_TENSOR_DIAGONAL_MAP_MATCH_ENV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_ENV_UNIV THEN
    EXISTS_TAC `tr_tensor_diagonal_grammar_reset_label b (Dx:D->bool) kk z (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:A`) THEN ASM_SIMP_TAC[tr_tensor_diagonal_grammar_reset_tile;
      IN_ELIM_THM];
    ASM_SIMP_TAC[]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PASS = prove
 (`!b (Dx:D->bool) K Z (p:(X,Y,R)tr_tensor_diagonal_grammar_reset) (V:A->bool) G f v.
     tr_tensor_diagonal_map V G /\ (!u. u IN V ==> f u IN tr_tensor_diagonal_grammar_reset_tile b Dx K Z p) /\
     tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports tr_tensor_diagonal_env_sock f) /\ v IN V
     ==> tr_tensor_diagonal_grammar_reset_test p (tr_tensor_diagonal_map_env G (\u. FST (f u)) v)`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_RESET_REALIZE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:A`) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_grammar_reset_tile; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROFILE_MEM_ALT = prove
 (`!b (Dx:D->bool) K Z q.
     q IN tr_tensor_diagonal_grammar_reset_Profile b Dx K Z <=>
     (!i. FST q = SOME i ==> i < b) /\ FST (SND (SND q)) < K + 1 /\
     (!d. d IN Dx ==> abs (SND (SND (SND q)) d) <= &Z) /\ (!d. ~(d IN Dx) ==> SND (SND (SND q)) d = &0)`,
  REWRITE_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROFILE_MEM]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_TILE_DATA = prove
 (`!b (Dx:D->bool) K Z (p:(X,Y,R)tr_tensor_diagonal_grammar_reset) r.
     r IN tr_tensor_diagonal_grammar_reset_tile b Dx K Z p
     ==> tr_tensor_diagonal_grammar_reset_data r IN tr_tensor_diagonal_grammar_reset_Profile b Dx K Z`,
  ASM_SIMP_TAC[tr_tensor_diagonal_grammar_reset_tile; IN_ELIM_THM; tr_tensor_diagonal_env;
    tr_tensor_diagonal_grammar_reset_label; IN_CROSS_FST_SND;
    tr_tensor_diagonal_grammar_reset_data]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_NSUM_SIGMA = prove
 (`!(Ix:I->bool) (Vs:I->A->bool) f.
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (Vs i))
     ==> nsum (tr_tensor_diagonal_sigma Ix Vs) f = nsum Ix (\i. nsum (Vs i) (\a. f (i,a)))`,
  SIMP_TAC[nsum; MATCH_MP TR_TENSOR_DIAGONAL_GSOCK_ITERATE_SIGMA MONOIDAL_ADD]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CFG_MULTISET = prove
 (`!(L:(R,M,D)tr_tensor_diagonal_knit) x c.
     c IN tr_tensor_diagonal_knit_cfg L x ==> tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R L) c`,
  SIMP_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM; tr_tensor_diagonal_knit_valid]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CP_CFG = prove
 (`!(Ix:I->bool) (L:I->(R,M,D)tr_tensor_diagonal_knit) x c i.
     c IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (L i) (x i)) /\ i IN Ix
     ==> c i IN tr_tensor_diagonal_knit_cfg (L i) (x i)`,
  SIMP_TAC[IN_CARTESIAN_PRODUCT]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_SOUND = prove
 (`!(Dx:D->bool) b (U:(R,M,D)tr_tensor_diagonal_kit) rate K w Z n (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)
    (V:A->bool) G f.
     tr_tensor_diagonal_grammar_reset Dx b U rate K w Z n p /\
     FINITE V /\ ~(V = {}) /\ tr_tensor_diagonal_map V G /\
     (!u. u IN V ==> f u IN tr_tensor_diagonal_grammar_reset_tile b Dx K Z p) /\
     tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports tr_tensor_diagonal_env_sock f) /\
     tr_tensor_diagonal_multiset_tab V (\v. tr_tensor_diagonal_grammar_reset_terminal (f v)) (SOME 0) <= 1
     ==> ((!d e. d IN tr_tensor_diagonal_dart V /\ e IN tr_tensor_diagonal_dart V /\
                 tr_tensor_diagonal_on_ports tr_tensor_diagonal_env_sock f d =
                 tr_tensor_diagonal_on_ports tr_tensor_diagonal_env_sock f e ==> d = e) /\
          tr_tensor_diagonal_map_panel b V G (\v. tr_tensor_diagonal_grammar_reset_terminal (f v))) /\
         (!u v. u IN V /\ v IN V /\
                tr_tensor_diagonal_grammar_reset_name p (f u) = tr_tensor_diagonal_grammar_reset_name p (f v)
                ==> u = v) /\
         tr_tensor_diagonal_cut V G (\v. tr_tensor_diagonal_grammar_reset_name p (f v))
           (\v. tr_tensor_diagonal_grammar_reset_part p (f v)) rate K /\
         CARD V <= n`,
  (MAP_EVERY X_GEN_TAC [`Dx:D->bool`; `b:num`; `U:(R,M,D)tr_tensor_diagonal_kit`; `rate:num`; `kk:num`; `w:num`;
                       `z:num`; `n:num`; `p:(X,Y,R)tr_tensor_diagonal_grammar_reset`; `V:A->bool`; `G:A#num->A#num`;
                       `f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "reset") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tile") (CONJUNCTS_THEN2 (LABEL_TAC "match")
     (LABEL_TAC "root")))))))) THEN
  (SUBGOAL_THEN
   `!v. v IN (V:A->bool)
        ==> tr_tensor_diagonal_panel_cert_test (tr_tensor_diagonal_grammar_reset_cert (p:(X,Y,R)tr_tensor_diagonal_grammar_reset))
              (tr_tensor_diagonal_map_env (G:A#num->A#num)
                 (\u. FST (FST (FST ((f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) u))),
                      FST (SND (FST (f u)))) v) /\
            tr_tensor_diagonal_sep_scheme_test (tr_tensor_diagonal_grammar_reset_sep p)
              (tr_tensor_diagonal_map_env G
                 (\u. tr_tensor_diagonal_panel_cert_name (tr_tensor_diagonal_grammar_reset_cert p)
                        (FST (SND (FST (f u)))),SND (SND (FST (f u)))) v)`
  (LABEL_TAC "pass") THENL
   [X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`b:num`; `Dx:D->bool`; `kk:num`; `z:num`; `p:(X,Y,R)tr_tensor_diagonal_grammar_reset`;
                  `V:A->bool`; `G:A#num->A#num`;
                  `f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)`;
                  `v:A`] TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PASS) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_reset_test; TR_TENSOR_DIAGONAL_MAP_ENV_MAP];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!v. v IN (V:A->bool)
        ==> FST (FST ((f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) v))
              IN tr_tensor_diagonal_grammar_reset_Profile b (Dx:D->bool) kk z /\
            FST (SND (FST (f v))) IN tr_tensor_diagonal_panel_cert_alphabet
                                      (tr_tensor_diagonal_grammar_reset_cert (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)) /\
            SND (SND (FST (f v))) IN tr_tensor_diagonal_sep_scheme_alphabet (tr_tensor_diagonal_grammar_reset_sep p)`
  (LABEL_TAC "mem") THENL
   [X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    USE_THEN "tile" (fun th -> MP_TAC(MP (SPEC `v:A` th) (ASSUME `(v:A) IN V`))) THEN
    SIMP_TAC[tr_tensor_diagonal_grammar_reset_tile; IN_ELIM_THM; tr_tensor_diagonal_env;
      tr_tensor_diagonal_grammar_reset_label; IN_CROSS_FST_SND];
    ALL_TAC]) THEN
  (USE_THEN "reset" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_grammar_reset])) THEN
  (REWRITE_TAC[tr_tensor_diagonal_grammar_reset_terminal; tr_tensor_diagonal_grammar_reset_data;
               tr_tensor_diagonal_grammar_reset_name; tr_tensor_diagonal_grammar_reset_part]) THEN
  (SUBGOAL_THEN `!v i. v IN (V:A->bool) /\
                      FST (FST (FST ((f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) v))) = SOME i
                      ==> i < b` (LABEL_TAC "term") THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROFILE_MEM_ALT];
    ALL_TAC]) THEN
  (FIRST_X_ASSUM(X_CHOOSE_TAC `v0:A` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY])) THEN
  (MP_TAC(ISPECL [`n:num`; `b:num`; `tr_tensor_diagonal_grammar_reset_cert (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)`;
                 `V:A->bool`; `G:A#num->A#num`;
                 `\u. FST (FST (FST ((f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) u)))`;
                 `\u. FST (SND (FST ((f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) u)))`;
                 `v0:A`] TR_TENSOR_DIAGONAL_PANEL_CERT_ROOTED_ANY) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `r0:A` STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN `?!v. v IN (V:A->bool) /\
                      FST (FST (FST ((f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) v))) = SOME 0`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "root" (MP_TAC o REWRITE_RULE[tr_tensor_diagonal_multiset_tab; tr_tensor_diagonal_grammar_reset_terminal;
                                           tr_tensor_diagonal_grammar_reset_data]) THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GSOCK_CARD_LE_1; FINITE_RESTRICT; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`n:num`; `b:num`; `tr_tensor_diagonal_grammar_reset_cert (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)`;
                 `V:A->bool`; `G:A#num->A#num`;
                 `\u. FST (FST (FST ((f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) u)))`;
                 `\u. FST (SND (FST ((f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) u)))`]
         TR_TENSOR_DIAGONAL_PANEL_CERT_SOUND_ANY) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC) THEN
  (ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_dart; IN_CROSS; tr_tensor_diagonal_on_ports;
     tr_tensor_diagonal_env_sock];
    ALL_TAC]) THEN
  (MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEP_SCHEME_CUT_ANY THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]) THEN
  (REPEAT CONJ_TAC THEN X_GEN_TAC `v:A` THEN DISCH_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o el 2 o CONJUNCTS o REWRITE_RULE[tr_tensor_diagonal_panel_cert]) THEN
    USE_THEN "mem" (fun th -> REWRITE_TAC[MP (SPEC `v:A` th) (ASSUME `(v:A) IN V`)]);
    USE_THEN "mem" (fun th -> REWRITE_TAC[MP (SPEC `v:A` th) (ASSUME `(v:A) IN V`)]);
    USE_THEN "pass" (fun th -> REWRITE_TAC[MP (SPEC `v:A` th) (ASSUME `(v:A) IN V`)])]));;

let TR_TENSOR_DIAGONAL_GRAMMAR_UNIQUE_LABELLING_EXISTS = prove
 (`!(V:A->bool) (X:B->bool) P.
     tr_tensor_diagonal_unique_labelling V X P ==> ?c. (!v. v IN V ==> c v IN X) /\ P c`,
  REWRITE_TAC[tr_tensor_diagonal_unique_labelling] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_UNIQUE_LABELLING_EQ = prove
 (`!(V:A->bool) (X:B->bool) P c1 c2.
     tr_tensor_diagonal_unique_labelling V X P /\
     (!v. v IN V ==> c1 v IN X) /\ P c1 /\ (!v. v IN V ==> c2 v IN X) /\ P c2
     ==> !v. v IN V ==> c1 v = c2 v`,
  ASM_SMT_TAC[tr_tensor_diagonal_unique_labelling]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_UNIQUE_LIFT = prove
 (`!(Dx:D->bool) b (U:(R,M,D)tr_tensor_diagonal_kit) rate K w Z n (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)
    (V:A->bool) G a.
     tr_tensor_diagonal_grammar_reset Dx b U rate K w Z n p /\ FINITE V /\
     (!v. v IN V ==> a v IN tr_tensor_diagonal_grammar_reset_Profile b Dx K Z) /\
     tr_tensor_diagonal_map_panel b V G (\v. FST (a v)) /\ CARD V <= n
     ==> tr_tensor_diagonal_unique_labelling V (tr_tensor_diagonal_grammar_reset_tile b Dx K Z p)
           (\f. (!v. v IN V ==> a v = tr_tensor_diagonal_grammar_reset_data (f v)) /\
                tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports tr_tensor_diagonal_env_sock f))`,
  (MAP_EVERY X_GEN_TAC [`Dx:D->bool`; `b:num`; `U:(R,M,D)tr_tensor_diagonal_kit`; `rate:num`; `kk:num`; `w:num`;
                       `z:num`; `n:num`; `p:(X,Y,R)tr_tensor_diagonal_grammar_reset`; `V:A->bool`; `G:A#num->A#num`;
                       `a:A->(num)option#bool#num#(D->int)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_grammar_reset])
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map (V:A->bool) G` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_map_panel]; ALL_TAC]) THEN
  (ASM_CASES_TAC `V:A->bool = {}` THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_unique_labelling; NOT_IN_EMPTY; tr_tensor_diagonal_map_match;
      tr_tensor_diagonal_dart; CROSS_EMPTY];
    ALL_TAC]) THEN
  (FIRST_X_ASSUM(X_CHOOSE_TAC `v0:A` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY])) THEN
  (MP_TAC(ISPECL [`n:num`; `b:num`; `tr_tensor_diagonal_grammar_reset_cert (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)`;
                 `V:A->bool`; `G:A#num->A#num`; `\v. FST ((a:A->(num)option#bool#num#(D->int)) v)`]
         TR_TENSOR_DIAGONAL_PANEL_CERT_VALID_ANY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  (FIRST_ASSUM(X_CHOOSE_THEN `c:A->X` STRIP_ASSUME_TAC o BETA_RULE o
     MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_UNIQUE_LABELLING_EXISTS)) THEN
  (SUBGOAL_THEN `!v i. v IN (V:A->bool) /\ FST ((a:A->(num)option#bool#num#(D->int)) v) = SOME i ==> i < b`
   ASSUME_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_map_panel]; ALL_TAC]) THEN
  (SUBGOAL_THEN `?!v. v IN (V:A->bool) /\ FST ((a:A->(num)option#bool#num#(D->int)) v) = SOME 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`n:num`; `b:num`; `tr_tensor_diagonal_grammar_reset_cert (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)`;
                   `V:A->bool`; `G:A#num->A#num`; `\v. FST ((a:A->(num)option#bool#num#(D->int)) v)`;
                   `c:A->X`; `v0:A`] TR_TENSOR_DIAGONAL_PANEL_CERT_ROOTED_ANY) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_map_panel];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`n:num`; `b:num`; `tr_tensor_diagonal_grammar_reset_cert (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)`;
                 `V:A->bool`; `G:A#num->A#num`; `\v. FST ((a:A->(num)option#bool#num#(D->int)) v)`; `c:A->X`]
         TR_TENSOR_DIAGONAL_PANEL_CERT_SOUND_ANY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `!v. v IN (V:A->bool)
                     ==> tr_tensor_diagonal_panel_cert_name
                           (tr_tensor_diagonal_grammar_reset_cert (p:(X,Y,R)tr_tensor_diagonal_grammar_reset))
                           ((c:A->X) v) < n` ASSUME_TAC THENL
   [X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o el 2 o CONJUNCTS o REWRITE_RULE[tr_tensor_diagonal_panel_cert]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`n:num`; `rate:num`; `kk:num`; `tr_tensor_diagonal_grammar_reset_sep (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)`;
                 `V:A->bool`; `G:A#num->A#num`;
                 `\v. tr_tensor_diagonal_panel_cert_name (tr_tensor_diagonal_grammar_reset_cert (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)) ((c:A->X) v)`]
         TR_TENSOR_DIAGONAL_SEP_SCHEME_VALID_ANY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  (FIRST_ASSUM(X_CHOOSE_THEN `s:A->Y` STRIP_ASSUME_TAC o BETA_RULE o
     MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_UNIQUE_LABELLING_EXISTS)) THEN
  (REWRITE_TAC[tr_tensor_diagonal_unique_labelling] THEN
   EXISTS_TAC `tr_tensor_diagonal_map_env (G:A#num->A#num)
                 (\v. (a:A->(num)option#bool#num#(D->int)) v,(c:A->X) v,(s:A->Y) v)` THEN
   REPEAT CONJ_TAC THENL
   [X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_grammar_reset_tile; IN_ELIM_THM; tr_tensor_diagonal_grammar_reset_test;
                TR_TENSOR_DIAGONAL_MAP_ENV_MAP] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_ENV_IN; tr_tensor_diagonal_grammar_reset_label; IN_CROSS];
    REWRITE_TAC[tr_tensor_diagonal_grammar_reset_data; TR_TENSOR_DIAGONAL_MAP_ENV_SELF];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_MATCH_ENV_OF];
    ALL_TAC]) THEN
  (X_GEN_TAC `f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)` THEN
   DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ftile") (CONJUNCTS_THEN2 (LABEL_TAC "fdata") (LABEL_TAC "fmatch")))) THEN
  (SUBGOAL_THEN
   `!v. v IN (V:A->bool)
        ==> FST (FST ((f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) v)) =
            (a:A->(num)option#bool#num#(D->int)) v /\
            FST (SND (FST (f v))) IN tr_tensor_diagonal_panel_cert_alphabet
                                      (tr_tensor_diagonal_grammar_reset_cert (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)) /\
            SND (SND (FST (f v))) IN tr_tensor_diagonal_sep_scheme_alphabet (tr_tensor_diagonal_grammar_reset_sep p)`
   (LABEL_TAC "fmem") THENL
   [X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    USE_THEN "fdata" (fun th -> REWRITE_TAC[GSYM(REWRITE_RULE[tr_tensor_diagonal_grammar_reset_data]
                                                  (MP (SPEC `v:A` th) (ASSUME `(v:A) IN V`)))]) THEN
    USE_THEN "ftile" (fun th -> MP_TAC(MP (SPEC `v:A` th) (ASSUME `(v:A) IN V`))) THEN
    SIMP_TAC[tr_tensor_diagonal_grammar_reset_tile; IN_ELIM_THM; tr_tensor_diagonal_env;
      tr_tensor_diagonal_grammar_reset_label; IN_CROSS_FST_SND];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!v. v IN (V:A->bool)
        ==> tr_tensor_diagonal_panel_cert_test (tr_tensor_diagonal_grammar_reset_cert (p:(X,Y,R)tr_tensor_diagonal_grammar_reset))
              (tr_tensor_diagonal_map_env (G:A#num->A#num)
                 (\x. FST ((a:A->(num)option#bool#num#(D->int)) x),
                      FST (SND (FST ((f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) x)))) v) /\
            tr_tensor_diagonal_sep_scheme_test (tr_tensor_diagonal_grammar_reset_sep p)
              (tr_tensor_diagonal_map_env G
                 (\x. tr_tensor_diagonal_panel_cert_name (tr_tensor_diagonal_grammar_reset_cert p) (FST (SND (FST (f x)))),
                      SND (SND (FST (f x)))) v)`
   (LABEL_TAC "fpass") THENL
   [X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`b:num`; `Dx:D->bool`; `kk:num`; `z:num`; `p:(X,Y,R)tr_tensor_diagonal_grammar_reset`;
                  `V:A->bool`; `G:A#num->A#num`;
                  `f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)`;
                  `v:A`] TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PASS) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_grammar_reset_test; TR_TENSOR_DIAGONAL_MAP_ENV_MAP;
      TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ENV_CONGR];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!v. v IN (V:A->bool)
                     ==> FST (SND (FST ((f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) v))) =
                         (c:A->X) v` (LABEL_TAC "fc") THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_UNIQUE_LABELLING_EQ THEN
    ASM_SMT_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!v. v IN (V:A->bool)
                     ==> SND (SND (FST ((f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) v))) =
                         (s:A->Y) v` (LABEL_TAC "fs") THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_UNIQUE_LABELLING_EQ THEN
    EXISTS_TAC `tr_tensor_diagonal_sep_scheme_alphabet (tr_tensor_diagonal_grammar_reset_sep (p:(X,Y,R)tr_tensor_diagonal_grammar_reset))` THEN
    EXISTS_TAC `\t:A->Y. !v. v IN (V:A->bool)
                            ==> tr_tensor_diagonal_sep_scheme_test (tr_tensor_diagonal_grammar_reset_sep (p:(X,Y,R)tr_tensor_diagonal_grammar_reset))
                                  (tr_tensor_diagonal_map_env (G:A#num->A#num)
                                     (\v. tr_tensor_diagonal_panel_cert_name (tr_tensor_diagonal_grammar_reset_cert p) ((c:A->X) v),t v) v)` THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ENV_CONGR];
    ALL_TAC]) THEN
  (X_GEN_TAC `v:A` THEN DISCH_TAC THEN
   MP_TAC(SPECL [`b:num`; `Dx:D->bool`; `kk:num`; `z:num`; `p:(X,Y,R)tr_tensor_diagonal_grammar_reset`;
                 `V:A->bool`; `G:A#num->A#num`;
                 `f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)`;
                 `v:A`] TR_TENSOR_DIAGONAL_GRAMMAR_RESET_REALIZE) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN USE_THEN "ftile" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
   MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ENV_CONGR THEN
   EXISTS_TAC `V:A->bool` THEN ASM_REWRITE_TAC[] THEN
   X_GEN_TAC `u:A` THEN DISCH_TAC) THEN
  (SUBGOAL_THEN `FST ((f:A->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) u) =
                 FST (FST (f u)),FST (SND (FST (f u))),SND (SND (FST (f u)))` SUBST1_TAC THENL
   [REWRITE_TAC[]; ALL_TAC] THEN
   USE_THEN "fmem" (fun th -> PURE_REWRITE_TAC[CONJUNCT1(MP (SPEC `u:A` th) (ASSUME `(u:A) IN V`))]) THEN
   USE_THEN "fc" (fun th -> PURE_REWRITE_TAC[MP (SPEC `u:A` th) (ASSUME `(u:A) IN V`)]) THEN
   USE_THEN "fs" (fun th -> PURE_REWRITE_TAC[MP (SPEC `u:A` th) (ASSUME `(u:A) IN V`)]) THEN
   REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* The reset deck and its refinement of the kit.                             *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_reset_deck = new_definition
 `tr_tensor_diagonal_grammar_reset_deck b (Dx:D->bool) K Z (U:(R,M,D)tr_tensor_diagonal_kit)
      (p:(X,Y,R)tr_tensor_diagonal_grammar_reset) =
    tr_tensor_diagonal_grammar_mk_cut_deck
      (tr_tensor_diagonal_mk_deck
         (tr_tensor_diagonal_mk_knit (tr_tensor_diagonal_grammar_reset_tile b Dx K Z p)
            (\r. tr_tensor_diagonal_grammar_reset_terminal r)
            (\r. FST (SND (tr_tensor_diagonal_grammar_reset_data r)))
            (tr_tensor_diagonal_dart (tr_tensor_diagonal_grammar_reset_label b Dx K Z p))
            tr_tensor_diagonal_env_sock
            (\r. SND (SND (SND (tr_tensor_diagonal_grammar_reset_data r))))
            (\r. FST (SND (SND (tr_tensor_diagonal_grammar_reset_data r)))))
         (tr_tensor_diagonal_grammar_reset_rule U p))
      (tr_tensor_diagonal_grammar_reset_name p) (tr_tensor_diagonal_grammar_reset_part p)
      (\k:(((num)option#bool#num#(D->int))#X#Y)#num.
          tr_tensor_diagonal_sep_scheme_key (tr_tensor_diagonal_grammar_reset_sep p) (SND (SND (FST k))))`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_INTSEG_HAS_SIZE = prove
 (`!z. {i:int | --(&z) <= i /\ i <= &z} HAS_SIZE (2 * z + 1)`,
  GEN_TAC THEN
  SUBGOAL_THEN `{i:int | --(&z) <= i /\ i <= &z} = IMAGE (\k. &k - &z) {k:num | k < 2 * z + 1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `i:int` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `num_of_int (i + &z)` THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[]];
    ASM_SMT_TAC[HAS_SIZE_IMAGE_INJ; HAS_SIZE_NUMSEG_LT]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_OPTION_SEG_HAS_SIZE = prove
 (`!b. {t:num option | !i. t = SOME i ==> i < b} HAS_SIZE (b + 1)`,
  GEN_TAC THEN
  SUBGOAL_THEN `{t:num option | !i. t = SOME i ==> i < b} = NONE INSERT IMAGE SOME {i:num | i < b}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[option_DISTINCT; option_INJ] THEN MESON_TAC[];
    SIMP_TAC[HAS_SIZE; FINITE_INSERT; FINITE_IMAGE; FINITE_NUMSEG_LT; CARD_CLAUSES; IN_IMAGE;
      option_DISTINCT; CARD_IMAGE_INJ; option_INJ; CARD_NUMSEG_LT] THEN ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROFILE_CROSS = prove
 (`!b (Dx:D->bool) K Z.
     tr_tensor_diagonal_grammar_reset_Profile b Dx K Z =
     {t:num option | !i. t = SOME i ==> i < b} CROSS
     ((:bool) CROSS
      ({h:num | h < K + 1} CROSS
       {f:D->int | (!d. d IN Dx ==> f d IN {i:int | --(&Z) <= i /\ i <= &Z}) /\ (!d. ~(d IN Dx) ==> f d = &0)}))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; FORALL_PAIR_THM;
    TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROFILE_MEM; IN_CROSS; IN_UNIV; IN_ELIM_THM; INT_ABS_BOUNDS]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROFILE_HAS_SIZE = prove
 (`!b (Dx:D->bool) K Z.
     FINITE Dx
     ==> tr_tensor_diagonal_grammar_reset_Profile b Dx K Z HAS_SIZE
         (b + 1) * 2 * (K + 1) * (2 * Z + 1) EXP CARD Dx`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROFILE_CROSS] THEN
  REPEAT(MATCH_MP_TAC HAS_SIZE_CROSS THEN CONJ_TAC) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_OPTION_SEG_HAS_SIZE; HAS_SIZE_BOOL; HAS_SIZE_NUMSEG_LT] THEN
  MATCH_MP_TAC HAS_SIZE_FUNSPACE THEN ASM_REWRITE_TAC[HAS_SIZE; TR_TENSOR_DIAGONAL_GRAMMAR_INTSEG_HAS_SIZE]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_ENV_FINITE = prove
 (`!X:A->bool. FINITE X ==> FINITE (tr_tensor_diagonal_env X)`,
  ASM_SMT_TAC[tr_tensor_diagonal_env; FINITE_CROSS; FINITE_CARTESIAN_PRODUCT_FINITE;
    tr_tensor_diagonal_port; FINITE_NUMSEG_LT; tr_tensor_diagonal_dart]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_LABEL_FINITE = prove
 (`!(Dx:D->bool) b (U:(R,M,D)tr_tensor_diagonal_kit) rate K w Z n (p:(X,Y,R)tr_tensor_diagonal_grammar_reset).
     FINITE Dx /\ tr_tensor_diagonal_grammar_reset Dx b U rate K w Z n p
     ==> FINITE (tr_tensor_diagonal_grammar_reset_label b Dx K Z p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_reset; tr_tensor_diagonal_panel_cert;
                                  tr_tensor_diagonal_sep_scheme] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_reset_label] THEN
  REPEAT(MATCH_MP_TAC FINITE_CROSS THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROFILE_HAS_SIZE) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN SIMP_TAC[]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_TILE_FINITE = prove
 (`!(Dx:D->bool) b (U:(R,M,D)tr_tensor_diagonal_kit) rate K w Z n (p:(X,Y,R)tr_tensor_diagonal_grammar_reset).
     FINITE Dx /\ tr_tensor_diagonal_grammar_reset Dx b U rate K w Z n p
     ==> FINITE (tr_tensor_diagonal_grammar_reset_tile b Dx K Z p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `tr_tensor_diagonal_env (tr_tensor_diagonal_grammar_reset_label b (Dx:D->bool) K Z
                                        (p:(X,Y,R)tr_tensor_diagonal_grammar_reset))` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_ENV_FINITE; TR_TENSOR_DIAGONAL_GRAMMAR_RESET_LABEL_FINITE;
    tr_tensor_diagonal_grammar_reset_tile; SUBSET; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_TAB_MULTISET_MEM = prove
 (`!(V:A->bool) (f:A->B) X.
     FINITE V /\ tr_tensor_diagonal_multiset X (tr_tensor_diagonal_multiset_tab V f)
     ==> !v. v IN V ==> f v IN X`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_multiset] THEN STRIP_TAC THEN
  UNDISCH_TAC `tr_tensor_diagonal_msupp (tr_tensor_diagonal_multiset_tab V (f:A->B)) SUBSET X` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP] THEN SET_TAC[]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_DECK = prove
 (`!(Dx:D->bool) b (U:(R,M,D)tr_tensor_diagonal_kit) rate K w Z n (p:(X,Y,R)tr_tensor_diagonal_grammar_reset).
     FINITE Dx /\ tr_tensor_diagonal_kit b U /\ tr_tensor_diagonal_grammar_reset Dx b U rate K w Z n p
     ==> tr_tensor_diagonal_grammar_cut_deck b rate K (tr_tensor_diagonal_grammar_reset_deck b Dx K Z U p)`,
    (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "kit") (LABEL_TAC "reset"))) THEN
  USE_THEN "reset" (ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_RESET_TILE_FINITE o
              CONJ (ASSUME `FINITE (Dx:D->bool)`)) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck; tr_tensor_diagonal_deck;
    tr_tensor_diagonal_knit; tr_tensor_diagonal_grammar_cut_deck_knit;
    tr_tensor_diagonal_grammar_reset_deck; tr_tensor_diagonal_grammar_cut_deck_deck;
    tr_tensor_diagonal_deck_knit; tr_tensor_diagonal_deck_rule; tr_tensor_diagonal_knit_R;
    tr_tensor_diagonal_knit_terminal; tr_tensor_diagonal_knit_K; tr_tensor_diagonal_knit_sock;
    tr_tensor_diagonal_grammar_cut_deck_peer; tr_tensor_diagonal_grammar_cut_deck_part;
    tr_tensor_diagonal_grammar_cut_deck_name; tr_tensor_diagonal_grammar_reset_rule;
    tr_tensor_diagonal_local_rule; tr_tensor_diagonal_local_rule_state;
    tr_tensor_diagonal_local_rule_wt]) THEN
  (REPEAT CONJ_TAC THENL
   [USE_THEN "kit" (MP_TAC o REWRITE_RULE[tr_tensor_diagonal_kit; tr_tensor_diagonal_knit]) THEN SIMP_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_RESET_TILE_DATA;
      TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROFILE_MEM_ALT; tr_tensor_diagonal_grammar_reset_terminal];
    ASM_SIMP_TAC[tr_tensor_diagonal_env_sock; tr_tensor_diagonal_dart; IN_CROSS_FST_SND;
      tr_tensor_diagonal_grammar_reset_tile; IN_ELIM_THM; tr_tensor_diagonal_env;
      IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_port];
    (REPEAT GEN_TAC THEN
   STRIP_TAC THEN
   MP_TAC(SPEC_ALL(INST_TYPE [`:num`,`:A`] TR_TENSOR_DIAGONAL_GRAMMAR_RESET_SOUND)) THEN
   ANTS_TAC THENL
    [RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN ASM_REWRITE_TAC[];
     REWRITE_TAC[o_DEF] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])]);
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_RESTRICT THEN
   USE_THEN "kit" (MP_TAC o REWRITE_RULE[tr_tensor_diagonal_kit; tr_tensor_diagonal_knit]) THEN SIMP_TAC[]);
    (REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
   USE_THEN "kit" (MP_TAC o REWRITE_RULE[tr_tensor_diagonal_kit]) THEN ASM_SIMP_TAC[]);
    (REWRITE_TAC[tr_tensor_diagonal_env_sock; tr_tensor_diagonal_grammar_reset_part]);
    (REPEAT GEN_TAC THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "valid") STRIP_ASSUME_TAC)) THEN
   USE_THEN "valid" (fun th -> ASSUME_TAC(MATCH_MP TR_TENSOR_DIAGONAL_KNIT_VALID_NONEMPTY
     (CONJ th (CONJ (ASSUME `FINITE (V:num->bool)`)
       (REFL `tr_tensor_diagonal_multiset_tab (V:num->bool)
                (f:num->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num))`))))) THEN
   USE_THEN "valid" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_knit_valid; tr_tensor_diagonal_knit_roots;
                                                      tr_tensor_diagonal_knit_R; tr_tensor_diagonal_knit_terminal]) THEN
   MP_TAC(SPEC_ALL(INST_TYPE [`:num`,`:A`] TR_TENSOR_DIAGONAL_GRAMMAR_RESET_SOUND)) THEN
   ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
      [MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_TAB_MULTISET_MEM THEN ASM_REWRITE_TAC[];
       UNDISCH_TAC `tr_tensor_diagonal_mmap (\r. tr_tensor_diagonal_grammar_reset_terminal r)
                      (tr_tensor_diagonal_multiset_tab (V:num->bool)
                         (f:num->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)))
                      (SOME 0) = 1` THEN
       ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB] THEN ARITH_TAC];
     DISCH_THEN(fun th -> REWRITE_TAC[th])])]));;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROJ = prove
 (`!(Dx:D->bool) b (U:(R,M,D)tr_tensor_diagonal_kit) rate K w Z n (p:(X,Y,R)tr_tensor_diagonal_grammar_reset).
     tr_tensor_diagonal_kit b U /\ tr_tensor_diagonal_grammar_reset Dx b U rate K w Z n p
     ==> tr_tensor_diagonal_knit_proj
           (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full
              (tr_tensor_diagonal_grammar_cut_deck_deck (tr_tensor_diagonal_grammar_reset_deck b Dx K Z U p))))
           (tr_tensor_diagonal_kit_knit U) SND`,
  (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_grammar_reset])) THEN
  REWRITE_TAC[tr_tensor_diagonal_knit_proj; TR_TENSOR_DIAGONAL_GPROJ_DECK_FULL_ACC] THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_deck; tr_tensor_diagonal_grammar_reset_deck;
              tr_tensor_diagonal_deck_knit; tr_tensor_diagonal_deck_rule; tr_tensor_diagonal_knit_R;
              tr_tensor_diagonal_knit_terminal; tr_tensor_diagonal_knit_bit; tr_tensor_diagonal_knit_charge;
              tr_tensor_diagonal_knit_heat; tr_tensor_diagonal_knit_sock; tr_tensor_diagonal_grammar_reset_rule;
              tr_tensor_diagonal_local_rule_state; tr_tensor_diagonal_local_rule_msg; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA;
              IN_ELIM_THM; tr_tensor_diagonal_grammar_reset_terminal; tr_tensor_diagonal_grammar_reset_data]) THEN
  (REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    ASM_SMT_TAC[tr_tensor_diagonal_grammar_reset_profile];
    ASM_SMT_TAC[tr_tensor_diagonal_grammar_reset_profile];
    ASM_SMT_TAC[tr_tensor_diagonal_grammar_reset_profile];
    ASM_SMT_TAC[tr_tensor_diagonal_grammar_reset_profile];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SOCKET_PAIR_SWAP; tr_tensor_diagonal_same_matches]]));;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_FULL_IN = prove
 (`!b (Dx:D->bool) K Z (U:(R,M,D)tr_tensor_diagonal_kit) (p:(X,Y,R)tr_tensor_diagonal_grammar_reset) g.
     g IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full
            (tr_tensor_diagonal_grammar_cut_deck_deck (tr_tensor_diagonal_grammar_reset_deck b Dx K Z U p)))) <=>
     FST g IN tr_tensor_diagonal_grammar_reset_tile b Dx K Z p /\
     SND g IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) /\
     tr_tensor_diagonal_grammar_reset_profile U (SND g) = tr_tensor_diagonal_grammar_reset_data (FST g)`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_GPROJ_DECK_FULL_ACC; tr_tensor_diagonal_grammar_cut_deck_deck;
              tr_tensor_diagonal_grammar_reset_deck; tr_tensor_diagonal_deck_knit; tr_tensor_diagonal_deck_rule;
              tr_tensor_diagonal_knit_R; tr_tensor_diagonal_grammar_reset_rule; tr_tensor_diagonal_local_rule_state;
              TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_FULL_MATCH = prove
 (`!b (Dx:D->bool) K Z (U:(R,M,D)tr_tensor_diagonal_kit) (p:(X,Y,R)tr_tensor_diagonal_grammar_reset) (V:A->bool) G g.
     tr_tensor_diagonal_map V G
     ==> (tr_tensor_diagonal_map_match V G
            (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full
               (tr_tensor_diagonal_grammar_cut_deck_deck (tr_tensor_diagonal_grammar_reset_deck b Dx K Z U p))))) g) <=>
          tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports tr_tensor_diagonal_env_sock (\v. FST (g v))) /\
          tr_tensor_diagonal_map_match V G
            (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_reset_send p) (\v. SND (g v))))`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DECK_MATCH_FULL; tr_tensor_diagonal_grammar_cut_deck_deck;
    tr_tensor_diagonal_grammar_reset_deck; tr_tensor_diagonal_deck_knit;
    tr_tensor_diagonal_deck_rule; tr_tensor_diagonal_knit_sock; tr_tensor_diagonal_map_match;
    tr_tensor_diagonal_local_rule_messages; tr_tensor_diagonal_on_ports;
    tr_tensor_diagonal_grammar_reset_rule; tr_tensor_diagonal_local_rule_msg]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_MATCH_ON_PORTS_CONG = prove
 (`!(V:A->bool) G (s:X->num->K#K) f f'.
     tr_tensor_diagonal_map V G /\ (!v. v IN V ==> f v = f' v)
     ==> (tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports s f) <=>
          tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports s f'))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GPROJ_MATCH_CONG; TR_TENSOR_DIAGONAL_GPROJ_ON_PORTS_CONG]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_LIFT = prove
 (`!(Dx:D->bool) b (U:(R,M,D)tr_tensor_diagonal_kit) rate K w Z n (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)
    x (W:num->bool) G f.
     tr_tensor_diagonal_kit b U /\ tr_tensor_diagonal_grammar_reset Dx b U rate K w Z n p /\
     FINITE W /\ tr_tensor_diagonal_map W G /\
     (!v. v IN W ==> f v IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U)) /\
     tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_kit_knit U) x (tr_tensor_diagonal_multiset_tab W f) /\
     tr_tensor_diagonal_map_match W G (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U)) f)
     ==> ?!g. EXTENSIONAL W g /\
              (!v. v IN W
                   ==> g v IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full
                                (tr_tensor_diagonal_grammar_cut_deck_deck (tr_tensor_diagonal_grammar_reset_deck b Dx K Z U p)))) /\
                       SND (g v) = f v) /\
              tr_tensor_diagonal_map_match W G
                (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit
                   (tr_tensor_diagonal_deck_full (tr_tensor_diagonal_grammar_cut_deck_deck
                      (tr_tensor_diagonal_grammar_reset_deck b Dx K Z U p))))) g)`,
  (MAP_EVERY X_GEN_TAC [`Dx:D->bool`; `b:num`; `U:(R,M,D)tr_tensor_diagonal_kit`; `rate:num`; `kk:num`; `w:num`;
                       `z:num`; `n:num`; `p:(X,Y,R)tr_tensor_diagonal_grammar_reset`; `x:num->bool`; `W:num->bool`;
                       `G:num#num->num#num`; `f:num->R`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kit") (CONJUNCTS_THEN2 (LABEL_TAC "reset") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_panel b (W:num->bool) G
                  (\v. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (U:(R,M,D)tr_tensor_diagonal_kit)) ((f:num->R) v))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`b:num`; `tr_tensor_diagonal_kit_knit (U:(R,M,D)tr_tensor_diagonal_kit)`; `x:num->bool`;
                   `tr_tensor_diagonal_multiset_tab (W:num->bool) (f:num->R)`; `W:num->bool`; `f:num->R`;
                   `G:num#num->num#num`] TR_TENSOR_DIAGONAL_KNIT_VALID_SOUND) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_kit; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD (W:num->bool) <= n` ASSUME_TAC THENL
   [USE_THEN "reset" (MP_TAC o CONJUNCT1 o CONJUNCT1 o REWRITE_RULE[tr_tensor_diagonal_grammar_reset;
                                                        tr_tensor_diagonal_grammar_well]) THEN
    DISCH_THEN(MP_TAC o SPECL [`x:num->bool`; `tr_tensor_diagonal_multiset_tab (W:num->bool) (f:num->R)`]) THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM; TR_TENSOR_DIAGONAL_MULTISET_CARD_TAB];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`Dx:D->bool`; `b:num`; `U:(R,M,D)tr_tensor_diagonal_kit`; `rate:num`; `kk:num`; `w:num`; `z:num`;
                  `n:num`; `p:(X,Y,R)tr_tensor_diagonal_grammar_reset`; `W:num->bool`; `G:num#num->num#num`;
                  `\v. tr_tensor_diagonal_grammar_reset_profile (U:(R,M,D)tr_tensor_diagonal_kit) ((f:num->R) v)`]
          TR_TENSOR_DIAGONAL_GRAMMAR_RESET_UNIQUE_LIFT) THEN
   ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
      [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROFILE_IN; tr_tensor_diagonal_grammar_reset];
       ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_reset_profile]];
     DISCH_THEN(LABEL_TAC "ul")]) THEN
  (USE_THEN "ul" (X_CHOOSE_THEN `t:num->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)`
     (CONJUNCTS_THEN2 (LABEL_TAC "ttile") (CONJUNCTS_THEN2 (LABEL_TAC "tdata") (LABEL_TAC "tmatch"))) o BETA_RULE o
     MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_UNIQUE_LABELLING_EXISTS)) THEN
  (ASM_SIMP_TAC[EXISTS_UNIQUE_THM; TR_TENSOR_DIAGONAL_GRAMMAR_RESET_FULL_IN;
     TR_TENSOR_DIAGONAL_GRAMMAR_RESET_FULL_MATCH] THEN
   SUBGOAL_THEN `tr_tensor_diagonal_map_match (W:num->bool) G
                   (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_reset_send (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)) (f:num->R))`
   ASSUME_TAC THENL
    [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SAME_MATCHES_MATCH_IFF; tr_tensor_diagonal_grammar_reset];
     ALL_TAC] THEN
   CONJ_TAC THENL
    [EXISTS_TAC `RESTRICTION (W:num->bool)
                   (\v. (t:num->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) v,
                        (f:num->R) v)` THEN
     REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN REPEAT CONJ_TAC THENL
      [ASM_SMT_TAC[RESTRICTION];
       USE_THEN "tmatch" MP_TAC THEN MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
       MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_MATCH_ON_PORTS_CONG THEN ASM_SIMP_TAC[RESTRICTION];
       FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `tr_tensor_diagonal_map_match (W:num->bool) G
                   (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_reset_send (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)) (f:num->R))`)) THEN
       MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
       MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_MATCH_ON_PORTS_CONG THEN ASM_SIMP_TAC[RESTRICTION]];
     ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!g. EXTENSIONAL (W:num->bool) g /\
        (!v. v IN W
             ==> (FST (g v) IN tr_tensor_diagonal_grammar_reset_tile b (Dx:D->bool) kk z (p:(X,Y,R)tr_tensor_diagonal_grammar_reset) /\
                  SND (g v) IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U:(R,M,D)tr_tensor_diagonal_kit)) /\
                  tr_tensor_diagonal_grammar_reset_profile U (SND (g v)) = tr_tensor_diagonal_grammar_reset_data (FST (g v))) /\
                 SND (g v) = (f:num->R) v) /\
        tr_tensor_diagonal_map_match W G (tr_tensor_diagonal_on_ports tr_tensor_diagonal_env_sock (\v. FST (g v))) /\
        tr_tensor_diagonal_map_match W G
          (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_reset_send p) (\v. SND (g v)))
        ==> g = RESTRICTION W
                  (\v. (t:num->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) v,f v)`
   (LABEL_TAC "claim") THENL
    [X_GEN_TAC `g:num->((((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num))#R` THEN
     STRIP_TAC THEN
     SUBGOAL_THEN `!v. v IN (W:num->bool)
                       ==> FST ((g:num->((((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num))#R) v) =
                           (t:num->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)) v`
     ASSUME_TAC THENL
      [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_UNIQUE_LABELLING_EQ];
       ALL_TAC] THEN
     ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION; TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL];
     ALL_TAC]) THEN
  (MAP_EVERY X_GEN_TAC [`g1:num->((((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num))#R`;
                       `g2:num->((((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num))#R`] THEN
   DISCH_THEN(CONJUNCTS_THEN2 (fun th -> USE_THEN "claim" (fun c -> SUBST1_TAC(MATCH_MP c th)))
                              (fun th -> USE_THEN "claim" (fun c -> SUBST1_TAC(MATCH_MP c th)))) THEN
   REFL_TAC));;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_REFINES = prove
 (`!(Dx:D->bool) b (U:(R,M,D)tr_tensor_diagonal_kit) rate K w Z n (p:(X,Y,R)tr_tensor_diagonal_grammar_reset).
     FINITE Dx /\ tr_tensor_diagonal_kit b U /\ tr_tensor_diagonal_grammar_reset Dx b U rate K w Z n p
     ==> tr_tensor_diagonal_kit_refines
           (tr_tensor_diagonal_deck_full
              (tr_tensor_diagonal_grammar_cut_deck_deck (tr_tensor_diagonal_grammar_reset_deck b Dx K Z U p)))
           U SND`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROJ) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_RESET_DECK) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_kit_refines] THEN CONJ_TAC THENL
   [REWRITE_TAC[TR_TENSOR_DIAGONAL_GPROJ_DECK_FULL_ACC; tr_tensor_diagonal_grammar_cut_deck_deck;
                tr_tensor_diagonal_grammar_reset_deck; tr_tensor_diagonal_deck_rule;
                tr_tensor_diagonal_grammar_reset_rule; tr_tensor_diagonal_local_rule_wt];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_KNIT_PROJ_BIJECTIVE_CFG; TR_TENSOR_DIAGONAL_DECK_FULL;
    tr_tensor_diagonal_grammar_cut_deck; tr_tensor_diagonal_kit;
    TR_TENSOR_DIAGONAL_GRAMMAR_RESET_LIFT]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_DECK_HEAT = prove
 (`!(Dx:D->bool) b (U:(R,M,D)tr_tensor_diagonal_kit) K Z (p:(X,Y,R)tr_tensor_diagonal_grammar_reset) r.
     r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit
                                       (tr_tensor_diagonal_grammar_reset_deck b Dx K Z U p))
     ==> tr_tensor_diagonal_knit_heat
           (tr_tensor_diagonal_grammar_cut_deck_knit (tr_tensor_diagonal_grammar_reset_deck b Dx K Z U p)) r <= K`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_knit; tr_tensor_diagonal_grammar_reset_deck;
    tr_tensor_diagonal_grammar_cut_deck_deck; tr_tensor_diagonal_deck_knit;
      tr_tensor_diagonal_knit_R;
    tr_tensor_diagonal_knit_heat; TR_TENSOR_DIAGONAL_GRAMMAR_RESET_TILE_DATA;
    TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROFILE_MEM_ALT]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_STATES = prove
 (`!(Dx:D->bool) b (U:(R,M,D)tr_tensor_diagonal_kit) rate K w Z n (p:(X,Y,R)tr_tensor_diagonal_grammar_reset) r.
     tr_tensor_diagonal_kit b U /\ tr_tensor_diagonal_grammar_reset Dx b U rate K w Z n p /\
     r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit
                                       (tr_tensor_diagonal_grammar_reset_deck b Dx K Z U p))
     ==> CARD (tr_tensor_diagonal_local_rule_state
                 (tr_tensor_diagonal_deck_rule
                    (tr_tensor_diagonal_grammar_cut_deck_deck (tr_tensor_diagonal_grammar_reset_deck b Dx K Z U p)) r)) <=
         2 EXP ((tr_tensor_diagonal_knit_heat
                   (tr_tensor_diagonal_grammar_cut_deck_knit (tr_tensor_diagonal_grammar_reset_deck b Dx K Z U p)) r
                 + 1) * w)`,
  (REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_knit; tr_tensor_diagonal_grammar_reset_deck;
    tr_tensor_diagonal_grammar_cut_deck_deck; tr_tensor_diagonal_deck_knit;
    tr_tensor_diagonal_deck_rule; tr_tensor_diagonal_knit_R; tr_tensor_diagonal_knit_heat;
    tr_tensor_diagonal_grammar_reset_rule; tr_tensor_diagonal_local_rule_state;
    tr_tensor_diagonal_grammar_reset_data; tr_tensor_diagonal_grammar_reset;
    tr_tensor_diagonal_grammar_well; tr_tensor_diagonal_kit; tr_tensor_diagonal_knit] THEN
  STRIP_TAC) THEN
  (TRANS_TAC LE_TRANS
    `CARD {s | s IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U:(R,M,D)tr_tensor_diagonal_kit)) /\
               tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit U) s <=
               FST (SND (SND (FST (FST (r:(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num))))))}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_grammar_reset_profile];
    ASM_REWRITE_TAC[]]));;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_FOOTPRINT = prove
 (`!(Dx:D->bool) b (U:(R,M,D)tr_tensor_diagonal_kit) rate K w Z n (p:(X,Y,R)tr_tensor_diagonal_grammar_reset) e.
     FINITE Dx /\ tr_tensor_diagonal_kit b U /\ tr_tensor_diagonal_grammar_reset Dx b U rate K w Z n p /\
     b <= n /\
     CARD (tr_tensor_diagonal_sep_scheme_alphabet (tr_tensor_diagonal_grammar_reset_sep p)) <= (n + 2) EXP e
     ==> (CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit
                                             (tr_tensor_diagonal_grammar_reset_deck b Dx K Z U p))) + 2) EXP K <=
         tr_tensor_diagonal_grammar_overhead K e n Z (CARD Dx)`,
  (MAP_EVERY X_GEN_TAC [`Dx:D->bool`; `b:num`; `U:(R,M,D)tr_tensor_diagonal_kit`; `rate:num`; `kk:num`; `w:num`;
                       `z:num`; `n:num`; `p:(X,Y,R)tr_tensor_diagonal_grammar_reset`; `e:num`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_knit; tr_tensor_diagonal_grammar_reset_deck;
              tr_tensor_diagonal_grammar_cut_deck_deck; tr_tensor_diagonal_deck_knit; tr_tensor_diagonal_knit_R;
              tr_tensor_diagonal_grammar_overhead; LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_grammar_reset_label b (Dx:D->bool) kk z (p:(X,Y,R)tr_tensor_diagonal_grammar_reset))`
  ASSUME_TAC THENL [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_RESET_LABEL_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD (tr_tensor_diagonal_grammar_reset_label b (Dx:D->bool) kk z (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)) <=
    ((n + 1) * (2 * ((kk + 1) * (2 * z + 1) EXP CARD Dx))) * ((n + n + 2) EXP 1000 * (n + 2) EXP e)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_grammar_reset (Dx:D->bool) b (U:(R,M,D)tr_tensor_diagonal_kit) rate kk w z n (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)` THEN
    REWRITE_TAC[tr_tensor_diagonal_grammar_reset;
                tr_tensor_diagonal_sep_scheme] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1) o
      GEN_REWRITE_RULE I [tr_tensor_diagonal_panel_cert]) THEN
    MP_TAC(ISPECL [`b:num`; `Dx:D->bool`; `kk:num`; `z:num`] TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROFILE_HAS_SIZE) THEN
    ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_grammar_reset_label; CARD_CROSS; FINITE_CROSS] THEN
    MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THENL
     [REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN UNDISCH_TAC `b <= n` THEN ARITH_TAC;
      MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[] THEN
      TRANS_TAC LE_TRANS `(n + b + 2) EXP 1000` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EXP_MONO_LE_IMP THEN UNDISCH_TAC `b <= n` THEN ARITH_TAC];
    ALL_TAC]) THEN
  (MATCH_MP_TAC EXP_MONO_LE_IMP THEN MATCH_MP_TAC LE_ADD2 THEN REWRITE_TAC[LE_REFL] THEN
   TRANS_TAC LE_TRANS `CARD (tr_tensor_diagonal_env (tr_tensor_diagonal_grammar_reset_label b (Dx:D->bool) kk z
                                                       (p:(X,Y,R)tr_tensor_diagonal_grammar_reset)))` THEN
   CONJ_TAC THENL
   [ASM_SIMP_TAC[CARD_SUBSET; tr_tensor_diagonal_grammar_reset_tile; SUBSET; IN_ELIM_THM;
      TR_TENSOR_DIAGONAL_GRAMMAR_ENV_FINITE];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_ENV_CARD; LE_MULT2; EXP_MONO_LE_IMP; LE_MULT_RCANCEL]]));;

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET_READY = prove
 (`!(Dx:D->bool) b (U:(R,M,D)tr_tensor_diagonal_kit) rate K w Z n (p:(X,Y,R)tr_tensor_diagonal_grammar_reset) e.
     FINITE Dx /\ tr_tensor_diagonal_kit b U /\ tr_tensor_diagonal_grammar_reset Dx b U rate K w Z n p /\
     b <= n /\
     CARD (tr_tensor_diagonal_sep_scheme_alphabet (tr_tensor_diagonal_grammar_reset_sep p)) <= (n + 2) EXP e /\
     tr_tensor_diagonal_grammar_overhead K e n Z (CARD Dx) <= 2 EXP w
     ==> tr_tensor_diagonal_grammar_ready Dx K (tr_tensor_diagonal_grammar_reset_deck b Dx K Z U p) w Z n`,
    REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "kit") (CONJUNCTS_THEN2 (LABEL_TAC "reset")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_RESET_FOOTPRINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_ready; TR_TENSOR_DIAGONAL_GRAMMAR_RESET_DECK_HEAT] THEN
  REPEAT CONJ_TAC THENL
   [(REPEAT GEN_TAC THEN
   REWRITE_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM; tr_tensor_diagonal_grammar_cut_deck_knit;
               tr_tensor_diagonal_grammar_reset_deck; tr_tensor_diagonal_grammar_cut_deck_deck;
               tr_tensor_diagonal_deck_knit] THEN
   DISCH_THEN(LABEL_TAC "valid") THEN
   USE_THEN "valid" (MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB o CONJUNCT1 o
                     REWRITE_RULE[tr_tensor_diagonal_knit_valid]) THEN
   REWRITE_TAC[LEFT_IMP_EXISTS_THM; tr_tensor_diagonal_knit_R] THEN
   MAP_EVERY X_GEN_TAC [`V:num->bool`;
                        `f:num->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)`] THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
   ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_CARD_TAB]) THEN
    (USE_THEN "valid" (fun th -> MP_TAC(MATCH_MP TR_TENSOR_DIAGONAL_KNIT_VALID_EXISTS_MATCH
     (CONJ th (CONJ (ASSUME `FINITE (V:num->bool)`)
       (REFL `tr_tensor_diagonal_multiset_tab (V:num->bool)
                (f:num->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num))`))))) THEN
   REWRITE_TAC[tr_tensor_diagonal_knit_sock] THEN
   DISCH_THEN(X_CHOOSE_THEN `G:num#num->num#num` STRIP_ASSUME_TAC) THEN
   USE_THEN "valid" (fun th -> ASSUME_TAC(MATCH_MP TR_TENSOR_DIAGONAL_KNIT_VALID_NONEMPTY
     (CONJ th (CONJ (ASSUME `FINITE (V:num->bool)`)
       (REFL `tr_tensor_diagonal_multiset_tab (V:num->bool)
                (f:num->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num))`))))) THEN
   USE_THEN "valid" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_knit_valid; tr_tensor_diagonal_knit_roots;
                                                      tr_tensor_diagonal_knit_R; tr_tensor_diagonal_knit_terminal])) THEN
    (MP_TAC(SPEC_ALL(INST_TYPE [`:num`,`:A`] TR_TENSOR_DIAGONAL_GRAMMAR_RESET_SOUND)) THEN
   ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN
     UNDISCH_TAC `tr_tensor_diagonal_mmap (\r. tr_tensor_diagonal_grammar_reset_terminal r)
                    (tr_tensor_diagonal_multiset_tab (V:num->bool)
                       (f:num->(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)))
                    (SOME 0) = 1` THEN
     ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB] THEN ARITH_TAC;
     SIMP_TAC[]]);
    (REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_knit; tr_tensor_diagonal_grammar_reset_deck;
               tr_tensor_diagonal_grammar_cut_deck_deck; tr_tensor_diagonal_deck_knit; tr_tensor_diagonal_knit_R;
               tr_tensor_diagonal_knit_charge] THEN
   REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_RESET_TILE_DATA) THEN
   ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_RESET_PROFILE_MEM_ALT]);
    (ASM_MESON_TAC[LE_TRANS]);
    (X_GEN_TAC `r:(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)` THEN
   DISCH_TAC THEN
   MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_RESET_STATES) THEN
   MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_RESET_DECK_HEAT) THEN
   ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_knit; tr_tensor_diagonal_grammar_reset_deck;
     tr_tensor_diagonal_grammar_cut_deck_deck; tr_tensor_diagonal_deck_knit;
     tr_tensor_diagonal_deck_rule; tr_tensor_diagonal_knit_heat;
     tr_tensor_diagonal_grammar_reset_rule; tr_tensor_diagonal_local_rule_small;
     tr_tensor_diagonal_local_rule_state; tr_tensor_diagonal_local_rule_msg;
     tr_tensor_diagonal_local_rule_wt] THEN
   REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_RESTRICT THEN
    USE_THEN "kit" (MP_TAC o REWRITE_RULE[tr_tensor_diagonal_kit; tr_tensor_diagonal_knit]) THEN SIMP_TAC[];
    FIRST_X_ASSUM(fun th -> MP_TAC th THEN MATCH_MP_TAC(ARITH_RULE `b <= c ==> a <= b ==> a <= c:num`)) THEN
    ASM_SMT_TAC[LE_EXP; LE_MULT2];
    ASM_SMT_TAC[tr_tensor_diagonal_grammar_reset];
    ASM_SMT_TAC[tr_tensor_diagonal_kit]]);
    (X_GEN_TAC `r:(((num)option#bool#num#(D->int))#X#Y)#(num->(((num)option#bool#num#(D->int))#X#Y)#num)` THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "heat")) THEN
   MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_RESET_STATES) THEN
   ASM_REWRITE_TAC[] THEN
   REMOVE_THEN "heat" MP_TAC THEN
   REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_knit; tr_tensor_diagonal_grammar_reset_deck;
               tr_tensor_diagonal_grammar_cut_deck_deck; tr_tensor_diagonal_deck_knit; tr_tensor_diagonal_deck_rule;
               tr_tensor_diagonal_knit_heat; tr_tensor_diagonal_grammar_reset_rule;
               tr_tensor_diagonal_local_rule_small; tr_tensor_diagonal_local_rule_state;
               tr_tensor_diagonal_local_rule_msg; tr_tensor_diagonal_local_rule_wt] THEN
   DISCH_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_RESTRICT THEN
    USE_THEN "kit" (MP_TAC o REWRITE_RULE[tr_tensor_diagonal_kit; tr_tensor_diagonal_knit]) THEN SIMP_TAC[];
    FIRST_X_ASSUM(fun th -> MP_TAC th THEN MATCH_MP_TAC(ARITH_RULE `b <= c ==> a <= b ==> a <= c:num`)) THEN
    REWRITE_TAC[LE_EXP; ARITH_EQ] THEN ARITH_TAC;
    ASM_SMT_TAC[tr_tensor_diagonal_grammar_reset;
      tr_tensor_diagonal_grammar_reset_profile];
    ASM_SMT_TAC[tr_tensor_diagonal_kit]]);
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_RESET_STATES THEN
   MAP_EVERY EXISTS_TAC [`rate:num`; `n:num`] THEN ASM_REWRITE_TAC[])]);;

(* Reset a well-bounded kit into a cut-ready deck.                          *)

let TR_TENSOR_DIAGONAL_GRAMMAR_RESET = prove
 (`!(Dx:D->bool) b (U:(R,M,D)tr_tensor_diagonal_kit) rate K w Z n e (sep:(Y)tr_tensor_diagonal_sep_scheme).
     FINITE Dx /\ tr_tensor_diagonal_kit b U /\
     tr_tensor_diagonal_grammar_well Dx U K w Z n /\ 4 <= w /\ b <= n /\
     tr_tensor_diagonal_sep_scheme n rate K sep /\
     CARD (tr_tensor_diagonal_sep_scheme_alphabet sep) <= (n + 2) EXP e /\
     tr_tensor_diagonal_grammar_overhead K e n Z (CARD Dx) <= 2 EXP w
     ==> ?(L:(D,num,(((num)option#bool#num#(D->int))#num#Y)#num,
              (((num)option#bool#num#(D->int))#num#Y)#(num->(((num)option#bool#num#(D->int))#num#Y)#num),
              R)tr_tensor_diagonal_grammar_cut_deck) forget.
           tr_tensor_diagonal_grammar_cut_deck b rate K L /\
           tr_tensor_diagonal_kit_refines
             (tr_tensor_diagonal_deck_full (tr_tensor_diagonal_grammar_cut_deck_deck L)) U forget /\
           tr_tensor_diagonal_grammar_ready Dx K L w Z n`,
  (MAP_EVERY X_GEN_TAC [`Dx:D->bool`; `b:num`; `U:(R,M,D)tr_tensor_diagonal_kit`; `rate:num`; `kk:num`; `w:num`;
                       `z:num`; `n:num`; `e:num`; `sep:(Y)tr_tensor_diagonal_sep_scheme`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `0 < b` ASSUME_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_kit b (U:(R,M,D)tr_tensor_diagonal_kit)` THEN
    SIMP_TAC[tr_tensor_diagonal_kit; tr_tensor_diagonal_knit];
    ALL_TAC] THEN
  MP_TAC TR_TENSOR_DIAGONAL_HAS_PANEL_CERT_ASSEMBLY_STEP THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `b:num`]) THEN ASM_SIMP_TAC[ARITH_RULE `0 < b ==> ~(b = 0)`] THEN
  DISCH_THEN(X_CHOOSE_TAC `P:(num)tr_tensor_diagonal_panel_cert`) THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U:(R,M,D)tr_tensor_diagonal_kit))`;
                 `tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (U:(R,M,D)tr_tensor_diagonal_kit))`;
                 `\r. tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit (U:(R,M,D)tr_tensor_diagonal_kit)) r <= 0`]
         TR_TENSOR_DIAGONAL_SOCKET_RECODE) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_kit b (U:(R,M,D)tr_tensor_diagonal_kit)` THEN
    SIMP_TAC[tr_tensor_diagonal_kit; tr_tensor_diagonal_knit];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `send:R->num->num#num` (STRIP_ASSUME_TAC o BETA_RULE))) THEN
  (SUBGOAL_THEN `CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U:(R,M,D)tr_tensor_diagonal_kit))) <=
                 2 EXP ((kk + 1) * w)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_WELL_CARD];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD {y | y IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U:(R,M,D)tr_tensor_diagonal_kit)) /\
                          tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit U) y <= 0} <= 2 EXP ((0 + 1) * w)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_grammar_well (Dx:D->bool) (U:(R,M,D)tr_tensor_diagonal_kit) kk w z n` THEN
    SIMP_TAC[tr_tensor_diagonal_grammar_well];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_grammar_reset (Dx:D->bool) b (U:(R,M,D)tr_tensor_diagonal_kit) rate kk w z n
                  (tr_tensor_diagonal_grammar_mk_reset (P:(num)tr_tensor_diagonal_panel_cert) (sep:(Y)tr_tensor_diagonal_sep_scheme)
                     (send:R->num->num#num))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_reset; tr_tensor_diagonal_grammar_reset_cert;
      tr_tensor_diagonal_grammar_reset_sep; tr_tensor_diagonal_grammar_reset_send] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [TRANS_TAC LTE_TRANS `CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U:(R,M,D)tr_tensor_diagonal_kit))) * 16` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      TRANS_TAC LE_TRANS `2 EXP ((kk + 1) * w) * 2 EXP 4` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[ARITH_RULE `2 EXP 4 = 16`; LE_MULT_RCANCEL];
        REWRITE_TAC[GSYM EXP_ADD; LE_EXP; ARITH_EQ] THEN UNDISCH_TAC `4 <= w` THEN ARITH_TAC];
      TRANS_TAC LTE_TRANS
        `CARD {y | y IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U:(R,M,D)tr_tensor_diagonal_kit)) /\
                   tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit U) y <= 0} * 8` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[LE_REFL]; ALL_TAC] THEN
      TRANS_TAC LE_TRANS `2 EXP ((0 + 1) * w) * 2 EXP 3` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[ARITH_RULE `2 EXP 3 = 8`; LE_MULT_RCANCEL];
        REWRITE_TAC[GSYM EXP_ADD; LE_EXP; ARITH_EQ] THEN UNDISCH_TAC `4 <= w` THEN ARITH_TAC]];
    ALL_TAC]) THEN
  (EXISTS_TAC `tr_tensor_diagonal_grammar_reset_deck b (Dx:D->bool) kk z (U:(R,M,D)tr_tensor_diagonal_kit)
                 (tr_tensor_diagonal_grammar_mk_reset (P:(num)tr_tensor_diagonal_panel_cert)
                    (sep:(Y)tr_tensor_diagonal_sep_scheme) (send:R->num->num#num))` THEN
   EXISTS_TAC `SND:((((num)option#bool#num#(D->int))#num#Y)#(num->(((num)option#bool#num#(D->int))#num#Y)#num))#R->R` THEN
   REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_RESET_DECK];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_RESET_REFINES];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_RESET_READY; tr_tensor_diagonal_grammar_reset_sep]]));;

(* ------------------------------------------------------------------------- *)
(* Initialization from slabs.                                                *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_GRAMMAR_CARD_SEMIDIRECT = prove
 (`!(X:A->bool) (Y:A->B->bool) m n.
     FINITE X /\ (!i. i IN X ==> FINITE (Y i)) /\ CARD X <= m /\ (!i. i IN X ==> CARD (Y i) <= n)
     ==> FINITE (tr_tensor_diagonal_sigma X Y) /\ CARD (tr_tensor_diagonal_sigma X Y) <= m * n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_sigma (X:A->bool) (Y:A->B->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GPROJ_FINITE_SIGMA]; ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[CARD_EQ_NSUM; TR_TENSOR_DIAGONAL_GRAMMAR_NSUM_SIGMA] THEN
  TRANS_TAC LE_TRANS `nsum (X:A->bool) (\i. n)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_LE THEN ASM_SIMP_TAC[GSYM CARD_EQ_NSUM];
    ASM_SIMP_TAC[NSUM_CONST; LE_MULT_RCANCEL]]);;

let tr_tensor_diagonal_grammar_init_socket = new_definition
 `tr_tensor_diagonal_grammar_init_socket (Sl:(A,S)tr_tensor_diagonal_slab) (v:A) (i:num) =
    ((v,i),tr_tensor_diagonal_slab_G Sl (v,i))`;;

let tr_tensor_diagonal_grammar_init_R = new_definition
 `tr_tensor_diagonal_grammar_init_R (Sl:(A,S)tr_tensor_diagonal_slab) =
    tr_tensor_diagonal_sigma (tr_tensor_diagonal_slab_V Sl)
      (\v. tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_slab_rule Sl v))`;;

let tr_tensor_diagonal_grammar_init_sock = new_definition
 `tr_tensor_diagonal_grammar_init_sock (Sl:(A,S)tr_tensor_diagonal_slab) (r:A#S) (i:num) =
    tr_tensor_diagonal_socket_pair (tr_tensor_diagonal_grammar_init_socket Sl (FST r) i)
      (tr_tensor_diagonal_local_rule_msg (tr_tensor_diagonal_slab_rule Sl (FST r)) (SND r) i)`;;

let tr_tensor_diagonal_grammar_init_kit = new_definition
 `tr_tensor_diagonal_grammar_init_kit (Sl:(A,S)tr_tensor_diagonal_slab) =
    tr_tensor_diagonal_mk_kit
      (tr_tensor_diagonal_mk_knit (tr_tensor_diagonal_grammar_init_R Sl)
         (\r. tr_tensor_diagonal_slab_terminal Sl (FST r))
         (\r. tr_tensor_diagonal_slab_bit Sl (FST r) (SND r))
         (tr_tensor_diagonal_dart (tr_tensor_diagonal_slab_V Sl) CROSS (:num))
         (tr_tensor_diagonal_grammar_init_sock Sl)
         (\r (d:D). &0) (\r. 0))
      (\r. tr_tensor_diagonal_local_rule_wt (tr_tensor_diagonal_slab_rule Sl (FST r)) (SND r))`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_INIT_UNIFORM = prove
 (`!b (Sl:(A,S)tr_tensor_diagonal_slab) (m:A->num) v w.
     tr_tensor_diagonal_slab b Sl /\ tr_tensor_diagonal_multiset (:A) m /\
     tr_tensor_diagonal_bal (tr_tensor_diagonal_grammar_init_socket Sl) m /\
     v IN tr_tensor_diagonal_slab_V Sl /\ w IN tr_tensor_diagonal_slab_V Sl
     ==> m v = m w`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_slab; tr_tensor_diagonal_map_panel] THEN STRIP_TAC THEN
   MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_REACH_CONST THEN
   MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab)`; `tr_tensor_diagonal_slab_G (Sl:(A,S)tr_tensor_diagonal_slab)`] THEN
   ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [ASM_SMT_TAC[tr_tensor_diagonal_map_preconn]; ALL_TAC] THEN
   X_GEN_TAC `d:A#num` THEN DISCH_TAC THEN
   MATCH_MP_TAC(ISPECL [`tr_tensor_diagonal_grammar_init_socket (Sl:(A,S)tr_tensor_diagonal_slab)`; `m:A->num`;
                        `FST(d:A#num)`; `FST(tr_tensor_diagonal_slab_G (Sl:(A,S)tr_tensor_diagonal_slab) d)`;
                        `SND (d:A#num)`; `SND(tr_tensor_diagonal_slab_G (Sl:(A,S)tr_tensor_diagonal_slab) d)`]
                       TR_TENSOR_DIAGONAL_BAL_COUNT_EQ) THEN
   ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_init_socket; PAIR_EQ; tr_tensor_diagonal_swap] THEN
   SUBGOAL_THEN `tr_tensor_diagonal_slab_G (Sl:(A,S)tr_tensor_diagonal_slab) d IN
                 tr_tensor_diagonal_dart (tr_tensor_diagonal_slab_V Sl) /\
                 tr_tensor_diagonal_slab_G Sl (tr_tensor_diagonal_slab_G Sl d) = d` STRIP_ASSUME_TAC THENL
    [ASM_SMT_TAC[tr_tensor_diagonal_map]; ALL_TAC] THEN
   RULE_ASSUM_TAC(REWRITE_RULE[TR_TENSOR_DIAGONAL_MAP_IN_DART]) THEN
   ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GKNIT_PAIR_EXT]));;

let TR_TENSOR_DIAGONAL_GRAMMAR_INIT_CANONICAL = prove
 (`!b (Sl:(A,S)tr_tensor_diagonal_slab) (m:A->num).
     tr_tensor_diagonal_slab b Sl /\ 0 < b /\ tr_tensor_diagonal_multiset (tr_tensor_diagonal_slab_V Sl) m /\
     ~(m = tr_tensor_diagonal_mempty) /\ tr_tensor_diagonal_bal (tr_tensor_diagonal_grammar_init_socket Sl) m /\
     tr_tensor_diagonal_mmap (tr_tensor_diagonal_slab_terminal Sl) m (SOME 0) <= 1
     ==> m = tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_slab_V Sl) (\v. v)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN `tr_tensor_diagonal_multiset (:A) m` ASSUME_TAC THENL
    [UNDISCH_TAC `tr_tensor_diagonal_multiset (tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab)) m` THEN
     SIMP_TAC[tr_tensor_diagonal_multiset; SUBSET_UNIV];
     ALL_TAC] THEN
   SUBGOAL_THEN `!x:A. ~(m x = 0) ==> x IN tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab)` ASSUME_TAC THENL
    [UNDISCH_TAC `tr_tensor_diagonal_multiset (tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab)) m` THEN
     SIMP_TAC[tr_tensor_diagonal_multiset; tr_tensor_diagonal_msupp; SUBSET; IN_ELIM_THM];
     ALL_TAC] THEN
   SUBGOAL_THEN `?w:A. ~(m w = 0)` STRIP_ASSUME_TAC THENL
    [ASM_SMT_TAC[tr_tensor_diagonal_mempty; FUN_EQ_THM];
     ALL_TAC] THEN
   SUBGOAL_THEN `?v0:A. v0 IN tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab) /\
                        tr_tensor_diagonal_slab_terminal Sl v0 = SOME 0 /\
                        !v. v IN tr_tensor_diagonal_slab_V Sl /\ tr_tensor_diagonal_slab_terminal Sl v = SOME 0 ==> v = v0`
   STRIP_ASSUME_TAC THENL
    [ASM_SMT_TAC[tr_tensor_diagonal_slab; tr_tensor_diagonal_map_panel];
     ALL_TAC] THEN
   SUBGOAL_THEN `!u:A. u IN tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab) ==> (m:A->num) u = m v0` (LABEL_TAC "unif") THENL
    [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_INIT_UNIFORM];
     ALL_TAC] THEN
   SUBGOAL_THEN `(m:A->num) v0 <= 1` ASSUME_TAC THENL
    [ASM_CASES_TAC `(m:A->num) v0 = 0` THEN ASM_REWRITE_TAC[ARITH_RULE `0 <= 1`] THEN
     UNDISCH_TAC `tr_tensor_diagonal_mmap (tr_tensor_diagonal_slab_terminal (Sl:(A,S)tr_tensor_diagonal_slab)) m (SOME 0) <= 1` THEN
     REWRITE_TAC[tr_tensor_diagonal_mmap] THEN
     SUBGOAL_THEN `{x:A | ~(m x = 0) /\ tr_tensor_diagonal_slab_terminal (Sl:(A,S)tr_tensor_diagonal_slab) x = SOME 0} = {v0}`
     SUBST1_TAC THENL
      [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ASM_MESON_TAC[];
       REWRITE_TAC[NSUM_SING]];
     ALL_TAC] THEN
   REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_multiset_tab] THEN X_GEN_TAC `x:A` THEN
   ASM_CASES_TAC `(x:A) IN tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab)` THENL
    [SUBGOAL_THEN `{i:A | i IN tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab) /\ i = x} = {x}` SUBST1_TAC THENL
      [UNDISCH_TAC `(x:A) IN tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab)` THEN SET_TAC[];
       ASM_SMT_TAC[CARD_SING]];
     SUBGOAL_THEN `{i:A | i IN tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab) /\ i = x} = {}` SUBST1_TAC THENL
      [UNDISCH_TAC `~((x:A) IN tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab))` THEN SET_TAC[];
       ASM_SMT_TAC[CARD_CLAUSES]]]));;

let TR_TENSOR_DIAGONAL_GRAMMAR_INIT_CANONICAL_OF = prove
 (`!b (Sl:(A,S)tr_tensor_diagonal_slab) (W:B->bool) H (f:B->A#S).
     tr_tensor_diagonal_slab b Sl /\ 0 < b /\ FINITE W /\ ~(W = {}) /\ tr_tensor_diagonal_map W H /\
     (!w. w IN W ==> f w IN tr_tensor_diagonal_grammar_init_R Sl) /\
     tr_tensor_diagonal_map_match W H (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_init_sock Sl) f) /\
     tr_tensor_diagonal_multiset_tab W (\w. tr_tensor_diagonal_slab_terminal Sl (FST (f w))) (SOME 0) <= 1
     ==> tr_tensor_diagonal_mmap FST (tr_tensor_diagonal_multiset_tab W f) =
         tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_slab_V Sl) (\v. v)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB] THEN
   MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_INIT_CANONICAL THEN EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[] THEN
   REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET; tr_tensor_diagonal_grammar_init_R;
     TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA];
    FIRST_X_ASSUM(X_CHOOSE_TAC `w0:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
    REWRITE_TAC[tr_tensor_diagonal_mempty; FUN_EQ_THM; NOT_FORALL_THM] THEN
    EXISTS_TAC `FST ((f:B->A#S) w0)` THEN ASM_SIMP_TAC[tr_tensor_diagonal_multiset_tab; CARD_EQ_0;
      FINITE_RESTRICT; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `w0:B` THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BAL_TAB; tr_tensor_diagonal_map_match;
      tr_tensor_diagonal_on_ports; tr_tensor_diagonal_grammar_init_sock;
      TR_TENSOR_DIAGONAL_SOCKET_PAIR_SWAP];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB]]));;

let TR_TENSOR_DIAGONAL_GRAMMAR_INIT_KIT = prove
 (`!b (Sl:(A,S)tr_tensor_diagonal_slab) n u.
     tr_tensor_diagonal_slab b Sl /\ 0 < b /\ tr_tensor_diagonal_slab_small Sl n u
     ==> tr_tensor_diagonal_kit b (tr_tensor_diagonal_grammar_init_kit Sl:(A#S,(A#num)#num,D)tr_tensor_diagonal_kit)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
   FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_slab; tr_tensor_diagonal_map_panel] o
     check (fun th -> can (term_match [] `tr_tensor_diagonal_slab b (Sl:(A,S)tr_tensor_diagonal_slab)`) (concl th))) THEN
   REWRITE_TAC[tr_tensor_diagonal_kit; tr_tensor_diagonal_knit; tr_tensor_diagonal_grammar_init_kit;
               tr_tensor_diagonal_kit_knit; tr_tensor_diagonal_kit_wt; tr_tensor_diagonal_knit_R;
               tr_tensor_diagonal_knit_terminal; tr_tensor_diagonal_knit_K; tr_tensor_diagonal_knit_sock] THEN
   ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_init_R; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA] THEN
   REPEAT CONJ_TAC THENL
   [(MATCH_MP_TAC TR_TENSOR_DIAGONAL_GPROJ_FINITE_SIGMA THEN ASM_REWRITE_TAC[] THEN
   X_GEN_TAC `v:A` THEN DISCH_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `v:A` o check (fun th -> can (find_term (fun t -> try fst(dest_const t) = "tr_tensor_diagonal_local_rule" with Failure _ -> false)) (concl th))) THEN
   ASM_REWRITE_TAC[tr_tensor_diagonal_local_rule]);
    (REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
   EXISTS_TAC `FST (r:A#S)` THEN ASM_REWRITE_TAC[]);
    (REWRITE_TAC[tr_tensor_diagonal_grammar_init_sock; tr_tensor_diagonal_socket_pair;
               tr_tensor_diagonal_grammar_init_socket; IN_CROSS; IN_UNIV] THEN
   REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ASM_SMT_TAC[tr_tensor_diagonal_map; TR_TENSOR_DIAGONAL_MAP_IN_DART]]);
    (MAP_EVERY X_GEN_TAC [`W:num->bool`; `H:num#num->num#num`; `f:num->A#S`] THEN STRIP_TAC THEN
   MP_TAC(ISPECL [`b:num`; `Sl:(A,S)tr_tensor_diagonal_slab`; `W:num->bool`; `H:num#num->num#num`; `f:num->A#S`]
          TR_TENSOR_DIAGONAL_GRAMMAR_INIT_CANONICAL_OF) THEN
   ANTS_TAC THENL
    [ASM_SMT_TAC[tr_tensor_diagonal_grammar_init_R; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA; o_DEF];
     ALL_TAC] THEN
   ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB] THEN DISCH_TAC THEN
   MP_TAC(ISPECL [`b:num`; `tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab)`; `W:num->bool`;
                  `tr_tensor_diagonal_slab_G (Sl:(A,S)tr_tensor_diagonal_slab)`; `H:num#num->num#num`;
                  `tr_tensor_diagonal_grammar_init_socket (Sl:(A,S)tr_tensor_diagonal_slab)`;
                  `\v:A. v`; `\w:num. FST ((f:num->A#S) w)`; `tr_tensor_diagonal_slab_terminal (Sl:(A,S)tr_tensor_diagonal_slab)`]
          TR_TENSOR_DIAGONAL_MAP_MATCH_TRANSFER) THEN
   ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
      [ASM_SMT_TAC[tr_tensor_diagonal_map_match; tr_tensor_diagonal_on_ports;
        tr_tensor_diagonal_grammar_init_socket;
        tr_tensor_diagonal_swap; tr_tensor_diagonal_map];
       ASM_SMT_TAC[tr_tensor_diagonal_map_match; tr_tensor_diagonal_on_ports;
         tr_tensor_diagonal_grammar_init_sock;
         TR_TENSOR_DIAGONAL_SOCKET_PAIR_SWAP];
       SIMP_TAC[tr_tensor_diagonal_on_ports; tr_tensor_diagonal_grammar_init_socket;
         TR_TENSOR_DIAGONAL_GKNIT_PAIR_EXT];
       ASM_REWRITE_TAC[o_DEF; tr_tensor_diagonal_map_panel] THEN ASM_MESON_TAC[]];
     ALL_TAC]) THEN
    (REWRITE_TAC[o_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
   UNDISCH_TAC `tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_init_sock (Sl:(A,S)tr_tensor_diagonal_slab)) (f:num->A#S) d =
                tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_init_sock Sl) f e` THEN
   SIMP_TAC[tr_tensor_diagonal_on_ports; tr_tensor_diagonal_grammar_init_sock;
     TR_TENSOR_DIAGONAL_GPROJ_SOCKET_PAIR_EQ]);
    (REPEAT STRIP_TAC THEN
   UNDISCH_TAC `tr_tensor_diagonal_slab_small (Sl:(A,S)tr_tensor_diagonal_slab) n u` THEN
   REWRITE_TAC[tr_tensor_diagonal_slab_small; tr_tensor_diagonal_local_rule_small] THEN ASM_SMT_TAC[])]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_INIT_ROWS_MAP = prove
 (`!b (Sl:(A,S)tr_tensor_diagonal_slab) x c.
     tr_tensor_diagonal_slab b Sl /\ 0 < b /\
     c IN tr_tensor_diagonal_knit_cfg
            (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_grammar_init_kit Sl:(A#S,(A#num)#num,D)tr_tensor_diagonal_kit)) x
     ==> tr_tensor_diagonal_mmap FST c = tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_slab_V Sl) (\v. v)`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM] THEN STRIP_TAC THEN
   FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB o CONJUNCT1 o
               REWRITE_RULE[tr_tensor_diagonal_knit_valid]) THEN
   REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
   MAP_EVERY X_GEN_TAC [`W:num->bool`; `f:num->A#S`] THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
   FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP TR_TENSOR_DIAGONAL_KNIT_VALID_EXISTS_MATCH
     (CONJ th (CONJ (ASSUME `FINITE (W:num->bool)`) (REFL `tr_tensor_diagonal_multiset_tab (W:num->bool) (f:num->A#S)`))))) THEN
   DISCH_THEN(X_CHOOSE_THEN `H:num#num->num#num` STRIP_ASSUME_TAC) THEN
   FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP TR_TENSOR_DIAGONAL_KNIT_VALID_NONEMPTY
     (CONJ th (CONJ (ASSUME `FINITE (W:num->bool)`) (REFL `tr_tensor_diagonal_multiset_tab (W:num->bool) (f:num->A#S)`))))) THEN
   MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_INIT_CANONICAL_OF THEN
   MAP_EVERY EXISTS_TAC [`b:num`; `H:num#num->num#num`] THEN
   RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_grammar_init_kit; tr_tensor_diagonal_kit_knit;
                               tr_tensor_diagonal_knit_sock; tr_tensor_diagonal_knit_R]) THEN
   ASM_REWRITE_TAC[] THEN
   FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
     REWRITE_RULE[tr_tensor_diagonal_knit_valid]) THEN
   ASM_SIMP_TAC[tr_tensor_diagonal_knit_roots; tr_tensor_diagonal_knit_terminal; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB] THEN
   ARITH_TAC));;

let tr_tensor_diagonal_grammar_init_good = new_definition
 `tr_tensor_diagonal_grammar_init_good (Sl:(A,S)tr_tensor_diagonal_slab) (x:num->bool) (a:A->S) <=>
    tr_tensor_diagonal_map_match (tr_tensor_diagonal_slab_V Sl) (tr_tensor_diagonal_slab_G Sl)
      (tr_tensor_diagonal_local_rule_messages (tr_tensor_diagonal_slab_rule Sl) a) /\
    (!v i. v IN tr_tensor_diagonal_slab_V Sl /\ tr_tensor_diagonal_slab_terminal Sl v = SOME i
           ==> (tr_tensor_diagonal_slab_bit Sl v (a v) <=> x i))`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_INIT_SOCKET_MATCH = prove
 (`!b (Sl:(A,S)tr_tensor_diagonal_slab).
     tr_tensor_diagonal_slab b Sl
     ==> tr_tensor_diagonal_map_match (tr_tensor_diagonal_slab_V Sl) (tr_tensor_diagonal_slab_G Sl)
           (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_init_socket Sl) (\v. v))`,
  ASM_SMT_TAC[tr_tensor_diagonal_slab; tr_tensor_diagonal_map_panel; tr_tensor_diagonal_map_match;
    tr_tensor_diagonal_on_ports; tr_tensor_diagonal_grammar_init_socket; tr_tensor_diagonal_swap;
      tr_tensor_diagonal_map]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_INIT_SOCKET_INJ = prove
 (`!(Sl:(A,S)tr_tensor_diagonal_slab) d e.
     tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_init_socket Sl) (\v. v) d =
     tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_init_socket Sl) (\v. v) e
     ==> d = e`,
  ASM_SIMP_TAC[tr_tensor_diagonal_on_ports; tr_tensor_diagonal_grammar_init_socket; PAIR_EQ]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_INIT_SOCK_MATCH = prove
 (`!(Sl:(A,S)tr_tensor_diagonal_slab) (W:B->bool) H (f:B->A#S).
     tr_tensor_diagonal_map_match W H (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_init_sock Sl) f) <=>
     tr_tensor_diagonal_map_match W H (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_init_socket Sl) (\w. FST (f w))) /\
     tr_tensor_diagonal_map_match W H
       (tr_tensor_diagonal_local_rule_messages (\w. tr_tensor_diagonal_slab_rule Sl (FST (f w))) (\w. SND (f w)))`,
  ASM_SMT_TAC[tr_tensor_diagonal_map_match; tr_tensor_diagonal_on_ports;
    tr_tensor_diagonal_grammar_init_sock;
    tr_tensor_diagonal_local_rule_messages; TR_TENSOR_DIAGONAL_SOCKET_PAIR_SWAP]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_INIT_GOOD_IFF = prove
 (`!b (Sl:(A,S)tr_tensor_diagonal_slab) x a.
     tr_tensor_diagonal_slab b Sl /\ 0 < b /\
     a IN tr_tensor_diagonal_local_rule_states (tr_tensor_diagonal_slab_V Sl) (tr_tensor_diagonal_slab_rule Sl)
     ==> (tr_tensor_diagonal_grammar_init_good Sl x a <=>
          tr_tensor_diagonal_knit_valid
            (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_grammar_init_kit Sl:(A#S,(A#num)#num,D)tr_tensor_diagonal_kit)) x
            (tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_slab_V Sl) (\v. v,a v)))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN `FINITE (tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab)) /\
                 tr_tensor_diagonal_map (tr_tensor_diagonal_slab_V Sl) (tr_tensor_diagonal_slab_G Sl) /\
                 tr_tensor_diagonal_map_panel b (tr_tensor_diagonal_slab_V Sl) (tr_tensor_diagonal_slab_G Sl)
                   (tr_tensor_diagonal_slab_terminal Sl)` STRIP_ASSUME_TAC THENL
    [UNDISCH_TAC `tr_tensor_diagonal_slab b (Sl:(A,S)tr_tensor_diagonal_slab)` THEN
     SIMP_TAC[tr_tensor_diagonal_slab; tr_tensor_diagonal_map_panel];
     ALL_TAC] THEN
   REWRITE_TAC[tr_tensor_diagonal_knit_valid; tr_tensor_diagonal_grammar_init_good;
     tr_tensor_diagonal_grammar_init_kit; tr_tensor_diagonal_kit_knit; tr_tensor_diagonal_knit_R;
     tr_tensor_diagonal_knit_sock] THEN
   SUBGOAL_THEN `tr_tensor_diagonal_multiset (tr_tensor_diagonal_grammar_init_R (Sl:(A,S)tr_tensor_diagonal_slab))
                   (tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_slab_V Sl) (\v. v,(a:A->S) v))`
   ASSUME_TAC THENL
    [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET; tr_tensor_diagonal_local_rule_states;
      IN_CARTESIAN_PRODUCT;
      tr_tensor_diagonal_grammar_init_R; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA];
     ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN
   SUBGOAL_THEN `tr_tensor_diagonal_knit_roots
                   (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_grammar_init_kit Sl:(A#S,(A#num)#num,D)tr_tensor_diagonal_kit))
                   (tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab)) (\v. v,(a:A->S) v)) = 1`
   MP_TAC THENL
    [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_KNIT_ROOTS_EQ_OF_PANEL; tr_tensor_diagonal_grammar_init_kit;
      tr_tensor_diagonal_kit_knit; tr_tensor_diagonal_knit_terminal; o_DEF; ETA_AX];
     REWRITE_TAC[tr_tensor_diagonal_grammar_init_kit; tr_tensor_diagonal_kit_knit] THEN DISCH_THEN SUBST1_TAC] THEN
   ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_KNIT_EXPOSES_TAB; TR_TENSOR_DIAGONAL_BAL_TAB;
     tr_tensor_diagonal_knit_terminal; tr_tensor_diagonal_knit_bit;
     TR_TENSOR_DIAGONAL_GRAMMAR_INIT_SOCK_MATCH; ETA_AX]) THEN
  (MATCH_MP_TAC(TAUT `(p <=> q) ==> (p /\ r <=> q /\ r)`) THEN EQ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_INIT_SOCKET_MATCH];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_MATCH_UNIQUE; TR_TENSOR_DIAGONAL_GRAMMAR_INIT_SOCKET_MATCH;
      TR_TENSOR_DIAGONAL_GRAMMAR_INIT_SOCKET_INJ; TR_TENSOR_DIAGONAL_GPROJ_MATCH_CONG_G]]));;

let TR_TENSOR_DIAGONAL_GRAMMAR_INIT_VALUE = prove
 (`!b (Sl:(A,S)tr_tensor_diagonal_slab) x.
     tr_tensor_diagonal_slab b Sl /\ 0 < b
     ==> tr_tensor_diagonal_slab_value Sl x =
         isum (tr_tensor_diagonal_knit_cfg
                 (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_grammar_init_kit Sl:(A#S,(A#num)#num,D)tr_tensor_diagonal_kit)) x)
           (tr_tensor_diagonal_kit_weight (tr_tensor_diagonal_grammar_init_kit Sl:(A#S,(A#num)#num,D)tr_tensor_diagonal_kit))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN `FINITE (tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab))` ASSUME_TAC THENL
    [UNDISCH_TAC `tr_tensor_diagonal_slab b (Sl:(A,S)tr_tensor_diagonal_slab)` THEN SIMP_TAC[tr_tensor_diagonal_slab];
     ALL_TAC] THEN
   REWRITE_TAC[tr_tensor_diagonal_slab_value; GSYM tr_tensor_diagonal_grammar_init_good; GSYM ISUM_RESTRICT_SET] THEN
   MP_TAC(ISPECL [`\u:A->S. tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab)) (\v. v,u v)`;
                  `{u | u IN tr_tensor_diagonal_local_rule_states (tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab))
                                (tr_tensor_diagonal_slab_rule Sl) /\
                        tr_tensor_diagonal_grammar_init_good Sl x u}`;
                  `tr_tensor_diagonal_knit_cfg
                     (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_grammar_init_kit Sl:(A#S,(A#num)#num,D)tr_tensor_diagonal_kit)) x`;
                  `tr_tensor_diagonal_kit_weight (tr_tensor_diagonal_grammar_init_kit Sl:(A#S,(A#num)#num,D)tr_tensor_diagonal_kit)`]
          TR_TENSOR_DIAGONAL_GPROJ_ISUM_BIJ) THEN
   ANTS_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC] THENL
   [ALL_TAC;
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `u:A->S` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_kit_weight; TR_TENSOR_DIAGONAL_MULTISET_PROD_TAB;
      tr_tensor_diagonal_grammar_init_kit; tr_tensor_diagonal_kit_wt]]) THEN
  (REWRITE_TAC[BIJ; INJ; SURJ; IN_ELIM_THM; tr_tensor_diagonal_knit_cfg] THEN
   SUBGOAL_THEN `!u. u IN tr_tensor_diagonal_local_rule_states (tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab))
                            (tr_tensor_diagonal_slab_rule Sl)
                     ==> (tr_tensor_diagonal_grammar_init_good Sl x u <=>
                          tr_tensor_diagonal_knit_valid
                            (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_grammar_init_kit Sl:(A#S,(A#num)#num,D)tr_tensor_diagonal_kit)) x
                            (tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_slab_V Sl) (\v. v,u v)))`
   (LABEL_TAC "good") THENL
    [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_INIT_GOOD_IFF];
     ALL_TAC] THEN
   SUBGOAL_THEN `!u. (u IN tr_tensor_diagonal_local_rule_states (tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab))
                            (tr_tensor_diagonal_slab_rule Sl) /\ tr_tensor_diagonal_grammar_init_good Sl x u)
                     ==> tr_tensor_diagonal_knit_valid
                            (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_grammar_init_kit Sl:(A#S,(A#num)#num,D)tr_tensor_diagonal_kit)) x
                            (tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_slab_V Sl) (\v. v,u v))`
   (LABEL_TAC "into") THENL
    [REPEAT STRIP_TAC THEN USE_THEN "good" (fun th -> ASM_MESON_TAC[th]); ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [MAP_EVERY X_GEN_TAC [`u:A->S`; `u':A->S`] THEN STRIP_TAC THEN
     MP_TAC(ISPECL [`tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab)`; `\v:A. v`; `FST:A#S->A`;
                    `\v:A. v,(u:A->S) v`; `\v:A. v,(u':A->S) v`] TR_TENSOR_DIAGONAL_MULTISET_TAB_EXT) THEN
     ASM_SMT_TAC[tr_tensor_diagonal_local_rule_states; IN_CARTESIAN_PRODUCT;
       TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL;
       FUN_EQ_THM];
     ALL_TAC]) THEN
  (X_GEN_TAC `c:A#S->num` THEN DISCH_TAC THEN
   MP_TAC(ISPECL [`b:num`; `Sl:(A,S)tr_tensor_diagonal_slab`; `x:num->bool`; `c:A#S->num`]
     (INST_TYPE [`:D`,`:D`] TR_TENSOR_DIAGONAL_GRAMMAR_INIT_ROWS_MAP)) THEN
   ASM_REWRITE_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM] THEN DISCH_TAC THEN
   MP_TAC(ISPECL [`tr_tensor_diagonal_grammar_init_R (Sl:(A,S)tr_tensor_diagonal_slab)`; `FST:A#S->A`; `c:A#S->num`;
                  `tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab)`; `\v:A. v`]
          TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB_OF_MAP_EQ) THEN
   ANTS_TAC THENL
    [ASM_SMT_TAC[tr_tensor_diagonal_knit_valid; tr_tensor_diagonal_grammar_init_kit;
      tr_tensor_diagonal_kit_knit;
      tr_tensor_diagonal_knit_R];
     ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `g:A->A#S` STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab))
                   (\v. v,RESTRICTION (tr_tensor_diagonal_slab_V Sl) (\v. SND ((g:A->A#S) v)) v) = c`
   ASSUME_TAC THENL
    [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GSOCK_TAB_CONG; RESTRICTION];
     ALL_TAC] THEN
   EXISTS_TAC `RESTRICTION (tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab)) (\v. SND ((g:A->A#S) v))` THEN
   ASM_REWRITE_TAC[] THEN
   SUBGOAL_THEN `RESTRICTION (tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab)) (\v. SND ((g:A->A#S) v)) IN
                 tr_tensor_diagonal_local_rule_states (tr_tensor_diagonal_slab_V Sl) (tr_tensor_diagonal_slab_rule Sl)`
   ASSUME_TAC THENL
    [ASM_SMT_TAC[tr_tensor_diagonal_local_rule_states; IN_CARTESIAN_PRODUCT; IN;
      RESTRICTION_IN_EXTENSIONAL; RESTRICTION;
      tr_tensor_diagonal_grammar_init_R; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA];
     ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN USE_THEN "good" (fun th -> ASM_SIMP_TAC[])));;

let TR_TENSOR_DIAGONAL_GRAMMAR_MCARD_MMAP = prove
 (`!X (m:A->num) (g:A->B).
     tr_tensor_diagonal_multiset X m ==> tr_tensor_diagonal_mcard (tr_tensor_diagonal_mmap g m) = tr_tensor_diagonal_mcard m`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
    TR_TENSOR_DIAGONAL_MULTISET_CARD_TAB]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_INIT_SIZE = prove
 (`!b (Sl:(A,S)tr_tensor_diagonal_slab) n u x c.
     tr_tensor_diagonal_slab b Sl /\ 0 < b /\ tr_tensor_diagonal_slab_small Sl n u /\
     c IN tr_tensor_diagonal_knit_cfg
            (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_grammar_init_kit Sl:(A#S,(A#num)#num,D)tr_tensor_diagonal_kit)) x
     ==> tr_tensor_diagonal_mcard c <= n`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_INIT_ROWS_MAP; TR_TENSOR_DIAGONAL_GRAMMAR_MCARD_MMAP;
    TR_TENSOR_DIAGONAL_GRAMMAR_CFG_MULTISET; tr_tensor_diagonal_slab; tr_tensor_diagonal_slab_small;
    TR_TENSOR_DIAGONAL_MULTISET_CARD_TAB]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_INIT_MASS = prove
 (`!b (Sl:(A,S)tr_tensor_diagonal_slab) n u x q c.
     tr_tensor_diagonal_slab b Sl /\ 0 < b /\ tr_tensor_diagonal_slab_small Sl n u /\
     c IN tr_tensor_diagonal_knit_cfg
            (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_grammar_init_kit Sl:(A#S,(A#num)#num,D)tr_tensor_diagonal_kit)) x
     ==> tr_tensor_diagonal_knit_mass
           (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_grammar_init_kit Sl:(A#S,(A#num)#num,D)tr_tensor_diagonal_kit)) q c
         <= n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC LE_TRANS `tr_tensor_diagonal_mcard (c:A#S->num)` THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_knit_mass; tr_tensor_diagonal_grammar_init_kit; tr_tensor_diagonal_kit_knit;
                tr_tensor_diagonal_knit_heat; EXP; tr_tensor_diagonal_mnsum; tr_tensor_diagonal_mcard; MULT_CLAUSES; ETA_AX; LE_REFL];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_INIT_SIZE]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_INIT_WELL = prove
 (`!b (Sl:(A,S)tr_tensor_diagonal_slab) n u (Dx:D->bool) K w Z.
     tr_tensor_diagonal_slab b Sl /\ 0 < b /\ tr_tensor_diagonal_slab_small Sl n u /\ n * 2 EXP u <= 2 EXP w
     ==> tr_tensor_diagonal_grammar_well Dx (tr_tensor_diagonal_grammar_init_kit Sl) K w Z n`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_well] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_INIT_SIZE];
    REWRITE_TAC[tr_tensor_diagonal_grammar_init_kit; tr_tensor_diagonal_kit_knit; tr_tensor_diagonal_knit_heat; LE_0];
    REWRITE_TAC[tr_tensor_diagonal_grammar_init_kit; tr_tensor_diagonal_kit_knit; tr_tensor_diagonal_knit_charge;
                INT_ABS_NUM; INT_POS];
    REWRITE_TAC[tr_tensor_diagonal_grammar_init_kit; tr_tensor_diagonal_kit_knit; tr_tensor_diagonal_knit_charge];
    X_GEN_TAC `h:num` THEN
    REWRITE_TAC[tr_tensor_diagonal_grammar_init_kit; tr_tensor_diagonal_kit_knit;
      tr_tensor_diagonal_knit_heat; tr_tensor_diagonal_knit_R; LE_0;
      SET_RULE `{r:A#S | r IN s} = s`] THEN
    UNDISCH_TAC `tr_tensor_diagonal_slab b (Sl:(A,S)tr_tensor_diagonal_slab)` THEN
    UNDISCH_TAC `tr_tensor_diagonal_slab_small (Sl:(A,S)tr_tensor_diagonal_slab) n u` THEN
    REWRITE_TAC[tr_tensor_diagonal_slab; tr_tensor_diagonal_slab_small; tr_tensor_diagonal_local_rule_small;
                tr_tensor_diagonal_grammar_init_R] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`tr_tensor_diagonal_slab_V (Sl:(A,S)tr_tensor_diagonal_slab)`;
                   `\v. tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_slab_rule (Sl:(A,S)tr_tensor_diagonal_slab) v)`;
                   `n:num`; `2 EXP u`] TR_TENSOR_DIAGONAL_GRAMMAR_CARD_SEMIDIRECT) THEN
    ASM_SMT_TAC[LE_TRANS; LE_EXP]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_INIT_COST = prove
 (`!(Sl:(A,S)tr_tensor_diagonal_slab) m.
     tr_tensor_diagonal_knit_cost
       (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_grammar_init_kit Sl:(A#S,(A#num)#num,D)tr_tensor_diagonal_kit)) m =
     (\d:D. &0)`,
  REWRITE_TAC[tr_tensor_diagonal_knit_cost; tr_tensor_diagonal_grammar_init_kit; tr_tensor_diagonal_kit_knit;
              tr_tensor_diagonal_knit_charge; tr_tensor_diagonal_misum; INT_MUL_RZERO; ISUM_0]);;

let tr_tensor_diagonal_grammar_init_gate = new_definition
 `tr_tensor_diagonal_grammar_init_gate (t:D) = tr_tensor_diagonal_mk_cost_gate {t} (\d. &1) (\d. &0) t`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_INIT_GATE = prove
 (`!t:D. tr_tensor_diagonal_cost_gate (tr_tensor_diagonal_grammar_init_gate t)`,
  REWRITE_TAC[tr_tensor_diagonal_grammar_init_gate; tr_tensor_diagonal_cost_gate; tr_tensor_diagonal_cost_gate_tau;
              tr_tensor_diagonal_cost_gate_D; IN_SING]);;

(* ------------------------------------------------------------------------- *)
(* Accounting across bundles.                                                *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_volume = new_definition
 `tr_tensor_diagonal_grammar_volume (Ix:I->bool) (L:I->(R,M,D)tr_tensor_diagonal_knit) q (c:I->R->num) =
    nsum Ix (\i. tr_tensor_diagonal_knit_mass (L i) q (c i))`;;

let tr_tensor_diagonal_grammar_bill = new_definition
 `tr_tensor_diagonal_grammar_bill (Ix:I->bool) (L:I->(R,M,D)tr_tensor_diagonal_knit) (c:I->R->num) =
    \d. isum Ix (\i. tr_tensor_diagonal_knit_cost (L i) (c i) d)`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_SIZE_LE_VOLUME = prove
 (`!(Ix:I->bool) (L:I->(R,M,D)tr_tensor_diagonal_knit) q x c.
     FINITE Ix /\ 0 < q /\ c IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (L i) (x i))
     ==> nsum Ix (\i. tr_tensor_diagonal_mcard (c i)) <= tr_tensor_diagonal_grammar_volume Ix L q c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_volume] THEN MATCH_MP_TAC NSUM_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_msupp ((c:I->R->num) i))` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CP_CFG; TR_TENSOR_DIAGONAL_GRAMMAR_CFG_MULTISET;
     tr_tensor_diagonal_multiset];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_knit_mass; tr_tensor_diagonal_mnsum; tr_tensor_diagonal_mcard] THEN
  MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:R` THEN DISCH_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `a * 1 <= b ==> a <= b:num`) THEN
  REWRITE_TAC[LE_MULT_LCANCEL; ARITH_RULE `1 <= n <=> ~(n = 0)`; EXP_EQ_0] THEN ASM_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_GRAMMAR_VOLUME_PROJ = prove
 (`!(Ix:I->bool) (U:I->(R,M,D)tr_tensor_diagonal_knit) (L:I->(S,Q,D)tr_tensor_diagonal_knit) pr q x u.
     (!i. i IN Ix ==> tr_tensor_diagonal_knit_proj (U i) (L i) (pr i)) /\
     u IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (U i) (x i))
     ==> tr_tensor_diagonal_grammar_volume Ix L q (\i. tr_tensor_diagonal_knit_proj_cfg (pr i) (u i)) =
         tr_tensor_diagonal_grammar_volume Ix U q u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_volume; tr_tensor_diagonal_knit_proj_cfg] THEN
  MATCH_MP_TAC NSUM_EQ THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_KNIT_PROJ_MASS_MAP;
    TR_TENSOR_DIAGONAL_GRAMMAR_CFG_MULTISET; TR_TENSOR_DIAGONAL_GRAMMAR_CP_CFG]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_BILL_PROJ = prove
 (`!(Ix:I->bool) (U:I->(R,M,D)tr_tensor_diagonal_knit) (L:I->(S,Q,D)tr_tensor_diagonal_knit) pr x u.
     (!i. i IN Ix ==> tr_tensor_diagonal_knit_proj (U i) (L i) (pr i)) /\
     u IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (U i) (x i))
     ==> tr_tensor_diagonal_grammar_bill Ix L (\i. tr_tensor_diagonal_knit_proj_cfg (pr i) (u i)) =
         tr_tensor_diagonal_grammar_bill Ix U u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_bill; tr_tensor_diagonal_knit_proj_cfg; FUN_EQ_THM] THEN
  X_GEN_TAC `d:D` THEN MATCH_MP_TAC ISUM_EQ THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_KNIT_PROJ_COST_MAP;
    TR_TENSOR_DIAGONAL_GRAMMAR_CFG_MULTISET; TR_TENSOR_DIAGONAL_GRAMMAR_CP_CFG]);;

let tr_tensor_diagonal_grammar_budgeted = new_definition
 `tr_tensor_diagonal_grammar_budgeted (Ix:I->bool) (U:I->(R,M,D)tr_tensor_diagonal_kit)
      (G:(D)tr_tensor_diagonal_cost_gate) (x:I->num->bool) (j:int) q N (P:int->bool) <=>
    !c. c IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit (U i)) (x i)) /\
        tr_tensor_diagonal_cost_gate_accept G j
          (tr_tensor_diagonal_grammar_bill Ix (\i. tr_tensor_diagonal_kit_knit (U i)) c)
        ==> tr_tensor_diagonal_grammar_volume Ix (\i. tr_tensor_diagonal_kit_knit (U i)) q c <= N /\
            P (tr_tensor_diagonal_cost_gate_exponent G j
                 (tr_tensor_diagonal_grammar_bill Ix (\i. tr_tensor_diagonal_kit_knit (U i)) c))`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_VOLUME_CONG = prove
 (`!(Ix:I->bool) (L:I->(R,M,D)tr_tensor_diagonal_knit) q c c'.
     (!i. i IN Ix ==> c i = c' i)
     ==> tr_tensor_diagonal_grammar_volume Ix L q c = tr_tensor_diagonal_grammar_volume Ix L q c'`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_volume; NSUM_EQ]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_BILL_CONG = prove
 (`!(Ix:I->bool) (L:I->(R,M,D)tr_tensor_diagonal_knit) c c'.
     (!i. i IN Ix ==> c i = c' i)
     ==> tr_tensor_diagonal_grammar_bill Ix L c = tr_tensor_diagonal_grammar_bill Ix L c'`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_bill; FUN_EQ_THM; ISUM_EQ]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_VOLUME_RESTRICT = prove
 (`!(Ix:I->bool) (L:I->(R,M,D)tr_tensor_diagonal_knit) q c.
     tr_tensor_diagonal_grammar_volume Ix L q (RESTRICTION Ix c) = tr_tensor_diagonal_grammar_volume Ix L q c`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_VOLUME_CONG THEN SIMP_TAC[RESTRICTION]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_BILL_RESTRICT = prove
 (`!(Ix:I->bool) (L:I->(R,M,D)tr_tensor_diagonal_knit) c.
     tr_tensor_diagonal_grammar_bill Ix L (RESTRICTION Ix c) = tr_tensor_diagonal_grammar_bill Ix L c`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_BILL_CONG THEN SIMP_TAC[RESTRICTION]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_BUDGETED_OF_PROJ = prove
 (`!(Ix:I->bool) (U:I->(R,M,D)tr_tensor_diagonal_kit) (L:I->(S,Q,D)tr_tensor_diagonal_kit) pr G x j q N P.
     tr_tensor_diagonal_grammar_budgeted Ix L G x j q N P /\
     (!i. i IN Ix ==> tr_tensor_diagonal_knit_proj (tr_tensor_diagonal_kit_knit (U i))
                        (tr_tensor_diagonal_kit_knit (L i)) (pr i))
     ==> tr_tensor_diagonal_grammar_budgeted Ix U G x j q N P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_budgeted] THEN STRIP_TAC THEN
  X_GEN_TAC `c:I->R->num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `RESTRICTION Ix (\i. tr_tensor_diagonal_knit_proj_cfg ((pr:I->R->S) i) ((c:I->R->num) i))`) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_VOLUME_RESTRICT; TR_TENSOR_DIAGONAL_GRAMMAR_BILL_RESTRICT;
    TR_TENSOR_DIAGONAL_GRAMMAR_VOLUME_PROJ; TR_TENSOR_DIAGONAL_GRAMMAR_BILL_PROJ;
      IN_CARTESIAN_PRODUCT; IN;
    RESTRICTION_IN_EXTENSIONAL; RESTRICTION; TR_TENSOR_DIAGONAL_GPROJ_CFG_MAP]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_BUDGETED_ON_DECK = prove
 (`!(Ix:I->bool) b (L:I->(R,M,D,S)tr_tensor_diagonal_deck) G x j q N P c.
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_deck (b i) (L i)) /\
     tr_tensor_diagonal_grammar_budgeted Ix (\i. tr_tensor_diagonal_deck_full (L i)) G x j q N P /\
     c IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_deck_knit (L i)) (x i)) /\
     tr_tensor_diagonal_cost_gate_accept G j (tr_tensor_diagonal_grammar_bill Ix (\i. tr_tensor_diagonal_deck_knit (L i)) c) /\
     ~(iproduct Ix (\i. tr_tensor_diagonal_deck_weight (L i) (x i) (c i)) = &0)
     ==> tr_tensor_diagonal_grammar_volume Ix (\i. tr_tensor_diagonal_deck_knit (L i)) q c <= N`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `!i. i IN Ix ==> ~(tr_tensor_diagonal_deck_weight ((L:I->(R,M,D,S)tr_tensor_diagonal_deck) i)
                                   ((x:I->num->bool) i) ((c:I->R->num) i) = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[IPRODUCT_EQ_0]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!i. i IN Ix ==> tr_tensor_diagonal_knit_proj
                  (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full ((L:I->(R,M,D,S)tr_tensor_diagonal_deck) i)))
                  (tr_tensor_diagonal_deck_knit (L i)) FST` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DECK_PROJ THEN EXISTS_TAC `(b:I->num) i` THEN ASM_SIMP_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!i. ?u. i IN Ix
            ==> u IN tr_tensor_diagonal_knit_cfg
                       (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full ((L:I->(R,M,D,S)tr_tensor_diagonal_deck) i)))
                       ((x:I->num->bool) i) /\
                tr_tensor_diagonal_knit_proj_cfg FST u = (c:I->R->num) i`
  MP_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DECK_LIFT_WEIGHT];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `u:I->R#S->num`)]) THEN
  (SUBGOAL_THEN
   `RESTRICTION Ix (u:I->R#S->num) IN
    cartesian_product Ix
      (\i. tr_tensor_diagonal_knit_cfg
             (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full ((L:I->(R,M,D,S)tr_tensor_diagonal_deck) i)))
             ((x:I->num->bool) i))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_CARTESIAN_PRODUCT; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `tr_tensor_diagonal_grammar_bill Ix
      (\i. tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full ((L:I->(R,M,D,S)tr_tensor_diagonal_deck) i)))
      (u:I->R#S->num) =
    tr_tensor_diagonal_grammar_bill Ix (\i. tr_tensor_diagonal_deck_knit (L i)) (c:I->R->num) /\
    tr_tensor_diagonal_grammar_volume Ix
      (\i. tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full (L i))) q u =
    tr_tensor_diagonal_grammar_volume Ix (\i. tr_tensor_diagonal_deck_knit (L i)) q c`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Ix:I->bool`;
                   `\i. tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full ((L:I->(R,M,D,S)tr_tensor_diagonal_deck) i))`;
                   `\i. tr_tensor_diagonal_deck_knit ((L:I->(R,M,D,S)tr_tensor_diagonal_deck) i)`; `\i:I. FST:R#S->R`;
                   `q:num`; `x:I->num->bool`; `RESTRICTION Ix (u:I->R#S->num)`] TR_TENSOR_DIAGONAL_GRAMMAR_VOLUME_PROJ) THEN
    MP_TAC(ISPECL [`Ix:I->bool`;
                   `\i. tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full ((L:I->(R,M,D,S)tr_tensor_diagonal_deck) i))`;
                   `\i. tr_tensor_diagonal_deck_knit ((L:I->(R,M,D,S)tr_tensor_diagonal_deck) i)`; `\i:I. FST:R#S->R`;
                   `x:I->num->bool`; `RESTRICTION Ix (u:I->R#S->num)`] TR_TENSOR_DIAGONAL_GRAMMAR_BILL_PROJ) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_VOLUME_RESTRICT;
      TR_TENSOR_DIAGONAL_GRAMMAR_BILL_RESTRICT;
      TR_TENSOR_DIAGONAL_GRAMMAR_BILL_CONG; TR_TENSOR_DIAGONAL_GRAMMAR_VOLUME_CONG; RESTRICTION];
    ALL_TAC]) THEN
  (UNDISCH_TAC `tr_tensor_diagonal_grammar_budgeted Ix (\i. tr_tensor_diagonal_deck_full ((L:I->(R,M,D,S)tr_tensor_diagonal_deck) i))
                 G (x:I->num->bool) j q N P` THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_budgeted] THEN
  DISCH_THEN(MP_TAC o SPEC `RESTRICTION Ix (u:I->R#S->num)`) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_VOLUME_RESTRICT;
    TR_TENSOR_DIAGONAL_GRAMMAR_BILL_RESTRICT]));;

let TR_TENSOR_DIAGONAL_GRAMMAR_CARD_LE_TERMS = prove
 (`!(Ix:I->bool) b. FINITE Ix /\ (!i. i IN Ix ==> 0 < b i) ==> CARD Ix <= nsum Ix b`,
  ASM_SMT_TAC[CARD_EQ_NSUM; NSUM_LE]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_INIT_BUNDLE = prove
 (`!(Ix:I->bool) b (Sl:I->(A,S)tr_tensor_diagonal_slab) n u x j (t:D).
     FINITE Ix /\
     (!i. i IN Ix ==> tr_tensor_diagonal_slab (b i) (Sl i) /\ 0 < b i /\ tr_tensor_diagonal_slab_small (Sl i) n u) /\
     j <= &0
     ==> tr_tensor_diagonal_bundle_value Ix (\i. tr_tensor_diagonal_grammar_init_kit (Sl i))
           (tr_tensor_diagonal_grammar_init_gate t) x j =
         &2 zpow j * real_of_int (iproduct Ix (\i. tr_tensor_diagonal_slab_value (Sl i) (x i)))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
   ASM_REWRITE_TAC[tr_tensor_diagonal_bundle_value; tr_tensor_diagonal_bundle_cost;
     TR_TENSOR_DIAGONAL_GRAMMAR_INIT_COST; ISUM_0; tr_tensor_diagonal_cost_gate_accept;
     tr_tensor_diagonal_cost_gate_exponent; tr_tensor_diagonal_grammar_init_gate;
     tr_tensor_diagonal_cost_gate_slope;
     tr_tensor_diagonal_cost_gate_limit; INT_ADD_LID; INT_MUL_LID; INT_ADD_RID;
     SUM_LMUL] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV) THEN
  (TRANS_TAC EQ_TRANS
    `real_of_int (iproduct (Ix:I->bool)
        (\i. isum (tr_tensor_diagonal_knit_cfg
                    (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_grammar_init_kit ((Sl:I->(A,S)tr_tensor_diagonal_slab) i):(A#S,(A#num)#num,D)tr_tensor_diagonal_kit))
                    ((x:I->num->bool) i))
                  (tr_tensor_diagonal_kit_weight (tr_tensor_diagonal_grammar_init_kit (Sl i):(A#S,(A#num)#num,D)tr_tensor_diagonal_kit))))` THEN
   CONJ_TAC THENL
    [ASM_SMT_TAC[IPRODUCT_EQ; TR_TENSOR_DIAGONAL_GRAMMAR_INIT_VALUE];
     ALL_TAC] THEN
   W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_DIAGONAL_GSOCK_IPRODUCT_ISUM o rand o lhand o snd) THEN
   ANTS_TAC THENL
    [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_KNIT_CFG_FINITE; TR_TENSOR_DIAGONAL_GRAMMAR_INIT_KIT;
       tr_tensor_diagonal_kit];
     DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[int_isum]]));;

let TR_TENSOR_DIAGONAL_GRAMMAR_INIT_BUDGETED = prove
 (`!(Ix:I->bool) b (Sl:I->(A,S)tr_tensor_diagonal_slab) n u x j q N P (t:D).
     FINITE Ix /\
     (!i. i IN Ix ==> tr_tensor_diagonal_slab (b i) (Sl i) /\ 0 < b i /\ tr_tensor_diagonal_slab_small (Sl i) n u) /\
     nsum Ix b * n <= N /\ (!e. P e)
     ==> tr_tensor_diagonal_grammar_budgeted Ix (\i. tr_tensor_diagonal_grammar_init_kit (Sl i))
           (tr_tensor_diagonal_grammar_init_gate t) x j q N P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_budgeted] THEN
  X_GEN_TAC `c:I->A#S->num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS `nsum (Ix:I->bool) b * n` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS `CARD (Ix:I->bool) * n` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM NSUM_CONST; tr_tensor_diagonal_grammar_volume] THEN MATCH_MP_TAC NSUM_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_INIT_MASS THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CP_CFG];
    ASM_SMT_TAC[LE_MULT_RCANCEL; TR_TENSOR_DIAGONAL_GRAMMAR_CARD_LE_TERMS]]);;

(* Count configurations under a volume cap.                                 *)

let TR_TENSOR_DIAGONAL_GRAMMAR_LE_SELF_EXP = prove
 (`!x k. 0 < k ==> x <= x EXP k`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `x = 0` THEN ASM_REWRITE_TAC[LE_0] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN ASM_REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_GRAMMAR_READY_COUNT = prove
 (`!(Ix:I->bool) b rate (L:I->(D,J,M,R,S)tr_tensor_diagonal_grammar_cut_deck) (Dx:D->bool) K w Z n q N x A.
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck (b i) rate K (L i)) /\
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_ready Dx K (L i) w Z n) /\
     0 < q /\ 0 < K /\ 0 < w /\ nsum Ix b <= N /\
     A SUBSET cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit (L i)) (x i)) /\
     (!c. c IN A ==> tr_tensor_diagonal_grammar_volume Ix (\i. tr_tensor_diagonal_grammar_cut_deck_knit (L i)) q c <= N)
     ==> CARD A <= 2 EXP (2 * w * N)`,
  (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cd") (CONJUNCTS_THEN2 (LABEL_TAC "ready")
    STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `!i. i IN Ix ==> tr_tensor_diagonal_knit (b i)
                   (tr_tensor_diagonal_grammar_cut_deck_knit ((L:I->(D,J,M,R,S)tr_tensor_diagonal_grammar_cut_deck) i))`
  (LABEL_TAC "knit") THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck; tr_tensor_diagonal_deck;
     tr_tensor_diagonal_grammar_cut_deck_knit];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN Ix ==> CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit
                   ((L:I->(D,J,M,R,S)tr_tensor_diagonal_grammar_cut_deck) i))) <= 2 EXP w - 2`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_grammar_ready; TR_TENSOR_DIAGONAL_GRAMMAR_LE_SELF_EXP];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `CARD (Ix:I->bool) <= N` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CARD_LE_TERMS; tr_tensor_diagonal_knit];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`Ix:I->bool`;
                  `\i. tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit
                        ((L:I->(D,J,M,R,S)tr_tensor_diagonal_grammar_cut_deck) i))`;
                  `A:(I->R->num)->bool`; `\(y:I->R->num) (i:I). y i`; `2 EXP w - 2`; `N:num`]
          TR_TENSOR_DIAGONAL_GRAMMAR_CARD_SOUPS) THEN
   ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
      [ASM_SMT_TAC[tr_tensor_diagonal_knit];
       ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CFG_MULTISET; TR_TENSOR_DIAGONAL_GRAMMAR_CP_CFG];
       ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_SIZE_LE_VOLUME];
       ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL; FUN_EQ_THM]];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `2 <= 2 EXP w` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN REWRITE_TAC[LE_EXP; ARITH_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
   ASM_SIMP_TAC[SUB_ADD; EXP_EXP] THEN STRIP_TAC THEN
   FIRST_X_ASSUM(fun th -> MP_TAC th THEN MATCH_MP_TAC(ARITH_RULE `b <= c ==> a <= b ==> a <= c:num`)) THEN
   ASM_REWRITE_TAC[LE_EXP; ARITH_EQ; LEFT_ADD_DISTRIB; ARITH_RULE `2 * w * N = w * N + w * N`;
     LE_ADD_LCANCEL; LE_MULT_LCANCEL]));;

(* The final trim to sockets that are actually used.                         *)

let TR_TENSOR_DIAGONAL_GRAMMAR_WELL_TINY_TRIM = prove
 (`!b (Dx:D->bool) (U:(R,M,D)tr_tensor_diagonal_kit) K w Z n width height.
     tr_tensor_diagonal_kit b U /\ tr_tensor_diagonal_grammar_well Dx U K w Z n /\
     (K + 1) * w + 3 <= width /\ Z <= 2 EXP height
     ==> tr_tensor_diagonal_grammar_tiny Dx (tr_tensor_diagonal_kit_trim U) width height`,
  (MAP_EVERY X_GEN_TAC [`b:num`; `Dx:D->bool`; `U:(R,M,D)tr_tensor_diagonal_kit`; `kk:num`; `w:num`; `z:num`;
                       `n:num`; `width:num`; `height:num`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`b:num`; `Dx:D->bool`; `U:(R,M,D)tr_tensor_diagonal_kit`; `kk:num`; `w:num`; `z:num`; `n:num`]
         TR_TENSOR_DIAGONAL_GRAMMAR_WELL_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`b:num`; `U:(R,M,D)tr_tensor_diagonal_kit`] TR_TENSOR_DIAGONAL_KIT_TRIM_FINITE_KEY) THEN
  MP_TAC(ISPECL [`b:num`; `U:(R,M,D)tr_tensor_diagonal_kit`] TR_TENSOR_DIAGONAL_KIT_CARD_TRIM_KEY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_tiny]) THEN
  (REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_kit_trim; tr_tensor_diagonal_kit_knit; tr_tensor_diagonal_knit_R] THEN
    TRANS_TAC LE_TRANS `2 EXP ((kk + 1) * w)` THEN ASM_REWRITE_TAC[LE_EXP; ARITH_EQ] THEN ASM_ARITH_TAC;
    TRANS_TAC LE_TRANS `CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U:(R,M,D)tr_tensor_diagonal_kit))) * 8` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC LE_TRANS `2 EXP ((kk + 1) * w) * 2 EXP 3` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[ARITH_RULE `2 EXP 3 = 8`; LE_MULT_RCANCEL];
      REWRITE_TAC[GSYM EXP_ADD; LE_EXP; ARITH_EQ] THEN ASM_ARITH_TAC];
    ASM_SMT_TAC[tr_tensor_diagonal_kit_trim; tr_tensor_diagonal_kit_knit; tr_tensor_diagonal_knit_R;
      tr_tensor_diagonal_knit_charge; tr_tensor_diagonal_grammar_well; INT_OF_NUM_POW]]));;
