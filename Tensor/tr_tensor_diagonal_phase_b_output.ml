(* ------------------------------------------------------------------------- *)
(* Second cut of the tensor diagonal: the output soup of a compressed stage  *)
(* (rows are the decorated kit records of                                    *)
(* Tensor/tr_tensor_diagonal_phase_b_rows.ml) with charges for the public    *)
(* coordinates (packets posted by anchors), gate acceptance plus one volume  *)
(* coordinate, key uniqueness by root count and per-worker checks; its       *)
(* value is exactly the stage value                                          *)
(* (TR_TENSOR_DIAGONAL_RECUT_STAGE_VALUE_EQ), it is small and fast for       *)
(* phase B, and hence compression implies phase B                            *)
(* (TR_TENSOR_DIAGONAL_RECUT_ASSEMBLY_STEP).                                 *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_phase_b_rows.ml,       *)
(* Tensor/tr_tensor_diagonal_phase_b_slabs.ml,                               *)
(* Tensor/tr_tensor_diagonal_phase_b_profile.ml,                             *)
(* Tensor/tr_tensor_diagonal_jobs.ml and Tensor/tr_tensor_diagonal_soup.ml): *)
(* - Starters A are records over rows R, coordinates C, keys K               *)
(*   (Tensor/tr_tensor_diagonal_phase_b_profile.ml); the stage E is a record *)
(*   of Tensor/tr_tensor_diagonal_phase_b_slabs.ml (kits with records, keys  *)
(*   and statistics in num). Stage functions take s, A, E only where they    *)
(*   use them.                                                               *)
(* - tr_tensor_diagonal_recut_stage_small E (NONE, and SOME d for the gate   *)
(*   dimensions d) and the coordinates                                       *)
(*   tr_tensor_diagonal_recut_stage_coord s A E are sets (sums as INL/INR    *)
(*   images); charges are functions on the HOL sum types, with the case      *)
(*   functions tr_tensor_diagonal_sum_elim and                               *)
(*   tr_tensor_diagonal_option_elim. The output soup                         *)
(*   tr_tensor_diagonal_recut_stage_output s A E is a soup record over the   *)
(*   stage rows, these coordinates and the starter keys; its validity is     *)
(*   TR_TENSOR_DIAGONAL_RECUT_STAGE_OUTPUT.                                  *)
(* - tr_tensor_diagonal_recut_stage_aggregate is the aggregate               *)
(*   (tr_tensor_diagonal_jobs_aggregate) of the stage emissions; profiles    *)
(*   and choices carry their typing hypotheses (profiles of the starter,     *)
(*   members of tr_tensor_diagonal_jobs_choices); distinctness is            *)
(*   tr_tensor_diagonal_jobs_distinct                                        *)
(*   tr_tensor_diagonal_recut_starter_worker.                                *)
(* - The codecs tr_tensor_diagonal_recut_stage_raw_codec, _row_codec,        *)
(*   _worker_codec, _local_codec, _coord_codec are codec triples of          *)
(*   Tensor/tr_tensor_diagonal_dsl.ml (tr_tensor_diagonal_codec_subtype,     *)
(*   tr_tensor_diagonal_codec_sum, tiny codecs on the finite sets).          *)
(* - TR_TENSOR_DIAGONAL_RECUT_ASSEMBLY_STEP states that                      *)
(*   tr_tensor_diagonal_has_compression implies tr_tensor_diagonal_phase_b   *)
(*   (phase B over soups with rows, coordinates and keys in num); no         *)
(*   predicate names the implication. The output soup is moved to num by     *)
(*   TR_TENSOR_DIAGONAL_SOUP_TO_NUM of                                       *)
(*   Tensor/tr_tensor_diagonal_phase_a_speed.ml.                             *)
(* - The lemmas TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_... are internal.          *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 79 of the 83 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_bound.ml";;
needs "Tensor/tr_tensor_diagonal_final.ml";;
needs "Tensor/tr_tensor_diagonal_phase_b_rows.ml";;
needs "Tensor/tr_tensor_diagonal_soup_calculus.ml";;
needs "Tensor/tr_tensor_diagonal_phase_a_speed.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Row statistics.                                                           *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_stage_post = new_definition
 `tr_tensor_diagonal_recut_stage_post s E (r:(K#num#num)#((C+bool option)#int)) =
    if tr_tensor_diagonal_recut_stage_anchor s E (tr_tensor_diagonal_recut_stage_tile r)
    then tr_tensor_diagonal_post_at (FST (tr_tensor_diagonal_recut_stage_packet r))
           (SND (tr_tensor_diagonal_recut_stage_packet r))
    else (\c. &0)`;;

let tr_tensor_diagonal_recut_stage_unit_charge = new_definition
 `tr_tensor_diagonal_recut_stage_unit_charge s E (r:(K#num#num)#((C+bool option)#int)) =
    if tr_tensor_diagonal_recut_stage_anchor s E (tr_tensor_diagonal_recut_stage_tile r) then &1 else
        &0:int`;;

let tr_tensor_diagonal_recut_stage_fee = new_definition
 `tr_tensor_diagonal_recut_stage_fee E (t:num#num) =
    tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E (FST
        t))) (SND t)`;;

let tr_tensor_diagonal_recut_stage_score = new_definition
 `tr_tensor_diagonal_recut_stage_score E (t:num#num) =
    tr_tensor_diagonal_kit_wt (tr_tensor_diagonal_recut_stage_kit E (FST t)) (SND t)`;;

let tr_tensor_diagonal_recut_stage_mix = new_definition
 `tr_tensor_diagonal_recut_stage_mix s E (r:(K#num#num)#((C+bool option)#int)) (d:num) (a:int) =
    tr_tensor_diagonal_recut_stage_fee E (tr_tensor_diagonal_recut_stage_tile r) d +
    a * tr_tensor_diagonal_recut_stage_post s E r tr_tensor_diagonal_recut_starter_hot`;;

let tr_tensor_diagonal_recut_stage_aggregate = new_definition
 `tr_tensor_diagonal_recut_stage_aggregate s E (p:K#num#(num->(C+bool option)#int)->bool) v =
    tr_tensor_diagonal_jobs_aggregate (tr_tensor_diagonal_recut_stage_emit s E) p v`;;

(* ------------------------------------------------------------------------- *)
(* The output soup.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_stage_small = new_definition
 `tr_tensor_diagonal_recut_stage_small E =
    (NONE:num option) INSERT IMAGE SOME (tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_recut_stage_gate
        E))`;;

let tr_tensor_diagonal_recut_stage_coord = new_definition
 `tr_tensor_diagonal_recut_stage_coord s (A:recut_starter) E =
    IMAGE INL (tr_tensor_diagonal_recut_starter_public A) UNION
    IMAGE INR (IMAGE INL (tr_tensor_diagonal_recut_stage_small E) UNION
               IMAGE INR (IMAGE INL (tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A))
                   UNION
                          IMAGE INR (tr_tensor_diagonal_recut_starter_Worker s A CROSS
                                     tr_tensor_diagonal_recut_stage_local s E)))`;;

let tr_tensor_diagonal_recut_stage_tax = new_definition
 `tr_tensor_diagonal_recut_stage_tax s E (r:(K#num#num)#((C+bool option)#int)) (d:num option) =
    tr_tensor_diagonal_option_elim (tr_tensor_diagonal_recut_stage_unit_charge s E r)
      (\a. tr_tensor_diagonal_recut_stage_mix s E r a
             (tr_tensor_diagonal_cost_gate_slope (tr_tensor_diagonal_recut_stage_gate E) a)) d`;;

let tr_tensor_diagonal_recut_stage_offset = new_definition
 `tr_tensor_diagonal_recut_stage_offset s E (d:num option) =
    --(tr_tensor_diagonal_option_elim (&(tr_tensor_diagonal_recut_quota s))
         (tr_tensor_diagonal_cost_gate_limit (tr_tensor_diagonal_recut_stage_gate E)) d)`;;

let tr_tensor_diagonal_recut_stage_per_key = new_definition
 `tr_tensor_diagonal_recut_stage_per_key E (r:(K#num#num)#((C+bool option)#int)) =
    tr_tensor_diagonal_post_at (tr_tensor_diagonal_recut_stage_key r)
      (tr_tensor_diagonal_recut_stage_root E (tr_tensor_diagonal_recut_stage_tile r))`;;

let tr_tensor_diagonal_recut_stage_per_worker = new_definition
 `tr_tensor_diagonal_recut_stage_per_worker s (A:recut_starter) E
      (r:(K#num#num)#((C+bool option)#int)) (u:(K#num)#(((num#num)#(num#num))+num#num#bool)) =
    if FST u = tr_tensor_diagonal_recut_stage_tag r
    then tr_tensor_diagonal_recut_stage_check s A E r (SND u) else &0`;;

let tr_tensor_diagonal_recut_stage_output = new_definition
 `tr_tensor_diagonal_recut_stage_output s (A:recut_starter) E =
    tr_tensor_diagonal_mk_soup
      (tr_tensor_diagonal_recut_stage_row s A E)
      (tr_tensor_diagonal_recut_stage_coord s A E)
      (tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A))
      (\r. tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_recut_stage_post s E r)
             (tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_recut_stage_tax s E r)
                (tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_recut_stage_per_key E r)
                   (tr_tensor_diagonal_recut_stage_per_worker s A E r))))
      (\a b. tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_recut_starter_public_ext s A a b)
               (tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_recut_once s
                   (tr_tensor_diagonal_recut_stage_offset s E) a)
                  (\c. &0)))
      (tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_recut_starter_public_threshold A)
         (tr_tensor_diagonal_sum_elim (\d:num option. F)
            (tr_tensor_diagonal_sum_elim (\k:K. T) (\u:(K#num)#(((num#num)#(num#num))+num#num#bool). F))))
      (\r. tr_tensor_diagonal_recut_stage_mix s E r
             (tr_tensor_diagonal_cost_gate_tau (tr_tensor_diagonal_recut_stage_gate E)) (&1))
      (\r. tr_tensor_diagonal_recut_stage_score E (tr_tensor_diagonal_recut_stage_tile r))
      (tr_tensor_diagonal_recut_volume s * tr_tensor_diagonal_scale_B s 1)
      tr_tensor_diagonal_recut_stage_key`;;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_FINITE_SIGMA = prove
 (`!(Ix:K->bool) (V:K->A->bool).
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (V i)) ==> FINITE (tr_tensor_diagonal_sigma Ix V)`,
  SIMP_TAC[tr_tensor_diagonal_sigma; FINITE_PRODUCT_DEPENDENT]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_OUTPUT = prove
 (`!s (A:recut_starter) E.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E
     ==> tr_tensor_diagonal_soup (tr_tensor_diagonal_recut_stage_output s A E)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "starter") (LABEL_TAC "stage")) THEN
   USE_THEN "starter" (STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_STARTER_SOUP) THEN
   USE_THEN "starter" (STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_JOB_FINITE) THEN
   USE_THEN "stage" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_recut_stage;
       tr_tensor_diagonal_grammar_compression;
     IN_ELIM_THM]) THEN
   SUBGOAL_THEN `!n. n < tr_tensor_diagonal_recut_packet_limit s
                     ==> FINITE (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit
                         (tr_tensor_diagonal_recut_stage_kit E n))) /\
                         FINITE (tr_tensor_diagonal_knit_K (tr_tensor_diagonal_kit_knit
                             (tr_tensor_diagonal_recut_stage_kit E n))) /\
                         (!r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit
                             (tr_tensor_diagonal_recut_stage_kit E n))
                              ==> abs (tr_tensor_diagonal_kit_wt (tr_tensor_diagonal_recut_stage_kit E n) r)
                                  <= &1)`
   (LABEL_TAC "kits") THENL
    [ASM_SMT_TAC[tr_tensor_diagonal_kit; tr_tensor_diagonal_knit; tr_tensor_diagonal_grammar_tiny];
     ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_recut_stage_Tile s E)` ASSUME_TAC THENL
    [ASM_SIMP_TAC[tr_tensor_diagonal_recut_stage_Tile;
       TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_FINITE_SIGMA; FINITE_NUMSEG_LT; IN_ELIM_THM];
     ALL_TAC] THEN
   SUBGOAL_THEN `FINITE (tr_tensor_diagonal_recut_stage_color s E)` ASSUME_TAC THENL
    [ASM_SIMP_TAC[tr_tensor_diagonal_recut_stage_color;
       TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_FINITE_SIGMA; FINITE_NUMSEG_LT; IN_ELIM_THM];
     ALL_TAC] THEN
   ASM_REWRITE_TAC[tr_tensor_diagonal_soup; tr_tensor_diagonal_recut_stage_output;
     tr_tensor_diagonal_soup_Row; tr_tensor_diagonal_soup_Coord; tr_tensor_diagonal_soup_Key;
     tr_tensor_diagonal_soup_weight; tr_tensor_diagonal_soup_key] THEN REPEAT CONJ_TAC THENL
   [(REWRITE_TAC[tr_tensor_diagonal_recut_stage_row] THEN MATCH_MP_TAC FINITE_RESTRICT THEN
   ASM_SIMP_TAC[tr_tensor_diagonal_recut_stage_raw; FINITE_CROSS]);
    (REWRITE_TAC[tr_tensor_diagonal_recut_stage_coord; tr_tensor_diagonal_recut_stage_small;
               tr_tensor_diagonal_recut_stage_local; tr_tensor_diagonal_recut_starter_Worker;
               tr_tensor_diagonal_recut_token; tr_tensor_diagonal_recut_query] THEN
   REPEAT(FIRST [MATCH_MP_TAC FINITE_IMAGE; MATCH_MP_TAC FINITE_CROSS THEN CONJ_TAC;
                 CHANGED_TAC(REWRITE_TAC[FINITE_UNION; FINITE_INSERT]) THEN TRY CONJ_TAC;
                 ASM_REWRITE_TAC[FINITE_NUMSEG_LT; FINITE_BOOL] THEN NO_TAC]));
    (REWRITE_TAC[tr_tensor_diagonal_recut_stage_coord; tr_tensor_diagonal_recut_stage_small;
       GSYM MEMBER_NOT_EMPTY; IN_UNION; IN_IMAGE; IN_INSERT] THEN MESON_TAC[]);
    (REWRITE_TAC[tr_tensor_diagonal_recut_stage_row; tr_tensor_diagonal_recut_stage_raw; IN_ELIM_THM;
               IN_CROSS_FST_SND; tr_tensor_diagonal_recut_stage_Tile;
               TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
               tr_tensor_diagonal_recut_stage_score;
               tr_tensor_diagonal_recut_stage_tile] THEN
   REPEAT STRIP_TAC THEN USE_THEN "kits" (fun th -> ASM_SIMP_TAC[]));
    (SIMP_TAC[tr_tensor_diagonal_recut_stage_row; tr_tensor_diagonal_recut_stage_raw; IN_ELIM_THM;
       IN_CROSS_FST_SND; tr_tensor_diagonal_recut_stage_key])]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_SMALL = prove
 (`!s (A:recut_starter) E.
     tr_tensor_diagonal_soup_small_b s (tr_tensor_diagonal_recut_stage_output s A E)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_small_b; tr_tensor_diagonal_recut_stage_output;
    tr_tensor_diagonal_soup_cap; tr_tensor_diagonal_recut_volume; GSYM MULT_ASSOC;
    GSYM TR_TENSOR_DIAGONAL_SCALE_B_ADD] THEN
  MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_B_MONO THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_recut_index; tr_tensor_diagonal_peak; tr_tensor_diagonal_gap] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Validity at aggregates, localization and the value.                       *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MISUM_MFILTER = prove
 (`!(P:A->bool) m g.
     tr_tensor_diagonal_misum (tr_tensor_diagonal_mfilter P m) g =
     tr_tensor_diagonal_misum m (\r. if P r then g r else &0)`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_SUM_FILTER_POST);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MISUM_LE = prove
 (`!(m:A->num) f g.
     FINITE (tr_tensor_diagonal_msupp m) /\ (!x. x IN tr_tensor_diagonal_msupp m ==> f x <= g x)
     ==> tr_tensor_diagonal_misum m f <= tr_tensor_diagonal_misum m g`,
  ASM_SMT_TAC[tr_tensor_diagonal_misum; ISUM_LE; INT_LE_LMUL]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MISUM_ADD = prove
 (`!(m:A->num) a b.
     FINITE (tr_tensor_diagonal_msupp m)
     ==> tr_tensor_diagonal_misum m (\r. a r + b r) =
         tr_tensor_diagonal_misum m a + tr_tensor_diagonal_misum m b`,
  ASM_SIMP_TAC[tr_tensor_diagonal_misum; INT_ADD_LDISTRIB; ISUM_ADD]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MISUM_LMUL = prove
 (`!(m:A->num) c f.
     tr_tensor_diagonal_misum m (\r. c * f r) = c * tr_tensor_diagonal_misum m f`,
  ASM_SMT_TAC[tr_tensor_diagonal_misum; ISUM_LMUL; ISUM_EQ]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MISUM_ZERO = prove
 (`!(m:A->num). tr_tensor_diagonal_misum m (\r. &0) = &0`,
  REWRITE_TAC[tr_tensor_diagonal_misum; INT_MUL_RZERO; ISUM_0]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MSUPP_NSUM = prove
 (`!(p:J->bool) (h:J->A->num).
     FINITE p /\ (!j. j IN p ==> FINITE (tr_tensor_diagonal_msupp (h j)))
     ==> FINITE (tr_tensor_diagonal_msupp (\r. nsum p (\j. h j r))) /\
         tr_tensor_diagonal_msupp (\r. nsum p (\j. h j r)) SUBSET
         UNIONS (IMAGE (\j. tr_tensor_diagonal_msupp (h j)) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_msupp (\r. nsum p (\j. (h:J->A->num) j r)) SUBSET
                UNIONS (IMAGE (\j. tr_tensor_diagonal_msupp (h j)) p)` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; tr_tensor_diagonal_msupp; IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE] THEN
    ASM_SMT_TAC[NSUM_EQ_0];
    ASM_SMT_TAC[FINITE_SUBSET; FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE]]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MULTISET_NSUM = prove
 (`!(p:J->bool) (h:J->A->num) X.
     FINITE p /\ (!j. j IN p ==> tr_tensor_diagonal_multiset X (h j))
     ==> tr_tensor_diagonal_multiset X (\r. nsum p (\j. h j r))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_multiset] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MSUPP_NSUM) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC SUBSET_TRANS `UNIONS (IMAGE (\j. tr_tensor_diagonal_msupp ((h:J->A->num) j)) p)` THEN
  ASM_SIMP_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MCARD_SUPERSET = prove
 (`!(m:A->num) U. tr_tensor_diagonal_msupp m SUBSET U ==> tr_tensor_diagonal_mcard m = nsum U m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_mcard] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC NSUM_SUPERSET THEN ASM_SIMP_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MCARD_NSUM = prove
 (`!(p:J->bool) (h:J->A->num).
     FINITE p /\ (!j. j IN p ==> FINITE (tr_tensor_diagonal_msupp (h j)))
     ==> tr_tensor_diagonal_mcard (\r. nsum p (\j. h j r)) = nsum p (\j. tr_tensor_diagonal_mcard (h j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MSUPP_NSUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `U = UNIONS (IMAGE (\j. tr_tensor_diagonal_msupp ((h:J->A->num) j)) p)` THEN
  SUBGOAL_THEN `FINITE (U:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MCARD_SUPERSET] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_SWAP o lhand o snd) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `j:J` THEN DISCH_TAC THEN
  REWRITE_TAC[ETA_AX] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC
      TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MCARD_SUPERSET THEN
  EXPAND_TAC "U" THEN REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN ASM_MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_VALID_IFF = prove
 (`!s (A:recut_starter) E x m.
     tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_recut_stage_output s A E) x m <=>
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_recut_stage_row s A E) m /\
     tr_tensor_diagonal_mcard m <= tr_tensor_diagonal_recut_volume s * tr_tensor_diagonal_scale_B s 1 /\
     --(&(tr_tensor_diagonal_scale_D s)) <=
       tr_tensor_diagonal_misum m (\r. tr_tensor_diagonal_recut_stage_mix s E r
                                          (tr_tensor_diagonal_cost_gate_tau
                                            (tr_tensor_diagonal_recut_stage_gate E)) (&1)) /\
     tr_tensor_diagonal_misum m (\r. tr_tensor_diagonal_recut_stage_mix s E r
                                        (tr_tensor_diagonal_cost_gate_tau (tr_tensor_diagonal_recut_stage_gate
                                            E)) (&1)) <= &0 /\
     (!a. a IN tr_tensor_diagonal_recut_starter_public A
          ==> tr_tensor_diagonal_misum m (\r. tr_tensor_diagonal_recut_stage_post s E r a) +
              isum (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_recut_starter_public_ext s A p (x
                  p) a)
              <= (if tr_tensor_diagonal_recut_starter_public_threshold A a then &1 else &0)) /\
     (!d. d IN tr_tensor_diagonal_recut_stage_small E
          ==> tr_tensor_diagonal_misum m (\r. tr_tensor_diagonal_recut_stage_tax s E r d) +
              tr_tensor_diagonal_recut_stage_offset s E d <= &0) /\
     (!k. k IN tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A)
          ==> tr_tensor_diagonal_misum m (\r. tr_tensor_diagonal_recut_stage_per_key E r k) <= &1) /\
     (!u. u IN tr_tensor_diagonal_recut_starter_Worker s A CROSS tr_tensor_diagonal_recut_stage_local s E
          ==> tr_tensor_diagonal_misum m (\r. tr_tensor_diagonal_recut_stage_per_worker s A E r u) <= &0)`,
  (REPEAT GEN_TAC THEN
   REWRITE_TAC[tr_tensor_diagonal_soup_valid; tr_tensor_diagonal_recut_stage_output;
     tr_tensor_diagonal_soup_Row; tr_tensor_diagonal_soup_cap; tr_tensor_diagonal_soup_exponent;
     tr_tensor_diagonal_soup_exp; tr_tensor_diagonal_soup_charges; tr_tensor_diagonal_soup_Coord;
     tr_tensor_diagonal_soup_ext_charge; tr_tensor_diagonal_soup_threshold;
     tr_tensor_diagonal_soup_charge; tr_tensor_diagonal_recut_stage_coord; FORALL_IN_UNION;
     FORALL_IN_IMAGE; tr_tensor_diagonal_sum_elim; TR_TENSOR_DIAGONAL_RECUT_SUM_ONCE; ISUM_0;
     INT_ADD_RID]));;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_TOTAL_WORKER = prove
 (`!s (A:recut_starter) E m (w:K#num) c.
     tr_tensor_diagonal_misum m (\r. tr_tensor_diagonal_recut_stage_per_worker s A E r (w,c)) =
     tr_tensor_diagonal_misum (tr_tensor_diagonal_jobs_fiber tr_tensor_diagonal_recut_stage_tag m w)
       (\r. tr_tensor_diagonal_recut_stage_check s A E r c)`,
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_per_worker; tr_tensor_diagonal_jobs_fiber;
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MISUM_MFILTER; EQ_SYM_EQ]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_ROOTS_FIBER = prove
 (`!E (m:(K#num#num)#((C+bool option)#int)->num) (w:K#num).
     FINITE (tr_tensor_diagonal_msupp m)
     ==> tr_tensor_diagonal_recut_stage_roots E (tr_tensor_diagonal_jobs_fiber
         tr_tensor_diagonal_recut_stage_tag m w) <=
         tr_tensor_diagonal_misum m (\r. tr_tensor_diagonal_recut_stage_per_key E r (FST w))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_roots; tr_tensor_diagonal_jobs_fiber;
              TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MISUM_MFILTER; tr_tensor_diagonal_recut_stage_per_key;
              TR_TENSOR_DIAGONAL_POST_AT_APPLY] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MISUM_LE; tr_tensor_diagonal_recut_stage_tag;
    tr_tensor_diagonal_recut_stage_key; TR_TENSOR_DIAGONAL_RECUT_STAGE_ROOT_NONNEG]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_LOCALIZE = prove
 (`!s (A:recut_starter) E x m w.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_recut_stage_output s A E) x m /\
     w IN tr_tensor_diagonal_recut_starter_Worker s A /\
     ~(tr_tensor_diagonal_jobs_fiber tr_tensor_diagonal_recut_stage_tag m w = tr_tensor_diagonal_mempty)
     ==> ?j. j IN tr_tensor_diagonal_recut_starter_job s A /\ tr_tensor_diagonal_recut_starter_worker j = w /\
             ?v. v IN tr_tensor_diagonal_recut_stage_state s A E j /\
                 tr_tensor_diagonal_recut_stage_emit s E j v =
                 tr_tensor_diagonal_jobs_fiber tr_tensor_diagonal_recut_stage_tag m w`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_VALID_IFF] THEN STRIP_TAC THEN
   MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_STAGE_DECODE THEN ASM_REWRITE_TAC[] THEN
   REPEAT CONJ_TAC THENL
    [ASM_SMT_TAC[tr_tensor_diagonal_jobs_fiber; TR_TENSOR_DIAGONAL_LOOM_MFILTER_MULTISET];
     SIMP_TAC[TR_TENSOR_DIAGONAL_JOBS_MEM_FIBER];
     ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_ROOTS_FIBER;
       tr_tensor_diagonal_recut_starter_Worker; IN_CROSS_FST_SND; tr_tensor_diagonal_multiset];
     REWRITE_TAC[tr_tensor_diagonal_recut_stage_good; tr_tensor_diagonal_jobs_total] THEN
     X_GEN_TAC `c:((num#num)#(num#num))+num#num#bool` THEN DISCH_TAC THEN
     ASM_SIMP_TAC[GSYM TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_TOTAL_WORKER; IN_CROSS]]));;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_STATE_FINITE = prove
 (`!s (A:recut_starter) E j t.
     t IN tr_tensor_diagonal_recut_stage_state s A E j ==> FINITE (tr_tensor_diagonal_msupp t)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_recut_stage_state; tr_tensor_diagonal_knit_cfg; IN_ELIM_THM;
    tr_tensor_diagonal_knit_valid; tr_tensor_diagonal_multiset]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_EMIT_FINITE = prove
 (`!s (A:recut_starter) E j t.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     j IN tr_tensor_diagonal_recut_starter_job s A /\ t IN tr_tensor_diagonal_recut_stage_state s A E j
     ==> FINITE (tr_tensor_diagonal_msupp (tr_tensor_diagonal_recut_stage_emit s E j t))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_STAGE_EMIT_ROW; tr_tensor_diagonal_multiset]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_POST_JOB = prove
 (`!s (A:recut_starter) E j t a.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     j IN tr_tensor_diagonal_recut_starter_job s A /\ t IN tr_tensor_diagonal_recut_stage_state s A E j
     ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_recut_stage_emit s E j t)
           (\r. tr_tensor_diagonal_recut_stage_post s E r a) =
         tr_tensor_diagonal_recut_starter_summary j a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o C AP_THM `a:C+bool option` o
    MATCH_MP (ISPECL [`s:tr_tensor_diagonal_scale`; `A:recut_starter`;
                      `E:tr_tensor_diagonal_recut_stage`; `j:K#num#(num->(C+bool option)#int)`; `t:num->num`;
                      `\pk:(C+bool option)#int. tr_tensor_diagonal_post_at (FST pk) (SND pk)`]
                     TR_TENSOR_DIAGONAL_RECUT_STAGE_ANCHOR_SUM)) THEN
  REWRITE_TAC[tr_tensor_diagonal_jobs_total; tr_tensor_diagonal_recut_stage_post] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_recut_starter_summary; tr_tensor_diagonal_recut_sparse_summary;
    tr_tensor_diagonal_recut_capsule_slots; tr_tensor_diagonal_recut_capsule_length]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_UNIT_JOB = prove
 (`!s (A:recut_starter) E j t.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     j IN tr_tensor_diagonal_recut_starter_job s A /\ t IN tr_tensor_diagonal_recut_stage_state s A E j
     ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_recut_stage_emit s E j t)
           (tr_tensor_diagonal_recut_stage_unit_charge s E) =
         &(tr_tensor_diagonal_recut_capsule_length j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o C AP_THM `T` o
    MATCH_MP (ISPECL [`s:tr_tensor_diagonal_scale`; `A:recut_starter`;
                      `E:tr_tensor_diagonal_recut_stage`; `j:K#num#(num->(C+bool option)#int)`; `t:num->num`;
                      `\pk:(C+bool option)#int. \d:bool. &1:int`]
                     TR_TENSOR_DIAGONAL_RECUT_STAGE_ANCHOR_SUM)) THEN
  REWRITE_TAC[tr_tensor_diagonal_jobs_total; COND_RATOR] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV) [GSYM ETA_AX] THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_unit_charge] THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[tr_tensor_diagonal_recut_capsule_slots; tr_tensor_diagonal_recut_capsule_length;
    ISUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; INT_MUL_RID]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_FEE_JOB = prove
 (`!s (A:recut_starter) E j t d.
     t IN tr_tensor_diagonal_recut_stage_state s A E j
     ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_recut_stage_emit s E j t)
           (\r. tr_tensor_diagonal_recut_stage_fee E (tr_tensor_diagonal_recut_stage_tile r) d) =
         tr_tensor_diagonal_knit_cost
           (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E
               (tr_tensor_diagonal_recut_capsule_index j)))
           t d`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_STATE_FINITE; tr_tensor_diagonal_recut_stage_emit;
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MISUM_MMAP; tr_tensor_diagonal_knit_cost;
    tr_tensor_diagonal_recut_stage_decorate; tr_tensor_diagonal_recut_stage_tile;
    tr_tensor_diagonal_recut_stage_fee]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_KEY_JOB = prove
 (`!s (A:recut_starter) E j t k.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     j IN tr_tensor_diagonal_recut_starter_job s A /\ t IN tr_tensor_diagonal_recut_stage_state s A E j
     ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_recut_stage_emit s E j t)
           (\r. tr_tensor_diagonal_recut_stage_per_key E r k) =
         if k = tr_tensor_diagonal_recut_capsule_key j then &1 else &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `tr_tensor_diagonal_misum (tr_tensor_diagonal_recut_stage_emit s E (j:K#num#(num->(C+bool option)#int)) t)
      (\r. if k = tr_tensor_diagonal_recut_capsule_key j
           then tr_tensor_diagonal_recut_stage_root E (tr_tensor_diagonal_recut_stage_tile r) else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SIMULATE_MISUM_EQ THEN
    ASM_SMT_TAC[tr_tensor_diagonal_recut_stage_per_key; TR_TENSOR_DIAGONAL_POST_AT_APPLY;
      TR_TENSOR_DIAGONAL_RECUT_STAGE_EMIT_TAGGED; tr_tensor_diagonal_recut_stage_tag;
      tr_tensor_diagonal_recut_starter_worker; tr_tensor_diagonal_recut_stage_key];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MISUM_ZERO; tr_tensor_diagonal_recut_stage_roots;
      TR_TENSOR_DIAGONAL_RECUT_STAGE_ROOTS_EMIT]]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MISUM_MEMPTY = prove
 (`!f:A->int. tr_tensor_diagonal_misum tr_tensor_diagonal_mempty f = &0`,
  REWRITE_TAC[tr_tensor_diagonal_misum; tr_tensor_diagonal_mempty; INT_MUL_LZERO; ISUM_0]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_STATE_FINITE_SET = prove
 (`!s (A:recut_starter) E j.
     tr_tensor_diagonal_recut_stage s A E /\ j IN tr_tensor_diagonal_recut_starter_job s A
     ==> FINITE (tr_tensor_diagonal_recut_stage_state s A E j)`,
  ASM_SMT_TAC[tr_tensor_diagonal_recut_stage_state; TR_TENSOR_DIAGONAL_KNIT_CFG_FINITE;
    TR_TENSOR_DIAGONAL_RECUT_ROWS_KIT; TR_TENSOR_DIAGONAL_RECUT_SLABS_JOB_INDEX]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_ROW_TAG = prove
 (`!s (A:recut_starter) E r.
     r IN tr_tensor_diagonal_recut_stage_row s A E
     ==> tr_tensor_diagonal_recut_stage_tag r IN tr_tensor_diagonal_recut_starter_Worker s A`,
  ASM_SIMP_TAC[tr_tensor_diagonal_recut_stage_row; tr_tensor_diagonal_recut_stage_raw; IN_ELIM_THM;
    tr_tensor_diagonal_recut_starter_Worker; tr_tensor_diagonal_recut_stage_Tile; IN_CROSS_FST_SND;
    TR_TENSOR_DIAGONAL_MAP_IN_SIGMA; tr_tensor_diagonal_recut_stage_tag]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_FACTS = prove
 (`!s (A:recut_starter) E p v.
     p IN tr_tensor_diagonal_recut_starter_profile s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_stage_state s A E) p
     ==> FINITE p /\ p SUBSET tr_tensor_diagonal_recut_starter_job s A /\
         (!j. j IN p ==> j IN tr_tensor_diagonal_recut_starter_job s A /\
                         v j IN tr_tensor_diagonal_recut_stage_state s A E j)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_recut_starter_profile; tr_tensor_diagonal_jobs_choices;
    IN_ELIM_THM; IN_CARTESIAN_PRODUCT; SUBSET]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_MISUM = prove
 (`!s (A:recut_starter) E p v f.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     p IN tr_tensor_diagonal_recut_starter_profile s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_stage_state s A E) p
     ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_recut_stage_aggregate s E p v) f =
         isum p (\j. tr_tensor_diagonal_misum (tr_tensor_diagonal_recut_stage_emit s E j (v j)) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_recut_stage_aggregate;
    tr_tensor_diagonal_jobs_aggregate] THEN
  MP_TAC(ISPECL [`p:K#num#(num->(C+bool option)#int)->bool`;
                 `\j. tr_tensor_diagonal_recut_stage_emit s E (j:K#num#(num->(C+bool option)#int))
                        ((v:K#num#(num->(C+bool option)#int)->num->num) j)`;
                 `f:(K#num#num)#((C+bool option)#int)->int`] TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_MISUM_NSUM)
                     THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_EMIT_FINITE;
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_FACTS]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_ROW = prove
 (`!s (A:recut_starter) E p v.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     p IN tr_tensor_diagonal_recut_starter_profile s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_stage_state s A E) p
     ==> tr_tensor_diagonal_multiset (tr_tensor_diagonal_recut_stage_row s A E)
           (tr_tensor_diagonal_recut_stage_aggregate s E p v)`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_FACTS;
    tr_tensor_diagonal_recut_stage_aggregate; tr_tensor_diagonal_jobs_aggregate;
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MULTISET_NSUM; ETA_AX;
    TR_TENSOR_DIAGONAL_RECUT_STAGE_EMIT_ROW]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_FINITE = prove
 (`!s (A:recut_starter) E p v.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     p IN tr_tensor_diagonal_recut_starter_profile s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_stage_state s A E) p
     ==> FINITE (tr_tensor_diagonal_msupp (tr_tensor_diagonal_recut_stage_aggregate s E p v))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_ROW; tr_tensor_diagonal_multiset]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_CARD = prove
 (`!s (A:recut_starter) E p v.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     p IN tr_tensor_diagonal_recut_starter_profile s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_stage_state s A E) p
     ==> tr_tensor_diagonal_mcard (tr_tensor_diagonal_recut_stage_aggregate s E p v) =
         nsum p (\j. tr_tensor_diagonal_mcard ((v:K#num#(num->(C+bool option)#int)->num->num) j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_recut_stage_aggregate;
    tr_tensor_diagonal_jobs_aggregate] THEN
  MP_TAC(ISPECL [`p:K#num#(num->(C+bool option)#int)->bool`;
                 `\j. tr_tensor_diagonal_recut_stage_emit s E (j:K#num#(num->(C+bool option)#int))
                        ((v:K#num#(num->(C+bool option)#int)->num->num) j)`]
                            TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MCARD_NSUM) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_EMIT_FINITE; NSUM_EQ;
    tr_tensor_diagonal_recut_stage_emit; TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MCARD_MMAP;
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_STATE_FINITE; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_FACTS]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_POST = prove
 (`!s (A:recut_starter) E p v a.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     p IN tr_tensor_diagonal_recut_starter_profile s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_stage_state s A E) p
     ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_recut_stage_aggregate s E p v)
           (\r. tr_tensor_diagonal_recut_stage_post s E r a) =
         tr_tensor_diagonal_recut_starter_net p a`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_MISUM;
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_FACTS; tr_tensor_diagonal_recut_starter_net; ISUM_EQ;
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_POST_JOB]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_UNIT = prove
 (`!s (A:recut_starter) E p v.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     p IN tr_tensor_diagonal_recut_starter_profile s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_stage_state s A E) p
     ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_recut_stage_aggregate s E p v)
           (tr_tensor_diagonal_recut_stage_unit_charge s E) =
         &(tr_tensor_diagonal_recut_capsule_volume p)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_MISUM;
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_FACTS; tr_tensor_diagonal_recut_capsule_volume;
    REAL_OF_NUM_ISUM; ISUM_EQ; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_UNIT_JOB]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_FEE = prove
 (`!s (A:recut_starter) E p v d.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     p IN tr_tensor_diagonal_recut_starter_profile s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_stage_state s A E) p
     ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_recut_stage_aggregate s E p v)
           (\r. tr_tensor_diagonal_recut_stage_fee E (tr_tensor_diagonal_recut_stage_tile r) d) =
         tr_tensor_diagonal_recut_stage_cost E p v d`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_MISUM;
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_FACTS; tr_tensor_diagonal_recut_stage_cost;
    tr_tensor_diagonal_bundle_cost; ISUM_EQ; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_FEE_JOB]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_MIX = prove
 (`!s (A:recut_starter) E p v d a.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     p IN tr_tensor_diagonal_recut_starter_profile s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_stage_state s A E) p
     ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_recut_stage_aggregate s E p v)
           (\r. tr_tensor_diagonal_recut_stage_mix s E r d a) =
         tr_tensor_diagonal_recut_stage_cost E p v d + a * tr_tensor_diagonal_recut_starter_temperature p`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_FINITE; tr_tensor_diagonal_recut_stage_mix;
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MISUM_ADD; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MISUM_LMUL;
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_FEE; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_POST;
    tr_tensor_diagonal_recut_starter_temperature]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_EXP = prove
 (`!s (A:recut_starter) E p v.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     p IN tr_tensor_diagonal_recut_starter_profile s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_stage_state s A E) p
     ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_recut_stage_aggregate s E p v)
           (\r. tr_tensor_diagonal_recut_stage_mix s E r
                  (tr_tensor_diagonal_cost_gate_tau (tr_tensor_diagonal_recut_stage_gate E)) (&1)) =
         tr_tensor_diagonal_recut_stage_exponent E p v`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_MIX; tr_tensor_diagonal_recut_stage_exponent;
    tr_tensor_diagonal_cost_gate_exponent]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_KEY = prove
 (`!s (A:recut_starter) E p v k.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     p IN tr_tensor_diagonal_recut_starter_profile s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_stage_state s A E) p
     ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_recut_stage_aggregate s E p v)
           (\r. tr_tensor_diagonal_recut_stage_per_key E r k) =
         &(CARD {j | j IN p /\ k = tr_tensor_diagonal_recut_capsule_key j})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_MISUM] THEN
      MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `isum p (\j:K#num#(num->(C+bool option)#int). if k = tr_tensor_diagonal_recut_capsule_key
      j then &1 else &0)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ISUM_EQ; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_KEY_JOB];
    ASM_SIMP_TAC[GSYM ISUM_RESTRICT_SET; ISUM_CONST; FINITE_RESTRICT; INT_MUL_RID]]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_KEY_CHECKS = prove
 (`!s (A:recut_starter) E p v.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     p IN tr_tensor_diagonal_recut_starter_profile s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_stage_state s A E) p
     ==> ((!k. k IN tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A)
               ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_recut_stage_aggregate s E p v)
                     (\r. tr_tensor_diagonal_recut_stage_per_key E r k) <= &1) <=>
          tr_tensor_diagonal_jobs_distinct tr_tensor_diagonal_recut_capsule_key p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_KEY; INT_OF_NUM_LE]
      THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_jobs_distinct] THEN EQ_TAC THENL
   [DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `tr_tensor_diagonal_recut_capsule_key (i:K#num#(num->(C+bool option)#int))`)
        THEN
    ANTS_TAC THENL [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_JOB_KEY]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN REWRITE_TAC[NOT_LE] THEN
    TRANS_TAC LTE_TRANS `CARD {i:K#num#(num->(C+bool option)#int), j}` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN ARITH_TAC;
      MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      ASM_SMT_TAC[]];
    DISCH_TAC THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
    ASM_CASES_TAC `?j:K#num#(num->(C+bool option)#int). j IN p /\ k = tr_tensor_diagonal_recut_capsule_key j`
        THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `j0:K#num#(num->(C+bool option)#int)` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `{j:K#num#(num->(C+bool option)#int) | j IN p /\ k = tr_tensor_diagonal_recut_capsule_key
          j} = {j0}` SUBST1_TAC THENL
       [ASM_SMT_TAC[];
        REWRITE_TAC[CARD_SING; LE_REFL]];
      SUBGOAL_THEN `{j:K#num#(num->(C+bool option)#int) | j IN p /\ k = tr_tensor_diagonal_recut_capsule_key
          j} = {}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
        REWRITE_TAC[CARD_CLAUSES] THEN ARITH_TAC]]]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_TAX_CHECKS = prove
 (`!s (A:recut_starter) E p v.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     p IN tr_tensor_diagonal_recut_starter_profile s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_stage_state s A E) p
     ==> ((!d. d IN tr_tensor_diagonal_recut_stage_small E
               ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_recut_stage_aggregate s E p v)
                     (\r. tr_tensor_diagonal_recut_stage_tax s E r d) +
                   tr_tensor_diagonal_recut_stage_offset s E d <= &0) <=>
          tr_tensor_diagonal_recut_capsule_volume p <= tr_tensor_diagonal_recut_quota s /\
          tr_tensor_diagonal_recut_stage_accept E p v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_recut_stage_small; FORALL_IN_INSERT; FORALL_IN_IMAGE;
    tr_tensor_diagonal_recut_stage_tax; tr_tensor_diagonal_recut_stage_offset;
    tr_tensor_diagonal_option_elim; ETA_AX; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_UNIT;
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_MIX; tr_tensor_diagonal_recut_stage_accept;
    tr_tensor_diagonal_cost_gate_accept; INT_ARITH `x + --y <= &0 <=> x <= y:int`; INT_OF_NUM_LE]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_WORKER_CHECKS = prove
 (`!s (A:recut_starter) E p v.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     p IN tr_tensor_diagonal_recut_starter_profile s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_stage_state s A E) p /\
     tr_tensor_diagonal_jobs_distinct tr_tensor_diagonal_recut_starter_worker p
     ==> !u. u IN tr_tensor_diagonal_recut_starter_Worker s A CROSS tr_tensor_diagonal_recut_stage_local s E
             ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_recut_stage_aggregate s E p v)
                   (\r. tr_tensor_diagonal_recut_stage_per_worker s A E r u) <= &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_FACTS)
    THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_STAGE_FAITHFUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[FORALL_PAIR_THM] THEN REWRITE_TAC[IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`w:K#num`; `c:((num#num)#(num#num))+num#num#bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_TOTAL_WORKER; tr_tensor_diagonal_recut_stage_aggregate] THEN
  ASM_CASES_TAC `?j:K#num#(num->(C+bool option)#int). j IN p /\ tr_tensor_diagonal_recut_starter_worker j = w`
      THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `j:K#num#(num->(C+bool option)#int)` (CONJUNCTS_THEN2 ASSUME_TAC
       (SUBST_ALL_TAC o SYM))) THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_READ] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_STAGE_GOOD_EMIT; tr_tensor_diagonal_recut_stage_good;
      tr_tensor_diagonal_jobs_total];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_READ_MISS;
      TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_MISUM_MEMPTY]]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_LOCALIZE_ALL = prove
 (`!s (A:recut_starter) E x m w.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_recut_stage_output s A E) x m /\
     ~(tr_tensor_diagonal_jobs_fiber tr_tensor_diagonal_recut_stage_tag m w = tr_tensor_diagonal_mempty)
     ==> ?j v. j IN tr_tensor_diagonal_recut_starter_job s A /\ v IN tr_tensor_diagonal_recut_stage_state s A
         E j /\
               tr_tensor_diagonal_recut_starter_worker j = w /\
               tr_tensor_diagonal_recut_stage_emit s E j v =
               tr_tensor_diagonal_jobs_fiber tr_tensor_diagonal_recut_stage_tag m w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:K#num) IN tr_tensor_diagonal_recut_starter_Worker s (A:recut_starter)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `~(tr_tensor_diagonal_jobs_fiber tr_tensor_diagonal_recut_stage_tag
                    (m:(K#num#num)#((C+bool option)#int)->num) (w:K#num) = tr_tensor_diagonal_mempty)` THEN
    REWRITE_TAC[tr_tensor_diagonal_jobs_fiber; tr_tensor_diagonal_mfilter; tr_tensor_diagonal_mempty;
                FUN_EQ_THM; NOT_FORALL_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:(K#num#num)#((C+bool option)#int)` MP_TAC) THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_ROW_TAG THEN EXISTS_TAC `E:tr_tensor_diagonal_recut_stage`
        THEN
    UNDISCH_TAC `tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_recut_stage_output s
                   (A:recut_starter) E) x m` THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_VALID_IFF; tr_tensor_diagonal_multiset; SUBSET;
      tr_tensor_diagonal_msupp; IN_ELIM_THM];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_STAGE_LOCALIZE]]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_AGGREGATE_VALID = prove
 (`!s (A:recut_starter) E x p v.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     p IN tr_tensor_diagonal_recut_starter_profile s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_stage_state s A E) p /\
     tr_tensor_diagonal_jobs_distinct tr_tensor_diagonal_recut_starter_worker p
     ==> (tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_recut_stage_output s A E) x
            (tr_tensor_diagonal_recut_stage_aggregate s E p v) <=>
          tr_tensor_diagonal_recut_starter_allowed s A x p /\ tr_tensor_diagonal_recut_stage_accept E p v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_VALID_IFF;
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_ROW; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_CARD;
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_EXP; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_POST;
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_TAX_CHECKS; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_KEY_CHECKS;
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_WORKER_CHECKS] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_STAGE_BOUNDS; tr_tensor_diagonal_recut_starter_allowed;
    tr_tensor_diagonal_recut_starter_admits; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_FACTS]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_AGGREGATE_TERM = prove
 (`!s (A:recut_starter) E p v.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     p IN tr_tensor_diagonal_recut_starter_profile s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_stage_state s A E) p
     ==> tr_tensor_diagonal_soup_term (tr_tensor_diagonal_recut_stage_output s A E)
           (tr_tensor_diagonal_recut_stage_aggregate s E p v) =
         tr_tensor_diagonal_recut_stage_term E p v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_FACTS)
    THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_term; tr_tensor_diagonal_recut_stage_term] THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_soup_exponent (tr_tensor_diagonal_recut_stage_output s
       (A:recut_starter) E)
      (tr_tensor_diagonal_recut_stage_aggregate s E p (v:K#num#(num->(C+bool option)#int)->num->num)) =
    tr_tensor_diagonal_recut_stage_exponent E p v`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_soup_exponent; tr_tensor_diagonal_recut_stage_output;
     tr_tensor_diagonal_soup_exp; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_AGG_EXP];
    AP_TERM_TAC THEN AP_TERM_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_aggregate; tr_tensor_diagonal_jobs_aggregate] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_recut_stage_output s (A:recut_starter) E`;
                 `p:K#num#(num->(C+bool option)#int)->bool`;
                 `\j. tr_tensor_diagonal_recut_stage_emit s E (j:K#num#(num->(C+bool option)#int))
                     ((v:K#num#(num->(C+bool option)#int)->num->num) j)`]
                TR_TENSOR_DIAGONAL_RECUT_STARTER_WEIGHTS_SUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_recut_stage_output; tr_tensor_diagonal_soup_Row] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_STAGE_EMIT_ROW THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC IPRODUCT_EQ THEN X_GEN_TAC `j:K#num#(num->(C+bool option)#int)` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_msupp ((v:K#num#(num->(C+bool option)#int)->num->num) j))`
      ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_STATE_FINITE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_soup_weights; tr_tensor_diagonal_recut_stage_emit;
    tr_tensor_diagonal_kit_weight; TR_TENSOR_DIAGONAL_PHASE_A_SPEED_MIPRODUCT_MMAP;
    tr_tensor_diagonal_recut_stage_output; tr_tensor_diagonal_soup_weight;
    tr_tensor_diagonal_recut_stage_score; tr_tensor_diagonal_recut_stage_decorate;
    tr_tensor_diagonal_recut_stage_tile; ETA_AX]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_VALUE_EQ = prove
 (`!s (A:recut_starter) E x.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E
     ==> tr_tensor_diagonal_soup_val s (tr_tensor_diagonal_recut_stage_output s A E) x =
         tr_tensor_diagonal_recut_stage_value s A E x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_val; tr_tensor_diagonal_soup_config;
      tr_tensor_diagonal_recut_stage_value] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_JOB_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_recut_starter_job s (A:recut_starter)`;
                 `tr_tensor_diagonal_recut_stage_state s (A:recut_starter) E`;
                 `tr_tensor_diagonal_recut_starter_worker:K#num#(num->(C+bool option)#int)->K#num`;
                 `tr_tensor_diagonal_recut_stage_tag:(K#num#num)#((C+bool option)#int)->K#num`;
                 `tr_tensor_diagonal_recut_stage_emit s E:K#num#(num->(C+bool
                     option)#int)->(num->num)->(K#num#num)#((C+bool option)#int)->num`;
                 `tr_tensor_diagonal_soup_term (tr_tensor_diagonal_recut_stage_output s
                     (A:recut_starter) E)`;
                 `tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_recut_stage_output s
                     (A:recut_starter) E) x`;
                 `tr_tensor_diagonal_recut_starter_allowed s (A:recut_starter) x`;
                 `tr_tensor_diagonal_recut_stage_accept E:(K#num#(num->(C+bool
                     option)#int)->bool)->(K#num#(num->(C+bool option)#int)->num->num)->bool`]
                TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_TALLY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STAGE_FAITHFUL] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_STATE_FINITE_SET];
      SIMP_TAC[tr_tensor_diagonal_recut_starter_allowed];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_LOCALIZE_ALL];
      ASM_SMT_TAC[tr_tensor_diagonal_recut_starter_allowed; tr_tensor_diagonal_jobs_distinct;
        tr_tensor_diagonal_recut_starter_worker];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM tr_tensor_diagonal_recut_stage_aggregate;
        TR_TENSOR_DIAGONAL_RECUT_STAGE_AGGREGATE_VALID; tr_tensor_diagonal_recut_starter_profile;
        IN_ELIM_THM; FINITE_SUBSET]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `p:K#num#(num->(C+bool option)#int)->bool` THEN REWRITE_TAC[IN_ELIM_THM]
      THEN DISCH_TAC THEN
  SUBGOAL_THEN `p IN tr_tensor_diagonal_recut_starter_profile s (A:recut_starter)` ASSUME_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_recut_starter_allowed s (A:recut_starter) x p`
       THEN
    SIMP_TAC[tr_tensor_diagonal_recut_starter_allowed; tr_tensor_diagonal_recut_starter_profile; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_STAGE_BUNDLE_EQ; SUM_EQ;
    tr_tensor_diagonal_recut_stage_aggregate; TR_TENSOR_DIAGONAL_RECUT_STAGE_AGGREGATE_TERM]);;

(* ------------------------------------------------------------------------- *)
(* Output complexity.                                                        *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_stage_raw_codec = new_definition
 `tr_tensor_diagonal_recut_stage_raw_codec s (A:recut_starter) E =
    tr_tensor_diagonal_codec_prod
      (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec A)
         (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_recut_stage_Tile s E)))
      (tr_tensor_diagonal_recut_starter_packet_codec s A)`;;

let tr_tensor_diagonal_recut_stage_row_codec = new_definition
 `tr_tensor_diagonal_recut_stage_row_codec s (A:recut_starter) E =
    tr_tensor_diagonal_codec_subtype (tr_tensor_diagonal_recut_stage_raw_codec s A E)
      (tr_tensor_diagonal_recut_stage_allowed s E)`;;

let tr_tensor_diagonal_recut_stage_worker_codec = new_definition
 `tr_tensor_diagonal_recut_stage_worker_codec s (A:recut_starter) =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec A)
      (tr_tensor_diagonal_codec_tiny {n:num | n < tr_tensor_diagonal_recut_packet_limit s})`;;

let tr_tensor_diagonal_recut_stage_local_codec = new_definition
 `tr_tensor_diagonal_recut_stage_local_codec s E =
    tr_tensor_diagonal_codec_sum
      (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_recut_stage_color s
          E))
         (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_recut_stage_color s E)))
      (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_tiny {n:num | n <
          tr_tensor_diagonal_recut_packet_limit s})
         (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_recut_query s)))`;;

let tr_tensor_diagonal_recut_stage_coord_codec = new_definition
 `tr_tensor_diagonal_recut_stage_coord_codec s (A:recut_starter) E =
    tr_tensor_diagonal_codec_sum (tr_tensor_diagonal_recut_starter_public_codec A)
      (tr_tensor_diagonal_codec_sum (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_recut_stage_small E))
         (tr_tensor_diagonal_codec_sum (tr_tensor_diagonal_recut_starter_key_codec A)
            (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_stage_worker_codec s A)
               (tr_tensor_diagonal_recut_stage_local_codec s E))))`;;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_DOM_TINY = prove
 (`!X:A->bool. tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_tiny X) = X`,
  REWRITE_TAC[tr_tensor_diagonal_codec_tiny; tr_tensor_diagonal_codec_restrict;
      TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_DOM_SUBTYPE = prove
 (`!(c:diagonal_codec) p.
     tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_subtype c p) =
     {x | x IN tr_tensor_diagonal_codec_dom c /\ p x}`,
  REWRITE_TAC[tr_tensor_diagonal_codec_subtype; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_STAGE_FINITE = prove
 (`!s (A:recut_starter) E.
     tr_tensor_diagonal_recut_stage s A E
     ==> FINITE (tr_tensor_diagonal_recut_stage_Tile s E) /\ FINITE (tr_tensor_diagonal_recut_stage_color s E)
         /\
         FINITE (tr_tensor_diagonal_recut_stage_small E) /\ FINITE (tr_tensor_diagonal_recut_query s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_recut_stage;
      tr_tensor_diagonal_grammar_compression;
    IN_ELIM_THM]) THEN
  SUBGOAL_THEN `!n. n < tr_tensor_diagonal_recut_packet_limit s
                    ==> FINITE (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit
                        (tr_tensor_diagonal_recut_stage_kit E n))) /\
                        FINITE (tr_tensor_diagonal_knit_K (tr_tensor_diagonal_kit_knit
                            (tr_tensor_diagonal_recut_stage_kit E n)))`
  (LABEL_TAC "kits") THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_kit; tr_tensor_diagonal_knit; tr_tensor_diagonal_grammar_tiny];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_recut_stage_Tile; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_FINITE_SIGMA;
    FINITE_NUMSEG_LT; IN_ELIM_THM; tr_tensor_diagonal_recut_stage_color;
    tr_tensor_diagonal_recut_stage_small; FINITE_INSERT; FINITE_IMAGE;
    tr_tensor_diagonal_recut_query; FINITE_CROSS; FINITE_BOOL]);;

(* Validity and domains of the output codecs.                                *)

let TR_TENSOR_DIAGONAL_RECUT_STAGE_OUTPUT_CODECS = prove
 (`!s (A:recut_starter) E.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E
     ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_recut_stage_row_codec s A E) /\
         tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_stage_row_codec s A E) =
         tr_tensor_diagonal_recut_stage_row s A E /\
         tr_tensor_diagonal_codec (tr_tensor_diagonal_recut_stage_local_codec s E) /\
         tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_stage_local_codec s E) =
         tr_tensor_diagonal_recut_stage_local s E /\
         tr_tensor_diagonal_codec (tr_tensor_diagonal_recut_stage_coord_codec s A E) /\
         tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_stage_coord_codec s A E) =
         tr_tensor_diagonal_recut_stage_coord s A E`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_STAGE_FINITE) THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_row_codec; tr_tensor_diagonal_recut_stage_raw_codec;
              tr_tensor_diagonal_recut_stage_local_codec; tr_tensor_diagonal_recut_stage_coord_codec;
              tr_tensor_diagonal_recut_stage_worker_codec] THEN
  REPEAT CONJ_TAC THEN
  TRY(REPEAT(FIRST [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_SUBTYPE;
                    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_PROD THEN CONJ_TAC;
                    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_SUM THEN CONJ_TAC;
                    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_TINY;
                    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN NO_TAC]) THEN NO_TAC) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_DOM_SUBTYPE;
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_DOM_TINY; TR_TENSOR_DIAGONAL_SFAST_CODEC_PROD_PARTS;
    TR_TENSOR_DIAGONAL_SFAST_CODEC_SUM_PARTS; tr_tensor_diagonal_recut_stage_row;
    tr_tensor_diagonal_recut_stage_raw; tr_tensor_diagonal_recut_stage_local;
    tr_tensor_diagonal_recut_token; tr_tensor_diagonal_recut_stage_coord;
    tr_tensor_diagonal_recut_starter_Worker]);;

(* No theorem states that the output soup                                    *)
(* tr_tensor_diagonal_recut_stage_output is fast: in this encoding that is   *)
(* false, because the charges of the output soup are total functions that    *)
(* need not vanish off tr_tensor_diagonal_recut_stage_coord (the tax at      *)
(* SOME d for d outside the gate dimensions, tokens beyond the tape), while  *)
(* tr_tensor_diagonal_soup_fast requires emissions inside the coordinate     *)
(* codec. Fastness of the stage output is                                    *)
(* TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_CLEAN_SOUP below (the output soup with  *)
(* charges restricted to the coordinates: valid, same value, small and       *)
(* fast), which the assembly step uses.                                      *)

(* ------------------------------------------------------------------------- *)
(* The output soup with charges restricted to its coordinates.               *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_KIT_FACTS = prove
 (`!s (A:recut_starter) E n.
     tr_tensor_diagonal_recut_stage s A E /\ n < tr_tensor_diagonal_recut_packet_limit s
     ==> FINITE (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E
         n))) /\
         CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E
             n))) <=
         2 EXP tr_tensor_diagonal_scale_B s 10100 /\
         FINITE (tr_tensor_diagonal_knit_K (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E
             n))) /\
         CARD (tr_tensor_diagonal_knit_K (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E
             n))) <=
         2 EXP tr_tensor_diagonal_scale_B s 10100 /\
         (!r d. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit
             (tr_tensor_diagonal_recut_stage_kit E n)) /\
                d IN tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_recut_stage_gate E)
                ==> abs (tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit
                    (tr_tensor_diagonal_recut_stage_kit E n)) r d)
                    <= &2 pow tr_tensor_diagonal_scale_B s 1) /\
         (!r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit
             E n))
              ==> abs (tr_tensor_diagonal_kit_wt (tr_tensor_diagonal_recut_stage_kit E n) r) <= &1)`,
  ASM_SMT_TAC[tr_tensor_diagonal_recut_stage; tr_tensor_diagonal_grammar_compression;
    tr_tensor_diagonal_kit; tr_tensor_diagonal_knit; tr_tensor_diagonal_grammar_tiny]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_GATE_FACTS = prove
 (`!s (A:recut_starter) E.
     tr_tensor_diagonal_recut_stage s A E
     ==> tr_tensor_diagonal_cost_gate (tr_tensor_diagonal_recut_stage_gate E) /\
         FINITE (tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_recut_stage_gate E)) /\
         CARD (tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_recut_stage_gate E)) <=
             tr_tensor_diagonal_scale_B s 1 /\
         (!d. d IN tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_recut_stage_gate E)
              ==> abs (tr_tensor_diagonal_cost_gate_slope (tr_tensor_diagonal_recut_stage_gate E) d) <= &1) /\
         (!d. d IN tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_recut_stage_gate E)
              ==> abs (tr_tensor_diagonal_cost_gate_limit (tr_tensor_diagonal_recut_stage_gate E) d) <=
                  &(tr_tensor_diagonal_scale_D s))`,
  SIMP_TAC[tr_tensor_diagonal_recut_stage; tr_tensor_diagonal_grammar_compression]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_CARD_SIGMA = prove
 (`!(Ix:K->bool) (V:K->A->bool) m.
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (V i) /\ CARD (V i) <= m)
     ==> FINITE (tr_tensor_diagonal_sigma Ix V) /\ CARD (tr_tensor_diagonal_sigma Ix V) <= CARD Ix * m`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_FINITE_SIGMA; tr_tensor_diagonal_sigma;
    CARD_PRODUCT_DEPENDENT_NSUM; NSUM_BOUND]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_CARDS = prove
 (`!s (A:recut_starter) E.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E
     ==> CARD (tr_tensor_diagonal_recut_stage_Tile s E) <= 2 EXP tr_tensor_diagonal_scale_B s 20000 /\
         CARD (tr_tensor_diagonal_recut_stage_color s E) <= 2 EXP tr_tensor_diagonal_scale_B s 20000 /\
         CARD (tr_tensor_diagonal_recut_stage_small E) <= tr_tensor_diagonal_scale_B s 1 + 1 /\
         CARD (tr_tensor_diagonal_recut_query s) = 2 * tr_tensor_diagonal_recut_tape s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_GATE_FACTS) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_recut_packet_limit s * 2 EXP tr_tensor_diagonal_scale_B s 10100 <=
                2 EXP tr_tensor_diagonal_scale_B s 20000` ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_recut_packet_limit] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] [];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC LE_TRANS `CARD {n:num | n < tr_tensor_diagonal_recut_packet_limit s} * 2 EXP
       tr_tensor_diagonal_scale_B s 10100` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[tr_tensor_diagonal_recut_stage_Tile;
        TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_CARD_SIGMA; FINITE_NUMSEG_LT; IN_ELIM_THM;
        TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_KIT_FACTS];
      ASM_REWRITE_TAC[CARD_NUMSEG_LT]];
    TRANS_TAC LE_TRANS `CARD {n:num | n < tr_tensor_diagonal_recut_packet_limit s} * 2 EXP
        tr_tensor_diagonal_scale_B s 10100` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[tr_tensor_diagonal_recut_stage_color;
        TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_CARD_SIGMA; FINITE_NUMSEG_LT; IN_ELIM_THM;
        TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_KIT_FACTS];
      ASM_REWRITE_TAC[CARD_NUMSEG_LT]];
    ASM_SMT_TAC[tr_tensor_diagonal_recut_stage_small; CARD_CLAUSES; FINITE_IMAGE; CARD_IMAGE_INJ];
    SIMP_TAC[tr_tensor_diagonal_recut_query; CARD_CROSS; FINITE_NUMSEG_LT; FINITE_BOOL;
      CARD_NUMSEG_LT; CARD_BOOL] THEN ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_POW2_ADD = prove
 (`!a b n. a <= n /\ b <= n ==> (&2:int) pow a + &2 pow b <= &2 pow (n + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_POW_ADD; INT_POW_1] THEN
  ASM_SMT_TAC[INT_POW_MONO]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_DIGITS_OF_BIT2 = prove
 (`!w (U:A->bool) S k l a b (v:bool->bool->int).
     tr_tensor_diagonal_bit w U S k a /\ tr_tensor_diagonal_bit w U S l b
     ==> tr_tensor_diagonal_digits w U S (k + l + 1) (\s. v (a s) (b s))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_digits] THEN X_GEN_TAC `i:num` THEN
  MP_TAC(ISPECL [`w:num`; `U:A->bool`; `S:(A->bool)->bool`; `k:num`; `l:num`; `a:A->bool`; `b:A->bool`;
                 `\x y. tr_tensor_diagonal_int_testbit ((v:bool->bool->int) x y) i`]
                     TR_TENSOR_DIAGONAL_BIT_MAP2) THEN
  ASM_REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_COORD_MEM = prove
 (`!s (A:recut_starter) E a d k u.
     (INL a IN tr_tensor_diagonal_recut_stage_coord s A E <=> a IN tr_tensor_diagonal_recut_starter_public A)
         /\
     (INR (INL d) IN tr_tensor_diagonal_recut_stage_coord s A E <=> d IN tr_tensor_diagonal_recut_stage_small
         E) /\
     (INR (INR (INL k)) IN tr_tensor_diagonal_recut_stage_coord s A E <=>
      k IN tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A)) /\
     (INR (INR (INR u)) IN tr_tensor_diagonal_recut_stage_coord s A E <=>
      u IN tr_tensor_diagonal_recut_starter_Worker s A CROSS tr_tensor_diagonal_recut_stage_local s E)`,
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_coord; IN_UNION; IN_IMAGE; injectivity "sum";
    GSYM(distinctness "sum"); UNWIND_THM1]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_LOCAL_MEM = prove
 (`!s E p q.
     (INL p IN tr_tensor_diagonal_recut_stage_local s E <=>
      p IN tr_tensor_diagonal_recut_stage_color s E CROSS tr_tensor_diagonal_recut_stage_color s E) /\
     (INR q IN tr_tensor_diagonal_recut_stage_local s E <=> q IN tr_tensor_diagonal_recut_token s)`,
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_local; IN_UNION; IN_IMAGE; injectivity "sum";
    GSYM(distinctness "sum"); UNWIND_THM1]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_ADDRESS_LT = prove
 (`!s (A:recut_starter) E r.
     tr_tensor_diagonal_recut_stage s A E /\ r IN tr_tensor_diagonal_recut_stage_row s A E
     ==> tr_tensor_diagonal_recut_stage_address s E (tr_tensor_diagonal_recut_stage_tile r) <
         tr_tensor_diagonal_recut_packet_limit s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_row; tr_tensor_diagonal_recut_stage_raw; IN_ELIM_THM;
              IN_CROSS_FST_SND; tr_tensor_diagonal_recut_stage_Tile;
              TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
              tr_tensor_diagonal_recut_stage_address;
              tr_tensor_diagonal_recut_stage_tile] THEN
  SPEC_TAC(`SND (FST (r:(K#num#num)#((C+bool option)#int)))`,`t:num#num`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_TAC(ISPEC `tr_tensor_diagonal_recut_stage_label s E (t:num#num)` (cases "option")) THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_recut_stage_slot; tr_tensor_diagonal_option_elim;
      tr_tensor_diagonal_recut_packet_limit; TR_TENSOR_DIAGONAL_SCALE_B_POS];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_SLOT_LT; tr_tensor_diagonal_recut_stage_position;
      tr_tensor_diagonal_option_elim]]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_PUBLIC_MEM = prove
 (`!(A:recut_starter) c z.
     (INL c IN tr_tensor_diagonal_recut_starter_public A <=> c IN tr_tensor_diagonal_soup_Coord
         (tr_tensor_diagonal_recut_starter_soup A)) /\
     (INR z IN tr_tensor_diagonal_recut_starter_public A)`,
  ASM_SMT_TAC[tr_tensor_diagonal_recut_starter_public; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_NUM_LE_POW2 = prove
 (`!n m. n <= 2 EXP m ==> abs (&n:int) <= &2 pow m /\ abs (--(&n):int) <= &2 pow m`,
  ASM_SMT_TAC[INT_OF_NUM_POW]);;

(* The budget inequalities of the clean fast data: DIAG_BOUND_TAC with the lengths of the public   *)
(* codec and the packet codec, the tile count and the smallness of the soup, read from the labels. *)

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_BUDGET_TAC =
  USE_THEN "pubf" (fun pf -> USE_THEN "pkf" (fun kf -> USE_THEN "tlen" (fun tl ->
  USE_THEN "smallS" (fun sm -> USE_THEN "scale" (fun th ->
    DIAG_BOUND_TAC th
     [MATCH_MP TR_TENSOR_DIAGONAL_PHASE_A_SPEED_FAST_LEN pf;
      MATCH_MP TR_TENSOR_DIAGONAL_PHASE_A_SPEED_FAST_LEN kf; tl;
      CONJUNCT1(REWRITE_RULE[tr_tensor_diagonal_soup_small_a] sm)]
     [tr_tensor_diagonal_codec_emits_eval_cost; tr_tensor_diagonal_recut_amount_fuel;
      tr_tensor_diagonal_recut_width; tr_tensor_diagonal_recut_fuel; tr_tensor_diagonal_recut_tape;
      tr_tensor_diagonal_recut_quota; CARD_NUMSEG_LT])))));;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_CLEAN_FAST_DATA = prove
 (`!s (A:recut_starter) E.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E
     ==> tr_tensor_diagonal_soup_fast_data s
           (tr_tensor_diagonal_mk_soup (tr_tensor_diagonal_recut_stage_row s
               (A:recut_starter) E) (tr_tensor_diagonal_recut_stage_coord s
               (A:recut_starter) E) (tr_tensor_diagonal_soup_Key
               (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)))
              (\r c. if c IN tr_tensor_diagonal_recut_stage_coord s
                  (A:recut_starter) E then tr_tensor_diagonal_soup_charge
                  (tr_tensor_diagonal_recut_stage_output s (A:recut_starter) E) r c
                  else &0)
              (\a b c. if c IN tr_tensor_diagonal_recut_stage_coord s
                  (A:recut_starter) E then tr_tensor_diagonal_soup_ext_charge
                  (tr_tensor_diagonal_recut_stage_output s (A:recut_starter) E) a b
                  c else &0)
              (tr_tensor_diagonal_soup_threshold (tr_tensor_diagonal_recut_stage_output s
                  (A:recut_starter) E)) (tr_tensor_diagonal_soup_exp
                  (tr_tensor_diagonal_recut_stage_output s (A:recut_starter) E))
              (tr_tensor_diagonal_soup_weight (tr_tensor_diagonal_recut_stage_output s
                  (A:recut_starter) E)) (tr_tensor_diagonal_soup_cap
                  (tr_tensor_diagonal_recut_stage_output s (A:recut_starter) E))
              (tr_tensor_diagonal_soup_key (tr_tensor_diagonal_recut_stage_output s
                  (A:recut_starter) E)))
           (tr_tensor_diagonal_scale_B s 30000) (tr_tensor_diagonal_scale_B s (10 EXP 600))
               (tr_tensor_diagonal_recut_stage_row_codec s (A:recut_starter) E)
               (tr_tensor_diagonal_recut_starter_key_codec (A:recut_starter))
               (tr_tensor_diagonal_recut_stage_coord_codec s (A:recut_starter) E)`,
  (REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "starter") (LABEL_TAC "stage"))) THEN
  (USE_THEN "starter" ((CONJUNCTS_THEN2 (LABEL_TAC "scale") (CONJUNCTS_THEN2 (LABEL_TAC "keyv")
    (CONJUNCTS_THEN2 (LABEL_TAC "keyd") (CONJUNCTS_THEN2 (LABEL_TAC "srowv") (CONJUNCTS_THEN2
    (LABEL_TAC "srowd") (CONJUNCTS_THEN2 (LABEL_TAC "pkv") (CONJUNCTS_THEN2 (LABEL_TAC "pkd")
    (CONJUNCTS_THEN2 (LABEL_TAC "pubv") (CONJUNCTS_THEN2 (LABEL_TAC "pubd") (CONJUNCTS_THEN2
    (LABEL_TAC "keyf") (CONJUNCTS_THEN2 (LABEL_TAC "srowf") (CONJUNCTS_THEN2 (LABEL_TAC "pkf")
    (LABEL_TAC "pubf"))))))))))))) o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS)) THEN
  (USE_THEN "starter" ((CONJUNCTS_THEN2 (LABEL_TAC "scale2") (CONJUNCTS_THEN2 (LABEL_TAC "soupS")
    (CONJUNCTS_THEN2 (LABEL_TAC "smallS") (CONJUNCTS_THEN2 (LABEL_TAC "f1") (CONJUNCTS_THEN2
    (LABEL_TAC "f2") (CONJUNCTS_THEN2 (LABEL_TAC "f3") (CONJUNCTS_THEN2 (LABEL_TAC "f4")
    (CONJUNCTS_THEN2 (LABEL_TAC "f5") (CONJUNCTS_THEN2 (LABEL_TAC "f6") (CONJUNCTS_THEN2 (LABEL_TAC
    "f7") (CONJUNCTS_THEN2 (LABEL_TAC "f8") (CONJUNCTS_THEN2 (LABEL_TAC "f9") (CONJUNCTS_THEN2
    (LABEL_TAC "f10") (CONJUNCTS_THEN2 (LABEL_TAC "sthr") (CONJUNCTS_THEN2 (LABEL_TAC "sdw")
    (CONJUNCTS_THEN2 (LABEL_TAC "sexb") (CONJUNCTS_THEN2 (LABEL_TAC "sdex") (CONJUNCTS_THEN2
    (LABEL_TAC "sche") (LABEL_TAC "sxce"))))))))))))))))))) o REWRITE_RULE[GSYM CONJ_ASSOC] o
    REWRITE_RULE[tr_tensor_diagonal_recut_starter; tr_tensor_diagonal_soup_fast_data])) THEN
  (MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_STAGE_OUTPUT_CODECS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "rowv") (CONJUNCTS_THEN2
    (LABEL_TAC "rowd") (CONJUNCTS_THEN2 (LABEL_TAC "localv") (CONJUNCTS_THEN2 (LABEL_TAC "locald")
    (CONJUNCTS_THEN2 (LABEL_TAC "coordv") (LABEL_TAC "coordd"))))))) THEN
  (USE_THEN "stage" ((CONJUNCTS_THEN2 (LABEL_TAC "finT") (CONJUNCTS_THEN2 (LABEL_TAC "finC")
    (CONJUNCTS_THEN2 (LABEL_TAC "finS") (LABEL_TAC "finQ")))) o MATCH_MP
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_STAGE_FINITE)) THEN
  (MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_CARDS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "cardT") (CONJUNCTS_THEN2
    (LABEL_TAC "cardC") (CONJUNCTS_THEN2 (LABEL_TAC "cardS") (LABEL_TAC "cardQ"))))) THEN
  (USE_THEN "stage" ((CONJUNCTS_THEN2 (LABEL_TAC "gate") (CONJUNCTS_THEN2 (LABEL_TAC "finD")
    (CONJUNCTS_THEN2 (LABEL_TAC "cardD") (CONJUNCTS_THEN2 (LABEL_TAC "slope") (LABEL_TAC
    "limit"))))) o MATCH_MP TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_GATE_FACTS)) THEN
  (REWRITE_TAC[tr_tensor_diagonal_soup_fast_data; tr_tensor_diagonal_soup_Row;
    tr_tensor_diagonal_soup_Coord; tr_tensor_diagonal_soup_Key; tr_tensor_diagonal_soup_charge;
    tr_tensor_diagonal_soup_ext_charge; tr_tensor_diagonal_soup_threshold;
    tr_tensor_diagonal_soup_exp; tr_tensor_diagonal_soup_weight; tr_tensor_diagonal_soup_key]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec (tr_tensor_diagonal_recut_stage_raw_codec s
    (A:recut_starter) E)` (LABEL_TAC "rawv") THENL
    [ASM_SMT_TAC[tr_tensor_diagonal_recut_stage_raw_codec; TR_TENSOR_DIAGONAL_CODEC_PROD;
      TR_TENSOR_DIAGONAL_CODEC_TINY]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_stage_raw_codec s
    (A:recut_starter) E) = (tr_tensor_diagonal_soup_Key
    (tr_tensor_diagonal_recut_starter_soup A) CROSS tr_tensor_diagonal_recut_stage_Tile s E) CROSS
    tr_tensor_diagonal_recut_starter_packet s A` (LABEL_TAC "rawd") THENL
    [ASM_REWRITE_TAC[tr_tensor_diagonal_recut_stage_raw_codec;
       TR_TENSOR_DIAGONAL_SFAST_CODEC_PROD_PARTS; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_DOM_TINY];
       ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_stage_row_codec s
    (A:recut_starter) E) = tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_recut_stage_raw_codec s A E)` (LABEL_TAC "Seq") THENL
    [REWRITE_TAC[tr_tensor_diagonal_recut_stage_row_codec; tr_tensor_diagonal_codec_src;
    tr_tensor_diagonal_codec_of_fn; tr_tensor_diagonal_codec_subtype;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_recut_stage_row s (A:recut_starter) E
    SUBSET tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_stage_raw_codec s A E)` (LABEL_TAC
    "rowsubset") THENL [ASM_SIMP_TAC[tr_tensor_diagonal_recut_stage_row;
      tr_tensor_diagonal_recut_stage_raw; SUBSET; IN_ELIM_THM]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!r:(K#num#num)#((C+bool option)#int). r IN tr_tensor_diagonal_codec_dom
    (tr_tensor_diagonal_recut_stage_raw_codec s (A:recut_starter) E) ==>
    FST (FST r) IN tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A) /\ SND (FST
    r) IN tr_tensor_diagonal_recut_stage_Tile s E /\ SND r IN
    tr_tensor_diagonal_recut_starter_packet s A` (LABEL_TAC "memraw") THENL
    [ASM_SIMP_TAC[IN_CROSS_FST_SND]; ALL_TAC]) THEN
  (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "keyE0") (LABEL_TAC "tileE0")) (LABEL_TAC "pkE0")
    (REWRITE_RULE[TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF] (GEN_REWRITE_RULE (RATOR_CONV o RATOR_CONV
    o RATOR_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV) [tr_tensor_diagonal_recut_stage_raw_codec]
    (ISPECL [`tr_tensor_diagonal_recut_stage_raw_codec s (A:recut_starter)
    E`; `tr_tensor_diagonal_scale_B s 30000`; `0`] TR_TENSOR_DIAGONAL_CODEC_EASY_ID)))) THEN
  (USE_THEN "cardT" (LABEL_TAC "tlen" o MATCH_MP (CONJUNCT2 (SPEC `CARD
    (tr_tensor_diagonal_recut_stage_Tile s E)` TR_TENSOR_DIAGONAL_DSL_CLOG2)))) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_tiny
    (tr_tensor_diagonal_recut_stage_Tile s E)) <= MAX 4 (tr_tensor_diagonal_scale_B s 30000)`
    (LABEL_TAC "tlenw") THENL [REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_LEN_TINY] THEN USE_THEN "tlen"
    (fun h -> USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th [h] [])); ALL_TAC]) THEN
  (USE_THEN "finT" (LABEL_TAC "tilev" o MATCH_MP TR_TENSOR_DIAGONAL_CODEC_TINY)) THEN
  (LABEL_TAC "tiled" (ISPEC `tr_tensor_diagonal_recut_stage_Tile s E`
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_DOM_TINY)) THEN
  (USE_THEN "Seq" (fun sq -> USE_THEN "rowsubset" (fun rs -> MAP_EVERY (fun (a,b) -> USE_THEN a (fun
    t -> LABEL_TAC b (REWRITE_RULE[GSYM sq] (MATCH_MP TR_TENSOR_DIAGONAL_SCALC_EASY_CARRIER (CONJ t
    rs))))) ["keyE0","keyE"; "tileE0","tileE"; "pkE0","pkE"]))) THEN
  (REMOVE_THEN "Seq" (K ALL_TAC)) THEN
  (SUBGOAL_THEN `!r:(K#num#num)#((C+bool option)#int). r IN tr_tensor_diagonal_recut_stage_row s
    (A:recut_starter) E ==> FST (FST r) IN tr_tensor_diagonal_soup_Key
    (tr_tensor_diagonal_recut_starter_soup A) /\ SND (FST r) IN tr_tensor_diagonal_recut_stage_Tile
    s E /\ SND r IN tr_tensor_diagonal_recut_starter_packet s A` (LABEL_TAC "memrow") THENL
    [ASM_SMT_TAC[]; ALL_TAC]) THEN
  (ABBREV_TAC `S = tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_stage_row_codec s
    (A:recut_starter) E)`) THEN
  (ABBREV_TAC `U = tr_tensor_diagonal_recut_stage_row s (A:recut_starter) E`) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_tiny
    (tr_tensor_diagonal_recut_stage_Tile s E)) /\ tr_tensor_diagonal_codec_easy
    (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_recut_stage_Tile s E))
    (tr_tensor_diagonal_scale_B s 30000) U S 0 (\r:(K#num#num)#((C+bool option)#int). SND (FST r))
    /\ (!r. r IN U ==> SND (FST r) IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_tiny
    (tr_tensor_diagonal_recut_stage_Tile s E))) /\ tr_tensor_diagonal_codec_len
    (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_recut_stage_Tile s E)) <= MAX 4
    (tr_tensor_diagonal_scale_B s 30000)` (LABEL_TAC "gateH") THENL [ASM_REWRITE_TAC[] THEN USE_THEN
    "memrow" (fun th -> MESON_TAC[th]); ALL_TAC]) THEN
  (USE_THEN "gateH" (LABEL_TAC "gateB" o REWRITE_RULE[MULT_CLAUSES; ADD_CLAUSES] o MATCH_MP
    TR_TENSOR_DIAGONAL_CODEC_EASY_GATE)) THEN
  (USE_THEN "gateH" (LABEL_TAC "gateD" o REWRITE_RULE[MULT_CLAUSES; ADD_CLAUSES] o MATCH_MP
    TR_TENSOR_DIAGONAL_CODEC_EASY_GATE_DIGITS)) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_bit (tr_tensor_diagonal_scale_B s 30000)
    (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_stage_raw_codec s
    (A:recut_starter) E)) (tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_recut_stage_raw_codec s A E)) 1 (\r:(K#num#num)#((C+bool option)#int).
    tr_tensor_diagonal_recut_stage_anchor s E (SND (FST r)))` (LABEL_TAC "anchB0") THENL
    [MP_TAC(ISPECL [`tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_recut_stage_Tile s E)`;
    `tr_tensor_diagonal_scale_B s 30000`; `tr_tensor_diagonal_codec_dom
    (tr_tensor_diagonal_recut_stage_raw_codec s (A:recut_starter) E)`;
    `tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_stage_raw_codec s
    (A:recut_starter) E)`; `0`; `\r:(K#num#num)#((C+bool option)#int). SND
    (FST r)`; `tr_tensor_diagonal_recut_stage_anchor s E`] TR_TENSOR_DIAGONAL_CODEC_EASY_GATE) THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_recut_starter_blank IN tr_tensor_diagonal_recut_starter_packet s
    (A:recut_starter)` (LABEL_TAC "blankin") THENL
    [REWRITE_TAC[tr_tensor_diagonal_recut_starter_blank; tr_tensor_diagonal_recut_starter_packet;
    IN_CROSS; tr_tensor_diagonal_recut_starter_hot; tr_tensor_diagonal_recut_starter_public;
    IN_UNION; IN_IMAGE; IN_UNIV; tr_tensor_diagonal_signed; IN_ELIM_THM; INT_ABS_0] THEN CONJ_TAC
    THENL [MESON_TAC[]; SIMP_TAC[INT_POW_LE; INT_POS]]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_bit (tr_tensor_diagonal_scale_B s 30000)
    (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_stage_raw_codec s
    (A:recut_starter) E)) (tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_recut_stage_raw_codec s A E)) (tr_tensor_diagonal_codec_len
    (tr_tensor_diagonal_recut_starter_packet_codec s A) * (0 + 2)) (\r:(K#num#num)#((C+bool
    option)#int). SND r = tr_tensor_diagonal_recut_starter_blank)` (LABEL_TAC "blankB0") THENL
    [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_EQ_CONST THEN USE_THEN "pkv" (fun t1 -> USE_THEN
    "pkE0" (fun t2 -> USE_THEN "pkd" (fun t3 -> USE_THEN "blankin" (fun t4 -> REWRITE_TAC[t1;
    REWRITE_RULE[ETA_AX] t2; t3; t4])))) THEN ASM_SMT_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_bit (tr_tensor_diagonal_scale_B s 30000)
    (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_stage_raw_codec s
    (A:recut_starter) E)) (tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_recut_stage_raw_codec s A E)) ((1 + 1) + tr_tensor_diagonal_codec_len
    (tr_tensor_diagonal_recut_starter_packet_codec s A) * (0 + 2) + 1)
    (tr_tensor_diagonal_recut_stage_allowed s E)` (LABEL_TAC "allowB0") THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_BIT_CONGR THEN EXISTS_TAC `\r:(K#num#num)#((C+bool option)#int).
    ~tr_tensor_diagonal_recut_stage_anchor s E (SND (FST r)) ==> SND r =
    tr_tensor_diagonal_recut_starter_blank` THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_TEST_IMP;
      TR_TENSOR_DIAGONAL_BIT_NOT; tr_tensor_diagonal_recut_stage_allowed]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_recut_starter_public_codec
    (A:recut_starter)) (tr_tensor_diagonal_scale_B s 30000) U S (1 +
    tr_tensor_diagonal_recut_amount_fuel s + 0 + 1) (\r:(K#num#num)#((C+bool option)#int). if
    tr_tensor_diagonal_recut_stage_anchor s E (SND (FST r)) then tr_tensor_diagonal_post_at (FST
    (SND r)) (SND (SND r)) else (\b:C+bool option. &0))` (LABEL_TAC "postE") THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EMITS_ITE THEN REPEAT CONJ_TAC THENL [USE_THEN "gateB" (MP_TAC o SPEC
    `tr_tensor_diagonal_recut_stage_anchor s E`) THEN REWRITE_TAC[]; MP_TAC(ISPECL
    [`s:tr_tensor_diagonal_scale`; `(A:recut_starter)`;
    `tr_tensor_diagonal_scale_B s 30000`; `U:(K#num#num)#((C+bool option)#int)->bool`;
    `S:((K#num#num)#((C+bool option)#int)->bool)->bool`; `\r:(K#num#num)#((C+bool option)#int). SND
    r`] TR_TENSOR_DIAGONAL_RECUT_STARTER_POSTING) THEN REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC
    THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [USE_THEN "memrow" (fun th -> MESON_TAC[th]);
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_MONO THEN EXISTS_TAC `0` THEN REWRITE_TAC[LE_0] THEN
    USE_THEN "pkE" ACCEPT_TAC]; REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EMITS_ZERO]]; ALL_TAC]) THEN
  (SUBGOAL_THEN `(tr_tensor_diagonal_recut_starter_hot:C+bool option) IN
    tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_public_codec
    (A:recut_starter))` (LABEL_TAC "hotin") THENL
     [ASM_REWRITE_TAC[tr_tensor_diagonal_recut_starter_hot; tr_tensor_diagonal_recut_starter_public;
       IN_UNION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_digits (tr_tensor_diagonal_scale_B s 30000) U S
    (tr_tensor_diagonal_codec_emits_eval_cost (tr_tensor_diagonal_codec_len
    (tr_tensor_diagonal_recut_starter_public_codec (A:recut_starter))) (1
    + tr_tensor_diagonal_recut_amount_fuel s + 0 + 1) 0) (\r:(K#num#num)#((C+bool option)#int).
    tr_tensor_diagonal_recut_stage_post s E r (tr_tensor_diagonal_recut_starter_hot:C+bool option))`
    (LABEL_TAC "postHot") THENL [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EMITS_EVAL;
       TR_TENSOR_DIAGONAL_CODEC_EASY_CONST;
       tr_tensor_diagonal_recut_stage_post; tr_tensor_diagonal_recut_stage_tile;
       tr_tensor_diagonal_recut_stage_packet]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!r:(K#num#num)#((C+bool option)#int) a. r IN U ==> abs
    (tr_tensor_diagonal_recut_stage_post s E r a) <= &2 pow (tr_tensor_diagonal_recut_amount_fuel
    s)` (LABEL_TAC "postBound") THENL [REPEAT STRIP_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_stage_post; tr_tensor_diagonal_post_at;
    tr_tensor_diagonal_recut_stage_packet; COND_RATOR] THEN REPEAT COND_CASES_TAC THEN
    SIMP_TAC[INT_ABS_0; INT_POW_LE; INT_POS] THEN USE_THEN "memrow" (fun th ->
    FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN SIMP_TAC[tr_tensor_diagonal_recut_starter_packet;
      IN_CROSS_FST_SND; tr_tensor_diagonal_signed; IN_ELIM_THM]; ALL_TAC]) THEN
  (USE_THEN "gateD" (fun th -> LABEL_TAC "feeD" (GEN `d:num` (BETA_RULE (SPEC `\t:num#num.
    tr_tensor_diagonal_recut_stage_fee E t d` th))))) THEN
  (SUBGOAL_THEN `!r:(K#num#num)#((C+bool option)#int) d. r IN U /\ d IN
    tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_recut_stage_gate E) ==> abs
    (tr_tensor_diagonal_recut_stage_fee E (SND (FST r)) d) <= &2 pow tr_tensor_diagonal_scale_B s 1`
    (LABEL_TAC "feeBound") THENL [REPEAT STRIP_TAC THEN USE_THEN "memrow" (fun th ->
    FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN REWRITE_TAC[tr_tensor_diagonal_recut_stage_Tile;
    TR_TENSOR_DIAGONAL_MAP_IN_SIGMA; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_KIT_FACTS; tr_tensor_diagonal_recut_stage_fee];
      ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_cost_gate_tau (tr_tensor_diagonal_recut_stage_gate E) IN
    tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_recut_stage_gate E)` (LABEL_TAC "tauD") THENL
    [USE_THEN "gate" (MP_TAC o REWRITE_RULE[tr_tensor_diagonal_cost_gate]) THEN REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_scale_B s 1 <= tr_tensor_diagonal_recut_amount_fuel s`
    (LABEL_TAC "b1af") THENL [REWRITE_TAC[tr_tensor_diagonal_recut_amount_fuel] THEN USE_THEN
    "scale" (fun th -> DIAG_BOUND_TAC th [] []); ALL_TAC]) THEN
  (SUBGOAL_THEN `!a. a IN tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_recut_stage_gate E) ==>
    tr_tensor_diagonal_digits (tr_tensor_diagonal_scale_B s 30000) U S
    (((tr_tensor_diagonal_recut_amount_fuel s + 1) + 2) * (1 + (tr_tensor_diagonal_recut_amount_fuel
    s + 2) * (0 + tr_tensor_diagonal_codec_emits_eval_cost (tr_tensor_diagonal_codec_len
    (tr_tensor_diagonal_recut_starter_public_codec (A:recut_starter))) (1
    + tr_tensor_diagonal_recut_amount_fuel s + 0 + 1) 0 + 3 * (tr_tensor_diagonal_recut_amount_fuel
    s + 2)) + 2)) (\r:(K#num#num)#((C+bool option)#int). tr_tensor_diagonal_recut_stage_fee E (SND
    (FST r)) a + tr_tensor_diagonal_cost_gate_slope (tr_tensor_diagonal_recut_stage_gate E) a *
    tr_tensor_diagonal_recut_stage_post s E r (tr_tensor_diagonal_recut_starter_hot:C+bool option))`
    (LABEL_TAC "taxSome") THENL [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_DIGITS_ADD THEN REPEAT CONJ_TAC THENL [USE_THEN "feeD" (MP_TAC o SPEC
    `a:num`) THEN REWRITE_TAC[]; MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MUL THEN REPEAT CONJ_TAC
    THENL [REWRITE_TAC[TR_TENSOR_DIAGONAL_DIGITS_CONST]; USE_THEN "postHot" ACCEPT_TAC; X_GEN_TAC
    `r:(K#num#num)#((C+bool option)#int)` THEN DISCH_TAC THEN REWRITE_TAC[INT_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM INT_MUL_LID] THEN ASM_SIMP_TAC[INT_LE_MUL2; INT_ABS_POS]];
      X_GEN_TAC
    `r:(K#num#num)#((C+bool option)#int)` THEN DISCH_TAC THEN TRANS_TAC INT_LE_TRANS `(&2:int) pow
    tr_tensor_diagonal_scale_B s 1 + &2 pow (tr_tensor_diagonal_recut_amount_fuel s)` THEN CONJ_TAC
    THENL [MATCH_MP_TAC(INT_ARITH `abs (x:int) <= a /\ abs y <= b ==> abs (x + y) <= a + b`) THEN
    CONJ_TAC THENL [USE_THEN "feeBound" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[INT_ABS_MUL] THEN GEN_REWRITE_TAC RAND_CONV [GSYM INT_MUL_LID] THEN
    ASM_SIMP_TAC[INT_LE_MUL2; INT_ABS_POS]];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_POW2_ADD THEN ASM_REWRITE_TAC[LE_REFL]]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_digits (tr_tensor_diagonal_scale_B s 30000) U S 1
    (\r:(K#num#num)#((C+bool option)#int). tr_tensor_diagonal_recut_stage_unit_charge s E r)`
    (LABEL_TAC "taxNone") THENL [ASM_SIMP_TAC[tr_tensor_diagonal_recut_stage_unit_charge;
       tr_tensor_diagonal_recut_stage_tile];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!d. d IN tr_tensor_diagonal_recut_stage_small E ==> tr_tensor_diagonal_digits
    (tr_tensor_diagonal_scale_B s 30000) U S (((tr_tensor_diagonal_recut_amount_fuel s + 1) + 2) *
    (1 + (tr_tensor_diagonal_recut_amount_fuel s + 2) * (0 +
    tr_tensor_diagonal_codec_emits_eval_cost (tr_tensor_diagonal_codec_len
    (tr_tensor_diagonal_recut_starter_public_codec (A:recut_starter))) (1
    + tr_tensor_diagonal_recut_amount_fuel s + 0 + 1) 0 + 3 * (tr_tensor_diagonal_recut_amount_fuel
    s + 2)) + 2)) (\r:(K#num#num)#((C+bool option)#int). tr_tensor_diagonal_recut_stage_tax s E r
    d)` (LABEL_TAC "taxD") THENL [GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_recut_stage_small;
    IN_INSERT; IN_IMAGE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[tr_tensor_diagonal_recut_stage_tax;
    tr_tensor_diagonal_option_elim; tr_tensor_diagonal_recut_stage_mix;
    tr_tensor_diagonal_recut_stage_tile] THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MONO THEN
    EXISTS_TAC `1` THEN ASM_SMT_TAC[]; USE_THEN "taxSome" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!r:(K#num#num)#((C+bool option)#int) d. r IN U /\ d IN
    tr_tensor_diagonal_recut_stage_small E ==> abs (tr_tensor_diagonal_recut_stage_tax s E r d) <=
    &2 pow (tr_tensor_diagonal_recut_amount_fuel s + 1)` (LABEL_TAC "taxBound") THENL [REPEAT
    GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_recut_stage_small; IN_INSERT; IN_IMAGE] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[tr_tensor_diagonal_recut_stage_tax;
    tr_tensor_diagonal_option_elim; tr_tensor_diagonal_recut_stage_mix;
    tr_tensor_diagonal_recut_stage_tile] THENL
    [REWRITE_TAC[tr_tensor_diagonal_recut_stage_unit_charge] THEN COND_CASES_TAC THEN
    SIMP_TAC[INT_ABS_NUM; INT_POW_LE_1; INT_POW_LE; INT_POS; INT_ARITH `&1:int <= &2`];
      TRANS_TAC INT_LE_TRANS `(&2:int) pow tr_tensor_diagonal_scale_B s 1 + &2 pow
    (tr_tensor_diagonal_recut_amount_fuel s)` THEN CONJ_TAC THENL [MATCH_MP_TAC(INT_ARITH `abs
    (x:int) <= a /\ abs y <= b ==> abs (x + y) <= a + b`) THEN CONJ_TAC THENL [USE_THEN "feeBound"
    MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REWRITE_TAC[INT_ABS_MUL] THEN GEN_REWRITE_TAC RAND_CONV
    [GSYM INT_MUL_LID] THEN ASM_SIMP_TAC[INT_LE_MUL2; INT_ABS_POS]]; MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_POW2_ADD THEN ASM_REWRITE_TAC[LE_REFL]]]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_recut_starter_key_codec
    (A:recut_starter)) (tr_tensor_diagonal_scale_B s 30000) U S 1
    (\r:(K#num#num)#((C+bool option)#int). tr_tensor_diagonal_post_at (FST (FST r))
    (tr_tensor_diagonal_recut_stage_root E (SND (FST r))))` (LABEL_TAC "perkeyE") THENL
    [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_SINGLE THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EASY_MONO THEN EXISTS_TAC `0` THEN REWRITE_TAC[ARITH] THEN USE_THEN
    "keyE" ACCEPT_TAC; ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:(K#num#num)#((C+bool option)#int)` THEN
    DISCH_TAC THEN USE_THEN "memrow" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN SIMP_TAC[];
    USE_THEN "gateD" (MP_TAC o SPEC `tr_tensor_diagonal_recut_stage_root E`) THEN REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_recut_stage_root] THEN COND_CASES_TAC THEN
    REWRITE_TAC[INT_ABS_NUM] THEN CONV_TAC INT_REDUCE_CONV; ARITH_TAC]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!p. p < 4 ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_prod
    (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_recut_stage_color s E))
    (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_recut_stage_color s E)))
    (tr_tensor_diagonal_scale_B s 30000) U S 1 (\r:(K#num#num)#((C+bool option)#int).
    tr_tensor_diagonal_recut_stage_socket E (SND (FST r)) p)` (LABEL_TAC "sockE") THENL [GEN_TAC
    THEN DISCH_TAC THEN USE_THEN "gateH" (MP_TAC o SPEC `\t. tr_tensor_diagonal_recut_stage_socket E
    t p` o MATCH_MP (ISPECL [`tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_recut_stage_Tile s
    E)`; `tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_tiny
    (tr_tensor_diagonal_recut_stage_color s E)) (tr_tensor_diagonal_codec_tiny
    (tr_tensor_diagonal_recut_stage_color s E))`] TR_TENSOR_DIAGONAL_CODEC_EASY_GATE_EASY)) THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!r:(K#num#num)#((C+bool option)#int) p. r IN U /\ p < 4 ==>
    tr_tensor_diagonal_recut_stage_socket E (SND (FST r)) p IN tr_tensor_diagonal_codec_dom
    (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_tiny
    (tr_tensor_diagonal_recut_stage_color s E)) (tr_tensor_diagonal_codec_tiny
    (tr_tensor_diagonal_recut_stage_color s E)))` (LABEL_TAC "sockIn") THENL [REPEAT STRIP_TAC THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_SFAST_CODEC_PROD_PARTS;
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_DOM_TINY] THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_ROWS_SOCKET_COLOR) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_recut_stage_tile]; ALL_TAC]) THEN
  (USE_THEN "sockE" (fun t1 -> USE_THEN "sockIn" (fun t2 -> LABEL_TAC "sockEm" (REWRITE_RULE[ETA_AX]
    (MATCH_MP TR_TENSOR_DIAGONAL_EMITS_SOCKET_CHARGE (CONJ t1 (CONJ t2 (ARITH_RULE `1 <= 1`))))))))
    THEN
  (USE_THEN "gateH" (LABEL_TAC "addrE" o REWRITE_RULE[MULT_CLAUSES; ADD_CLAUSES] o SPEC
    `tr_tensor_diagonal_recut_stage_address s E` o MATCH_MP (ISPECL [`tr_tensor_diagonal_codec_tiny
    (tr_tensor_diagonal_recut_stage_Tile s E)`; `tr_tensor_diagonal_codec_tiny {n:num | n <
    tr_tensor_diagonal_recut_packet_limit s}`] TR_TENSOR_DIAGONAL_CODEC_EASY_GATE_EASY))) THEN
  (SUBGOAL_THEN `!r:(K#num#num)#((C+bool option)#int). r IN U ==>
    tr_tensor_diagonal_recut_stage_address s E (SND (FST r)) IN tr_tensor_diagonal_codec_dom
    (tr_tensor_diagonal_codec_tiny {n:num | n < tr_tensor_diagonal_recut_packet_limit s})`
    (LABEL_TAC "addrIn") THENL [REPEAT STRIP_TAC THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_DOM_TINY; IN_ELIM_THM] THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_ADDRESS_LT) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_recut_stage_tile]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!q. q IN tr_tensor_diagonal_recut_query s ==> tr_tensor_diagonal_digits
    (tr_tensor_diagonal_scale_B s 30000) U S ((1 + 2) * (1 + (1 + 0 + 1) + 3)) (\r.
    tr_tensor_diagonal_recut_stage_ballot s (A:recut_starter) E r q)`
    (LABEL_TAC "ballotD") THENL [X_GEN_TAC `q:num#bool` THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_query; IN_CROSS_FST_SND; IN_ELIM_THM; IN_UNIV] THEN
    DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_CONGR THEN EXISTS_TAC `\r. (if
    tr_tensor_diagonal_recut_stage_position s E (SND (FST r)) = SOME (FST q) then
    tr_tensor_diagonal_recut_vote (SND q) (tr_tensor_diagonal_recut_stage_tile_bit E (SND (FST r)))
    else &0) - (if tr_tensor_diagonal_recut_stage_anchor s E (SND (FST r)) then
    tr_tensor_diagonal_recut_vote (SND q) (tr_tensor_diagonal_recut_starter_word s
    (A:recut_starter) (FST (FST r)) (SND r) (FST q)) else &0)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_SUB THEN REPEAT CONJ_TAC THENL [USE_THEN
    "gateD" (MP_TAC o SPEC `\t. if tr_tensor_diagonal_recut_stage_position s E t = SOME (FST q) then
    tr_tensor_diagonal_recut_vote (SND q) (tr_tensor_diagonal_recut_stage_tile_bit E t) else &0`)
    THEN REWRITE_TAC[]; MP_TAC(ISPECL [`tr_tensor_diagonal_scale_B s 30000`; `U:(K#num#num)#((C+bool
    option)#int)->bool`; `S:((K#num#num)#((C+bool option)#int)->bool)->bool`; `1`; `0`;
    `\r:(K#num#num)#((C+bool option)#int). tr_tensor_diagonal_recut_stage_anchor s E (SND (FST r))`;
    `\r:(K#num#num)#((C+bool option)#int). tr_tensor_diagonal_recut_starter_word s
    (A:recut_starter) (FST (FST r)) (SND r) (FST (q:num#bool))`; `\x y. if
    x then tr_tensor_diagonal_recut_vote (SND (q:num#bool)) y else &0:int`]
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_DIGITS_OF_BIT2) THEN REWRITE_TAC[] THEN DISCH_THEN
    MATCH_MP_TAC THEN CONJ_TAC THENL [USE_THEN "gateB" (MP_TAC o SPEC
    `tr_tensor_diagonal_recut_stage_anchor s E`) THEN REWRITE_TAC[]; MP_TAC(ISPECL
    [`s:tr_tensor_diagonal_scale`; `(A:recut_starter)`;
    `tr_tensor_diagonal_scale_B s 30000`; `U:(K#num#num)#((C+bool option)#int)->bool`;
    `S:((K#num#num)#((C+bool option)#int)->bool)->bool`; `0`; `\r:(K#num#num)#((C+bool option)#int).
    FST (FST r)`; `\r:(K#num#num)#((C+bool option)#int). SND r`; `FST (q:num#bool)`]
    TR_TENSOR_DIAGONAL_RECUT_STARTER_WORD_EASY) THEN REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]; REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_recut_vote] THEN REPEAT
    COND_CASES_TAC THEN CONV_TAC INT_REDUCE_CONV];
    REWRITE_TAC[tr_tensor_diagonal_recut_stage_ballot; tr_tensor_diagonal_recut_stage_tile;
    tr_tensor_diagonal_recut_stage_key; tr_tensor_diagonal_recut_stage_packet]]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_codec_tiny
    (tr_tensor_diagonal_recut_query s)) (tr_tensor_diagonal_scale_B s 30000) U S (2 *
    tr_tensor_diagonal_recut_tape s + 18) (\r q. if q IN tr_tensor_diagonal_recut_query s then
    tr_tensor_diagonal_recut_stage_ballot s (A:recut_starter) E r q else
    &0)` (LABEL_TAC "ballotEm") THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_DENSE THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_DOM_TINY] THEN
    REPEAT CONJ_TAC THENL [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DIGITS_MONO];
      MAP_EVERY X_GEN_TAC [`r:(K#num#num)#((C+bool option)#int)`;
    `q:num#bool`] THEN DISCH_TAC THEN COND_CASES_TAC THEN SIMP_TAC[INT_ABS_0; INT_POW_LE;
      INT_POS] THEN TRANS_TAC INT_LE_TRANS `(&2:int) pow 1` THEN CONJ_TAC THENL
    [REWRITE_TAC[tr_tensor_diagonal_recut_stage_ballot; tr_tensor_diagonal_recut_vote] THEN REPEAT
    COND_CASES_TAC THEN CONV_TAC INT_REDUCE_CONV; MATCH_MP_TAC INT_POW_MONO THEN CONV_TAC
    INT_REDUCE_CONV THEN ARITH_TAC]; SIMP_TAC[]; ARITH_TAC]; ALL_TAC]) THEN
  (USE_THEN "ballotEm" (fun t1 -> USE_THEN "addrE" (fun t2 -> USE_THEN "addrIn" (fun t3 -> LABEL_TAC
    "tokEm" (REWRITE_RULE[] (MATCH_MP TR_TENSOR_DIAGONAL_CODEC_EMITS_TAG (CONJ t1 (CONJ (MATCH_MP
    TR_TENSOR_DIAGONAL_CODEC_EASY_MONO (CONJ t2 (ARITH_RULE `1 <= 2 * tr_tensor_diagonal_recut_tape
    s + 18`))) t3)))))))) THEN
  (USE_THEN "sockEm" (fun t1 -> USE_THEN "tokEm" (fun t2 -> LABEL_TAC "checkEm" (REWRITE_RULE[GSYM
    tr_tensor_diagonal_recut_stage_local_codec] (MATCH_MP TR_TENSOR_DIAGONAL_CODEC_EMITS_SUM_ELIM
    (CONJ t1 t2)))))) THEN
  (USE_THEN "gateH" (LABEL_TAC "idxE" o REWRITE_RULE[MULT_CLAUSES; ADD_CLAUSES] o SPEC
    `FST:num#num->num` o MATCH_MP (ISPECL [`tr_tensor_diagonal_codec_tiny
    (tr_tensor_diagonal_recut_stage_Tile s E)`; `tr_tensor_diagonal_codec_tiny {n:num | n <
    tr_tensor_diagonal_recut_packet_limit s}`] TR_TENSOR_DIAGONAL_CODEC_EASY_GATE_EASY))) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_recut_stage_worker_codec s
    (A:recut_starter)) (tr_tensor_diagonal_scale_B s 30000)
    (U:(K#num#num)#((C+bool option)#int)->bool) (S:((K#num#num)#((C+bool option)#int)->bool)->bool)
    (4 * (1 + 1) + 2 * tr_tensor_diagonal_recut_tape s + 18) tr_tensor_diagonal_recut_stage_tag`
    (LABEL_TAC "workerE") THENL [REWRITE_TAC[tr_tensor_diagonal_recut_stage_worker_codec] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_CONGR THEN EXISTS_TAC `\r:(K#num#num)#((C+bool
    option)#int). FST (FST r), FST (SND (FST r))` THEN CONJ_TAC THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EASY_PROD THEN CONJ_TAC THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EASY_MONO THENL [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[LE_0]; EXISTS_TAC
    `1` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]; REWRITE_TAC[tr_tensor_diagonal_recut_stage_tag]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!r:(K#num#num)#((C+bool option)#int). r IN U ==> tr_tensor_diagonal_recut_stage_tag
    r IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_stage_worker_codec s
    (A:recut_starter))` (LABEL_TAC "tagIn") THENL [REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_recut_stage_worker_codec;
      TR_TENSOR_DIAGONAL_SFAST_CODEC_PROD_PARTS; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_DOM_TINY;
      GSYM tr_tensor_diagonal_recut_starter_Worker] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_ROW_TAG THEN EXISTS_TAC
    `E:tr_tensor_diagonal_recut_stage` THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (USE_THEN "checkEm" (fun t1 -> USE_THEN "workerE" (fun t2 -> USE_THEN "tagIn" (fun t3 -> LABEL_TAC
    "workerEm" (MATCH_MP TR_TENSOR_DIAGONAL_CODEC_EMITS_TAG (CONJ t1 (CONJ t2 t3))))))) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_codec_tiny
    (tr_tensor_diagonal_recut_stage_small E)) (tr_tensor_diagonal_scale_B s 30000) U S
    ((((tr_tensor_diagonal_recut_amount_fuel s + 1) + 2) * (1 +
    (tr_tensor_diagonal_recut_amount_fuel s + 2) * (0 + tr_tensor_diagonal_codec_emits_eval_cost
    (tr_tensor_diagonal_codec_len (tr_tensor_diagonal_recut_starter_public_codec
    (A:recut_starter))) (1 + tr_tensor_diagonal_recut_amount_fuel s + 0 +
    1) 0 + 3 * (tr_tensor_diagonal_recut_amount_fuel s + 2)) + 2)) +
    (tr_tensor_diagonal_recut_amount_fuel s + 1) + (tr_tensor_diagonal_scale_B s 1 + 1))
    (\(r:(K#num#num)#((C+bool option)#int)) d. if d IN tr_tensor_diagonal_recut_stage_small E then
    tr_tensor_diagonal_recut_stage_tax s E r d else &0)` (LABEL_TAC "taxEm") THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EMITS_DENSE THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_DOM_TINY] THEN
    REPEAT CONJ_TAC THENL [X_GEN_TAC `d:num option` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "taxD" (fun th -> MATCH_MP_TAC(MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] TR_TENSOR_DIAGONAL_DIGITS_MONO) (MATCH_MP th (ASSUME `d IN
    tr_tensor_diagonal_recut_stage_small E`)))) THEN ARITH_TAC; MAP_EVERY X_GEN_TAC
    [`r:(K#num#num)#((C+bool option)#int)`; `d:num option`] THEN DISCH_TAC THEN COND_CASES_TAC THEN
    SIMP_TAC[INT_ABS_0; INT_POW_LE; INT_POS] THEN TRANS_TAC INT_LE_TRANS `(&2:int)
    pow (tr_tensor_diagonal_recut_amount_fuel s + 1)` THEN CONJ_TAC THENL [USE_THEN "taxBound"
    MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; MATCH_MP_TAC INT_POW_MONO THEN CONV_TAC INT_REDUCE_CONV
    THEN ARITH_TAC]; SIMP_TAC[]; USE_THEN "cardS" (fun th -> MP_TAC th) THEN ARITH_TAC]; ALL_TAC])
    THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_recut_starter_public_codec
    (A:recut_starter)) (tr_tensor_diagonal_scale_B s 30000)
    (U:(K#num#num)#((C+bool option)#int)->bool) (S:((K#num#num)#((C+bool option)#int)->bool)->bool)
    (1 + tr_tensor_diagonal_recut_amount_fuel s + 0 + 1) (tr_tensor_diagonal_recut_stage_post s E)`
    (LABEL_TAC "postE2") THENL [USE_THEN "postE" (MATCH_MP_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] TR_TENSOR_DIAGONAL_CODEC_EMITS_CONGR)) THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_stage_post; tr_tensor_diagonal_recut_stage_tile;
    tr_tensor_diagonal_recut_stage_packet]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!r:(K#num#num)#((C+bool option)#int) a. r IN U /\ ~(a IN
    tr_tensor_diagonal_recut_starter_public (A:recut_starter)) ==>
    tr_tensor_diagonal_recut_stage_post s E r a = &0` (LABEL_TAC "postOut") THENL [REPEAT STRIP_TAC
    THEN REWRITE_TAC[tr_tensor_diagonal_recut_stage_post; tr_tensor_diagonal_post_at;
    tr_tensor_diagonal_recut_stage_packet; COND_RATOR] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN UNDISCH_TAC `~((a:C+bool option) IN
    tr_tensor_diagonal_recut_starter_public (A:recut_starter))` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "memrow" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    SIMP_TAC[tr_tensor_diagonal_recut_starter_packet; IN_CROSS_FST_SND];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!r:(K#num#num)#((C+bool option)#int) k z. r IN U /\ ~(k IN
    tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup
    (A:recut_starter))) ==> tr_tensor_diagonal_post_at (FST (FST r)) z k =
    &0` (LABEL_TAC "keyOut") THENL [REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_post_at]
    THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN UNDISCH_TAC `~(k IN tr_tensor_diagonal_soup_Key
    (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)))` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "memrow" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    SIMP_TAC[]; ALL_TAC]) THEN
  (USE_THEN "sockEm" (LABEL_TAC "sockOut" o REWRITE_RULE[TR_TENSOR_DIAGONAL_SFAST_CODEC_PROD_PARTS;
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_DOM_TINY] o MATCH_MP
    TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EMITS_VANISH)) THEN
  (SUBGOAL_THEN `!r:(K#num#num)#((C+bool option)#int) c. r IN U ==> (\r:(K#num#num)#((C+bool
    option)#int). tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_recut_stage_post s E r)
    (tr_tensor_diagonal_sum_elim ((\(r:(K#num#num)#((C+bool option)#int)) d. if d IN
    tr_tensor_diagonal_recut_stage_small E then tr_tensor_diagonal_recut_stage_tax s E r d else &0)
    r) (tr_tensor_diagonal_sum_elim ((\r. tr_tensor_diagonal_post_at (FST (FST r))
    (tr_tensor_diagonal_recut_stage_root E (SND (FST r)))) r) ((\r u. if FST u =
    tr_tensor_diagonal_recut_stage_tag r then (\r. tr_tensor_diagonal_sum_elim
    (tr_tensor_diagonal_socket_charge (\r. tr_tensor_diagonal_recut_stage_socket E (SND (FST r))) r)
    ((\r (a:num#num#bool). if FST a = tr_tensor_diagonal_recut_stage_address s E (SND (FST r)) then
    (if SND a IN tr_tensor_diagonal_recut_query s then tr_tensor_diagonal_recut_stage_ballot s
    (A:recut_starter) E r (SND a) else &0) else &0) r)) r (SND u) else &0)
    r)))) r c = (if c IN tr_tensor_diagonal_recut_stage_coord s A E then
    tr_tensor_diagonal_soup_charge (tr_tensor_diagonal_recut_stage_output s A E) r c else &0)`
    (LABEL_TAC "chargeEq") THENL [GEN_TAC THEN REWRITE_TAC[FORALL_SUM_THM;
       tr_tensor_diagonal_sum_elim; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_COORD_MEM;
       tr_tensor_diagonal_recut_stage_output; tr_tensor_diagonal_soup_charge] THEN REPEAT CONJ_TAC
    THENL [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN USE_THEN "postOut"
    MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "postOut" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; GEN_TAC THEN
    DISCH_TAC THEN REWRITE_TAC[tr_tensor_diagonal_recut_stage_per_key;
    tr_tensor_diagonal_recut_stage_key; tr_tensor_diagonal_recut_stage_tile] THEN COND_CASES_TAC
    THEN REWRITE_TAC[] THEN USE_THEN "keyOut" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; X_GEN_TAC
    `u:(K#num)#(((num#num)#(num#num))+num#num#bool)` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_stage_per_worker; IN_CROSS_FST_SND] THEN ASM_CASES_TAC `FST
    (u:(K#num)#(((num#num)#(num#num))+num#num#bool)) = tr_tensor_diagonal_recut_stage_tag
    (r:(K#num#num)#((C+bool option)#int))` THEN ASM_REWRITE_TAC[COND_ID] THEN SUBGOAL_THEN
    `tr_tensor_diagonal_recut_stage_tag (r:(K#num#num)#((C+bool option)#int)) IN
    tr_tensor_diagonal_recut_starter_Worker s (A:recut_starter)` (fun th
    -> REWRITE_TAC[th]) THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_ROW_TAG THEN
    EXISTS_TAC `E:tr_tensor_diagonal_recut_stage` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`SND (u:(K#num)#(((num#num)#(num#num))+num#num#bool))`,
    `v:((num#num)#(num#num))+num#num#bool`) THEN REWRITE_TAC[FORALL_SUM_THM;
    tr_tensor_diagonal_sum_elim; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_LOCAL_MEM;
    tr_tensor_diagonal_recut_stage_check; tr_tensor_diagonal_recut_stage_tile] THEN CONJ_TAC THENL
    [X_GEN_TAC `p:(num#num)#(num#num)` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN USE_THEN
    "sockOut" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; X_GEN_TAC `q:num#num#bool` THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_stage_token; tr_tensor_diagonal_recut_stage_tile;
    tr_tensor_diagonal_recut_token; IN_CROSS_FST_SND; IN_ELIM_THM] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COND_ID] THEN SUBGOAL_THEN `tr_tensor_diagonal_recut_stage_address s E (SND (FST
    (r:(K#num#num)#((C+bool option)#int)))) < tr_tensor_diagonal_recut_packet_limit s` (fun th ->
    REWRITE_TAC[th]) THEN USE_THEN "addrIn" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_DOM_TINY; IN_ELIM_THM]]]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_soup_input_codec s = tr_tensor_diagonal_codec_prod
    (tr_tensor_diagonal_codec_word {i:num | i < tr_tensor_diagonal_scale_L s})
    tr_tensor_diagonal_codec_bool` (LABEL_TAC "inpProd") THENL
    [REWRITE_TAC[tr_tensor_diagonal_soup_input_codec]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_bit (tr_tensor_diagonal_scale_B s 30000)
    (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s))
    (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_soup_input_codec s)) (CARD {i:num | i <
    tr_tensor_diagonal_scale_L s} * (0 + 2)) (\p. FST p = RESTRICTION {i:num | i <
    tr_tensor_diagonal_scale_L s} (\i. F))` (LABEL_TAC "testB") THENL [MP_TAC(ISPECL
    [`tr_tensor_diagonal_codec_word {i:num | i < tr_tensor_diagonal_scale_L s}`;
    `tr_tensor_diagonal_scale_B s 30000`; `tr_tensor_diagonal_codec_dom
    (tr_tensor_diagonal_soup_input_codec s)`; `tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_soup_input_codec s)`; `0`; `FST:(num->bool)#bool->num->bool`; `RESTRICTION
    {i:num | i < tr_tensor_diagonal_scale_L s} (\i. F)`] TR_TENSOR_DIAGONAL_CODEC_EASY_EQ_CONST)
    THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_LEN_WORD] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL [SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_WORD; FINITE_NUMSEG_LT]; MP_TAC(ISPECL
    [`tr_tensor_diagonal_soup_input_codec s`; `tr_tensor_diagonal_scale_B s 30000`; `0`]
    TR_TENSOR_DIAGONAL_CODEC_EASY_ID) THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF;
      ETA_AX];
    SIMP_TAC[tr_tensor_diagonal_soup_input_codec; TR_TENSOR_DIAGONAL_SFAST_CODEC_PROD_PARTS;
      FORALL_PAIR_THM; IN_CROSS]; REWRITE_TAC[tr_tensor_diagonal_codec_word;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_recut_starter_coord_codec
    (A:recut_starter)) (tr_tensor_diagonal_scale_B s 30000)
    (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s))
    (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_soup_input_codec s))
    (tr_tensor_diagonal_recut_fuel s) (\p:(num->bool)#bool. tr_tensor_diagonal_soup_ext_charge
    (tr_tensor_diagonal_recut_starter_soup A) (FST p) (SND p))` (LABEL_TAC "extS0") THENL
    [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_WIDEN THEN EXISTS_TAC
    `tr_tensor_diagonal_recut_width s` THEN ASM_REWRITE_TAC[tr_tensor_diagonal_recut_width] THEN
    USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th
    [] []); ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_codec_option
    tr_tensor_diagonal_codec_bool) (tr_tensor_diagonal_scale_B s 30000)
    (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s))
    (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_soup_input_codec s))
    (tr_tensor_diagonal_scale_B s (10 EXP 200)) (\p. tr_tensor_diagonal_recut_starter_offsets s
    (A:recut_starter))` (LABEL_TAC "offE") THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EMITS_DENSE THEN SIMP_TAC[TR_TENSOR_DIAGONAL_DIGITS_CONST;
      TR_TENSOR_DIAGONAL_SCALC_OPTION_DOM; tr_tensor_diagonal_codec_bool;
      TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; FINITE_INSERT; FINITE_IMAGE; FINITE_BOOL; IN_INSERT;
      IN_IMAGE; IN_UNIV] THEN REPEAT CONJ_TAC THENL [REWRITE_TAC[FORALL_OPTION_THM;
      tr_tensor_diagonal_recut_starter_offsets; tr_tensor_diagonal_recut_extra;
      FORALL_BOOL_THM] THEN REPEAT STRIP_TAC THEN SIMP_TAC[INT_ABS_0; INT_POW_LE; INT_POS] THEN
    MATCH_MP_TAC(CONJUNCT2(SPEC_ALL(UNDISCH(SPEC_ALL
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_NUM_LE_POW2))) |> DISCH_ALL |> GEN_ALL) THEN USE_THEN "smallS"
    (fun sm -> USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th
    [CONJUNCT1(REWRITE_RULE[tr_tensor_diagonal_soup_small_a] sm)] []));
    REWRITE_TAC[FORALL_OPTION_THM; option_DISTINCT; option_INJ] THEN MESON_TAC[];
    SIMP_TAC[CARD_CLAUSES; FINITE_IMAGE; FINITE_BOOL; IN_IMAGE; option_DISTINCT; CARD_IMAGE_INJ;
    option_INJ; CARD_BOOL] THEN USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th [] [])]; ALL_TAC])
    THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_codec_option
    tr_tensor_diagonal_codec_bool) (tr_tensor_diagonal_scale_B s 30000)
    (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s))
    (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_soup_input_codec s)) ((CARD {i:num | i <
    tr_tensor_diagonal_scale_L s} * (0 + 2)) + (tr_tensor_diagonal_scale_B s (10 EXP 200)) + 0 + 1)
    (\p. tr_tensor_diagonal_recut_once s (tr_tensor_diagonal_recut_starter_offsets s
    (A:recut_starter)) (FST p))` (LABEL_TAC "onceS0") THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_EMITS_CONGR THEN EXISTS_TAC `\p:(num->bool)#bool. if FST p =
    RESTRICTION {i:num | i < tr_tensor_diagonal_scale_L s} (\i. F) then
    tr_tensor_diagonal_recut_starter_offsets s (A:recut_starter) else
    (\b:bool option. &0)` THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EMITS_ITE;
       TR_TENSOR_DIAGONAL_CODEC_EMITS_ZERO; tr_tensor_diagonal_recut_once]; ALL_TAC]) THEN
  (USE_THEN "extS0" (fun t1 -> USE_THEN "onceS0" (fun t2 -> LABEL_TAC "pubX" (REWRITE_RULE[GSYM
    tr_tensor_diagonal_recut_starter_public_codec] (MATCH_MP TR_TENSOR_DIAGONAL_CODEC_EMITS_SUM_ELIM
    (CONJ t1 t2)))))) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_codec_tiny
    (tr_tensor_diagonal_recut_stage_small E)) (tr_tensor_diagonal_scale_B s 30000)
    (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s))
    (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_soup_input_codec s))
    (tr_tensor_diagonal_scale_B s (10 EXP 200)) (\p d. if d IN tr_tensor_diagonal_recut_stage_small
    E then tr_tensor_diagonal_recut_stage_offset s E d else &0)` (LABEL_TAC "offsetE") THENL
    [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_DENSE THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_DOM_TINY] THEN
    REPEAT CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_DIGITS_CONST]; MAP_EVERY X_GEN_TAC [`p:(num->bool)#bool`;
    `d:num option`] THEN DISCH_TAC THEN COND_CASES_TAC THEN SIMP_TAC[INT_ABS_0; INT_POW_LE;
      INT_POS] THEN UNDISCH_TAC `(d:num option) IN
    tr_tensor_diagonal_recut_stage_small E` THEN REWRITE_TAC[tr_tensor_diagonal_recut_stage_small;
    IN_INSERT; IN_IMAGE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[tr_tensor_diagonal_recut_stage_offset;
    tr_tensor_diagonal_option_elim; INT_ABS_NEG] THENL
    [MATCH_MP_TAC(CONJUNCT1(SPEC_ALL(UNDISCH(SPEC_ALL
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_NUM_LE_POW2))) |> DISCH_ALL |> GEN_ALL) THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_quota] THEN USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th
    [] []); TRANS_TAC INT_LE_TRANS `&(tr_tensor_diagonal_scale_D s):int` THEN CONJ_TAC THENL
    [USE_THEN "limit" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; MP_TAC(SPECL
    [`tr_tensor_diagonal_scale_D s`; `tr_tensor_diagonal_scale_B s (10 EXP 200)`]
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_NUM_LE_POW2) THEN ANTS_TAC THENL [USE_THEN "scale" (fun th ->
    DIAG_BOUND_TAC th [] []); SIMP_TAC[INT_ABS_NUM]]]]; SIMP_TAC[]; USE_THEN
    "cardS" (fun c -> USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th [c] []))]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_codec_tiny
    (tr_tensor_diagonal_recut_stage_small E)) (tr_tensor_diagonal_scale_B s 30000)
    (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s))
    (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_soup_input_codec s)) ((CARD {i:num | i <
    tr_tensor_diagonal_scale_L s} * (0 + 2)) + (tr_tensor_diagonal_scale_B s (10 EXP 200)) + 0 + 1)
    (\p d. if d IN tr_tensor_diagonal_recut_stage_small E then tr_tensor_diagonal_recut_once s
    (tr_tensor_diagonal_recut_stage_offset s E) (FST p) d else &0)` (LABEL_TAC "smallX") THENL
    [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_CONGR THEN EXISTS_TAC `\p:(num->bool)#bool. if FST
    p = RESTRICTION {i:num | i < tr_tensor_diagonal_scale_L s} (\i. F) then (\d. if d IN
    tr_tensor_diagonal_recut_stage_small E then tr_tensor_diagonal_recut_stage_offset s E d else &0)
    else (\b:num option. &0)` THEN CONJ_TAC THENL [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EMITS_ITE;
      TR_TENSOR_DIAGONAL_CODEC_EMITS_ZERO];
    REWRITE_TAC[tr_tensor_diagonal_recut_once; COND_RATOR] THEN MAP_EVERY X_GEN_TAC
    [`p:(num->bool)#bool`; `b:num option`] THEN ASM_SMT_TAC[]]; ALL_TAC]) THEN
  (USE_THEN "sxce" (fun th -> USE_THEN "f6" (fun f6 -> LABEL_TAC "extOut" (REWRITE_RULE[f6]
    (MATCH_MP TR_TENSOR_DIAGONAL_PHASE_A_SPEED_EMITS_VANISH th))))) THEN
  (USE_THEN "pubX" (fun t1 -> USE_THEN "smallX" (fun t2 -> LABEL_TAC "extX" (REWRITE_RULE[GSYM
    tr_tensor_diagonal_recut_stage_coord_codec] (MATCH_MP TR_TENSOR_DIAGONAL_CODEC_EMITS_SUM_ELIM
    (CONJ t1 (MATCH_MP TR_TENSOR_DIAGONAL_CODEC_EMITS_SUM_ELIM (CONJ t2 (ISPECL
    [`tr_tensor_diagonal_codec_sum (tr_tensor_diagonal_recut_starter_key_codec
    (A:recut_starter)) (tr_tensor_diagonal_codec_prod
    (tr_tensor_diagonal_recut_stage_worker_codec s A) (tr_tensor_diagonal_recut_stage_local_codec s
    E))`; `tr_tensor_diagonal_scale_B s 30000`; `tr_tensor_diagonal_codec_dom
    (tr_tensor_diagonal_soup_input_codec s)`; `tr_tensor_diagonal_codec_src
    (tr_tensor_diagonal_soup_input_codec s)`; `0`] TR_TENSOR_DIAGONAL_CODEC_EMITS_ZERO))))))))) THEN
  (SUBGOAL_THEN `!p:(num->bool)#bool c. p IN tr_tensor_diagonal_codec_dom
    (tr_tensor_diagonal_soup_input_codec s) ==> (\p:(num->bool)#bool. tr_tensor_diagonal_sum_elim
    ((\p. tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_soup_ext_charge
    (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)) (FST p) (SND
    p)) (tr_tensor_diagonal_recut_once s (tr_tensor_diagonal_recut_starter_offsets s A) (FST p))) p)
    (tr_tensor_diagonal_sum_elim ((\(p:(num->bool)#bool) d. if d IN
    tr_tensor_diagonal_recut_stage_small E then tr_tensor_diagonal_recut_once s
    (tr_tensor_diagonal_recut_stage_offset s E) (FST p) d else &0) p) (\b. &0))) p c = (if c IN
    tr_tensor_diagonal_recut_stage_coord s A E then tr_tensor_diagonal_soup_ext_charge
    (tr_tensor_diagonal_recut_stage_output s A E) (FST p) (SND p) c else &0)` (LABEL_TAC "extEq")
    THENL [GEN_TAC THEN REWRITE_TAC[FORALL_SUM_THM; tr_tensor_diagonal_sum_elim;
      TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_COORD_MEM; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_PUBLIC_MEM;
      tr_tensor_diagonal_recut_stage_output; tr_tensor_diagonal_soup_ext_charge;
      tr_tensor_diagonal_recut_starter_public_ext; COND_ID] THEN GEN_TAC THEN DISCH_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN USE_THEN "extOut" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (USE_THEN "postE2" (fun t1 -> USE_THEN "taxEm" (fun t2 -> USE_THEN "perkeyE" (fun t3 -> USE_THEN
    "workerEm" (fun t4 -> LABEL_TAC "chargeEm" (REWRITE_RULE[GSYM
    tr_tensor_diagonal_recut_stage_coord_codec] (MATCH_MP TR_TENSOR_DIAGONAL_CODEC_EMITS_SUM_ELIM
    (CONJ t1 (MATCH_MP TR_TENSOR_DIAGONAL_CODEC_EMITS_SUM_ELIM (CONJ t2 (MATCH_MP
    TR_TENSOR_DIAGONAL_CODEC_EMITS_SUM_ELIM (CONJ t3 t4)))))))))))) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_clog2 (CARD {n:num | n < tr_tensor_diagonal_recut_packet_limit
    s}) <= tr_tensor_diagonal_scale_B s 20000` (LABEL_TAC "lclog") THENL
    [REWRITE_TAC[CARD_NUMSEG_LT] THEN MP_TAC(SPEC `tr_tensor_diagonal_recut_packet_limit s`
    TR_TENSOR_DIAGONAL_DSL_CLOG2) THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_packet_limit] THEN USE_THEN "scale" (fun th ->
    DIAG_BOUND_TAC th [] []); ALL_TAC]) THEN
  (USE_THEN "cardC" (LABEL_TAC "cclog" o MATCH_MP (CONJUNCT2 (SPEC `CARD
    (tr_tensor_diagonal_recut_stage_color s E)` TR_TENSOR_DIAGONAL_DSL_CLOG2)))) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_clog2 (CARD (tr_tensor_diagonal_recut_stage_small E)) <=
    tr_tensor_diagonal_scale_B s 1 + 1` (LABEL_TAC "sclog") THENL [TRANS_TAC LE_TRANS `CARD
    (tr_tensor_diagonal_recut_stage_small E)` THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_CLOG2_LE] THEN USE_THEN "cardS" ACCEPT_TAC;
    ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_tensor_diagonal_clog2 (CARD (tr_tensor_diagonal_recut_query s)) <= 2 *
    tr_tensor_diagonal_recut_tape s` (LABEL_TAC "qclog") THENL
    [ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_PHASE_A_SPEED_CLOG2_LE]; ALL_TAC]) THEN
  REPEAT CONJ_TAC THENL [(USE_THEN "rowv" ACCEPT_TAC); (USE_THEN "rowd" ACCEPT_TAC); (USE_THEN
    "keyv" ACCEPT_TAC); (USE_THEN "keyd" ACCEPT_TAC); (USE_THEN "coordv" ACCEPT_TAC); (USE_THEN
    "coordd" ACCEPT_TAC); (REWRITE_TAC[tr_tensor_diagonal_recut_stage_row_codec] THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN EXISTS_TAC `((tr_tensor_diagonal_recut_fuel s +
    (tr_tensor_diagonal_clog2 (CARD (tr_tensor_diagonal_recut_stage_Tile s E)) + 3) * 3 + 1) +
    tr_tensor_diagonal_scale_B s (10 EXP 225) + 1) + ((1 + 1) + tr_tensor_diagonal_codec_len
    (tr_tensor_diagonal_recut_starter_packet_codec s (A:recut_starter)) *
    (0 + 2) + 1) + 1` THEN CONJ_TAC THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_SUBTYPE THEN
    USE_THEN "rawv" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
    [REWRITE_TAC[tr_tensor_diagonal_recut_stage_raw_codec] THEN REPEAT(FIRST [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_FAST_SUM THEN REPEAT CONJ_TAC; MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN REPEAT CONJ_TAC; MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_SUM THEN CONJ_TAC; MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_PROD THEN
    CONJ_TAC; MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_TINY; MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_TINY; FIRST_ASSUM ACCEPT_TAC; NO_TAC; MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_FAST_WIDEN THEN EXISTS_TAC `tr_tensor_diagonal_recut_width s` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[tr_tensor_diagonal_recut_width] THEN
    USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th [] [])]]); USE_THEN "allowB0" ACCEPT_TAC];
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_BUDGET_TAC]); (MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO
    THEN EXISTS_TAC `tr_tensor_diagonal_recut_fuel s` THEN CONJ_TAC THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_FAST_WIDEN THEN EXISTS_TAC `tr_tensor_diagonal_recut_width s` THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_recut_width] THEN USE_THEN "scale" (fun th
    -> DIAG_BOUND_TAC th [] []); REWRITE_TAC[tr_tensor_diagonal_recut_fuel] THEN USE_THEN "scale"
    (fun th -> DIAG_BOUND_TAC th [] [])]); (MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
    EXISTS_TAC `3 * (tr_tensor_diagonal_scale_B s (10 EXP 210) + (3 * ((tr_tensor_diagonal_clog2
    (CARD (tr_tensor_diagonal_recut_stage_small E)) + 3) * 3 + (3 * (tr_tensor_diagonal_recut_fuel s
    + ((tr_tensor_diagonal_recut_fuel s + (tr_tensor_diagonal_clog2 (CARD {n:num | n <
    tr_tensor_diagonal_recut_packet_limit s}) + 3) * 3 + 1) + (3 * (((tr_tensor_diagonal_clog2 (CARD
    (tr_tensor_diagonal_recut_stage_color s E)) + 3) * 3 + (tr_tensor_diagonal_clog2 (CARD
    (tr_tensor_diagonal_recut_stage_color s E)) + 3) * 3 + 1) + ((tr_tensor_diagonal_clog2 (CARD
    {n:num | n < tr_tensor_diagonal_recut_packet_limit s}) + 3) * 3 + (tr_tensor_diagonal_clog2
    (CARD (tr_tensor_diagonal_recut_query s)) + 3) * 3 + 1)) + 5) + 1)) + 5)) + 5)) + 5` THEN
    CONJ_TAC THENL [REWRITE_TAC[tr_tensor_diagonal_recut_stage_coord_codec;
    tr_tensor_diagonal_recut_stage_worker_codec; tr_tensor_diagonal_recut_stage_local_codec] THEN
    REPEAT(FIRST [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_SUM THEN REPEAT CONJ_TAC; MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN REPEAT CONJ_TAC; MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_SUM THEN CONJ_TAC; MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_PROD THEN
    CONJ_TAC; MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_TINY; MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_TINY; FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    NO_TAC; MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_WIDEN THEN EXISTS_TAC
    `tr_tensor_diagonal_recut_width s` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[tr_tensor_diagonal_recut_width] THEN USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th
    [] [])]]); USE_THEN "lclog" (fun a -> USE_THEN "cclog" (fun b -> USE_THEN "sclog" (fun c ->
    USE_THEN "qclog" (fun d -> USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th [a; b; c; d]
    [tr_tensor_diagonal_recut_fuel; tr_tensor_diagonal_recut_tape])))))]);
    (REWRITE_TAC[tr_tensor_diagonal_recut_stage_output; tr_tensor_diagonal_soup_key] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_CONGR THEN EXISTS_TAC `\r:(K#num#num)#((C+bool
    option)#int). FST (FST r)` THEN CONJ_TAC THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_MONO
    THEN EXISTS_TAC `0` THEN REWRITE_TAC[LE_0] THEN USE_THEN "keyE" ACCEPT_TAC;
    REWRITE_TAC[tr_tensor_diagonal_recut_stage_key]]); (USE_THEN "coordd" (fun th ->
    REWRITE_TAC[GSYM th]) THEN REWRITE_TAC[tr_tensor_diagonal_recut_stage_coord_codec;
    tr_tensor_diagonal_recut_stage_output; tr_tensor_diagonal_soup_threshold;
    tr_tensor_diagonal_recut_starter_public_threshold] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO
    THEN EXISTS_TAC `(tr_tensor_diagonal_recut_fuel s + 0 + 1) + (0 + (0 + 0 + 1) + 1) + 1` THEN
    CONJ_TAC THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_SUM_ELIM THEN REPEAT CONJ_TAC THENL
    [USE_THEN "pubv" ACCEPT_TAC; MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_SUM THEN CONJ_TAC THENL
    [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_TINY THEN USE_THEN "finS" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_SUM THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_PROD;
      tr_tensor_diagonal_recut_stage_worker_codec; TR_TENSOR_DIAGONAL_CODEC_TINY; FINITE_NUMSEG_LT];
    REWRITE_TAC[tr_tensor_diagonal_recut_starter_public_codec] THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_BIT_SUM_ELIM THEN REPEAT CONJ_TAC THENL [USE_THEN "f5" ACCEPT_TAC;
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_OPTION THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_BOOL];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_WIDEN THEN EXISTS_TAC
    `tr_tensor_diagonal_recut_width s` THEN ASM_REWRITE_TAC[tr_tensor_diagonal_recut_width] THEN
    USE_THEN "scale" (fun th -> DIAG_BOUND_TAC th
    [] []); REWRITE_TAC[TR_TENSOR_DIAGONAL_BIT_CONST]]; MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_SUM_ELIM
    THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_BIT_CONST] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_TINY THEN USE_THEN "finS" ACCEPT_TAC; MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_CODEC_SUM THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_PROD;
      tr_tensor_diagonal_recut_stage_worker_codec; TR_TENSOR_DIAGONAL_CODEC_TINY; FINITE_NUMSEG_LT];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_SUM_ELIM THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BIT_CONST;
      TR_TENSOR_DIAGONAL_CODEC_PROD; tr_tensor_diagonal_recut_stage_worker_codec;
      TR_TENSOR_DIAGONAL_CODEC_TINY; FINITE_NUMSEG_LT]]];
      REWRITE_TAC[tr_tensor_diagonal_recut_fuel] THEN USE_THEN "scale" (fun th ->
    DIAG_BOUND_TAC th [] [])]); (REWRITE_TAC[tr_tensor_diagonal_recut_stage_output;
    tr_tensor_diagonal_soup_weight; tr_tensor_diagonal_recut_stage_tile] THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_DIGITS_MONO THEN EXISTS_TAC `1` THEN CONJ_TAC THENL [USE_THEN "gateD" (MP_TAC
    o SPEC `tr_tensor_diagonal_recut_stage_score E`) THEN REWRITE_TAC[]; USE_THEN "scale" (fun th ->
    DIAG_BOUND_TAC th [] [])]); (REWRITE_TAC[tr_tensor_diagonal_recut_stage_output;
    tr_tensor_diagonal_soup_exp; tr_tensor_diagonal_recut_stage_mix;
    tr_tensor_diagonal_recut_stage_tile; INT_MUL_LID] THEN X_GEN_TAC `r:(K#num#num)#((C+bool
    option)#int)` THEN DISCH_TAC THEN TRANS_TAC INT_LE_TRANS `(&2:int) pow
    tr_tensor_diagonal_scale_B s 1 + &2 pow (tr_tensor_diagonal_recut_amount_fuel s)` THEN CONJ_TAC
    THENL [MATCH_MP_TAC(INT_ARITH `abs (x:int) <= a /\ abs y <= b ==> abs (x + y) <= a + b`) THEN
    CONJ_TAC THENL [USE_THEN "feeBound" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; USE_THEN "postBound"
    MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]; TRANS_TAC INT_LE_TRANS `(&2:int) pow
    (tr_tensor_diagonal_recut_amount_fuel s + 1)` THEN CONJ_TAC THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_POW2_ADD THEN ASM_REWRITE_TAC[LE_REFL]; MATCH_MP_TAC
    INT_POW_MONO THEN CONJ_TAC THENL [INT_ARITH_TAC;
    REWRITE_TAC[tr_tensor_diagonal_recut_amount_fuel] THEN USE_THEN "scale" (fun th ->
    DIAG_BOUND_TAC th [] [])]]]); (REWRITE_TAC[tr_tensor_diagonal_recut_stage_output;
    tr_tensor_diagonal_soup_exp; tr_tensor_diagonal_recut_stage_mix;
    tr_tensor_diagonal_recut_stage_tile; INT_MUL_LID] THEN MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_DIGITS_MONO THEN EXISTS_TAC `((tr_tensor_diagonal_recut_amount_fuel s + 1) +
    2) * (1 + tr_tensor_diagonal_codec_emits_eval_cost (tr_tensor_diagonal_codec_len
    (tr_tensor_diagonal_recut_starter_public_codec (A:recut_starter))) (1
    + tr_tensor_diagonal_recut_amount_fuel s + 0 + 1) 0 + 2)` THEN CONJ_TAC THENL [MATCH_MP_TAC
    TR_TENSOR_DIAGONAL_DIGITS_ADD THEN REPEAT CONJ_TAC THENL [USE_THEN "feeD" (MP_TAC o SPEC
    `tr_tensor_diagonal_cost_gate_tau (tr_tensor_diagonal_recut_stage_gate E)`) THEN REWRITE_TAC[];
    USE_THEN "postHot" ACCEPT_TAC; X_GEN_TAC `r:(K#num#num)#((C+bool option)#int)` THEN DISCH_TAC
    THEN TRANS_TAC INT_LE_TRANS `(&2:int) pow tr_tensor_diagonal_scale_B s 1 + &2 pow
    (tr_tensor_diagonal_recut_amount_fuel s)` THEN CONJ_TAC THENL [MATCH_MP_TAC(INT_ARITH `abs
    (x:int) <= a /\ abs y <= b ==> abs (x + y) <= a + b`) THEN CONJ_TAC THENL [USE_THEN "feeBound"
    MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; USE_THEN "postBound" MATCH_MP_TAC THEN FIRST_ASSUM
    ACCEPT_TAC]; MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_POW2_ADD THEN
    ASM_REWRITE_TAC[LE_REFL]]]; TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_BUDGET_TAC]); (USE_THEN "chargeEm"
    (fun th -> MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_CONGR THEN EXISTS_TAC (rand(concl th))
    THEN CONJ_TAC THENL [MATCH_MP_TAC(MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
    TR_TENSOR_DIAGONAL_CODEC_EMITS_MONO) th) THEN TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_BUDGET_TAC;
    MAP_EVERY X_GEN_TAC [`r:(K#num#num)#((C+bool option)#int)`; `c:(C+bool option)+(num
    option+(K+((K#num)#(((num#num)#(num#num))+num#num#bool))))`] THEN DISCH_TAC THEN USE_THEN
    "chargeEq" (fun th -> MP_TAC(MP (SPECL [`r:(K#num#num)#((C+bool option)#int)`; `c:(C+bool
    option)+(num option+(K+((K#num)#(((num#num)#(num#num))+num#num#bool))))`] th) (ASSUME
    `(r:(K#num#num)#((C+bool option)#int)) IN U`))) THEN REWRITE_TAC[]])); (USE_THEN "extX" (fun th
    -> MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_CONGR THEN EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL [MATCH_MP_TAC(MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
    TR_TENSOR_DIAGONAL_CODEC_EMITS_MONO) th) THEN TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_BUDGET_TAC;
    MAP_EVERY X_GEN_TAC [`p:(num->bool)#bool`; `c:(C+bool option)+(num
    option+(K+((K#num)#(((num#num)#(num#num))+num#num#bool))))`] THEN DISCH_TAC THEN USE_THEN
    "extEq" (fun th -> MP_TAC(MP (SPECL [`p:(num->bool)#bool`; `c:(C+bool option)+(num
    option+(K+((K#num)#(((num#num)#(num#num))+num#num#bool))))`] th) (ASSUME `p IN
    tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s)`))) THEN
      REWRITE_TAC[]]))]);;

let TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_CLEAN_SOUP = prove
 (`!s (A:recut_starter) E.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E
     ==> tr_tensor_diagonal_soup (tr_tensor_diagonal_mk_soup (tr_tensor_diagonal_recut_stage_row s
         (A:recut_starter) E) (tr_tensor_diagonal_recut_stage_coord s
         (A:recut_starter) E) (tr_tensor_diagonal_soup_Key
         (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)))
         (\r c. if c IN tr_tensor_diagonal_recut_stage_coord s (A:recut_starter) E
             then tr_tensor_diagonal_soup_charge (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E) r c else &0)
         (\a b c. if c IN tr_tensor_diagonal_recut_stage_coord s (A:recut_starter) E
             then tr_tensor_diagonal_soup_ext_charge (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E) a b c else &0)
         (tr_tensor_diagonal_soup_threshold (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E)) (tr_tensor_diagonal_soup_exp
             (tr_tensor_diagonal_recut_stage_output s (A:recut_starter) E))
         (tr_tensor_diagonal_soup_weight (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E)) (tr_tensor_diagonal_soup_cap
             (tr_tensor_diagonal_recut_stage_output s (A:recut_starter) E))
         (tr_tensor_diagonal_soup_key (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E))) /\
         tr_tensor_diagonal_soup_small_b s (tr_tensor_diagonal_mk_soup (tr_tensor_diagonal_recut_stage_row s
             (A:recut_starter) E) (tr_tensor_diagonal_recut_stage_coord s
             (A:recut_starter) E) (tr_tensor_diagonal_soup_Key
             (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)))
         (\r c. if c IN tr_tensor_diagonal_recut_stage_coord s (A:recut_starter) E
             then tr_tensor_diagonal_soup_charge (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E) r c else &0)
         (\a b c. if c IN tr_tensor_diagonal_recut_stage_coord s (A:recut_starter) E
             then tr_tensor_diagonal_soup_ext_charge (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E) a b c else &0)
         (tr_tensor_diagonal_soup_threshold (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E)) (tr_tensor_diagonal_soup_exp
             (tr_tensor_diagonal_recut_stage_output s (A:recut_starter) E))
         (tr_tensor_diagonal_soup_weight (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E)) (tr_tensor_diagonal_soup_cap
             (tr_tensor_diagonal_recut_stage_output s (A:recut_starter) E))
         (tr_tensor_diagonal_soup_key (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E))) /\
         tr_tensor_diagonal_soup_fast_b s (tr_tensor_diagonal_mk_soup (tr_tensor_diagonal_recut_stage_row s
             (A:recut_starter) E) (tr_tensor_diagonal_recut_stage_coord s
             (A:recut_starter) E) (tr_tensor_diagonal_soup_Key
             (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)))
         (\r c. if c IN tr_tensor_diagonal_recut_stage_coord s (A:recut_starter) E
             then tr_tensor_diagonal_soup_charge (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E) r c else &0)
         (\a b c. if c IN tr_tensor_diagonal_recut_stage_coord s (A:recut_starter) E
             then tr_tensor_diagonal_soup_ext_charge (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E) a b c else &0)
         (tr_tensor_diagonal_soup_threshold (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E)) (tr_tensor_diagonal_soup_exp
             (tr_tensor_diagonal_recut_stage_output s (A:recut_starter) E))
         (tr_tensor_diagonal_soup_weight (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E)) (tr_tensor_diagonal_soup_cap
             (tr_tensor_diagonal_recut_stage_output s (A:recut_starter) E))
         (tr_tensor_diagonal_soup_key (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E))) /\
         (!x. tr_tensor_diagonal_soup_val s (tr_tensor_diagonal_mk_soup (tr_tensor_diagonal_recut_stage_row s
             (A:recut_starter) E) (tr_tensor_diagonal_recut_stage_coord s
             (A:recut_starter) E) (tr_tensor_diagonal_soup_Key
             (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)))
         (\r c. if c IN tr_tensor_diagonal_recut_stage_coord s (A:recut_starter) E
             then tr_tensor_diagonal_soup_charge (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E) r c else &0)
         (\a b c. if c IN tr_tensor_diagonal_recut_stage_coord s (A:recut_starter) E
             then tr_tensor_diagonal_soup_ext_charge (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E) a b c else &0)
         (tr_tensor_diagonal_soup_threshold (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E)) (tr_tensor_diagonal_soup_exp
             (tr_tensor_diagonal_recut_stage_output s (A:recut_starter) E))
         (tr_tensor_diagonal_soup_weight (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E)) (tr_tensor_diagonal_soup_cap
             (tr_tensor_diagonal_recut_stage_output s (A:recut_starter) E))
         (tr_tensor_diagonal_soup_key (tr_tensor_diagonal_recut_stage_output s
             (A:recut_starter) E))) x =
              tr_tensor_diagonal_soup_val s (tr_tensor_diagonal_recut_stage_output s A E) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_STAGE_OUTPUT) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_soup];
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_STAGE_SMALL) THEN
    REWRITE_TAC[tr_tensor_diagonal_soup_small_b];
    REWRITE_TAC[tr_tensor_diagonal_soup_fast_b] THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_CLEAN_FAST_DATA) THEN ASM_REWRITE_TAC[] THEN
    MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_PHASE_A_SPEED_FAST_OF_DATA;
    GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_soup_val; tr_tensor_diagonal_soup_config] THEN
    BINOP_TAC THENL [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN GEN_TAC; REWRITE_TAC[FUN_EQ_THM]] THEN
    REWRITE_TAC[tr_tensor_diagonal_soup_valid; tr_tensor_diagonal_soup_charges;
                tr_tensor_diagonal_soup_term; tr_tensor_diagonal_soup_exponent;
                tr_tensor_diagonal_soup_weights]] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_soup_Row; tr_tensor_diagonal_soup_Coord;
    tr_tensor_diagonal_soup_Key; tr_tensor_diagonal_soup_charge; tr_tensor_diagonal_soup_ext_charge;
    tr_tensor_diagonal_soup_threshold; tr_tensor_diagonal_soup_exp; tr_tensor_diagonal_soup_weight;
    tr_tensor_diagonal_soup_cap; tr_tensor_diagonal_soup_key;
    tr_tensor_diagonal_recut_stage_output]);;

(* ------------------------------------------------------------------------- *)
(* Second cut completed.                                                     *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_RECUT_ASSEMBLY_STEP = prove
 (`tr_tensor_diagonal_has_compression ==> tr_tensor_diagonal_phase_b`,
  (REWRITE_TAC[tr_tensor_diagonal_phase_b] THEN DISCH_TAC THEN
   FIRST_ASSUM(X_CHOOSE_TAC `T0:num` o MATCH_MP
     (INST_TYPE [`:num`,`:R`; `:num`,`:C`; `:num`,`:K`] TR_TENSOR_DIAGONAL_RECUT_STAGE_OBTAIN_STAGE)) THEN
   EXISTS_TAC `T0:num` THEN X_GEN_TAC `s:tr_tensor_diagonal_scale` THEN STRIP_TAC THEN
   X_GEN_TAC `A:(num,num,num)tr_tensor_diagonal_soup` THEN STRIP_TAC THEN
   FIRST_X_ASSUM(X_CHOOSE_THEN `rowc:(num->bool)#(num->bool)#(num->num->bool)`
     (X_CHOOSE_THEN `keyc:(num->bool)#(num->bool)#(num->num->bool)`
       (X_CHOOSE_TAC `coordc:(num->bool)#(num->bool)#(num->num->bool)`)) o
     REWRITE_RULE[tr_tensor_diagonal_soup_fast_a; tr_tensor_diagonal_soup_fast]) THEN
   SUBGOAL_THEN `tr_tensor_diagonal_recut_starter s
                   (tr_tensor_diagonal_recut_mk_starter (A:(num,num,num)tr_tensor_diagonal_soup)
                      (rowc:(num->bool)#(num->bool)#(num->num->bool)) keyc coordc)` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[tr_tensor_diagonal_recut_starter; tr_tensor_diagonal_recut_starter_soup;
                     tr_tensor_diagonal_recut_starter_row_codec; tr_tensor_diagonal_recut_starter_key_codec;
                     tr_tensor_diagonal_recut_starter_coord_codec; tr_tensor_diagonal_recut_width;
                     tr_tensor_diagonal_recut_fuel];
     ALL_TAC]) THEN
  (FIRST_X_ASSUM(MP_TAC o SPECL [`s:tr_tensor_diagonal_scale`;
     `tr_tensor_diagonal_recut_mk_starter (A:(num,num,num)tr_tensor_diagonal_soup)
        (rowc:(num->bool)#(num->bool)#(num->num->bool)) keyc coordc`]) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `E:tr_tensor_diagonal_recut_stage`)) THEN
  (MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_recut_mk_starter
      (A:(num,num,num)tr_tensor_diagonal_soup) (rowc:(num->bool)#(num->bool)#(num->num->bool)) keyc coordc`;
      `E:tr_tensor_diagonal_recut_stage`]
          TR_TENSOR_DIAGONAL_PHASE_B_OUTPUT_CLEAN_SOUP) THEN
   ASM_REWRITE_TAC[tr_tensor_diagonal_soup_fast_b] THEN
   DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o SPEC `s:tr_tensor_diagonal_scale` o MATCH_MP TR_TENSOR_DIAGONAL_SOUP_TO_NUM)
    STRIP_ASSUME_TAC) THEN
   DISCH_THEN(X_CHOOSE_THEN `B:(num,num,num)tr_tensor_diagonal_soup` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `B:(num,num,num)tr_tensor_diagonal_soup` THEN
   ASM_REWRITE_TAC[] THEN
   X_GEN_TAC `x:(num->bool)->bool` THEN
   MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_recut_mk_starter
       (A:(num,num,num)tr_tensor_diagonal_soup) (rowc:(num->bool)#(num->bool)#(num->num->bool)) keyc
       coordc`; `E:tr_tensor_diagonal_recut_stage`; `x:(num->bool)->bool`]
          TR_TENSOR_DIAGONAL_RECUT_STAGE_VALUE_EQ) THEN
   MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_recut_mk_starter
       (A:(num,num,num)tr_tensor_diagonal_soup) (rowc:(num->bool)#(num->bool)#(num->num->bool)) keyc
       coordc`; `E:tr_tensor_diagonal_recut_stage`; `x:(num->bool)->bool`]
          TR_TENSOR_DIAGONAL_RECUT_STAGE_VALUE_NEAR) THEN
   ASM_SIMP_TAC[tr_tensor_diagonal_recut_starter_soup]));;
