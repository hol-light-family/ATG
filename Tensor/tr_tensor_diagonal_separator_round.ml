(* ------------------------------------------------------------------------- *)
(* Local certificate for a separator round: the block-aggregate compiler of  *)
(* Tensor/tr_tensor_diagonal_separator_block.ml instantiated with the        *)
(* bounded-arity decision rule of                                            *)
(* Tensor/tr_tensor_diagonal_separator_decision.ml. A block header records   *)
(* the next key, the volume, the degree and 1024 quantiles; the 3074         *)
(* statistics are the volume, the degree and, per quantile, the weight       *)
(* strictly below, at and eligible at the quantile. Valid labellings exist   *)
(* uniquely (TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_VALID) and give a merging    *)
(* step of Tensor/tr_tensor_diagonal_separator_progress.ml                   *)
(* (TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_STEP).                                *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_separator_block.ml and *)
(* Tensor/tr_tensor_diagonal_separator_decision.ml):                         *)
(* - The headers are the set tr_tensor_diagonal_separator_round_header M of  *)
(*   tuples (a,v,d,q) of type num#num#num#(num->num) with a < M, v < M+1,    *)
(*   d < 4M+1 and q EXTENSIONAL on the trials (numbers below 1024) with      *)
(*   values below M.                                                         *)
(* - The dart statistics and the statistics have the types                   *)
(*   (num+num+num)option and ((num+num+num)option)option with carriers       *)
(*   tr_tensor_diagonal_separator_round_dart_stat and                        *)
(*   tr_tensor_diagonal_separator_round_stat (trial arguments below 1024).   *)
(*   tr_tensor_diagonal_separator_round_less k, _mass k and _eligible k are  *)
(*   SOME (INL k), SOME (INR (INL k)) and SOME (INR (INR k)).                *)
(* - tr_tensor_diagonal_separator_round_counts, _weight, _check and _system  *)
(*   do not take M; _test, _valid and _label take M.                         *)
(*   tr_tensor_diagonal_separator_round_system Q is a record of the          *)
(*   define_type type of Tensor/tr_tensor_diagonal_separator_block.ml; its   *)
(*   validity with the bound 4 is TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_SYSTEM. *)
(* - The numbers of the statistics and of the labels are CARD of the         *)
(*   carriers, with FINITE (TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_STAT_CARD,    *)
(*   _CARD). Existential uniqueness of labellings is                         *)
(*   tr_tensor_diagonal_unique_labelling with values in the carriers.        *)
(* - The typing hypotheses (FINITE V, the map validity                       *)
(*   tr_tensor_diagonal_map V G, n v < M, c v in the label set, injectivity  *)
(*   of n) are explicit; p v < M follows from                                *)
(*   tr_tensor_diagonal_separator_led and n v < M                            *)
(*   (TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_LED_TYPING) and is not assumed in   *)
(*   TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_VALID and _STEP.                     *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_separator_block.ml";;
needs "Tensor/tr_tensor_diagonal_separator_decision.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Headers.                                                                  *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_round_header = new_definition
 `tr_tensor_diagonal_separator_round_header M =
    {a:num | a < M} CROSS
    ({v:num | v < M + 1} CROSS
     ({d:num | d < 4 * M + 1} CROSS
      cartesian_product tr_tensor_diagonal_separator_trial (\k. {j:num | j < M})))`;;

let tr_tensor_diagonal_separator_round_vol_of = new_definition
 `tr_tensor_diagonal_separator_round_vol_of (a:num#num#num#(num->num)) = FST (SND a)`;;

let tr_tensor_diagonal_separator_round_deg_of = new_definition
 `tr_tensor_diagonal_separator_round_deg_of (a:num#num#num#(num->num)) = FST (SND (SND a))`;;

let tr_tensor_diagonal_separator_round_targets_of = new_definition
 `tr_tensor_diagonal_separator_round_targets_of (a:num#num#num#(num->num)) = SND (SND (SND a))`;;

let tr_tensor_diagonal_separator_round_load_of = new_definition
 `tr_tensor_diagonal_separator_round_load_of Q (a:num#num#num#(num->num)) =
    Q * tr_tensor_diagonal_separator_round_deg_of a + tr_tensor_diagonal_separator_round_vol_of a`;;

(* ------------------------------------------------------------------------- *)
(* Statistics.                                                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_round_less = new_definition
 `tr_tensor_diagonal_separator_round_less (k:num) = (SOME (INL k)):(num+num+num)option`;;

let tr_tensor_diagonal_separator_round_mass = new_definition
 `tr_tensor_diagonal_separator_round_mass (k:num) = (SOME (INR (INL k))):(num+num+num)option`;;

let tr_tensor_diagonal_separator_round_eligible = new_definition
 `tr_tensor_diagonal_separator_round_eligible (k:num) = (SOME (INR (INR k))):(num+num+num)option`;;

let tr_tensor_diagonal_separator_round_dart_stat = new_definition
 `tr_tensor_diagonal_separator_round_dart_stat =
    (NONE:(num+num+num)option) INSERT
    (IMAGE tr_tensor_diagonal_separator_round_less tr_tensor_diagonal_separator_trial UNION
     IMAGE tr_tensor_diagonal_separator_round_mass tr_tensor_diagonal_separator_trial UNION
     IMAGE tr_tensor_diagonal_separator_round_eligible tr_tensor_diagonal_separator_trial)`;;

let tr_tensor_diagonal_separator_round_stat = new_definition
 `tr_tensor_diagonal_separator_round_stat =
    (NONE:((num+num+num)option)option) INSERT IMAGE SOME tr_tensor_diagonal_separator_round_dart_stat`;;

let tr_tensor_diagonal_separator_round_counts = define
 `(tr_tensor_diagonal_separator_round_counts Q (i:num) (a:num#num#num#(num->num)) (j:num)
      (b:num#num#num#(num->num)) NONE <=> T) /\
  (tr_tensor_diagonal_separator_round_counts Q i a j b (SOME (INL k)) <=>
      j < tr_tensor_diagonal_separator_round_targets_of a k) /\
  (tr_tensor_diagonal_separator_round_counts Q i a j b (SOME (INR (INL k))) <=>
      j = tr_tensor_diagonal_separator_round_targets_of a k) /\
  (tr_tensor_diagonal_separator_round_counts Q i a j b (SOME (INR (INR k))) <=>
      j = tr_tensor_diagonal_separator_round_targets_of a k /\
      tr_tensor_diagonal_separator_before j i (tr_tensor_diagonal_separator_round_load_of Q b)
        (tr_tensor_diagonal_separator_round_load_of Q a) /\
      FST b = j)`;;

(* The weight of a statistic at an environment of (block name, header).     *)

let tr_tensor_diagonal_separator_round_weight = define
 `(tr_tensor_diagonal_separator_round_weight Q
      (e:(num#num#num#num#(num->num))#(num->(num#num#num#num#(num->num))#num)) NONE = 1) /\
  (tr_tensor_diagonal_separator_round_weight Q e (SOME s) =
      nsum {t:num | t < 4}
        (\t. if ~(FST (FST e) = FST (FST (SND e t))) /\
                tr_tensor_diagonal_separator_round_counts Q (FST (FST e)) (SND (FST e))
                  (FST (FST (SND e t))) (SND (FST (SND e t))) s
             then 1 else 0))`;;

let tr_tensor_diagonal_separator_round_check = new_definition
 `tr_tensor_diagonal_separator_round_check Q (i:num) (a:num#num#num#(num->num))
      (z:((num+num+num)option)option->num) <=>
    tr_tensor_diagonal_separator_round_vol_of a = z NONE /\
    tr_tensor_diagonal_separator_round_deg_of a = z (SOME NONE) /\
    (!k. k < 1024
         ==> tr_tensor_diagonal_separator_hit i k (tr_tensor_diagonal_separator_round_deg_of a)
               (tr_tensor_diagonal_separator_round_targets_of a k)
               (z (SOME (tr_tensor_diagonal_separator_round_less k)))
               (z (SOME (tr_tensor_diagonal_separator_round_mass k)))) /\
    tr_tensor_diagonal_separator_pick i (tr_tensor_diagonal_separator_round_targets_of a)
      (\k. tr_tensor_diagonal_separator_round_load_of Q a <
           (1024 * Q) * z (SOME (tr_tensor_diagonal_separator_round_eligible k)))
      (FST a)`;;

let tr_tensor_diagonal_separator_round_system = new_definition
 `tr_tensor_diagonal_separator_round_system Q =
    tr_tensor_diagonal_separator_block_mk_system (tr_tensor_diagonal_separator_round_weight Q)
      (tr_tensor_diagonal_separator_round_check Q)`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_SYSTEM_WEIGHT = prove
 (`!Q. tr_tensor_diagonal_separator_block_system_weight (tr_tensor_diagonal_separator_round_system Q) =
       tr_tensor_diagonal_separator_round_weight Q`,
  REWRITE_TAC[tr_tensor_diagonal_separator_round_system; tr_tensor_diagonal_separator_block_system_weight]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_SYSTEM_CHECK = prove
 (`!Q. tr_tensor_diagonal_separator_block_system_check (tr_tensor_diagonal_separator_round_system Q) =
       tr_tensor_diagonal_separator_round_check Q`,
  REWRITE_TAC[tr_tensor_diagonal_separator_round_system; tr_tensor_diagonal_separator_block_system_check]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_SYSTEM = prove
 (`!Q. tr_tensor_diagonal_separator_block_system 4 (tr_tensor_diagonal_separator_round_system Q)`,
  GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_block_system; TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_SYSTEM_WEIGHT] THEN
  X_GEN_TAC `e:(num#num#num#num#(num->num))#(num->(num#num#num#num#(num->num))#num)` THEN
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_round_weight] THEN ASM_SMT_TAC[NSUM_BOUND;
    FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* Block totals of the statistics.                                           *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_round_total = new_definition
 `tr_tensor_diagonal_separator_round_total (V:A->bool) (G:A#num->A#num) (p:A->num) Q
      (h:num->num#num#num#(num->num)) =
    tr_tensor_diagonal_separator_block_tot (tr_tensor_diagonal_separator_round_system Q) V G p
      (\v. h (p v))`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_TOTAL_VOL = prove
 (`!(V:A->bool) G p Q h i.
     tr_tensor_diagonal_separator_round_total V G p Q h i NONE = tr_tensor_diagonal_separator_vol V p i`,
  REWRITE_TAC[tr_tensor_diagonal_separator_round_total; tr_tensor_diagonal_separator_block_tot;
              tr_tensor_diagonal_separator_block_pay; TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_SYSTEM_WEIGHT;
              tr_tensor_diagonal_separator_round_weight; tr_tensor_diagonal_separator_vol]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_CENSUS = prove
 (`!M (V:A->bool) G p Q h i s.
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v < M)
     ==> tr_tensor_diagonal_separator_round_total V G p Q h i (SOME s) =
         nsum {j:num | j < M}
           (\j. if tr_tensor_diagonal_separator_round_counts Q i (h i) j (h j) s
                then tr_tensor_diagonal_separator_wt V G p i j else 0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_round_total; tr_tensor_diagonal_separator_block_tot;
              tr_tensor_diagonal_separator_block_pay; TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_SYSTEM_WEIGHT;
              tr_tensor_diagonal_separator_round_weight] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_HIST; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[NSUM_EQ; TR_TENSOR_DIAGONAL_MAP_ENV_NBR; TR_TENSOR_DIAGONAL_MAP_ENV_SELF]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_TOTAL_DEG = prove
 (`!M (V:A->bool) G p Q h i.
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v < M)
     ==> tr_tensor_diagonal_separator_round_total V G p Q h i (SOME NONE) =
         tr_tensor_diagonal_separator_degree V G {j:num | j < M} p i`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SPEC `M:num` TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_CENSUS;
    tr_tensor_diagonal_separator_round_counts; tr_tensor_diagonal_separator_degree]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_TOTAL_LESS = prove
 (`!M (V:A->bool) G p Q h i k.
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v < M)
     ==> tr_tensor_diagonal_separator_round_total V G p Q h i
           (SOME (tr_tensor_diagonal_separator_round_less k)) =
         tr_tensor_diagonal_separator_below M (tr_tensor_diagonal_separator_wt V G p i)
           (tr_tensor_diagonal_separator_round_targets_of (h i) k)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SPEC `M:num` TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_CENSUS;
    tr_tensor_diagonal_separator_round_less; tr_tensor_diagonal_separator_round_counts;
    tr_tensor_diagonal_separator_below]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_TOTAL_MASS = prove
 (`!M (V:A->bool) G p Q h i k.
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v < M) /\
     tr_tensor_diagonal_separator_round_targets_of (h i) k < M
     ==> tr_tensor_diagonal_separator_round_total V G p Q h i
           (SOME (tr_tensor_diagonal_separator_round_mass k)) =
         tr_tensor_diagonal_separator_wt V G p i (tr_tensor_diagonal_separator_round_targets_of (h i) k)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SPEC `M:num` TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_CENSUS;
    tr_tensor_diagonal_separator_round_mass; tr_tensor_diagonal_separator_round_counts; NSUM_DELTA;
      IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_TOTAL_ELIG = prove
 (`!M (V:A->bool) G p Q h i k.
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v < M) /\
     tr_tensor_diagonal_separator_round_targets_of (h i) k < M
     ==> tr_tensor_diagonal_separator_round_total V G p Q h i
           (SOME (tr_tensor_diagonal_separator_round_eligible k)) =
         (let j = tr_tensor_diagonal_separator_round_targets_of (h i) k in
          if tr_tensor_diagonal_separator_before j i
               (tr_tensor_diagonal_separator_round_load_of Q (h j))
               (tr_tensor_diagonal_separator_round_load_of Q (h i)) /\ FST (h j) = j
          then tr_tensor_diagonal_separator_wt V G p i j else 0)`,
  REPEAT STRIP_TAC THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[SPEC `M:num` TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_CENSUS] THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_round_eligible; tr_tensor_diagonal_separator_round_counts] THEN
  ABBREV_TAC `t = tr_tensor_diagonal_separator_round_targets_of ((h:num->num#num#num#(num->num)) i) k` THEN
  TRANS_TAC EQ_TRANS
   `nsum {j:num | j < M}
      (\j. if j = t
           then (if tr_tensor_diagonal_separator_before t i
                      (tr_tensor_diagonal_separator_round_load_of Q ((h:num->num#num#num#(num->num)) t))
                      (tr_tensor_diagonal_separator_round_load_of Q (h i)) /\ FST (h t) = t
                 then tr_tensor_diagonal_separator_wt (V:A->bool) G p i t else 0)
           else 0)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[NSUM_EQ];
    ASM_REWRITE_TAC[NSUM_DELTA; IN_ELIM_THM]]);;

(* Solutions of the system are the round data                                *)
(* (TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_SOLUTION_IFF).                        *)

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_STAT_IN = prove
 (`(NONE:((num+num+num)option)option) IN tr_tensor_diagonal_separator_round_stat /\
   SOME (NONE:(num+num+num)option) IN tr_tensor_diagonal_separator_round_stat /\
   (!k. SOME (tr_tensor_diagonal_separator_round_less k) IN tr_tensor_diagonal_separator_round_stat <=> k < 1024) /\
   (!k. SOME (tr_tensor_diagonal_separator_round_mass k) IN tr_tensor_diagonal_separator_round_stat <=> k < 1024) /\
   (!k. SOME (tr_tensor_diagonal_separator_round_eligible k) IN tr_tensor_diagonal_separator_round_stat <=> k < 1024)`,
  REWRITE_TAC[tr_tensor_diagonal_separator_round_stat; tr_tensor_diagonal_separator_round_dart_stat;
    tr_tensor_diagonal_separator_round_less; tr_tensor_diagonal_separator_round_mass;
    tr_tensor_diagonal_separator_round_eligible; tr_tensor_diagonal_separator_trial; IN_INSERT;
    IN_UNION; IN_IMAGE; IN_ELIM_THM; option_DISTINCT; option_INJ; UNWIND_THM1; sum_DISTINCT;
    sum_INJECTIVE]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_PICK_CONG = prove
 (`!i (q:num->num) q' P P' x.
     (!k. k < 1024 ==> q k = q' k /\ (P k <=> P' k))
     ==> (tr_tensor_diagonal_separator_pick i q P x <=> tr_tensor_diagonal_separator_pick i q' P' x)`,
  ASM_SMT_TAC[tr_tensor_diagonal_separator_pick]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_CHECK_RESTRICT = prove
 (`!Q i a (z:((num+num+num)option)option->num).
     tr_tensor_diagonal_separator_round_check Q i a (RESTRICTION tr_tensor_diagonal_separator_round_stat z) <=>
     tr_tensor_diagonal_separator_round_check Q i a z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_separator_round_check; RESTRICTION;
    TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_STAT_IN] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_PICK_CONG]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_HEADER_IN = prove
 (`!M a. a IN tr_tensor_diagonal_separator_round_header M <=>
         FST a < M /\ tr_tensor_diagonal_separator_round_vol_of a < M + 1 /\
         tr_tensor_diagonal_separator_round_deg_of a < 4 * M + 1 /\
         tr_tensor_diagonal_separator_round_targets_of a IN
           cartesian_product tr_tensor_diagonal_separator_trial (\k. {j:num | j < M})`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_separator_round_header; tr_tensor_diagonal_separator_round_vol_of;
              tr_tensor_diagonal_separator_round_deg_of; tr_tensor_diagonal_separator_round_targets_of;
              IN_CROSS; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_HEADER_TARGETS = prove
 (`!M a k. a IN tr_tensor_diagonal_separator_round_header M /\ k < 1024
           ==> tr_tensor_diagonal_separator_round_targets_of a k < M`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_HEADER_IN; IN_CARTESIAN_PRODUCT;
    tr_tensor_diagonal_separator_trial; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_CHECK_TOTAL = prove
 (`!M (V:A->bool) G p Q h i.
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v < M) /\
     h i IN tr_tensor_diagonal_separator_round_header M
     ==> (tr_tensor_diagonal_separator_round_check Q i (h i) (tr_tensor_diagonal_separator_round_total V G p Q h i) <=>
          tr_tensor_diagonal_separator_round_vol_of (h i) = tr_tensor_diagonal_separator_vol V p i /\
          tr_tensor_diagonal_separator_round_deg_of (h i) = tr_tensor_diagonal_separator_degree V G {j:num | j < M} p i /\
          (!k. k < 1024
               ==> tr_tensor_diagonal_separator_hit i k (tr_tensor_diagonal_separator_round_deg_of (h i))
                     (tr_tensor_diagonal_separator_round_targets_of (h i) k)
                     (tr_tensor_diagonal_separator_below M (tr_tensor_diagonal_separator_wt V G p i)
                        (tr_tensor_diagonal_separator_round_targets_of (h i) k))
                     (tr_tensor_diagonal_separator_wt V G p i (tr_tensor_diagonal_separator_round_targets_of (h i) k))) /\
          tr_tensor_diagonal_separator_pick i (tr_tensor_diagonal_separator_round_targets_of (h i))
            (\k. tr_tensor_diagonal_separator_round_load_of Q (h i) <
                 (1024 * Q) *
                 (if tr_tensor_diagonal_separator_before (tr_tensor_diagonal_separator_round_targets_of (h i) k) i
                       (tr_tensor_diagonal_separator_round_load_of Q (h (tr_tensor_diagonal_separator_round_targets_of (h i) k)))
                       (tr_tensor_diagonal_separator_round_load_of Q (h i)) /\
                     FST (h (tr_tensor_diagonal_separator_round_targets_of (h i) k)) =
                     tr_tensor_diagonal_separator_round_targets_of (h i) k
                  then tr_tensor_diagonal_separator_wt V G p i (tr_tensor_diagonal_separator_round_targets_of (h i) k)
                  else 0))
            (FST (h i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k. k < 1024 ==> tr_tensor_diagonal_separator_round_targets_of ((h:num->num#num#num#(num->num)) i) k < M`
  ASSUME_TAC THENL [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_HEADER_TARGETS]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_round_check] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_TOTAL_VOL; SPEC `M:num` TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_TOTAL_DEG] THEN
  MATCH_MP_TAC(TAUT `(c <=> c') /\ (d <=> d') ==> (a /\ b /\ c /\ d <=> a /\ b /\ c' /\ d')`) THEN
  CONJ_TAC THENL
   [EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_TOTAL_MASS) THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_TOTAL_LESS) THEN
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_PICK_CONG;
      TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_TOTAL_ELIG]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_SOLUTION_IFF = prove
 (`!M (V:A->bool) G p Q h.
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v < M) /\
     (!i. i < M ==> h i IN tr_tensor_diagonal_separator_round_header M)
     ==> (tr_tensor_diagonal_separator_block_solution M tr_tensor_diagonal_separator_round_stat
            (tr_tensor_diagonal_separator_round_system Q) V G p h <=>
          (!i. i < M
               ==> tr_tensor_diagonal_separator_round_vol_of (h i) = tr_tensor_diagonal_separator_vol V p i) /\
          (!i. i < M
               ==> tr_tensor_diagonal_separator_round_deg_of (h i) =
                   tr_tensor_diagonal_separator_degree V G {j:num | j < M} p i) /\
          (!i k. i < M /\ k < 1024
                 ==> tr_tensor_diagonal_separator_round_targets_of (h i) k =
                     tr_tensor_diagonal_separator_targets V G M p i k) /\
          tr_tensor_diagonal_separator_rule V G M p Q (\i. FST (h i)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_block_solution; TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_SYSTEM_CHECK;
              GSYM tr_tensor_diagonal_separator_round_total; TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_CHECK_RESTRICT] THEN
  MP_TAC(ISPECL [`M:num`; `V:A->bool`; `G:A#num->A#num`; `p:A->num`; `Q:num`;
                 `h:num->num#num#num#(num->num)`] TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_CHECK_TOTAL)
                   THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM] THEN
  MATCH_MP_TAC(TAUT `(a /\ b ==> (c <=> c')) /\ (a /\ b /\ c' ==> (d <=> d'))
                     ==> (a /\ b /\ c /\ d <=> a /\ b /\ c' /\ d')`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RIGHT_IMP_FORALL_THM; IMP_IMP; tr_tensor_diagonal_separator_degree;
      tr_tensor_diagonal_separator_targets; ETA_AX; TR_TENSOR_DIAGONAL_SEPARATOR_HIT_IFF;
      TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_HEADER_TARGETS];
    ASM_SMT_TAC[tr_tensor_diagonal_separator_round_load_of; tr_tensor_diagonal_separator_load;
      tr_tensor_diagonal_separator_rule; TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_PICK_CONG;
      tr_tensor_diagonal_separator_targets; TR_TENSOR_DIAGONAL_SEPARATOR_QUANTILE_LT;
      tr_tensor_diagonal_separator_ok]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_TUPLE_EQ = prove
 (`!(x:A#B#C#D) a b c d.
     x = (a,b,c,d) <=> FST x = a /\ FST (SND x) = b /\ FST (SND (SND x)) = c /\ SND (SND (SND x)) = d`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_VOL_LE = prove
 (`!M (V:A->bool) n (p:A->num) i.
     FINITE V /\ (!v. v IN V ==> n v < M) /\ (!u v. u IN V /\ v IN V /\ n u = n v ==> u = v)
     ==> tr_tensor_diagonal_separator_vol V p i <= M`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_VOL_CARD] THEN
  TRANS_TAC LE_TRANS `CARD (IMAGE (n:A->num) {v:A | v IN V /\ (p:A->num) v = i})` THEN CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    TRANS_TAC LE_TRANS `CARD {j:num | j < M}` THEN ASM_SIMP_TAC[CARD_SUBSET; FINITE_NUMSEG_LT;
      SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; CARD_NUMSEG_LT; LE_REFL]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_SOLVED = prove
 (`!M (V:A->bool) G n p Q.
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> n v < M) /\
     (!v. v IN V ==> p v < M) /\ (!u v. u IN V /\ v IN V /\ n u = n v ==> u = v)
     ==> tr_tensor_diagonal_unique_labelling {i:num | i < M} (tr_tensor_diagonal_separator_round_header M)
           (\h. tr_tensor_diagonal_separator_block_solution M tr_tensor_diagonal_separator_round_stat
                  (tr_tensor_diagonal_separator_round_system Q) V G p h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_RULE_EXISTS_UNIQUE) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_unique_labelling; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(fun uf ->
  SUBGOAL_THEN `!i. tr_tensor_diagonal_separator_vol (V:A->bool) (p:A->num) i <= M` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_VOL_LE]; ALL_TAC] THEN
  UNDISCH_THEN `!u v. u IN V /\ v IN V /\ (n:A->num) u = n v ==> u = v`
   (K ALL_TAC) THEN
  SUBGOAL_THEN `!i. tr_tensor_diagonal_separator_degree (V:A->bool) G {j:num | j < M} (p:A->num) i <= 4 * M`
  ASSUME_TAC THENL
   [GEN_TAC THEN TRANS_TAC LE_TRANS `4 * tr_tensor_diagonal_separator_vol (V:A->bool) (p:A->num) i` THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_DEGREE_LE; FINITE_NUMSEG_LT; LE_MULT_LCANCEL]; ALL_TAC] THEN
  ABBREV_TAC `a = \i. (f:num->num) i, tr_tensor_diagonal_separator_vol (V:A->bool) (p:A->num) i,
                      tr_tensor_diagonal_separator_degree V G {j:num | j < M} p i,
                      RESTRICTION tr_tensor_diagonal_separator_trial (tr_tensor_diagonal_separator_targets V G M p i)` THEN
  SUBGOAL_THEN `!i. i < M ==> (a:num->num#num#num#(num->num)) i IN tr_tensor_diagonal_separator_round_header M`
  ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_HEADER_IN;
      tr_tensor_diagonal_separator_round_vol_of; tr_tensor_diagonal_separator_round_deg_of;
      tr_tensor_diagonal_separator_round_targets_of; RESTRICTION_IN_CARTESIAN_PRODUCT;
      tr_tensor_diagonal_separator_trial; IN_ELIM_THM; tr_tensor_diagonal_separator_targets;
      TR_TENSOR_DIAGONAL_SEPARATOR_QUANTILE_LT; ARITH_RULE `x <= M ==> x < M + 1`];
    ALL_TAC] THEN
  EXISTS_TAC `a:num->num#num#num#(num->num)` THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`M:num`; `V:A->bool`; `G:A#num->A#num`; `p:A->num`; `Q:num`]
         TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_SOLUTION_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "a" THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_separator_round_vol_of;
      tr_tensor_diagonal_separator_round_deg_of; tr_tensor_diagonal_separator_round_targets_of;
      RESTRICTION; tr_tensor_diagonal_separator_trial; IN_ELIM_THM; ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `b:num->num#num#num#(num->num)` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:num->num#num#num#(num->num)`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  EXPAND_TAC "a" THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_TUPLE_EQ] THEN
  SUBGOAL_THEN `(b:num->num#num#num#(num->num)) i IN tr_tensor_diagonal_separator_round_header M` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_HEADER_IN] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC `\i. FST ((b:num->num#num#num#(num->num)) i)` uf) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_HEADER_IN];
    ASM_SMT_TAC[tr_tensor_diagonal_separator_round_vol_of];
    ASM_SMT_TAC[tr_tensor_diagonal_separator_round_deg_of];
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; tr_tensor_diagonal_separator_trial; IN_ELIM_THM] THEN
      X_GEN_TAC `k:num` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM;
      tr_tensor_diagonal_separator_trial;
                                tr_tensor_diagonal_separator_round_targets_of]) THEN
    COND_CASES_TAC THENL [ASM_SIMP_TAC[]; ASM_SMT_TAC[]]]));;

(* ------------------------------------------------------------------------- *)
(* The local certificate.                                                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_round_sums = new_definition
 `tr_tensor_diagonal_separator_round_sums M = tr_tensor_diagonal_separator_parent_sum_scheme M 4`;;

let tr_tensor_diagonal_separator_round_label = new_definition
 `tr_tensor_diagonal_separator_round_label M =
    tr_tensor_diagonal_separator_block_label (tr_tensor_diagonal_separator_round_sums M)
      (tr_tensor_diagonal_separator_round_header M) tr_tensor_diagonal_separator_round_stat`;;

let tr_tensor_diagonal_separator_round_merge = new_definition
 `tr_tensor_diagonal_separator_round_merge
      (r:(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num)) =
    FST (FST r)`;;

let tr_tensor_diagonal_separator_round_test = new_definition
 `tr_tensor_diagonal_separator_round_test M Q
      (e:(num#num#(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))#
         (num->(num#num#(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))#num)) <=>
    tr_tensor_diagonal_separator_block_test (tr_tensor_diagonal_separator_round_sums M)
      tr_tensor_diagonal_separator_round_stat (tr_tensor_diagonal_separator_round_system Q) e`;;

let tr_tensor_diagonal_separator_round_valid = new_definition
 `tr_tensor_diagonal_separator_round_valid M (V:A->bool) G (n:A->num) (p:A->num) Q
      (c:A->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num)) <=>
    !v. v IN V
        ==> tr_tensor_diagonal_separator_round_test M Q
              (tr_tensor_diagonal_map_env G (\u. n u,p u,c u) v)`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_LED_TYPING = prove
 (`!M (V:A->bool) G (n:A->num) (p:A->num).
     tr_tensor_diagonal_separator_led V G n p /\ (!v. v IN V ==> n v < M)
     ==> !v. v IN V ==> p v < M`,
  ASM_SMT_TAC[tr_tensor_diagonal_separator_led]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_VALID = prove
 (`!M (V:A->bool) G n p Q.
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> n v < M) /\
     (!u v. u IN V /\ v IN V /\ n u = n v ==> u = v) /\
     tr_tensor_diagonal_separator_led V G n p
     ==> tr_tensor_diagonal_unique_labelling V (tr_tensor_diagonal_separator_round_label M)
           (\c. tr_tensor_diagonal_separator_round_valid M V G n p Q c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!v. v IN V ==> (p:A->num) v < M` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_LED_TYPING]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_SOLVED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`M:num`; `4`; `tr_tensor_diagonal_separator_parent_sum_scheme M 4`;
                 `tr_tensor_diagonal_separator_round_header M`; `tr_tensor_diagonal_separator_round_stat`;
                 `tr_tensor_diagonal_separator_round_system Q`;
                 `V:A->bool`; `G:A#num->A#num`; `n:A->num`; `p:A->num`]
         TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_COMPILE) THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_SUM_SCHEME;
    TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_SYSTEM; tr_tensor_diagonal_separator_block_valid;
    tr_tensor_diagonal_separator_round_valid; tr_tensor_diagonal_separator_round_test;
    tr_tensor_diagonal_separator_round_label; tr_tensor_diagonal_separator_round_sums]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_STEP = prove
 (`!M (V:A->bool) G n p Q c.
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> n v < M) /\
     (!u v. u IN V /\ v IN V /\ n u = n v ==> u = v) /\
     tr_tensor_diagonal_separator_led V G n p /\
     (!v. v IN V ==> c v IN tr_tensor_diagonal_separator_round_label M) /\
     tr_tensor_diagonal_separator_round_valid M V G n p Q c
     ==> ?f. tr_tensor_diagonal_separator_step V G {i:num | i < M} p Q f /\
             !v. v IN V ==> tr_tensor_diagonal_separator_round_merge (c v) = f (p v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!v. v IN V ==> (p:A->num) v < M` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_LED_TYPING]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_SOLVED) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_unique_labelling; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `h0:num->num#num#num#(num->num)`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`M:num`; `4`; `tr_tensor_diagonal_separator_parent_sum_scheme M 4`;
                 `tr_tensor_diagonal_separator_round_header M`; `tr_tensor_diagonal_separator_round_stat`;
                 `tr_tensor_diagonal_separator_round_system Q`;
                 `V:A->bool`; `G:A#num->A#num`; `n:A->num`; `p:A->num`;
                 `c:A->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num)`]
         TR_TENSOR_DIAGONAL_SEPARATOR_BLOCK_VALID_SOLUTION) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_SUM_SCHEME;
    tr_tensor_diagonal_separator_round_label; tr_tensor_diagonal_separator_round_sums;
    tr_tensor_diagonal_separator_block_valid; tr_tensor_diagonal_separator_round_valid;
    tr_tensor_diagonal_separator_round_test; TR_TENSOR_DIAGONAL_SEPARATOR_RULE_STEP;
    TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_SOLUTION_IFF; tr_tensor_diagonal_separator_round_merge]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_IMAGE_SIZE = prove
 (`!f:num->(num+num+num)option.
     (!x y. f x = f y ==> x = y)
     ==> IMAGE f tr_tensor_diagonal_separator_trial HAS_SIZE 1024`,
  REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[HAS_SIZE_IMAGE_INJ; tr_tensor_diagonal_separator_trial; HAS_SIZE_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_DISJ_LM = prove
 (`DISJOINT (IMAGE tr_tensor_diagonal_separator_round_less tr_tensor_diagonal_separator_trial)
            (IMAGE tr_tensor_diagonal_separator_round_mass tr_tensor_diagonal_separator_trial)`,
  ASM_SMT_TAC[tr_tensor_diagonal_separator_round_less; tr_tensor_diagonal_separator_round_mass;
    DISJOINT; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_DISJ_LE = prove
 (`DISJOINT (IMAGE tr_tensor_diagonal_separator_round_less tr_tensor_diagonal_separator_trial)
            (IMAGE tr_tensor_diagonal_separator_round_eligible tr_tensor_diagonal_separator_trial)`,
  ASM_SMT_TAC[tr_tensor_diagonal_separator_round_less; tr_tensor_diagonal_separator_round_eligible;
    DISJOINT; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_DISJ_ME = prove
 (`DISJOINT (IMAGE tr_tensor_diagonal_separator_round_mass tr_tensor_diagonal_separator_trial)
            (IMAGE tr_tensor_diagonal_separator_round_eligible tr_tensor_diagonal_separator_trial)`,
  ASM_SMT_TAC[tr_tensor_diagonal_separator_round_mass; tr_tensor_diagonal_separator_round_eligible;
    DISJOINT; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_DART_STAT_SIZE = prove
 (`tr_tensor_diagonal_separator_round_dart_stat HAS_SIZE 3073`,
  REWRITE_TAC[tr_tensor_diagonal_separator_round_dart_stat;
    ARITH_RULE `3073 = SUC (1024 + 1024 + 1024)`; HAS_SIZE_CLAUSES] THEN
  MAP_EVERY EXISTS_TAC
   [`NONE:(num+num+num)option`;
    `IMAGE tr_tensor_diagonal_separator_round_less tr_tensor_diagonal_separator_trial UNION
     IMAGE tr_tensor_diagonal_separator_round_mass tr_tensor_diagonal_separator_trial UNION
     IMAGE tr_tensor_diagonal_separator_round_eligible tr_tensor_diagonal_separator_trial`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_SIZE_UNION THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_IMAGE_SIZE THEN
      REWRITE_TAC[tr_tensor_diagonal_separator_round_less; option_INJ; sum_INJECTIVE];
      ASM_SMT_TAC[HAS_SIZE_UNION; TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_IMAGE_SIZE;
        tr_tensor_diagonal_separator_round_mass; tr_tensor_diagonal_separator_round_eligible;
        TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_DISJ_ME];
      ASM_SMT_TAC[DISJOINT_SYM; DISJOINT_UNION; TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_DISJ_LM;
        TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_DISJ_LE]];
    REWRITE_TAC[IN_UNION; IN_IMAGE; tr_tensor_diagonal_separator_round_less; tr_tensor_diagonal_separator_round_mass;
                tr_tensor_diagonal_separator_round_eligible; option_DISTINCT]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_STAT_CARD = prove
 (`FINITE tr_tensor_diagonal_separator_round_stat /\
   CARD tr_tensor_diagonal_separator_round_stat = 3074`,
  REWRITE_TAC[GSYM HAS_SIZE; tr_tensor_diagonal_separator_round_stat; ARITH_RULE `3074 = SUC 3073`;
    HAS_SIZE_CLAUSES] THEN
  ASM_SMT_TAC[IN_IMAGE; HAS_SIZE_IMAGE_INJ; TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_DART_STAT_SIZE]);;

let tr_tensor_diagonal_separator_round_expn = new_definition
 `tr_tensor_diagonal_separator_round_expn = 1028 + 30 * 3074`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_HEADER_CARD = prove
 (`!M. FINITE (tr_tensor_diagonal_separator_round_header M) /\
       CARD (tr_tensor_diagonal_separator_round_header M) = M * (M + 1) * (4 * M + 1) * M EXP 1024`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_separator_round_header] THEN
  SUBGOAL_THEN `FINITE (cartesian_product tr_tensor_diagonal_separator_trial (\k. {j:num | j < M})) /\
                CARD (cartesian_product tr_tensor_diagonal_separator_trial (\k. {j:num | j < M})) = M EXP 1024`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; TR_TENSOR_DIAGONAL_MAP_CARD_CP; tr_tensor_diagonal_separator_trial;
             FINITE_NUMSEG_LT; CARD_NUMSEG_LT; NPRODUCT_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; CARD_CROSS; CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_CARD = prove
 (`!M. FINITE (tr_tensor_diagonal_separator_round_label M) /\
       CARD (tr_tensor_diagonal_separator_round_label M) <= (M + 2) EXP tr_tensor_diagonal_separator_round_expn`,
  GEN_TAC THEN
  MP_TAC(SPECL [`M:num`; `4`] TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_SUM_SCHEME) THEN
  REWRITE_TAC[tr_tensor_diagonal_sum_scheme] THEN
  ABBREV_TAC `X = tr_tensor_diagonal_sum_scheme_alphabet (tr_tensor_diagonal_separator_parent_sum_scheme M 4)` THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_separator_round_label;
    tr_tensor_diagonal_separator_block_label; tr_tensor_diagonal_separator_round_sums] THEN
  MP_TAC(SPEC `M:num` TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_HEADER_CARD) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_CROSS; CARD_CROSS; FINITE_CARTESIAN_PRODUCT_FINITE;
    TR_TENSOR_DIAGONAL_MAP_CARD_CP; NPRODUCT_CONST; TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_STAT_CARD;
    tr_tensor_diagonal_separator_round_expn; EXP_ADD] THEN
  MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1028 = 1 + 1 + 2 + 1024`; EXP_ADD; EXP_1] THEN
    MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THENL
     [REWRITE_TAC[EXP_2] THEN ARITH_TAC;
      REWRITE_TAC[EXP_MONO_LE] THEN ARITH_TAC];
    TRANS_TAC LE_TRANS `((M + 2) EXP 30) EXP 3074` THEN CONJ_TAC THENL
     [REWRITE_TAC[EXP_MONO_LE] THEN ASM_SMT_TAC[];
      REWRITE_TAC[EXP_EXP; LE_REFL]]]);;
