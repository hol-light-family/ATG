(* ------------------------------------------------------------------------- *)
(* Panel checker: canonical names (rooted at terminal zero) from a name      *)
(* scheme, the Euler certificate of Tensor/tr_tensor_diagonal_disk_euler.ml  *)
(* (canonical run labels of the face permutation, keys from names and        *)
(* ports), and two sum schemes for the Euler count; all checks are radius    *)
(* one. This gives the existence of panel certificates: the theorem          *)
(* TR_TENSOR_DIAGONAL_HAS_PANEL_CERT_ASSEMBLY_STEP states it itself (for     *)
(* all M and all b other than 0 a valid panel certificate with an alphabet   *)
(* of numbers); no proposition names it. Its proof cites the theorem         *)
(* TR_TENSOR_DIAGONAL_HAS_NAMES_ASSEMBLY_STEP (the existence of name and     *)
(* sum schemes), for which this file also needs                              *)
(* Tensor/tr_tensor_diagonal_separator_tree.ml.                              *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_disk_euler.ml,         *)
(* Tensor/tr_tensor_diagonal_disk_spec.ml and                                *)
(* Tensor/tr_tensor_diagonal_separator_spec.ml):                             *)
(* - Terminal indices, names, keys and ports are numbers below b, M, 8 M,    *)
(*   4; terminals are num option with the typing hypothesis that SOME i has  *)
(*   i < b. The index after i is (i + 1) MOD b (with the hypothesis          *)
(*   ~(b = 0)); in tr_tensor_diagonal_panel_checker_next_label the           *)
(*   successor of a port p is (p + 1) MOD 4.                                 *)
(* - tr_tensor_diagonal_panel_checker_runs M G t name is a record of runs    *)
(*   (Tensor/tr_tensor_diagonal_disk_euler.ml) on the darts; its validity    *)
(*   (TR_TENSOR_DIAGONAL_PANEL_CHECKER_RUNS) assumes names below M and       *)
(*   injective on V.                                                         *)
(* - The tags and the alphabet are the sets                                  *)
(*   tr_tensor_diagonal_panel_checker_tags M b and                           *)
(*   tr_tensor_diagonal_panel_checker_alphabet M b N S (tags are functions   *)
(*   on the ports with RESTRICTION, members of cartesian_product).           *)
(*   tr_tensor_diagonal_panel_checker_count P is the number of ports p < 4   *)
(*   with P p.                                                               *)
(* - Environments are those of Tensor/tr_tensor_diagonal_map.ml;             *)
(*   tr_tensor_diagonal_panel_checker_fill is a conjunction. Roots are       *)
(*   booleans (tr_tensor_diagonal_panel_checker_root t is t = SOME 0).       *)
(* - The name and sum schemes are the records of                             *)
(*   Tensor/tr_tensor_diagonal_separator_spec.ml over alphabet types X and   *)
(*   Y; the certificate tr_tensor_diagonal_panel_checker_cert M b N S is a   *)
(*   panel certificate record (Tensor/tr_tensor_diagonal_disk_spec.ml) over  *)
(*   the product alphabet type; the proof of                                 *)
(*   TR_TENSOR_DIAGONAL_HAS_PANEL_CERT_ASSEMBLY_STEP transports it to num    *)
(*   (TR_TENSOR_DIAGONAL_PANEL_CERT_TO_NUM).                                 *)
(* - The vertex sets are finite (FINITE V) and the maps valid                *)
(*   (tr_tensor_diagonal_map V G) by hypothesis.                             *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 50 of the 54 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_disk_euler.ml";;
needs "Tensor/tr_tensor_diagonal_disk_spec.ml";;
needs "Tensor/tr_tensor_diagonal_separator_tree.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Runs of the face permutation, keyed by names and ports.                   *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_panel_checker_mark = new_definition
 `tr_tensor_diagonal_panel_checker_mark (t:num option) (p:num) = if p = 0 then t else NONE`;;

let tr_tensor_diagonal_panel_checker_key = new_definition
 `tr_tensor_diagonal_panel_checker_key M (n:num) (t:num option) (p:num) =
    4 * n + p + (if tr_tensor_diagonal_panel_checker_mark t p = NONE then 4 * M else 0)`;;

let tr_tensor_diagonal_panel_checker_runs = new_definition
 `tr_tensor_diagonal_panel_checker_runs M (G:A#num->A#num) (t:A->num option) (name:A->num) =
    tr_tensor_diagonal_map_euler_mk_runs (tr_tensor_diagonal_map_euler_face G)
      (\d. tr_tensor_diagonal_panel_checker_mark (t (FST d)) (SND d))
      (\d. tr_tensor_diagonal_panel_checker_key M (name (FST d)) (t (FST d)) (SND d))`;;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_ROT_INJ = prove
 (`!x y. x < 4 /\ y < 4 /\ (x + 1) MOD 4 = (y + 1) MOD 4 ==> x = y`,
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_ROT_BACK = prove
 (`!x. x < 4 ==> ((x + 3) MOD 4 + 1) MOD 4 = x`,
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_FACE_BIJ = prove
 (`!(V:A->bool) G. tr_tensor_diagonal_map V G
     ==> BIJ (tr_tensor_diagonal_map_euler_face G) (tr_tensor_diagonal_dart V) (tr_tensor_diagonal_dart V)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map] THEN DISCH_TAC THEN
  REWRITE_TAC[BIJ; INJ; SURJ; tr_tensor_diagonal_map_euler_face; tr_tensor_diagonal_map_euler_rot] THEN
  SUBGOAL_THEN
   `!d. d IN tr_tensor_diagonal_dart (V:A->bool)
        ==> (FST ((G:A#num->A#num) d),(SND (G d) + 1) MOD 4) IN tr_tensor_diagonal_dart V`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PANEL_CHECKER_ROT_INJ; TR_TENSOR_DIAGONAL_MAP_IN_DART];
    X_GEN_TAC `e:A#num` THEN DISCH_TAC THEN
    EXISTS_TAC `(G:A#num->A#num) (FST (e:A#num),(SND e + 3) MOD 4)` THEN
    SUBGOAL_THEN `(FST (e:A#num),(SND e + 3) MOD 4) IN tr_tensor_diagonal_dart (V:A->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART];
      ALL_TAC] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PANEL_CHECKER_ROT_BACK; TR_TENSOR_DIAGONAL_MAP_IN_DART]]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_RUNS = prove
 (`!M b (V:A->bool) G t name.
     tr_tensor_diagonal_map V G /\ (!v i. v IN V /\ t v = SOME i ==> i < b) /\
     (!v. v IN V ==> name v < M) /\ (!u v. u IN V /\ v IN V /\ name u = name v ==> u = v)
     ==> tr_tensor_diagonal_map_euler_runs (8 * M) b (tr_tensor_diagonal_dart V)
           (tr_tensor_diagonal_panel_checker_runs M G t name)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_map_euler_runs; tr_tensor_diagonal_panel_checker_runs;
              tr_tensor_diagonal_map_euler_runs_perm; tr_tensor_diagonal_map_euler_runs_mark;
              tr_tensor_diagonal_map_euler_runs_key] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PANEL_CHECKER_FACE_BIJ; TR_TENSOR_DIAGONAL_MAP_IN_DART;
    tr_tensor_diagonal_panel_checker_mark; tr_tensor_diagonal_panel_checker_key]);;

let tr_tensor_diagonal_panel_checker_count_eq = new_definition
 `tr_tensor_diagonal_panel_checker_count_eq (V:A->bool) G (r:(A#num)tr_tensor_diagonal_map_euler_runs) <=>
    CARD {d | d IN tr_tensor_diagonal_dart V /\ tr_tensor_diagonal_map_euler_runs_root r d = d} + CARD V =
    CARD {d | d IN tr_tensor_diagonal_dart V /\
              (~(tr_tensor_diagonal_map_euler_runs_mark r d = NONE) \/
               tr_tensor_diagonal_map_euler_runs_key r d < tr_tensor_diagonal_map_euler_runs_key r (G d))} + 1`;;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_MARK_EQ = prove
 (`!M (G:A#num->A#num) t name v p i.
     tr_tensor_diagonal_map_euler_runs_mark (tr_tensor_diagonal_panel_checker_runs M G t name) (v,p) = SOME i <=>
     p = 0 /\ t v = SOME i`,
  SMT_TAC[tr_tensor_diagonal_panel_checker_runs; tr_tensor_diagonal_map_euler_runs_mark;
          tr_tensor_diagonal_panel_checker_mark]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_EACH_IFF = prove
 (`!M (V:A->bool) G t name i.
     (?!d. d IN tr_tensor_diagonal_dart V /\
           tr_tensor_diagonal_map_euler_runs_mark (tr_tensor_diagonal_panel_checker_runs M G t name) d = SOME i) <=>
     (?!v. v IN V /\ t v = SOME i)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EXISTS_UNIQUE; EXISTS_PAIR_THM; FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_PANEL_CHECKER_MARK_EQ;
              TR_TENSOR_DIAGONAL_MAP_IN_DART; PAIR_EQ] THEN
  MESON_TAC[ARITH_RULE `0 < 4`]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_AUX = prove
 (`!M b (V:A->bool) G t name r.
     ~(b = 0) /\ FINITE V /\ tr_tensor_diagonal_map V G /\ (!v i. v IN V /\ t v = SOME i ==> i < b) /\
     (!v. v IN V ==> name v < M) /\ (!u v. u IN V /\ v IN V /\ name u = name v ==> u = v) /\
     tr_tensor_diagonal_map_preconn V G /\
     (!i. i < b ==> ?!v. v IN V /\ t v = SOME i) /\
     (!v. v IN V /\ ~(t v = NONE) ==> G (v,0) = (v,0)) /\
     (!i. i < b ==> r i IN V /\ t (r i) = SOME i)
     ==> (tr_tensor_diagonal_map_disk V G (list_of_seq (\i. (r i,0)) b) <=>
          tr_tensor_diagonal_panel_checker_count_eq V G (tr_tensor_diagonal_panel_checker_runs M G t name) /\
          tr_tensor_diagonal_map_euler_runs_ordered b (tr_tensor_diagonal_dart V)
            (tr_tensor_diagonal_panel_checker_runs M G t name))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_euler_runs (8 * M) b (tr_tensor_diagonal_dart (V:A->bool))
                  (tr_tensor_diagonal_panel_checker_runs M (G:A#num->A#num) t name)` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PANEL_CHECKER_RUNS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_EULER_NET_CRITERION_RUNS;
    tr_tensor_diagonal_map_euler_net_boundary;
    tr_tensor_diagonal_panel_checker_count_eq; tr_tensor_diagonal_map_euler_net;
      TR_TENSOR_DIAGONAL_MAP_IN_DART;
    tr_tensor_diagonal_panel_checker_runs; tr_tensor_diagonal_map_euler_runs_perm;
    TR_TENSOR_DIAGONAL_PANEL_CHECKER_MARK_EQ]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_CRITERION = prove
 (`!M b (V:A->bool) G t name.
     ~(b = 0) /\ FINITE V /\ tr_tensor_diagonal_map V G /\ (!v i. v IN V /\ t v = SOME i ==> i < b) /\
     (!v. v IN V ==> name v < M) /\ (!u v. u IN V /\ v IN V /\ name u = name v ==> u = v) /\
     (?!v. v IN V /\ t v = SOME 0) /\ tr_tensor_diagonal_map_preconn V G
     ==> (tr_tensor_diagonal_map_panel b V G t <=>
          (!v. v IN V /\ ~(t v = NONE) ==> G (v,0) = (v,0)) /\
          tr_tensor_diagonal_panel_checker_count_eq V G (tr_tensor_diagonal_panel_checker_runs M G t name) /\
          tr_tensor_diagonal_map_euler_runs_ordered b (tr_tensor_diagonal_dart V)
            (tr_tensor_diagonal_panel_checker_runs M G t name))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_map_panel] THEN
   ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PANEL_CHECKER_AUX];
    STRIP_TAC THEN
    SUBGOAL_THEN `!i. i < b ==> ?!v. v IN (V:A->bool) /\ (t:A->num option) v = SOME i` ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBST1_TAC(SYM(SPEC_ALL TR_TENSOR_DIAGONAL_PANEL_CHECKER_EACH_IFF)) THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_ORDERED_EACH THEN
      MAP_EVERY EXISTS_TAC [`8 * M`; `b:num`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PANEL_CHECKER_RUNS THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_PANEL_CHECKER_EACH_IFF]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_map_panel] THEN
    X_GEN_TAC `r:num->A` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PANEL_CHECKER_AUX) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Local data and checks.                                                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_panel_checker_count = new_definition
 `tr_tensor_diagonal_panel_checker_count (P:num->bool) = CARD {p:num | p < 4 /\ P p}`;;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_COUNT_LE = prove
 (`!P. tr_tensor_diagonal_panel_checker_count P <= 4`,
  ASM_SMT_TAC[tr_tensor_diagonal_panel_checker_count; CARD_SUBSET; FINITE_NUMSEG_LT;
    CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_SUM_COUNT = prove
 (`!(V:A->bool) P.
     FINITE V
     ==> nsum V (\v. tr_tensor_diagonal_panel_checker_count (\p. P (v,p))) =
         CARD {d | d IN tr_tensor_diagonal_dart V /\ P d}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_panel_checker_count] THEN
  SUBGOAL_THEN `FINITE {d | d IN tr_tensor_diagonal_dart (V:A->bool) /\ P d}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FINITE_DART]; ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_EQ_NSUM] THEN
  MP_TAC(ISPECL [`FST:A#num->A`; `\d:A#num. 1`; `{d | d IN tr_tensor_diagonal_dart (V:A->bool) /\ P d}`;
                 `V:A->bool`] NSUM_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; TR_TENSOR_DIAGONAL_MAP_IN_DART] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `v:A` THEN DISCH_TAC THEN
  BETA_TAC THEN
  SUBGOAL_THEN `{x | x IN {d | d IN tr_tensor_diagonal_dart (V:A->bool) /\ P d} /\ FST x = v} =
                IMAGE (\p. (v:A),p) {p | p < 4 /\ P (v,p)}` SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {p | p < 4 /\ (P:A#num->bool) (v,p)}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:num | p < 4}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[CARD_EQ_NSUM; FINITE_IMAGE; CARD_IMAGE_INJ]);;

let tr_tensor_diagonal_panel_checker_tags = new_definition
 `tr_tensor_diagonal_panel_checker_tags M b =
    cartesian_product tr_tensor_diagonal_port (\p. tr_tensor_diagonal_map_euler_runs_Label (8 * M) b)`;;

let tr_tensor_diagonal_panel_checker_code = new_definition
 `tr_tensor_diagonal_panel_checker_code M (d:(num option#num#(num->num#num#num option))#num) =
    tr_tensor_diagonal_panel_checker_key M (FST (SND (FST d))) (FST (FST d)) (SND d)`;;

let tr_tensor_diagonal_panel_checker_next_label = new_definition
 `tr_tensor_diagonal_panel_checker_next_label
     (e:(num option#num#(num->num#num#num option))#(num->(num option#num#(num->num#num#num option))#num)) p =
    SND (SND (FST (SND e p))) ((SND (SND e p) + 1) MOD 4)`;;

let tr_tensor_diagonal_panel_checker_generate = new_definition
 `tr_tensor_diagonal_panel_checker_generate M
     (e:(num option#num#(num->num#num#num option))#(num->(num option#num#(num->num#num#num option))#num)) <=>
    !p. p < 4
        ==> tr_tensor_diagonal_map_euler_runs_check (tr_tensor_diagonal_panel_checker_code M (FST e,p))
              (tr_tensor_diagonal_panel_checker_mark (FST (FST e)) p) (SND (SND (FST e)) p)
              (tr_tensor_diagonal_panel_checker_next_label e p)`;;

let tr_tensor_diagonal_panel_checker_left = new_definition
 `tr_tensor_diagonal_panel_checker_left M
     (e:(num option#num#(num->num#num#num option))#(num->(num option#num#(num->num#num#num option))#num)) =
    tr_tensor_diagonal_panel_checker_count
      (\p. FST (SND (SND (FST e)) p) = tr_tensor_diagonal_panel_checker_code M (FST e,p)) + 1`;;

let tr_tensor_diagonal_panel_checker_right = new_definition
 `tr_tensor_diagonal_panel_checker_right M
     (e:(num option#num#(num->num#num#num option))#(num->(num option#num#(num->num#num#num option))#num)) =
    tr_tensor_diagonal_panel_checker_count
      (\p. ~(tr_tensor_diagonal_panel_checker_mark (FST (FST e)) p = NONE) \/
           tr_tensor_diagonal_panel_checker_code M (FST e,p) < tr_tensor_diagonal_panel_checker_code M (SND e p))`;;

let tr_tensor_diagonal_panel_checker_verify = new_definition
 `tr_tensor_diagonal_panel_checker_verify M b
     (e:(num option#num#(num->num#num#num option))#(num->(num option#num#(num->num#num#num option))#num)) <=>
    (~(FST (FST e) = NONE)
     ==> tr_tensor_diagonal_panel_checker_code M (SND e 0) = tr_tensor_diagonal_panel_checker_code M (FST e,0)) /\
    (!p i. p < 4 /\ tr_tensor_diagonal_panel_checker_mark (FST (FST e)) p = SOME i
           ==> SND (SND (tr_tensor_diagonal_panel_checker_next_label e p)) = SOME ((i + 1) MOD b))`;;

let tr_tensor_diagonal_panel_checker_view = new_definition
 `tr_tensor_diagonal_panel_checker_view (G:A#num->A#num) (t:A->num option) (name:A->num)
     (c:A->num->num#num#num option) v =
    tr_tensor_diagonal_map_env G (\x. t x,name x,c x) v`;;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_PERM_EQ = prove
 (`!M (G:A#num->A#num) t name.
     tr_tensor_diagonal_map_euler_runs_perm (tr_tensor_diagonal_panel_checker_runs M G t name) =
     tr_tensor_diagonal_map_euler_face G`,
  REWRITE_TAC[tr_tensor_diagonal_panel_checker_runs; tr_tensor_diagonal_map_euler_runs_perm]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_FACE_IN = prove
 (`!(V:A->bool) G d. tr_tensor_diagonal_map V G /\ d IN tr_tensor_diagonal_dart V
     ==> tr_tensor_diagonal_map_euler_face G d IN tr_tensor_diagonal_dart V`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PANEL_CHECKER_FACE_BIJ; BIJ; INJ]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_GENERATE_VIEW = prove
 (`!M (G:A#num->A#num) t name c v.
     tr_tensor_diagonal_panel_checker_generate M (tr_tensor_diagonal_panel_checker_view G t name c v) <=>
     !p. p < 4
         ==> tr_tensor_diagonal_map_euler_runs_check
               (tr_tensor_diagonal_map_euler_runs_key (tr_tensor_diagonal_panel_checker_runs M G t name) (v,p))
               (tr_tensor_diagonal_map_euler_runs_mark (tr_tensor_diagonal_panel_checker_runs M G t name) (v,p))
               (c v p)
               (c (FST (tr_tensor_diagonal_map_euler_face G (v,p))) (SND (tr_tensor_diagonal_map_euler_face G (v,p))))`,
  ASM_SIMP_TAC[tr_tensor_diagonal_panel_checker_generate; tr_tensor_diagonal_panel_checker_view;
    tr_tensor_diagonal_panel_checker_code; tr_tensor_diagonal_panel_checker_next_label;
    tr_tensor_diagonal_panel_checker_runs; tr_tensor_diagonal_map_euler_runs_key;
    tr_tensor_diagonal_map_euler_runs_mark; TR_TENSOR_DIAGONAL_MAP_ENV_SELF;
    tr_tensor_diagonal_map_euler_face; tr_tensor_diagonal_map_euler_rot;
    TR_TENSOR_DIAGONAL_MAP_ENV_NBR]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_GENERATE_IFF = prove
 (`!M b (V:A->bool) G t name c.
     tr_tensor_diagonal_map V G /\ (!v i. v IN V /\ t v = SOME i ==> i < b) /\
     (!v. v IN V ==> name v < M) /\ (!u v. u IN V /\ v IN V /\ name u = name v ==> u = v) /\
     (!v. v IN V ==> c v IN tr_tensor_diagonal_panel_checker_tags M b)
     ==> ((!v. v IN V
               ==> tr_tensor_diagonal_panel_checker_generate M (tr_tensor_diagonal_panel_checker_view G t name c v)) <=>
          !v p. v IN V /\ p < 4
                ==> c v p = tr_tensor_diagonal_map_euler_runs_label (tr_tensor_diagonal_panel_checker_runs M G t name) (v,p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_euler_runs (8 * M) b (tr_tensor_diagonal_dart (V:A->bool))
                  (tr_tensor_diagonal_panel_checker_runs M (G:A#num->A#num) t name)` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PANEL_CHECKER_RUNS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `!u v. u IN (V:A->bool) /\ v IN V /\ (name:A->num) u = name v ==> u = v` THEN
  DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_PANEL_CHECKER_GENERATE_VIEW] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`8 * M`; `b:num`; `tr_tensor_diagonal_dart (V:A->bool)`;
                   `tr_tensor_diagonal_panel_checker_runs M (G:A#num->A#num) t name`;
                   `\d:A#num. (c:A->num->num#num#num option) (FST d) (SND d)`]
      TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_UNIQUE) THEN
    ASM_REWRITE_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_MAP_IN_DART; TR_TENSOR_DIAGONAL_PANEL_CHECKER_PERM_EQ] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    DISCH_TAC THEN X_GEN_TAC `v:A` THEN DISCH_TAC THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `(v:A),(p:num)`] TR_TENSOR_DIAGONAL_PANEL_CHECKER_FACE_IN) THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`8 * M`; `b:num`; `tr_tensor_diagonal_dart (V:A->bool)`;
                   `tr_tensor_diagonal_panel_checker_runs M (G:A#num->A#num) t name`; `(v:A),(p:num)`]
      TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_VALID) THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; TR_TENSOR_DIAGONAL_PANEL_CHECKER_PERM_EQ]]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_GEN_UNIQUE = prove
 (`!M b (V:A->bool) G t name.
     tr_tensor_diagonal_map V G /\ (!v i. v IN V /\ t v = SOME i ==> i < b) /\
     (!v. v IN V ==> name v < M) /\ (!u v. u IN V /\ v IN V /\ name u = name v ==> u = v)
     ==> tr_tensor_diagonal_unique_labelling V (tr_tensor_diagonal_panel_checker_tags M b)
           (\c. !v. v IN V ==> tr_tensor_diagonal_panel_checker_generate M (tr_tensor_diagonal_panel_checker_view G t name c v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_euler_runs (8 * M) b (tr_tensor_diagonal_dart (V:A->bool))
                  (tr_tensor_diagonal_panel_checker_runs M (G:A#num->A#num) t name)` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PANEL_CHECKER_RUNS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_unique_labelling] THEN
  EXISTS_TAC `\v:A. RESTRICTION tr_tensor_diagonal_port
                (\p. tr_tensor_diagonal_map_euler_runs_label
                       (tr_tensor_diagonal_panel_checker_runs M (G:A#num->A#num) t name) (v,p))` THEN
  SUBGOAL_THEN
   `!v:A. v IN V
          ==> RESTRICTION tr_tensor_diagonal_port
                (\p. tr_tensor_diagonal_map_euler_runs_label
                       (tr_tensor_diagonal_panel_checker_runs M (G:A#num->A#num) t name) (v,p)) IN
              tr_tensor_diagonal_panel_checker_tags M b` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_panel_checker_tags; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_LABEL_IN THEN
    EXISTS_TAC `tr_tensor_diagonal_dart (V:A->bool)` THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART] THEN
    UNDISCH_TAC `(i:num) IN tr_tensor_diagonal_port` THEN REWRITE_TAC[tr_tensor_diagonal_port; IN_ELIM_THM];
    ALL_TAC] THEN
  BETA_TAC THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_DIAGONAL_PANEL_CHECKER_GENERATE_IFF o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[RESTRICTION; tr_tensor_diagonal_port; IN_ELIM_THM];
    X_GEN_TAC `c:A->num->num#num#num option` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PANEL_CHECKER_GENERATE_IFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `p:num` THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(p:num) IN tr_tensor_diagonal_port` THEN REWRITE_TAC[tr_tensor_diagonal_port; IN_ELIM_THM];
      UNDISCH_TAC `!v:A. v IN V ==> (c:A->num->num#num#num option) v IN tr_tensor_diagonal_panel_checker_tags M b` THEN
      ASM_SIMP_TAC[tr_tensor_diagonal_panel_checker_tags; cartesian_product; IN_ELIM_THM;
        EXTENSIONAL]]]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_RUNS_KEY_INJ = prove
 (`!M b (D:A->bool) r d e.
     tr_tensor_diagonal_map_euler_runs M b D r /\ d IN D /\ e IN D /\
     tr_tensor_diagonal_map_euler_runs_key r d = tr_tensor_diagonal_map_euler_runs_key r e
     ==> d = e`,
  REWRITE_TAC[tr_tensor_diagonal_map_euler_runs] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_COUNT_CONG = prove
 (`!P Q. (!p. p < 4 ==> (P p <=> Q p))
         ==> tr_tensor_diagonal_panel_checker_count P = tr_tensor_diagonal_panel_checker_count Q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_panel_checker_count] THEN
  AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_VERIFY_VIEW = prove
 (`!M b (G:A#num->A#num) t name c v.
     tr_tensor_diagonal_panel_checker_verify M b (tr_tensor_diagonal_panel_checker_view G t name c v) <=>
     (~(t v = NONE)
      ==> tr_tensor_diagonal_map_euler_runs_key (tr_tensor_diagonal_panel_checker_runs M G t name) (G (v,0)) =
          tr_tensor_diagonal_map_euler_runs_key (tr_tensor_diagonal_panel_checker_runs M G t name) (v,0)) /\
     (!p i. p < 4 /\
            tr_tensor_diagonal_map_euler_runs_mark (tr_tensor_diagonal_panel_checker_runs M G t name) (v,p) = SOME i
            ==> SND (SND (c (FST (tr_tensor_diagonal_map_euler_face G (v,p)))
                            (SND (tr_tensor_diagonal_map_euler_face G (v,p))))) = SOME ((i + 1) MOD b))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[tr_tensor_diagonal_panel_checker_verify; tr_tensor_diagonal_panel_checker_view;
    tr_tensor_diagonal_panel_checker_code; tr_tensor_diagonal_panel_checker_next_label;
    tr_tensor_diagonal_panel_checker_runs; tr_tensor_diagonal_map_euler_runs_key;
    tr_tensor_diagonal_map_euler_runs_mark; TR_TENSOR_DIAGONAL_MAP_ENV_SELF;
    tr_tensor_diagonal_map_euler_face; tr_tensor_diagonal_map_euler_rot;
    TR_TENSOR_DIAGONAL_MAP_ENV_NBR; ARITH_RULE `0 < 4`] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_ENV_NBR]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_VERIFY = prove
 (`!M b (V:A->bool) G t name c.
     ~(b = 0) /\ FINITE V /\ tr_tensor_diagonal_map V G /\ (!v i. v IN V /\ t v = SOME i ==> i < b) /\
     (!v. v IN V ==> name v < M) /\ (!u v. u IN V /\ v IN V /\ name u = name v ==> u = v) /\
     (?!v. v IN V /\ t v = SOME 0) /\ tr_tensor_diagonal_map_preconn V G /\
     (!v. v IN V ==> c v IN tr_tensor_diagonal_panel_checker_tags M b) /\
     (!v. v IN V ==> tr_tensor_diagonal_panel_checker_generate M (tr_tensor_diagonal_panel_checker_view G t name c v))
     ==> (tr_tensor_diagonal_map_panel b V G t <=>
          (!v. v IN V ==> tr_tensor_diagonal_panel_checker_verify M b (tr_tensor_diagonal_panel_checker_view G t name c v)) /\
          nsum V (\v. tr_tensor_diagonal_panel_checker_left M (tr_tensor_diagonal_panel_checker_view G t name c v)) =
          nsum V (\v. tr_tensor_diagonal_panel_checker_right M (tr_tensor_diagonal_panel_checker_view G t name c v)) + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_euler_runs (8 * M) b (tr_tensor_diagonal_dart (V:A->bool))
                  (tr_tensor_diagonal_panel_checker_runs M (G:A#num->A#num) t name)` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PANEL_CHECKER_RUNS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v p. v IN (V:A->bool) /\ p < 4
          ==> (c:A->num->num#num#num option) v p =
              tr_tensor_diagonal_map_euler_runs_label (tr_tensor_diagonal_panel_checker_runs M (G:A#num->A#num) t name) (v,p)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PANEL_CHECKER_GENERATE_IFF) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PANEL_CHECKER_CRITERION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `!u v. u IN (V:A->bool) /\ v IN V /\ (name:A->num) u = name v ==> u = v` THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `!v p. v IN (V:A->bool) /\ p < 4
          ==> (c:A->num->num#num#num option) (FST (tr_tensor_diagonal_map_euler_face (G:A#num->A#num) (v,p)))
                (SND (tr_tensor_diagonal_map_euler_face G (v,p))) =
              tr_tensor_diagonal_map_euler_runs_label (tr_tensor_diagonal_panel_checker_runs M G t name)
                (tr_tensor_diagonal_map_euler_runs_perm (tr_tensor_diagonal_panel_checker_runs M G t name) (v,p))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PANEL_CHECKER_PERM_EQ;
                TR_TENSOR_DIAGONAL_PANEL_CHECKER_FACE_IN; TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!v. v IN V ==> tr_tensor_diagonal_panel_checker_verify M b
                      (tr_tensor_diagonal_panel_checker_view (G:A#num->A#num) t name c v)) <=>
    (!v. v IN (V:A->bool) /\ ~(t v = NONE) ==> G (v,0) = (v,0)) /\
    tr_tensor_diagonal_map_euler_runs_ordered b (tr_tensor_diagonal_dart V)
      (tr_tensor_diagonal_panel_checker_runs M G t name)` SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PANEL_CHECKER_VERIFY_VIEW;
     tr_tensor_diagonal_map_euler_runs_ordered;
     FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_MAP_IN_DART; TR_TENSOR_DIAGONAL_PANEL_CHECKER_RUNS_KEY_INJ;
     tr_tensor_diagonal_map];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nsum (V:A->bool) (\v. tr_tensor_diagonal_panel_checker_left M (tr_tensor_diagonal_panel_checker_view G t name c v)) =
    nsum V (\v. tr_tensor_diagonal_panel_checker_count
                  (\p. tr_tensor_diagonal_map_euler_runs_root (tr_tensor_diagonal_panel_checker_runs M G t name) (v,p) =
                       (v,p)) + 1)` SUBST1_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN ASM_SMT_TAC[tr_tensor_diagonal_panel_checker_left; EQ_ADD_RCANCEL;
     TR_TENSOR_DIAGONAL_PANEL_CHECKER_COUNT_CONG; tr_tensor_diagonal_panel_checker_view;
     tr_tensor_diagonal_panel_checker_code; TR_TENSOR_DIAGONAL_MAP_ENV_SELF;
     TR_TENSOR_DIAGONAL_MAP_EULER_RUNS_AT_ROOT; TR_TENSOR_DIAGONAL_MAP_IN_DART;
     tr_tensor_diagonal_panel_checker_runs; tr_tensor_diagonal_map_euler_runs_key];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nsum (V:A->bool) (\v. tr_tensor_diagonal_panel_checker_right M (tr_tensor_diagonal_panel_checker_view G t name c v)) =
    nsum V (\v. tr_tensor_diagonal_panel_checker_count
                  (\p. ~(tr_tensor_diagonal_map_euler_runs_mark (tr_tensor_diagonal_panel_checker_runs M G t name) (v,p) =
                         NONE) \/
                       tr_tensor_diagonal_map_euler_runs_key (tr_tensor_diagonal_panel_checker_runs M G t name) (v,p) <
                       tr_tensor_diagonal_map_euler_runs_key (tr_tensor_diagonal_panel_checker_runs M G t name)
                         (G (v,p))))` SUBST1_TAC THENL
   [ASM_SMT_TAC[NSUM_EQ; tr_tensor_diagonal_panel_checker_right;
     TR_TENSOR_DIAGONAL_PANEL_CHECKER_COUNT_CONG; tr_tensor_diagonal_panel_checker_view;
     tr_tensor_diagonal_panel_checker_code; TR_TENSOR_DIAGONAL_MAP_ENV_SELF;
     tr_tensor_diagonal_panel_checker_runs; tr_tensor_diagonal_map_euler_runs_key;
     tr_tensor_diagonal_map_euler_runs_mark; TR_TENSOR_DIAGONAL_MAP_ENV_NBR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_ADD; NSUM_CONST; MULT_CLAUSES] THEN
  MP_TAC(ISPECL [`V:A->bool`;
    `\d:A#num. tr_tensor_diagonal_map_euler_runs_root (tr_tensor_diagonal_panel_checker_runs M G t name) d = d`]
    TR_TENSOR_DIAGONAL_PANEL_CHECKER_SUM_COUNT) THEN
  MP_TAC(ISPECL [`V:A->bool`;
    `\d:A#num. ~(tr_tensor_diagonal_map_euler_runs_mark (tr_tensor_diagonal_panel_checker_runs M G t name) d = NONE) \/
               tr_tensor_diagonal_map_euler_runs_key (tr_tensor_diagonal_panel_checker_runs M G t name) d <
               tr_tensor_diagonal_map_euler_runs_key (tr_tensor_diagonal_panel_checker_runs M G t name)
                 ((G:A#num->A#num) d)`]
    TR_TENSOR_DIAGONAL_PANEL_CHECKER_SUM_COUNT) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_panel_checker_count_eq]);;

(* ------------------------------------------------------------------------- *)
(* The certificate.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_panel_checker_alphabet = new_definition
 `tr_tensor_diagonal_panel_checker_alphabet M b (N:(X)tr_tensor_diagonal_name_scheme) (S:(Y)tr_tensor_diagonal_sum_scheme) =
    tr_tensor_diagonal_name_scheme_alphabet N CROSS tr_tensor_diagonal_panel_checker_tags M b CROSS
    tr_tensor_diagonal_sum_scheme_alphabet S CROSS tr_tensor_diagonal_sum_scheme_alphabet S`;;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_LABEL_CARD = prove
 (`!K b. FINITE (tr_tensor_diagonal_map_euler_runs_Label K b) /\
         CARD (tr_tensor_diagonal_map_euler_runs_Label K b) <= K * K * (b + 1)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map_euler_runs_Label K b SUBSET
                {k:num | k < K} CROSS {n:num | n < K} CROSS (NONE INSERT IMAGE SOME {i:num | i < b})`
  ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_map_euler_runs_Label; SUBSET; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IN_CROSS; IN_ELIM_THM; IN_INSERT; IN_IMAGE] THEN
    MP_TAC(ISPEC `m:num option` (cases "option")) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE ({k:num | k < K} CROSS {n:num | n < K} CROSS (NONE INSERT IMAGE SOME {i:num | i < b})) /\
                CARD ({k:num | k < K} CROSS {n:num | n < K} CROSS (NONE INSERT IMAGE SOME {i:num | i < b})) =
                K * K * (b + 1)` STRIP_ASSUME_TAC THENL
   [SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; FINITE_INSERT; FINITE_IMAGE; CARD_CROSS; CARD_CLAUSES;
      CARD_NUMSEG_LT; IN_IMAGE; distinctness "option"; CARD_IMAGE_INJ; injectivity "option"] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_SUBSET; CARD_SUBSET]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_TAGS_CARD = prove
 (`!M b. FINITE (tr_tensor_diagonal_panel_checker_tags M b) /\
         CARD (tr_tensor_diagonal_panel_checker_tags M b) <= ((8 * M) * (8 * M) * (b + 1)) EXP 4`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_panel_checker_tags] THEN
  MP_TAC(SPECL [`8 * M`; `b:num`] TR_TENSOR_DIAGONAL_PANEL_CHECKER_LABEL_CARD) THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `tr_tensor_diagonal_port` THEN
    REWRITE_TAC[tr_tensor_diagonal_port; FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_CARD_CP; tr_tensor_diagonal_port; FINITE_NUMSEG_LT;
               NPRODUCT_CONST; CARD_NUMSEG_LT; EXP_MONO_LE_IMP]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_CARD_ARITH = prove
 (`!M b x y z. x <= (M + 2) EXP 10 /\ y <= ((8 * M) * (8 * M) * (b + 1)) EXP 4 /\ z <= (M + 5 + 2) EXP 10
     ==> x * y * z * z <= (M + b + 2) EXP 1000`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC `u = M + b + 2` THEN
  SUBGOAL_THEN `2 <= u /\ M + 2 <= u /\ b + 1 <= u /\ M <= u` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `8 * u <= u EXP 4` ASSUME_TAC THENL
   [SUBGOAL_THEN `8 <= u EXP 3` ASSUME_TAC THENL
     [MP_TAC(SPECL [`2`; `u:num`; `3`] EXP_MONO_LE_IMP) THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `u EXP 4 = u EXP 3 * u` SUBST1_TAC THENL
     [REWRITE_TAC[ARITH_RULE `4 = 3 + 1`; EXP_ADD; EXP_1]; ALL_TAC] THEN
    MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS `u EXP 10 * (u EXP 4 * u EXP 4 * u EXP 1) EXP 4 * (u EXP 4) EXP 10 * (u EXP 4)
    EXP 10` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN ASM_SMT_TAC[LE_MULT2; LE_TRANS; EXP_MONO_LE_IMP];
    ASM_SMT_TAC[EXP_ADD; EXP_EXP; LE_EXP]]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_CARD = prove
 (`!M b (N:(X)tr_tensor_diagonal_name_scheme) (S:(Y)tr_tensor_diagonal_sum_scheme).
     tr_tensor_diagonal_name_scheme M N /\ tr_tensor_diagonal_sum_scheme M 5 S
     ==> FINITE (tr_tensor_diagonal_panel_checker_alphabet M b N S) /\
         CARD (tr_tensor_diagonal_panel_checker_alphabet M b N S) <= (M + b + 2) EXP 1000`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1) o
    GEN_REWRITE_RULE I [tr_tensor_diagonal_name_scheme]) THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1) o
    GEN_REWRITE_RULE I [tr_tensor_diagonal_sum_scheme]) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PANEL_CHECKER_TAGS_CARD;
               tr_tensor_diagonal_panel_checker_alphabet; FINITE_CROSS; CARD_CROSS;
               TR_TENSOR_DIAGONAL_PANEL_CHECKER_CARD_ARITH]);;

let tr_tensor_diagonal_panel_checker_root = new_definition
 `tr_tensor_diagonal_panel_checker_root (t:num option) <=> t = SOME 0`;;

let tr_tensor_diagonal_panel_checker_project = new_definition
 `tr_tensor_diagonal_panel_checker_project (N:(X)tr_tensor_diagonal_name_scheme)
     (e:(num option#X#(num->num#num#num option)#Y#Y)#(num->(num option#X#(num->num#num#num option)#Y#Y)#num)) =
    tr_tensor_diagonal_env_map
      (\x:num option#X#(num->num#num#num option)#Y#Y.
         FST x,tr_tensor_diagonal_name_scheme_name N (FST (SND x)),FST (SND (SND x))) e`;;

let tr_tensor_diagonal_panel_checker_fill = new_definition
 `tr_tensor_diagonal_panel_checker_fill M (N:(X)tr_tensor_diagonal_name_scheme) (S:(Y)tr_tensor_diagonal_sum_scheme)
     (e:(num option#X#(num->num#num#num option)#Y#Y)#(num->(num option#X#(num->num#num#num option)#Y#Y)#num)) <=>
    tr_tensor_diagonal_name_scheme_test N
      (tr_tensor_diagonal_env_map (\x:num option#X#(num->num#num#num option)#Y#Y. FST (SND x)) e)
      (tr_tensor_diagonal_panel_checker_root (FST (FST e))) /\
    tr_tensor_diagonal_panel_checker_generate M (tr_tensor_diagonal_panel_checker_project N e) /\
    tr_tensor_diagonal_sum_scheme_test S
      (tr_tensor_diagonal_env_map (\x:num option#X#(num->num#num#num option)#Y#Y. FST (SND (SND (SND x)))) e)
      (tr_tensor_diagonal_panel_checker_root (FST (FST e)))
      (tr_tensor_diagonal_panel_checker_left M (tr_tensor_diagonal_panel_checker_project N e)) /\
    tr_tensor_diagonal_sum_scheme_test S
      (tr_tensor_diagonal_env_map (\x:num option#X#(num->num#num#num option)#Y#Y. SND (SND (SND (SND x)))) e)
      (tr_tensor_diagonal_panel_checker_root (FST (FST e)))
      (tr_tensor_diagonal_panel_checker_right M (tr_tensor_diagonal_panel_checker_project N e))`;;

let tr_tensor_diagonal_panel_checker_accept = new_definition
 `tr_tensor_diagonal_panel_checker_accept M b (N:(X)tr_tensor_diagonal_name_scheme) (S:(Y)tr_tensor_diagonal_sum_scheme)
     (e:(num option#X#(num->num#num#num option)#Y#Y)#(num->(num option#X#(num->num#num#num option)#Y#Y)#num)) <=>
    tr_tensor_diagonal_panel_checker_verify M b (tr_tensor_diagonal_panel_checker_project N e) /\
    tr_tensor_diagonal_sum_scheme_total S (FST (SND (SND (SND (FST e))))) =
    tr_tensor_diagonal_sum_scheme_total S (SND (SND (SND (SND (FST e))))) + 1`;;

let tr_tensor_diagonal_panel_checker_loc = new_definition
 `tr_tensor_diagonal_panel_checker_loc (G:A#num->A#num) (t:A->num option)
     (c:A->X#(num->num#num#num option)#Y#Y) v =
    tr_tensor_diagonal_map_env G (\x. t x,c x) v`;;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_FILL_LOC = prove
 (`!M (N:(X)tr_tensor_diagonal_name_scheme) (S:(Y)tr_tensor_diagonal_sum_scheme) (G:A#num->A#num) t c v.
     tr_tensor_diagonal_panel_checker_fill M N S (tr_tensor_diagonal_panel_checker_loc G t c v) <=>
     tr_tensor_diagonal_name_scheme_test N (tr_tensor_diagonal_map_env G (\x. FST (c x)) v) (t v = SOME 0) /\
     tr_tensor_diagonal_panel_checker_generate M
       (tr_tensor_diagonal_panel_checker_view G t (\x. tr_tensor_diagonal_name_scheme_name N (FST (c x)))
          (\x. FST (SND (c x))) v) /\
     tr_tensor_diagonal_sum_scheme_test S (tr_tensor_diagonal_map_env G (\x. FST (SND (SND (c x)))) v) (t v = SOME 0)
       (tr_tensor_diagonal_panel_checker_left M
          (tr_tensor_diagonal_panel_checker_view G t (\x. tr_tensor_diagonal_name_scheme_name N (FST (c x)))
             (\x. FST (SND (c x))) v)) /\
     tr_tensor_diagonal_sum_scheme_test S (tr_tensor_diagonal_map_env G (\x. SND (SND (SND (c x)))) v) (t v = SOME 0)
       (tr_tensor_diagonal_panel_checker_right M
          (tr_tensor_diagonal_panel_checker_view G t (\x. tr_tensor_diagonal_name_scheme_name N (FST (c x)))
             (\x. FST (SND (c x))) v))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_panel_checker_fill; tr_tensor_diagonal_panel_checker_loc;
              tr_tensor_diagonal_panel_checker_project; tr_tensor_diagonal_panel_checker_view;
              tr_tensor_diagonal_panel_checker_root; TR_TENSOR_DIAGONAL_MAP_ENV_MAP; TR_TENSOR_DIAGONAL_MAP_ENV_SELF]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_VIEW_CONG = prove
 (`!(V:A->bool) G t name name' c c' v.
     tr_tensor_diagonal_map V G /\ v IN V /\ (!u. u IN V ==> name u = name' u /\ c u = c' u)
     ==> tr_tensor_diagonal_panel_checker_view G t name c v = tr_tensor_diagonal_panel_checker_view G t name' c' v`,
  ASM_SMT_TAC[tr_tensor_diagonal_panel_checker_view; TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ENV_CONGR]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_FILL_UNIQUE = prove
 (`!M b (N:(X)tr_tensor_diagonal_name_scheme) (S:(Y)tr_tensor_diagonal_sum_scheme) (V:A->bool) G t.
     ~(b = 0) /\ tr_tensor_diagonal_name_scheme M N /\ tr_tensor_diagonal_sum_scheme M 5 S /\
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v i. v IN V /\ t v = SOME i ==> i < b) /\
     (?!v. v IN V /\ t v = SOME 0) /\ CARD V <= M /\ tr_tensor_diagonal_map_preconn V G
     ==> tr_tensor_diagonal_unique_labelling V (tr_tensor_diagonal_panel_checker_alphabet M b N S)
           (\c. !v. v IN V ==> tr_tensor_diagonal_panel_checker_fill M N S (tr_tensor_diagonal_panel_checker_loc G t c v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_PANEL_CHECKER_FILL_LOC] THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(REWRITE_RULE[tr_tensor_diagonal_name_scheme]
    (ASSUME `tr_tensor_diagonal_name_scheme M (N:(X)tr_tensor_diagonal_name_scheme)`))))) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`M:num`; `N:(X)tr_tensor_diagonal_name_scheme`; `V:A->bool`; `G:A#num->A#num`;
                 `\v:A. (t:A->num option) v = SOME 0`] TR_TENSOR_DIAGONAL_NAME_SCHEME_VALID_ANY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_unique_labelling] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:A->X` (fun nth -> match CONJUNCTS nth with
   [na; nt; nu] ->
    ASSUME_TAC na THEN ASSUME_TAC nt THEN
    MP_TAC(ISPECL [`M:num`; `N:(X)tr_tensor_diagonal_name_scheme`; `V:A->bool`; `G:A#num->A#num`;
                   `\v:A. (t:A->num option) v = SOME 0`; `n:A->X`] TR_TENSOR_DIAGONAL_NAME_SCHEME_SOUND_ANY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun sth -> let ninj = CONJUNCT1(CONJUNCT2 sth) in
    MP_TAC(ISPECL [`M:num`; `b:num`; `V:A->bool`; `G:A#num->A#num`; `t:A->num option`;
                   `\x:A. tr_tensor_diagonal_name_scheme_name (N:(X)tr_tensor_diagonal_name_scheme) ((n:A->X) x)`]
      TR_TENSOR_DIAGONAL_PANEL_CHECKER_GEN_UNIQUE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[];
        ACCEPT_TAC ninj];
      ALL_TAC] THEN
    REWRITE_TAC[tr_tensor_diagonal_unique_labelling] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A->num->num#num#num option` (fun pth -> match CONJUNCTS pth with
     [pa; pt; pu] ->
      ASSUME_TAC pa THEN ASSUME_TAC (BETA_RULE pt) THEN
      MP_TAC(ISPECL [`M:num`; `5`; `S:(Y)tr_tensor_diagonal_sum_scheme`; `V:A->bool`; `G:A#num->A#num`;
                     `\v:A. (t:A->num option) v = SOME 0`;
                     `\v:A. tr_tensor_diagonal_panel_checker_left M
                              (tr_tensor_diagonal_panel_checker_view (G:A#num->A#num) t
                                 (\x. tr_tensor_diagonal_name_scheme_name (N:(X)tr_tensor_diagonal_name_scheme)
                                        ((n:A->X) x)) (p:A->num->num#num#num option) v)`]
        TR_TENSOR_DIAGONAL_SUM_SCHEME_VALID_ANY) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[tr_tensor_diagonal_panel_checker_left;
                    TR_TENSOR_DIAGONAL_PANEL_CHECKER_COUNT_LE];
        ALL_TAC] THEN
      REWRITE_TAC[tr_tensor_diagonal_unique_labelling] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A->Y` (fun ath -> match CONJUNCTS ath with
       [aa; at; au] ->
        ASSUME_TAC aa THEN ASSUME_TAC (BETA_RULE at) THEN
        MP_TAC(ISPECL [`M:num`; `5`; `S:(Y)tr_tensor_diagonal_sum_scheme`; `V:A->bool`; `G:A#num->A#num`;
                       `\v:A. (t:A->num option) v = SOME 0`;
                       `\v:A. tr_tensor_diagonal_panel_checker_right M
                                (tr_tensor_diagonal_panel_checker_view (G:A#num->A#num) t
                                   (\x. tr_tensor_diagonal_name_scheme_name (N:(X)tr_tensor_diagonal_name_scheme)
                                          ((n:A->X) x)) (p:A->num->num#num#num option) v)`]
          TR_TENSOR_DIAGONAL_SUM_SCHEME_VALID_ANY) THEN
        ANTS_TAC THENL
         [ASM_SMT_TAC[tr_tensor_diagonal_panel_checker_right;
                      TR_TENSOR_DIAGONAL_PANEL_CHECKER_COUNT_LE];
          ALL_TAC] THEN
        REWRITE_TAC[tr_tensor_diagonal_unique_labelling] THEN
        DISCH_THEN(X_CHOOSE_THEN `bb:A->Y` (fun bth -> match CONJUNCTS bth with
         [ba; bt; bu] ->
          ASSUME_TAC ba THEN ASSUME_TAC (BETA_RULE bt) THEN
          EXISTS_TAC `\v:A. (n:A->X) v,(p:A->num->num#num#num option) v,(a:A->Y) v,(bb:A->Y) v` THEN
          REWRITE_TAC[ETA_AX] THEN BETA_TAC THEN REWRITE_TAC[ETA_AX] THEN
          REPEAT CONJ_TAC THENL
           [ASM_SMT_TAC[tr_tensor_diagonal_panel_checker_alphabet; IN_CROSS];
            REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
            X_GEN_TAC `c':A->X#(num->num#num#num option)#Y#Y` THEN
            REWRITE_TAC[tr_tensor_diagonal_panel_checker_alphabet;
                        IN_CROSS_FST_SND] THEN
            STRIP_TAC THEN
            SUBGOAL_THEN `!v:A. v IN V ==> FST ((c':A->X#(num->num#num#num option)#Y#Y) v) = (n:A->X) v`
              ASSUME_TAC THENL
             [MP_TAC(SPEC `\v:A. FST ((c':A->X#(num->num#num#num option)#Y#Y) v)` nu) THEN
              REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
              ALL_TAC] THEN
            SUBGOAL_THEN `!v:A. v IN V ==> FST (SND ((c':A->X#(num->num#num#num option)#Y#Y) v)) =
                                (p:A->num->num#num#num option) v` ASSUME_TAC THENL
             [MP_TAC(SPEC `\v:A. FST (SND ((c':A->X#(num->num#num#num option)#Y#Y) v))` pu) THEN
              ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PANEL_CHECKER_VIEW_CONG];
              ALL_TAC] THEN
            SUBGOAL_THEN `!v:A. v IN V ==> FST (SND (SND ((c':A->X#(num->num#num#num option)#Y#Y)
              v))) = (a:A->Y) v`
              ASSUME_TAC THENL
             [MP_TAC(SPEC `\v:A. FST (SND (SND ((c':A->X#(num->num#num#num option)#Y#Y) v)))` au) THEN
              ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PANEL_CHECKER_VIEW_CONG];
              ALL_TAC] THEN
            SUBGOAL_THEN `!v:A. v IN V ==> SND (SND (SND ((c':A->X#(num->num#num#num option)#Y#Y) v))) = (bb:A->Y) v`
              ASSUME_TAC THENL
             [MP_TAC(SPEC `\v:A. SND (SND (SND ((c':A->X#(num->num#num#num option)#Y#Y) v)))` bu) THEN
              ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PANEL_CHECKER_VIEW_CONG];
              ALL_TAC] THEN
            ASM_SMT_TAC[]]
         | _ -> failwith "fill_unique b"))
       | _ -> failwith "fill_unique a"))
     | _ -> failwith "fill_unique p")))
   | _ -> failwith "fill_unique n")));;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_ACCEPT_LOC = prove
 (`!M b (N:(X)tr_tensor_diagonal_name_scheme) (S:(Y)tr_tensor_diagonal_sum_scheme) (G:A#num->A#num) t c v.
     tr_tensor_diagonal_panel_checker_accept M b N S (tr_tensor_diagonal_panel_checker_loc G t c v) <=>
     tr_tensor_diagonal_panel_checker_verify M b
       (tr_tensor_diagonal_panel_checker_view G t (\x. tr_tensor_diagonal_name_scheme_name N (FST (c x)))
          (\x. FST (SND (c x))) v) /\
     tr_tensor_diagonal_sum_scheme_total S (FST (SND (SND (c v)))) =
     tr_tensor_diagonal_sum_scheme_total S (SND (SND (SND (c v)))) + 1`,
  ASM_SIMP_TAC[tr_tensor_diagonal_panel_checker_accept; tr_tensor_diagonal_panel_checker_loc;
               tr_tensor_diagonal_panel_checker_project; tr_tensor_diagonal_panel_checker_view;
               TR_TENSOR_DIAGONAL_MAP_ENV_MAP; TR_TENSOR_DIAGONAL_MAP_ENV_SELF]);;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_FILL_SOUND = prove
 (`!M b (N:(X)tr_tensor_diagonal_name_scheme) (S:(Y)tr_tensor_diagonal_sum_scheme) (V:A->bool) G t c.
     ~(b = 0) /\ tr_tensor_diagonal_name_scheme M N /\ tr_tensor_diagonal_sum_scheme M 5 S /\
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v i. v IN V /\ t v = SOME i ==> i < b) /\
     (?!v. v IN V /\ t v = SOME 0) /\
     (!v. v IN V ==> c v IN tr_tensor_diagonal_panel_checker_alphabet M b N S) /\
     (!v. v IN V ==> tr_tensor_diagonal_panel_checker_fill M N S (tr_tensor_diagonal_panel_checker_loc G t c v))
     ==> (tr_tensor_diagonal_map_panel b V G t <=>
          !v. v IN V ==> tr_tensor_diagonal_panel_checker_accept M b N S (tr_tensor_diagonal_panel_checker_loc G t c v)) /\
         (!u v. u IN V /\ v IN V /\
                tr_tensor_diagonal_name_scheme_name N (FST (c u)) = tr_tensor_diagonal_name_scheme_name N (FST (c v))
                ==> u = v) /\
         CARD V <= M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TR_TENSOR_DIAGONAL_PANEL_CHECKER_FILL_LOC; tr_tensor_diagonal_panel_checker_alphabet;
                              IN_CROSS_FST_SND]) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_PANEL_CHECKER_ACCEPT_LOC] THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(REWRITE_RULE[tr_tensor_diagonal_name_scheme]
    (ASSUME `tr_tensor_diagonal_name_scheme M (N:(X)tr_tensor_diagonal_name_scheme)`))))) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`M:num`; `N:(X)tr_tensor_diagonal_name_scheme`; `V:A->bool`; `G:A#num->A#num`;
                 `\v:A. (t:A->num option) v = SOME 0`;
                 `\x:A. FST ((c:A->X#(num->num#num#num option)#Y#Y) x)`] TR_TENSOR_DIAGONAL_NAME_SCHEME_SOUND_ANY) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun sth -> match CONJUNCTS(BETA_RULE sth) with
   [pc; ninj; cardle] ->
    ASSUME_TAC pc THEN ASSUME_TAC cardle THEN
    REWRITE_TAC[ninj; cardle] THEN
    MP_TAC(ISPECL [`M:num`; `b:num`; `V:A->bool`; `G:A#num->A#num`; `t:A->num option`;
                   `\x:A. tr_tensor_diagonal_name_scheme_name (N:(X)tr_tensor_diagonal_name_scheme)
                            (FST ((c:A->X#(num->num#num#num option)#Y#Y) x))`;
                   `\x:A. FST (SND ((c:A->X#(num->num#num#num option)#Y#Y) x))`]
      TR_TENSOR_DIAGONAL_PANEL_CHECKER_VERIFY) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ninj] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:A. v IN V
            ==> tr_tensor_diagonal_sum_scheme_total (S:(Y)tr_tensor_diagonal_sum_scheme)
                  (FST (SND (SND ((c:A->X#(num->num#num#num option)#Y#Y) v)))) =
                nsum V (\v. tr_tensor_diagonal_panel_checker_left M
                              (tr_tensor_diagonal_panel_checker_view (G:A#num->A#num) t
                                 (\x. tr_tensor_diagonal_name_scheme_name (N:(X)tr_tensor_diagonal_name_scheme)
                                        (FST (c x))) (\x. FST (SND (c x))) v)) /\
                tr_tensor_diagonal_sum_scheme_total S (SND (SND (SND (c v)))) =
                nsum V (\v. tr_tensor_diagonal_panel_checker_right M
                              (tr_tensor_diagonal_panel_checker_view G t
                                 (\x. tr_tensor_diagonal_name_scheme_name N (FST (c x))) (\x. FST (SND (c x))) v))`
    ASSUME_TAC THENL
     [X_GEN_TAC `v:A` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`M:num`; `5`; `S:(Y)tr_tensor_diagonal_sum_scheme`; `V:A->bool`; `G:A#num->A#num`;
                       `\v:A. (t:A->num option) v = SOME 0`;
                       `\v:A. tr_tensor_diagonal_panel_checker_left M
                                (tr_tensor_diagonal_panel_checker_view (G:A#num->A#num) t
                                   (\x. tr_tensor_diagonal_name_scheme_name (N:(X)tr_tensor_diagonal_name_scheme)
                                          (FST ((c:A->X#(num->num#num#num option)#Y#Y) x))) (\x. FST (SND (c x))) v)`;
                       `\x:A. FST (SND (SND ((c:A->X#(num->num#num#num option)#Y#Y) x)))`; `v:A`]
          TR_TENSOR_DIAGONAL_SUM_SCHEME_SOUND_ANY);
        MP_TAC(ISPECL [`M:num`; `5`; `S:(Y)tr_tensor_diagonal_sum_scheme`; `V:A->bool`; `G:A#num->A#num`;
                       `\v:A. (t:A->num option) v = SOME 0`;
                       `\v:A. tr_tensor_diagonal_panel_checker_right M
                                (tr_tensor_diagonal_panel_checker_view (G:A#num->A#num) t
                                   (\x. tr_tensor_diagonal_name_scheme_name (N:(X)tr_tensor_diagonal_name_scheme)
                                          (FST ((c:A->X#(num->num#num#num option)#Y#Y) x))) (\x. FST (SND (c x))) v)`;
                       `\x:A. SND (SND (SND ((c:A->X#(num->num#num#num option)#Y#Y) x)))`; `v:A`]
          TR_TENSOR_DIAGONAL_SUM_SCHEME_SOUND_ANY)] THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?w:A. w IN V` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[]
   | _ -> failwith "fill_sound"));;

let tr_tensor_diagonal_panel_checker_cert = new_definition
 `tr_tensor_diagonal_panel_checker_cert M b (N:(X)tr_tensor_diagonal_name_scheme) (S:(Y)tr_tensor_diagonal_sum_scheme) =
    tr_tensor_diagonal_mk_panel_cert (tr_tensor_diagonal_panel_checker_alphabet M b N S)
      (\e. tr_tensor_diagonal_panel_checker_fill M N S e /\ tr_tensor_diagonal_panel_checker_accept M b N S e)
      (\x:X#(num->num#num#num option)#Y#Y. tr_tensor_diagonal_name_scheme_name N (FST x))`;;

let TR_TENSOR_DIAGONAL_PANEL_CHECKER_CERT = prove
 (`!M b (N:(X)tr_tensor_diagonal_name_scheme) (S:(Y)tr_tensor_diagonal_sum_scheme).
     ~(b = 0) /\ tr_tensor_diagonal_name_scheme M N /\ tr_tensor_diagonal_sum_scheme M 5 S
     ==> tr_tensor_diagonal_panel_cert M b (tr_tensor_diagonal_panel_checker_cert M b N S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(REWRITE_RULE[tr_tensor_diagonal_name_scheme]
    (ASSUME `tr_tensor_diagonal_name_scheme M (N:(X)tr_tensor_diagonal_name_scheme)`))))) THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PANEL_CHECKER_CARD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_panel_cert; tr_tensor_diagonal_panel_checker_cert;
    tr_tensor_diagonal_panel_cert_alphabet; tr_tensor_diagonal_panel_cert_test;
    tr_tensor_diagonal_panel_cert_name; GSYM tr_tensor_diagonal_panel_checker_loc] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_panel_checker_alphabet; IN_CROSS_FST_SND];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ASSUME `tr_tensor_diagonal_map_panel b (V:num->bool) G terminal`) THEN
    REWRITE_TAC[tr_tensor_diagonal_map_panel] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?!v. v IN (V:num->bool) /\ (terminal:num->num option) v = SOME 0` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`M:num`; `b:num`; `N:(X)tr_tensor_diagonal_name_scheme`; `S:(Y)tr_tensor_diagonal_sum_scheme`;
                   `V:num->bool`; `G:num#num->num#num`; `terminal:num->num option`]
      TR_TENSOR_DIAGONAL_PANEL_CHECKER_FILL_UNIQUE) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_unique_labelling] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->X#(num->num#num#num option)#Y#Y` (fun cth -> match CONJUNCTS cth with
     [ca; cf; cu] ->
      EXISTS_TAC `c:num->X#(num->num#num#num option)#Y#Y` THEN ASM_REWRITE_TAC[ca] THEN
      MP_TAC(ISPECL [`M:num`; `b:num`; `N:(X)tr_tensor_diagonal_name_scheme`; `S:(Y)tr_tensor_diagonal_sum_scheme`;
                     `V:num->bool`; `G:num#num->num#num`; `terminal:num->num option`;
                     `c:num->X#(num->num#num#num option)#Y#Y`] TR_TENSOR_DIAGONAL_PANEL_CHECKER_FILL_SOUND) THEN
      ASM_REWRITE_TAC[ca; BETA_RULE cf] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BETA_RULE cf];
        X_GEN_TAC `c':num->X#(num->num#num#num option)#Y#Y` THEN STRIP_TAC THEN
        MATCH_MP_TAC (BETA_RULE cu) THEN ASM_SIMP_TAC[]]
     | _ -> failwith "cert valid"));
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!v. v IN (V:num->bool)
                      ==> tr_tensor_diagonal_panel_checker_fill M (N:(X)tr_tensor_diagonal_name_scheme)
                            (S:(Y)tr_tensor_diagonal_sum_scheme)
                            (tr_tensor_diagonal_panel_checker_loc (G:num#num->num#num) terminal
                               (c:num->X#(num->num#num#num option)#Y#Y) v)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!v. v IN (V:num->bool)
                      ==> tr_tensor_diagonal_panel_checker_accept M b (N:(X)tr_tensor_diagonal_name_scheme)
                            (S:(Y)tr_tensor_diagonal_sum_scheme)
                            (tr_tensor_diagonal_panel_checker_loc (G:num#num->num#num) terminal
                               (c:num->X#(num->num#num#num option)#Y#Y) v)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`M:num`; `b:num`; `N:(X)tr_tensor_diagonal_name_scheme`; `S:(Y)tr_tensor_diagonal_sum_scheme`;
                   `V:num->bool`; `G:num#num->num#num`; `terminal:num->num option`;
                   `c:num->X#(num->num#num#num option)#Y#Y`] TR_TENSOR_DIAGONAL_PANEL_CHECKER_FILL_SOUND) THEN
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`M:num`; `N:(X)tr_tensor_diagonal_name_scheme`; `V:num->bool`; `G:num#num->num#num`;
                   `\v:num. (terminal:num->num option) v = SOME 0`;
                   `\x:num. FST ((c:num->X#(num->num#num#num option)#Y#Y) x)`; `v:num`]
      TR_TENSOR_DIAGONAL_NAME_SCHEME_ROOTED_ANY) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[TR_TENSOR_DIAGONAL_PANEL_CHECKER_FILL_LOC; tr_tensor_diagonal_panel_checker_alphabet;
                                IN_CROSS_FST_SND]) THEN
    ASM_SIMP_TAC[]]);;

let TR_TENSOR_DIAGONAL_HAS_PANEL_CERT_ASSEMBLY_STEP = prove
 (`!M b. ~(b = 0)
         ==> ?P:(num)tr_tensor_diagonal_panel_cert.
               tr_tensor_diagonal_panel_cert M b P`,
  MP_TAC TR_TENSOR_DIAGONAL_HAS_NAMES_ASSEMBLY_STEP THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `S:(num)tr_tensor_diagonal_sum_scheme` o SPECL [`M:num`; `5`]) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PANEL_CHECKER_CERT; TR_TENSOR_DIAGONAL_PANEL_CERT_TO_NUM]);;

