(* ------------------------------------------------------------------------- *)
(* Local parent trees and aggregation: unique solutions of triangular        *)
(* recursions; a directed spanning tree certified by breadth-first distances *)
(* with port tie-breaking (tr_tensor_diagonal_separator_parent_test);        *)
(* subtree totals; names by prefix intervals; and the local certificates     *)
(* for sums and for names, giving the existence of name schemes and of sum   *)
(* schemes (TR_TENSOR_DIAGONAL_HAS_NAMES_ASSEMBLY_STEP).                     *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_map.ml and             *)
(* Tensor/tr_tensor_diagonal_separator_spec.ml):                             *)
(* - TR_TENSOR_DIAGONAL_SEPARATOR_TRIANGULAR is stated on an index set Ix    *)
(*   (functions agreeing on Ix); the relation is well-founded: WF r.         *)
(* - The parent labels are the set                                           *)
(*   tr_tensor_diagonal_separator_parent_label M of pairs (d,q) with d < M   *)
(*   and q < 4; tr_tensor_diagonal_separator_parent_depth is FST. The rows   *)
(*   are the set tr_tensor_diagonal_separator_parent_row M t u of triples    *)
(*   (c,a,z) : (num#num)#num#num with c a label, a < t + 1, z < u.           *)
(* - Environments are those of Tensor/tr_tensor_diagonal_map.ml (pairs       *)
(*   (self, neighbours)), mapped by tr_tensor_diagonal_env_map; quantifiers  *)
(*   over ports are over i < 4. The roots are given by a predicate, which is *)
(*   called rt (root is a constant of the library).                          *)
(* - tr_tensor_diagonal_separator_parent_valid, _totals and _prefix take     *)
(*   the vertex set; labellings p are functions with the typing hypothesis   *)
(*   p v IN tr_tensor_diagonal_separator_parent_label M on V. The theorems   *)
(*   assume tr_tensor_diagonal_map V G. Uniqueness of functions on V is      *)
(*   agreement on V (TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TOTALS uses         *)
(*   tr_tensor_diagonal_unique_labelling with values in UNIV).               *)
(* - Paths are the inductive relation                                        *)
(*   tr_tensor_diagonal_separator_parent_path V G rt, starting in V.         *)
(* - tr_tensor_diagonal_separator_parent_sum_scheme and                      *)
(*   tr_tensor_diagonal_separator_parent_name_scheme are define_type         *)
(*   records of Tensor/tr_tensor_diagonal_separator_spec.ml over the row     *)
(*   type (num#num)#num#num; their validity theorems are                     *)
(*   TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_SUM_SCHEME and _NAME_SCHEME.        *)
(* - TR_TENSOR_DIAGONAL_HAS_NAMES_ASSEMBLY_STEP states the existence of      *)
(*   name schemes for all M and of sum schemes for all M and B, with         *)
(*   alphabets of numbers: no proposition names it.                          *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 67 of the 68 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_separator_spec.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Triangular recursions.                                                    *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_SEPARATOR_TRIANGULAR = prove
 (`!(Ix:I->bool) (r:I->I->bool) (Phi:(I->A)->I->A).
     WF r /\
     (!i f g. i IN Ix /\ (!j. j IN Ix /\ r j i ==> f j = g j) ==> Phi f i = Phi g i)
     ==> ?f. (!i. i IN Ix ==> f i = Phi f i) /\
             !g. (!i. i IN Ix ==> g i = Phi g i) ==> !i. i IN Ix ==> g i = f i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `WF (\j i. j IN Ix /\ (r:I->I->bool) j i)` ASSUME_TAC THENL
   [MATCH_MP_TAC WF_SUBSET THEN EXISTS_TAC `r:I->I->bool` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `\f i. if i IN Ix then (Phi:(I->A)->I->A) f i else (@a:A. T)`
    (MATCH_MP WF_REC (ASSUME `WF (\j i. j IN Ix /\ (r:I->I->bool) j i)`))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:I->A` (ASSUME_TAC o REWRITE_RULE[])) THEN
  EXISTS_TAC `f:I->A` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    X_GEN_TAC `g:I->A` THEN DISCH_TAC THEN
    MP_TAC(REWRITE_RULE[WF_IND] (ASSUME `WF (\j i. j IN Ix /\ (r:I->I->bool) j i)`)) THEN
    DISCH_THEN(MP_TAC o SPEC `\i:I. i IN Ix ==> (g:I->A) i = f i`) THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Parent labels and their test.                                             *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_parent_label = new_definition
 `tr_tensor_diagonal_separator_parent_label M = {(d,q) | d < M /\ q < 4}`;;

let tr_tensor_diagonal_separator_parent_depth = new_definition
 `tr_tensor_diagonal_separator_parent_depth (c:num#num) = FST c`;;

let tr_tensor_diagonal_separator_parent_test = new_definition
 `tr_tensor_diagonal_separator_parent_test (e:(num#num)#(num->(num#num)#num)) rt <=>
    (!i. i < 4
         ==> tr_tensor_diagonal_separator_parent_depth (FST e) <=
             tr_tensor_diagonal_separator_parent_depth (FST (SND e i)) + 1) /\
    (rt ==> tr_tensor_diagonal_separator_parent_depth (FST e) = 0 /\ SND (FST e) = 0) /\
    (~rt ==> tr_tensor_diagonal_separator_parent_depth (FST e) =
               tr_tensor_diagonal_separator_parent_depth (FST (SND e (SND (FST e)))) + 1 /\
               !i. i < 4 /\
                   tr_tensor_diagonal_separator_parent_depth (FST e) =
                   tr_tensor_diagonal_separator_parent_depth (FST (SND e i)) + 1
                   ==> SND (FST e) <= i)`;;

let tr_tensor_diagonal_separator_parent_valid = new_definition
 `tr_tensor_diagonal_separator_parent_valid (V:A->bool) (G:A#num->A#num) (rt:A->bool) (p:A->num#num) <=>
    !v. v IN V ==> tr_tensor_diagonal_separator_parent_test (tr_tensor_diagonal_map_env G p v) (rt v)`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PATH_RULES,
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PATH_INDUCT,
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PATH_CASES = new_inductive_definition
 `(!x. x IN V /\ rt x ==> tr_tensor_diagonal_separator_parent_path (V:A->bool) (G:A#num->A#num) rt x 0) /\
  (!x y n. x IN V /\ tr_tensor_diagonal_map_adj G x y /\ tr_tensor_diagonal_separator_parent_path V G rt y n
           ==> tr_tensor_diagonal_separator_parent_path V G rt x (n + 1))`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_IN_LABEL = prove
 (`!M c. c IN tr_tensor_diagonal_separator_parent_label M <=> FST c < M /\ SND c < 4`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_separator_parent_label; IN_ELIM_PAIR_THM]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_AT = prove
 (`!(V:A->bool) G rt (p:A->num#num) v.
     tr_tensor_diagonal_separator_parent_valid V G rt p /\ v IN V
     ==> (!i. i < 4 ==> FST (p v) <= FST (p (FST (G (v,i)))) + 1) /\
         (rt v ==> FST (p v) = 0 /\ SND (p v) = 0) /\
         (~rt v /\ SND (p v) < 4 ==> FST (p v) = FST (p (FST (G (v,SND (p v))))) + 1) /\
         (~rt v ==> !i. i < 4 /\ FST (p v) = FST (p (FST (G (v,i)))) + 1 ==> SND (p v) <= i)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_separator_parent_valid; tr_tensor_diagonal_separator_parent_test;
    tr_tensor_diagonal_separator_parent_depth; TR_TENSOR_DIAGONAL_MAP_ENV_SELF;
    TR_TENSOR_DIAGONAL_MAP_ENV_NBR]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_ROOT_IFF = prove
 (`!(V:A->bool) G rt p v.
     tr_tensor_diagonal_separator_parent_valid V G rt p /\ v IN V
     ==> (rt v <=> tr_tensor_diagonal_separator_parent_depth (p v) = 0)`,
  ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_valid; tr_tensor_diagonal_separator_parent_test;
    TR_TENSOR_DIAGONAL_MAP_ENV_SELF]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_PATH = prove
 (`!(V:A->bool) G rt p M v.
     tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> p v IN tr_tensor_diagonal_separator_parent_label M) /\
     tr_tensor_diagonal_separator_parent_valid V G rt p /\ v IN V
     ==> tr_tensor_diagonal_separator_parent_path V G rt v (tr_tensor_diagonal_separator_parent_depth (p v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n v. v IN V /\ tr_tensor_diagonal_separator_parent_depth ((p:A->num#num) v) = n
                      ==> tr_tensor_diagonal_separator_parent_path V G rt v n`
    (fun th -> ASM_MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
  X_GEN_TAC `w:A` THEN STRIP_TAC THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_AT;
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_IN_LABEL; tr_tensor_diagonal_separator_parent_depth;
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PATH_RULES; TR_TENSOR_DIAGONAL_MAP_FLIP_IN;
    tr_tensor_diagonal_map_adj]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PATH_REACHED = prove
 (`!(V:A->bool) G rt v n.
     tr_tensor_diagonal_separator_parent_path V G rt v n
     ==> ?x. x IN V /\ rt x /\ tr_tensor_diagonal_map_reach G v x`,
  REPEAT GEN_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN SPEC_TAC(`v:A`,`v:A`) THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL [`V:A->bool`; `G:A#num->A#num`; `rt:A->bool`;
    `\v:A n:num. ?x. x IN V /\ rt x /\ tr_tensor_diagonal_map_reach (G:A#num->A#num) v x`]
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PATH_INDUCT)) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_REACH_REFL; TR_TENSOR_DIAGONAL_MAP_ADJ_REACH;
    TR_TENSOR_DIAGONAL_MAP_REACH_TRANS]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_PRECONN = prove
 (`!(V:A->bool) G rt p M.
     tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> p v IN tr_tensor_diagonal_separator_parent_label M) /\
     tr_tensor_diagonal_separator_parent_valid V G rt p /\ (?!x. x IN V /\ rt x)
     ==> tr_tensor_diagonal_map_preconn V G`,
  ASM_SMT_TAC[tr_tensor_diagonal_map_preconn; TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_PATH;
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PATH_REACHED;
    TR_TENSOR_DIAGONAL_MAP_REACH_TRANS; TR_TENSOR_DIAGONAL_MAP_REACH_SYMM]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_DEPTH_LE = prove
 (`!(V:A->bool) G rt p v n.
     tr_tensor_diagonal_separator_parent_valid V G rt p /\
     tr_tensor_diagonal_separator_parent_path V G rt v n
     ==> tr_tensor_diagonal_separator_parent_depth (p v) <= n`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN SPEC_TAC(`v:A`,`v:A`) THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL [`V:A->bool`; `G:A#num->A#num`; `rt:A->bool`;
    `\v:A n:num. tr_tensor_diagonal_separator_parent_depth ((p:A->num#num) v) <= n`]
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PATH_INDUCT)) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_depth; tr_tensor_diagonal_map_adj;
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_AT]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_LE = prove
 (`!(V:A->bool) G rt p q M v.
     tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> p v IN tr_tensor_diagonal_separator_parent_label M) /\
     (!v. v IN V ==> q v IN tr_tensor_diagonal_separator_parent_label M) /\
     tr_tensor_diagonal_separator_parent_valid V G rt p /\
     tr_tensor_diagonal_separator_parent_valid V G rt q /\ v IN V
     ==> FST (p v) <= FST (q v) /\ SND (p v) <= SND (q v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN V ==> FST ((p:A->num#num) x) = FST ((q:A->num#num) x)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_depth;
      TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_DEPTH_LE;
      TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_PATH];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_IN_LABEL;
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_AT; TR_TENSOR_DIAGONAL_MAP_FLIP_IN]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_UNIQUE = prove
 (`!(V:A->bool) G rt p q M.
     tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> p v IN tr_tensor_diagonal_separator_parent_label M) /\
     (!v. v IN V ==> q v IN tr_tensor_diagonal_separator_parent_label M) /\
     tr_tensor_diagonal_separator_parent_valid V G rt p /\
     tr_tensor_diagonal_separator_parent_valid V G rt q
     ==> !v. v IN V ==> p v = q v`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_LE]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_INTRO = prove
 (`!(V:A->bool) G rt (p:A->num#num).
     (!v. v IN V
          ==> SND (p v) < 4 /\
              (!i. i < 4 ==> FST (p v) <= FST (p (FST (G (v,i)))) + 1) /\
              (rt v ==> FST (p v) = 0 /\ SND (p v) = 0) /\
              (~rt v ==> FST (p v) = FST (p (FST (G (v,SND (p v))))) + 1 /\
                         !i. i < 4 /\ FST (p v) = FST (p (FST (G (v,i)))) + 1 ==> SND (p v) <= i))
     ==> tr_tensor_diagonal_separator_parent_valid V G rt p`,
  ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_valid; tr_tensor_diagonal_separator_parent_test;
    tr_tensor_diagonal_separator_parent_depth; TR_TENSOR_DIAGONAL_MAP_ENV_SELF;
    TR_TENSOR_DIAGONAL_MAP_ENV_NBR]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PATH_EXISTS = prove
 (`!(V:A->bool) G rt r v.
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map_preconn V G /\ r IN V /\ rt r /\ v IN V
     ==> ?n. tr_tensor_diagonal_separator_parent_path V G rt v n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A#num->A#num`; `r:A`; `v:A`;
                 `\x:A. x IN V /\ ?n. tr_tensor_diagonal_separator_parent_path V G rt x n`]
                TR_TENSOR_DIAGONAL_MAP_REACH_INDUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[tr_tensor_diagonal_map_preconn]; ALL_TAC] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PATH_RULES];
      ASM_MESON_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PATH_RULES; TR_TENSOR_DIAGONAL_MAP_FLIP_IN;
                    TR_TENSOR_DIAGONAL_MAP_ADJ_SYMM; tr_tensor_diagonal_map_adj]];
    SIMP_TAC[]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_EXISTS_VALID = prove
 (`!(V:A->bool) G rt M.
     FINITE V /\ tr_tensor_diagonal_map V G /\ CARD V <= M /\ tr_tensor_diagonal_map_preconn V G /\
     (?!x. x IN V /\ rt x)
     ==> ?p. (!v. v IN V ==> p v IN tr_tensor_diagonal_separator_parent_label M) /\
             tr_tensor_diagonal_separator_parent_valid V G rt p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `?!x:A. x IN V /\ rt x` THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `r:A` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  ABBREV_TAC `d = \v:A. minimal n. tr_tensor_diagonal_separator_parent_path V G rt v n` THEN
  SUBGOAL_THEN `!v:A n. v IN V /\ tr_tensor_diagonal_separator_parent_path V G rt v n ==> d v <= n /\
                        tr_tensor_diagonal_separator_parent_path V G rt v (d v)`
    (LABEL_TAC "min") THENL
   [ASM_SMT_TAC[MINIMAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!v:A. v IN V ==> tr_tensor_diagonal_separator_parent_path V G rt v (d v)` (LABEL_TAC "path") THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PATH_EXISTS]; ALL_TAC] THEN
  SUBGOAL_THEN `!v:A. v IN V /\ rt v ==> d v = 0` (LABEL_TAC "zero") THENL
   [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PATH_RULES; LE]; ALL_TAC] THEN
  SUBGOAL_THEN `!v:A i. v IN V /\ i < 4 ==> d v <= d (FST ((G:A#num->A#num) (v,i))) + 1` (LABEL_TAC "lip") THENL
   [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PATH_RULES; TR_TENSOR_DIAGONAL_MAP_FLIP_IN;
                  tr_tensor_diagonal_map_adj];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v:A. v IN V /\ ~rt v ==> ?i. i < 4 /\ d v = d (FST ((G:A#num->A#num) (v,i))) + 1`
    (LABEL_TAC "down") THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PATH_CASES; tr_tensor_diagonal_map_adj];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n z:A. z IN V /\ d z = n ==> !k. k <= n ==> ?x. x IN V /\ d x = k` (LABEL_TAC "surj") THENL
   [INDUCT_TAC THENL [ASM_MESON_TAC[LE]; ALL_TAC] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_FLIP_IN; LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v:A. v IN V ==> d v < M` (LABEL_TAC "bound") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `{k | k <= (d:A->num) v} SUBSET IMAGE d V` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
    ASM_SMT_TAC[CARD_SUBSET; FINITE_IMAGE; CARD_NUMSEG_LE; CARD_IMAGE_LE];
    ALL_TAC] THEN
  ABBREV_TAC `s = \v:A. if rt v then 0
                        else minimal i. i < 4 /\ (d:A->num) v = d (FST ((G:A#num->A#num) (v,i))) + 1` THEN
  SUBGOAL_THEN `!v:A. v IN V /\ ~rt v
                      ==> (s:A->num) v < 4 /\ d v = d (FST ((G:A#num->A#num) (v,s v))) + 1 /\
                          !i. i < 4 /\ d v = d (FST (G (v,i))) + 1 ==> s v <= i`
    (LABEL_TAC "slot") THENL
   [ASM_SMT_TAC[MINIMAL]; ALL_TAC] THEN
  EXISTS_TAC `\v:A. (d:A->num) v,(s:A->num) v` THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_IN_LABEL]; ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_INTRO]);;

(* ------------------------------------------------------------------------- *)
(* Children and subtree totals.                                              *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_parent_sends = new_definition
 `tr_tensor_diagonal_separator_parent_sends (c:num#num) i <=>
    ~(tr_tensor_diagonal_separator_parent_depth c = 0) /\ i = SND c`;;

let tr_tensor_diagonal_separator_parent_child = new_definition
 `tr_tensor_diagonal_separator_parent_child (G:A#num->A#num) (p:A->num#num) v i <=>
    tr_tensor_diagonal_separator_parent_sends (p (FST (G (v,i)))) (SND (G (v,i)))`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_SEND_LT = prove
 (`!(V:A->bool) G rt p d.
     tr_tensor_diagonal_separator_parent_valid V G rt p /\ d IN tr_tensor_diagonal_dart V /\
     tr_tensor_diagonal_separator_parent_sends (p (FST d)) (SND d)
     ==> tr_tensor_diagonal_separator_parent_depth (p (FST (G d))) <
         tr_tensor_diagonal_separator_parent_depth (p (FST d))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_separator_parent_sends;
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_AT;
    tr_tensor_diagonal_separator_parent_depth]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_CHILD_LT = prove
 (`!(V:A->bool) G rt p v i.
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_separator_parent_valid V G rt p /\
     v IN V /\ i < 4 /\ tr_tensor_diagonal_separator_parent_child G p v i
     ==> tr_tensor_diagonal_separator_parent_depth (p v) <
         tr_tensor_diagonal_separator_parent_depth (p (FST (G (v,i))))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_SEND_LT; TR_TENSOR_DIAGONAL_MAP_FLIP_FLIP;
    TR_TENSOR_DIAGONAL_MAP_IN_DART; TR_TENSOR_DIAGONAL_MAP_FLIP_IN;
    tr_tensor_diagonal_separator_parent_child]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_TOP_DOWN = prove
 (`!(V:A->bool) G rt p M P.
     tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> p v IN tr_tensor_diagonal_separator_parent_label M) /\
     tr_tensor_diagonal_separator_parent_valid V G rt p /\
     (!v. v IN V /\ rt v ==> P v) /\
     (!v i. v IN V /\ i < 4 /\ tr_tensor_diagonal_separator_parent_child G p v i /\ P v
            ==> P (FST (G (v,i))))
     ==> !v. v IN V ==> P v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "Proot") (LABEL_TAC "Pchild"))))) THEN
  SUBGOAL_THEN `!n v:A. v IN V /\ FST ((p:A->num#num) v) = n ==> P v` (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_IN_LABEL;
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_AT; TR_TENSOR_DIAGONAL_MAP_FLIP_FLIP;
    TR_TENSOR_DIAGONAL_MAP_IN_DART; TR_TENSOR_DIAGONAL_MAP_FLIP_IN;
    tr_tensor_diagonal_separator_parent_child; tr_tensor_diagonal_separator_parent_sends;
    tr_tensor_diagonal_separator_parent_depth]);;

let tr_tensor_diagonal_separator_parent_subpay = new_definition
 `tr_tensor_diagonal_separator_parent_subpay (G:A#num->A#num) (p:A->num#num) (s:A->num) v i =
    if tr_tensor_diagonal_separator_parent_child G p v i then s (FST (G (v,i))) else 0`;;

let tr_tensor_diagonal_separator_parent_totals = new_definition
 `tr_tensor_diagonal_separator_parent_totals (V:A->bool) (G:A#num->A#num) (p:A->num#num) (wt:A->num) s <=>
    !v. v IN V ==> s v = wt v + nsum {i | i < 4} (\i. tr_tensor_diagonal_separator_parent_subpay G p s v i)`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TOTALS = prove
 (`!(V:A->bool) G rt p M (wt:A->num).
     tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> p v IN tr_tensor_diagonal_separator_parent_label M) /\
     tr_tensor_diagonal_separator_parent_valid V G rt p
     ==> tr_tensor_diagonal_unique_labelling V (:num)
           (\s. tr_tensor_diagonal_separator_parent_totals V G p wt s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:A->bool`; `MEASURE (\u:A. M - FST ((p:A->num#num) u))`;
                 `\(s:A->num) (v:A). (wt:A->num) v +
                     nsum {i | i < 4} (\i. tr_tensor_diagonal_separator_parent_subpay G p s v i)`]
                TR_TENSOR_DIAGONAL_SEPARATOR_TRIANGULAR) THEN
  REWRITE_TAC[WF_MEASURE] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:A`; `f:A->num`; `g:A->num`] THEN
    REWRITE_TAC[MEASURE] THEN STRIP_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_separator_parent_subpay] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_FLIP_IN; TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_CHILD_LT;
      tr_tensor_diagonal_separator_parent_depth; TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_IN_LABEL];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_unique_labelling; tr_tensor_diagonal_separator_parent_totals; IN_UNIV] THEN
  MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TOTALS_ROOT_VAL = prove
 (`!(V:A->bool) G rt p M (wt:A->num) s r.
     FINITE V /\ tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> p v IN tr_tensor_diagonal_separator_parent_label M) /\
     tr_tensor_diagonal_separator_parent_totals V G p wt s /\
     tr_tensor_diagonal_separator_parent_valid V G rt p /\
     (?!x. x IN V /\ rt x) /\ r IN V /\ rt r
     ==> s r = nsum V wt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `?!x:A. x IN V /\ rt x` THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(LABEL_TAC "uniq" o CONJUNCT2) THEN
  SUBGOAL_THEN `!u:A. u IN V ==> (FST ((p:A->num#num) u) = 0 <=> u = r) /\ SND (p u) < 4 /\
                              (G:A#num->A#num) (G (u,SND (p u))) = (u,SND (p u))` (LABEL_TAC "pf")
                                THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_ROOT_IFF;
     tr_tensor_diagonal_separator_parent_depth;
      TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_IN_LABEL; TR_TENSOR_DIAGONAL_MAP_FLIP_FLIP;
      TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ALL_TAC] THEN
  SUBGOAL_THEN `nsum V (\v. nsum {i | i < 4} (\i. tr_tensor_diagonal_separator_parent_subpay G p s v i)) =
                nsum (V DELETE r) (s:A->num)` (LABEL_TAC "key") THENL
   [MP_TAC(ISPECL [`V:A->bool`; `\v:A. {i:num | i < 4}`;
                   `\(v:A) (i:num). tr_tensor_diagonal_separator_parent_subpay G (p:A->num#num) (s:A->num) v i`]
                  NSUM_NSUM_PRODUCT) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM CROSS; GSYM tr_tensor_diagonal_port; GSYM tr_tensor_diagonal_dart] THEN
    SUBGOAL_THEN `(\(i,j). tr_tensor_diagonal_separator_parent_subpay G p (s:A->num) i j) =
                  (\d:A#num. if tr_tensor_diagonal_separator_parent_child G (p:A->num#num) (FST d) (SND d)
                             then s (FST ((G:A#num->A#num) d)) else 0)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; tr_tensor_diagonal_separator_parent_subpay]; ALL_TAC] THEN
    REWRITE_TAC[GSYM NSUM_RESTRICT_SET] THEN MATCH_MP_TAC NSUM_EQ_GENERAL_INVERSES THEN
    MAP_EVERY EXISTS_TAC [`\d:A#num. FST ((G:A#num->A#num) d)`;
                          `\u:A. (G:A#num->A#num) (u,SND ((p:A->num#num) u))`] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_child;
      tr_tensor_diagonal_separator_parent_sends; tr_tensor_diagonal_separator_parent_depth;
      tr_tensor_diagonal_map; TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ALL_TAC] THEN
  SUBGOAL_THEN `nsum V (s:A->num) =
                nsum V (\v. wt v + nsum {i | i < 4} (\i. tr_tensor_diagonal_separator_parent_subpay G p s v i))`
    MP_TAC THENL
   [ASM_SMT_TAC[NSUM_EQ; tr_tensor_diagonal_separator_parent_totals]; ALL_TAC] THEN
  ASM_SMT_TAC[NSUM_ADD; NSUM_DELETE]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TOTALS_CHILD_LE = prove
 (`!(V:A->bool) G p (wt:A->num) s v i.
     tr_tensor_diagonal_separator_parent_totals V G p wt s /\ v IN V /\ i < 4 /\
     tr_tensor_diagonal_separator_parent_child G p v i
     ==> s (FST (G (v,i))) <= s v`,
  REWRITE_TAC[tr_tensor_diagonal_separator_parent_totals] THEN ASM_SMT_TAC[NSUM_DELETE;
    FINITE_NUMSEG_LT;
    tr_tensor_diagonal_separator_parent_subpay]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TOTALS_BOUND = prove
 (`!(V:A->bool) G rt p M (wt:A->num) s v.
     FINITE V /\ tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> p v IN tr_tensor_diagonal_separator_parent_label M) /\
     tr_tensor_diagonal_separator_parent_totals V G p wt s /\
     tr_tensor_diagonal_separator_parent_valid V G rt p /\
     (?!x. x IN V /\ rt x) /\ v IN V
     ==> s v <= nsum V wt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `rt:A->bool`; `p:A->num#num`; `M:num`;
                 `\v:A. (s:A->num) v <= nsum (V:A->bool) (wt:A->num)`] TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_TOP_DOWN) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TOTALS_ROOT_VAL;
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TOTALS_CHILD_LE]);;

(* ------------------------------------------------------------------------- *)
(* Names by intervals.                                                       *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_parent_start = new_definition
 `tr_tensor_diagonal_separator_parent_start (G:A#num->A#num) (p:A->num#num) (s:A->num) v i =
    1 + nsum {j | j < 4} (\j. if j < i then tr_tensor_diagonal_separator_parent_subpay G p s v j else 0)`;;

let tr_tensor_diagonal_separator_parent_prefix = new_definition
 `tr_tensor_diagonal_separator_parent_prefix (V:A->bool) (G:A#num->A#num) (rt:A->bool) (p:A->num#num)
                (s:A->num) (n:A->num) <=>
    !v. v IN V
        ==> (rt v ==> n v = 0) /\
            !i. i < 4 /\ tr_tensor_diagonal_separator_parent_child G p v i
                ==> n (FST (G (v,i))) = n v + tr_tensor_diagonal_separator_parent_start G p s v i`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PREFIX_EXISTS = prove
 (`!(V:A->bool) G rt p M (s:A->num).
     tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> p v IN tr_tensor_diagonal_separator_parent_label M) /\
     tr_tensor_diagonal_separator_parent_valid V G rt p
     ==> ?n. tr_tensor_diagonal_separator_parent_prefix V G rt p s n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:A->bool`; `MEASURE (\u:A. FST ((p:A->num#num) u))`;
                 `\(n:A->num) (v:A). if (rt:A->bool) v then 0
                                 else n (FST ((G:A#num->A#num) (v,SND ((p:A->num#num) v)))) +
                                      tr_tensor_diagonal_separator_parent_start G p (s:A->num)
                                        (FST (G (v,SND (p v)))) (SND (G (v,SND (p v))))`]
                TR_TENSOR_DIAGONAL_SEPARATOR_TRIANGULAR) THEN
  REWRITE_TAC[WF_MEASURE] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:A`; `f:A->num`; `g:A->num`] THEN REWRITE_TAC[MEASURE] THEN
   ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_IN_LABEL;
     TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_AT; TR_TENSOR_DIAGONAL_MAP_FLIP_IN];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:A->num` (CONJUNCTS_THEN2 (LABEL_TAC "fix") (K ALL_TAC))) THEN
  EXISTS_TAC `n:A->num` THEN ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_prefix;
    tr_tensor_diagonal_separator_parent_child; tr_tensor_diagonal_separator_parent_sends;
    TR_TENSOR_DIAGONAL_MAP_FLIP_IN;
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_ROOT_IFF; TR_TENSOR_DIAGONAL_MAP_FLIP_FLIP;
    TR_TENSOR_DIAGONAL_MAP_IN_DART]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PREFIX_UNIQUE = prove
 (`!(V:A->bool) G rt p M (s:A->num) n n'.
     tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> p v IN tr_tensor_diagonal_separator_parent_label M) /\
     tr_tensor_diagonal_separator_parent_valid V G rt p /\
     tr_tensor_diagonal_separator_parent_prefix V G rt p s n /\
     tr_tensor_diagonal_separator_parent_prefix V G rt p s n'
     ==> !v. v IN V ==> n v = n' v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL [`V:A->bool`; `G:A#num->A#num`; `rt:A->bool`; `p:A->num#num`; `M:num`;
                 `\v:A. (n:A->num) v = n' v`] TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_TOP_DOWN)) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_prefix]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_NSUM4 = prove
 (`!f. nsum {j:num | j < 4} f = f 0 + f 1 + f 2 + f 3`,
  GEN_TAC THEN
  SUBGOAL_THEN `{j:num | j < 4} = {0,1,2,3}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_NSUM4_PREFIX = prove
 (`!(f:num->num) i. i < 4 ==> nsum {j | j < 4} (\j. if j < i then f j else 0) + f i <= nsum {j | j < 4} f`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_NSUM4]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_FOUR = prove
 (`!a (f:num->num) x.
     a < x /\ x < a + (1 + nsum {j | j < 4} f)
     ==> ?i. i < 4 /\
             a + (1 + nsum {j | j < 4} (\j. if j < i then f j else 0)) <= x /\
             x < (a + (1 + nsum {j | j < 4} (\j. if j < i then f j else 0))) + f i`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_NSUM4]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PREFIX_WINDOW = prove
 (`!(V:A->bool) G rt p (s:A->num) n x v.
     tr_tensor_diagonal_map V G /\
     tr_tensor_diagonal_separator_parent_prefix V G rt p s n /\
     tr_tensor_diagonal_separator_parent_totals V G p (\v. 1) s /\
     v IN V /\ n v <= x /\ x < n v + s v
     ==> ?y. y IN V /\ n y = x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SPEC_TAC(`x:num`,`x:num`) THEN SPEC_TAC(`v:A`,`v:A`) THEN
  SUBGOAL_THEN `!k v:A x. v IN V /\ (s:A->num) v = k /\ (n:A->num) v <= x /\ x < n v + s v
                          ==> ?y. y IN V /\ n y = x`
    (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `k:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `x = (n:A->num) v` THENL [EXISTS_TAC `v:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->num) v = 1 + nsum {i | i < 4} (\i. tr_tensor_diagonal_separator_parent_subpay G p s v i)`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_totals]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(n:A->num) v`; `\i. tr_tensor_diagonal_separator_parent_subpay G p (s:A->num) v i`; `x:num`]
                TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_FOUR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lo") (LABEL_TAC "hi")))) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_separator_parent_child G (p:A->num#num) v i` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_subpay]; ALL_TAC] THEN
  SUBGOAL_THEN `FST ((G:A#num->A#num) (v,i)) IN V` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_FLIP_IN]; ALL_TAC] THEN
  SUBGOAL_THEN `(n:A->num) (FST ((G:A#num->A#num) (v,i))) = n v + tr_tensor_diagonal_separator_parent_start G p s v i`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_prefix]; ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_subpay; NSUM_DELETE; FINITE_NUMSEG_LT;
    tr_tensor_diagonal_separator_parent_start]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PREFIX_NUMBERING = prove
 (`!(V:A->bool) G rt p M (s:A->num) n.
     FINITE V /\ tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> p v IN tr_tensor_diagonal_separator_parent_label M) /\
     tr_tensor_diagonal_separator_parent_prefix V G rt p s n /\
     tr_tensor_diagonal_separator_parent_valid V G rt p /\
     tr_tensor_diagonal_separator_parent_totals V G p (\v. 1) s /\
     (?!x. x IN V /\ rt x)
     ==> (!v w. v IN V /\ w IN V /\ n v = n w ==> v = w) /\
         (!v. v IN V ==> n v < CARD V)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[EXISTS_UNIQUE_THM] o check (is_uexists o concl)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `r:A` STRIP_ASSUME_TAC) (LABEL_TAC "uniq")) THEN
  SUBGOAL_THEN `(s:A->num) r = CARD (V:A->bool)` (LABEL_TAC "sr") THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TOTALS_ROOT_VAL; NSUM_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN `(n:A->num) r = 0` (LABEL_TAC "nr") THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_prefix]; ALL_TAC] THEN
  SUBGOAL_THEN `!v:A. v IN V ==> (n:A->num) v + (s:A->num) v <= CARD (V:A->bool)` (LABEL_TAC "range") THENL
   [MATCH_MP_TAC(REWRITE_RULE[] (ISPECL [`V:A->bool`; `G:A#num->A#num`; `rt:A->bool`; `p:A->num#num`; `M:num`;
                    `\v:A. (n:A->num) v + (s:A->num) v <= CARD (V:A->bool)`]
                    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_TOP_DOWN)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC [`u:A`; `j:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(n:A->num) (FST ((G:A#num->A#num) (u,j))) = n u + tr_tensor_diagonal_separator_parent_start G p s u j /\
                    (s:A->num) (FST (G (u,j))) = tr_tensor_diagonal_separator_parent_subpay G p s u j /\
                    s u = 1 + nsum {i | i < 4} (\i. tr_tensor_diagonal_separator_parent_subpay G p s u i)`
        STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_prefix;
         tr_tensor_diagonal_separator_parent_subpay;
         tr_tensor_diagonal_separator_parent_totals];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`\i. tr_tensor_diagonal_separator_parent_subpay G p (s:A->num) u i`; `j:num`]
                    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_NSUM4_PREFIX) THEN
      ASM_REWRITE_TAC[tr_tensor_diagonal_separator_parent_start] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v:A. v IN V ==> (n:A->num) v < CARD (V:A->bool)` (LABEL_TAC "lt") THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_totals]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "lt" ACCEPT_TAC] THEN
  SUBGOAL_THEN `IMAGE (n:A->num) V = {x | x < CARD (V:A->bool)}` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PREFIX_WINDOW;
     ADD_CLAUSES];
    ALL_TAC] THEN
  ASM_SMT_TAC[CARD_IMAGE_EQ_INJ; CARD_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* Packaging the local certificates.                                         *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_parent_row = new_definition
 `tr_tensor_diagonal_separator_parent_row M t u =
    {((c:num#num),(a:num),(z:num)) | c IN tr_tensor_diagonal_separator_parent_label M /\ a < t + 1 /\ z < u}`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_LABEL_CROSS = prove
 (`!M. tr_tensor_diagonal_separator_parent_label M = {d | d < M} CROSS {q | q < 4}`,
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_IN_LABEL; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_ROW_CROSS = prove
 (`!M t u. tr_tensor_diagonal_separator_parent_row M t u =
           tr_tensor_diagonal_separator_parent_label M CROSS ({a | a < t + 1} CROSS {z | z < u})`,
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; tr_tensor_diagonal_separator_parent_row; IN_ELIM_THM;
              PAIR_EQ] THEN
  MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_IN_ROW = prove
 (`!M t u x. x IN tr_tensor_diagonal_separator_parent_row M t u <=>
             FST x IN tr_tensor_diagonal_separator_parent_label M /\ FST (SND x) < t + 1 /\ SND (SND x) < u`,
  REWRITE_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_ROW_CROSS; IN_CROSS; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_ROW_CARD = prove
 (`!M t u X.
     2 <= X /\ M <= X /\ t + 1 <= X EXP 2 /\ u <= X EXP 2
     ==> FINITE (tr_tensor_diagonal_separator_parent_row M t u) /\
         CARD (tr_tensor_diagonal_separator_parent_row M t u) <= X EXP 10`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_ROW_CROSS; TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_LABEL_CROSS] THEN
  SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; CARD_CROSS; CARD_NUMSEG_LT] THEN
  TRANS_TAC LE_TRANS `(X * X EXP 2) * (X EXP 2 * X EXP 2)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[LE_MULT2; EXP_2];
    SUBGOAL_THEN `(X * X EXP 2) * (X EXP 2 * X EXP 2) = X EXP 7` SUBST1_TAC THENL
     [CONV_TAC NUM_RING; ALL_TAC] THEN
    ASM_SMT_TAC[LE_EXP]]);;

let tr_tensor_diagonal_separator_parent_read = new_definition
 `tr_tensor_diagonal_separator_parent_read (e:((num#num)#num#num)#(num->((num#num)#num#num)#num)) i =
    if tr_tensor_diagonal_separator_parent_sends (FST (FST (SND e i))) (SND (SND e i))
    then FST (SND (FST (SND e i))) else 0`;;

let tr_tensor_diagonal_separator_parent_check = new_definition
 `tr_tensor_diagonal_separator_parent_check (e:((num#num)#num#num)#(num->((num#num)#num#num)#num)) r w <=>
    tr_tensor_diagonal_separator_parent_test (tr_tensor_diagonal_env_map FST e) r /\
    FST (SND (FST e)) = w + nsum {i | i < 4} (\i. tr_tensor_diagonal_separator_parent_read e i)`;;

let tr_tensor_diagonal_separator_parent_count_check = new_definition
 `tr_tensor_diagonal_separator_parent_count_check (e:((num#num)#num#num)#(num->((num#num)#num#num)#num)) r w <=>
    tr_tensor_diagonal_separator_parent_check e r w /\
    (r ==> SND (SND (FST e)) = FST (SND (FST e))) /\
    (!i. i < 4 ==> SND (SND (FST e)) = SND (SND (FST (SND e i))))`;;

let tr_tensor_diagonal_separator_parent_name_check = new_definition
 `tr_tensor_diagonal_separator_parent_name_check (e:((num#num)#num#num)#(num->((num#num)#num#num)#num)) r <=>
    tr_tensor_diagonal_separator_parent_check e r 1 /\
    (r ==> SND (SND (FST e)) = 0) /\
    (!i. i < 4 /\ tr_tensor_diagonal_separator_parent_sends (FST (FST (SND e i))) (SND (SND e i))
         ==> SND (SND (FST (SND e i))) =
             SND (SND (FST e)) +
             (1 + nsum {j | j < 4} (\j. if j < i then tr_tensor_diagonal_separator_parent_read e j else 0)))`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_READ_SUBPAY = prove
 (`!(G:A#num->A#num) (c:A->(num#num)#num#num) v i.
     i < 4
     ==> tr_tensor_diagonal_separator_parent_read (tr_tensor_diagonal_map_env G c v) i =
         tr_tensor_diagonal_separator_parent_subpay G (\v. FST (c v)) (\v. FST (SND (c v))) v i`,
  SIMP_TAC[tr_tensor_diagonal_separator_parent_read; TR_TENSOR_DIAGONAL_MAP_ENV_NBR;
           tr_tensor_diagonal_separator_parent_subpay; tr_tensor_diagonal_separator_parent_child]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_CHECKED = prove
 (`!(V:A->bool) G rt (wt:A->num) c.
     (!v. v IN V ==> tr_tensor_diagonal_separator_parent_check (tr_tensor_diagonal_map_env G c v) (rt v) (wt v))
     ==> tr_tensor_diagonal_separator_parent_valid V G rt (\v. FST (c v)) /\
         tr_tensor_diagonal_separator_parent_totals V G (\v. FST (c v)) wt (\v. FST (SND (c v)))`,
  ASM_SIMP_TAC[tr_tensor_diagonal_separator_parent_check; tr_tensor_diagonal_separator_parent_valid;
    tr_tensor_diagonal_separator_parent_totals; TR_TENSOR_DIAGONAL_MAP_ENV_MAP;
    TR_TENSOR_DIAGONAL_MAP_ENV_SELF; TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_READ_SUBPAY]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_CHECKED_PREFIX = prove
 (`!(V:A->bool) G rt c.
     (!v. v IN V ==> tr_tensor_diagonal_separator_parent_name_check (tr_tensor_diagonal_map_env G c v) (rt v))
     ==> tr_tensor_diagonal_separator_parent_prefix V G rt (\v. FST (c v)) (\v. FST (SND (c v)))
           (\v. SND (SND (c v)))`,
  ASM_SIMP_TAC[tr_tensor_diagonal_separator_parent_name_check;
    tr_tensor_diagonal_separator_parent_prefix; TR_TENSOR_DIAGONAL_MAP_ENV_SELF;
    tr_tensor_diagonal_separator_parent_child; TR_TENSOR_DIAGONAL_MAP_ENV_NBR;
    tr_tensor_diagonal_separator_parent_start; TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_READ_SUBPAY]);;

(* A labelling with rows that passes the checks: its first components are a  *)
(* typed valid parent labelling and its second components are their totals.  *)

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_CHECKED_ROW = prove
 (`!(V:A->bool) G rt (wt:A->num) M t u c.
     (!v. v IN V ==> c v IN tr_tensor_diagonal_separator_parent_row M t u) /\
     (!v. v IN V
          ==> tr_tensor_diagonal_separator_parent_check
                (tr_tensor_diagonal_map_env G c v) (rt v) (wt v))
     ==> (!v. v IN V ==> FST (c v) IN tr_tensor_diagonal_separator_parent_label M) /\
         tr_tensor_diagonal_separator_parent_valid V G rt (\v. FST (c v)) /\
         tr_tensor_diagonal_separator_parent_totals V G (\v. FST (c v)) wt (\v. FST (SND (c v)))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_IN_ROW;
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_CHECKED]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_COUNT = prove
 (`!(V:A->bool) G rt (wt:A->num) M t u c v.
     FINITE V /\ tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> c v IN tr_tensor_diagonal_separator_parent_row M t u) /\
     (?!x. x IN V /\ rt x) /\
     (!v. v IN V ==> tr_tensor_diagonal_separator_parent_count_check (tr_tensor_diagonal_map_env G c v) (rt v) (wt v)) /\
     v IN V
     ==> SND (SND (c v)) = nsum V wt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[EXISTS_UNIQUE_THM] o check (is_uexists o concl)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `r:A` STRIP_ASSUME_TAC) (K ALL_TAC)) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_CHECKED_ROW) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_count_check]; STRIP_TAC] THEN
  SUBGOAL_THEN `FST (SND ((c:A->(num#num)#num#num) r)) = nsum (V:A->bool) (wt:A->num)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `rt:A->bool`; `\v. FST ((c:A->(num#num)#num#num) v)`; `M:num`;
                   `wt:A->num`; `\v. FST (SND ((c:A->(num#num)#num#num) v))`; `r:A`]
                  TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TOTALS_ROOT_VAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `\v. SND (SND ((c:A->(num#num)#num#num) v))`; `r:A`;
    `v:A`]
                TR_TENSOR_DIAGONAL_MAP_REACH_CONST) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_count_check; TR_TENSOR_DIAGONAL_MAP_ENV_SELF;
    TR_TENSOR_DIAGONAL_MAP_IN_DART; TR_TENSOR_DIAGONAL_MAP_ENV_NBR;
      TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_PRECONN; tr_tensor_diagonal_map_preconn]);;

let tr_tensor_diagonal_separator_parent_sum_scheme = new_definition
 `tr_tensor_diagonal_separator_parent_sum_scheme M B =
    tr_tensor_diagonal_mk_sum_scheme (tr_tensor_diagonal_separator_parent_row M (M * B) (M * B + 1))
      (\e r w. tr_tensor_diagonal_separator_parent_count_check e r w)
      (\(r:(num#num)#num#num). SND (SND r))`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TRIPLE_EQ = prove
 (`!(x:A#B#C) a b c. x = (a,b,c) <=> FST x = a /\ FST (SND x) = b /\ SND (SND x) = c`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_CHILD_CONG = prove
 (`!(V:A->bool) G p p' v i.
     tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p' v = p v) /\ v IN V /\ i < 4
     ==> (tr_tensor_diagonal_separator_parent_child G p' v i <=> tr_tensor_diagonal_separator_parent_child G p v i)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_separator_parent_child; TR_TENSOR_DIAGONAL_MAP_FLIP_IN]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_SUBPAY_CONG = prove
 (`!(V:A->bool) G p p' (s:A->num) s' v i.
     tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p' v = p v /\ s' v = s v) /\ v IN V /\ i < 4
     ==> tr_tensor_diagonal_separator_parent_subpay G p' s' v i = tr_tensor_diagonal_separator_parent_subpay G p s v i`,
  ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_subpay;
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_CHILD_CONG; TR_TENSOR_DIAGONAL_MAP_FLIP_IN]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TOTALS_CONG = prove
 (`!(V:A->bool) G p p' (wt:A->num) s.
     tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p' v = p v)
     ==> (tr_tensor_diagonal_separator_parent_totals V G p' wt s <=>
          tr_tensor_diagonal_separator_parent_totals V G p wt s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_separator_parent_totals] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> (a ==> b <=> a ==> c)`) THEN DISCH_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[NSUM_EQ;
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_SUBPAY_CONG]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PREFIX_CONG = prove
 (`!(V:A->bool) G rt p p' (s:A->num) s' n.
     tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p' v = p v /\ s' v = s v)
     ==> (tr_tensor_diagonal_separator_parent_prefix V G rt p' s' n <=>
          tr_tensor_diagonal_separator_parent_prefix V G rt p s n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_separator_parent_prefix] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> (a ==> b <=> a ==> c)`) THEN DISCH_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(a ==> (b <=> b') /\ (c <=> c')) ==> (a /\ b ==> c <=> a /\ b' ==> c')`) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_CHILD_CONG THEN EXISTS_TAC `V:A->bool` THEN ASM_MESON_TAC[];
    REWRITE_TAC[tr_tensor_diagonal_separator_parent_start] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[NSUM_EQ;
      TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_SUBPAY_CONG]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_SUM_WITNESS = prove
 (`!(V:A->bool) G rt p (wt:A->num) s z v.
     tr_tensor_diagonal_separator_parent_valid V G rt p /\
     tr_tensor_diagonal_separator_parent_totals V G p wt s /\
     (!v. v IN V /\ rt v ==> z = s v) /\ v IN V
     ==> tr_tensor_diagonal_separator_parent_count_check
           (tr_tensor_diagonal_map_env G (\v. p v,s v,z) v) (rt v) (wt v)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_separator_parent_valid;
    tr_tensor_diagonal_separator_parent_totals; tr_tensor_diagonal_separator_parent_count_check;
    tr_tensor_diagonal_separator_parent_check; TR_TENSOR_DIAGONAL_MAP_ENV_MAP;
    TR_TENSOR_DIAGONAL_MAP_ENV_SELF; ETA_AX; TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_READ_SUBPAY;
      TR_TENSOR_DIAGONAL_MAP_ENV_NBR]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_NAME_WITNESS = prove
 (`!(V:A->bool) G rt p (s:A->num) n v.
     tr_tensor_diagonal_separator_parent_valid V G rt p /\
     tr_tensor_diagonal_separator_parent_totals V G p (\v. 1) s /\
     tr_tensor_diagonal_separator_parent_prefix V G rt p s n /\ v IN V
     ==> tr_tensor_diagonal_separator_parent_name_check
           (tr_tensor_diagonal_map_env G (\v. p v,s v,n v) v) (rt v)`,
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_separator_parent_valid;
    tr_tensor_diagonal_separator_parent_totals; tr_tensor_diagonal_separator_parent_prefix;
    tr_tensor_diagonal_separator_parent_name_check; tr_tensor_diagonal_separator_parent_check;
    TR_TENSOR_DIAGONAL_MAP_ENV_MAP; TR_TENSOR_DIAGONAL_MAP_ENV_SELF;
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_READ_SUBPAY; ETA_AX; IMP_CONJ;
    TR_TENSOR_DIAGONAL_MAP_ENV_NBR; tr_tensor_diagonal_separator_parent_start;
    tr_tensor_diagonal_separator_parent_child]);;

(* Its components are the given parent labelling and totals.                 *)

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_CHECKED_UNIQUE = prove
 (`!(V:A->bool) G rt (wt:A->num) M t u p s c.
     tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> p v IN tr_tensor_diagonal_separator_parent_label M) /\
     tr_tensor_diagonal_separator_parent_valid V G rt p /\
     tr_tensor_diagonal_separator_parent_totals V G p wt s /\
     (!v. v IN V ==> c v IN tr_tensor_diagonal_separator_parent_row M t u) /\
     (!v. v IN V
          ==> tr_tensor_diagonal_separator_parent_check
                (tr_tensor_diagonal_map_env G c v) (rt v) (wt v))
     ==> !v. v IN V ==> FST (c v) = p v /\ FST (SND (c v)) = s v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_CHECKED_ROW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TOTALS) THEN
  MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `p:A->num#num`;
                 `\v. FST ((c:A->(num#num)#num#num) v)`; `wt:A->num`;
                 `\v. FST (SND ((c:A->(num#num)#num#num) v))`]
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TOTALS_CONG) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_unique_labelling;
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_UNIQUE]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_SUM_SCHEME = prove
 (`!M B. tr_tensor_diagonal_sum_scheme M B (tr_tensor_diagonal_separator_parent_sum_scheme M B)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_sum_scheme; tr_tensor_diagonal_separator_parent_sum_scheme;
              tr_tensor_diagonal_sum_scheme_alphabet; tr_tensor_diagonal_sum_scheme_test;
              tr_tensor_diagonal_sum_scheme_total] THEN
  MP_TAC(SPECL [`M:num`; `M * B`; `M * B + 1`; `M + B + 2`] TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_ROW_CARD) THEN
  ANTS_TAC THENL [REWRITE_TAC[EXP_2] THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `wt:num->num`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[EXISTS_UNIQUE_THM] o check (is_uexists o concl)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) (LABEL_TAC "uniq")) THEN
    MP_TAC(ISPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `M:num`]
                  TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_EXISTS_VALID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `p:num->num#num` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `p:num->num#num`; `M:num`; `wt:num->num`]
                  TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TOTALS) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_unique_labelling; IN_UNIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num->num` (ASSUME_TAC o CONJUNCT1)) THEN
    SUBGOAL_THEN `nsum V (wt:num->num) <= M * B` ASSUME_TAC THENL
     [TRANS_TAC LE_TRANS `CARD (V:num->bool) * B` THEN ASM_SIMP_TAC[NSUM_BOUND; LE_MULT_RCANCEL];
       ALL_TAC] THEN
    MP_TAC(ISPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `p:num->num#num`; `M:num`;
      `wt:num->num`;
                   `s:num->num`] TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TOTALS_BOUND) THEN
    MP_TAC(ISPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `p:num->num#num`; `M:num`;
      `wt:num->num`;
                   `s:num->num`; `r:num`] TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TOTALS_ROOT_VAL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    EXISTS_TAC `\v:num. (p:num->num#num) v,(s:num->num) v,s r` THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_IN_ROW; GSYM ADD1; LT_SUC_LE] THEN
       ASM_MESON_TAC[LE_TRANS];
      X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_SUM_WITNESS THEN
      EXISTS_TAC `V:num->bool` THEN ASM_MESON_TAC[];
      X_GEN_TAC `c':num->(num#num)#num#num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `wt:num->num`; `M:num`; `M
        * B`;
                     `M * B + 1`; `c':num->(num#num)#num#num`]
                       TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_COUNT) THEN
      MP_TAC(ISPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `wt:num->num`; `M:num`; `M
        * B`;
                     `M * B + 1`; `p:num->num#num`; `s:num->num`; `c':num->(num#num)#num#num`]
        TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_CHECKED_UNIQUE) THEN
      ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_count_check]];
    MAP_EVERY X_GEN_TAC [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `wt:num->num`;
                         `c:num->(num#num)#num#num`; `v:num`] THEN
    STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_COUNT THEN
    MAP_EVERY EXISTS_TAC [`G:num#num->num#num`; `rt:num->bool`; `M:num`; `M * B`; `M * B + 1`] THEN
    ASM_REWRITE_TAC[]]);;

let tr_tensor_diagonal_separator_parent_name_scheme = new_definition
 `tr_tensor_diagonal_separator_parent_name_scheme M =
    tr_tensor_diagonal_mk_name_scheme (tr_tensor_diagonal_separator_parent_row M M M)
      (\e r. tr_tensor_diagonal_separator_parent_name_check e r)
      (\(r:(num#num)#num#num). SND (SND r))`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_NAME_SCHEME = prove
 (`!M. tr_tensor_diagonal_name_scheme M (tr_tensor_diagonal_separator_parent_name_scheme M)`,
  GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_name_scheme; tr_tensor_diagonal_separator_parent_name_scheme;
              tr_tensor_diagonal_name_scheme_alphabet; tr_tensor_diagonal_name_scheme_test;
              tr_tensor_diagonal_name_scheme_name] THEN
  MP_TAC(SPECL [`M:num`; `M:num`; `M:num`; `M + 2`] TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_ROW_CARD) THEN
  ANTS_TAC THENL [REWRITE_TAC[EXP_2] THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_IN_ROW];
    MAP_EVERY X_GEN_TAC [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `M:num`]
                  TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_EXISTS_VALID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `p:num->num#num` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `p:num->num#num`; `M:num`; `\v:num. 1`]
                  TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TOTALS) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_unique_labelling; IN_UNIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num->num` (ASSUME_TAC o CONJUNCT1)) THEN
    MP_TAC(ISPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `p:num->num#num`; `M:num`; `s:num->num`]
                  TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PREFIX_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num->num`) THEN
    MP_TAC(ISPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `p:num->num#num`; `M:num`; `s:num->num`;
                   `n:num->num`] TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PREFIX_NUMBERING) THEN
    MP_TAC(ISPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `p:num->num#num`; `M:num`;
      `\v:num. 1`;
                   `s:num->num`] TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TOTALS_BOUND) THEN
    ASM_SIMP_TAC[NSUM_CONST; MULT_CLAUSES] THEN DISCH_TAC THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2)
      THEN
    EXISTS_TAC `\v:num. (p:num->num#num) v,(s:num->num) v,(n:num->num) v` THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_IN_ROW];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_NAME_WITNESS];
      X_GEN_TAC `c':num->(num#num)#num#num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `\v:num. 1`; `M:num`;
        `M:num`; `M:num`;
                     `p:num->num#num`; `s:num->num`; `c':num->(num#num)#num#num`]
        TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_CHECKED_UNIQUE) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_name_check]; DISCH_TAC] THEN
      SUBGOAL_THEN `!v:num. v IN V ==> SND (SND ((c':num->(num#num)#num#num) v)) = n v` ASSUME_TAC
        THENL
       [MATCH_MP_TAC(REWRITE_RULE[] (ISPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `p:num->num#num`;
           `M:num`; `s:num->num`; `\v. SND (SND ((c':num->(num#num)#num#num) v))`; `n:num->num`]
           TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PREFIX_UNIQUE)) THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_CHECKED_PREFIX) THEN
        MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PREFIX_CONG THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_TRIPLE_EQ]]];
    MAP_EVERY X_GEN_TAC [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `c:num->(num#num)#num#num`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `\v:num. 1`; `M:num`;
      `M:num`; `M:num`;
                   `c:num->(num#num)#num#num`] TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_CHECKED_ROW) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_name_check]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `\v. FST ((c:num->(num#num)#num#num) v)`;
                   `M:num`; `\v. FST (SND ((c:num->(num#num)#num#num) v))`;
                   `\v. SND (SND ((c:num->(num#num)#num#num) v))`]
                  TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PREFIX_NUMBERING) THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_CHECKED_PREFIX] THEN
    DISCH_THEN(LABEL_TAC "inj" o CONJUNCT1) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_PRECONN];
      USE_THEN "inj" ACCEPT_TAC;
      SUBGOAL_THEN `CARD (IMAGE (\v. SND (SND ((c:num->(num#num)#num#num) v))) V) = CARD (V:num->bool)`
        (SUBST1_TAC o SYM) THENL
       [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN USE_THEN "inj" ACCEPT_TAC; ALL_TAC] THEN
      TRANS_TAC LE_TRANS `CARD {x:num | x < M}` THEN CONJ_TAC THENL
       [MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_IN_ROW];
        REWRITE_TAC[CARD_NUMSEG_LT; LE_REFL]]];
    MAP_EVERY X_GEN_TAC [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `c:num->(num#num)#num#num`; `v:num`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `\v:num. 1`; `M:num`;
      `M:num`; `M:num`;
                   `c:num->(num#num)#num#num`] TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_CHECKED_ROW) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_separator_parent_name_check]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`V:num->bool`; `G:num#num->num#num`; `rt:num->bool`; `\v. FST ((c:num->(num#num)#num#num) v)`;
                   `M:num`; `v:num`] TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_VALID_PATH) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_PATH_REACHED]]);;

let TR_TENSOR_DIAGONAL_HAS_NAMES_ASSEMBLY_STEP = prove
 (`(!M. ?N:(num)tr_tensor_diagonal_name_scheme.
        tr_tensor_diagonal_name_scheme M N) /\
   (!M B. ?S:(num)tr_tensor_diagonal_sum_scheme.
          tr_tensor_diagonal_sum_scheme M B S)`,
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_NAME_SCHEME_TO_NUM;
     TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_NAME_SCHEME];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SUM_SCHEME_TO_NUM;
      TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_SUM_SCHEME]]);;
