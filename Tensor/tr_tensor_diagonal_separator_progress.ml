(* ------------------------------------------------------------------------- *)
(* Merging parts by heavy arcs: for a connected partition p of a map, a      *)
(* round merges parts along a star forest given by an idempotent f on part   *)
(* names, each merger using an arc that is heavy for its source (load =      *)
(* Q times boundary degree plus size). One round keeps the loads controlled  *)
(* and, with sparse simple minors, decreases the number of crossing darts    *)
(* geometrically to a floor; iterating gives the separator specification     *)
(* tr_tensor_diagonal_cut (TR_TENSOR_DIAGONAL_SEPARATOR_ITERATES).           *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_map.ml and             *)
(* Tensor/tr_tensor_diagonal_separator_spec.ml):                             *)
(* - The vertices are a finite set V of a type A; the labels are a finite    *)
(*   set Ix of a type I. Labellings p : A->I map V into Ix (hypothesis where *)
(*   used); f : I->I maps Ix into Ix. Sums over the labels are nsum over Ix, *)
(*   sums over the vertices and over the darts are nsum over V and           *)
(*   tr_tensor_diagonal_dart V; the number of vertices is CARD V.            *)
(* - tr_tensor_diagonal_separator_vol and tr_tensor_diagonal_separator_wt    *)
(*   take the vertex set; tr_tensor_diagonal_separator_degree,               *)
(*   tr_tensor_diagonal_separator_load and tr_tensor_diagonal_separator_step *)
(*   also take the label set Ix. tr_tensor_diagonal_separator_step includes  *)
(*   the typing of f (f maps Ix into Ix) and quantifies its conditions over  *)
(*   Ix.                                                                     *)
(* - tr_tensor_diagonal_separator_led and tr_tensor_diagonal_map_part take   *)
(*   the vertex set. Theorems assume the map validity                        *)
(*   tr_tensor_diagonal_map V G where paths or the flip involution are used. *)
(* - TR_TENSOR_DIAGONAL_SEPARATOR_ITERATES: p 0 = n and the round equations  *)
(*   are stated on V.                                                        *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 42 of the 43 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_separator_spec.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Led partitions.                                                           *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_led = new_definition
 `tr_tensor_diagonal_separator_led (V:A->bool) (G:A#num->A#num) (n:A->I) (p:A->I) <=>
    tr_tensor_diagonal_map_part V G p /\
    !v. v IN V ==> ?w. w IN V /\ p w = p v /\ n w = p v`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_LED_BASE = prove
 (`!(V:A->bool) G (n:A->I).
     (!v w. v IN V /\ w IN V /\ n v = n w ==> v = w)
     ==> tr_tensor_diagonal_separator_led V G n n`,
  ASM_SMT_TAC[tr_tensor_diagonal_separator_led; tr_tensor_diagonal_map_part;
    tr_tensor_diagonal_map_preconn; TR_TENSOR_DIAGONAL_MAP_REACH_REFL]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FLOOD = prove
 (`!(V:A->bool) G s t x y.
     tr_tensor_diagonal_map V G /\
     tr_tensor_diagonal_map_preconn {v | v IN V /\ s v} (tr_tensor_diagonal_map_induce G s) /\
     (!v. v IN V /\ s v ==> t v) /\ x IN V /\ s x /\ y IN V /\ s y
     ==> tr_tensor_diagonal_map_reach (tr_tensor_diagonal_map_induce G t) x y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_map_induce (G:A#num->A#num) s`; `x:A`; `y:A`;
                 `\z:A. z IN V /\ s z /\ tr_tensor_diagonal_map_reach (tr_tensor_diagonal_map_induce G t) x z`]
                TR_TENSOR_DIAGONAL_MAP_REACH_INDUCT) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_REACH_REFL; tr_tensor_diagonal_map_induce;
    TR_TENSOR_DIAGONAL_MAP_FLIP_IN; TR_TENSOR_DIAGONAL_MAP_REACH_TRANS;
    TR_TENSOR_DIAGONAL_MAP_ADJ_REACH; tr_tensor_diagonal_map_adj; tr_tensor_diagonal_map_preconn]);;

(* ------------------------------------------------------------------------- *)
(* Volumes, arc weights, degrees, loads.                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_vol = new_definition
 `tr_tensor_diagonal_separator_vol (V:A->bool) (p:A->I) i =
    nsum V (\v. if p v = i then 1 else 0)`;;

let tr_tensor_diagonal_separator_wt = new_definition
 `tr_tensor_diagonal_separator_wt (V:A->bool) (G:A#num->A#num) (p:A->I) i j =
    nsum (tr_tensor_diagonal_dart V)
      (\d. if p (FST d) = i /\ ~(i = j) /\ p (FST (G d)) = j then 1 else 0)`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_PROG_NSUM_INDICATOR = prove
 (`!(s:A->bool) P. FINITE s ==> nsum s (\x. if P x then 1 else 0) = CARD {x | x IN s /\ P x}`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM NSUM_RESTRICT_SET; NSUM_CONST; FINITE_RESTRICT;
    MULT_CLAUSES]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PROG_PICK_R = prove
 (`!(s:A->bool) a (g:A->num). a IN s ==> nsum s (\x. if x = a then g x else 0) = g a`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM NSUM_RESTRICT_SET;
    SET_RULE `(a:A) IN s ==> {x | x IN s /\ x = a} = {a}`; NSUM_SING]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PROG_PICK_L = prove
 (`!(s:A->bool) a (g:A->num). a IN s ==> nsum s (\x. if a = x then g x else 0) = g a`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM NSUM_RESTRICT_SET;
    SET_RULE `(a:A) IN s ==> {x | x IN s /\ a = x} = {a}`; NSUM_SING]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PROG_DART_SUM = prove
 (`!(V:A->bool) g. FINITE V ==> nsum (tr_tensor_diagonal_dart V) g = nsum V (\v. nsum {t | t < 4} (\t. g (v,t)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:A->bool`; `\v:A. {t:num | t < 4}`; `\(v:A) (t:num). (g:A#num->num) (v,t)`]
                NSUM_NSUM_PRODUCT) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_dart; tr_tensor_diagonal_port; CROSS] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_VOL_CARD = prove
 (`!(V:A->bool) (p:A->I) i.
     FINITE V ==> tr_tensor_diagonal_separator_vol V p i = CARD {v | v IN V /\ p v = i}`,
  SIMP_TAC[tr_tensor_diagonal_separator_vol; TR_TENSOR_DIAGONAL_SEPARATOR_PROG_NSUM_INDICATOR]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_WT_SYMM = prove
 (`!(V:A->bool) G (p:A->I) i j.
     FINITE V /\ tr_tensor_diagonal_map V G
     ==> tr_tensor_diagonal_separator_wt V G p i j = tr_tensor_diagonal_separator_wt V G p j i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_separator_wt] THEN
  MP_TAC(ISPECL [`\d:A#num. if (p:A->I) (FST d) = j /\ ~(j = i) /\ p (FST ((G:A#num->A#num) d)) = i then 1 else 0`;
                 `G:A#num->A#num`; `tr_tensor_diagonal_dart (V:A->bool)`] NSUM_BIJECTION) THEN
  ASM_SMT_TAC[NSUM_EQ; o_THM; tr_tensor_diagonal_map]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_DART_OF_POS = prove
 (`!(V:A->bool) G (p:A->I) i j.
     0 < tr_tensor_diagonal_separator_wt V G p i j
     ==> ?d. d IN tr_tensor_diagonal_dart V /\ p (FST d) = i /\ ~(i = j) /\ p (FST (G d)) = j`,
  ASM_SMT_TAC[tr_tensor_diagonal_separator_wt; NSUM_EQ_0]);;

let tr_tensor_diagonal_separator_degree = new_definition
 `tr_tensor_diagonal_separator_degree (V:A->bool) (G:A#num->A#num) (Ix:I->bool) (p:A->I) i =
    nsum Ix (\j. tr_tensor_diagonal_separator_wt V G p i j)`;;

let tr_tensor_diagonal_separator_load = new_definition
 `tr_tensor_diagonal_separator_load (V:A->bool) (G:A#num->A#num) (Ix:I->bool) (p:A->I) Q i =
    Q * tr_tensor_diagonal_separator_degree V G Ix p i + tr_tensor_diagonal_separator_vol V p i`;;

(* The properties of one round, with the typing of f.                        *)

let tr_tensor_diagonal_separator_step = new_definition
 `tr_tensor_diagonal_separator_step (V:A->bool) (G:A#num->A#num) (Ix:I->bool) (p:A->I) Q (f:I->I) <=>
    (!i. i IN Ix ==> f i IN Ix) /\
    (!i. i IN Ix ==> f (f i) = f i) /\
    (!i. i IN Ix /\ ~(f i = i)
         ==> tr_tensor_diagonal_separator_load V G Ix p Q i <
             (1024 * Q) * tr_tensor_diagonal_separator_wt V G p i (f i)) /\
    (!i j. i IN Ix /\ j IN Ix /\ f i = i /\ f j = j
           ==> (1024 * Q) * tr_tensor_diagonal_separator_wt V G p i j <=
               tr_tensor_diagonal_separator_load V G Ix p Q i)`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_STEP_DART = prove
 (`!(V:A->bool) G (Ix:I->bool) p Q f i.
     tr_tensor_diagonal_separator_step V G Ix p Q f /\ i IN Ix /\ ~(f i = i)
     ==> ?d. d IN tr_tensor_diagonal_dart V /\ p (FST d) = i /\ ~(i = f i) /\ p (FST (G d)) = f i`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_DART_OF_POS THEN
  ASM_SMT_TAC[tr_tensor_diagonal_separator_step]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_STEP_LED = prove
 (`!(V:A->bool) G (Ix:I->bool) n p Q f.
     tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v IN Ix) /\
     tr_tensor_diagonal_separator_step V G Ix p Q f /\ tr_tensor_diagonal_separator_led V G n p
     ==> tr_tensor_diagonal_separator_led V G n (\v. f (p v))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "typ")
    (CONJUNCTS_THEN2 (LABEL_TAC "step") (LABEL_TAC "led")))) THEN
  USE_THEN "step" (CONJUNCTS_THEN2 (LABEL_TAC "fIx") (CONJUNCTS_THEN2 (LABEL_TAC "idem") (K ALL_TAC)) o
                   REWRITE_RULE[tr_tensor_diagonal_separator_step]) THEN
  USE_THEN "led" (CONJUNCTS_THEN2 (LABEL_TAC "part") (LABEL_TAC "leader") o
                  REWRITE_RULE[tr_tensor_diagonal_separator_led; tr_tensor_diagonal_map_part]) THEN
  SUBGOAL_THEN `!i x:A. x IN V /\ (f:I->I) (p x) = i
                        ==> ?y. y IN V /\ f (p y) = i /\
                                tr_tensor_diagonal_map_reach
                                  (tr_tensor_diagonal_map_induce (G:A#num->A#num) (\v. f (p v) = i)) x y /\
                                p y = i` (LABEL_TAC "tc") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `(f:I->I) (p (x:A)) = p x` THENL
     [EXISTS_TAC `x:A` THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_REACH_REFL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `Ix:I->bool`; `p:A->I`; `Q:num`; `f:I->I`;
      `(p:A->I) x`]
                  TR_TENSOR_DIAGONAL_SEPARATOR_STEP_DART) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:A#num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `FST ((G:A#num->A#num) d)` THEN
    SUBGOAL_THEN `FST (d:A#num) IN V /\ SND d < 4 /\ FST ((G:A#num->A#num) d) IN V /\
                  (f:I->I) (p (FST (G d))) = i /\ f i = i` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_map; TR_TENSOR_DIAGONAL_MAP_IN_DART]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC TR_TENSOR_DIAGONAL_MAP_REACH_TRANS `FST (d:A#num)` THEN CONJ_TAC
      THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_FLOOD THEN
      MAP_EVERY EXISTS_TAC [`V:A->bool`; `\v:A. (p:A->I) v = p x`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_ADJ_REACH; tr_tensor_diagonal_map_adj;
        tr_tensor_diagonal_map_induce]];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_led; tr_tensor_diagonal_map_part] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:I` THEN REWRITE_TAC[tr_tensor_diagonal_map_preconn; IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "tc" (MP_TAC o SPECL [`i:I`; `x:A`]) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]
      THEN
    DISCH_THEN(X_CHOOSE_THEN `x':A` STRIP_ASSUME_TAC) THEN
    USE_THEN "tc" (MP_TAC o SPECL [`i:I`; `y:A`]) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]
      THEN
    DISCH_THEN(X_CHOOSE_THEN `y':A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(f:I->I) i = i` ASSUME_TAC THENL
     [UNDISCH_TAC `(f:I->I) (p (x':A)) = i` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    TRANS_TAC TR_TENSOR_DIAGONAL_MAP_REACH_TRANS `x':A` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC TR_TENSOR_DIAGONAL_MAP_REACH_TRANS `y':A` THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_FLOOD THEN
      MAP_EVERY EXISTS_TAC [`V:A->bool`; `\v:A. (p:A->I) v = i`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_REACH_SYMM THEN
      EXISTS_TAC `{v:A | v IN V /\ (f:I->I) (p v) = i}` THEN ASM_SIMP_TAC[IN_ELIM_THM;
        TR_TENSOR_DIAGONAL_MAP_INDUCE]];
    X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    USE_THEN "tc" (MP_TAC o SPECL [`(f:I->I) (p (v:A))`; `v:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "leader" (MP_TAC o SPEC `x:A`) THEN ASM_SMT_TAC[]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PROG_DELTA2 = prove
 (`!(Ix:I->bool) R a b.
     a IN Ix /\ b IN Ix
     ==> nsum Ix (\i. nsum Ix (\j. if R i j /\ a = i /\ ~(i = j) /\ b = j then 1 else 0)) =
         if R a b /\ ~(a = b) then 1 else 0`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `nsum (Ix:I->bool) (\i. if a = i then (if R i b /\ ~(i = b) then 1 else 0) else 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    ASM_SMT_TAC[NSUM_EQ; TR_TENSOR_DIAGONAL_SEPARATOR_PROG_PICK_L];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PROG_PICK_L]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PROG_WT_ROW = prove
 (`!(V:A->bool) G (Ix:I->bool) p i P.
     FINITE V /\ FINITE Ix /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v IN Ix)
     ==> nsum Ix (\j. if P j then tr_tensor_diagonal_separator_wt V G p i j else 0) =
         nsum (tr_tensor_diagonal_dart V)
           (\d. if P (p (FST (G d))) /\ p (FST d) = i /\ ~(i = p (FST (G d))) then 1 else 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_dart (V:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FINITE_DART]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_wt] THEN
  TRANS_TAC EQ_TRANS `nsum (Ix:I->bool) (\j. nsum (tr_tensor_diagonal_dart V) (\d. if P j /\
    (p:A->I) (FST d) = i /\ ~(i = j) /\ p (FST ((G:A#num->A#num) d)) = j then 1 else 0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN ASM_SMT_TAC[NSUM_0]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) NSUM_SWAP o lhs o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `d:A#num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(p:A->I) (FST ((G:A#num->A#num) d)) IN Ix` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_map; TR_TENSOR_DIAGONAL_MAP_IN_DART]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `nsum (Ix:I->bool) (\j. if j = (p:A->I) (FST ((G:A#num->A#num) d)) then (if P j
    /\ p (FST d) = i /\ ~(i = j) then 1 else 0) else 0)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[NSUM_EQ];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PROG_PICK_R]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PROG_WT_SUM = prove
 (`!(V:A->bool) G (Ix:I->bool) p R.
     FINITE V /\ FINITE Ix /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v IN Ix)
     ==> nsum Ix (\i. nsum Ix (\j. if R i j then tr_tensor_diagonal_separator_wt V G p i j else 0)) =
         nsum (tr_tensor_diagonal_dart V)
           (\d. if R (p (FST d)) (p (FST (G d))) /\ ~(p (FST d) = p (FST (G d))) then 1 else 0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_wt] THEN
  TRANS_TAC EQ_TRANS `nsum (Ix:I->bool) (\i. nsum (tr_tensor_diagonal_dart V) (\d. nsum Ix (\j. if R
    i j /\ (p:A->I) (FST d) = i /\ ~(i = j) /\ p (FST ((G:A#num->A#num) d)) = j then 1 else 0)))`
    THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `nsum (Ix:I->bool) (\j. nsum (tr_tensor_diagonal_dart V) (\d. if R i j /\
      (p:A->I) (FST d) = i /\ ~(i = j) /\ p (FST ((G:A#num->A#num) d)) = j then 1 else 0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN ASM_SMT_TAC[NSUM_0];
      W(MP_TAC o PART_MATCH (lhs o rand) NSUM_SWAP o lhs o snd) THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FINITE_DART]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) NSUM_SWAP o lhs o snd) THEN
  ASM_SMT_TAC[NSUM_EQ; TR_TENSOR_DIAGONAL_SEPARATOR_PROG_DELTA2; tr_tensor_diagonal_map;
    TR_TENSOR_DIAGONAL_MAP_IN_DART; TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FINITE_DART]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_HIST = prove
 (`!(V:A->bool) G (Ix:I->bool) p i P.
     FINITE V /\ FINITE Ix /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v IN Ix)
     ==> nsum Ix (\j. if P j then tr_tensor_diagonal_separator_wt V G p i j else 0) =
         nsum V (\v. if p v = i
                     then nsum {t | t < 4}
                            (\t. if ~(i = p (FST (G (v,t)))) /\ P (p (FST (G (v,t)))) then 1 else 0)
                     else 0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PROG_WT_ROW; TR_TENSOR_DIAGONAL_SEPARATOR_PROG_DART_SUM] THEN
  MATCH_MP_TAC NSUM_EQ THEN ASM_SMT_TAC[NSUM_0; NSUM_EQ]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_DEGREE_LE = prove
 (`!(V:A->bool) G (Ix:I->bool) p i.
     FINITE V /\ FINITE Ix
     ==> tr_tensor_diagonal_separator_degree V G Ix p i <= 4 * tr_tensor_diagonal_separator_vol V p i`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_dart (V:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FINITE_DART]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_degree; tr_tensor_diagonal_separator_wt] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) NSUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `nsum (tr_tensor_diagonal_dart V) (\d:A#num. if (p:A->I) (FST d) = i then 1 else 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `d:A#num` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[NSUM_0; LE_REFL] THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `nsum (Ix:I->bool) (\j. if j = (p:A->I) (FST ((G:A#num->A#num) d)) then 1 else 0)` THEN
    ASM_SMT_TAC[NSUM_LE; NSUM_DELTA];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PROG_DART_SUM; NSUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
                 NSUM_LMUL; tr_tensor_diagonal_separator_vol; LE_REFL]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SUM_DEGREE = prove
 (`!(V:A->bool) G (Ix:I->bool) p.
     FINITE V /\ FINITE Ix /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v IN Ix)
     ==> nsum Ix (\i. tr_tensor_diagonal_separator_degree V G Ix p i) = tr_tensor_diagonal_map_cross V G p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_separator_degree; tr_tensor_diagonal_map_cross] THEN
  MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `Ix:I->bool`; `p:A->I`; `\i:I j:I. T`]
                TR_TENSOR_DIAGONAL_SEPARATOR_PROG_WT_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PROG_NSUM_INDICATOR; TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FINITE_DART]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PROG_SUM_VOL = prove
 (`!(V:A->bool) (Ix:I->bool) p.
     FINITE V /\ FINITE Ix /\ (!v. v IN V ==> p v IN Ix)
     ==> nsum Ix (\i. tr_tensor_diagonal_separator_vol V p i) = CARD V`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_separator_vol] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) NSUM_SWAP o lhs o snd) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PROG_PICK_L; NSUM_CONST; MULT_CLAUSES]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_SUM_LOAD = prove
 (`!(V:A->bool) G (Ix:I->bool) p Q.
     FINITE V /\ FINITE Ix /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v IN Ix)
     ==> nsum Ix (\i. tr_tensor_diagonal_separator_load V G Ix p Q i) =
         Q * tr_tensor_diagonal_map_cross V G p + CARD V`,
  ASM_SIMP_TAC[tr_tensor_diagonal_separator_load; NSUM_ADD; NSUM_LMUL;
    TR_TENSOR_DIAGONAL_SEPARATOR_SUM_DEGREE; TR_TENSOR_DIAGONAL_SEPARATOR_PROG_SUM_VOL]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_LOAD_SINGLETON = prove
 (`!(V:A->bool) G (Ix:I->bool) n Q i.
     FINITE V /\ FINITE Ix /\ (!v w. v IN V /\ w IN V /\ n v = n w ==> v = w)
     ==> tr_tensor_diagonal_separator_load V G Ix n Q i <= Q * 4 + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_separator_vol V (n:A->I) i <= 1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_VOL_CARD] THEN
    SUBGOAL_THEN `?a:A. {v:A | v IN V /\ (n:A->I) v = i} SUBSET {a}` MP_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN ASM_MESON_TAC[]; ASM_SMT_TAC[CARD_LE_1]];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_DEGREE_LE; tr_tensor_diagonal_separator_load; LE_ADD2;
    LE_MULT_LCANCEL]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_DEGREE_COARSEN = prove
 (`!(V:A->bool) G (Ix:I->bool) p f i.
     FINITE V /\ FINITE Ix /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v IN Ix) /\
     (!j. j IN Ix ==> f j IN Ix)
     ==> tr_tensor_diagonal_separator_degree V G Ix (\v. f (p v)) i =
         nsum Ix (\j. if f j = i
                      then nsum Ix (\l. if ~(f l = i) then tr_tensor_diagonal_separator_wt V G p j l else 0)
                      else 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_separator_degree] THEN
  MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `Ix:I->bool`; `\v:A. (f:I->I) ((p:A->I) v)`; `i:I`; `\j:I. T`]
                TR_TENSOR_DIAGONAL_SEPARATOR_PROG_WT_ROW) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS `nsum (Ix:I->bool) (\j. nsum Ix (\l. if (f:I->I) j = i /\ ~(f l = i) then
    tr_tensor_diagonal_separator_wt V G (p:A->I) j l else 0))` THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC NSUM_EQ THEN ASM_SMT_TAC[NSUM_0]] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PROG_WT_SUM] THEN
  ASM_SMT_TAC[NSUM_EQ]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_LOAD_COARSEN_LE = prove
 (`!(V:A->bool) G (Ix:I->bool) p f Q i.
     FINITE V /\ FINITE Ix /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v IN Ix) /\
     (!j. j IN Ix ==> f j IN Ix)
     ==> tr_tensor_diagonal_separator_load V G Ix (\v. f (p v)) Q i <=
         nsum Ix (\j. if f j = i then tr_tensor_diagonal_separator_load V G Ix p Q j else 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_separator_degree V G Ix (\v. (f:I->I) ((p:A->I) v)) i <=
                nsum Ix (\j. if f j = i then tr_tensor_diagonal_separator_degree V G Ix p j else 0)`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_DEGREE_COARSEN; NSUM_LE;
     tr_tensor_diagonal_separator_degree];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_separator_vol V (\v. (f:I->I) ((p:A->I) v)) i =
                nsum Ix (\j. if f j = i then tr_tensor_diagonal_separator_vol V p j else 0)` ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_separator_vol] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `nsum (Ix:I->bool) (\j. nsum V (\v:A. if (f:I->I) j = i /\ (p:A->I) v = j then 1 else 0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN ASM_SMT_TAC[NSUM_0]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhs o rand) NSUM_SWAP o lhs o snd) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `v:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `nsum (Ix:I->bool) (\j. if (p:A->I) v = j then (if (f:I->I) j = i then 1 else 0) else 0)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[NSUM_EQ];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PROG_PICK_L]];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_load] THEN
  SUBGOAL_THEN `nsum Ix (\j. if (f:I->I) j = i then Q * tr_tensor_diagonal_separator_degree V G Ix (p:A->I) j +
                                                    tr_tensor_diagonal_separator_vol V p j else 0) =
                Q * nsum Ix (\j. if f j = i then tr_tensor_diagonal_separator_degree V G Ix p j else 0) +
                nsum Ix (\j. if f j = i then tr_tensor_diagonal_separator_vol V p j else 0)` SUBST1_TAC THENL
   [ASM_SMT_TAC[NSUM_LMUL; NSUM_ADD; NSUM_EQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LE_ADD_RCANCEL; LE_MULT_LCANCEL]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_STEP_LOAD_LE = prove
 (`!(V:A->bool) G (Ix:I->bool) p Q f i.
     FINITE V /\ FINITE Ix /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v IN Ix) /\
     tr_tensor_diagonal_separator_step V G Ix p Q f
     ==> tr_tensor_diagonal_separator_load V G Ix (\v. f (p v)) Q i <=
         1025 * tr_tensor_diagonal_separator_load V G Ix p Q i`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "step"))))) THEN
  USE_THEN "step" (CONJUNCTS_THEN2 (LABEL_TAC "fIx") (CONJUNCTS_THEN2 (LABEL_TAC "idem")
    (CONJUNCTS_THEN2 (LABEL_TAC "heavy") (LABEL_TAC "light"))) o
    REWRITE_RULE[tr_tensor_diagonal_separator_step]) THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `nsum Ix (\j. if (f:I->I) j = i then tr_tensor_diagonal_separator_load V G Ix (p:A->I) Q j else 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_LOAD_COARSEN_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS `nsum Ix (\j. (if j = i then tr_tensor_diagonal_separator_load V G Ix (p:A->I)
    Q i else 0) + (1024 * Q) * tr_tensor_diagonal_separator_wt V G p i j)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[NSUM_LE; TR_TENSOR_DIAGONAL_SEPARATOR_WT_SYMM]; ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_ADD; NSUM_LMUL; NSUM_DELTA; GSYM tr_tensor_diagonal_separator_degree;
    tr_tensor_diagonal_separator_load] THEN COND_CASES_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Centers, crossing darts and progress of one round.                        *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_SEPARATOR_LAYER = prove
 (`!(Ix:I->bool) a m.
     FINITE Ix /\ (!i. i IN Ix ==> a i <= m)
     ==> nsum Ix a = nsum {t | t < m} (\t. CARD {i | i IN Ix /\ t < a i})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!t. CARD {i:I | i IN Ix /\ t < a i} = nsum Ix (\i. if t < a i then 1 else 0)`
    (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PROG_NSUM_INDICATOR];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) NSUM_SWAP o rand o snd) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PROG_NSUM_INDICATOR; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  SUBGOAL_THEN `{t | t < m /\ t < (a:I->num) i} = {t | t < a i}` SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[CARD_NUMSEG_LT]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PROG_CROSS_SUM = prove
 (`!(s:A->bool) (t:B->bool) g. FINITE s /\ FINITE t ==> nsum (s CROSS t) g = nsum s (\i. nsum t (\j. g (i,j)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[NSUM_NSUM_PRODUCT; CROSS] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM;
    FORALL_PAIR_THM]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_STEP_CENTERS = prove
 (`!(V:A->bool) G (Ix:I->bool) p Q f m k.
     FINITE V /\ FINITE Ix /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v IN Ix) /\
     tr_tensor_diagonal_separator_step V G Ix p Q f /\ tr_tensor_diagonal_map_part V G p /\
     (!i. i IN Ix ==> tr_tensor_diagonal_separator_load V G Ix p Q i <= m) /\
     tr_tensor_diagonal_map_sparse V G k
     ==> nsum Ix (\i. nsum Ix (\j. if f i = i /\ f j = j
                                   then 1024 * Q * tr_tensor_diagonal_separator_wt V G p i j else 0)) <=
         200 * ((Q * tr_tensor_diagonal_map_cross V G p + CARD V) + m * k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "step")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hm") ASSUME_TAC))))))) THEN
  USE_THEN "step" (CONJUNCTS_THEN2 (LABEL_TAC "fIx") (CONJUNCTS_THEN2 (LABEL_TAC "idem")
    (CONJUNCTS_THEN2 (LABEL_TAC "heavy") (LABEL_TAC "light"))) o
    REWRITE_RULE[tr_tensor_diagonal_separator_step]) THEN
  ABBREV_TAC `a = \z:I#I. if (f:I->I) (FST z) = FST z /\ f (SND z) = SND z
                          then 1024 * Q * tr_tensor_diagonal_separator_wt V G (p:A->I) (FST z) (SND z) else 0` THEN
  SUBGOAL_THEN `nsum Ix (\i. nsum Ix (\j. if (f:I->I) i = i /\ f j = j
                     then 1024 * Q * tr_tensor_diagonal_separator_wt V G (p:A->I) i j else 0)) =
                nsum ((Ix:I->bool) CROSS Ix) a` SUBST1_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PROG_CROSS_SUM] THEN EXPAND_TAC "a" THEN
     REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN (Ix:I->bool) CROSS Ix ==> (a:I#I->num) z <= m` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_CROSS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(Ix:I->bool) CROSS Ix`; `a:I#I->num`; `m:num`] TR_TENSOR_DIAGONAL_SEPARATOR_LAYER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_CROSS]; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC LE_TRANS `nsum {t | t < m} (\t. 200 * (CARD {i:I | i IN Ix /\ t <
    tr_tensor_diagonal_separator_load V G Ix (p:A->I) Q i} + k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    TRANS_TAC LE_TRANS `CARD (tr_tensor_diagonal_map_arcs V G (p:A->I) {i:I | i IN Ix /\ t <
      tr_tensor_diagonal_separator_load V G Ix p Q i})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS; tr_tensor_diagonal_map_arcs] THEN
        MAP_EVERY X_GEN_TAC [`i:I`; `j:I`] THEN STRIP_TAC THEN
        UNDISCH_TAC `t < (a:I#I->num) (i,j)` THEN EXPAND_TAC "a" THEN REWRITE_TAC[] THEN
        COND_CASES_TAC THEN REWRITE_TAC[LT] THEN DISCH_TAC THEN
        SUBGOAL_THEN `0 < tr_tensor_diagonal_separator_wt V G (p:A->I) i j` ASSUME_TAC THENL
         [ASM_CASES_TAC `tr_tensor_diagonal_separator_wt V G (p:A->I) i j = 0` THENL
           [ASM_SMT_TAC[]; ASM_ARITH_TAC]; ALL_TAC] THEN
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_DART_OF_POS; TR_TENSOR_DIAGONAL_SEPARATOR_WT_SYMM];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{i:I | i IN Ix /\ t < tr_tensor_diagonal_separator_load V G Ix (p:A->I) Q i} CROSS
                    {i:I | i IN Ix /\ t < tr_tensor_diagonal_separator_load V G Ix (p:A->I) Q i}` THEN
        ASM_SIMP_TAC[FINITE_CROSS; FINITE_RESTRICT; SUBSET; FORALL_PAIR_THM; IN_CROSS;
          tr_tensor_diagonal_map_arcs; IN_ELIM_THM]];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_SPARSE_ANY; FINITE_RESTRICT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `nsum {t | t < m} (\t. CARD {i:I | i IN Ix /\
                   t < tr_tensor_diagonal_separator_load V G Ix (p:A->I) Q i}) =
                Q * tr_tensor_diagonal_map_cross V G p + CARD (V:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM TR_TENSOR_DIAGONAL_SEPARATOR_LAYER] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_SUM_LOAD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_LMUL; NSUM_ADD; NSUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; LE_REFL]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_CROSS_COARSEN = prove
 (`!(V:A->bool) G (Ix:I->bool) p f.
     FINITE V /\ FINITE Ix /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v IN Ix) /\
     (!j. j IN Ix ==> f j IN Ix)
     ==> tr_tensor_diagonal_map_cross V G (\v. f (p v)) =
         nsum Ix (\i. nsum Ix (\j. if ~(f j = f i) then tr_tensor_diagonal_separator_wt V G p i j else 0))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PROG_WT_SUM; tr_tensor_diagonal_map_cross] THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_DIAGONAL_SEPARATOR_PROG_NSUM_INDICATOR; TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FINITE_DART] THEN
  ASM_SMT_TAC[NSUM_EQ]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_STEP_CROSS_LE = prove
 (`!(V:A->bool) G (Ix:I->bool) p Q f.
     FINITE V /\ FINITE Ix /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v IN Ix) /\
     tr_tensor_diagonal_separator_step V G Ix p Q f
     ==> tr_tensor_diagonal_map_cross V G (\v. f (p v)) +
         nsum Ix (\i. tr_tensor_diagonal_separator_wt V G p i (f i)) <=
         tr_tensor_diagonal_map_cross V G p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "step"))))) THEN
  USE_THEN "step" (CONJUNCTS_THEN2 (LABEL_TAC "fIx") (CONJUNCTS_THEN2 (LABEL_TAC "idem") (K ALL_TAC)) o
    REWRITE_RULE[tr_tensor_diagonal_separator_step]) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_CROSS_COARSEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_SUM_DEGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_degree] THEN
  SUBGOAL_THEN `nsum Ix (\i. tr_tensor_diagonal_separator_wt V G (p:A->I) i ((f:I->I) i)) =
                nsum Ix (\i. nsum Ix (\j. if j = f i then tr_tensor_diagonal_separator_wt V G p i j else 0))`
    SUBST1_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PROG_PICK_R];
    ALL_TAC] THEN
  ASM_SMT_TAC[NSUM_ADD; NSUM_LE]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_STEP_PROGRESS = prove
 (`!(V:A->bool) G (Ix:I->bool) p Q f m k.
     FINITE V /\ FINITE Ix /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v IN Ix) /\
     tr_tensor_diagonal_separator_step V G Ix p Q f /\ tr_tensor_diagonal_map_part V G p /\
     (!i. i IN Ix ==> tr_tensor_diagonal_separator_load V G Ix p Q i <= m) /\
     tr_tensor_diagonal_map_sparse V G k
     ==> Q * tr_tensor_diagonal_map_cross V G p + 4096 * (Q * tr_tensor_diagonal_map_cross V G (\v. f (p v))) <=
         4096 * (Q * tr_tensor_diagonal_map_cross V G p) + CARD V + m * k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_STEP_CENTERS th) THEN STRIP_ASSUME_TAC th) THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "fIx") (CONJUNCTS_THEN2 (LABEL_TAC "idem")
    (CONJUNCTS_THEN2 (LABEL_TAC "heavy") (LABEL_TAC "light"))) o
    REWRITE_RULE[tr_tensor_diagonal_separator_step]) THEN
  SUBGOAL_THEN `nsum Ix (\i. nsum Ix (\j. if (f:I->I) i = i /\ f j = j
                     then 1024 * Q * tr_tensor_diagonal_separator_wt V G (p:A->I) i j else 0)) =
                1024 * nsum Ix (\i. nsum Ix (\j. if f i = i /\ f j = j
                     then Q * tr_tensor_diagonal_separator_wt V G p i j else 0))`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[GSYM NSUM_LMUL; COND_RAND; MULT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `nsum Ix (\i. nsum Ix (\j. if (f:I->I) j = j then 0
                     else Q * tr_tensor_diagonal_separator_wt V G (p:A->I) j i)) =
                nsum Ix (\i. nsum Ix (\j. if f i = i then 0 else Q * tr_tensor_diagonal_separator_wt V G p i j))`
    ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhs o rand) NSUM_SWAP o lhs o snd) THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `Q * tr_tensor_diagonal_map_cross V G (p:A->I) <=
                nsum Ix (\i. nsum Ix (\j. if (f:I->I) i = i /\ f j = j
                     then Q * tr_tensor_diagonal_separator_wt V G p i j else 0)) +
                nsum Ix (\i. nsum Ix (\j. if f i = i then 0 else Q * tr_tensor_diagonal_separator_wt V G p i j)) +
                nsum Ix (\i. nsum Ix (\j. if f j = j then 0 else Q * tr_tensor_diagonal_separator_wt V G p j i))`
    ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_SUM_DEGREE) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_separator_degree; NSUM_LMUL; NSUM_ADD; NSUM_LE;
      TR_TENSOR_DIAGONAL_SEPARATOR_WT_SYMM];
    ALL_TAC] THEN
  SUBGOAL_THEN `nsum Ix (\i. nsum Ix (\j. if (f:I->I) i = i then 0
                     else Q * tr_tensor_diagonal_separator_wt V G (p:A->I) i j)) <=
                1024 * (Q * nsum Ix (\i. tr_tensor_diagonal_separator_wt V G p i (f i)))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NSUM_LMUL] THEN
    MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(f:I->I) i = i` THEN ASM_REWRITE_TAC[NSUM_0; LE_0; NSUM_LMUL;
      GSYM tr_tensor_diagonal_separator_degree] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_separator_load];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SEPARATOR_STEP_CROSS_LE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LE_MULT2 o CONJ (SPEC `Q:num` LE_REFL)) THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB] THEN DISCH_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Iterating.                                                                *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_SEPARATOR_DECAY = prove
 (`!(x:num->num) F' b.
     (!i. i < 4096 * b ==> x i + 4096 * x (i + 1) <= 4096 * x i + F')
     ==> 2 EXP b * (x (4096 * b) - F') <= x 0`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `y = \i. (x:num->num) i - F'` THEN
  SUBGOAL_THEN `!i. i < 4096 * b ==> (y:num->num) i + 4096 * y (i + 1) <= 4096 * y i` (LABEL_TAC "hy") THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!j i. j + i <= 4096 * b ==> i * (y:num->num) (j + i) + 4096 * y (j + i) <= 4096 * y j`
    (LABEL_TAC "iter") THENL
   [GEN_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES; LE_REFL]; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `j + SUC i = (j + i) + 1` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    USE_THEN "hy" (MP_TAC o SPEC `j + i:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(y:num->num) ((j + i) + 1) <= y (j + i)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `i * (y:num->num) ((j + i) + 1) <= i * y (j + i)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ALL_TAC] THEN
    REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!b'. b' <= b ==> 2 EXP b' * (y:num->num) (4096 * b') <= x 0` (MP_TAC o SPEC `b:num`) THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN EXPAND_TAC "y" THEN REWRITE_TAC[EXP; MULT_CLAUSES] THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    USE_THEN "iter" (MP_TAC o SPECL [`4096 * b'`; `4096`]) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `2 * (y:num->num) (4096 * b' + 4096) <= y (4096 * b')` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `2 EXP b' * (2 * (y:num->num) (4096 * b' + 4096)) <= 2 EXP b' * y (4096 * b')` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ALL_TAC] THEN
    REWRITE_TAC[EXP; ARITH_RULE `4096 * SUC b' = 4096 * b' + 4096`] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LE_REFL] THEN EXPAND_TAC "y" THEN REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PROG_PART_CONG = prove
 (`!(V:A->bool) G (p:A->I) q.
     tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v = q v)
     ==> (tr_tensor_diagonal_map_part V G p <=> tr_tensor_diagonal_map_part V G q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_part] THEN AP_TERM_TAC THEN ABS_TAC THEN
  SUBGOAL_THEN `{v:A | v IN V /\ (q:A->I) v = i} = {v | v IN V /\ p v = i}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_PRECONN_CONGR THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_INDUCE];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_map_induce;
      TR_TENSOR_DIAGONAL_MAP_FLIP_IN]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PROG_LED_CONG = prove
 (`!(V:A->bool) G (n:A->I) p q.
     tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v = q v)
     ==> (tr_tensor_diagonal_separator_led V G n p <=> tr_tensor_diagonal_separator_led V G n q)`,
  ASM_SMT_TAC[tr_tensor_diagonal_separator_led; TR_TENSOR_DIAGONAL_SEPARATOR_PROG_PART_CONG]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PROG_WT_CONG = prove
 (`!(V:A->bool) G (p:A->I) q i j.
     tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v = q v)
     ==> tr_tensor_diagonal_separator_wt V G p i j = tr_tensor_diagonal_separator_wt V G q i j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_separator_wt] THEN MATCH_MP_TAC NSUM_EQ THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_MAP_IN_DART; TR_TENSOR_DIAGONAL_MAP_FLIP_IN]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PROG_LOAD_CONG = prove
 (`!(V:A->bool) G (Ix:I->bool) p q Q i.
     tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v = q v)
     ==> tr_tensor_diagonal_separator_load V G Ix p Q i = tr_tensor_diagonal_separator_load V G Ix q Q i`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_load; tr_tensor_diagonal_separator_degree;
              tr_tensor_diagonal_separator_vol] THEN
  BINOP_TAC THENL
   [AP_TERM_TAC THEN ASM_MESON_TAC[NSUM_EQ; TR_TENSOR_DIAGONAL_SEPARATOR_PROG_WT_CONG];
    MATCH_MP_TAC NSUM_EQ THEN ASM_SIMP_TAC[]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_PROG_CROSS_CONG = prove
 (`!(V:A->bool) G (p:A->I) q.
     tr_tensor_diagonal_map V G /\ (!v. v IN V ==> p v = q v)
     ==> tr_tensor_diagonal_map_cross V G p = tr_tensor_diagonal_map_cross V G q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_cross] THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[tr_tensor_diagonal_map; TR_TENSOR_DIAGONAL_MAP_IN_DART]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_ITERATES = prove
 (`!(V:A->bool) G (Ix:I->bool) (n:A->I) (p:num->A->I) b Q a K.
     FINITE V /\ tr_tensor_diagonal_map V G /\ FINITE Ix /\
     (!v. v IN V ==> n v IN Ix) /\ (!v w. v IN V /\ w IN V /\ n v = n w ==> v = w) /\
     (!v. v IN V ==> p 0 v = n v) /\
     (!t. t < 4096 * b
          ==> ?f. tr_tensor_diagonal_separator_step V G Ix (p t) Q f /\
                  !v. v IN V ==> p (t + 1) v = f (p t v)) /\
     2 * a <= Q /\ 4 * Q <= 2 EXP b /\ 1025 EXP (4096 * b) * (Q * 4 + 1) <= K
     ==> tr_tensor_diagonal_cut V G n (p (4096 * b)) a K`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ntyp") (CONJUNCTS_THEN2 (LABEL_TAC "ninj") (CONJUNCTS_THEN2 (LABEL_TAC "p0")
    (CONJUNCTS_THEN2 (LABEL_TAC "steps") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))))) THEN
  SUBGOAL_THEN `!t. t <= 4096 * b ==> !v:A. v IN V ==> (p:num->A->I) t v IN Ix` (LABEL_TAC "ptyp") THENL
   [INDUCT_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_separator_step; ADD1];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. t <= 4096 * b
                    ==> tr_tensor_diagonal_separator_led V G (n:A->I) ((p:num->A->I) t) /\
                        !i. tr_tensor_diagonal_separator_load V G Ix (p t) Q i <= 1025 EXP t * (Q * 4 + 1)`
    (LABEL_TAC "good") THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PROG_LED_CONG;
         TR_TENSOR_DIAGONAL_SEPARATOR_LED_BASE];
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_LOAD_SINGLETON]];
      ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ledt") (LABEL_TAC "loadt")) THEN
    USE_THEN "steps" (MP_TAC o SPEC `t:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:I->I` (CONJUNCTS_THEN2 (LABEL_TAC "stp") (LABEL_TAC "eqn"))) THEN
    SUBGOAL_THEN `!v:A. v IN V ==> (p:num->A->I) t v IN Ix` ASSUME_TAC THENL
     [USE_THEN "ptyp" MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `n:A->I`; `(p:num->A->I) (SUC t)`;
                     `\v:A. (f:I->I) ((p:num->A->I) t v)`] TR_TENSOR_DIAGONAL_SEPARATOR_PROG_LED_CONG) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[ADD1]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `Ix:I->bool`; `n:A->I`; `(p:num->A->I) t`; `Q:num`; `f:I->I`]
                    TR_TENSOR_DIAGONAL_SEPARATOR_STEP_LED) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `i:I` THEN
      MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `Ix:I->bool`; `(p:num->A->I) (SUC t)`;
                     `\v:A. (f:I->I) ((p:num->A->I) t v)`; `Q:num`; `i:I`]
                    TR_TENSOR_DIAGONAL_SEPARATOR_PROG_LOAD_CONG) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[ADD1]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `1025 * tr_tensor_diagonal_separator_load V G Ix ((p:num->A->I) t) Q i` THEN CONJ_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_STEP_LOAD_LE THEN ASM_SIMP_TAC[];
        ASM_SMT_TAC[EXP]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t i. t <= 4096 * b ==> tr_tensor_diagonal_separator_load V G Ix ((p:num->A->I) t) Q i <= K`
    (LABEL_TAC "reach") THENL
   [REPEAT STRIP_TAC THEN TRANS_TAC LE_TRANS `1025 EXP t * (Q * 4 + 1)` THEN CONJ_TAC THENL
     [USE_THEN "good" (MP_TAC o SPEC `t:num`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      TRANS_TAC LE_TRANS `1025 EXP (4096 * b) * (Q * 4 + 1)` THEN
      ASM_SMT_TAC[LE_MULT_RCANCEL; LE_EXP]];
    ALL_TAC] THEN
  USE_THEN "good" (MP_TAC o SPEC `4096 * b`) THEN REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ledb") (K ALL_TAC)) THEN
  USE_THEN "ledb" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_separator_led]) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_cut] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:I` THEN
    MP_TAC(ISPECL [`V:A->bool`; `(p:num->A->I) (4096 * b)`; `i:I`] TR_TENSOR_DIAGONAL_SEPARATOR_VOL_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `tr_tensor_diagonal_separator_load V G Ix ((p:num->A->I) (4096 * b)) Q i` THEN
    ASM_SMT_TAC[tr_tensor_diagonal_separator_load];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!t. t < 4096 * b ==>
       Q * tr_tensor_diagonal_map_cross V G ((p:num->A->I) t) +
       4096 * (Q * tr_tensor_diagonal_map_cross V G (p (t + 1))) <=
       4096 * (Q * tr_tensor_diagonal_map_cross V G (p t)) + (CARD (V:A->bool) + K * k)` ASSUME_TAC THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    USE_THEN "steps" (MP_TAC o SPEC `t:num`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:I->I` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(!v:A. v IN V ==> (p:num->A->I) t v IN Ix) /\ tr_tensor_diagonal_map_part V G (p
      t) /\
                  (!i. i IN Ix ==> tr_tensor_diagonal_separator_load V G Ix (p t) Q i <= K)`
      STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_separator_led]; ALL_TAC] THEN
    MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `(p:num->A->I) (t + 1)`; `\v:A. (f:I->I) ((p:num->A->I) t v)`]
                  TR_TENSOR_DIAGONAL_SEPARATOR_PROG_CROSS_CONG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `Ix:I->bool`; `(p:num->A->I) t`; `Q:num`; `f:I->I`;
                   `K:num`; `k:num`] TR_TENSOR_DIAGONAL_SEPARATOR_STEP_PROGRESS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. Q * tr_tensor_diagonal_map_cross V G ((p:num->A->I) t)`; `CARD (V:A->bool) + K * k`; `b:num`]
                TR_TENSOR_DIAGONAL_SEPARATOR_DECAY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `Q * tr_tensor_diagonal_map_cross V G ((p:num->A->I) 0) <= 2 EXP b * CARD (V:A->bool)` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `Q * (4 * CARD (V:A->bool))` THEN CONJ_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      REWRITE_TAC[tr_tensor_diagonal_map_cross] THEN
      TRANS_TAC LE_TRANS `CARD (tr_tensor_diagonal_dart (V:A->bool))` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[CARD_SUBSET; TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_FINITE_DART];
        SIMP_TAC[tr_tensor_diagonal_dart; tr_tensor_diagonal_port; CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
                 ASSUME `FINITE (V:A->bool)`] THEN ARITH_TAC];
      SUBGOAL_THEN `Q * (4 * CARD (V:A->bool)) = (4 * Q) * CARD V` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[LE_MULT_RCANCEL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `Q * tr_tensor_diagonal_map_cross V G ((p:num->A->I) (4096 * b)) - (CARD (V:A->bool) + K * k)
                <= CARD V` ASSUME_TAC THENL
   [MP_TAC(SPECL [`2 EXP b`;
                  `Q * tr_tensor_diagonal_map_cross V G ((p:num->A->I) (4096 * b)) - (CARD (V:A->bool) + K * k)`;
                  `CARD (V:A->bool)`] LE_MULT_LCANCEL) THEN
    REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(2 * a) * tr_tensor_diagonal_map_cross V G ((p:num->A->I) (4096 * b)) <=
                Q * tr_tensor_diagonal_map_cross V G (p (4096 * b))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ALL_TAC] THEN
  ASM_ARITH_TAC);;
