(* ------------------------------------------------------------------------- *)
(* Lifting predicates: images of labels under efficiently encodable and      *)
(* decodable maps are efficiently testable (and integer outputs extend by    *)
(* zero); zero padded wiring of a codec into a larger word; and pairwise     *)
(* projections with helper columns                                           *)
(* (TR_TENSOR_DIAGONAL_JOINT_PAIRS_REALIZE), so that validity and helper     *)
(* data are forced by pairwise agreement with valid inputs, with one         *)
(* short-address request per pair of columns.                                *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_dsl.ml):               *)
(* - Tests over labels of a codec c have carrier                             *)
(*   tr_tensor_diagonal_codec_dom c. In                                      *)
(*   TR_TENSOR_DIAGONAL_CODEC_FAST_TEST_IMAGE and                            *)
(*   TR_TENSOR_DIAGONAL_CODEC_FAST_DIGITS_EXTEND the target labels are those *)
(*   of tr_tensor_diagonal_codec_dom d, and f maps                           *)
(*   tr_tensor_diagonal_codec_dom c into tr_tensor_diagonal_codec_dom d.     *)
(* - The extension by zero is written with a Hilbert choice of the (unique)  *)
(*   preimage in tr_tensor_diagonal_codec_dom c.                             *)
(* - An embedding e of the bits of c into a set I is a function B->C         *)
(*   injective on the bits; tr_tensor_diagonal_codec_patch pads with F off   *)
(*   the image of e (also outside I).                                        *)
(* - tr_tensor_diagonal_codec_into_fin c n is a chosen injection of the bits *)
(*   into the numbers below n (it exists when tr_tensor_diagonal_codec_len c *)
(*   <= n: TR_TENSOR_DIAGONAL_CODEC_INTO_FIN).                               *)
(* - tr_tensor_diagonal_joint_pairs_script k q is the set of functions       *)
(*   num->num->bool EXTENSIONAL in both arguments (the domain of the script  *)
(*   codec tr_tensor_diagonal_joint_pairs_script_codec k q).                 *)
(* - tr_tensor_diagonal_joint_pairs_request takes c, k, q, n explicitly;     *)
(*   TR_TENSOR_DIAGONAL_JOINT_PAIRS_REALIZE quantifies x over                *)
(*   tr_tensor_diagonal_codec_dom c and y over                               *)
(*   tr_tensor_diagonal_joint_pairs_script k q, and states that H takes      *)
(*   values in the scripts.                                                  *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 38 of the 40 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_dsl_logic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Testing images.                                                           *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_CODEC_EASY_FROM_INPUT = prove
 (`!(c:diagonal_codec) w (U:X->bool) k (g:X->A).
     tr_tensor_diagonal_codec_easy c w U (tr_tensor_diagonal_codec_of_fn c g) k g`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec_easy; TR_TENSOR_DIAGONAL_BIT_INPUT;
    tr_tensor_diagonal_codec_of_fn; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_INJECTIVE = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool))
    w q (f:A->C).
     tr_tensor_diagonal_codec c /\
     tr_tensor_diagonal_codec_easy c w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_of_fn d f) q (\x. x)
     ==> !x y. x IN tr_tensor_diagonal_codec_dom c /\ y IN tr_tensor_diagonal_codec_dom c /\ f x = f y
               ==> x = y`,
  REWRITE_TAC[tr_tensor_diagonal_codec_easy] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o REWRITE_RULE[tr_tensor_diagonal_codec]) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`w:num`; `tr_tensor_diagonal_codec_dom (c:diagonal_codec)`;
                 `tr_tensor_diagonal_codec_of_fn (d:(C->bool)#(D->bool)#(C->D->bool)) (f:A->C)`;
                 `q:num`; `\a:A. tr_tensor_diagonal_codec_val (c:diagonal_codec) a i`;
                 `x:A`; `y:A`] TR_TENSOR_DIAGONAL_DSL_LOGIC_BIT_LOCAL) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_codec_of_fn; FORALL_IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_DSL_LIFT_ZERO_BIT = prove
 (`!n. ~tr_tensor_diagonal_int_testbit (&0) n`,
  GEN_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_INT_TESTBIT_NUM] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_NAT_TESTBIT_LT THEN REWRITE_TAC[LT_NZ; EXP_EQ_0; ARITH_EQ]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_TEST_IMAGE_EXISTS = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool))
    w k p q r (f:A->C) R.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec d /\ tr_tensor_diagonal_codec_fast c w k /\
     tr_tensor_diagonal_codec_easy d w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_src c) p f /\
     tr_tensor_diagonal_codec_easy c w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_of_fn d f) q (\x. x) /\
     (!x. x IN tr_tensor_diagonal_codec_dom c ==> f x IN tr_tensor_diagonal_codec_dom d) /\
     tr_tensor_diagonal_bit w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_src c) r R
     ==> tr_tensor_diagonal_bit w (tr_tensor_diagonal_codec_dom d) (tr_tensor_diagonal_codec_src d)
           (tr_tensor_diagonal_codec_len c * q + (k + r + tr_tensor_diagonal_codec_len d * (p + 2) + 2))
           (\y. ?x. x IN tr_tensor_diagonal_codec_dom c /\ f x = y /\ R x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "codd")
    (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ef")
      (CONJUNCTS_THEN2 (LABEL_TAC "eid")
        (CONJUNCTS_THEN2 (LABEL_TAC "fd") (LABEL_TAC "R"))))))) THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_fast] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fast")) THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_codec_idx (c:diagonal_codec)) /\
                FINITE (tr_tensor_diagonal_codec_idx (d:(C->bool)#(D->bool)#(C->D->bool)))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_codec]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?a:B->C->bool. !i. i IN tr_tensor_diagonal_codec_idx (c:diagonal_codec) ==>
       tr_tensor_diagonal_bit w (tr_tensor_diagonal_codec_dom (d:(C->bool)#(D->bool)#(C->D->bool))) (tr_tensor_diagonal_codec_src d) q (a i) /\
       !x. x IN tr_tensor_diagonal_codec_dom c ==> a i ((f:A->C) x) = tr_tensor_diagonal_codec_val c x i`
  (X_CHOOSE_THEN `a:B->C->bool` (LABEL_TAC "a")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `i:B` THEN
    ASM_CASES_TAC `(i:B) IN tr_tensor_diagonal_codec_idx (c:diagonal_codec)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_EXTEND THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_PULL_SRC; tr_tensor_diagonal_codec_easy];
    ALL_TAC] THEN
  USE_THEN "R" (MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_BIT_EXTEND_SRC) THEN
  DISCH_THEN(X_CHOOSE_THEN `R':(B->bool)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "R'v"))) THEN
  SUBGOAL_THEN
   `?b:D->(B->bool)->bool. !j. j IN tr_tensor_diagonal_codec_idx d ==>
       tr_tensor_diagonal_bit w (:B->bool) (tr_tensor_diagonal_coords (tr_tensor_diagonal_codec_idx (c:diagonal_codec))) p (b j) /\
       !x. x IN tr_tensor_diagonal_codec_dom c ==>
           b j (tr_tensor_diagonal_codec_val c x) = tr_tensor_diagonal_codec_val d ((f:A->C) x) j`
  (X_CHOOSE_THEN `b:D->(B->bool)->bool` (LABEL_TAC "b")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:D` THEN
    ASM_CASES_TAC `(j:D) IN tr_tensor_diagonal_codec_idx (d:(C->bool)#(D->bool)#(C->D->bool))` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BIT_EXTEND_SRC; tr_tensor_diagonal_codec_easy];
    ALL_TAC] THEN
  ABBREV_TAC `E = tr_tensor_diagonal_codec_src (d:(C->bool)#(D->bool)#(C->D->bool)) UNION
                  IMAGE (a:B->C->bool) (tr_tensor_diagonal_codec_idx (c:diagonal_codec))` THEN
  SUBGOAL_THEN `tr_tensor_diagonal_makes w (tr_tensor_diagonal_codec_dom (d:(C->bool)#(D->bool)#(C->D->bool))) (tr_tensor_diagonal_codec_src d)
                  (tr_tensor_diagonal_codec_len (c:diagonal_codec) * q)
                  (E:(C->bool)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAKES_KEEP; tr_tensor_diagonal_codec_len;
     TR_TENSOR_DIAGONAL_MAKES_RANGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m g. tr_tensor_diagonal_bit w (:B->bool)
            (tr_tensor_diagonal_coords
               (tr_tensor_diagonal_codec_idx (c:diagonal_codec))) m g
          ==> tr_tensor_diagonal_bit w
                (tr_tensor_diagonal_codec_dom (d:(C->bool)#(D->bool)#(C->D->bool)))
                (E:(C->bool)->bool) m (\y. g (\i. (a:B->C->bool) i y))`
  (LABEL_TAC "rew") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_TEST_REWIRE THEN
    MAP_EVERY EXISTS_TAC [`(:B->bool)`; `tr_tensor_diagonal_codec_idx (c:diagonal_codec)`] THEN
    ASM_REWRITE_TAC[IN_UNIV] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BIT_INPUT; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:(B->bool)->bool) m u v.
       tr_tensor_diagonal_bit w (:B->bool) (tr_tensor_diagonal_coords (tr_tensor_diagonal_codec_idx (c:diagonal_codec))) m g /\
       (!i. i IN tr_tensor_diagonal_codec_idx c ==> u i = v i) ==> g u = g v`
  (LABEL_TAC "loc") THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_LOGIC_COORDS_LOCAL];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC
   `\y:C. (\i. (a:B->C->bool) i y) IN tr_tensor_diagonal_codec_range (c:diagonal_codec) /\
          (R':(B->bool)->bool) (\i. a i y) /\
          (!j. j IN tr_tensor_diagonal_codec_idx (d:(C->bool)#(D->bool)#(C->D->bool)) ==> ((b:D->(B->bool)->bool) j (\i. a i y) <=>
                                         tr_tensor_diagonal_codec_val d y j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
    EXISTS_TAC `tr_tensor_diagonal_codec_len (c:diagonal_codec) * q +
                (k + (r + CARD (tr_tensor_diagonal_codec_idx (d:(C->bool)#(D->bool)#(C->D->bool))) *
                          ((p + 1) + 1) + 1) + 1)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[tr_tensor_diagonal_codec_len] THEN ARITH_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_AFTER THEN EXISTS_TAC `E:(C->bool)->bool` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_AND THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_AND THEN CONJ_TAC THENL
     [USE_THEN "rew" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(INST_TYPE [`:C`,`:A`; `:D`,`:K`] TR_TENSOR_DIAGONAL_TEST_ALL) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:D` THEN DISCH_TAC THEN
    SUBGOAL_THEN `p + 1 = p + 0 + 1` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_EQ THEN CONJ_TAC THENL
     [USE_THEN "rew" MATCH_MP_TAC THEN ASM_SIMP_TAC[ETA_AX];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MORE THEN
      EXISTS_TAC `tr_tensor_diagonal_codec_src (d:(C->bool)#(D->bool)#(C->D->bool))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_SRC THEN ASM_REWRITE_TAC[];
        EXPAND_TAC "E" THEN SET_TAC[]]];
    ALL_TAC] THEN
  X_GEN_TAC `y:C` THEN DISCH_THEN(LABEL_TAC "y") THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_range; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!x0. x0 IN tr_tensor_diagonal_codec_dom (c:diagonal_codec) /\
         (!i. i IN tr_tensor_diagonal_codec_idx c
              ==> (a:B->C->bool) i y = tr_tensor_diagonal_codec_val c x0 i)
         ==> ((R':(B->bool)->bool) (\i. a i y) <=> R x0) /\
             !j. j IN tr_tensor_diagonal_codec_idx (d:(C->bool)#(D->bool)#(C->D->bool))
                 ==> ((b:D->(B->bool)->bool) j (\i. a i y) <=>
                      tr_tensor_diagonal_codec_val d ((f:A->C) x0) j)`
  (LABEL_TAC "tr") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "codd" (MP_TAC o CONJUNCT2 o REWRITE_RULE[tr_tensor_diagonal_codec]) THEN
  HYP SMT_TAC "tr a fd y" []);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_TEST_IMAGE = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool))
    w k p q (f:A->C).
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec d /\ tr_tensor_diagonal_codec_fast c w k /\
     tr_tensor_diagonal_codec_easy d w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_src c) p f /\
     tr_tensor_diagonal_codec_easy c w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_of_fn d f) q (\x. x) /\
     (!x. x IN tr_tensor_diagonal_codec_dom c ==> f x IN tr_tensor_diagonal_codec_dom d)
     ==> tr_tensor_diagonal_bit w (tr_tensor_diagonal_codec_dom d) (tr_tensor_diagonal_codec_src d)
           (tr_tensor_diagonal_codec_len c * q + (k + tr_tensor_diagonal_codec_len d * (p + 2) + 2))
           (\y. ?x. x IN tr_tensor_diagonal_codec_dom c /\ f x = y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:diagonal_codec`;
                 `d:(C->bool)#(D->bool)#(C->D->bool)`; `w:num`; `k:num`; `p:num`;
                 `q:num`; `0`; `f:A->C`; `\x:A. T`]
         TR_TENSOR_DIAGONAL_CODEC_FAST_TEST_IMAGE_EXISTS) THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_BIT_CONST; ADD_CLAUSES]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_DIGITS_EXTEND = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool))
    w k p q r (f:A->C) z.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec d /\ tr_tensor_diagonal_codec_fast c w k /\
     tr_tensor_diagonal_codec_easy d w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_src c) p f /\
     tr_tensor_diagonal_codec_easy c w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_of_fn d f) q (\x. x) /\
     (!x. x IN tr_tensor_diagonal_codec_dom c ==> f x IN tr_tensor_diagonal_codec_dom d) /\
     tr_tensor_diagonal_digits w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_src c) r z
     ==> tr_tensor_diagonal_digits w (tr_tensor_diagonal_codec_dom d) (tr_tensor_diagonal_codec_src d)
           (tr_tensor_diagonal_codec_len c * q + (k + r + tr_tensor_diagonal_codec_len d * (p + 2) + 2))
           (\y. if ?x. x IN tr_tensor_diagonal_codec_dom c /\ f x = y
                then z (@x. x IN tr_tensor_diagonal_codec_dom c /\ f x = y) else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_digits] THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\y:C. ?x. x IN tr_tensor_diagonal_codec_dom (c:diagonal_codec) /\
                        (f:A->C) x = y /\ tr_tensor_diagonal_int_testbit ((z:A->int) x) n` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_TEST_IMAGE_EXISTS THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_digits]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_INJECTIVE; TR_TENSOR_DIAGONAL_DSL_LIFT_ZERO_BIT]);;

(* ------------------------------------------------------------------------- *)
(* Wiring into a larger word.                                                *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_codec_patch = new_definition
 `tr_tensor_diagonal_codec_patch (c:diagonal_codec) (e:B->C) x =
    \j. if ?i. i IN tr_tensor_diagonal_codec_idx c /\ e i = j
        then tr_tensor_diagonal_codec_val c x (@i. i IN tr_tensor_diagonal_codec_idx c /\ e i = j) else F`;;

let TR_TENSOR_DIAGONAL_CODEC_PATCH_APPLY = prove
 (`!(c:diagonal_codec) (e:B->C) x i.
     (!i j. i IN tr_tensor_diagonal_codec_idx c /\ j IN tr_tensor_diagonal_codec_idx c /\ e i = e j ==> i = j) /\
     i IN tr_tensor_diagonal_codec_idx c
     ==> tr_tensor_diagonal_codec_patch c e x (e i) = tr_tensor_diagonal_codec_val c x i`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec_patch]);;

let TR_TENSOR_DIAGONAL_CODEC_PATCH_OUTSIDE = prove
 (`!(c:diagonal_codec) (e:B->C) x j.
     ~(?i. i IN tr_tensor_diagonal_codec_idx c /\ e i = j) ==> ~(tr_tensor_diagonal_codec_patch c e x j)`,
  SIMP_TAC[tr_tensor_diagonal_codec_patch]);;

let TR_TENSOR_DIAGONAL_CODEC_PATCH_INJECTIVE = prove
 (`!(c:diagonal_codec) (e:B->C).
     tr_tensor_diagonal_codec c /\
     (!i j. i IN tr_tensor_diagonal_codec_idx c /\ j IN tr_tensor_diagonal_codec_idx c /\ e i = e j ==> i = j)
     ==> !x y. x IN tr_tensor_diagonal_codec_dom c /\ y IN tr_tensor_diagonal_codec_dom c /\
               tr_tensor_diagonal_codec_patch c e x = tr_tensor_diagonal_codec_patch c e y
               ==> x = y`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec; TR_TENSOR_DIAGONAL_CODEC_PATCH_APPLY]);;

let tr_tensor_diagonal_codec_into_fin = new_definition
 `tr_tensor_diagonal_codec_into_fin (c:diagonal_codec) n =
    @e:B->num. (!i. i IN tr_tensor_diagonal_codec_idx c ==> e i < n) /\
               (!i j. i IN tr_tensor_diagonal_codec_idx c /\ j IN tr_tensor_diagonal_codec_idx c /\ e i = e j
                      ==> i = j)`;;

let TR_TENSOR_DIAGONAL_CODEC_INTO_FIN = prove
 (`!(c:diagonal_codec) n.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_len c <= n
     ==> (!i. i IN tr_tensor_diagonal_codec_idx c ==> tr_tensor_diagonal_codec_into_fin c n i < n) /\
         (!i j. i IN tr_tensor_diagonal_codec_idx c /\ j IN tr_tensor_diagonal_codec_idx c /\
                tr_tensor_diagonal_codec_into_fin c n i = tr_tensor_diagonal_codec_into_fin c n j ==> i = j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_into_fin] THEN
  CONV_TAC SELECT_CONV THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_BIJ_NUMSEG; tr_tensor_diagonal_codec; BIJ; INJ;
    tr_tensor_diagonal_codec_len]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_PATCH = prove
 (`!(c:diagonal_codec) (e:B->C) Ix w (U:X->bool) S k x.
     tr_tensor_diagonal_codec_easy c w U S k x /\
     (!i j. i IN tr_tensor_diagonal_codec_idx c /\ j IN tr_tensor_diagonal_codec_idx c /\ e i = e j ==> i = j)
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_word Ix) w U S k
           (\s. tr_tensor_diagonal_codec_patch c e (x s))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_word; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN
  X_GEN_TAC `j:C` THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_patch] THEN
  ASM_CASES_TAC `?i. i IN tr_tensor_diagonal_codec_idx (c:diagonal_codec) /\ (e:B->C) i = j` THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_BIT_CONST] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_codec_easy]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_OF_PATCH = prove
 (`!(c:diagonal_codec) (e:B->C) Ix w (U:X->bool) S k x.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_word Ix) w U S k (\s. tr_tensor_diagonal_codec_patch c e (x s)) /\
     (!i j. i IN tr_tensor_diagonal_codec_idx c /\ j IN tr_tensor_diagonal_codec_idx c /\ e i = e j ==> i = j) /\
     (!i. i IN tr_tensor_diagonal_codec_idx c ==> e i IN Ix)
     ==> tr_tensor_diagonal_codec_easy c w U S k x`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_easy] THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!a:A. tr_tensor_diagonal_codec_patch (c:diagonal_codec) (e:B->C) a (e i) =
                      tr_tensor_diagonal_codec_val c a i` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_PATCH_APPLY THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "p" (MP_TAC o SPEC `(e:B->C) i` o
    REWRITE_RULE[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_word; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Pairwise projections.                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_joint_pairs_script = new_definition
 `tr_tensor_diagonal_joint_pairs_script k q =
    cartesian_product {i:num | i < k}
      (\i. {u:num->bool | EXTENSIONAL {j:num | j < q} u})`;;

let tr_tensor_diagonal_joint_pairs_script_codec = new_definition
 `tr_tensor_diagonal_joint_pairs_script_codec k q =
    tr_tensor_diagonal_codec_pi {i:num | i < k} (\i. tr_tensor_diagonal_codec_word {j:num | j < q})`;;

let tr_tensor_diagonal_joint_pairs_cols = new_definition
 `tr_tensor_diagonal_joint_pairs_cols (c:diagonal_codec) k =
    IMAGE INL (tr_tensor_diagonal_codec_idx c) UNION IMAGE INR {i:num | i < k}`;;

let tr_tensor_diagonal_joint_pairs_view = new_definition
 `tr_tensor_diagonal_joint_pairs_view (c:diagonal_codec) q x
                      (y:num->num->bool) =
    tr_tensor_diagonal_sum_elim (\i. RESTRICTION {j:num | j < q} (\j. tr_tensor_diagonal_codec_val c x i)) y`;;

let tr_tensor_diagonal_joint_pairs_count = new_definition
 `tr_tensor_diagonal_joint_pairs_count (c:diagonal_codec) k =
    CARD (tr_tensor_diagonal_joint_pairs_cols c k CROSS tr_tensor_diagonal_joint_pairs_cols c k)`;;

let TR_TENSOR_DIAGONAL_DSL_LIFT_COLS = prove
 (`!(c:diagonal_codec) k.
     FINITE (tr_tensor_diagonal_codec_idx c)
     ==> FINITE (tr_tensor_diagonal_joint_pairs_cols c k) /\
         CARD (tr_tensor_diagonal_joint_pairs_cols c k) = tr_tensor_diagonal_codec_len c + k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[tr_tensor_diagonal_joint_pairs_cols;
    tr_tensor_diagonal_codec_len; FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    MESON_TAC[sum_DISTINCT];
    ASM_SMT_TAC[CARD_IMAGE_INJ; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]]);;

let TR_TENSOR_DIAGONAL_JOINT_PAIRS_COUNT_EQ = prove
 (`!(c:diagonal_codec) k.
     FINITE (tr_tensor_diagonal_codec_idx c)
     ==> tr_tensor_diagonal_joint_pairs_count c k = (tr_tensor_diagonal_codec_len c + k) EXP 2`,
  ASM_SMT_TAC[tr_tensor_diagonal_joint_pairs_count; TR_TENSOR_DIAGONAL_DSL_LIFT_COLS;
    CARD_CROSS]);;

let tr_tensor_diagonal_joint_pairs_width = new_definition
 `tr_tensor_diagonal_joint_pairs_width (c:diagonal_codec) k q =
    tr_tensor_diagonal_clog2 (tr_tensor_diagonal_joint_pairs_count c k) + (q + q)`;;

let tr_tensor_diagonal_joint_pairs_pair = new_definition
 `tr_tensor_diagonal_joint_pairs_pair (c:diagonal_codec) k =
    @e. BIJ e {i:num | i < tr_tensor_diagonal_joint_pairs_count c k}
            (tr_tensor_diagonal_joint_pairs_cols c k CROSS tr_tensor_diagonal_joint_pairs_cols c k)`;;

let tr_tensor_diagonal_joint_pairs_query_codec = new_definition
 `tr_tensor_diagonal_joint_pairs_query_codec (c:diagonal_codec) k q =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_joint_pairs_count c k))
      (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_word {j:num | j < q})
                     (tr_tensor_diagonal_codec_word {j:num | j < q}))`;;

let tr_tensor_diagonal_joint_pairs_request = new_definition
 `tr_tensor_diagonal_joint_pairs_request (c:diagonal_codec) k q n x y i =
    tr_tensor_diagonal_codec_patch (tr_tensor_diagonal_joint_pairs_query_codec c k q)
      (tr_tensor_diagonal_codec_into_fin (tr_tensor_diagonal_joint_pairs_query_codec c k q) n)
      (i, tr_tensor_diagonal_joint_pairs_view c q x y (FST (tr_tensor_diagonal_joint_pairs_pair c k i)),
          tr_tensor_diagonal_joint_pairs_view c q x y (SND (tr_tensor_diagonal_joint_pairs_pair c k i)))`;;

let TR_TENSOR_DIAGONAL_DSL_LIFT_PAIR_BIJ = prove
 (`!(c:diagonal_codec) k.
     FINITE (tr_tensor_diagonal_codec_idx c)
     ==> BIJ (tr_tensor_diagonal_joint_pairs_pair c k) {i | i < tr_tensor_diagonal_joint_pairs_count c k}
             (tr_tensor_diagonal_joint_pairs_cols c k CROSS tr_tensor_diagonal_joint_pairs_cols c k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_joint_pairs_pair] THEN
  CONV_TAC SELECT_CONV THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `k:num` o MATCH_MP TR_TENSOR_DIAGONAL_DSL_LIFT_COLS) THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_joint_pairs_cols (c:diagonal_codec) k CROSS
                  tr_tensor_diagonal_joint_pairs_cols c k`; `tr_tensor_diagonal_joint_pairs_count
                  (c:diagonal_codec) k`] HAS_SIZE_INDEX) THEN
  ASM_SIMP_TAC[HAS_SIZE; FINITE_CROSS; tr_tensor_diagonal_joint_pairs_count] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->(B+num)#(B+num)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g:num->(B+num)#(B+num)` THEN
  ASM_SMT_TAC[BIJ; INJ; SURJ]);;

let TR_TENSOR_DIAGONAL_DSL_LIFT_QUERY = prove
 (`!(c:diagonal_codec) k q.
     tr_tensor_diagonal_codec (tr_tensor_diagonal_joint_pairs_query_codec c k q) /\
     tr_tensor_diagonal_codec_len (tr_tensor_diagonal_joint_pairs_query_codec c k q) = tr_tensor_diagonal_joint_pairs_width c k q /\
     tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_joint_pairs_query_codec c k q) =
       {a | a < tr_tensor_diagonal_joint_pairs_count c k} CROSS
       ({u | EXTENSIONAL {j:num | j < q} u} CROSS {u | EXTENSIONAL {j:num | j < q} u})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_joint_pairs_query_codec; tr_tensor_diagonal_joint_pairs_width] THEN
  SUBGOAL_THEN
   `FINITE (tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_joint_pairs_count
              (c:diagonal_codec) k))) /\
    FINITE (tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_codec_word {j:num | j < q})) /\
    FINITE (tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_word {j:num | j < q})
                                        (tr_tensor_diagonal_codec_word {j:num | j < q})))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_codec_fin; tr_tensor_diagonal_codec_word; tr_tensor_diagonal_codec_prod; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN
    SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_PROD; TR_TENSOR_DIAGONAL_CODEC_FIN; TR_TENSOR_DIAGONAL_CODEC_WORD; FINITE_NUMSEG_LT;
               TR_TENSOR_DIAGONAL_CODEC_LEN_PROD; TR_TENSOR_DIAGONAL_CODEC_LEN_WORD; CARD_NUMSEG_LT] THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_len; tr_tensor_diagonal_codec_fin; tr_tensor_diagonal_codec_prod; tr_tensor_diagonal_codec_word;
              TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_DSL_LIFT_VIEW_EASY = prove
 (`!(c:diagonal_codec) k q w (U:X->bool) S r x y col.
     tr_tensor_diagonal_codec_easy c w U S r x /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_joint_pairs_script_codec k q) w U S r y /\
     col IN tr_tensor_diagonal_joint_pairs_cols c k
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_word {j:num | j < q}) w U S r
           (\a. tr_tensor_diagonal_joint_pairs_view c q (x a) (y a) col)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_joint_pairs_cols; IN_UNION; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (DISJ_CASES_THEN2 (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_joint_pairs_view; tr_tensor_diagonal_sum_elim] THENL
   [REWRITE_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_word; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_codec_easy]) THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[tr_tensor_diagonal_joint_pairs_script_codec;
      TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF]]);;

let TR_TENSOR_DIAGONAL_JOINT_PAIRS_EASY_REQUEST = prove
 (`!(c:diagonal_codec) k q n w (U:X->bool) S r x y i.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_joint_pairs_width c k q <= n /\
     tr_tensor_diagonal_codec_easy c w U S r x /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_joint_pairs_script_codec k q) w U S r y /\
     i < tr_tensor_diagonal_joint_pairs_count c k
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_word {j:num | j < n}) w U S r
           (\a. tr_tensor_diagonal_joint_pairs_request c k q n (x a) (y a) i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_joint_pairs_request] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DSL_LIFT_QUERY) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_joint_pairs_query_codec (c:diagonal_codec) k q`;
                 `n:num`] TR_TENSOR_DIAGONAL_CODEC_INTO_FIN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PATCH THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_joint_pairs_query_codec] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PROD THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_CONST] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PROD THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_codec_idx (c:diagonal_codec))`
  ASSUME_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_codec]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DSL_LIFT_PAIR_BIJ) THEN
  ASM_REWRITE_TAC[BIJ; INJ; IN_ELIM_THM; IN_CROSS_FST_SND] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1 o CONJUNCT1) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_LIFT_VIEW_EASY]);;

let TR_TENSOR_DIAGONAL_DSL_LIFT_VIEW_EXT = prove
 (`!(c:diagonal_codec) k q x y col.
     y IN tr_tensor_diagonal_joint_pairs_script k q /\ col IN tr_tensor_diagonal_joint_pairs_cols c k
     ==> tr_tensor_diagonal_joint_pairs_view c q x y col IN EXTENSIONAL {j:num | j < q}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_joint_pairs_cols; tr_tensor_diagonal_joint_pairs_script; IN_UNION; IN_IMAGE;
              IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (DISJ_CASES_THEN2 (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_joint_pairs_view; tr_tensor_diagonal_sum_elim; RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[IN]);;

let TR_TENSOR_DIAGONAL_DSL_LIFT_VIEW_EXT2 = prove
 (`!(c:diagonal_codec) k q x y col.
     y IN tr_tensor_diagonal_joint_pairs_script k q /\ col IN tr_tensor_diagonal_joint_pairs_cols c k
     ==> EXTENSIONAL {j:num | j < q} (tr_tensor_diagonal_joint_pairs_view c q x y col)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_LIFT_VIEW_EXT; IN]);;

let TR_TENSOR_DIAGONAL_DSL_LIFT_PAIRS = prove
 (`!(c:diagonal_codec) k q n (H:A->num->num->bool) P x y.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_joint_pairs_width c k q <= n /\
     (!x. H x IN tr_tensor_diagonal_joint_pairs_script k q) /\ y IN tr_tensor_diagonal_joint_pairs_script k q /\
     (!i. i < tr_tensor_diagonal_joint_pairs_count c k
          ==> ?i' x'. i' < tr_tensor_diagonal_joint_pairs_count c k /\ P x' /\
                      tr_tensor_diagonal_joint_pairs_request c k q n x y i =
                      tr_tensor_diagonal_joint_pairs_request c k q n x' (H x') i')
     ==> !c1 c2. c1 IN tr_tensor_diagonal_joint_pairs_cols c k /\ c2 IN tr_tensor_diagonal_joint_pairs_cols c k
                 ==> ?x'. P x' /\
                          tr_tensor_diagonal_joint_pairs_view c q x y c1 =
                          tr_tensor_diagonal_joint_pairs_view c q x' (H x') c1 /\
                          tr_tensor_diagonal_joint_pairs_view c q x y c2 =
                          tr_tensor_diagonal_joint_pairs_view c q x' (H x') c2`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Hs")
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "req"))))) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_codec_idx (c:diagonal_codec))`
  ASSUME_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_codec]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DSL_LIFT_PAIR_BIJ) THEN
  ASM_REWRITE_TAC[BIJ; INJ; SURJ; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "pin") ASSUME_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `(c1:B+num),(c2:B+num)`))) THEN
  ASM_REWRITE_TAC[IN_CROSS] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pij"))) THEN
  USE_THEN "req" (MP_TAC o C MATCH_MP (ASSUME `i < tr_tensor_diagonal_joint_pairs_count
                    (c:diagonal_codec) k`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `i':num` (X_CHOOSE_THEN `x':A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `x':A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_DSL_LIFT_QUERY) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_joint_pairs_query_codec (c:diagonal_codec) k q`;
                 `tr_tensor_diagonal_codec_into_fin (tr_tensor_diagonal_joint_pairs_query_codec
                    (c:diagonal_codec) k q) n`] TR_TENSOR_DIAGONAL_CODEC_PATCH_INJECTIVE) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_joint_pairs_request; IN_CROSS;
    TR_TENSOR_DIAGONAL_DSL_LIFT_VIEW_EXT2; TR_TENSOR_DIAGONAL_CODEC_INTO_FIN]);;

let TR_TENSOR_DIAGONAL_DSL_LIFT_IMAGE_SUC = prove
 (`!(f:num->B) m.
     IMAGE f {j | j < SUC m} = f 0 INSERT IMAGE (\j. f (SUC j)) {j | j < m}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_INSERT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[num_CASES]);;

let TR_TENSOR_DIAGONAL_DSL_LIFT_TRACE = prove
 (`!w (U:A->bool) S k D.
     tr_tensor_diagonal_makes w U S k D
     ==> ?L (N:num->num) (inp:num->num->A->bool) (G:num->(num->bool)->bool).
           L <= k /\
           (!m. m < L
                ==> N m <= MAX 4 w /\
                    !t. t < N m
                        ==> inp m t IN tr_tensor_diagonal_available
                              (S UNION
                               IMAGE (\j x. G j (\t. if t < N j then inp j t x else F))
                                     {j | j < m})) /\
           (!d. d IN D
                ==> ?e. e IN tr_tensor_diagonal_available
                              (S UNION
                               IMAGE (\j x. G j (\t. if t < N j then inp j t x else F))
                                     {j | j < L}) /\
                        !x. x IN U ==> d x = e x)`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAKES_INDUCT THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`0`; `\m:num. 0`; `\m:num t:num x:A. F`;
                          `\m:num v:num->bool. F`] THEN
    ASM_REWRITE_TAC[LE_0; LT; SET_RULE `{j:num | F} = {}`; IMAGE_CLAUSES; UNION_EMPTY];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `L:num` (X_CHOOSE_THEN `N:num->num`
    (X_CHOOSE_THEN `inp:num->num->A->bool`
      (X_CHOOSE_THEN `G:num->(num->bool)->bool` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`SUC L`; `\m. if m = 0 then n else (N:num->num) (m - 1)`;
    `\m. if m = 0 then a else (inp:num->num->A->bool) (m - 1)`;
    `\m. if m = 0 then f else (G:num->(num->bool)->bool) (m - 1)`] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!m. (S:(A->bool)->bool) UNION
        IMAGE (\j x. (if j = 0 then f else (G:num->(num->bool)->bool) (j - 1))
                     (\t. if t < (if j = 0 then n else (N:num->num) (j - 1))
                          then (if j = 0 then a else (inp:num->num->A->bool) (j - 1)) t x
                          else F))
              {j | j < SUC m} =
        ((\x:A. f (\i. if i < n then a i x else F)) INSERT S) UNION
        IMAGE (\j x. G j (\t. if t < N j then inp j t x else F)) {j | j < m}`
  (LABEL_TAC "seteq") THENL
   [GEN_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_LIFT_IMAGE_SUC; NOT_SUC; SUC_SUB1] THEN
    SET_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    X_GEN_TAC `m:num` THEN
    STRUCT_CASES_TAC(SPEC `m:num` num_CASES) THEN DISCH_TAC THENL
     [ASM_REWRITE_TAC[LT; SET_RULE `{j:num | F} = {}`; IMAGE_CLAUSES; UNION_EMPTY];
      ASM_SMT_TAC[SUC_SUB1]];
    USE_THEN "seteq" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]]);;

let TR_TENSOR_DIAGONAL_DSL_LIFT_COLS_MEM = prove
 (`!(c:diagonal_codec) k b m.
     (b IN tr_tensor_diagonal_codec_idx c ==> INL b IN tr_tensor_diagonal_joint_pairs_cols c k) /\
     (m < k ==> INR m IN tr_tensor_diagonal_joint_pairs_cols c k)`,
  ASM_SMT_TAC[tr_tensor_diagonal_joint_pairs_cols; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_DSL_LIFT_VIEW_CLAUSES = prove
 (`!(c:diagonal_codec) q x y b m.
     tr_tensor_diagonal_joint_pairs_view c q x y (INL b) =
       RESTRICTION {j:num | j < q} (\j. tr_tensor_diagonal_codec_val c x b) /\
     tr_tensor_diagonal_joint_pairs_view c q x y (INR m) = y m`,
  REWRITE_TAC[tr_tensor_diagonal_joint_pairs_view; tr_tensor_diagonal_sum_elim]);;

let TR_TENSOR_DIAGONAL_DSL_LIFT_SCRIPT_EXT = prove
 (`!k q (y:num->num->bool).
     y IN tr_tensor_diagonal_joint_pairs_script k q
     ==> y IN EXTENSIONAL {m | m < k} /\
         !m. m < k ==> y m IN EXTENSIONAL {j | j < q}`,
  ASM_SMT_TAC[tr_tensor_diagonal_joint_pairs_script; IN_CARTESIAN_PRODUCT; IN]);;

let TR_TENSOR_DIAGONAL_JOINT_PAIRS_REALIZE = prove
 (`!(c:diagonal_codec) k q n w R.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_joint_pairs_width c k q <= n /\ MAX 4 w <= q /\ 0 < k /\
     tr_tensor_diagonal_bit w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_src c) k R
     ==> ?(allow:(num->bool)->bool) (H:A->num->num->bool).
           (!x. x IN tr_tensor_diagonal_codec_dom c ==> H x IN tr_tensor_diagonal_joint_pairs_script k q) /\
           !x y. x IN tr_tensor_diagonal_codec_dom c /\ y IN tr_tensor_diagonal_joint_pairs_script k q
                 ==> ((!i. i < tr_tensor_diagonal_joint_pairs_count c k
                           ==> allow (tr_tensor_diagonal_joint_pairs_request c k q n x y i)) <=>
                      R x /\ H x = y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  REWRITE_TAC[tr_tensor_diagonal_bit] THEN DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DSL_LIFT_TRACE) THEN
  DISCH_THEN(X_CHOOSE_THEN `L:num` (X_CHOOSE_THEN `N:num->num`
    (X_CHOOSE_THEN `inp:num->num->A->bool` (X_CHOOSE_THEN `G:num->(num->bool)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "gates") (LABEL_TAC "out"))))))) THEN
  ABBREV_TAC
   `H = \x:A. RESTRICTION {m | m < k}
          (\m. RESTRICTION {j | j < q}
                 (\t. m < L /\ t < (N:num->num) m /\ (inp:num->num->A->bool) m t x))` THEN
  SUBGOAL_THEN `!x m t. m < k /\ t < q
                        ==> ((H:A->num->num->bool) x m t <=>
                             m < L /\ t < (N:num->num) m /\
                             (inp:num->num->A->bool) m t x)`
  (LABEL_TAC "Hv") THENL
   [EXPAND_TAC "H" THEN SIMP_TAC[RESTRICTION; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. (H:A->num->num->bool) x IN tr_tensor_diagonal_joint_pairs_script k q`
  (LABEL_TAC "Hs") THENL
   [GEN_TAC THEN EXPAND_TAC "H" THEN
    ASM_SMT_TAC[tr_tensor_diagonal_joint_pairs_script; IN_CARTESIAN_PRODUCT; IN;
      RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j z. j < L /\ j < k
          ==> (\t. if t < (N:num->num) j then (inp:num->num->A->bool) j t z else F) =
              (\t. if t < N j then (H:A->num->num->bool) z j t else F)`
  (LABEL_TAC "gatearg") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\v:num->bool. ?i x'. i < tr_tensor_diagonal_joint_pairs_count (c:diagonal_codec) k /\
                         x' IN tr_tensor_diagonal_codec_dom c /\ R x' /\
                         v = tr_tensor_diagonal_joint_pairs_request c k q n x' ((H:A->num->num->bool) x') i` THEN
  EXISTS_TAC `H:A->num->num->bool` THEN
  USE_THEN "Hs" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`c:diagonal_codec`; `k:num`; `q:num`; `n:num`; `H:A->num->num->bool`;
                 `\x':A. x' IN tr_tensor_diagonal_codec_dom (c:diagonal_codec) /\ R x'`;
                 `x:A`; `y:num->num->bool`] TR_TENSOR_DIAGONAL_DSL_LIFT_PAIRS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pp")] THEN
  SUBGOAL_THEN
   `!m. m < k ==> (y:num->num->bool) m = (H:A->num->num->bool) x m`
  (LABEL_TAC "yH") THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
    DISCH_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `{j:num | j < q}` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_LIFT_SCRIPT_EXT];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_LIFT_SCRIPT_EXT];
      ALL_TAC] THEN
    X_GEN_TAC `t:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    USE_THEN "pp" (MP_TAC o SPECL [`INR m:B+num`; `INR m:B+num`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_LIFT_COLS_MEM]; REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_LIFT_VIEW_CLAUSES]] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(y:num->num->bool) m t <=> (H:A->num->num->bool) x0 m t`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "Hv" (fun th -> ASM_SIMP_TAC[]) THEN
    ASM_CASES_TAC `m < L` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `t < (N:num->num) m` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "gates" (MP_TAC o C MATCH_MP (ASSUME `m < L`)) THEN
    DISCH_THEN(MP_TAC o C MATCH_MP (ASSUME `t < (N:num->num) m`) o CONJUNCT2) THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CASES; IN_UNION; tr_tensor_diagonal_codec_src; tr_tensor_diagonal_codec_of_fn;
                IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(DISJ_CASES_THEN2 (DISJ_CASES_THEN2
      (X_CHOOSE_THEN `b:B` (CONJUNCTS_THEN2
         (fun th -> SUBST1_TAC th THEN ASSUME_TAC th) ASSUME_TAC))
      (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2
         (fun th -> SUBST1_TAC th THEN ASSUME_TAC th) ASSUME_TAC)))
      (X_CHOOSE_THEN `b0:bool` SUBST1_TAC)) THEN
    REWRITE_TAC[] THENL
     [USE_THEN "pp" (MP_TAC o SPECL [`INR m:B+num`; `INL b:B+num`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_LIFT_COLS_MEM]; REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_LIFT_VIEW_CLAUSES]] THEN
      DISCH_THEN(X_CHOOSE_THEN `x1:A` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `0` o check (fun th ->
        is_eq(concl th) && can (find_term ((=) `RESTRICTION:(num->bool)->(num->bool)->num->bool`))
                                (concl th))) THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      SUBGOAL_THEN `j < k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `j < L` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      USE_THEN "pp" (MP_TAC o SPECL [`INR m:B+num`; `INR j:B+num`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_LIFT_COLS_MEM]; REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_LIFT_VIEW_CLAUSES]] THEN
      DISCH_THEN(X_CHOOSE_THEN `x1:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(H:A->num->num->bool) x0 m t <=> H x1 m t` MP_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      USE_THEN "Hv" (fun th -> ASM_SIMP_TAC[]) THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `(H:A->num->num->bool) x1 j = H x j` (fun th -> REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(H:A->num->num->bool) x = y` ASSUME_TAC THENL
   [ASM_SMT_TAC[EXTENSIONAL_EQ; TR_TENSOR_DIAGONAL_DSL_LIFT_SCRIPT_EXT];
    ASM_REWRITE_TAC[]] THEN
  USE_THEN "out" (MP_TAC o SPEC `R:A->bool`) THEN REWRITE_TAC[IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "Re"))) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CASES; IN_UNION; tr_tensor_diagonal_codec_src; tr_tensor_diagonal_codec_of_fn;
              IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (DISJ_CASES_THEN2
    (X_CHOOSE_THEN `b:B` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
    (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))
    (X_CHOOSE_THEN `b0:bool` SUBST_ALL_TAC)) THENL
   [USE_THEN "pp" (MP_TAC o SPECL [`INL b:B+num`; `INL b:B+num`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_LIFT_COLS_MEM]; REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_LIFT_VIEW_CLAUSES]] THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `0` o check (fun th ->
      is_eq(concl th) && can (find_term ((=) `RESTRICTION:(num->bool)->(num->bool)->num->bool`))
                              (concl th))) THEN
    ASM_SMT_TAC[RESTRICTION];
    SUBGOAL_THEN `j < k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "pp" (MP_TAC o SPECL [`INR j:B+num`; `INR j:B+num`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_LIFT_COLS_MEM]; REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_LIFT_VIEW_CLAUSES]] THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "Re" (fun th -> ASM_SIMP_TAC[]) THEN
    ASM_SMT_TAC[];
    USE_THEN "pp" (MP_TAC o SPECL [`INR 0:B+num`; `INR 0:B+num`]) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_LIFT_COLS_MEM]]);;
