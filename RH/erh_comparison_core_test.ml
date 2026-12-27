(* ========================================================================= *)
(* The core of a tag test, for a general number field K: it pairs a virtual  *)
(* spectral algebra with a reduction of the integers of K and a map from     *)
(* the algebra of label functions. General version of                        *)
(* RH/rh_comparison_core_test.ml (K = Q).                                    *)
(*                                                                           *)
(*   erh_core_test kh k A alg Es red ph     red, ph are the core of a test   *)
(*   erh_core_test_eval red ph x            its evaluation at the signal x   *)
(*   rh_core_test_available k spec m ph V   it is available for the view V   *)
(*   rh_core_test_project ph f              its projection along f           *)
(*   (the last two are constants of RH/rh_comparison_core_test.ml)           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The number field K is a ring kh:A ring (conventions of                 *)
(*    Tensor/tr_arith_place_defs.ml); its integers O_K are the carrier of    *)
(*    ring_of_integers kh, whose operations are those of kh                  *)
(*    (RING_OF_INTEGERS), so products and sums in O_K are ring_mul kh and    *)
(*    ring_add kh. The reduction of O_K to k is red:A->K with                *)
(*    ring_homomorphism (ring_of_integers kh,k) red. No statement of this    *)
(*    file needs number_field kh: they hold for every ring kh.               *)
(*  - The variable names follow RH/rh_comparison_core_test.ml: the residue   *)
(*    field k is k:K ring (type variable K), the spectral algebra is the     *)
(*    data (k, A, alg, spec) of RH/rh_activation_transfer_defs.ml with       *)
(*    A:B ring.                                                              *)
(*  - The labels form a set Es:idx->bool (the carrier of the views on        *)
(*    them); label functions with values in k are functions idx->K used on   *)
(*    Es. The algebra homomorphism is ph:(idx->K)->B with the conditions of  *)
(*    RH/rh_comparison_core_test.ml (depends only on the values on Es,       *)
(*    additive, multiplicative, constants to alg). The core of a test is     *)
(*    the bare data red, ph with the predicate                               *)
(*    erh_core_test kh k A alg Es red ph.                                    *)
(*  - The evaluation is erh_core_test_eval red ph on integral signals        *)
(*    x:idx->A with values in the integers on Es (an explicit hypothesis     *)
(*    where needed); ERH_CORE_TEST_EVAL_HOM is the ring map property (it     *)
(*    assumes ring_homomorphism (k,A) alg, part of rh_spectral_algebra, as   *)
(*    for K = Q). Its further laws (the evaluation depends only on the       *)
(*    values on Es; zero; finite sums) are ERH_RESONANCE_EXTRACT_EVAL_CONGR, *)
(*    ERH_RESONANCE_EXTRACT_EVAL_ZERO and ERH_RESONANCE_EXTRACT_EVAL_SUM.    *)
(*  - Availability and the projection do not mention K: they are the         *)
(*    constants rh_core_test_available and rh_core_test_project and the      *)
(*    theorem RH_CORE_TEST_AVAILABLE_PROJECT of                              *)
(*    RH/rh_comparison_core_test.ml (stated with rh_view_comap and           *)
(*    rh_view_le). The projection keeps red; that it is the core of a test   *)
(*    again is ERH_CORE_TEST_PROJECT.                                        *)
(* Auxiliary lemma: ERH_CORE_TEST_PH_CONG (ph only depends on the values on  *)
(* Es).                                                                      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 14 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ANT/numfield.ml";;
needs "RH/rh_activation_transfer_defs.ml";;
needs "RH/rh_label_holds.ml";;
needs "RH/rh_comparison_core_test.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Tests and evaluation of integral signals.                                 *)
(* ------------------------------------------------------------------------- *)

let erh_core_test = new_definition
 `erh_core_test (kh:A ring) (k:K ring) (A:B ring) (alg:K->B) (Es:idx->bool)
                (red:A->K) (ph:(idx->K)->B) <=>
    ring_homomorphism (ring_of_integers kh,k) red /\
    (!x. (!e. e IN Es ==> x e IN ring_carrier k)
         ==> ph x IN ring_carrier A) /\
    (!x y. (!e. e IN Es ==> x e = y e) ==> ph x = ph y) /\
    (!x y. (!e. e IN Es ==> x e IN ring_carrier k) /\
           (!e. e IN Es ==> y e IN ring_carrier k)
           ==> ph (\e. ring_add k (x e) (y e)) = ring_add A (ph x) (ph y)) /\
    (!x y. (!e. e IN Es ==> x e IN ring_carrier k) /\
           (!e. e IN Es ==> y e IN ring_carrier k)
           ==> ph (\e. ring_mul k (x e) (y e)) = ring_mul A (ph x) (ph y)) /\
    (!c. c IN ring_carrier k ==> ph (\e. c) = alg c)`;;

let erh_core_test_eval = new_definition
 `erh_core_test_eval (red:A->K) (ph:(idx->K)->B) (x:idx->A) =
    ph (\e. red (x e))`;;

let ERH_CORE_TEST_RED = prove
 (`!(kh:A ring) (k:K ring) red.
        ring_homomorphism (ring_of_integers kh,k) red
        ==> (!z. z IN ring_carrier(ring_of_integers kh)
                 ==> red z IN ring_carrier k) /\
            (!y z. y IN ring_carrier(ring_of_integers kh) /\
                   z IN ring_carrier(ring_of_integers kh)
                   ==> red (ring_add kh y z) = ring_add k (red y) (red z)) /\
            (!y z. y IN ring_carrier(ring_of_integers kh) /\
                   z IN ring_carrier(ring_of_integers kh)
                   ==> red (ring_mul kh y z) = ring_mul k (red y) (red z)) /\
            red (ring_1 kh) = ring_1 k`,
  ASM_SIMP_TAC[ring_homomorphism; RING_OF_INTEGERS; SUBSET; FORALL_IN_IMAGE]);;

let ERH_CORE_TEST_PH_CONG = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es red ph x y.
        erh_core_test kh k A alg Es red ph /\ (!e. e IN Es ==> x e = y e)
        ==> ph x = ph y`,
  REWRITE_TAC[erh_core_test] THEN MESON_TAC[]);;

let ERH_CORE_TEST_EVAL_HOM = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es red ph.
        ring_homomorphism (k,A) alg /\ erh_core_test kh k A alg Es red ph
        ==> (!x. (!e. e IN Es ==> x e IN ring_carrier(ring_of_integers kh))
                 ==> erh_core_test_eval red ph x IN ring_carrier A) /\
            (!x y. (!e. e IN Es
                        ==> x e IN ring_carrier(ring_of_integers kh)) /\
                   (!e. e IN Es
                        ==> y e IN ring_carrier(ring_of_integers kh))
                   ==> erh_core_test_eval red ph
                         (\e. ring_add kh (x e) (y e)) =
                       ring_add A (erh_core_test_eval red ph x)
                                  (erh_core_test_eval red ph y)) /\
            (!x y. (!e. e IN Es
                        ==> x e IN ring_carrier(ring_of_integers kh)) /\
                   (!e. e IN Es
                        ==> y e IN ring_carrier(ring_of_integers kh))
                   ==> erh_core_test_eval red ph
                         (\e. ring_mul kh (x e) (y e)) =
                       ring_mul A (erh_core_test_eval red ph x)
                                  (erh_core_test_eval red ph y)) /\
            erh_core_test_eval red ph (\e. ring_1 kh) = ring_1 A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [erh_core_test]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP ERH_CORE_TEST_RED)
   (CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2 (LABEL_TAC "cong")
     (CONJUNCTS_THEN2 (LABEL_TAC "add") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
       ASSUME_TAC))))) THEN
  REWRITE_TAC[erh_core_test_eval] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "car" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    REMOVE_THEN "add" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    USE_THEN "cong" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    REMOVE_THEN "mul" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    USE_THEN "cong" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_1; RING_HOMOMORPHISM_1]]);;

let ERH_CORE_TEST_EVAL_CONST = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es red ph c.
        erh_core_test kh k A alg Es red ph /\
        c IN ring_carrier(ring_of_integers kh)
        ==> erh_core_test_eval red ph (\e. c) = alg (red c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_core_test; erh_core_test_eval] THEN
  ASM_SMT_TAC[ERH_CORE_TEST_RED]);;

let ERH_CORE_TEST_EVAL_SMUL = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es red ph c x.
        erh_core_test kh k A alg Es red ph /\
        c IN ring_carrier(ring_of_integers kh) /\
        (!e. e IN Es ==> x e IN ring_carrier(ring_of_integers kh))
        ==> erh_core_test_eval red ph (\e. ring_mul kh c (x e)) =
            ring_mul A (alg (red c)) (erh_core_test_eval red ph x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [erh_core_test]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP ERH_CORE_TEST_RED)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cong")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
       (LABEL_TAC "const")))))) THEN
  REWRITE_TAC[erh_core_test_eval] THEN
  REMOVE_THEN "const" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  REMOVE_THEN "mul" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  USE_THEN "cong" MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Further laws of the evaluation: it depends only on the values of the      *)
(* signal on Es, and it respects zero and finite sums.                       *)
(* ------------------------------------------------------------------------- *)

let ERH_RESONANCE_EXTRACT_EVAL_CONGR = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es red ph x y.
        erh_core_test kh k A alg Es red ph /\ (!e. e IN Es ==> x e = y e)
        ==> erh_core_test_eval red ph x = erh_core_test_eval red ph y`,
  ASM_SMT_TAC[erh_core_test_eval; ERH_CORE_TEST_PH_CONG]);;

let ERH_RESONANCE_EXTRACT_EVAL_ZERO = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es red ph.
        ring_homomorphism (k,A) alg /\ erh_core_test kh k A alg Es red ph
        ==> erh_core_test_eval red ph (\e:idx. ring_0 kh) = ring_0 A`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [erh_core_test]) THEN
  ASM_SMT_TAC[ERH_CORE_TEST_EVAL_CONST; RING_0; RING_OF_INTEGERS;
    RING_HOMOMORPHISM_0]);;

let ERH_RESONANCE_EXTRACT_EVAL_SUM = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es red ph (Ts:I->bool)
    (f:I->idx->A).
        ring_homomorphism (k,A) alg /\ erh_core_test kh k A alg Es red ph /\
        FINITE Ts /\
        (!b e. b IN Ts /\ e IN Es
               ==> f b e IN ring_carrier(ring_of_integers kh))
        ==> erh_core_test_eval red ph (\e. ring_sum kh Ts (\b. f b e)) =
            ring_sum A Ts (\b. erh_core_test_eval red ph (f b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`Ts:I->bool`,`Ts:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_SUM_CLAUSES] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ERH_RESONANCE_EXTRACT_EVAL_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b0:I`; `s:I->bool`] THEN
  REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN
  SUBGOAL_THEN
   `erh_core_test_eval (red:A->K) (ph:(idx->K)->B)
      (\e. if ~((f:I->idx->A) b0 e IN ring_carrier kh)
           then ring_sum kh s (\b. f b e)
           else ring_add kh (f b0 e) (ring_sum kh s (\b. f b e))) =
    erh_core_test_eval red ph
      (\e. ring_add kh (f b0 e) (ring_sum kh s (\b. f b e)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[erh_core_test_eval; ERH_CORE_TEST_PH_CONG;
      RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_RING_OF_INTEGERS; RING_SUM; ERH_CORE_TEST_EVAL_HOM]);;

(* ------------------------------------------------------------------------- *)
(* Projection to base labels (rh_core_test_project, of                       *)
(* RH/rh_comparison_core_test.ml).                                           *)
(* ------------------------------------------------------------------------- *)

let ERH_CORE_TEST_PROJECT = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es Fs red ph (f:idx->idx).
        erh_core_test kh k A alg Es red ph /\ (!e. e IN Es ==> f e IN Fs)
        ==> erh_core_test kh k A alg Fs red (rh_core_test_project ph f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_core_test; rh_core_test_project] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let ERH_CORE_TEST_PROJECT_EVAL = prove
 (`!(red:A->K) (ph:(idx->K)->B) (f:idx->idx) x.
        erh_core_test_eval red (rh_core_test_project ph f) x =
        erh_core_test_eval red ph (\e. x (f e))`,
  REWRITE_TAC[erh_core_test_eval; rh_core_test_project]);;

(* ------------------------------------------------------------------------- *)
(* Availability (rh_core_test_available and RH_CORE_TEST_AVAILABLE_PROJECT   *)
(* are those of RH/rh_comparison_core_test.ml).                              *)
(* ------------------------------------------------------------------------- *)

let ERH_CORE_TEST_AVAILABLE_PASS = prove
 (`!(kh:A ring) (k:K ring) (A:B ring) alg Es red ph spec m V u x P.
        erh_core_test kh k A alg Es red ph /\ rh_view_carrier V = Es /\
        rh_core_test_available k spec m ph V /\
        (!e. e IN Es ==> x e IN ring_carrier(ring_of_integers kh)) /\
        rh_view_holds (rh_view_center V) u x /\
        lib_ereal_lt (lib_ereal(&3 / &4)) (rh_momentum_coord P u)
        ==> rh_spectral_algebra_pass spec m (erh_core_test_eval red ph x) P`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[erh_core_test; rh_core_test_available; erh_core_test_eval] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_CORE_TEST_RED) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:real^2`; `\e. (red:A->K) ((x:idx->A) e)`]) THEN
  ASM_SIMP_TAC[RH_VIEW_HOLDS_MAP]);;
