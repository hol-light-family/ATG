(* ========================================================================= *)
(* The core of a tag test: it pairs a virtual spectral algebra with a        *)
(* reduction and a map from the algebra of label functions.                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - K = Q, so the ring of integers O_K is integer_ring. The reduction of   *)
(*    O_K to k is red:int->K with ring_homomorphism (integer_ring,k) red.    *)
(*  - The spectral algebra is the data (k, A, alg, spec) of                  *)
(*    RH/rh_activation_transfer_defs.ml.                                     *)
(*  - The labels form a set Es:idx->bool (the carrier of the views on        *)
(*    them, Tensor/rh_price_view_defs.ml); label functions with values in k  *)
(*    are functions idx->K used on Es. The algebra homomorphism from the     *)
(*    label functions to A is a function ph:(idx->K)->B (phi is a HOL        *)
(*    constant, Euler totient) that depends only on the values on Es and is  *)
(*    additive, multiplicative and sends the constant function c to alg c,   *)
(*    for functions with values in the carrier of k on Es. The core of a     *)
(*    test is the bare data red, ph with the predicate                       *)
(*    rh_core_test k A alg Es red ph.                                        *)
(*  - The evaluation is rh_core_test_eval red ph on integral signals         *)
(*    x:idx->int; RH_CORE_TEST_EVAL_HOM is the ring map property. It         *)
(*    assumes ring_homomorphism (k,A) alg (part of rh_spectral_algebra),     *)
(*    without which the evaluation of the constant 1 need not be ring_1 A.   *)
(*    Its further laws (the evaluation depends only on the values on Es;     *)
(*    finite sums; differences) are RH_RESONANCE_EXTRACT_EVAL_CONGR,         *)
(*    RH_RESONANCE_EXTRACT_EVAL_ISUM and RH_RESONANCE_LOW_EVAL_SUB.          *)
(*  - Availability for a view V is rh_core_test_available k spec m ph V;     *)
(*    its label functions range over those with values in the carrier of k   *)
(*    on the carrier of V. The theorems that combine a test and a view       *)
(*    assume rh_view_carrier V = Es.                                         *)
(*  - The projection along f:idx->idx is the label map                       *)
(*    rh_core_test_project ph f = \x. ph (x o f), with the same red; it is   *)
(*    the core of a test on Fs when f maps Es into Fs                        *)
(*    (RH_CORE_TEST_PROJECT). The pullback of a view W along f is            *)
(*    rh_view_comap Es W f, and the order of views is rh_view_le.            *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 18 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_activation_transfer_defs.ml";;
needs "RH/rh_label_holds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Tests.                                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_core_test = new_definition
 `rh_core_test (k:K ring) (A:B ring) (alg:K->B) (Es:idx->bool)
               (red:int->K) (ph:(idx->K)->B) <=>
    ring_homomorphism (integer_ring,k) red /\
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

let rh_core_test_eval = new_definition
 `rh_core_test_eval (red:int->K) (ph:(idx->K)->B) (x:idx->int) =
    ph (\e. red (x e))`;;

let rh_core_test_available = new_definition
 `rh_core_test_available (k:K ring) (spec:num->B->momentum->bool) (m:num)
                         (ph:(idx->K)->B) (V:(real^2)view) <=>
    !u x. (!e. e IN rh_view_carrier V ==> x e IN ring_carrier k) /\
          rh_view_holds (rh_view_center V) u x
          ==> !P. lib_ereal_lt (lib_ereal(&3 / &4)) (rh_momentum_coord P u)
                  ==> rh_spectral_algebra_pass spec m (ph x) P`;;

let RH_CORE_TEST_RED = prove
 (`!(k:K ring) red.
        ring_homomorphism (integer_ring,k) red
        ==> (!z. red z IN ring_carrier k) /\
            (!y z. red (y + z) = ring_add k (red y) (red z)) /\
            (!y z. red (y * z) = ring_mul k (red y) (red z)) /\
            red (&1) = ring_1 k`,
  ASM_SIMP_TAC[ring_homomorphism; INTEGER_RING; IN_UNIV; SUBSET; FORALL_IN_IMAGE]);;

let RH_CORE_TEST_EVAL_HOM = prove
 (`!(k:K ring) (A:B ring) alg Es red ph.
        ring_homomorphism (k,A) alg /\ rh_core_test k A alg Es red ph
        ==> (!x. rh_core_test_eval red ph x IN ring_carrier A) /\
            (!x y. rh_core_test_eval red ph (\e. x e + y e) =
                   ring_add A (rh_core_test_eval red ph x)
                              (rh_core_test_eval red ph y)) /\
            (!x y. rh_core_test_eval red ph (\e. x e * y e) =
                   ring_mul A (rh_core_test_eval red ph x)
                              (rh_core_test_eval red ph y)) /\
            rh_core_test_eval red ph (\e. &1) = ring_1 A`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_core_test; rh_core_test_eval] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CORE_TEST_RED) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_1]);;

let RH_CORE_TEST_EVAL_CONST = prove
 (`!(k:K ring) (A:B ring) alg Es red ph c.
        rh_core_test k A alg Es red ph
        ==> rh_core_test_eval red ph (\e. c) = alg (red c)`,
  REWRITE_TAC[rh_core_test; rh_core_test_eval] THEN
  ASM_SMT_TAC[RH_CORE_TEST_RED]);;

let RH_CORE_TEST_EVAL_SMUL = prove
 (`!(k:K ring) (A:B ring) alg Es red ph c x.
        rh_core_test k A alg Es red ph
        ==> rh_core_test_eval red ph (\e. c * x e) =
            ring_mul A (alg (red c)) (rh_core_test_eval red ph x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_core_test; rh_core_test_eval] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CORE_TEST_RED) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV)
    [GSYM(MATCH_MP th (ASSUME `(red:int->K) c IN ring_carrier k`))]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Further laws of the evaluation: it depends only on the values of the      *)
(* signal on Es, and it respects finite sums and differences.                *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_EXTRACT_EVAL_CONGR = prove
 (`!(k:K ring) (A:B ring) alg Es red ph x y.
        rh_core_test k A alg Es red ph /\ (!e. e IN Es ==> x e = y e)
        ==> rh_core_test_eval red ph x = rh_core_test_eval red ph y`,
  REWRITE_TAC[rh_core_test; rh_core_test_eval] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let RH_RESONANCE_EXTRACT_EVAL_ISUM = prove
 (`!(k:K ring) (A:B ring) alg Es red ph (Ts:I->bool) (f:I->idx->int).
        ring_homomorphism (k,A) alg /\ rh_core_test k A alg Es red ph /\ FINITE
          Ts
        ==> rh_core_test_eval red ph (\e. isum Ts (\b. f b e)) =
            ring_sum A Ts (\b. rh_core_test_eval red ph (f b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`Ts:I->bool`,`Ts:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[ISUM_CLAUSES; RING_SUM_CLAUSES; ETA_AX; RH_CORE_TEST_EVAL_HOM;
               RH_CORE_TEST_EVAL_CONST] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1 o
    GEN_REWRITE_RULE I [rh_core_test]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  SIMP_TAC[INTEGER_RING]);;

let RH_RESONANCE_LOW_EVAL_SUB = prove
 (`!(k:K ring) (A:B ring) alg Es red ph x y.
        ring_homomorphism (k,A) alg /\ rh_core_test k A alg Es red ph
        ==> rh_core_test_eval red ph (\e. x e - y e) =
            ring_sub A (rh_core_test_eval red ph x) (rh_core_test_eval red ph y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CORE_TEST_EVAL_HOM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1)) THEN
  DISCH_THEN(MP_TAC o SPECL [`\e:idx. (x:idx->int) e - y e`; `y:idx->int`]) THEN
  REWRITE_TAC[INT_ARITH `(a - b) + b:int = a`; ETA_AX] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(RING_RULE `ring_sub (r:B ring) (ring_add r a b) b = a`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Projection to base labels.                                                *)
(* ------------------------------------------------------------------------- *)

let rh_core_test_project = new_definition
 `rh_core_test_project (ph:(idx->K)->B) (f:idx->idx) =
    \x. ph (\e. x (f e))`;;

let RH_CORE_TEST_PROJECT = prove
 (`!(k:K ring) (A:B ring) alg Es Fs red ph f.
        rh_core_test k A alg Es red ph /\ (!e. e IN Es ==> f e IN Fs)
        ==> rh_core_test k A alg Fs red (rh_core_test_project ph f)`,
  REPEAT GEN_TAC THEN ASM_SIMP_TAC[rh_core_test; rh_core_test_project] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let RH_CORE_TEST_PROJECT_EVAL = prove
 (`!(red:int->K) (ph:(idx->K)->B) f x.
        rh_core_test_eval red (rh_core_test_project ph f) x =
        rh_core_test_eval red ph (\e. x (f e))`,
  REWRITE_TAC[rh_core_test_eval; rh_core_test_project]);;

(* ------------------------------------------------------------------------- *)
(* Availability.                                                             *)
(* ------------------------------------------------------------------------- *)

let RH_CORE_TEST_VIEW_LE_CARRIER = prove
 (`!V W:(real^2)view.
        rh_view_le V W ==> rh_view_carrier W SUBSET rh_view_carrier V`,
  REWRITE_TAC[RH_VIEW_LE_DEF; SUBSET] THEN
  MESON_TAC[RH_VIEW_REFL; RH_VIEW_REL_IN]);;

let RH_CORE_TEST_AVAILABLE_PASS = prove
 (`!(k:K ring) (A:B ring) alg Es red ph spec m V u x P.
        rh_core_test k A alg Es red ph /\ rh_view_carrier V = Es /\
        rh_core_test_available k spec m ph V /\
        rh_view_holds (rh_view_center V) u x /\
        lib_ereal_lt (lib_ereal(&3 / &4)) (rh_momentum_coord P u)
        ==> rh_spectral_algebra_pass spec m (rh_core_test_eval red ph x) P`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_core_test; rh_core_test_available; rh_core_test_eval] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CORE_TEST_RED) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:real^2`; `\e. (red:int->K) ((x:idx->int) e)`]) THEN
  ASM_SIMP_TAC[RH_VIEW_HOLDS_MAP]);;

let RH_CORE_TEST_AVAILABLE_PROJECT = prove
 (`!(k:K ring) (spec:num->B->momentum->bool) m ph V W f.
        rh_core_test_available k spec m ph V /\
        rh_view_le (rh_view_comap (rh_view_carrier V) W f) (rh_view_center V)
        ==> rh_core_test_available k spec m (rh_core_test_project ph f) W`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_core_test_available; rh_core_test_project] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:real^2`; `\e. (x:idx->K) ((f:idx->idx) e)`]) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `rh_view_le (rh_view_comap (rh_view_carrier (V:(real^2)view)) W f)
                 (rh_view_center V)` THEN
    DISCH_THEN(MP_TAC o MATCH_MP RH_CORE_TEST_VIEW_LE_CARRIER) THEN
    ASM_SIMP_TAC[RH_VIEW_REL_CENTER; RH_VIEW_REL_COMAP; SUBSET; IN_ELIM_THM];
    ASM_SIMP_TAC[RH_VIEW_HOLDS_PULL_CENTER]]);;
