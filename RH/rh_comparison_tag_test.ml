(* ========================================================================= *)
(* Tag tests (a core test with the digit prime invertible in the residue     *)
(* field and a chosen point l of the trimmed core band), their initial       *)
(* conditions with respect to a view and a family of low signals             *)
(* (rh_tag_test_good), and the restriction of a test to base labels          *)
(* (RH_TAG_TEST_PROJECT, RH_TAG_TEST_GOOD_PROJECT).                          *)
(*                                                                           *)
(*   rh_tag_test q s k A alg Es red ph l     red, ph, l form a tag test      *)
(*   rh_tag_test_good s k spec red ph l V J lows   its initial conditions    *)
(*                                           for V and lows                  *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_comparison_core_test.ml,                           *)
(* RH/rh_comparison_low_signal.ml, RH/rh_primes_scale.ml).                   *)
(*  - The digit prime is a prime q:num (rh_digit_prime q) and the scale is   *)
(*    s:rh_scale (rh_primes_scale q sa s where needed; the test itself only  *)
(*    uses rh_primes_scale_core s and rh_primes_scale_m s).                  *)
(*  - The spectral algebra is the data (k, A, alg, spec) of                  *)
(*    RH/rh_activation_transfer_defs.ml; its validity                        *)
(*    rh_spectral_algebra k (rh_primes_scale_m s) A alg spec is a separate   *)
(*    hypothesis (as for rh_core_test), and rh_tag_test_good takes spec.     *)
(*  - The data of a tag test (the data red, ph of a core test and the real   *)
(*    l) are the bare data red:int->K, ph:(idx->K)->B and l:real; the        *)
(*    conditions form the predicate rh_tag_test:                             *)
(*    rh_core_test k A alg Es red ph, then that ring_of_num k q is nonzero   *)
(*    and that l is in the carrier of rh_primes_scale_core s. The labels are *)
(*    the set Es (the carrier of the views).                                 *)
(*  - rh_tag_test_good: the index set is a set J:I->bool of any type (no     *)
(*    finiteness), with lows:I->rh_low used on J.                            *)
(*  - The restriction of a tag test along f:idx->idx is the tag test with    *)
(*    data (red, rh_core_test_project ph f, l): no new constant; its         *)
(*    validity on the base labels Fs is RH_TAG_TEST_PROJECT. The pullback of *)
(*    a view W along f is rh_view_comap Es W f with Es the carrier of V.     *)
(*  - RH_TAG_TEST_GOOD_PROJECT_OF_MEM: the second index set is a set         *)
(*    J':M->bool, and every base i (i in J') has                             *)
(*    lows j = rh_low_comap (base i) f for some j in J.                      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_comparison_core_test.ml";;
needs "RH/rh_comparison_low_signal.ml";;
needs "RH/rh_primes_scale.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Tag tests and their initial conditions.                                   *)
(* ------------------------------------------------------------------------- *)

let rh_tag_test = new_definition
 `rh_tag_test (q:num) (s:rh_scale) (k:K ring) (A:B ring) (alg:K->B)
              (Es:idx->bool) (red:int->K) (ph:(idx->K)->B) (l:real) <=>
    rh_core_test k A alg Es red ph /\
    ~(ring_of_num k q = ring_0 k) /\
    l IN rh_primes_band_carrier (rh_primes_scale_core s)`;;

let rh_tag_test_good = new_definition
 `rh_tag_test_good (s:rh_scale) (k:K ring) (spec:num->B->momentum->bool)
                   (red:int->K) (ph:(idx->K)->B) (l:real)
                   (V:(real^2)view) (J:I->bool) (lows:I->rh_low) <=>
    rh_core_test_available k spec (rh_primes_scale_m s) ph V /\
    (!i P f. i IN J /\
             rh_momentum_s P = lib_ereal f /\
             l * f IN rh_primes_band_carrier (rh_low_big_s (lows i)) /\
             lib_ereal_lt (lib_ereal(&3 / &4))
                          (rh_momentum_coord P (rh_low_dest (lows i)))
             ==> rh_spectral_algebra_pass spec 1
                   (rh_core_test_eval red ph (rh_low_x (lows i))) P)`;;

(* ------------------------------------------------------------------------- *)
(* Restriction to base labels.                                               *)
(* ------------------------------------------------------------------------- *)

let RH_TAG_TEST_PROJECT = prove
 (`!q s (k:K ring) (A:B ring) alg Es Fs red ph l (f:idx->idx).
        rh_tag_test q s k A alg Es red ph l /\
        (!e. e IN Es ==> f e IN Fs)
        ==> rh_tag_test q s k A alg Fs red (rh_core_test_project ph f) l`,
  ASM_SMT_TAC[rh_tag_test; RH_CORE_TEST_PROJECT]);;

let RH_TAG_TEST_GOOD_PROJECT_OF_MEM = prove
 (`!s (k:K ring) (spec:num->B->momentum->bool) red ph l
    (V:(real^2)view) (W:(real^2)view) (J:I->bool) (lows:I->rh_low)
    (J':M->bool) (base:M->rh_low) (f:idx->idx).
        rh_tag_test_good s k spec red ph l V J lows /\
        rh_view_le (rh_view_comap (rh_view_carrier V) W f)
                   (rh_view_center V) /\
        (!i. i IN J' ==> ?j. j IN J /\ lows j = rh_low_comap (base i) f)
        ==> rh_tag_test_good s k spec red (rh_core_test_project ph f) l
                             W J' base`,
  ASM_SMT_TAC[rh_tag_test_good; RH_CORE_TEST_AVAILABLE_PROJECT;
    RH_LOW_BIG_S_COMAP; RH_LOW_DEST_COMAP; RH_LOW_X_COMAP;
    RH_CORE_TEST_PROJECT_EVAL]);;

let RH_TAG_TEST_GOOD_PROJECT = prove
 (`!s (k:K ring) (spec:num->B->momentum->bool) red ph l
    (V:(real^2)view) (W:(real^2)view) (J:I->bool) (base:I->rh_low)
    (f:idx->idx).
        rh_tag_test_good s k spec red ph l V J
                         (\i. rh_low_comap (base i) f) /\
        rh_view_le (rh_view_comap (rh_view_carrier V) W f)
                   (rh_view_center V)
        ==> rh_tag_test_good s k spec red (rh_core_test_project ph f) l
                             W J base`,
  ASM_SMT_TAC[RH_TAG_TEST_GOOD_PROJECT_OF_MEM]);;
