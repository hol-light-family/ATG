(* ========================================================================= *)
(* The tag postcondition of a job for a general number field K. In an        *)
(* algebraic tag test, if one low signal passes tag one in the window band,  *)
(* the job output agrees, modulo passing tag m, with the product bit times   *)
(* anchor scaled by gamma^d at the endpoints of the output sector, and       *)
(* vanishes on the rest of the horizontal clock band. General version of     *)
(* RH/rh_clock_job_tag.ml (K = Q).                                           *)
(*                                                                           *)
(*   erh_clock_job_tag p kh gm jb V r (:K) (:B)   the tag postcondition      *)
(*                                                                           *)
(* Encoding (RH/erh_clock_job.ml, RH/erh_comparison_core_test.ml,            *)
(* RH/rh_resonance_seed_endpoint.ml).                                        *)
(*  - The number field K is kh:A ring, O_K is ring_of_integers kh (sums,     *)
(*    products, powers and differences of O_K are ring_add, ring_mul,        *)
(*    ring_pow and ring_sub of kh); the multiplier gamma is gm:A; the output *)
(*    signal is r:idx->A.                                                    *)
(*  - The predicate quantifies over the fields k and the spectral algebras   *)
(*    over k. As fixed by RH/rh_activation_transfer_defs.ml, it is           *)
(*    polymorphic in the field type K and the carrier type B with phantom    *)
(*    arguments (kty:K->bool) (bty:B->bool) and quantifies over k:K ring and *)
(*    the data (A, alg, spec) on B with rh_spectral_algebra k m A alg spec   *)
(*    (which includes field k), m = rh_clock_params_m p.                     *)
(*  - The core of a test is the data (red, ph) with                          *)
(*    erh_core_test kh k A alg (rh_view_carrier V) red ph (red:A->K, a ring  *)
(*    map from O_K to k): the label set of the test is the carrier of V.     *)
(*    That the test is available for V, its evaluation and passing a tag     *)
(*    are rh_core_test_available k spec m ph V (a constant of                *)
(*    RH/rh_comparison_core_test.ml), erh_core_test_eval red ph and          *)
(*    rh_spectral_algebra_pass spec.                                         *)
(*  - The coordinate s of a momentum, the embedding of the reals in the      *)
(*    extended reals and the order of the extended reals are rh_momentum_s,  *)
(*    lib_ereal, lib_ereal_le; the endpoints of the output sector and the    *)
(*    horizontal clock band are                                              *)
(*    rh_clock_sector_endpoint (rh_clock_pitch_iw ...) P and                 *)
(*    rh_momentum_clock_horiz P.                                             *)
(*  - The chunk i is i < B (B = rh_clock_params_big_b p).                    *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_clock_job.ml";;
needs "RH/rh_resonance_seed_endpoint.ml";;
needs "RH/erh_comparison_core_test.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let erh_clock_job_tag = new_definition
 `erh_clock_job_tag (p:rh_clock_params) (kh:A ring) (gm:A)
                    (jb:(A)erh_clock_job) (V:(real^2)view) (r:idx->A)
                    (kty:K->bool) (bty:B->bool) <=>
    !(k:K ring) (A:B ring) alg spec red ph i.
       rh_spectral_algebra k (rh_clock_params_m p) A alg spec /\
       erh_core_test kh k A alg (rh_view_carrier V) red ph /\
       rh_core_test_available k spec (rh_clock_params_m p) ph V /\
       ~(red gm = ring_0 k) /\
       i < rh_clock_params_big_b p /\
       (!P. lib_ereal_le (lib_ereal (rh_clock_params_a p / &4))
                         (rh_momentum_s P) /\
            lib_ereal_le (rh_momentum_s P)
                         (lib_ereal (&4 * rh_clock_params_b p))
            ==> rh_spectral_algebra_pass spec 1
                  (erh_core_test_eval red ph (erh_clock_job_low kh gm jb i)) P)
       ==> (!P. rh_clock_sector_endpoint
                  (rh_clock_pitch_iw (erh_clock_job_pitch jb)) P
                ==> rh_spectral_algebra_pass spec (rh_clock_params_m p)
                      (erh_core_test_eval red ph
                         (\e. ring_sub kh
                                (ring_mul kh
                                   (ring_pow kh gm (rh_clock_params_d p))
                                   (ring_mul kh (erh_clock_job_bit jb e)
                                                (erh_clock_job_y jb e)))
                                (r e))) P) /\
           (!P. rh_momentum_clock_horiz P /\
                ~rh_clock_sector_endpoint
                   (rh_clock_pitch_iw (erh_clock_job_pitch jb)) P
                ==> rh_spectral_algebra_pass spec (rh_clock_params_m p)
                      (erh_core_test_eval red ph r) P)`;;
