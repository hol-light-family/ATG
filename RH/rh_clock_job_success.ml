(* ========================================================================= *)
(* The job theorem as an interface, for K = Q: the central interface of the  *)
(* clock files. Over Q there is a lower bound on the slack parameter B       *)
(* sufficient to construct a job (one bit of one packet in one lane): at     *)
(* birth error rh_clock_params_tol p, an output of the target width          *)
(* satisfying both the tag and the peel postconditions, persistently         *)
(* (rh_birth_can).                                                           *)
(*                                                                           *)
(* Encoding (RH/rh_clock_job_tag.ml, RH/rh_clock_job_peel.ml,                *)
(* RH/rh_resonance_birth_defs.ml).                                           *)
(*  - rh_clock_job_success p gm jb V eta_r r (:K) (:B) is the conjunction    *)
(*    of the width, the tag and the peel conditions, the width for labels    *)
(*    of the carrier of V; the phantom arguments are those of the tag        *)
(*    postcondition rh_clock_job_tag (field type K, spectral algebra         *)
(*    carrier type B).                                                       *)
(*  - A state is its view S:(real^2)view with rh_birth_state S, its labels   *)
(*    being rh_view_carrier S; a job on these labels is jb with              *)
(*    rh_clock_job p (rh_view_carrier S) jb and the integer gm. The          *)
(*    predicate rh_birth_can S e P (:H) (:L) has the phantom price types of  *)
(*    RH/rh_resonance_birth_defs.ml; here its argument P is the lambda       *)
(*    \Tv f r. rh_clock_job_success p gm (rh_clock_job_comap f jb) Tv        *)
(*    eta_r r (:K) (:B), with r:idx->int.                                    *)
(*  - The conclusion of the job theorem for p is                             *)
(*    rh_clock_job_conclusion p (:K) (:B) (:H) (:L) (K = Q: there is no      *)
(*    number field argument). The job theorem is no proposition of its own:  *)
(*    it is the statement of the theorem RH_CLOCK_JOB_THM of                 *)
(*    RH/rh_clock_job_theorem.ml, with p ranging over valid parameters       *)
(*    (rh_clock_params p), under binders for the four phantom types, which   *)
(*    are free in the theorem and are chosen where it is used (the spectral  *)
(*    algebras and the two cold prices needed there).                        *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_job_tag.ml";;
needs "RH/rh_clock_job_peel.ml";;
needs "RH/rh_resonance_birth_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_clock_job_success = new_definition
 `rh_clock_job_success (p:rh_clock_params) (gm:int) (jb:rh_clock_job)
                       (V:(real^2)view) (eta_r:real) (r:idx->int)
                       (kty:K->bool) (aty:B->bool) <=>
    (!e. e IN rh_view_carrier V
         ==> rh_width_le (r e) (rh_clock_job_width_goal p eta_r)) /\
    rh_clock_job_tag p gm jb V r kty aty /\
    rh_clock_job_peel p jb V r`;;

let rh_clock_job_conclusion = new_definition
 `rh_clock_job_conclusion (p:rh_clock_params) (kty:K->bool) (aty:B->bool)
                          (hty:H->bool) (lty:L->bool) <=>
    !gm eta_r S jb.
       &0 <= eta_r /\ eta_r <= &(rh_clock_params_big_b p) pow 402 /\
       rh_birth_state S /\ rh_clock_job p (rh_view_carrier S) jb /\
       rh_clock_job_held p gm jb S /\
       rh_clock_job_small p gm jb (rh_view_carrier S) eta_r
       ==> rh_birth_can S (rh_clock_params_tol p)
             (\Tv f (r:idx->int).
                 rh_clock_job_success p gm (rh_clock_job_comap f jb) Tv eta_r r
                                      kty aty)
             hty lty`;;
