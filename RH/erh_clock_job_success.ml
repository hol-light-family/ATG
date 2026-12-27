(* ========================================================================= *)
(* The job theorem as an interface, for a general number field K: the        *)
(* central interface of the clock files. Over a given number field there is  *)
(* a lower bound on the slack parameter B sufficient to construct a job (one *)
(* bit of one packet in one lane): at birth error rh_clock_params_tol p, an  *)
(* output of the target width satisfying both the tag and the peel           *)
(* postconditions, persistently (rh_birth_can). General version of           *)
(* RH/rh_clock_job_success.ml (K = Q).                                       *)
(*                                                                           *)
(*   erh_clock_job_success p kh gm jb V eta_r r (:K) (:B)                    *)
(*                           the output r has the target width and satisfies *)
(*                           the tag and the peel postconditions             *)
(*   erh_clock_job_conclusion kh p (:K) (:B) (:H) (:L)                       *)
(*                           the conclusion of the job theorem for kh and p  *)
(*                                                                           *)
(* Encoding (RH/erh_clock_job_tag.ml, RH/erh_clock_job_peel.ml,              *)
(* RH/rh_resonance_birth_defs.ml).                                           *)
(*  - The number field K is kh:A ring, O_K is ring_of_integers kh; the width *)
(*    bound on O_K is erh_width_le (ring_of_integers kh) (which includes the *)
(*    typing r e in O_K); the target width is rh_clock_job_width_goal        *)
(*    (RH/rh_clock_job.ml, it does not depend on K).                         *)
(*  - erh_clock_job_success p kh gm jb V eta_r r (:K) (:B) is the            *)
(*    conjunction of the width, the tag and the peel conditions, the width   *)
(*    for labels of the carrier of V; the phantom arguments are those of the *)
(*    tag postcondition erh_clock_job_tag (field type K, spectral algebra    *)
(*    carrier type B).                                                       *)
(*  - A state is its view S:(real^2)view with rh_birth_state S, its labels   *)
(*    being rh_view_carrier S; a job on these labels is jb with              *)
(*    erh_clock_job kh p gm (rh_view_carrier S) jb (which includes that gm   *)
(*    is in O_K). The predicate rh_birth_can S e P (:H) (:L) has the phantom *)
(*    price types of RH/rh_resonance_birth_defs.ml; here its argument P is   *)
(*    the lambda                                                             *)
(*    \Tv f r. erh_clock_job_success p kh gm (erh_clock_job_comap f jb) Tv   *)
(*    eta_r r (:K) (:B), with r:idx->A.                                      *)
(*  - erh_clock_job_conclusion kh p (:K) (:B) (:H) (:L) does not need        *)
(*    number_field kh. The job theorem is no proposition of its own: it is   *)
(*    the statement of the theorem ERH_CLOCK_JOB_THM of                      *)
(*    RH/erh_clock_job_theorem.ml. It quantifies over all number fields: as  *)
(*    ERH_FAN_SPLITTING (RH/erh_reflection_fan_theorem.ml), the statement    *)
(*    has a binder (aty:A->bool) that it does not name, for the type of the  *)
(*    number fields, and quantifies over all kh:A ring with number_field kh, *)
(*    with p ranging over valid parameters (rh_clock_params p). All phantom  *)
(*    types are free in the theorem and are chosen where it is used (the     *)
(*    number fields, the spectral algebras and the two cold prices needed    *)
(*    there).                                                                *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_clock_job_tag.ml";;
needs "RH/erh_clock_job_peel.ml";;
needs "RH/rh_resonance_birth_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let erh_clock_job_success = new_definition
 `erh_clock_job_success (p:rh_clock_params) (kh:A ring) (gm:A)
                        (jb:(A)erh_clock_job) (V:(real^2)view) (eta_r:real)
                        (r:idx->A) (kty:K->bool) (bty:B->bool) <=>
    (!e. e IN rh_view_carrier V
         ==> erh_width_le (ring_of_integers kh) (r e)
               (rh_clock_job_width_goal p eta_r)) /\
    erh_clock_job_tag p kh gm jb V r kty bty /\
    erh_clock_job_peel p kh jb V r`;;

let erh_clock_job_conclusion = new_definition
 `erh_clock_job_conclusion (kh:A ring) (p:rh_clock_params) (kty:K->bool)
                           (bty:B->bool) (hty:H->bool) (lty:L->bool) <=>
    !gm eta_r S jb.
       &0 <= eta_r /\ eta_r <= &(rh_clock_params_big_b p) pow 402 /\
       rh_birth_state S /\ erh_clock_job kh p gm (rh_view_carrier S) jb /\
       erh_clock_job_held p kh gm jb S /\
       erh_clock_job_small p kh gm jb (rh_view_carrier S) eta_r
       ==> rh_birth_can S (rh_clock_params_tol p)
             (\Tv f (r:idx->A).
                 erh_clock_job_success p kh gm (erh_clock_job_comap f jb) Tv
                                       eta_r r kty bty)
             hty lty`;;
