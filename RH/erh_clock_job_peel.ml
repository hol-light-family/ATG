(* ========================================================================= *)
(* The peel postcondition of a job for a general number field K. In any      *)
(* context having the stated holdings of the pads (the context after adding  *)
(* the low residue copies), the output of the job is freely known on the     *)
(* positive horizontal profile, for residue values at any depth N. General   *)
(* version of RH/rh_clock_job_peel.ml (K = Q).                               *)
(*                                                                           *)
(*   erh_clock_job_peel p kh jb V r      the peel postcondition              *)
(*                                                                           *)
(* Encoding (RH/erh_clock_job.ml, RH/rh_read_certificates.ml).               *)
(*  - The field K is kh:A ring, O_K is ring_of_integers kh; a job is         *)
(*    jb:(A)erh_clock_job; the view is V:(real^2)view; the output signal     *)
(*    with values in O_K is r:idx->A. The multiplier gamma of the job is not *)
(*    used by the predicate, so it is not an argument.                       *)
(*  - The predicate has the hypothesis prime q for q = rh_clock_params_q p;  *)
(*    the map from O_K to the integers modulo q^N is any red:A->int with     *)
(*    ring_homomorphism (ring_of_integers kh,integer_mod_ring (q EXP N))     *)
(*    red; the residues of the output are \e. red (r e).                     *)
(*  - Knowing x with values in the integers modulo q^N on f is               *)
(*    rh_view_knows U q (ring_additive_group (integer_mod_ring (q EXP N)))   *)
(*    x f, as in RH/rh_clock_peel_propagate.ml. The holdings of the pads     *)
(*    are at vector[rh_clock_params_v p; &0]; the positive horizontal        *)
(*    profile is \P. max (P$1) (&0).                                         *)
(*  - The pads are those of the chunks i < B (B = rh_clock_params_big_b p).  *)
(*    The context U is any view with                                         *)
(*    rh_view_le (rh_view_center V) (rh_view_center U) (whose carrier is     *)
(*    then contained in that of V).                                          *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_clock_job.ml";;
needs "RH/rh_read_certificates.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let erh_clock_job_peel = new_definition
 `erh_clock_job_peel (p:rh_clock_params) (kh:A ring) (jb:(A)erh_clock_job)
                     (V:(real^2)view) (r:idx->A) <=>
    !N red U.
       prime (rh_clock_params_q p) /\
       ring_homomorphism
         (ring_of_integers kh,integer_mod_ring (rh_clock_params_q p EXP N))
         red /\
       rh_view_le (rh_view_center V) (rh_view_center U) /\
       (!i. i < rh_clock_params_big_b p
            ==> rh_view_holds (rh_view_center U)
                  (vector[rh_clock_params_v p; &0]) (erh_clock_job_pad jb i))
       ==> rh_view_knows U (rh_clock_params_q p)
             (ring_additive_group
                (integer_mod_ring (rh_clock_params_q p EXP N)))
             (\e. (red:A->int) (r e)) (\P:real^2. max (P$1) (&0))`;;
