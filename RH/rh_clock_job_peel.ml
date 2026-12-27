(* ========================================================================= *)
(* The peel postcondition of a job for K = Q. In any context having the      *)
(* stated holdings of the pads (the context after adding the low residue     *)
(* copies), the output of the job is freely known on the positive            *)
(* horizontal profile, for residue values at any depth N.                    *)
(*                                                                           *)
(* Encoding (RH/rh_clock_job.ml, RH/rh_read_certificates.ml).                *)
(*  - The predicate is rh_clock_job_peel p jb V r for a job jb with          *)
(*    parameters p, a view V:(real^2)view and an output signal r:idx->int.   *)
(*  - The predicate has the hypothesis prime q for q = rh_clock_params_q p;  *)
(*    the map from the integers to the integers modulo q^N is any red with   *)
(*    ring_homomorphism (integer_ring,integer_mod_ring (q EXP N)) red; the   *)
(*    residues of the output are \e. red (r e).                              *)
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
needs "RH/rh_clock_job.ml";;
needs "RH/rh_read_certificates.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_clock_job_peel = new_definition
 `rh_clock_job_peel (p:rh_clock_params) (jb:rh_clock_job) (V:(real^2)view)
                    (r:idx->int) <=>
    !N red U.
       prime (rh_clock_params_q p) /\
       ring_homomorphism
         (integer_ring,integer_mod_ring (rh_clock_params_q p EXP N)) red /\
       rh_view_le (rh_view_center V) (rh_view_center U) /\
       (!i. i < rh_clock_params_big_b p
            ==> rh_view_holds (rh_view_center U)
                  (vector[rh_clock_params_v p; &0]) (rh_clock_job_pad jb i))
       ==> rh_view_knows U (rh_clock_params_q p)
             (ring_additive_group
                (integer_mod_ring (rh_clock_params_q p EXP N)))
             (\e. red (r e)) (\P:real^2. max (P$1) (&0))`;;
