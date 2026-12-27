(* ========================================================================= *)
(* The coverage condition for the Frobenius read extraction. Every momentum  *)
(* beyond a cutoff, after contraction by some power of the prime, lies in    *)
(* the region where a read at profile f suffices for an output at site v.    *)
(*                                                                           *)
(* Encoding: the condition is rh_frob_cover q f v A, with the plane real^2,  *)
(* the inner product dot and the scalar inv(&q pow n) %. It is monotone in   *)
(* f (RH_FROB_COVER_MONO).                                                   *)
(* Arithmetic priority: real (prioritize_real).                              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/vectors.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_frob_cover = new_definition
 `rh_frob_cover (q:num) (f:real^2->real) (v:real^2) (A:real) <=>
    !P:real^2. A < v dot P
               ==> ?n:num. v dot (inv(&q pow n) % P) <=
                           f (inv(&q pow n) % P)`;;

let RH_FROB_COVER_MONO = prove
 (`!q (f:real^2->real) g v A.
        rh_frob_cover q f v A /\ (!P. f P <= g P) ==> rh_frob_cover q g v A`,
  REWRITE_TAC[rh_frob_cover] THEN MESON_TAC[REAL_LE_TRANS]);;
