(* ========================================================================= *)
(* The geometric data of the mirror bound theorem of the ERH paper: holding  *)
(* sets K0 inside K1 and controls S, with mirror cutoff tc. Support          *)
(* inequalities are stated by inner products, using the finiteness of the    *)
(* sets.                                                                     *)
(*                                                                           *)
(* Encoding: the data are the conjunction                                    *)
(* rh_reflection_mirror_mirror_data tc K0 K1 S over sets of real^2, with     *)
(* FINITE K0, FINITE K1, FINITE S as first conjuncts, then the conditions:   *)
(*   &1 <= tc;                                                               *)
(*   the origin is in K0; K0 is a subset of K1;                              *)
(*   K0 lies in the upper half plane (&0 <= x$2);                            *)
(*   for P with &0 < P$1 and P$2 <= --(P$1), P dot x <= &0 on K0: with the   *)
(*   origin in K0, K0 has support zero in that cone;                         *)
(*   for P with &0 < P$1 and --tc * P$1 <= P$2, every P dot x on K1 is at    *)
(*   most some P dot y on K0: with K0 inside K1, the holding sets have       *)
(*   equal support in that cone;                                             *)
(*   the origin is in S; S lies in the lower half plane (x$2 <= &0);         *)
(*   S has points vector[a; &0] and vector[b; &0] with a <= --tc, tc <= b    *)
(*   and a <= x$1 <= b on K0.                                                *)
(* The cutoff is called tc (T is the HOL truth constant). The coordinates    *)
(* of x are x$1 and x$2; the vector with entries a and 0 is vector[a; &0].   *)
(* Arithmetic priority: real (prioritize_real).                              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/vectors.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_reflection_mirror_mirror_data = new_definition
 `rh_reflection_mirror_mirror_data (tc:real) (K0:real^2->bool)
                                   (K1:real^2->bool) (S:real^2->bool) <=>
    FINITE K0 /\ FINITE K1 /\ FINITE S /\
    &1 <= tc /\
    vec 0 IN K0 /\
    K0 SUBSET K1 /\
    (!x. x IN K0 ==> &0 <= x$2) /\
    (!P:real^2. &0 < P$1 /\ P$2 <= --(P$1)
                ==> !x. x IN K0 ==> P dot x <= &0) /\
    (!P:real^2. &0 < P$1 /\ (--tc) * P$1 <= P$2
                ==> !x. x IN K1 ==> ?y. y IN K0 /\ P dot x <= P dot y) /\
    vec 0 IN S /\
    (!x. x IN S ==> x$2 <= &0) /\
    (?a b. a <= --tc /\ tc <= b /\
           vector[a; &0] IN S /\ vector[b; &0] IN S /\
           !x. x IN K0 ==> a <= x$1 /\ x$1 <= b)`;;
