(* ========================================================================= *)
(* Tangent line interface for the depth transfer: supporting lines of the    *)
(* conditioning profile with a quantitative gap outside a narrow window      *)
(* (tangents), and covers of the trimmed band by finitely many contacts.     *)
(*                                                                           *)
(* Encoding. Pulse parameters are those of RH/rh_resonance_params.ml: a      *)
(* pair p:num#real with rh_resonance_params q p. A tangent of psi is a       *)
(* triple l:real#real#real with the accessors rh_resonance_tangent_a,        *)
(* rh_resonance_tangent_c, rh_resonance_tangent_t0 (the line is A t + C, the *)
(* window is around t0) and the predicate rh_resonance_tangent q p psi l     *)
(* (five conditions). rh_resonance_tangent_cover q p psi says that psi is at *)
(* most q on [1,q] and has a cover: a finite set S of triples, each a        *)
(* tangent, with a contact at every point of the trimmed band.               *)
(*                                                                           *)
(* The predicates do not include rh_resonance_params q p; users assume it    *)
(* where needed.                                                             *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_params.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_resonance_tangent_a = new_definition
 `rh_resonance_tangent_a (l:real#real#real) = FST l`;;

let rh_resonance_tangent_c = new_definition
 `rh_resonance_tangent_c (l:real#real#real) = FST(SND l)`;;

let rh_resonance_tangent_t0 = new_definition
 `rh_resonance_tangent_t0 (l:real#real#real) = SND(SND l)`;;

let rh_resonance_tangent = new_definition
 `rh_resonance_tangent (q:num) (p:num#real) (psi:real->real)
                       (l:real#real#real) <=>
        rh_resonance_tangent_t0 l IN
        real_interval[&1 + rh_resonance_params_eta p,
                      &q - rh_resonance_params_eta p] /\
        rh_resonance_tangent_a l IN real_interval[&0,&1] /\
        rh_resonance_tangent_c l <= &0 /\
        (!t. t IN real_interval[&1,&q]
             ==> rh_resonance_tangent_a l * t + rh_resonance_tangent_c l
                 <= psi t) /\
        (!t. t IN real_interval[&1,&q] /\
             rh_resonance_params_w0 p <= abs(t - rh_resonance_tangent_t0 l)
             ==> rh_resonance_tangent_a l * t + rh_resonance_tangent_c l +
                 rh_resonance_params_zeta p <= psi t)`;;

let rh_resonance_tangent_cover = new_definition
 `rh_resonance_tangent_cover (q:num) (p:num#real) (psi:real->real) <=>
        (!t. t IN real_interval[&1,&q] ==> psi t <= &q) /\
        ?S. FINITE S /\ (!l. l IN S ==> rh_resonance_tangent q p psi l) /\
            !t. t IN real_interval[&1 + &2 * rh_resonance_params_eta p,
                                   &q - &2 * rh_resonance_params_eta p]
                ==> ?l. l IN S /\
                        rh_resonance_tangent_a l * t + rh_resonance_tangent_c l =
                        psi t`;;
