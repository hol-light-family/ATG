(* ========================================================================= *)
(* Speed estimates needed in the tag verification (the local version of the  *)
(* estimates on contributing paths, section Speed and multiplicity of the    *)
(* ERH paper), abstracted away from the angular partition. forward n bounds  *)
(* the momenta after up to n letter steps from an anchor; target n bounds    *)
(* those that could still reach the endpoint after up to 2k - n steps.       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - A scene on cells of type C is the record type (C)rh_clock_tag_scene    *)
(*    of eight data, built by rh_clock_tag_scene_mk time ends cone safe      *)
(*    anchor letter endpoint rest, with the accessors                        *)
(*    rh_clock_tag_scene_time, _ends, _cone, _safe, _anchor, _letter,        *)
(*    _endpoint and _rest. Sets of momenta are momentum->bool.               *)
(*  - The cells (finite in all uses) are a set Cs:C->bool given to the       *)
(*    predicates; rh_clock_tag_scene_valid Cs s says that the ends are       *)
(*    finite and inside Cs.                                                  *)
(*  - The speed data forward, target are bare data with the predicate        *)
(*    rh_clock_tag_speed p Cs s forward target: first                        *)
(*    rh_clock_tag_scene_valid Cs s, then ten conditions in order (forward   *)
(*    is monotone, target is antitone, the anchor lies in forward 0, the     *)
(*    endpoint in target (2 k), the letter step, the speed bounds, the       *)
(*    gap, uniqueness of the cell, endpoints lie in cells of ends, the       *)
(*    rest is not safe at the ends), every quantifier over cells             *)
(*    restricted to Cs. Monotone and antitone are written out.               *)
(*  - The parameters are those of RH/rh_clock_params.ml                      *)
(*    (rh_clock_params_k, _a, _b); the predicate does not assume             *)
(*    rh_clock_params p (the conditions do not use it).                      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_transfer_defs.ml";;
needs "RH/rh_clock_params.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Scenes.                                                                   *)
(* ------------------------------------------------------------------------- *)

let rh_clock_tag_scene_INDUCT,rh_clock_tag_scene_RECURSION = define_type
 "rh_clock_tag_scene =
    rh_clock_tag_scene_mk (C->real) (C->bool) (C->momentum->bool)
                          (C->momentum->bool) (momentum->bool)
                          (momentum->bool) (momentum->bool) (momentum->bool)";;

let rh_clock_tag_scene_time = define
 `rh_clock_tag_scene_time
    (rh_clock_tag_scene_mk time ends cone safe anchor letter endpoint rest) =
  (time:C->real)`;;

let rh_clock_tag_scene_ends = define
 `rh_clock_tag_scene_ends
    (rh_clock_tag_scene_mk time ends cone safe anchor letter endpoint rest) =
  (ends:C->bool)`;;

let rh_clock_tag_scene_cone = define
 `rh_clock_tag_scene_cone
    (rh_clock_tag_scene_mk time ends cone safe anchor letter endpoint rest) =
  (cone:C->momentum->bool)`;;

let rh_clock_tag_scene_safe = define
 `rh_clock_tag_scene_safe
    (rh_clock_tag_scene_mk time ends cone safe anchor letter endpoint rest) =
  (safe:C->momentum->bool)`;;

let rh_clock_tag_scene_anchor = define
 `rh_clock_tag_scene_anchor
    (rh_clock_tag_scene_mk (time:C->real) ends cone safe anchor letter
                           endpoint rest) =
  (anchor:momentum->bool)`;;

let rh_clock_tag_scene_letter = define
 `rh_clock_tag_scene_letter
    (rh_clock_tag_scene_mk (time:C->real) ends cone safe anchor letter
                           endpoint rest) =
  (letter:momentum->bool)`;;

let rh_clock_tag_scene_endpoint = define
 `rh_clock_tag_scene_endpoint
    (rh_clock_tag_scene_mk (time:C->real) ends cone safe anchor letter
                           endpoint rest) =
  (endpoint:momentum->bool)`;;

let rh_clock_tag_scene_rest = define
 `rh_clock_tag_scene_rest
    (rh_clock_tag_scene_mk (time:C->real) ends cone safe anchor letter
                           endpoint rest) =
  (rest:momentum->bool)`;;

let rh_clock_tag_scene_valid = new_definition
 `rh_clock_tag_scene_valid (Cs:C->bool) (s:(C)rh_clock_tag_scene) <=>
    FINITE (rh_clock_tag_scene_ends s) /\ rh_clock_tag_scene_ends s SUBSET Cs`;;

(* ------------------------------------------------------------------------- *)
(* Forward and target bounds for one job.                                    *)
(* ------------------------------------------------------------------------- *)

let rh_clock_tag_speed = new_definition
 `rh_clock_tag_speed (p:rh_clock_params) (Cs:C->bool)
                     (s:(C)rh_clock_tag_scene)
                     (forward:num->momentum->bool)
                     (target:num->momentum->bool) <=>
    rh_clock_tag_scene_valid Cs s /\
    (!a b:num. a <= b ==> forward a SUBSET forward b) /\
    (!a b:num. a <= b ==> target b SUBSET target a) /\
    rh_clock_tag_scene_anchor s SUBSET forward 0 /\
    rh_clock_tag_scene_endpoint s SUBSET target (2 * rh_clock_params_k p) /\
    (!(n:num) P Q R.
        n < 2 * rh_clock_params_k p /\ rh_momentum_sums_to Q P R /\
        Q IN rh_clock_tag_scene_letter s
        ==> (P IN forward n ==> R IN forward (n + 1)) /\
            (R IN target (n + 1) ==> P IN target n)) /\
    (!(n:num) i j P Q R.
        n < 2 * rh_clock_params_k p /\ i IN Cs /\ j IN Cs /\
        rh_momentum_sums_to Q P R /\ Q IN rh_clock_tag_scene_letter s /\
        P IN forward n /\ R IN target (n + 1) /\
        P IN rh_clock_tag_scene_cone s j /\ R IN rh_clock_tag_scene_cone s i
        ==> (lib_ereal_le (rh_momentum_s Q)
                          (lib_ereal (rh_clock_params_a p / &4))
             ==> rh_clock_tag_scene_time s i - rh_clock_tag_scene_time s j <
                 rh_clock_params_a p) /\
            (lib_ereal_le (lib_ereal (&4 * rh_clock_params_b p))
                          (rh_momentum_s Q)
             ==> rh_clock_params_b p <=
                 rh_clock_tag_scene_time s i - rh_clock_tag_scene_time s j)) /\
    (!i j P R.
        i IN Cs /\ j IN Cs /\
        P IN rh_clock_tag_scene_anchor s /\ P IN target 0 /\
        R IN rh_clock_tag_scene_endpoint s /\
        P IN rh_clock_tag_scene_cone s j /\ R IN rh_clock_tag_scene_cone s i
        ==> &2 * &(rh_clock_params_k p) * rh_clock_params_a p <=
            rh_clock_tag_scene_time s i - rh_clock_tag_scene_time s j) /\
    (!i j P.
        i IN Cs /\ j IN Cs /\ P IN target 0 /\
        P IN rh_clock_tag_scene_safe s i /\ P IN rh_clock_tag_scene_cone s j
        ==> i = j) /\
    (!i P.
        i IN Cs /\ P IN rh_clock_tag_scene_endpoint s /\
        P IN rh_clock_tag_scene_cone s i
        ==> i IN rh_clock_tag_scene_ends s) /\
    (!i P.
        P IN rh_clock_tag_scene_rest s /\ i IN rh_clock_tag_scene_ends s
        ==> ~(P IN rh_clock_tag_scene_safe s i))`;;
